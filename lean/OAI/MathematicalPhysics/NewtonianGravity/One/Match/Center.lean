module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Local

/-!
# Matching through center and final analytic estimates
-/

@[expose] public section
noncomputable section

/-!
## The center equations

In space the second center equation equates an axial component
of the momenta, now measured in common axes rather than either
half frame, and scaled by inverse layout width.

* Express the discrepancy by telescoping the flux along both half
  solutions.
* Thus express its dependence on the layout knob u as
  `cash false + u * cash true` by splitting the transverse ray
  variation. The `cash` functions are still pose-dependent.
* Bound the fees of `cash` in terms of momentum fee (much better
  than an unscaled absolute estimate in u).
* Their values converge to ideal limits on all samples.

Then estimate rolls and the general local map at center; conclude
triangular regularity.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Filter Set NC Predict
open Three (Dim)
open scoped RealInnerProductSpace Topology FastNormed FastBox FastBoxCLM FastCoord FastMatch

variable {D : Dim} {r : ℕ} {B : Study D r}

def Study.row (B : Study D r) (b : Bool) := bif b then B.I.v else B.I.y

def Slot.change (s : Slot) (w : Song r) (e : Edge) : ℝ :=
  match s with
  | .near => 1
  | .far => (w.out e).2⁻¹

namespace Stage
variable (g : Stage B)

def linear (z : Row D.p) (e : Edge) (s : Slot) : V D.d :=
  B.col.slope g.w.tape e (s.side e.side) z • axis D.d 1

def error (u : ℝ) (e : Edge) (s : Slot) :=
  g.scene.divided (B.m, u) e (s.side e.side) - g.linear (B.I.y + u • B.I.v) e s

def vector (u : ℝ) (b : Bool) (e : Edge) (s : Slot) :=
  g.linear (B.row b) e s + (bif b then 0 else g.error u e s)

variable (W : ℤ → Wide D) (p : Duo)

/-- Defect in near encounter units. -/
def defect (e : Edge) (s : Slot) :=
  (g.wish e (g.flight W p e) .near).circ • g.H e (g.flight W p e) s

def term (b : Bool) (e : Edge) :=
  ⟪g.defect W p e .near, g.vector p.2 b e .near⟫ -
  ⟪g.defect W p e .far, g.vector p.2 b e .far⟫

def total (b : Bool) := ∑' i, pairTerm g.w (g.term W p b) i

def cash (b : Bool) : ℝ := B.I.scale * g.total W p b

/-- Axial component in common frame at near encounter. -/
def current (e : Edge) := ⟪g.J e (g.flight W p e) .near, axis D.d 0⟫

theorem vector_eq (u e s) :
    g.vector u false e s + u • g.vector u true e s =
      g.scene.divided (B.m, u) e (s.side e.side) := by
  simp only [vector, Study.row, error, linear, Bool.cond_true, Bool.cond_false, add_zero,
    map_add, map_smul, add_smul, smul_assoc]
  abel

namespace Calm

variable {g W p} (h : g.Calm) (hW : g.Band W) (hp : ‖p‖ ≤ 1)
include h hW hp

theorem difference (e) :
    g.defect W p e .far - g.defect W p e .near =
      g.J e (g.flight W p e) .near - (g.w.out e).2⁻¹ • g.J e (g.flight W p e) .far := by
  rw [defect, defect, ← smul_sub]
  exact ((h.law hW hp e).balance h.good (h.fit hW hp e) rfl).symm

theorem value (e) (s : Slot) :
    g.defect W p e s =
      (g.wish e (g.flight W p e) .near).circ • (g.decor e (g.flight W p e)).G -
      s.change g.w e • g.J e (g.flight W p e) s := by
  have hn : g.defect W p e .near =
      (g.wish e (g.flight W p e) .near).circ • (g.decor e (g.flight W p e)).G -
        g.J e (g.flight W p e) .near := by
    rw [(h.law hW hp e).J, ← smul_sub, sub_sub_cancel]; rfl
  cases s with
  | near => rwa [Slot.change, one_smul]
  | far =>
    rw [Slot.change, sub_eq_iff_eq_add.mp (h.difference hW hp e), hn]
    abel

theorem component (e s) :
    ⟪g.defect W p e s, g.scene.divided (B.m, p.2) e (s.side e.side)⟫ =
      g.scene.h⁻¹ * -⟪g.defect W p e s, axis D.d 0⟫ := by
  have hm : ⟪g.defect W p e s, g.scene.ray (B.m, p.2) e (s.side e.side)⟫ = 0 := by
    rw [defect, real_inner_smul_left]
    exact mul_eq_zero_of_right _ ((h.law hW hp e).momentum s)
  simp only [Scene.divided, real_inner_smul_right, inner_sub_right, hm, mul_zero, zero_sub]

/-- Telescope-ready discrepancy identity. -/
theorem term_eq (e) :
    g.term W p false e + p.2 * g.term W p true e =
      g.scene.h⁻¹ * (g.current W p e - (g.w.out e).2⁻¹ * g.current W p ⟨e.side, e.i+1⟩) := by
  rw [term, term, mul_sub, sub_add_sub_comm,
    ← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, ← inner_add_right,
    g.vector_eq, g.vector_eq, h.component hW hp, h.component hW hp,
    ← mul_sub, neg_sub_neg, ← inner_sub_left, h.difference hW hp, (h.sew hW hp e).2,
    inner_sub_left, real_inner_smul_left]
  rfl

theorem center (hd : D.d = 3) {C : ℝ}
    (hc : ∀ e, |g.current W p e| ≤ C)
    (ht : ∀ b, Pays g.w (g.term W p b) (g.total W p b)) :
    (g.discrepancy W p).2 = g.cash W p false + p.2 * g.cash W p true := by
  have ha := (Pays.telescope h.good.decay hc (fun _ => rfl)).scale g.scene.h⁻¹
  have he := ha.unique (((ht false).add ((ht true).scale p.2)).congr (h.term_eq hW hp))
  rw [discrepancy, Stage.center, ite_eq_left hd]
  dsimp only
  rw [← h.central_axis hW hp, ← h.central_axis hW hp, ← current, ← current, mul_assoc,
    he, cash, cash, mul_add, mul_left_comm (B.I.scale : ℝ) p.2]

end Calm
end Stage

namespace Sample

variable {E : Echo} (g : Sample B E)

section
include g

/-- Uniformize a sample estimate known for every sequence of
edge indices. -/
theorem uniform {f : E → Edge → ℝ} {w : E → ℝ}
    (h : ∀ e : E.Base → Edge, E.Small (fun a => f a (e a)) w) :
    ∃ C, ∀ᶠ a in E.l, ∀ i, |f a i| ≤ C * |w a| := by
  classical
  -- Pick a witness to badness for the greatest bad constant
  -- (among integers through page number).
  let p a (n : ℕ) := ∃ i, ↑n * |w a| < |f a i|
  let n a := Nat.findGreatest (p a) (g a).k
  have hex (a) : ∃ i, p a (n a) → (n a : ℝ) * |w a| < |f a i| := by
    by_cases ha : p a (n a)
    · obtain ⟨i, hi⟩ := ha
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨.past, 0⟩, fun h => (ha h).elim⟩
  choose e he using hex
  -- Apply the hypothesis split by echo sign.
  have hb (s : Bool) : ∃ C, ∀ᶠ a in E.l, |f a (e ⟨a, s⟩)| ≤ C * |w a| :=
    (h (fun a => e ⟨a, s⟩)).bound
  obtain ⟨C, hC⟩ := hb false
  obtain ⟨C', hC'⟩ := hb true
  obtain ⟨N, hN⟩ := exists_nat_gt (max C C')
  refine ⟨↑N, ?_⟩
  filter_upwards [hC, hC', (B.pages_late.comp g.late).eventually (eventually_ge_atTop N)]
    with a hc hc' hle
  have hf : |f a (e a)| ≤ ↑N * |w a| := by
    rcases a with ⟨a, _|_⟩
    · exact hc.trans (mul_le_mul_of_nonneg_right (max_le_iff.mp hN.le).1 (abs_nonneg _))
    · exact hc'.trans (mul_le_mul_of_nonneg_right (max_le_iff.mp hN.le).2 (abs_nonneg _))
  intro i
  by_contra! hi
  have hp : p a N := ⟨i, hi⟩
  exact not_lt_of_ge
    (hf.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_findGreatest hle hp)) (abs_nonneg _)))
    (he a (Nat.findGreatest_spec hle hp))

theorem uniform_bound {f : E → Edge → ℝ}
    (h : ∀ e : E.Base → Edge, E.Bdd (fun a => f a (e a))) :
    ∃ C, ∀ᶠ a in E.l, ∀ i, |f a i| ≤ C := by
  simpa using g.uniform h

theorem pay_fee {f : E → Edge → ℝ} {w x : E → ℝ}
    (hx : ∀ᶠ (a : E) in E.l, Pays (g a).w (f a) (x a))
    (h : ∀ e : E.Base → Edge, E.Fee (fun a => f a (e a)) w) :
    E.Fee x w := by
  obtain ⟨C, hC⟩ := g.uniform (f := fun a i => f a i - f a.alt i) (w := w) (fun e => by
    change E.Small (fun a => f a (e a) - f a.alt (e a.alt)) w
    growth [h e])
  have hb : ∀ᶠ a in E.l, |x a - x a.alt| ≤ 2 * (1 - B.ρ)⁻¹ * (C * |w a|) :=
    ((hx.and (E.alt.eventually hx)).and (g.good.and hC)).mono fun _ h =>
      (h.1.1.sub h.1.2).bound h.2.1.decay h.2.2
  growth [hb]

end

variable {g}
variable {W : E.Base → ℤ → Wide D} {p : E → Duo} {d b : E → ℝ} (h : g.Route W p)

section
variable {m : E → ℝ} {e : E.Base → Edge}
variable (hp : g.Pace e (fun a => (g a).flight (W a) (p a) (e a)) d b m)
include hp

theorem Pace.rayError (s) :
    E.Track (fun a => (g a).error (p a).2 (e a) s) 0 b := by
  have hc := (hp.u.cost (fun a u => (g a).error u (e a) s)
    (g.good.mono fun _ h => h.scene.divided _ _)
    (hp.fits.mono fun _ h => h.u)).weaken g.centralRate
  exact (hc.track (by growth [g.zeroRate])).weaken hp.rotate

theorem Pace.vector (j : Bool) (s) :
    ∃ z, E.Track (fun a => (g a).vector (p a).2 j (e a) s) z b := by
  obtain ⟨C, hC⟩ := B.valid.col.slopeBound
  let f (a : E.Base) := B.col.slope (g a).w.tape (e a) (s.side (e a).side) (B.row j)
  obtain ⟨_, -, ht⟩ := E.compact isCompact_Icc f (.of_forall fun a =>
    abs_le.mp ((B.col.slope _ _ _).le_of_opNorm_le (hC ..) (B.row j)))
  have hl : E.Track (fun a => (g a).linear (B.row j) (e a) s) _ b :=
    Echo.Track.smul ⟨ht, .fixed f⟩ (.const _)
  unfold Stage.vector
  cases j
  · exact ⟨_, hl.add (hp.rayError s)⟩
  · exact ⟨_, hl.add (.const _)⟩

theorem Pace.term (j : Bool) :
    ∃ z, E.Track (fun a => (g a).term (W a) (p a) j (e a)) z b := by
  obtain ⟨_, -, hc⟩ := hp.circ .near
  have hs (s) : ∃ z, E.Track
      (fun a => ⟪(g a).defect (W a) (p a) (e a) s, (g a).vector (p a).2 j (e a) s⟫) z b := by
    obtain ⟨_, hv⟩ := hp.vector j s
    obtain ⟨_, hh⟩ := hp.H s
    let L : V D.d →L[ℝ] V D.d →L[ℝ] ℝ := innerSL ℝ
    exact ⟨_, ((hc.smul hh).pair hv).post (L.analyticAt_bilinear _)⟩
  obtain ⟨_, hn⟩ := hs .near
  obtain ⟨_, hf⟩ := hs .far
  exact ⟨_, hn.sub hf⟩

end

namespace Route
include h

theorem bounded (j : Bool) :
    ∃ C, ∀ᶠ (a : E) in E.l, ∀ e, |(g a).term (W a) (p a) j e| ≤ C := by
  apply g.uniform_bound
  intro e
  obtain ⟨_, ht⟩ := (h.ordinary (.refl _) e).term j
  exact ht.bdd

theorem pays (j : Bool) : ∀ᶠ (a : E) in E.l,
    Pays (g a).w ((g a).term (W a) (p a) j) ((g a).total (W a) (p a) j) := by
  obtain ⟨_, hb⟩ := h.bounded j
  filter_upwards [hb, g.good] with a hb hg
  obtain ⟨_, ht⟩ := Pays.exists_pay hg.decay hb
  rw [Stage.total, HasSum.tsum_eq ht]
  exact ht

theorem axial (hd : D.d = 3) :
    ∀ᶠ (a : E) in E.l, ((g a).discrepancy (W a) (p a)).2 =
      (g a).cash (W a) (p a) false + (p a).2 * (g a).cash (W a) (p a) true := by
  have hc : ∃ C, ∀ᶠ (a : E) in E.l, ∀ e, |(g a).current (W a) (p a) e| ≤ C := by
    apply g.uniform_bound
    intro e
    obtain ⟨_, hj⟩ := (h.ordinary (.refl _) e).J .near
    unfold Stage.current
    growth [hj.bdd]
  obtain ⟨_, hc⟩ := hc
  filter_upwards [hc, g.calm, h.band, h.pose, eventually_all.mpr h.pays] with a hc hg hw hp ht
  exact hg.center hw hp hd hc ht

theorem cashFee (hp : E.Fee p d) (hv : E.Fee (fun a => (p a).1) b)
    (hb : E.Small b d) (hl : E.Small (fun a => (g a).zeroRate * d a) b) (j : Bool) :
    E.Fee (fun a => (g a).cash (W a) (p a) j) b := by
  have ht := g.pay_fee (h.pays j) (w := b) (fun e => by
    obtain ⟨_, h⟩ := (h.pace hp hv hb hl e).term j
    exact h.fee)
  exact (ht.scale (fun _ => (B.I.scale : ℝ))).weaken (by growth)

end Route

/-! ### Convergence to ideal -/

section
variable (g)

theorem prefix_eq (e : Edge) :
    ∀ᶠ (a : E) in E.l,
      (g a).w.out e = (plainSong B.t).out e ∧
      ∀ s, B.col.wish (g a).w.tape e s = B.col.wish (plain B.t) e s ∧
           B.col.slope (g a).w.tape e s = B.col.slope (plain B.t) e s := by
  have ht : Tendsto (fun a : E => (g a).page.J) E.l atTop :=
    B.valid.prefixLong.comp (B.pages_late.comp g.late)
  filter_upwards [g.good, ht.eventually (eventually_gt_atTop (e.i / B.t.K))] with a hg he
  have he' := (Nat.div_lt_iff_lt_mul B.period).mp he
  have hp := hg.pre
  rw [Song.Prefix, hg.theme] at hp
  constructor
  · rw [Song.out, Song.entry, hg.theme, hp _ _ he]
    rfl
  · exact fun s => ⟨B.valid.col.wish _ _ hp e s he', B.valid.col.slope _ _ hp e s he'⟩

theorem weight (s i) :
    ∀ᶠ (a : E) in E.l, weight (g a).w s i = weight (plainSong B.t) s i := by
  induction i with
  | zero => exact .of_forall fun _ => rfl
  | succ i ih =>
    filter_upwards [ih, g.prefix_eq ⟨s, i⟩] with a ha hp
    rw [weight_succ, weight_succ, ha, hp.1]

end

namespace Route
include h

theorem wish (e s) :
    E.Lim (fun a => (g a).wish e ((g a).flight (W a) (p a) e) s)
      (B.col.wish (plain B.t) e (s.side e.side)) := by
  have ht : E.Lim (fun a => (g a).col e s) (B.col.wish (plain B.t) e (s.side e.side)) :=
    tendsto_nhds_of_eventually_eq ((g.prefix_eq e).mono fun _ h => (h.2 _).1)
  exact ht.other ((h.ordinary (.refl _) (fun _ => e)).close s)

theorem vector (j : Bool) (e s) :
    E.Lim (fun a => (g a).vector (p a).2 j e s)
      (B.col.slope (plain B.t) e (s.side e.side) (B.row j) • axis D.d 1) := by
  have hl : E.Lim (fun a => (g a).linear (B.row j) e s)
      (B.col.slope (plain B.t) e (s.side e.side) (B.row j) • axis D.d 1) :=
    tendsto_nhds_of_eventually_eq ((g.prefix_eq e).mono fun a h => by rw [Stage.linear, (h.2 _).2])
  apply hl.other
  simp only [Stage.vector, add_sub_cancel_left]
  cases j
  · exact ((h.ordinary (.refl _) (fun _ => e)).rayError s).lim
  · exact tendsto_const_nhds

end Route
end Sample

def Study.idealJ (B : Study D r) (e : Edge) (s : Slot) :=
  (B.col.wish (plain B.t) e (s.side e.side)).action * B.spin (B.site e s)

def Study.idealDefect (B : Study D r) (e : Edge) (s : Slot) :=
  B.I.q e * (B.col.wish (plain B.t) e e.side).circ - s.change (plainSong B.t) e * B.idealJ e s

namespace Sample.Route

variable {E : Echo} {g : Sample B E}
variable {W : E.Base → ℤ → Wide D} {p : E → Duo} {d b : E → ℝ} (h : g.Route W p)
variable (hd : D.d = 3)
include h hd

theorem J (e s) :
    E.Lim (fun a => (g a).J e ((g a).flight (W a) (p a) e) s)
      (B.idealJ e s • axis D.d 1) := by
  have ht := (h.ordinary (.refl _) (fun _ => e)).pole (.of_forall fun _ => rfl) s
  rw [Study.idealJ, mul_comm, ← B.valid.gauge.proj_seed hd]
  exact (tendsto_const_nhds.mul (h.wish e s).snd_nhds.fst_nhds).smul
    (B.gauge.proj.continuous.continuousAt.tendsto.comp ht)

theorem defect (e s) :
    E.Lim (fun a => (g a).defect (W a) (p a) e s)
      (B.idealDefect e s • axis D.d 1) := by
  have he : ∀ᶠ (a : E) in E.l,
      s.change (g a).w e = s.change (plainSong B.t) e := by
    filter_upwards [g.prefix_eq e] with a ha
    cases s
    · rfl
    · rw [Slot.change, Slot.change, ha.1]
  have hG := (h.ordinary (.refl _) (fun _ => e)).G hd tendsto_const_nhds
  rw [Study.idealDefect, sub_smul, mul_comm (B.I.q e), mul_smul, mul_smul]
  apply (((h.wish e .near).snd_nhds.snd_nhds.smul hG).sub
    ((tendsto_nhds_of_eventually_eq he).smul (h.J hd e s))).congr'
  filter_upwards [g.calm, h.band, h.pose] with a hg hw hp
  exact (hg.value hw hp e s).symm

theorem term (j : Bool) (e) :
    E.Lim (fun a => (g a).term (W a) (p a) j e)
      (ideal B.t B.col B.spin e (B.I.q e) (B.row j)) := by
  have ha : ⟪axis D.d 1, axis D.d 1⟫ = 1 := by
    rw [axis, dite_eq_left (by omega), real_inner_self_eq_norm_sq]
    simp
  have hs (s) := (h.defect hd e s).inner (𝕜 := ℝ) (h.vector j e s)
  simp only [real_inner_smul_left] at hs
  simp only [real_inner_smul_right, ha, mul_one,
    Study.idealDefect] at hs
  have hn := hs .near
  rw [Slot.change, one_mul] at hn
  simp only [ideal, sub_apply, smul_apply, smul_eq_mul]
  exact hn.sub (hs .far)

theorem cash (j : Bool) :
    E.Lim (fun a => (g a).cash (W a) (p a) j) (B.I.scale * B.I.F (B.row j)) := by
  obtain ⟨_, hb⟩ := h.bounded j
  exact tendsto_const_nhds.mul (Pays.convergence B.valid.decay
    (B.valid.ideal.field _) (h.pays j) (g.good.mono fun _ ha => ha.theme)
    g.weight (h.term hd j) hb)

end Sample.Route

/-!
### Center maps; common-axis roll

Both for the local center maps (including approximate inputs)
and discrepancy on exact half-solutions.
-/

theorem Stage.probeFits (g : Stage B) {x : Central D} (hx : g.AtCenter x) (s : Side) :
    g.Fits ⟨s, 0⟩ (g.probe x s) := by
  obtain ⟨h₁, h₂⟩ := duo_box hx.pose
  exact ⟨hx.mass, abs_le.mp h₂, g.dummyW_ok _,
    (abs_add_le ..).trans ((add_le_add (g.offset_le _ h₁) (g.clip_le _)).trans
      (by linarith [g.sig])), g.clip_le _⟩

namespace Sample
variable {E : Echo}

structure Focus (g : Sample B E) (x : E → Central D) (d : E → ℝ) : Prop where
  valid : ∀ᶠ (a : E) in E.l, (g a).AtCenter (x a)
  mass : E.Fee (fun a => (x a).1) d
  pose : E.Fee (fun a => (x a).2.1) d
  state (s) : E.Fee (fun a => (x a).2.2 s) d

theorem focus (g : Sample B E) {x : E → Central D}
    (hx : ∀ᶠ (a : E) in E.l, (g a).AtCenter (x a)) :
    g.Focus x (fun a => dist (x a) (x a.alt)) := by
  have hf := Echo.Fee.refl x
  exact ⟨hx, hf.fst, hf.snd.fst, fun s => hf.snd.snd.of_dist (C := 1)
    (.of_forall fun _ => by rw [one_mul]; exact dist_le_pi_dist ..)⟩

namespace Focus
variable {g : Sample B E} {x : E → Central D} {d : E → ℝ} (h : g.Focus x d)
include h

local notation "cost" => (fun a : E => Stage.M (g a) * d a)

theorem pace (s) :
    g.Pace (fun _ => ⟨s, 0⟩) (fun a => (g a).probe (x a) s) cost cost d :=
  g.general (h.valid.mono fun a hx => (g a).probeFits hx s) (h.mass.pair h.pose.snd)
    (.fixed (fun a => (g a).dummyW ⟨s, 0⟩))
    (((g.offset (fun _ => s) h.pose.fst).add (g.clip (h.state s).fst)).weaken
      (by growth [g.high]))
    (g.clip (h.state s).snd)

theorem action (s) :
    ∃ y > 0, E.Track (fun a => (g a).action (x a) s) y cost :=
  (h.pace s).A .near

theorem angle (s) :
    E.Track (fun a => ((g a).measure (x a) s).2) (0, 0) cost := by
  obtain ⟨y, hy, ht⟩ := h.action s
  have hz : E.Track (fun a => (g a).zeroRate ^ 2) 0 cost :=
    ⟨by growth [g.zeroRate], .fixed (fun a => (g a).zeroRate ^ 2)⟩
  have hi := hz.mul ((h.pace s).axial.div ht hy.ne')
  rw [zero_mul] at hi
  exact (h.pace s).farRoll.pair hi

theorem measure (s) :
    E.Track (fun a => (g a).measure (x a) s) (1, 0, 0) cost :=
  (h.pace s).U.pair (h.angle s)

theorem pole (s) :
    E.Track (fun a => (g a).pole (x a) s) (poleSeed D.d) cost := by
  rw [← B.valid.gauge.pose_seed]
  exact (h.measure s).post B.valid.gauge.pose.analyticAt

theorem roll (s) :
    E.Track (fun a => (g a).roll (x a) s) (B.gauge.roll (poleSeed D.d)) cost :=
  (h.pole s).post B.valid.gauge.roll.analyticAt

/-- Correction from frame-dependent to common roll. -/
theorem correction (hd : D.d = 3) (s) :
    E.Carry (fun a => (g a).roll (x a) s - ((g a).probe (x a) s).φ)
      (fun a => (g a).zeroRate ^ 4) cost := by
  have hr := B.valid.gauge.roll.analyticAt
  rw [← B.valid.gauge.pose_seed] at hr
  refine (h.pace s).Urate.rect (h.pace s).half.1 (h.angle s)
    (hr.comp B.valid.gauge.pose.analyticAt) ?_
  exact ((h.angle s).lim.eventually (B.valid.gauge.roll_eq hd)).mono fun _ h =>
    congrArg₂ _ rfl h.symm

theorem axisFee (s) : E.Fee (fun a => (g a).axisVal (x a) s) cost := by
  obtain ⟨_, _, ha⟩ := h.action s
  let L : V D.d →L[ℝ] V D.d →L[ℝ] ℝ := innerSL ℝ
  exact (((ha.smul ((h.pole s).post (B.gauge.proj.analyticAt _))).pair (.const _)).post
    (L.analyticAt_bilinear _)).fee

theorem center : E.Fee (fun a => (g a).center (x a)) (fun a => (g a).tax 0 * cost a) := by
  have ht := g.tax (fun _ => 0)
  unfold Stage.center
  by_cases hd : D.d = 3
  · simp only [ite_eq_left hd]
    exact Echo.Fee.pair
      ((((h.roll .future).fee.sub (h.roll .past).fee).scale (fun a => (g a).σ⁻¹)).weaken
        (by growth [g.rates, ht]))
      ((((h.axisFee .future).sub (h.axisFee .past)).scale
        (fun a => B.I.scale * (g a).scene.h⁻¹)).weaken
          (by growth [ht, g.good.mono fun _ h => h.width]))
  · simp only [ite_eq_right hd]
    exact (h.pose.fst.weaken (by growth [g.high, ht])).pair
      ((h.pose.snd.scale (fun _ => 4)).weaken (by growth [g.high, ht]))

end Focus
end Sample

namespace Stage

/-- Deviation of roll at center from the posed roll. -/
def dev (g : Stage B) (W : ℤ → Wide D) (p : Duo) (s : Side) :=
  g.roll (g.middle W p) s - g.offset s p.1

theorem roll_sub (hd : D.d = 3) (g : Stage B) (W p) :
    p.1 - (g.discrepancy W p).1 = g.σ⁻¹ * (g.dev W p .past - g.dev W p .future) := by
  rw [discrepancy, center, ite_eq_left hd]
  simp only [dev, offset, ite_true, ite_eq_right (by decide : Side.past ≠ Side.future)]
  have := g.sig.ne'
  field_simp
  ring

end Stage

namespace Sample.Route

variable {E : Echo} {g : Sample B E}
variable {W : E.Base → ℤ → Wide D} {p : E → Duo} {d b : E → ℝ} (h : g.Route W p)
include h

theorem focus (hp : E.Fee p d) : g.Focus (fun a => (g a).middle (W a) (p a)) d :=
  ⟨h.pose.mono fun a hp => (g a).middle_ok hp, .const _, hp,
   fun s => (h.state hp (fun _ => s) (fun _ => 0)).weaken (by growth [g.zeroRate])⟩

theorem dev (hd : D.d = 3) (hp : E.Fee p d) (s) :
    E.Small (fun a => (g a).dev (W a) (p a) s) (fun a => (g a).σ ^ 2) ∧
      E.Fee (fun a => (g a).dev (W a) (p a) s) (fun a => (g a).zeroRate * d a) := by
  let c (a : E) := (g a).middle (W a) (p a)
  have he : ∀ᶠ (a : E) in E.l,
      (g a).roll (c a) s - ((g a).probe (c a) s).φ + ((g a).state (W a) (p a) s 0).1 =
        (g a).dev (W a) (p a) s := by
    filter_upwards [g.calm, h.band, h.pose] with a hg hw hp
    change _ - ((g a).offset s (p a).1 + (g a).clip ((g a).state (W a) (p a) s 0).1)
      + _ = _
    rw [(hg.unclipped hw hp ..).1, ← sub_sub, sub_add_cancel]
    rfl
  unfold c at he
  have hc := (h.focus hp).correction hd s
  exact ⟨by growth [hc.1, he, h.state_small (fun _ => s) (fun _ => 0), g.rates],
    ((hc.2.weaken (by growth [g.rates])).add
      (h.state hp (fun _ => s) (fun _ => 0)).fst).cong he⟩

theorem roll (hp : E.Fee p d) :
    E.Lim (fun a => (p a).1 - ((g a).discrepancy (W a) (p a)).1) 0 ∧
    E.Fee (fun a => (p a).1 - ((g a).discrepancy (W a) (p a)).1)
      (fun a => (g a).σ⁻¹ * ((g a).zeroRate * d a)) := by
  by_cases hd : D.d = 3
  · simp only [Stage.roll_sub hd]
    obtain ⟨hp₁, hp₂⟩ := h.dev hd hp .past
    obtain ⟨hf₁, hf₂⟩ := h.dev hd hp .future
    exact ⟨by growth [hp₁, hf₁, g.rates], (hp₂.sub hf₂).scale (fun a => (g a).σ⁻¹)⟩
  · simp only [Stage.discrepancy, Stage.center, ite_eq_right hd, Stage.middle, sub_self]
    exact ⟨tendsto_const_nhds, .const _⟩

theorem vertical (hp : E.Fee p d) :
    E.Fee (fun a => ((g a).discrepancy (W a) (p a)).2) d := by
  by_cases hd : D.d = 3
  · have hc := h.cashFee hp hp.fst (by growth) (by growth [g.zeroRate])
    have hu : E.Carry (fun a => (p a).2) (fun _ => 1) d :=
      ⟨by growth [h.pose], hp.snd.weaken (by growth)⟩
    exact ((hc false).add ((hu.bilin (ContinuousLinearMap.mul ℝ ℝ).flip
      ⟨h.cash hd true, hc true⟩).2.weaken (by growth))).cong
      ((h.axial hd).mono fun _ h => h.symm)
  · simp only [Stage.discrepancy, Stage.center, ite_eq_right hd, Stage.middle]
    exact (hp.snd.scale (fun _ => 4)).weaken (by growth)

theorem discrepancy (hp : E.Fee p d) : E.Fee (fun a => (g a).discrepancy (W a) (p a)) d := by
  have hf := hp.fst.sub ((h.roll hp).2.weaken (by growth [g.rates]))
  simp only [sub_sub_cancel] at hf
  exact hf.pair (h.vertical hp)

end Sample.Route

/-! ### Uniform estimates and triangular regularity -/

/-- Dependence on the knob: when both cash terms have small
Lipschitz constant, we can estimate against a fixed slope. -/
private theorem shaft {r : ℝ} (hr : 0 ≤ r) (A B : ℝ → ℝ)
    (h : ∀ u v, |u| ≤ 1 → |v| ≤ 1 →
      dist (A u) (A v) ≤ r/3 * dist u v ∧ dist (B u) (B v) ≤ r/3 * dist u v)
    {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |B 0 * (u - v) - ((A u + u * B u) - (A v + v * B v))| ≤ r * |u - v| := by
  have hu' : |B 0 - B u| ≤ r/3 :=
    (h 0 u (by simp) hu).2.trans
      (mul_le_of_le_one_right (by positivity) (by simpa using hu))
  calc
    _ = |(B 0 - B u) * (u - v) - (A u - A v) - v * (B u - B v)| := by congr 1; ring
    _ ≤ (r/3 * |u - v| + r/3 * |u - v|) + 1 * (r/3 * |u - v|) := by
      obtain ⟨ha, hb⟩ := h u v hu hv
      refine (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add ?_ ha)) ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hu' (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul hv hb (abs_nonneg _) zero_le_one
    _ = _ := by ring

namespace Stage

def slack (g : Stage B) := g.σ⁻¹ ^ 2 * g.zeroRate

theorem slack_nonneg (g : Stage B) : 0 ≤ g.slack :=
  mul_nonneg (sq_nonneg _) (g.eps_pos 0).le

end Stage

private theorem vertical (B : Study D r) : ∀ᶠ g in B.late,
    ∀ W, g.Band W → ∀ q, |q| ≤ 1 →
      |(g.discrepancy W (q, 0)).2| ≤ 1 / 4 ∧
      ∃ s : ℝ, 2 ≤ s ∧ ∀ u v, |u| ≤ 1 → |v| ≤ 1 →
        |s * (u - v) - ((g.discrepancy W (q, u)).2 - (g.discrepancy W (q, v)).2)| ≤
          g.slack * |u - v| := by
  by_cases hd : D.d ≠ 3
  · refine .of_forall fun g W _ q _ => ?_
    simp only [Stage.discrepancy, Stage.center, ite_eq_right hd, Stage.middle]
    refine ⟨by norm_num, 4, by norm_num, fun u v _ _ => ?_⟩
    rw [mul_sub, sub_self, abs_zero]
    exact mul_nonneg g.slack_nonneg (abs_nonneg _)
  push Not at hd
  have he : ∀ᶠ g in B.late, ∀ t : (ℤ → Wide D) × ℝ, ∀ u v,
      (g.Band t.1 ∧ |t.2| ≤ 1) ∧ |u| ≤ 1 ∧ |v| ≤ 1 →
      (g.discrepancy t.1 (t.2, u)).2 =
        g.cash t.1 (t.2, u) false + u * g.cash t.1 (t.2, u) true ∧
      |g.cash t.1 (t.2, u) false| ≤ 1 / 4 ∧ 2 ≤ g.cash t.1 (t.2, u) true ∧
      ∀ j, dist (g.cash t.1 (t.2, u) j) (g.cash t.1 (t.2, v) j) ≤
        g.slack / 3 * dist u v := by
    refine Study.two (fun _ _ _ _ h => ⟨h.1, h.2.symm⟩) ?_
    intro E g t u h
    have hr : g.Route (fun a => (t a).1) (fun a => ((t a).2, u a)) :=
      ⟨h.mono fun _ h => h.1.1, h.mono fun _ h => max_le h.1.2 h.2.1⟩
    have hf := hr.cashFee ((Echo.Fee.fixed (fun a => (t a).2)).pair (.refl u))
      (b := fun a => (g a).zeroRate * dist (u a) (u a.alt))
      (.fixed (fun a => (t a).2)) (by growth [g.zeroRate]) (by growth)
    refine (hr.axial hd).and (Eventually.and
      ((hr.cash hd false).norm.eventually_le_const ?_)
      (((hr.cash hd true).eventually_const_le
        ((show (2:ℝ) < 3 by norm_num).trans B.valid.ideal.slope)).and
          (eventually_all.mpr fun j => (hf j).upgrade fun _ hz => by
            unfold Stage.slack; growth [hz, g.rates])))
    rw [Study.row, Bool.cond_false, B.valid.ideal.intercept]
    norm_num
  filter_upwards [he] with g he W hw q hq
  specialize he (W, q)
  dsimp only at he
  obtain ⟨hz, ha, hb, -⟩ := he 0 0 ⟨⟨hw, hq⟩, by simp, by simp⟩
  rw [hz, zero_mul, add_zero]
  refine ⟨ha, _, hb, fun u v hu hv => ?_⟩
  rw [(he u v ⟨⟨hw, hq⟩, hu, hv⟩).1, (he v u ⟨⟨hw, hq⟩, hv, hu⟩).1]
  exact shaft g.slack_nonneg (fun z => g.cash W (q, z) false) (fun z => g.cash W (q, z) true)
    (fun u v hu hv =>
      let h := (he u v ⟨⟨hw, hq⟩, hu, hv⟩).2.2.2
      ⟨h _, h _⟩) hu hv

theorem Study.regular (B : Study D r) :
    ∀ᶠ g in B.late, ∀ W, g.Band W → Tri.Regular (g.discrepancy W) g.slack (g.σ⁻¹ ^ 2) := by
  have he : ∀ᶠ g in B.late, ∀ W p q, g.Band W ∧ ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 →
      g.slack ≤ 1 / 8 ∧
      |p.1 - (g.discrepancy W p).1| ≤ 1 ∧
      dist (p.1 - (g.discrepancy W p).1) (q.1 - (g.discrepancy W q).1) ≤
        g.slack * dist p q ∧
      dist (g.discrepancy W p) (g.discrepancy W q) ≤ g.σ⁻¹ ^ 2 * dist p q := by
    refine Study.two (fun _ _ _ _ h => ⟨h.1, h.2.symm⟩) ?_
    intro E g W p h
    have hr : g.Route W p := ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2.1⟩
    obtain ⟨hl, hf⟩ := hr.roll (.refl _)
    unfold Stage.slack
    exact Eventually.and (by growth [g.rates]) ((hl.norm.eventually_le_const (by norm_num)).and
      ((hf.upgrade fun _ hz => by growth [hz, g.rates]).and
        ((hr.discrepancy (.refl _)).upgrade fun _ hz => by growth [hz, g.rates])))
  filter_upwards [he, vertical B] with g he hv W hw
  exact ⟨g.slack_nonneg, sq_nonneg _, (he W 0 0 ⟨hw, by simp, by simp⟩).1,
    fun p hp => (he W p p ⟨hw, hp, hp⟩).2.1,
    fun p q hp hq => by
      rw [← dist_eq_norm_sub]
      exact (he W p q ⟨hw, hp, hq⟩).2.2.1,
    fun q hq => (hv W hw q hq).1, fun q hq => (hv W hw q hq).2,
    fun p q hp hq => by
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
      exact (he W p q ⟨hw, hp, hq⟩).2.2.2⟩

/-- Safe evaluations at center and cost bound. -/
structure Stage.Guarded (g : Stage B) : Prop where
  pose {x} : g.AtCenter x → ∀ s, Safe g.σ B.gauge.pose (g.measure x s)
  roll {x} : g.AtCenter x → ∀ s, Safe g.σ B.gauge.roll (g.pole x s)
  lip {x y} : g.AtCenter x → g.AtCenter y →
    dist (g.center x) (g.center y) ≤ g.tax 0 ^ 5 * dist x y

theorem Study.guarded (B : Study D r) : ∀ᶠ g in B.late, g.Guarded := by
  have h : ∀ᶠ g in B.late, ∀ _ : Unit, ∀ x y, g.AtCenter x ∧ g.AtCenter y →
      dist (g.center x) (g.center y) ≤ g.tax 0 ^ 5 * dist x y ∧
      ∀ s, Safe g.σ B.gauge.pose (g.measure x s) ∧ Safe g.σ B.gauge.roll (g.pole x s) := by
    refine Study.two (fun _ _ _ _ h => h.symm) ?_
    intro E g _ x h
    have hf := g.focus (h.mono fun _ h => h.1)
    exact (hf.center.upgrade fun _ hz => by growth [hz, g.rates, g.tax (fun _ => 0)]).and
      (eventually_all.mpr fun s =>
        ((hf.measure s).lim.safe g.sig B.valid.gauge.pose).and
          ((hf.pole s).lim.safe g.sig B.valid.gauge.roll))
  filter_upwards [h] with g h
  exact ⟨fun hx s => ((h () _ _ ⟨hx, hx⟩).2 s).1,
    fun hx s => ((h () _ _ ⟨hx, hx⟩).2 s).2,
    fun hx hy => (h () _ _ ⟨hx, hy⟩).1⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Match

/-!
## Tracking conclusions

Every flight is solved exactly at the given local inputs. Exact half
solutions give agreement of encounter poles, except the center where we
need a small discrepancy for close agreement. For tracking, permit
small errors in local state inputs too, as in `Model.Tracks`.

Also gathers the analytical requirements on atlases for late stages.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Filter Set NC Predict
open Three (Dim)
open scoped RealInnerProductSpace Topology FastNormed FastBox FastBoxCLM FastCoord FastMatch

variable {D : Dim} {r : ℕ} {B : Study D r}

namespace Stage
variable (g : Stage B)

def axial (x : Central D) (s) := ⟪B.gauge.proj (g.pole x s), axis D.d 0⟫

/-- Axial part of center discrepancy reads the pole component difference. -/
theorem axial_eq (hd : D.d = 3) (hg : g.Good)
    {x : Central D} (hx : g.AtCenter x) (hm : x.1 = B.m) :
    (g.center x).2 = B.I.scale * g.scene.h⁻¹ * (g.action x .future *
      (g.axial x .future - g.axial x .past)) := by
  have hb (s) : (g.probe x s).1 = (B.m, x.2.1.2) := Prod.ext hm rfl
  have ha : g.action x .past = g.action x .future :=
    hg.same_A rfl (hb _) (hb _) (abs_le.mp (duo_box hx.pose).2)
  rw [center, ite_eq_left hd]
  dsimp only
  rw [axisVal, axisVal, ha, real_inner_smul_left, real_inner_smul_left, ← mul_sub]
  rfl

theorem roll_eq (hd : D.d = 3) (x) :
    (g.center x).1 = g.σ⁻¹ * (g.roll x .future - g.roll x .past) := by
  rw [center, ite_eq_left hd]

end Stage

namespace Sample
variable {E : Echo} (g : Sample B E)

theorem L (i : E.Base → ℤ) :
    ∀ᶠ (a : E) in E.l, (g a).tax (i a) ^ 10 ≤ (g a).w.L (i a) :=
  .of_forall fun _ => (g _).tax_small _

variable {x : E → Central D} (hd : D.d = 3)
variable (hx : ∀ᶠ (a : E) in E.l, (g a).AtCenter (x a))
include hd hx

theorem axial (s) : E.Lim (fun a => (g a).axial (x a) s) 0 := by
  have hp := ((g.focus hx).pole s).lim
  have ht := (B.gauge.proj.continuous.continuousAt.tendsto.comp hp).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := axis D.d 0))
  have ha : ⟪axis D.d 1, axis D.d 0⟫ = 0 := by
    simp [axis, hd, EuclideanSpace.inner_single_left]
  rw [B.valid.gauge.proj_seed hd, ha] at ht
  exact ht

theorem coords (s) :
    E.Lim (fun a => ((1 : Gauge.Axes D.d), (g a).roll (x a) s, (g a).axial (x a) s)) (1, 0, 0) := by
  have he : B.gauge.roll (poleSeed D.d) = 0 := by
    rw [← B.valid.gauge.pose_seed]
    exact (B.valid.gauge.roll_eq hd).self_of_nhds
  have ht := ((g.focus hx).roll s).lim
  rw [he] at ht
  exact tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds (g.axial hd hx s))

omit hd in
theorem recover (s) : ∀ᶠ (a : E) in E.l,
    B.gauge.pose (1, (g a).roll (x a) s, (g a).axial (x a) s) = (g a).pole (x a) s := by
  filter_upwards [((g.focus hx).measure s).lim.eventually B.valid.gauge.recover,
    hx, g.good] with a ha hx hg
  exact ha (hg.scene.isRot _ (((g a).probeFits hx s).box hg) s)

theorem close_poles (hm : ∀ᶠ a in E.l, (x a).1 = B.m) :
    E.Near (fun a => (g a).pole (x a) .future) (fun a => (g a).pole (x a) .past)
      (fun a => ‖(g a).center (x a)‖) := by
  have hr : E.Near (fun a => (g a).roll (x a) .future) (fun a => (g a).roll (x a) .past)
      (fun a => ‖(g a).center (x a)‖) := by
    growth [fun a : E => (g a).roll_eq hd (x a), g.rates]
  have hz : E.Near (fun a => (g a).axial (x a) .future) (fun a => (g a).axial (x a) .past)
      (fun a => ‖(g a).center (x a)‖) := by
    obtain ⟨_, ha, ht⟩ := (g.focus hx).action .future
    have hs : (B.I.scale : ℝ) ≠ 0 := by
      intro he
      have hp := B.valid.ideal.slope
      rw [he, zero_mul] at hp
      norm_num at hp
    growth [(g.good.and (hx.and hm)).mono (fun a h => (g a).axial_eq hd h.1 h.2.1 h.2.2),
      ha, ht.lim, hs, g.good.mono (fun _ h => h.width), g.zeroRate, g.tax (fun _ => 0)]
  have ht := Echo.Near.post (.pair (by unfold Echo.Near; simp only [sub_self]; growth) (hr.pair hz))
    (g.coords hd hx .future) (g.coords hd hx .past) B.valid.gauge.pose.analyticAt
  unfold Echo.Near at ht
  apply ht.congr' _ (.refl ..)
  filter_upwards [g.recover hx .future, g.recover hx .past] with a hf hp
  exact congrArg₂ _ hf hp

end Sample

structure Stage.Precise (g : Stage B) : Prop where
  center (x) : g.AtCenter x → x.1 = B.m → ‖g.center x‖ ≤ (g.w.L 0 ^ 2)⁻¹ →
    dist (g.pole x .future) (g.pole x .past) ≤ (g.w.L 0)⁻¹ / 3
  local_error (e : Edge) (s : Slot) :
    g.tax e.near ^ 5 * (g.w.L e.near ^ 2)⁻¹ ≤ (g.w.L (s.enc e))⁻¹ / 3

private theorem one {X : Type} {A P : Stage B → X → Prop}
    (h : ∀ {E : Echo} (g : Sample B E) (x : E → X),
      (∀ᶠ (a : E) in E.l, A (g a) (x a)) → ∀ᶠ (a : E) in E.l, P (g a) (x a)) :
    ∀ᶠ g in B.late, ∀ x, A g x → P g x := by
  by_contra hn
  obtain ⟨E, g, hn⟩ := Study.counterexample hn
  push Not at hn
  choose x hx hn using hn
  obtain ⟨a, ha⟩ := (h g (fun a => x a) (.of_forall fun a => hx a)).exists
  exact hn a ha

theorem Study.precise (B : Study D r) : ∀ᶠ g in B.late, g.Precise := by
  have hc : ∀ᶠ g in B.late, ∀ x, g.AtCenter x ∧ x.1 = B.m ∧
      ‖g.center x‖ ≤ (g.w.L 0 ^ 2)⁻¹ →
      dist (g.pole x .future) (g.pole x .past) ≤ (g.w.L 0)⁻¹ / 3 := by
    rcases D.hd with hd|hd
    · refine .of_forall fun g _ _ => ?_
      rw [Stage.pole, Stage.pole, B.valid.gauge.pose_plane hd,
        B.valid.gauge.pose_plane hd, dist_self]
      exact div_nonneg (inv_pos.mpr (g.L_pos _)).le (by norm_num)
    · refine one (fun g x h => ?_)
      growth [g.close_poles hd (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1),
        h.mono (fun _ h => h.2.2), g.L (fun _ => 0), g.tax (fun _ => 0), g.zeroRate]
  have he : ∀ᶠ g in B.late, ∀ s : Slot, ∀ e : Edge,
      g.tax e.near ^ 5 * (g.w.L e.near ^ 2)⁻¹ ≤ (g.w.L (s.enc e))⁻¹ / 3 := by
    refine eventually_all.mpr fun s => ?_
    by_contra hn
    obtain ⟨E, g, hn⟩ := Study.counterexample hn
    choose e he using fun a => not_forall.mp (hn a)
    have hb : ∀ᶠ (a : E) in E.l,
        (g a).tax (e a).near ^ 5 * ((g a).w.L (e a).near ^ 2)⁻¹ ≤
          ((g a).w.L (s.enc (e a)))⁻¹ / 3 := by
      have ht := g.tax (fun a => (e a).near)
      have hl := g.L (fun a => (e a).near)
      cases s
      · simp only [Slot.near_enc]
        growth [ht, hl, g.zeroRate]
      · simp only [Slot.far_enc]
        growth [ht, hl, g.zeroRate, g.good.mono (fun a h => h.L_far (e a)),
          fun a : E => (g a).L_pos (e a).far]
    obtain ⟨a, ha⟩ := hb.exists
    exact he a ha
  exact (hc.and he).mono fun _ h => ⟨fun _ x y z => h.1 _ ⟨x, y, z⟩, fun _ _ => h.2 _ _⟩

/-! ### Align indexing conventions -/

private theorem allEnds {P : ℤ → Side → Prop}
    (h : ∀ (e : Edge) (s : Slot), P (s.enc e) (s.side e.side)) : ∀ i b, P i b := by
  intro i b
  simpa only [Slot.enc, side_slot, enc_edgeAt] using h (edgeAt i b) (slot (edgeAt i b).side b)

theorem Slot.edge (s : Slot) (e : Edge) : edgeAt (s.enc e) (s.side e.side) = e :=
  e.edgeAt_enc _

private theorem across {Y : Type} (f : ℤ → Side → Y)
    (h : ∀ e : Edge, f (Slot.near.enc e) (Slot.near.side e.side) =
      f (Slot.far.enc e) (Slot.far.side e.side)) (i : ℤ) :
    f i .future = f (i+1) .past := by
  have he (e : Edge) : f e.src .future = f e.dst .past := by
    rcases e with ⟨s, n⟩
    cases s with
    | future => exact h ⟨.future, n⟩
    | past => exact (h ⟨.past, n⟩).symm
  simpa only [src_edge, dst_edge] using he (edge i)

private theorem sew {Y : Type} (f : ℤ → Side → Y)
    (h : ∀ e : Edge,
      let n : Edge := ⟨e.side, e.i+1⟩
      f (Slot.far.enc e) (Slot.far.side e.side) =
        f (Slot.near.enc n) (Slot.near.side n.side))
    {i : ℤ} (hi : i ≠ 0) : f i .future = f i .past := by
  cases i with
  | ofNat i =>
    cases i with
    | zero => exact (hi rfl).elim
    | succ i => exact (h ⟨.future, i⟩).symm
  | negSucc i => exact h ⟨.past, i⟩

namespace Stage

variable (g : Stage B) (W : ℤ → Wide D) (p : Duo) (y : Edge → Duo)

def localInput (e) := g.input e (arg e B.m W p (y e))
def tips := g.atlas.tips B.toRig g.w W p y
def exactFar (e : Edge) := g.state W p e.side (e.i+1)

theorem tips_eq (e) (s : Slot) :
    g.tips W p y (s.enc e) (s.side e.side) = g.tip e (g.localInput W p y e) s := by
  rw [tips, Atlas.tips, Slot.edge]
  change g.read e _ _ = _
  rw [read, slot_side]
  rfl

theorem access (e) (s : Slot) :
    g.atlas.access g.w (s.enc e) (s.side e.side) = (g.test e).acc s := by
  rw [Atlas.access, Slot.edge]
  change (g.test e).acc (slot e.side _) = _
  rw [slot_side]

theorem atlasAxis (e) (s : Slot) :
    g.atlas.axis g.w (s.enc e) (s.side e.side) = (g.test e).axes s := by
  rw [Atlas.axis, Slot.edge]
  change (g.test e).axes (slot e.side _) = _
  rw [slot_side]

theorem atlasRatio (e) (s : Slot) :
    g.atlas.ratio B.toRig g.w p (s.enc e) (s.side e.side) = g.ratio e (g.localInput W p y e) s := by
  simp only [Atlas.ratio, Atlas.wish, Slot.edge]
  rfl

theorem localW (e) (s : Slot) : s.get (g.localInput W p y e).W = W (s.enc e) := by
  cases s
  · rw [Slot.near_enc]; rfl
  · rw [Slot.far_enc]; rfl

/-- Full analytical conditions for the assignment. -/
structure Ready : Prop where
  calm : g.Calm
  precise : g.Precise
  guarded : g.Guarded
  regular (W : ℤ → Wide D) : g.Band W → Tri.Regular (g.discrepancy W) g.slack (g.σ⁻¹ ^ 2)

namespace Ready

variable {g W p y} (h : g.Ready)
include h

theorem tune (e) : (g.test e).Valid B.toRig B.ρ (B.I.q e) g.σ g.M g.w e :=
  h.calm.good.fits.test e

theorem flip (e) (s : Slot) : g.atlas.flip (s.enc e) = (g.test e).flip s :=
  ((h.tune e).flip s).symm

section
variable (hw : g.Band W) (ht : g.model.Tracks g.w B.m W p y)
include hw ht

theorem exactPole (i) :
    dist (g.tips W p (g.exactFar W p) i .future).pole (g.tips W p (g.exactFar W p) i .past).pole ≤
      (g.w.L i)⁻¹ / 3 := by
  by_cases hi : i = 0
  · subst i
    have he (s) : (g.tips W p (g.exactFar W p) 0 s).pole = g.pole (g.middle W p) s := by
      rw [← show Slot.near.enc ⟨s, 0⟩ = 0 from by simp [Edge.near]]
      refine (congrArg Tip.pole (g.tips_eq W p _ ⟨s, 0⟩ .near)).trans ?_
      exact h.calm.central hw ht.box s
    rw [he, he]
    exact h.precise.center _ (g.middle_ok ht.box) rfl ht.center
  · rw [sew (fun i s => (g.tips W p (g.exactFar W p) i s).pole) _ hi, dist_self]
    · exact div_nonneg (inv_pos.mpr (g.L_pos _)).le (by norm_num)
    · intro e n
      rw [tips_eq, tips_eq]
      exact (h.calm.sew hw ht.box e).1

theorem transfer : ∀ i s,
    dist (g.tips W p (g.exactFar W p) i s).pole (g.tips W p y i s).pole ≤ (g.w.L i)⁻¹ / 3 := by
  have hl (x y : Tip D.d) : dist x.pole y.pole ≤ dist x y := by
    rw [Prod.dist_eq]
    apply le_max_of_le_right
    rw [Prod.dist_eq]
    exact le_max_left ..
  refine allEnds fun e s => (hl ..).trans ?_
  simp only [tips, Atlas.tips, Slot.edge]
  have hb := h.calm.read (g.usual hw ht.box e (g.exactFar W p e)) (g.usual hw ht.box e (y e))
  rw [dist_arg, dist_self, max_eq_right dist_nonneg] at hb
  refine (dist_le_pi_dist ..).trans (hb.trans ((mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (g.tax_pos _).le _)).trans (h.precise.local_error _ _)))
  rw [dist_eq_norm_sub]
  exact ht.state e

theorem matched : g.atlas.Matched B.toRig g.w g.δ W p (g.tips W p y) := by
  have hl (e) : g.Laws e (g.localInput W p y e) :=
    h.calm.laws _ _ (h.calm.input (g.usual hw ht.box ..))
  constructor
  · apply allEnds
    intro e s
    rw [tips_eq, access, ← (h.tune e).site, ← g.localW W p y e s]
    exact (hl e).column h.calm.good rfl s
  · apply allEnds
    intro e s
    rw [tips_eq]
    exact (hl e).bound s
  · apply allEnds
    intro e s
    rw [tips_eq, h.flip, g.atlasRatio W p y, Atlas.wish, Slot.edge]
    exact (hl e).hits.1 s
  · apply allEnds
    intro e s
    rw [g.atlasRatio W p y]
    exact (hl e).ratio s
  · refine across (fun i s => (g.atlas.rays B.toRig g.w p (g.tips W p y) i s).2) ?_
    intro e
    simp only [Atlas.rays, tips_eq, h.flip, g.atlasRatio W p y]
    exact (hl e).hits.2
  · intro i
    rw [← dist_eq_norm_sub]
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add
      ((dist_comm ..).le.trans (h.transfer hw ht i .future))
      (h.exactPole hw ht i)) (h.transfer hw ht i .past)).trans ?_)
    exact le_of_eq (by ring)

end

theorem plays : g.atlas.Plays B.toRig g.w g.δ := by
  constructor
  · apply allEnds
    intro e s
    rw [access, ← (h.tune e).site]
    exact (h.tune e).certified s
  · apply allEnds
    intro e s
    rw [access, atlasAxis, ← (h.tune e).site]
    exact (h.tune e).axes s
  · intro e x y hx hy
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, g.readCost]
    exact h.calm.read hx hy
  · intro W p y hw ht
    exact h.matched hw ht

theorem bounds :
    g.model.Bounds g.w B.m B.k g.δ (g.M/g.σ) B.ρ (g.σ⁻¹ ^ 2) B.ρ := by
  have hc : 1 ≤ g.M/g.σ := (one_le_div g.sig).mpr (g.small.trans g.high)
  refine ⟨h.calm.good.scale_pos, h.calm.good.monotone, ?_, ?_, ?_, ?_, ?_, h.regular⟩
  · exact fun _ _ hx hm => (h.calm.decay hx hm).trans (mul_le_mul_of_nonneg_right
      ((pow_le_one₀ g.sig.le g.small).trans hc) (pow_pos B.rate _).le)
  · intro e x y hx hy hm he
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
    exact (h.calm.trueLip hx hy hm he).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (g.eps_pos _).le hc) dist_nonneg)
  · intro e x y hx hy
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
    exact h.calm.lip hx hy
  · intro e x y hx hy
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, g.readCost]
    have hl (x y : Tip D.d) : dist x.level y.level ≤ dist x y := by
      rw [Prod.dist_eq]
      apply le_max_of_le_right
      rw [Prod.dist_eq]
      apply le_max_of_le_right
      rw [Prod.dist_eq]
      exact le_max_right ..
    refine le_trans ((dist_pi_le_iff dist_nonneg).mpr ?_) (h.calm.read hx hy)
    exact fun s =>
      (hl (g.read e x s) (g.read e y s)).trans (dist_le_pi_dist ..)
  · intro x y hx hy
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, g.readCost]
    exact h.guarded.lip hx hy

end Ready
end Stage

namespace Study

variable (B)

theorem ready : ∀ᶠ g in B.late, g.Ready := by
  filter_upwards [B.calm, B.precise, B.guarded, B.regular] with _ hc hp hg hr
  exact ⟨hc, hp, hg, hr⟩

/-- Good page for the construction. -/
def PageOK (k : ℕ) := ∀ᶠ w in songs B.t (B.page k).J, (@Stage.mk _ _ B k w).Ready

theorem pageOK : ∃ k, B.PageOK k := (late_iff.mp B.ready).exists

theorem valid_atlas {k : ℕ} (h : B.PageOK k)
    (hm : ((B.atlas k).model B.toRig).Playable B.m B.t (B.page k).J (B.page k).δ)
    (ha : (B.atlas k).Playable B.toRig (B.page k).δ) :
    (B.atlas k).Valid B.toRig := by
  have hs := (B.valid.page k).pos
  have hc := one_pos.trans_le (B.valid.page k).one
  have hd : 0 < (B.page k).δ := div_pos (pow_pos hs _) hc
  unfold PageOK at h
  refine ⟨B.valid.ideal.frame, fun _ => rfl, ?_, _, hd, ha, h.mono (fun _ h => h.plays)⟩
  refine ⟨B.valid.place, ?_, _, hd, hm, _, div_pos hc hs, _, B.valid.decay.rate,
    _, pow_pos (inv_pos.mpr hs) 2, _, B.valid.decay.rate, h.mono (fun _ h => h.bounds)⟩
  obtain ⟨H, hh⟩ := B.valid.bounded
  exact ⟨H, .of_forall fun _ _ => hh _ _ _⟩

end Study
end OAI.MathematicalPhysics.NewtonianGravity.One.Match
