module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Ibis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# A red stint

Ch: travel at the slow poles. We need estimates starting just where
we are, even with unbounded duration. The spine lemma
`red_before` says we really are limiting on red throughout any
red stint except near the right end. So fixed-block estimates
pass through the whole stint with no significant loss.

* `Sepia`, `SepiaAPI`: the generic sheet sees pole-controlled
  rates on an appropriate block, and the detuned sheet converges.
* `roll`: mechanism for extending over the stint up to bounded
  final length.
* `Pool`, `Hull.lower`, `Hull.fade`: on a red block the
  moving-sheet defect contracts normally backward. Indeed at
  fixed input angle its differential limits to the sheet normal
  differential on the red sheet; the exact ray stays a bounded
  time within a tube in this limit. And zero input defect gives
  zero output defect. Thus on any Beats run limiting on red,
  the defect at left either pays the dust error or is estimated
  by the normal rate for the whole interval.
* Frequency discount (`red_price` etc.) and provisioning all
  the reel data for live trials (`CabinAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar
open Ultra Param Code Set Filter Geometry Bichar
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display generic factory)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Portrait of the red limit -/

def flush (S t : ℝ) := Real.exp (t / S)
def floorRate (S t : ℝ) := Real.exp (1.2 / S * t)
def normalRate (S t : ℝ) := Real.exp (-(0.8 / S * t))

/-- A reference fixed block, length `W`. We give the estimates in
terms of flight *from the right end*. -/
structure FrameRate (S W : ℝ) (g : Met) (H : Sheet) : Prop where
  pos : 0 < W
  frequency (t x) (hx : rad x = 1) :
    rad (ray g t (H.phase t x) (t-W)).2 ∈ Ioo (flush S W) (floorRate S W)
  normal (t x) (hx : rad x = 1) :
    ‖H.normal g t x (t-W)‖ < normalRate S W / 4

def Silhouette (P : ℝ) (g : Met) (H : Sheet) : Prop :=
  H.Valid g ∧ H.Periodic g P

section
variable [Cal.Device] [Bench] [Stock] [Venue]

def tint [UIdx] (τ : Trial) := (bay τ).shell.sheet

variable [Built] [Stone]

structure Sepia (W : Hy ℝ) : Prop where
  std : Std YY W
  block : Ev (FrameRate Splan W sky.g sky.H)

variable [Cal.Program]

class SepiaAPI : Prop where
  sepia : ∃ W : Hy ℝ, Sepia W
  sheet [Scale] {τ : Hy Trial} : Trial.Live τ → Ev (Silhouette cal.P (bay τ).i (tint τ))
  limit [Scale] {τ : Hy Trial} : Trial.Live τ →
    Ev (TendsCOn 1 (onFiber YY) (fun _ : UIdx => (tint τ).state) sky.H.state
      {v | rad v.2 = 1})

end

section
open Geometry.Sheet

lemma plan {κ k Q : ℝ} (pos : 0 < κ)
    (near : |κ⁻¹ + 1/2 - Q| < 0.25)
    (hi : k < κ + 0.02*κ^2) (large : 100 ≤ Q) :
    0 < Q ∧ Q⁻¹ < κ ∧ k < 1.2 / Q ∧ 0.8 / Q ≤ 0.89 * κ := by
  have pq : 0 < Q := by linarith only [large]
  obtain ⟨l, h⟩ := abs_lt.mp near
  have lo : Q⁻¹ < κ := (inv_lt_comm₀ pq pos).mpr (by linarith only [h])
  have bound : κ ≤ 1 := by simpa using (le_inv_comm₀ pos one_pos).mpr (by linarith only [l, large])
  refine ⟨pq, lo, hi.trans ?_, by rw [div_eq_mul_inv]; linarith only [lo, pos]⟩
  have z : 1.02 * Q < 1.2 / κ := by rw [div_eq_mul_inv]; linarith only [l, large]
  rw [lt_div_iff₀ pos] at z
  rw [lt_div_iff₀ pq]
  nlinarith only [z, mul_le_mul_of_nonneg_right bound (mul_pos pq pos).le]

lemma decay_half {F : Score} (d : Decay (-1) F) :
    ∀ᶠ W in atTop, ∀ t x, rad x = 1 → F t x (t-W) < 1/4 := by
  obtain ⟨w, k⟩ := d (1/5) (by norm_num)
  filter_upwards [eventually_ge_atTop w] with _ l t x hx
  exact (k _ _ _ hx (by linarith only [l])).trans_lt (by norm_num)

lemma frame_block [PoleAPI] [BasinAPI] {H : Sheet} {g : Met} {P κ k Q : ℝ}
    {a : ℕ} {b : V 2} {src sink : ℝ → V 3}
    (p : H.Pole g P a src sink κ b k) (m : H.Gentle g (-1) κ)
    (near : |κ⁻¹ + 1/2 - Q| < 0.25) (large : 100 ≤ Q) :
    ∃ W, FrameRate Q W g H := by
  obtain ⟨_, lo, hi, z⟩ := plan p.numbers.valid.κ_pos near p.numbers.k_hi large
  apply Eventually.exists (f := atTop)
  filter_upwards [decay_half (p.laws.decay_mult lo), decay_half (p.laws.decay_mult_inv hi),
    decay_half (m.gentle_normal (.inl rfl) p.valid p.periodic), eventually_gt_atTop 0]
    with W L U N w
  refine ⟨w, fun t x hx => ?_, fun t x hx => ?_⟩
  · have a := L t x hx
    have b := U t x hx
    have c := rad_pos_iff.mpr (p.valid.lives t x (t-W)).finish.2
    simp only [Pi.mul_apply, exponential, Sheet.m, mult, phase_snd, p.valid.unit,
      one_div, Pi.inv_apply, inv_inv] at a b
    constructor
    · rw [show -Q⁻¹ * (t-W-t) = W/Q by ring, ← div_eq_mul_inv] at a
      exact (div_lt_one c).mp (a.trans (by norm_num))
    · rw [show t-W-t = -W by ring, mul_neg, Real.exp_neg, ← div_eq_inv_mul] at b
      exact (div_lt_one (Real.exp_pos _)).mp (b.trans (by norm_num))
  · have h := N t x hx
    simp only [Pi.mul_apply, weight] at h
    rw [show -1 * (t-W-t) = W by ring] at h
    rw [normalRate, Real.exp_neg, div_eq_mul_one_div, lt_inv_mul_iff₀ (Real.exp_pos _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right z w.le)) (norm_nonneg _)) h

end

section
open Stab (KitLane Channel ChannelOK labEnv)

theorem makeSepiaAPI [Cal.Device] [Bench] [Stock] [Venue] [Built] [Stone] [Sky] [Cal.Program]
    [Scope] [Display] [Channel] [Cal.CoreSeed] [Cal.SiteCore] [Cal.SiteData]
    [Cal.HeaderStrong] [Cal.HeaderFace] [KitLane] [Cal.Fork] [Cal.CoreSeedOK] [Cal.DeviceOK]
    [ChannelOK] [Sheet.PoleAPI] [Sheet.BasinAPI] :
    SepiaAPI where
  sepia := by
    have q : Std YY Splan := by upar
    have s := (q.map₂ Sky.std (fun Q d W => FrameRate Q W d.g d.H))
    have a : Ev (100 ≤ Splan ∧ (S:ℝ)⁻¹ ≤ 0.25) := by upar
    have v : Ev (∃ W, FrameRate Splan W sky.g sky.H) := by
      filter_upwards [KitLane.now, a] with _ t a
      have h := t.base.surface.header
      exact frame_block h.pole h.gentle (h.front.planned.trans_le a.2) a.1
    obtain ⟨_, b, c⟩ := s.ev_exists.mp v
    exact ⟨_, b, c⟩
  sheet h := by
    filter_upwards [KitLane.ticket h.tiny] with _ t
    rw [← t.site_period]
    exact ⟨t.surface.header.pole.valid, t.surface.header.pole.periodic⟩
  limit h := by
    filter_upwards [KitLane.family h.tiny, show Ev (1 ≤ graphG) by upar] with _ t n
    exact fun x hx => ((t.base.surface.header.faceConvergence' t.strong).sheet x hx).of_le
      (show 1 ≤ (graphG : WithTop ℕ∞) by exact_mod_cast n)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeSepiaAPI
end

/-! ## Block mechanism -/

lemma add_brief {W : Hy ℝ} (h : Lim W) (s : Hy ℝ) : Brief s (s+W) := by
  simpa [Brief] using h

private lemma roll_stop {l r W : ℝ} (le : l ≤ r) (w : 0 < W) (p : ℝ → Prop) (h : p l) :
    ∃ x ∈ Icc l r, p x ∧ (x+W ≤ r → ¬p (x+W)) := by
  let A := {x ∈ Icc l r | p x}
  obtain ⟨x, m, a⟩ := exists_lt_of_lt_csSup
    (show A.Nonempty from ⟨l, ⟨le_rfl, le⟩, h⟩) (sub_lt_self _ w)
  refine ⟨x, m.1, m.2, fun b e => (sub_lt_iff_lt_add.mp a).not_ge (le_csSup ?_ ?_)⟩
  · exact ⟨r, fun _ m => m.1.2⟩
  · exact ⟨⟨m.1.1.trans (le_add_of_nonneg_right w.le), b⟩, e⟩

variable {l r s t W : Hy ℝ}

lemma roll (le : Ev (l ≤ r)) (w : Ev (0 < W)) (sw : Lim W)
    (p : Hy (ℝ → Prop))
    (h : Ev (p l))
    (k : ∀ x : Hy ℝ, Ev (x ∈ Icc l r) → Ev (x+W ∈ Icc l r) → Long (x+W) r →
      Ev (p x) → Ev (p (x+W))) :
    ∃ x : Hy ℝ, Ev (x ∈ Icc l r) ∧ Brief x r ∧ Ev (p x) := by
  obtain ⟨x, e⟩ := ev_exists.mp (filter_all _ => roll_stop ¡le ¡w p ¡h)
  refine ⟨x, e.left, (brief_or e.left.right).resolve_right (fun g => ?_), e.right.left⟩
  have a := (add_brief sw x).symm.long g
  have b : Ev (x+W ∈ Icc l r) :=
    filter_all _ => ⟨(¡e).1.1.trans (le_add_of_nonneg_right (¡w).le), ¡(a.le)⟩
  exact ev_not.mp ((ev_imp.mp e.right.right) a.le) (k x e.left b a e.right.left)

/-! ## Block frequency transfer -/

def Chroma (Q : ℝ) (l r : ℝ) (f : Track) : Prop :=
  rad (f r).2 ≤ rad (f l).2 * Real.exp (-(r-l)/Q) ∧
    rad (f l).2 ≤ rad (f r).2 * Real.exp (1.2/Q * (r-l))

section
variable {Q l r s W : ℝ} {f : Track}

lemma Chroma.refl : Chroma Q l l f := by simp [Chroma]

lemma Chroma.trans (a : Chroma Q l s f) (b : Chroma Q s r f) : Chroma Q l r f := by
  refine ⟨b.1.trans ((mul_le_mul_of_nonneg_right a.1 (Real.exp_pos _).le).trans ?_),
    a.2.trans ((mul_le_mul_of_nonneg_right b.2 (Real.exp_pos _).le).trans ?_)⟩ <;>
    rw [mul_assoc, ← Real.exp_add] <;>
    exact le_of_eq (by ring_nf)

lemma Chroma.make (p : 0 < rad (f (s+W)).2)
    (h : rad (f s).2 / rad (f (s+W)).2 ∈ Ioo (flush Q W) (floorRate Q W)) :
    Chroma Q s (s+W) f := by
  rw [Chroma, add_sub_cancel_left, neg_div, Real.exp_neg, ← div_eq_mul_inv]
  refine ⟨(le_div_iff₀' (Real.exp_pos _)).mpr ((le_div_iff₀ p).mp h.1.le),
    (div_le_iff₀' p).mp h.2.le⟩
end

variable {f : Hy Track}

/-- With YY losses; uses norm instead of Euclidean norm. -/
def Tint (l r : Hy ℝ) (f : Hy Track) : Prop :=
  f.freq r ≲[ly] f.freq l * Real.exp (-(r-l)/Splan) ∧
  f.freq l ≲[ly] f.freq r * Real.exp (swell * (r-l))

lemma Tint.trans (h : Tint l s f) (g : Tint s r f) : Tint l r f :=
  ⟨join_exp g.1 h.1 (.of_forall (by intro; ring)), join_exp h.2 g.2 (.of_forall (by intro; ring))⟩

lemma Tint.of (h : Ev (Chroma Splan l r f)) : Tint l r f := by
  have c (s : Hy ℝ) : rad (f s).2 ≐[ly] f.freq s :=
    ⟨(ly).of_bound (radCompare (f s).2).1, (ly).of_bound (radCompare (f s).2).2⟩
  exact ⟨(c r).2.trans ((Budget.Bound.of_le (.of_forall (rad_nonneg _)) h.left).trans
    ((c l).1.mul (.refl _))),
    (c l).2.trans ((Budget.Bound.of_le (.of_forall (rad_nonneg _)) h.right).trans
    ((c r).1.mul (.refl _)))⟩

lemma Tint.brief (b : Brief s r) (h : f.freq r ≐[ly] f.freq s) : Tint s r f := by
  refine ⟨?_, ?_⟩
  · have e : Lim (-(r-s)/Splan) := by
      simp only [div_eq_mul_inv]
      simpa only [one_mul] using b.lim.neg.mul (show Std YY Splan⁻¹ by upar).level_bound
    ugrow [h, Bill.exp_ge e]
  · have e : Lim (swell * (r-s)) := by
      simpa only [one_mul] using (show Std YY swell by upar).level_bound.mul b.lim
    ugrow [h, Bill.exp_ge e]

lemma rate_cap (ls : Ev (l ≤ s)) : Ev (normalRate Splan (s-l) ≤ 1) :=
  filter_all _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg ¡(show Ev (0 ≤ 0.8/Splan) by upar) (sub_nonneg.mpr ¡ls)))

lemma rate_trim (b : Brief s r) :
    normalRate Splan (s-l) ≲[ly] normalRate Splan (r-l) := by
  have h : Lim (-(0.8/Splan * (r-s))) := by
    apply Budget.Bound.neg
    simpa only [one_mul] using (show Std YY (0.8/Splan) by upar).level_bound.mul b.lim
  unfold normalRate
  have k := (Budget.Bound.refl (Real.exp (-(0.8/Splan * (s-l))))).mul (Bill.exp_ge h)
  simp only [mul_one, ← Real.exp_add] at k
  refine k.trans (.of_ev_eq (.of_forall ?_))
  intro; ring_nf

lemma absorb_step {d : Dust} {a x y : Hy ℝ} (large : ¬ d.Has a)
    (pa : Ev (0 ≤ a)) (sm : Ev (a ≤ x)) (low : d.Has (max 0 (x-y/2))) :
    Ev (x ≤ y) := by
  by_contra e
  refine large ((low.add low).of_le pa ?_)
  filter_upwards [ev_not.mpr e, sm] with _ e s
  linarith only [e, s, le_max_right 0 (x-y/2)]

section
variable [Cal.Device]

lemma View.block {u v : Hy Sight} {i : Hy ℤ} (a : View s f i u) (b : View (s+W) f i v)
    (w : Std YY W) :
    Ev (u.t = v.t - W) := by
  apply Close.eq (d := .fine) _ a.st (by ustd [b.st, w])
  refine a.time.close.symm.trans (b.time.close.val.congr (.of_forall ?_))
  intro
  congr 1
  ring

lemma read_red [Built] [Bench] [Stock] [Venue] [Stone] [Sky] {v : Hy Sight}
    (red : Ev (v.Red sky)) :
    Ev (v.e = sky.H.phase v.t (angle v.e.1)) :=
  filter_all _ => ((¡Sky.firm).valid.defect_eq_zero ..).mp ¡red

section
variable [Built] [Bench] [Stock] [Venue] [Stone] [Scope]
    [Cal.Program] [Sky] [Scale] {τ : Hy Trial} {d : Dust}

namespace Hull
variable (h : Hull τ) (k : Sepia W) (q : Beats (h.medium l) d l r f)
include h k q

lemma chroma (hs : Ev (s ∈ Icc l r)) (ht : Ev (s+W ∈ Icc l r)) (R : Red (s+W) f) :
    Ev (Chroma Splan s (s+W) f) := by
  obtain ⟨i, v, b, n⟩ := R
  obtain ⟨u, a⟩ := (h.floats_of q).also b hs (add_brief k.std.level_bound s).symm
  have x := h.freq q ht hs b a
  have p : Std YY Splan := by upar
  suffices c : Ev (rad (f s).2 / rad (f (s+W)).2 ∈ Ioo (flush Splan W) (floorRate Splan W)) from
    filter_all _ => Chroma.make (rad_pos_iff.mpr ¡(q.nz ht)) ¡c
  refine x.mem_of_interior (by ustd [Sky.std, a.std, b.std]) (by ustd [p, k.std]) ?_
  filter_upwards [k.block, read_red n, a.block b k.std] with _ K r t
  rw [r, t, interior_Ioo]
  exact K.frequency _ _ (rad_angle _)

lemma pay [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI] (m : Mid l r f none) :
    Tint l r f := by
  obtain ⟨x, hx, b, c⟩ := roll q.follows.le (k.block.mono FrameRate.pos) k.std.level_bound
    (fun x => Chroma Splan l x f) (.of_forall Chroma.refl) (by
      intro x hx hw g e
      have red := (h.floats_of q).red_before m hw.left g
      exact filter_all _ => (¡e).trans ¡(h.chroma k q hx hw red))
  exact (Tint.of c).trans (.brief b (q.step hx q.right b).freq)

end Hull
end

section
attribute [local instance] makeStone
variable [Built] [Bench] [Stock] [Venue] [Display] [Scope] [Cal.Program]
    [Sky] [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI] [SepiaAPI]

lemma Leaf.cabin [Scale] {τ : Hy Trial} (h : Leaf τ) : Cabin τ := by
  obtain ⟨W, k⟩ := SepiaAPI.sepia
  exact {
    toHull := h.toHull
    raw := fun m => (h.sharp m).toRaw
    offset := h.offset
    red_price := fun q m => (h.pay k (h.beats q) m).1
    red_floor := fun q m => (h.pay k (h.beats q) m).2
  }

theorem makeCabinAPI [Colors] [Imprint] [Bindery] : CabinAPI where
  cabin h := (Bindery.leaf h).cabin
  mint := Imprint.mint

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeCabinAPI

end
end

/-! ## Normal price -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma lip {f₀ f : Hy (E → F)} {x₀ x y : Hy E} {C : Hy ℝ}
    (p : Ev (TendsCAt 1 (onFiber YY) @f f₀ x₀))
    (a : Bud x₀ x) (b : Bud x₀ y)
    (s : Std YY C) (h : Ev (‖fderiv ℝ f₀ x₀‖ < C)) :
    Ev (‖f y - f x‖ ≤ C * ‖y-x‖) := by
  apply (fiber_ev YY).mp
  filter_upwards [p, a.fiber, b.fiber, s.fiber_eq, h] with _ p a b s h
  obtain ⟨I, hi, N, hn, g⟩ := mem_prod_iff.mp
    ((p.eventually_contDiffAt (k := 1) le_rfl (by simp)).and
      (((p.fderiv_right (by simp : (0 : WithTop ℕ∞)+1 ≤ 1)).tendsto.norm).eventually
        (gt_mem_nhds h)))
  obtain ⟨r, pos, m⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [hi, a (Metric.ball_mem_nhds _ pos), b (Metric.ball_mem_nhds _ pos), s]
    with i hi a b s
  rw [s]
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (g (a := (i, z)) ⟨hi, m hz⟩).1.differentiableAt (by simp))
    (fun z hz => (g (a := (i, z)) ⟨hi, m hz⟩).2.le) a b

lemma lip_close {f₀ f : Hy (E → F)} {x₀ x y : Hy E} {d : Dust}
    (p : Ev (TendsCAt 1 (onFiber YY) @f f₀ x₀)) (s : Std YY f₀)
    (a : Bud x₀ x) (k : Close d y x) :
    Close d (f y) (f x) := by
  let c : Hy ℝ := ‖fderiv ℝ f₀ x₀‖ + 1
  have sc : Std YY c := by unfold c; ustd [s, a.std]
  have v := lip p a (a.join k.fine) sc (.of_forall (lt_add_one _))
  exact (k.val.mul sc.level_bound).of_le (.of_forall (norm_nonneg _))
    (v.mono fun v => v.trans_eq (mul_comm ..))

end

open Geometry.Sheet

lemma phase_state (v : Phase) : toPhase (angle v.1) (toState v) = v := by
  simp only [toPhase, toState, angle_angle, rad_smul_angle, Prod.mk.eta]

section
open SmoothBranching.Extensions
variable {I : Type} {L : Filter I} {H : I → Sheet} {H₀ : Sheet}
    (h : TendsCOn 1 L (fun i => (H i).state) H₀.state {v | rad v.2 = 1})
    {T : I → ℝ} {t : ℝ} (q : Tendsto T L (𝓝 t))
include h q

lemma defect_limit {v : Phase} (p : v.1 ≠ 0) :
    TendsCAt 1 L (fun i => (H i).defect (T i)) (H₀.defect t) v := by
  have a : ContDiffAt ℝ 1 toState v :=
    ((contDiffAt_rad p).comp v contDiffAt_fst).prodMk contDiffAt_snd
  have b : ContDiffAt ℝ 1 (fun y : Phase => angle y.1) v :=
    (contDiffAt_angle p).comp v contDiffAt_fst
  exact (a.tendsCAt.prodMk (((tendsCAt_const q).prodMk b.tendsCAt).andThen
    (h _ (rad_angle _)))).andThen (contDiffAt_fst.sub contDiffAt_snd).tendsCAt

def testN (g : Met) (H : Sheet) (s : ℝ) (x : V 3) (t : ℝ) (z : ℝ × V 3) :=
  H.defect t (pRay g s (toPhase x z) t)

lemma normal_limit {G : I → Met} {g : Met} {X : I → V 3} {x : V 3} {S : I → ℝ} {s : ℝ}
    (m : TendsCAt 1 L (fun i => inputs (pRay (G i))) (inputs (pRay g)) (s, H₀.phase s x, t))
    (p : (pRay g s (H₀.phase s x) t).1 ≠ 0)
    (a : Tendsto S L (𝓝 s)) (b : Tendsto X L (𝓝 x)) (n : x ≠ 0) :
    TendsCAt 1 L (fun i => testN (G i) (H i) (S i) (X i) (T i))
      (testN g H₀ s x t) (H₀.state (s, x)) := by
  have f : TendsCAt 1 L (fun i => toPhase (X i)) (toPhase x) (H₀.state (s, x)) :=
    ((tendsCAt_const b).prodMk contDiffAt_id.tendsCAt).andThen
      (((contDiffAt_snd.fst.smul ((contDiffAt_angle n).comp _ contDiffAt_fst)).prodMk
        contDiffAt_snd.snd).tendsCAt)
  exact (((tendsCAt_const a).prodMk (f.prodMk (tendsCAt_const q))).andThen m).andThen
    (defect_limit h q p)

end

lemma Echo.state {g P H} (s : Silhouette P g H) (t : ℝ) (x : V 3) (i : ℤ) :
    H.state (t-i*P, x) = H.state (t, x) := by
  have p : Function.Periodic (fun t => H.state (t, x)) P :=
    fun t => congrArg (fun k : Sheet => k.state (t, x)) s.2.sheet
  exact (p.int_mul i).sub_eq _

lemma Echo.defect {g P H} (s : Silhouette P g H) (t : ℝ) (e : Phase) (i : ℤ) :
    H.defect (t-i*P) e = H.defect t e := by rw [Sheet.defect, Echo.state s]; rfl

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]
    {u v : Hy Sight} {i : Hy ℤ}

omit [Built] [Bench] [Stock] [Venue] [Stone] in
lemma View.bud (h : View t f i v) :
    Bud v.t (t-i*cal.P) ∧ Bud v.e (f.dir t) :=
  ⟨.join (.refl h.st) h.time.close, .join (.refl h.se) h.dir⟩

structure Pool (t : Hy ℝ) (e : Hy Phase) (i : Hy ℤ) (v : Hy Sight) : Prop where
  time : Bud v.t (t-i*cal.P)
  dir : Bud v.e e
  red : Ev (v.Red sky)

variable [Sky]

namespace Pool
variable {e : Hy Phase} (p : Pool t e i v)
include p

lemma nonzero : Ev (v.e.1 ≠ 0) := by
  filter_upwards [read_red p.red, Sky.firm] with _ a g
  rw [a]; exact g.valid.phase_ne _ _

lemma center : Bud (angle v.e.1) (angle e.1) :=
  p.dir.fst.map (.const _) (p.nonzero.mono fun z => (contDiffAt_angle (k := 0) z).continuousAt)

end Pool

variable [Cal.Program] [SepiaAPI] [Scale] {τ : Hy Trial}

/-- In the moving frame, the sheet state at the input. -/
lemma water (h : Trial.Live τ) {x x₀ : Hy (V 3)} {t₀ : Hy ℝ}
    (a : Bud t₀ t) (b : Bud x₀ x) (unit : Ev (rad x₀ = 1)) :
    Bud (sky.H.state (t₀, x₀)) ((tint τ).state (t, x)) := by
  apply Bud.make (by ustd [Sky.std, a.std, b.std])
  filter_upwards [SepiaAPI.limit h, unit, a.fiber, b.fiber] with _ k u a b
  have z := (k (t₀, x₀) u).tendsto.comp (tendsto_id.prodMk (a.prodMk_nhds b))
  simp only [Function.comp_def, id_eq] at z
  exact z

namespace Pool
variable {e : Hy Phase} (p : Pool t e i v)
include p

omit [Sky] [SepiaAPI] [Cal.Program] [Scale] in
lemma z : Bud (sky.H.state (v.t, angle v.e.1)) (toState e) :=
  Bud.rename ((p.dir.fst.map_const continuous_rad).prod p.dir.snd)
    (p.red.mono fun r => sub_eq_zero.mp r)

lemma w (h : Trial.Live τ) :
    Bud (sky.H.state (v.t, angle v.e.1)) ((tint τ).state (t-i*cal.P, angle e.1)) :=
  water h p.time p.center (.of_forall (rad_angle _))

lemma defect (h : Trial.Live τ) : Dim ((tint τ).defect t e) := by
  apply Dim.of_norm
  refine (((p.z.limit.trans (p.w h).limit.symm).val).congr ?_).tiny
  filter_upwards [SepiaAPI.sheet h] with _ s
  rw [← Echo.defect s _ _ i]; rfl

lemma close (h : Trial.Live τ) {d : Dust} {e' : Hy Phase} (k : Close d e' e) :
    Close d ((tint τ).defect t e') ((tint τ).defect t e) := by
  have z : Close d ((tint τ).defect (t-i*cal.P) e') ((tint τ).defect (t-i*cal.P) e) := by
    refine lip_close (f₀ := sky.H.defect v.t) ?_ (by ustd [Sky.std, p.time.std]) p.dir k
    exact filter_all _ => defect_limit ¡(SepiaAPI.limit h) ¡(p.time.fiber) ¡(p.nonzero)
  refine z.val.congr ?_
  filter_upwards [SepiaAPI.sheet h] with _ s
  rw [Echo.defect s, Echo.defect s]

end Pool

variable [Scope]

namespace Hull
variable (h : Hull τ)
include h

omit [Sky] [SepiaAPI] in
lemma flow :
    Ev (TendsCOn 1 (onFiber YY) (fun _ : UIdx => inputs (pRay (bay τ).i)) (inputs (pRay sky.g))
      (throughSet sky.g (tube 0.1327))) :=
  filter_all _ => (plus_of_tends (¡(h.lite)).toBaseLimit
    (fun z hz => ((¡(h.metric)) z hz).of_le (by decide))).proj

variable (k : Sepia W) {d : Dust} (q : Beats (h.medium l) d l r f)
include k q

def depth [UIdx] (τ : Trial) (f : Track) (t : ℝ) : ℝ :=
  ‖(tint τ).defect t (f.dir t)‖

lemma lower (hs : Ev (s ∈ Icc l r)) (ht : Ev (s+W ∈ Icc l r)) (R : Red (s+W) f) :
    d.Has (max 0 (depth τ f s - normalRate Splan W / 2 * depth τ f (s+W))) := by
  have st := add_brief k.std.level_bound s
  obtain ⟨i, v, b, n⟩ := R
  obtain ⟨u, a⟩ := (h.floats_of q).also b hs st.symm
  have p : Pool (s+W) (f.dir (s+W)) i v := ⟨b.bud.1, b.bud.2, n⟩
  have join := (h.floats_of q).join ht hs b a
  have m : Pool s (f.dir s) i u := by
    refine ⟨a.bud.1, a.bud.2, ?_⟩
    filter_upwards [join, read_red n, Sky.firm] with _ j red g
    rw [Sight.Red, ← j.dir, red, g.valid.invariant, g.valid.defect_phase]
  have test : Ev (TendsCAt 1 (onFiber YY)
      (fun _ : UIdx => testN (bay τ).i (tint τ) (s+W-i*cal.P)
        (angle (f.dir (s+W)).1) (s-i*cal.P))
      (testN sky.g sky.H v.t (angle v.e.1) u.t)
      (sky.H.state (v.t, angle v.e.1))) := by
    filter_upwards [SepiaAPI.limit h.live, h.flow, p.time.fiber, p.center.fiber, m.time.fiber,
      join, read_red n, m.nonzero] with _ lim fl t x s j red z
    refine normal_limit lim s (fl _ ?_) ?_ t x (rad_pos_iff.mp (by rw [rad_angle]; norm_num))
    · rw [← red]; exact j.through.mono shell_sub
    · rwa [← red, j.dir]
  have sc : Std YY (normalRate Splan W / 2) := by
    ustd [show Std YY Splan by upar, k.std]
  have a' := lip test (p.w h.live) p.z sc (by
    filter_upwards [k.block, a.block b k.std] with _ k t
    rw [t]
    exact (k.normal _ _ (rad_angle _)).trans (by
      unfold normalRate; gcongr; norm_num))
  refine (m.close h.live (h.brief q i ht hs st.symm).2).symm.val.of_le
    (.of_forall (le_max_left ..)) ?_
  filter_upwards [a', SepiaAPI.sheet h.live] with _ a H
  rw [testN, testN, phase_state, ← Sheet.phase, H.1.invariant, H.1.defect_phase,
    sub_zero, Echo.defect H, Echo.state H] at a
  exact max_le (norm_nonneg _)
    ((sub_le_sub_left a _).trans (norm_sub_norm_le ..))

lemma fade (R : ∀ t : Hy ℝ, Ev (t ∈ Icc l r) → Red t f) :
    d.Has (depth τ f l) ∨ depth τ f l ≲[ly] normalRate Splan (r-l) := by
  refine or_iff_not_imp_left.mpr fun large => ?_
  have pa : Ev (0 ≤ depth τ f l) := .of_forall (norm_nonneg _)
  obtain ⟨x, hx, b, c⟩ := roll q.follows.le (k.block.mono FrameRate.pos) k.std.level_bound
    (fun x => depth τ f l ≤ normalRate Splan (x-l) * depth τ f x)
    (.of_forall (by simp [normalRate])) (by
      intro x hx hw _ e
      have u := h.lower k q hx hw (R _ hw)
      simp only [div_mul_eq_mul_div] at u
      have v := absorb_step large pa (filter_all _ => (¡e).trans (mul_le_of_le_one_left
        (norm_nonneg _) ¡(rate_cap hx.left))) u
      filter_upwards [v, e] with _ v e
      apply e.trans
      unfold normalRate at v ⊢
      refine (mul_le_mul_of_nonneg_left v (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc, ← Real.exp_add]
      exact le_of_eq (by ring_nf))
  obtain ⟨i, v, a, n⟩ := R _ hx
  have p : Pool x (f.dir x) i v := ⟨a.bud.1, a.bud.2, n⟩
  refine (Budget.Bound.of_le pa c).trans ?_
  simpa only [mul_one] using! (rate_trim (l := l) b).mul (p.defect h.live).norm.bound

end Hull

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
