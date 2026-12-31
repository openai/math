module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Uniform
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSolveAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Uniqueness
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveTurn
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveTimely
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Clearance
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr

/-! # From preparations to solutions -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Restoring the full equations

A reduced solution inherits the axis and bottom traces. In the thick-bottom
case its whole first jet on that face agrees with an existing solution (by
exterior agreement). At the scri bottom use tangentiality and the reduced
equation to get full equations. The constraint propagation theorem needs
also the intrinsic axis transport, which holds by construction of the trace. -/

public section

section
variable {e : ℝ} {l : Pt → ℝ} {s t : Pt → State} {p : Pt}

/-- Tangentiality of scri constraints. -/
private lemma scri_congr {S : Set Pt}
    (det : cw.Determines S) (hp : p ∈ S) (hw : p.w = 0)
    (ds : DifferentiableAt ℝ s p) (dt : DifferentiableAt ℝ t p)
    (he : EqOn s t S)
    (h : ScriAt e l s p) : ScriAt e l t p := by
  have agree : FirstAgree {i | i ≠ 3} e s t p :=
    ⟨he hp, fun L i hi => Axis.D_tangent det (fun _ => rfl) hp
      (L.differentiableAt.comp _ ds) (L.differentiableAt.comp _ dt)
      (fun _ hq => congrArg L (he hq)) i (fun _ => rfl) (fun h => (hi h).elim)⟩
  refine ⟨(he hp) ▸ h.good, ?_, ?_, (he hp) ▸ h.gauge⟩
  · intro i j hi hj
    rw [← agree.F_slot ⟨rfl, fun _ _ _ => rfl⟩ hi hj, h.curv i j hi hj]
  · intro j hj
    have a k (v : Row) (hv : v 3 = 0) : pair (nab e s p k) v = pair (nab e t p k) v := by
      have n i (hi : i ≠ 3) := agree.nab_slot k hi
      rw [pair, pair, hv, mul_zero, mul_zero, n 0 (by decide), n 1 (by decide), n 2 (by decide)]
    rw [← h.b j hj, B, B, he hp, a _ _ (by rw [State.Y_depth, hw]; simp),
      a _ _ (by rw [rc_3, State.Z_depth, hw]; simp)]

private lemma full_scri (ds : DifferentiableAt ℝ s p)
    (dl : DifferentiableAt ℝ l p) (hr : fderiv ℝ l p dw = 0)
    (red : ReducedAt e l s p) (h : ScriAt e l s p) : FullAt e l s p where
  good := h.good
  b := h.b
  a j hj := by
    rw [red.A_eq ds hj, h.b _ (by omega), ite_self, neg_zero]
  curv i j := by
    by_cases hi : i = 3
    · rw [hi, red.curv_radial ds dl hr]
    by_cases hj : j = 3
    · rw [F_comm, hj, red.curv_radial ds dl hr, neg_zero]
    exact h.curv i j hi hj

end

private lemma past {B : Box} (g : B.Good) :
    ∃ E : Box, E.Good ∧ B.base ⊆ E.set ∧ E.set ⊆ B.behind := by
  have gap v : B.bot v - 1 < B.bot v := sub_lt_self _ one_pos
  exact ⟨{ B with bot := fun v => B.bot v - 1, top := B.bot },
    ⟨g.time, fun v _ => gap v,
      fun v hv => (g.cd_bot v hv).mono fun _ h => h.sub contDiffAt_const, g.cd_bot⟩,
    fun p hp => ⟨hp.1.1, ⟨(gap p.v).le.trans hp.2.ge, hp.2.le⟩, hp.1.2.2⟩,
    fun _ hp => .inr hp.2.1.2⟩

/-- Subbox retaining the two incoming faces. -/
structure Inner (C B : Box) : Prop where
  good : C.Good
  lo : C.lo = B.lo
  bot : C.bot = B.bot
  subset : C.set ⊆ B.set

variable {C B : Box} {P : Problem} {f s t : Pt → State}

private lemma Inner.axis (i : Inner C B) : C.axis ⊆ B.axis :=
  fun _ hp => ⟨i.subset hp.1, hp.2.trans i.lo⟩
private lemma Inner.base (i : Inner C B) : C.base ⊆ B.base :=
  fun _ hp => ⟨i.subset hp.1, hp.2.trans (congrFun i.bot _)⟩
private lemma Inner.behind (i : Inner C B) : C.behind = B.behind := by
  unfold Box.behind; rw [i.lo, i.bot]

private lemma restore {r : ℝ} {n k : ℕ}
    (h : Pack B r P n f)
    (i : Inner C B)
    (eqv : IsEquiv s)
    (red : ∀ p ∈ C.set, ReducedAt P.e P.l s p)
    (hk : 2 ≤ k)
    (cd : ∀ p ∈ C.set, CD k s p)
    (agree : ∀ p ∈ C.set, ∀ᶠ q in 𝓝 p, q ∈ B.behind → s q = f q)
    (out : P.Out C s) :
    P.Solves k C s := by
  rw [← i.behind] at agree
  have ax : EqOn s (leftTrace B P) C.axis := fun p hp =>
    ((agree p hp.1).self_of_nhds (.inl hp.2.le)).trans (h.trace.left (i.axis hp))
  have base : EqOn s P.bot C.base := fun p hp =>
    ((agree p hp.1).self_of_nhds (.inr hp.2.le)).trans (h.trace.bot (i.base hp))
  have w := h.data.works
  have cl p (hp : p ∈ C.set) : CD 2 P.l p := h.data.l_two (i.subset hp)
  have rad p hp := w.lapse p (i.subset hp)
  have cs p hp := (cd p hp).lower hk
  have a p (hp : p ∈ C.axis) : AxisAt P.e P.l s p :=
    Axis.axis_congr (det_axis i.good) hp (cl p hp.1).diff
      (h.data.left_two (i.axis hp)).diff (cs p hp.1).diff
      ax.symm (h.data.axis (i.axis hp))
  have b p (hp : p ∈ C.base) : FullAt P.e P.l s p := by
    have cb : CD 1 P.bot p := (h.data.base_cd (i.base hp)).lower
      (by have := le_price (n+1); omega)
    rcases eq_or_ne B.bot 0 with hb | hb
    · have hc := i.bot.trans hb
      exact full_scri (cs p hp.1).diff (cl p hp.1).diff (rad p hp.1) (red p hp.1)
        (scri_congr (det_base i.good hc) hp (base_zero hc hp)
          cb.diff (cs p hp.1).diff base.symm (w.scri hb p (i.base hp)))
    · obtain ⟨_, g, sub, past⟩ := past i.good
      refine g.full_box (sub hp) (cl p hp.1).diff cb (cs p hp.1).pred
        (h.data.thick_base hb (i.base hp)).here.full ?_
      filter_upwards [h.trace.thick hb p (i.base hp), agree p hp.1] with _ hf hs hq
      rw [hs (past hq), hf]
  have full := Uniqueness.restore_box i.good.tidy i.good.time cl cs
    (fun p hp => w.inv p hp.2.2)
    (fun p hp => eqv p hp.2.2)
    rad red out (fun p hp => (a p hp).a) b
  exact
    { equiv := eqv
      cd := cd
      onSet := fun p hp =>
        { full := full p hp
          left := fun he => by rw [ax ⟨hp, he⟩]; exact Axis.psi ..
          bot := fun he => base ⟨hp, he⟩ } }

lemma unique (b : B.Good)
    (cl : ∀ p ∈ B.set, ContDiffAt ℝ 2 P.l p)
    (out : P.Out B s) (hs : P.Solves 2 B s) (ht : P.Solves 2 B t) :
    EqOn s t B.set := by
  have le : (1 : ℕ∞ω) ≤ 2 := by decide
  have base : EqOn s t B.base := fun p hp =>
    ((hs.onSet p hp.1).bot hp.2).trans ((ht.onSet p hp.1).bot hp.2).symm
  have axis := Axis.unique slab_axis (det_axis b)
    (fun p hp => cl p hp.1)
    (fun p hp => ⟨hs.cd p hp.1, (hs.onSet p hp.1).full.axisAt⟩)
    (fun p hp => ⟨ht.cd p hp.1, (ht.onSet p hp.1).full.axisAt⟩)
    (fun p hp => by rw [(hs.onSet p hp.1).left hp.2, (ht.onSet p hp.1).left hp.2])
    (fun _ hp hw => base (base_mem hp hw))
  exact Uniqueness.unique_box b.tidy (fun p hp => (cl p hp).of_le le)
    (fun p hp => (hs.cd p hp).of_le le)
    (fun p hp => (ht.cd p hp).of_le le)
    (fun p hp => (hs.onSet p hp).full.reduced ((hs.cd p hp).differentiableAt (by decide)))
    (fun p hp => (ht.onSet p hp).full.reduced ((ht.cd p hp).differentiableAt (by decide)))
    out axis base

end

/-! ## Driving the prepared solver

We allow a source: the reference field solves exactly with a given forcing,
and the sequence of preparants has unforced residual jets zero along both
faces while the sequence of sources has zero jets there too.
The solver then produces candidate fields solving exactly on any suitably
outflowing subbox where their respective forcings vanish.

For ordinary perturbation and smooth persistence all sources are zero.
For thin existence this would be circular (no reference solution), and
we will make essential use of the forcing. -/

@[expose] public section
open SmoothBranching

open Function (uncurry)

abbrev Param (P : Problem) := apParam P.e P.l
abbrev Res (P : Problem) := apRes P.e P.l

variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev JointParam (R : Y → Problem) := uncurry (Param ∘ R)
def JointRes (R : Y → Problem) (s : Y → Pt → State) :=
  fun y : Y × Pt => apLaw.resid ((Param ∘ R) y.1) (s y.1) y.2

def Packs (B : Box) (r : ℝ) (n : ℕ) (flag : Prop)
    (P : Problem) (f : Pt → State) : Prop :=
  Pack (B.grow r) r P n f ∧ (flag → ∀ j, Pack (B.grow r) r P j f)

/-- Sequence of problems and preparations converging jointly
to the reference problem and field. Request smoothness if `flag`. -/
structure Start (B : Box) (r : ℝ) (n : ℕ) (flag : Prop) (K : Set Y) (z : Filter ι)
    (R : Y → Problem) (s : Y → Pt → State)
    (P : ι → Y → Problem) (f : ι → Y → Pt → State) : Prop where
  compact : IsCompact K
  tidy : B.Tidy
  pos : 0 < r
  conv : Problem.Converges (n+1) z K B P R
  cf : StrongNear (n+1) z (fun i => uncurry (f i)) (uncurry s) (K ×ˢ B.set)
  packs : ∀ᶠ j in z ×ˢ 𝓝ˢ K, Packs B r n flag (P j.1 j.2) (f j.1 j.2)
  smooth : flag → ∀ x ∈ K ×ˢ B.set, ∀ᶠ j in z ×ˢ 𝓝 x,
    ContDiffAt ℝ ∞ (JointParam (P j.1)) j.2 ∧ ContDiffAt ℝ ∞ (uncurry (f j.1)) j.2

structure Anchor (B : Box) (R : Problem) (s : Pt → State) : Prop where
  inv : IsInv R.l
  equiv : IsEquiv s
  good : ∀ p ∈ B.set, (s p).Good p.w (R.l p)
  bot : B.bot ≠ 0 → ∀ p ∈ B.base, deriv B.bot p.v < (s p).speed p.w (R.l p)

/-- Companion of Start: a forcing term making the reference
field exact, together with a sequence of forcing terms
silent around both incoming faces. -/
structure Source (B : Box) (n : ℕ) (flag : Prop) (K : Set Y) (z : Filter ι)
    (R : Y → Problem) (s g₀ : Y → Pt → State) (g : ι → Y → Pt → State) : Prop where
  anchor : ∀ y ∈ K, Anchor B (R y) (s y)
  exact₀ : ∀ x ∈ K ×ˢ B.set, ∀ᶠ y in 𝓝 x, y.2 ∈ B.quadrant →
    Res (R y.1) (s y.1) y.2 = g₀ y.1 y.2
  conv : StrongNear n z (fun i => uncurry (g i)) (uncurry g₀) (K ×ˢ B.set)
  equiv : ∀ᶠ j in z ×ˢ 𝓝ˢ K, IsEquiv (g j.1 j.2)
  silent : ∀ᶠ i in z, ∀ x : Y × Pt, x.2 ∈ B.front ∪ B.bottom →
    uncurry (g i) =ᶠ[𝓝 x] fun _ => 0
  smooth : flag → ∀ x ∈ K ×ˢ B.set, ∀ᶠ j in z ×ˢ 𝓝 x,
    ContDiffAt ℝ ∞ (uncurry (g j.1)) j.2

/-- Proposed solution. Will succeed on inner boxes with
top outflow and no forcing. -/
structure Candidate (B : Box) (δ : ℝ) (k : ℕ) (flag : Prop)
    (P : Problem) (g u : Pt → State) : Prop where
  inv : IsInv P.l
  equiv : IsEquiv u
  good : ∀ p ∈ B.set, (u p).Good p.w (P.l p)
  smooth : flag → ∀ q ∈ (B.fatten δ).set, ContDiffAt ℝ ∞ u q
  solve {C : Box} : Inner C (B.grow δ) → P.Out C u → (∀ p ∈ C.set, g p = 0) →
    P.Solves k C u

variable {B : Box} {r : ℝ} {n k : ℕ} {flag : Prop}
  {K : Set Y} {z : Filter ι} {R : Y → Problem} {s g₀ : Y → Pt → State}
  {P : ι → Y → Problem} {f g : ι → Y → Pt → State}

private lemma conv_param (c : Problem.Converges n z K B P R) :
    StrongNear n z (fun i => JointParam (P i)) (JointParam R) (K ×ˢ B.set) := by
  intro x hx
  filter_upwards [continuousAt_fst.eventually (c.e _ hx.1), c.l x hx] with y he hl
  exact (tendsCAt_fst.andThen (x := y) he).prodMk (tendsCAt_snd.fst.snd.prodMk hl)

private lemma joint_res_flat {y : Y} {p : Pt}
    (pack : ∀ᶠ y in 𝓝 y, Pack B r (R y) n (s y))
    (hp : p ∈ B.axis ∪ B.base)
    (a : CD (n+1) (JointParam R) (y, p)) (c : CD (n+1) (uncurry s) (y, p)) :
    Flat n (JointRes R s) (y, p) :=
  let h := pack.self_of_nhds
  let cd : CD n (JointRes R s) (y, p) :=
    apLaw_sound.cd_joint_resid (a₀ := Param ∘ R) (u₀ := s) a.pred c le_rfl (castBelow n)
      (h.data.good h.trace hp)
  Flat.joint cd (pack.mono fun _ h => h.clean p hp)

namespace Start
open SmoothBranching.Extensions

variable (h : Start B r n flag K z R s P f)
  (a : Source B n flag K z R s g₀ g)
include h a

private lemma incoming {x} (hx : x ∈ K ×ˢ B.set) :
    ∀ᶠ j in z ×ˢ 𝓝 x, apLaw.Incoming B j.2.2
      (Param (P j.1 j.2.1) j.2.2, f j.1 j.2.1 j.2.2) := by
  have anchor := a.anchor _ hx.1
  have good := anchor.good _ hx.2
  have tf := (h.cf x hx).self_of_nhds.tendsto
  have tl := (h.conv.l x hx).self_of_nhds.tendsto
  suffices ∀ᶠ j in z ×ˢ 𝓝 x, j.2.2.w = B.bot j.2.2.v →
      deriv B.bot j.2.2.v ≤
        (f j.1 j.2.1 j.2.2).speed j.2.2.w ((P j.1 j.2.1).l j.2.2) by
    filter_upwards [this, tl.eventually (lt_mem_nhds good.1)] with j le pos
    dsimp only [Param, apParam]
    exact ⟨fun _ => apLaw_A0_nonneg _ _ _ pos,
      fun hb => apLaw_graph_nonneg _ pos (le hb.2)⟩
  rcases eq_or_ne B.bot 0 with hb | hb
  · filter_upwards with _ he
    rw [he, hb, deriv_zero, Pi.zero_apply, State.speed_zero]
  have tv : Tendsto (fun j => j.2.2.v) (z ×ˢ 𝓝 x) (𝓝 x.2.v) :=
    continuousAt_snd.fst.fst.tendsto.comp tendsto_snd
  have tw : Tendsto (fun j => j.2.2.w) (z ×ˢ 𝓝 x) (𝓝 x.2.w) :=
    continuousAt_snd.fst.snd.tendsto.comp tendsto_snd
  rcases hx.2.2.1.1.eq_or_lt with hw | hw
  · have ts := (State.continuousAt_speed good).tendsto.comp
      (tf.prodMk_nhds (tw.prodMk_nhds tl))
    have td := (h.tidy.baseBox.deriv_cont hx.2.1).tendsto.comp tv
    filter_upwards [td.eventually_lt ts (anchor.bot hb _ ⟨hx.2, hw.symm⟩)]
      with _ lt _ using lt.le
  · filter_upwards [((h.tidy.cont_bot hx.2.1).tendsto.comp tv).eventually_lt tw hw]
      with _ lt he using (lt.ne' he).elim

omit a in
lemma jets (x) (hx : x ∈ K ×ˢ B.set) :
    ∀ᶠ j in z ×ˢ 𝓝 x, j.2.2 ∈ B.front ∪ B.bottom → ∀ m, m ≤ n ∨ flag →
      Flat m (JointRes (P j.1) (f j.1)) j.2 := by
  have t : Tendsto (fun j => (j.1, j.2.1)) (z ×ˢ 𝓝 x) (z ×ˢ 𝓝 x.1) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have pa := h.packs.filter_mono (prod_mono le_rfl (nhds_le_nhdsSet hx.1))
  filter_upwards [
    (conv_param h.conv x hx).self_of_nhds.eventually_contDiffAt le_rfl (by simp),
    (h.cf x hx).self_of_nhds.eventually_contDiffAt le_rfl (by simp),
    eventually_all.mpr (fun p => h.smooth p x hx),
    t.eventually pa.eventually_snd,
    tendsto_snd.eventually (continuousAt_snd.eventually (h.tidy.nhds_grow hx.2 h.pos))]
    with j cp cf sm packs grow face m hm
  have hp : j.2.2 ∈ (B.grow r).axis ∪ (B.grow r).base :=
    face.imp (fun ha => ⟨grow ha.1, ha.2⟩) (fun hb => ⟨grow hb.1, hb.2⟩)
  rcases hm with le | p
  · exact (joint_res_flat (packs.mono fun _ h => h.1) hp cp cf).lower le
  · obtain ⟨a₁, a₂⟩ := sm p
    exact joint_res_flat (packs.mono fun _ h => h.2 p m) hp
      (a₁.of_le (castBelow _)) (a₂.of_le (castBelow _))

private lemma prepared :
    apLaw.Prepared State.turnL B K n flag z
      (Param ∘ R) s g₀ (fun i => Param ∘ P i) f g where
  conv_a := conv_param h.conv
  conv_h := h.cf
  conv_g := a.conv
  timely := apLaw_timely_exists h.compact h.tidy
    (l := fun y => (R y).l)
    (fun x hx => (h.conv.l x hx).self_of_nhds.contDiffAt.continuousAt)
    (fun x hx => (h.cf x hx).self_of_nhds.contDiffAt.continuousAt)
    (fun _ hx => (a.anchor _ hx.1).good _ hx.2)
    (fun y hy => (a.anchor y hy).inv.radialSpin)
    (fun y hy => (a.anchor y hy).equiv.radialSpin)
    (fun y => (R y).e)
  exact₀ := a.exact₀
  spin := by
    filter_upwards [h.packs, a.equiv] with j p e
    exact ⟨apLaw_descends _ p.1.data.works.inv,
      isEquiv_iff_covaries.mp p.1.equiv, isEquiv_iff_covaries.mp e⟩
  incoming := fun _ hx => h.incoming a hx
  prepared x hx := by
    filter_upwards [h.jets x hx, tendsto_fst.eventually a.silent] with j jets silent face m hm
    refine Flat.iter ((jets face m hm).congr_left ?_) le_rfl
    exact (silent _ face).mono fun _ e => sub_eq_self.mpr e
  smooth p x hx := by
    filter_upwards [h.smooth p x hx, a.smooth p x hx] with _ b c using ⟨b.1, b.2, c⟩

end Start

variable [SolveAPI] [FiniteDimensional ℝ Y]

/-- Evolve with forcing. -/
lemma Start.solve (h : Start B r (k+40) flag K z R s P f)
    (a : Source B (k+40) flag K z R s g₀ g) (hk : 2 ≤ k) :
    ∃ u : ι → Y → Pt → State,
      StrongNear k z (fun i => uncurry (u i)) (uncurry s) (K ×ˢ B.set) ∧
      ∀ᶠ δ in small, ∀ᶠ j in z ×ˢ 𝓝ˢ K,
        Candidate B δ k flag (P j.1 j.2) (g j.1 j.2) (u j.1 j.2) := by
  obtain ⟨u, c, d, hd, e⟩ := SolveAPI.goursat apLaw_sound State.spinAction h.tidy h.compact
    (h.prepared a)
  refine ⟨u, c, ?_⟩
  filter_upwards [small_pos, small_le h.pos, h.tidy.fatten,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with δ pos le t lt
  change δ < d at lt
  have near p (hp : p ∈ (B.fatten δ).set) : (B.fatten d).set ∈ 𝓝 p := by
    have n := t.nhds_fatten hp (sub_pos.mpr lt)
    rwa [Box.fatten_fatten, add_sub_cancel] at n
  filter_upwards [h.packs, e] with j pack out
  have eqv := isEquiv_iff_covaries.mpr out.1
  have point p hp := out.2 p (mem_of_mem_nhds (near p hp))
  refine
    { inv := pack.1.data.works.inv
      equiv := eqv
      good := fun p hp => (point p (B.subset_fatten pos.le hp)).2.2.1
      smooth := fun w p hp => (point p hp).2.1 w
      solve := ?_ }
  -- Restore on any admissible inner box.
  intro C i ho hz
  have sub := i.subset.trans (B.grow_subset_fatten pos.le)
  have i' : Inner C (B.grow r) := ⟨i.good, i.lo, i.bot, i.subset.trans (B.grow_mono le)⟩
  refine restore pack.1 i' eqv ?_ hk (fun p hp => (point p (sub hp)).1) ?_ ho
  · intro p hp
    have u := (point p (sub hp)).2.2
    exact ⟨u.1, (u.2.1 ((B.grow δ).set_subset_quadrant (i.subset hp))).trans (hz p hp)⟩
  · intro p hp
    exact Eventually.mono (near p (sub hp)) fun q hq => (out.2 q hq).2.2.2.2

/-- Standard perturbation case: a reference solution and zero sources.
Solves the sequence of problems on slightly grown boxes. -/
lemma Start.exact (h : Start B r (k+40) flag K z R s P f)
    (hk : 2 ≤ k) (b : B.Good)
    {d : ℝ} (pos : 0 < d) (sol : ∀ᶠ y in 𝓝ˢ K, IsInv (R y).l ∧ (R y).Solves 2 (B.grow d) (s y))
    (fence : ∀ y ∈ K, (R y).Fenced B (s y)) :
    ∃ u : ι → Y → Pt → State,
      StrongNear k z (fun i => uncurry (u i)) (uncurry s) (K ×ˢ B.set) ∧
      ∀ᶠ δ in small, ∀ᶠ j in z ×ˢ 𝓝ˢ K,
        (P j.1 j.2).Out (B.grow δ) (u j.1 j.2) ∧
        (P j.1 j.2).Solves k (B.grow δ) (u j.1 j.2) ∧
        (flag → ∀ q ∈ (B.fatten δ).set, ContDiffAt ℝ ∞ (u j.1 j.2) q) := by
  have a : Source B (k+40) flag K z R s (fun _ _ => 0) (fun _ _ _ => 0) :=
    { anchor := fun y hy =>
        let w := sol.self_of_nhdsSet y hy
        { inv := w.1
          equiv := w.2.equiv
          good := fun p hp => (w.2.onSet p (B.subset_grow pos.le hp)).full.good
          bot := fun hb p hp => (fence y hy).bot hb p hp.1 hp.2 }
      exact₀ := fun x hx => by
        filter_upwards [continuousAt_fst.eventually (sol.filter_mono (nhds_le_nhdsSet hx.1)),
          continuousAt_snd.eventually (h.tidy.nhds_grow hx.2 pos)] with y w g hy
        have d := (w.2.cd _ (g hy)).differentiableAt (by decide)
        exact ((w.2.onSet _ (g hy)).full.reduced d).res
      conv := repeat_strong z (fun _ _ => contDiffAt_const)
      equiv := Eventually.of_forall fun _ _ _ c _ => (map_zero (State.turnL c)).symm
      silent := Eventually.of_forall fun _ _ _ => .rfl
      smooth := fun _ _ _ => Eventually.of_forall fun _ => contDiffAt_const }
  obtain ⟨u, c, cand⟩ := h.solve a hk
  refine ⟨u, c, ?_⟩
  obtain ⟨_, can⟩ := cand.exists
  have tops := clear_varying (m := fun i y => (P i y).l) (l₀ := fun y => (R y).l)
    h.compact b (can.mono fun _ u => ⟨u.inv, u.equiv⟩)
    (fun y hy => (fence y hy).top)
    (fun x hx => ⟨(h.conv.l x ⟨hx.1, hx.2.1⟩).self_of_nhds.tendsto,
      (a.anchor _ hx.1).good _ hx.2.1, (c x ⟨hx.1, hx.2.1⟩).self_of_nhds.tendsto⟩)
  filter_upwards [small_pos, b.grow, cand, tops] with δ pos good can top
  filter_upwards [can, top] with j v t
  have out : (P j.1 j.2).Out (B.grow δ) (u j.1 j.2) :=
    fun p hp he => (t.clear_grow pos.le p hp he).le
  exact ⟨out, v.solve ⟨good, rfl, rfl, subset_rfl⟩ out (fun _ _ => rfl), v.smooth⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
