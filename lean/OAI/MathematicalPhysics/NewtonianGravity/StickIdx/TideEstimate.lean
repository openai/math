module

public import OAI.MathematicalPhysics.NewtonianGravity.TideBridge
import OAI.MathematicalPhysics.NewtonianGravity.TidePass
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.Remote
import OAI.MathematicalPhysics.NewtonianGravity.Pass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.StickIdx

open scoped FastNormed FastBox FastBoxCLM FastCoord

open Set

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}
variable (I : StickIdx ι κ) (s : Triple.Split)

@[expose] public section

/-- A physical passage of controlled cost. Radius bound allows a factor σ. -/
structure Bounded (m : Mass ι) (σ ε C t : ℝ) (x z : Phase ι d) : Prop where
  pass : m.Pass t x z
  duration : |t| ≤ C
  bounds {u : ℝ} {w : Phase ι d} (hu : u ∈ uIcc 0 t) (hp : m.Pass u x w) :
    σ * ‖(I.triple m).central (I.sub w.1)‖ ≤ C ∧
    dist (I.read .A m ε w).2 (I.read .A m ε x).2 ≤ ε * C ∧
    dist (I.read .A m ε w).2 (I.read .A m ε z).2 ≤ ε * C

end

/-! ### Pointwise bounds

No bound is required on a near-colliding momentum. We retain only some
data that are continuous through contacts:
the duration, parameters, triple position readout, δ, and site variables.
-/

open scoped RealInnerProductSpace

abbrev Sample (ι κ : Type) (d : ℕ) :=
  (ℝ × Mass ι × ℝ) × (V d →L[ℝ] V d) × Config (Fin 3) d × ℝ × Y κ d

namespace Sample

lemma continuousAt_finsetSum {A J : Type} [TopologicalSpace A]
    {x : A} {f : J → A → ℝ} (s : Finset J) (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) x :=
  tendsto_finsetSum s h

variable (p : Sample ι κ d)

abbrev t := p.1.1
abbrev m := p.1.2.1
abbrev ε := p.1.2.2
abbrev U := p.2.1
abbrev q := p.2.2.1
abbrev δ := p.2.2.2.1
abbrev y := p.2.2.2.2

structure Valid : Prop where
  pos : p.m.Pos
  clear : I.Clear p.U p.q p.y
  centered : (I.triple p.m).cm p.q = 0

/-- The exterior motion is slowed by ε; this is its unslowed velocity. -/
def velocity : Y κ d :=
  (Y.omega κ d).inverse (fderiv ℝ
    (fun y => I.Ho p.m p.ε y + p.δ * I.R p.m p.U p.q y) p.y)

/-- Divide the tide by ‖U‖², writing U = ‖U‖ L.
This extends continuously to radius zero. -/
def quad (L : V d →L[ℝ] V d) : ℝ :=
  ∑ j, p.m (I.ext j) *
    -(∑ i, I.triple p.m i * invNormRem ‖p.U‖ (I.D j p.y) (-L (p.q i)))

variable {I p} {L : V d →L[ℝ] V d}

lemma continuousAt_velocity (hp : p.Valid I) : ContinuousAt (velocity I) p := by
  apply AnalyticAt.continuousAt (𝕜 := ℝ)
  unfold velocity m ε δ U q y
  cd [(I.ncAt_Ho hp.pos p.ε hp.clear.1).analyticAt, (I.ncAt_R p.m hp.clear).analyticAt]

section
-- Blow-up: attach a closed-unit-ball direction L.
variable (hp : p.Valid I) (he : p.U = ‖p.U‖ • L)
include hp he

omit [Fintype ι] [Fintype κ] in
lemma gap (j i) :
    I.D j p.y + ‖p.U‖ • (-L (p.q i)) ≠ 0 := by
  rw [smul_neg, ← smul_apply, ← he, ← sub_eq_add_neg]
  exact hp.clear.2 j i

lemma continuousAt_quad : ContinuousAt (Function.uncurry (quad I)) (p, L) := by
  unfold Function.uncurry quad
  refine continuousAt_finsetSum _ (fun j _ => ContinuousAt.mul ?_
    (continuousAt_finsetSum _ (fun i _ => ?_)).neg)
  · unfold m; fun_prop
  · refine ContinuousAt.mul ?_ ?_
    · simp only [triple_apply]; unfold m; fun_prop
    · have h := (ncAt_invNormRem (I.D_ne_zero hp.clear.1 j) (gap hp he j i)).analyticAt
      exact h.continuousAt.comp_of_eq
        (f := fun v : Sample ι κ d × (V d →L[ℝ] V d) =>
          (‖v.1.U‖, I.D j v.1.y, -v.2 (v.1.q i))) (by unfold U y q; fun_prop) rfl

omit [Fintype ι] in
lemma factor : I.R p.m p.U p.q p.y = ‖p.U‖ ^ 2 * p.quad I L := by
  unfold R quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (‖p.U‖ ^ 2)]
  apply congrArg
  let x := I.D j p.y
  have expand (i) :
      ‖I.D j p.y - p.U (p.q i)‖⁻¹ = ‖x‖⁻¹ -
        (‖p.U‖ / ‖x‖ ^ 3) * ⟪x, -L (p.q i)⟫ +
        ‖p.U‖ ^ 2 * invNormRem ‖p.U‖ x (-L (p.q i)) := by
    have e := inv_norm_add_smul (I.D_ne_zero hp.clear.1 j) (gap hp he j i)
    rw [smul_neg, ← smul_apply L, ← he, ← sub_eq_add_neg] at e
    rw [e]; unfold x; ring
  have hz : ∑ i, I.triple p.m i * ⟪x, -L (p.q i)⟫ = 0 := by
    simp only [← real_inner_smul_right, ← inner_sum, smul_neg, ← map_smul,
      Finset.sum_neg_distrib, ← map_sum, ← (I.pos_triple hp.pos).smul_cm,
      hp.centered, smul_zero, map_zero, neg_zero, inner_zero_right]
  have swap i a b : I.triple p.m i * (a * b) = a * (I.triple p.m i * b) :=
    mul_left_comm _ _ _
  simp only [div_eq_mul_inv, expand, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, swap, ← Finset.sum_mul, ← Finset.mul_sum, hz, mul_zero, sub_zero]
  rw [mul_neg, sub_add_eq_sub_sub, M, Mass.total, Mass.weight, sub_self, zero_sub]

end

structure Bound (I : StickIdx ι κ) (C : ℝ) (p : Sample ι κ d) : Prop where
  time : |p.t| ≤ C
  radius : ‖p.q‖ ≤ C
  velocity : ‖p.velocity I‖ ≤ C
  tide : ‖I.R p.m p.U p.q p.y‖ ≤ ‖p.U‖ ^ 2 * C

lemma direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    ∃ L ∈ Metric.closedBall (0 : E) 1, u = ‖u‖ • L := by
  by_cases hu : u = 0
  · exact ⟨0, by simp, by simp [hu]⟩
  have h := norm_ne_zero_iff.mpr hu
  refine ⟨‖u‖⁻¹ • u, ?_, (smul_inv_smul₀ h _).symm⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

lemma bound {K : Set (Sample ι κ d)} (hc : IsCompact K) (hv : ∀ p ∈ K, p.Valid I) :
    ∃ C, 1 ≤ C ∧ ∀ p ∈ K, p.Bound I C := by
  let B := (K ×ˢ Metric.closedBall (0 : V d →L[ℝ] V d) 1) ∩
    {p | p.1.U = ‖p.1.U‖ • p.2}
  have hb : IsCompact B := (hc.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_eq (by unfold U; fun_prop) (by unfold U; fun_prop))
  have hf : ContinuousOn (fun p => (p.1.t, p.1.q, p.1.velocity I, p.1.quad I p.2)) B := by
    rintro ⟨p, L⟩ ⟨⟨hp, -⟩, he⟩
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_fst.fst.fst.prodMk (continuousAt_fst.snd.snd.fst.prodMk
      (((continuousAt_velocity (hv p hp)).comp_of_eq continuousAt_fst rfl).prodMk
        (continuousAt_quad (hv p hp) he)))
  obtain ⟨C, hC⟩ := hb.exists_bound_of_continuousOn hf
  refine ⟨max 1 C, le_max_left _ _, fun p hp => ?_⟩
  obtain ⟨L, hL, he⟩ := direction p.U
  have h := (hC (p, L) ⟨⟨hp, hL⟩, he⟩).trans (le_max_right 1 C)
  simp only [Prod.norm_def, max_le_iff] at h
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [factor (hv p hp) he, norm_mul, norm_pow, norm_norm]
  exact mul_le_mul_of_nonneg_left h.2.2.2 (sq_nonneg _)

end Sample

/-! ### Integrating along passages -/

variable {α : Type} [Fintype α]

section

variable {I}
variable {m : Mass ι} {ε : ℝ} {U : V d →L[ℝ] V d}
variable {S : RegSys α d (Triple.Pt d)} {pos : Triple.Q d →L[ℝ] Config (Fin 3) d}
variable {T : RegSys α d (TidePt κ d)} {x z : TidePt κ d} {t : ℝ}

local notation:max "γ " r:arg => T.flowPhys r x

variable (ε U pos T x z t) in
/-- Controlled duration, radius, site change, and work along one passage. -/
structure Control (C : ℝ) : Prop where
  time : |t| ≤ C
  radius : ∀ {r}, r ∈ uIcc 0 t → ‖pos (γ r).1.1.1‖ ≤ C
  site : ∀ {r}, r ∈ uIcc 0 t →
    dist (γ r).1.2 x.1.2 ≤ |ε| * C ∧ dist (γ r).1.2 z.1.2 ≤ |ε| * C
  work : ‖x.2.2 - z.2.2‖ ≤ ‖U‖ ^ 2 * C

variable (m ε U pos) in
def sample (w : TidePt κ d) (t : ℝ) : Sample ι κ d :=
  ((t, m, ε), U, pos w.1.1.1, w.2.1, w.1.2)

namespace Tidal

variable (h : I.Tidal m ε U S pos T) (hp : T.PassOrd x z t)
include h

local notation:max "P " r:arg => sample m ε U pos (γ r) t

omit [Fintype ι] in
lemma vec_y (hx : x ∈ T.ordinary) (t : ℝ) :
    (T.vec x).1.2 = ε • (sample m ε U pos x t).velocity I := by
  simp only [h.vec_fst_slices hx, h.H, add_assoc, fderiv_const_add]
  rfl

include hp

omit [Fintype ι] in
lemma valid_sample {r} (hr : r ∈ uIcc 0 t) : (P r).Valid I :=
  ⟨h.mass, h.clear_flowPhys hp hr, h.centered _⟩

lemma deriv_y {r} (hr : r ∈ uIcc 0 t) :
    HasDerivWithinAt (fun u => (γ u).1.2) (ε • (P r).velocity I) (uIcc 0 t) r := by
  have hc := h.continuousOn_soft hp
  have hP : ContinuousOn (fun u => P u) (uIcc 0 t) :=
    continuousOn_const.prodMk (continuousOn_const.prodMk
      ((pos.continuous.comp_continuousOn hc.fst).prodMk
        (hc.snd.snd.fst.prodMk hc.snd.fst)))
  have hv : ContinuousOn (fun u => (P u).velocity I) (uIcc 0 t) :=
    fun u hu => (Sample.continuousAt_velocity (h.valid_sample hp hu)).comp_continuousWithinAt_of_eq
      (hP u hu) rfl
  refine hp.fill (g := fun u => ε • (P u).velocity I)
    h.valid hc.snd.fst (hv.const_smul ε) ?_ hr
  intro u hu ho
  have d₁ := dfst (hp.deriv_phys h.valid hu ho)
  have d := dsnd d₁
  rw [h.vec_y ho t] at d
  exact d

lemma control {C : ℝ} (hc : 1 ≤ C) (hb : ∀ {r}, r ∈ uIcc 0 t → (P r).Bound I C) :
    Control ε U pos T x z t (C * C) := by
  have hn := zero_le_one.trans hc
  have ht : |t| ≤ C := (hb left_mem_uIcc).time
  have hcc := le_mul_of_one_le_right hn hc
  refine ⟨ht.trans hcc, fun hr => (hb hr).radius.trans hcc, ?_, ?_⟩
  · intro r hr
    have step {u} (hu : u ∈ uIcc 0 t) :
        dist (γ r).1.2 (γ u).1.2 ≤ |ε| * (C * C) := by
      have hv v (h' : v ∈ uIcc 0 t) : ‖ε • (P v).velocity I‖ ≤ |ε| * C := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hb h').velocity (abs_nonneg _)
      rw [dist_eq_norm, ← mul_assoc]
      refine ((convex_uIcc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun _ => h.deriv_y hp) hv hu hr).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) hn)
      grw [← dist_eq_norm, Real.dist_le_of_mem_uIcc hr hu, dist_zero_left]
      exact ht
    have a := step left_mem_uIcc
    have b := step right_mem_uIcc
    rw [hp.flowPhys_zero] at a
    rw [hp.flowPhys_eq h.valid] at b
    exact ⟨a, b⟩
  · rw [h.p_sub hp, ← mul_assoc]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖U‖ ^ 2 * C)
      (fun _ hr => (hb (uIoc_subset_uIcc hr)).tide)).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg _) hn)

end Tidal

end

/-! ### Compact passage estimates -/

namespace TidalFamily

open NC

variable {I}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Coord A] [FiniteDimensional ℝ A]
variable {m : A → Mass ι} {ε : A → ℝ} {U : A → V d →L[ℝ] V d}
variable {S : A → RegSys α d (Triple.Pt d)} {pos : A → Triple.Q d →L[ℝ] Config (Fin 3) d}
variable {T : A → RegSys α d (TidePt κ d)} {D : Set A}
variable (h : I.TidalFamily m ε U S pos T D)
include h

local notation "P" => A × ℝ × TidePt κ d

variable (m ε U pos T) in
def tube (p : P × ℝ) : Sample ι κ d :=
  sample (m p.1.1) (ε p.1.1) (U p.1.1) (pos p.1.1)
    ((T p.1.1).flowPhys (p.1.2.1 * p.2) p.1.2.2) p.1.2.1

lemma tube_ok {a : A} (ha : a ∈ D) {t : ℝ} {x z : TidePt κ d} (hp : (T a).PassOrd x z t)
    {u : ℝ} (hu : t * u ∈ uIcc 0 t) :
    ContinuousAt (tube m ε U pos T) ((a, t, x), u) ∧
    (tube m ε U pos T ((a, t, x), u)).Valid I := by
  refine ⟨?_, (h.tidal ha).valid_sample hp hu⟩
  let soft (_ : A) (v : TidePt κ d) := (v.1.1.1, v.2.1, v.1.2)
  have hsoft : ∀ b ∈ D, ∀ i v w, soft b (v + (T b).inj i (0, w)) = soft b v := by
    intro b hb i v w
    simp only [soft, (h.tidal hb).inj_apply, Prod.fst_add, Prod.snd_add,
      (h.tidal hb).horizontal, add_zero]
  have hf := h.nc.familyOn.continuousAt_flowPhys ha hsoft
    (fun _ _ _ _ => by unfold Function.uncurry soft; fun_prop) hp hu
  let w := ((a, t, x), u)
  have hg : ContinuousAt (fun p : P × ℝ => (p.1.1, p.1.2.1 * p.2, p.1.2.2)) w := by fun_prop
  have hs := hf.comp_of_eq hg rfl
  have hfst : ContinuousAt (fun p : P × ℝ => p.1.1) w := continuousAt_fst.fst
  have hm := (h.mass ha).analyticAt.continuousAt.comp_of_eq hfst rfl
  have he := (h.eps ha).analyticAt.continuousAt.comp_of_eq hfst rfl
  have hU := (h.matrix ha).analyticAt.continuousAt.comp_of_eq hfst rfl
  have hpos := (h.positions ha).analyticAt.continuousAt.comp_of_eq hfst rfl
  exact (continuousAt_fst.snd.fst.prodMk (hm.prodMk he)).prodMk
    (hU.prodMk ((hpos.clm_apply hs.fst).prodMk hs.snd))

lemma control {K : Set P}
    (hc : IsCompact K)
    (hK : ∀ p ∈ K, p.1 ∈ D ∧ ∃ z, (T p.1).PassOrd p.2.2 z p.2.1) :
    ∃ C > 0, ∀ {a t x z}, (a, t, x) ∈ K → (T a).PassOrd x z t →
      Control (ε a) (U a) (pos a) (T a) x z t C := by
  have interval (t : ℝ) : (t * ·) '' uIcc 0 1 = uIcc 0 t := by
    rw [image_const_mul_uIcc, mul_zero, mul_one]
  let f := tube m ε U pos T
  have ok : ∀ v ∈ K ×ˢ uIcc 0 1, ContinuousAt f v ∧ (f v).Valid I := by
    rintro ⟨⟨a, t, x⟩, u⟩ ⟨hk, hu⟩
    obtain ⟨ha, z, hp⟩ := hK _ hk
    apply h.tube_ok ha hp
    rw [← interval]
    exact mem_image_of_mem _ hu
  obtain ⟨C, hc₁, hb⟩ := Sample.bound
    ((hc.prod isCompact_uIcc).image_of_continuousOn
      (fun v hv => (ok v hv).1.continuousWithinAt))
    (by rintro _ ⟨v, hv, rfl⟩; exact (ok v hv).2)
  have hp := zero_lt_one.trans_le hc₁
  refine ⟨C * C, mul_pos hp hp, fun {a t x z} hk pass =>
    (h.tidal (hK _ hk).1).control pass hc₁ (fun {r} hr => ?_)⟩
  rw [← interval] at hr
  obtain ⟨u, hu, rfl⟩ := hr
  exact hb _ ⟨((a, t, x), u), ⟨hk, hu⟩, rfl⟩

open Filter Asymptotics
open scoped Topology

omit h in
lemma derivative_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {f : E → ℝ} {g : E → F} {C : ℝ}
    (hg : DifferentiableAt ℝ g x) (hx : g x = 0)
    (hf : ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ ‖g y‖ ^ 2 * C) :
    HasFDerivAt f (0 : E →L[ℝ] ℝ) x := by
  have hf₀ : f x = 0 := by simpa [hx] using hf.self_of_nhds
  rw [hasFDerivAt_iff_isLittleO]
  simp only [hf₀, zero_apply, sub_zero]
  have h₁ : f =O[𝓝 x] (fun y => ‖g y‖ ^ 2) := by
    refine IsBigO.of_bound C (hf.mono fun y hy => ?_)
    rw [norm_pow, norm_norm, mul_comm]
    exact hy
  have h₂ : Tendsto (fun y => ‖g y‖) (𝓝 x) (𝓝 0) := by
    simpa [hx] using hg.continuousAt.norm.tendsto
  have h₃ := hg.isBigO_sub
  simp only [hx, sub_zero] at h₃
  exact h₁.trans_isLittleO
    (((isLittleO_pow_id (by decide : 1 < 2)).comp_tendsto h₂).trans_isBigO h₃.norm_left)

lemma dipole {a : A} {t : ℝ} {x z : TidePt κ d} (ha : a ∈ D)
    (hU : U a = 0) (hp : (T a).PassOrd x z t) :
    HasFDerivAt
      (fun p : P => p.2.2.2.2 - ((T p.1).flowOrd p.2.1 p.2.2).2.2)
      (0 : _ →L[ℝ] ℝ) (a, t, x) := by
  have ev := h.nc.familyOn.eventually_passOrd ha hp
  have hd := continuousAt_fst (p := (a, t, x)) |>.eventually (h.nc.isOpen.eventually_mem ha)
  obtain ⟨K, hK, hsub, hc⟩ := LocallyCompactSpace.local_compact_nhds _ _ (hd.and ev)
  obtain ⟨C, _, hC⟩ := h.control hc (fun _ hk => ⟨(hsub hk).1, _, (hsub hk).2⟩)
  refine derivative_zero (g := fun p => U p.1) (C := C) ?_ hU ?_
  · cd [(h.matrix ha).analyticAt]
  · filter_upwards [hK, ev] with p hk hp using (hC hk hp).work

end TidalFamily

/-! ### $(\delta, p_\delta)$ momentum increments -/

section

variable {m : Mass ι} (hm : m.Pos) {σ ε t : ℝ} {x z : TidePt κ d}
include hm

public lemma tide_dipole (hp : (I.tide s m ε 0).PassOrd x z t) :
    HasFDerivAt
      (fun p : TideParams ι d × ℝ × TidePt κ d =>
        p.2.2.2.2 - ((I.tideFamily s d p.1).flowOrd p.2.1 p.2.2).2.2)
      (0 : _ →L[ℝ] ℝ) ((m, ε, 0), t, x) :=
  (I.tidalFamily s d).dipole (a := (m, ε, 0)) hm rfl hp

public lemma remote_dipole (hp : (I.remote s m σ ε 0).PassOrd x z t) :
    HasFDerivAt
      (fun p : RemoteParams ι d × ℝ × TidePt κ d =>
        p.2.2.2.2 - ((I.remoteFamily s d p.1).flowOrd p.2.1 p.2.2).2.2)
      (0 : _ →L[ℝ] ℝ) ((m, σ, ε, 0), t, x) :=
  (I.remote_tidalFamily s d).dipole (a := (m, σ, ε, 0)) hm rfl hp

end

/-! ### Costs -/

section

variable {m : Mass ι} {σ ε t C : ℝ} {U : V d →L[ℝ] V d}
variable {pos : Triple.Q d →L[ℝ] Config (Fin 3) d}
variable {T : RegSys α d (TidePt κ d)} {x z : TidePt κ d}

local notation "R₀" => I.tide s m ε (ε • (1 : V d →L[ℝ] V d))
local notation "W" => I.write s m ε (d := d)

lemma bounded (hm : m.Pos) (hσ : 0 < σ) (hε : 0 < ε)
    (hc : Control ε U pos T x z t C)
    (F : TidePt κ d → TidePt κ d)
    (hy : ∀ v, (F v).1.2 = v.1.2)
    (hq : ∀ v, σ • s.writeQ (I.triple m) (F v).1.1.1 = pos v.1.1.1)
    (hd : (F x).2.1 = ε)
    (hp : (R₀).PassOrd (F x) (F z) t)
    (hf : ∀ u ∈ uIcc 0 t, (R₀).flowPhys u (F x) = F (T.flowPhys u x)) :
    I.Bounded m σ ε C t (W (F x).1) (W (F z).1) := by
  have ey (v) : (I.read .A m ε (W (F v).1)).2 = v.1.2 := by
    rw [I.read_write_change s .A hm hε.ne']
    exact hy v
  have eq (b) : (I.triple m).central (I.sub (W b).1) = s.writeQ (I.triple m) b.1.1 := by
    rw [← s.writeQ_readQ (I.pos_triple hm)]
    change s.writeQ (I.triple m) (I.read s m ε (W b)).1.1 = _
    rw [I.read_write s hm hε.ne']
  refine ⟨I.pass_tide s hm hε hd hp, hc.time, fun {u w} hu hw => ?_⟩
  rw [← hw.passOrd.flowPhys_eq (hm.reg_valid d), I.flowPhys_tide s hm hε hd hp hu, hf u hu,
    ey, ey, ey, eq]
  have hr := hc.radius hu
  have hs := hc.site hu
  rw [← hq, norm_smul_of_nonneg hσ.le] at hr
  rw [abs_of_pos hε] at hs
  exact ⟨hr, hs⟩

end

public lemma tide_bounded {K : Set (TideParams ι d × ℝ × TidePt κ d)}
    (hc : IsCompact K)
    (hK : ∀ p ∈ K, p.1.1.Pos ∧
      ∃ z, (I.tideFamily s d p.1).PassOrd p.2.2 z p.2.1) :
    ∃ C > 0, ∀ m ε t x z, 0 < ε → ((m, ε, ε • 1), t, x) ∈ K → x.2.1 = ε →
      (I.tide s m ε (ε • 1)).PassOrd x z t →
        I.Bounded m 1 ε C t (I.write s m ε x.1) (I.write s m ε z.1) := by
  obtain ⟨C, hc, h⟩ := (I.tidalFamily s d).control hc hK
  refine ⟨C, hc, fun m ε t x z hε hk hd hp => ?_⟩
  exact I.bounded s (hK _ hk).1 one_pos hε (h hk hp) id (fun _ => rfl)
    (fun _ => one_smul ℝ _) hd hp (fun _ _ => rfl)

public lemma remote_bounded {K : Set (RemoteParams ι d × ℝ × TidePt κ d)}
    (hc : IsCompact K)
    (hK : ∀ p ∈ K, p.1.1.Pos ∧
      ∃ z, (I.remoteFamily s d p.1).PassOrd p.2.2 z p.2.1) :
    ∃ C > 0, ∀ m σ ε U t x z,
      0 < σ → 0 < ε → ((m, σ, ε, U), t, x) ∈ K → σ • U = ε • 1 → x.2.1 = ε →
      (I.remote s m σ ε U).PassOrd x z t →
        I.Bounded m σ ε C t
          (I.write s m ε (tideShrink σ⁻¹ x).1)
          (I.write s m ε (tideShrink σ⁻¹ z).1) := by
  obtain ⟨C, hc, h⟩ := (I.remote_tidalFamily s d).control hc hK
  refine ⟨C, hc, fun m σ ε U t x z hσ hε hk he hd hp => ?_⟩
  have hm := (hK _ hk).1
  refine I.bounded s hm hσ hε (h hk hp) (tideShrink σ⁻¹)
    (fun _ => rfl) (fun v => I.remotePos_unshrink s hσ v.1.1) hd ?_ ?_
  · rw [← he]; exact I.tide_passOrd_unshrink s hm hσ hp
  · intro u hu
    have hf := (I.remote_morphism_unshrink s hm hσ ε U).flowPhys hp hu
    rw [div_one, one_mul, he] at hf
    exact hf

end OAI.MathematicalPhysics.NewtonianGravity.StickIdx
