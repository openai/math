module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Tools for tracking a hyperbolic return

`cycle`: cyclic continuation of a hyperbolic fixed point for maps
under small perturbations, even with many steps.
`Gain`: an expansion test on a hyperplane; combined with transverse
contraction, gives explicit hyperbolicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Cyclic continuation

Given a hyperbolic fixed point and a family of maps converging in C¹,
we can take an arbitrarily long (finite) sequence of sufficiently late
maps and find a periodic trajectory for the sequence, staying close to
the fixed point. This is just contraction mapping: feed stable components
forward and unstable components backward in a coupled system.
-/

section
open SmoothBranching SmoothBranching.Extensions

open _root_.Filter Set Metric
open scoped Topology NNReal

variable {E F : Type*}
local notation "X" => E × F

section
variable [MetricSpace E] [CompleteSpace E] [MetricSpace F] [CompleteSpace F]

/-- The finite cyclic contraction step for crossed maps. At a solution,
the first output at `i` gives the first component at `i+1`; the second
output stays at `i`. -/
private lemma crossed {N : ℕ} [NeZero N] {K : ℝ≥0} (hK : K < 1)
    {c : X} {r : ℝ} (hr : 0 < r)
    (f : ZMod N → X × X → X)
    (hm : ∀ i, MapsTo (f i) (closedBall (c, c) r) (closedBall c r))
    (hk : ∀ i, LipschitzOnWith K (f i) (closedBall (c, c) r)) :
    ∃ x : ZMod N → X, ∀ i, x i ∈ closedBall c r ∧
      f i (x i, x (i + 1)) = ((x (i + 1)).1, (x i).2) := by
  let v : ZMod N → X := fun _ => c
  let s := closedBall v r
  let pair (x : ZMod N → X) i := (x i, x (i + 1))
  have d (x y) (i) : dist (pair x i) (pair y i) ≤ dist x y :=
    Prod.dist_eq.trans_le (max_le (dist_le_pi_dist x y i) (dist_le_pi_dist x y (i + 1)))
  have mem {x} (hx : x ∈ s) (i) : pair x i ∈ closedBall (c, c) r :=
    (d x v i).trans hx

  let g x i := f i (pair x i)
  let U x i := ((g x (i - 1)).1, (g x i).2)
  have mix {x y z w : X} {a : ℝ} (h : dist x y ≤ a) (h' : dist z w ≤ a) :
      dist (x.1, z.2) (y.1, w.2) ≤ a := by
    rw [Prod.dist_eq, max_le_iff] at h h' ⊢
    exact ⟨h.1, h'.2⟩
  have maps : MapsTo U s s := by
    intro x hx
    have h (i) : dist (g x i) c ≤ r := hm i (mem hx i)
    refine (dist_pi_le_iff hr.le).mpr fun i => ?_
    exact mix (h (i - 1)) (h i)
  have lip : LipschitzOnWith K U s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h (i) : dist (g x i) (g y i) ≤ K * dist x y :=
      ((hk i).dist_le_mul _ (mem hx i) _ (mem hy i)).trans
        (mul_le_mul_of_nonneg_left (d x y i) K.coe_nonneg)
    refine dist_pi_le_iff'.mpr fun i => ?_
    exact mix (h (i - 1)) (h i)

  have hv : v ∈ s := mem_closedBall_self hr.le
  have contr : ContractingWith K (maps.restrict _ _ _) :=
    ⟨hK, fun x y => lip x.property y.property⟩
  obtain ⟨x, hx, he, -⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps contr hv (edist_ne_top _ _)
  have h (i) : ((g x (i - 1)).1, (g x i).2) = x i := congrFun he i
  refine ⟨x, fun i => ⟨(dist_le_pi_dist x v i).trans hx, ?_⟩⟩
  exact Prod.ext (by simpa only [add_sub_cancel_right] using congrArg Prod.fst (h (i + 1)))
    (by simpa only using congrArg Prod.snd (h i))

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} {l : Filter ι}

/-- The local contraction ball with a side condition. -/
private lemma small_ball {f : ι → E → F} {g : E → F} {x : E} {y : F} {P : ι → E → Prop}
    (h : TendsCAt 1 l f g x) (he : g x = y) (hd : ‖fderiv ℝ g x‖ < 1)
    (hp : ∀ᶠ v in l ×ˢ 𝓝 x, P v.1 v.2) :
    ∃ (K : ℝ≥0) (r : ℝ), K < 1 ∧ 0 < r ∧ ∀ᶠ i in l,
      MapsTo (f i) (closedBall x r) (closedBall y r) ∧
      LipschitzOnWith K (f i) (closedBall x r) ∧
      ∀ z ∈ closedBall x r, P i z := by
  obtain ⟨K, hK, hopen⟩ := exists_between (show ‖fderiv ℝ g x‖₊ < 1 from hd)
  have hbd := (h.fderiv_right (m := 0) le_rfl).tendsto.norm.eventually
    (gt_mem_nhds (show ‖fderiv ℝ g x‖ < K from hK))
  obtain ⟨_, hi, _, hz, H⟩ := eventually_prod_iff.mp
    (hp.and ((h.eventually_contDiffAt le_rfl (by simp)).and hbd))
  obtain ⟨r, hr, hrz⟩ := nhds_basis_closedBall.eventually_iff.mp hz
  refine ⟨K, r, hopen, hr, ?_⟩
  have ht := h.tendsto_apply tendsto_const_nhds
  rw [he] at ht
  have : 0 < r - K * r := sub_pos.mpr (mul_lt_of_lt_one_left hr hopen)
  filter_upwards [hi, ht (closedBall_mem_nhds y this)] with i hi hiy
  have hl : LipschitzOnWith K (f i) (closedBall x r) :=
    (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (H hi (hrz hz)).2.1.differentiableAt one_ne_zero)
      (fun z hz => (H hi (hrz hz)).2.2.le)
  refine ⟨fun z hz => ?_, hl, fun z hz => (H hi (hrz hz)).1⟩
  calc
    dist (f i z) y ≤ dist (f i z) (f i x) + dist (f i x) y := dist_triangle ..
    _ ≤ K * r + (r - K * r) := add_le_add
      ((hl.dist_le_mul _ hz _ (mem_closedBall_self hr.le)).trans
        (mul_le_mul_of_nonneg_left hz K.coe_nonneg)) hiy
    _ = r := add_sub_cancel ..

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : ι → Z → Z} {g : Z → Z} (e : (E × F) ≃L[ℝ] Z) {A : E →L[ℝ] E} {B : F ≃L[ℝ] F}

open ContinuousLinearMap

/-- To set `f (e x) = e y`, we want this map, applied to `(x,y)`, to return
`(y.1,x.2)`. -/
private def cross (B : F ≃L[ℝ] F) (f : Z → Z) (v : X × X) : X :=
  let z := e.symm (f (e v.1))
  (z.1, v.1.2 + B.symm (v.2.2 - z.2))

private lemma tends_cross {c : X}
    (h : TendsCAt 1 l f g (e c))
    (hA : ‖A‖ < 1) (hB : ‖B.symm.toContinuousLinearMap‖ < 1)
    (hd : ∀ v, fderiv ℝ g (e c) (e v) = e (A v.1, B v.2)) :
    TendsCAt 1 l (fun i => cross e B (f i)) (cross e B g) (c, c) ∧
      ‖fderiv ℝ (cross e B g) (c, c)‖ < 1 := by
  -- Crossed map as composition with linear maps.
  let L := e.toContinuousLinearMap.comp (fst ℝ X X)
  let v := fst ℝ (X × X) Z
  let z := e.symm.toContinuousLinearMap.comp (snd ℝ (X × X) Z)
  let R := ((fst ℝ E F).comp z).prod <|
    (snd ℝ E F).comp ((fst ℝ X X).comp v) +
    B.symm.toContinuousLinearMap.comp
      ((snd ℝ E F).comp ((snd ℝ X X).comp v) - (snd ℝ E F).comp z)
  change TendsCAt 1 l f g (L (c, c)) at h
  refine ⟨(tendsCAt_id.prodMk (L.contDiff.contDiffAt.tendsCAt.andThen h)).andThen
    R.contDiff.contDiffAt.tendsCAt, ?_⟩

  -- The crossed derivative reads one stable and one inverse-unstable coordinate.
  have dn := h.contDiffAt.differentiableAt one_ne_zero
  have der := R.hasFDerivAt.comp (c, c) ((hasFDerivAt_id _).prodMk
    (dn.hasFDerivAt.comp _ L.hasFDerivAt))
  have formula (x y : X) :
      fderiv ℝ (cross e B g) (c, c) (x, y) = (A x.1, B.symm y.2) := by
    change HasFDerivAt (cross e B g) _ _ at der
    rw [der.fderiv]
    change ((e.symm (fderiv ℝ g (e c) (e x))).1,
      x.2 + B.symm (y.2 - (e.symm (fderiv ℝ g (e c) (e x))).2)) = _
    rw [hd, e.symm_apply_apply, map_sub, B.symm_apply_apply, add_sub_cancel]
  refine lt_of_le_of_lt ?_ (max_lt hA hB)
  have h0 : 0 ≤ max ‖A‖ ‖B.symm.toContinuousLinearMap‖ :=
    (norm_nonneg _).trans (le_max_left ..)
  apply opNorm_le_bound _ h0
  rintro ⟨x, y⟩
  rw [formula]
  exact max_le
    ((A.le_opNorm _).trans (mul_le_mul (le_max_left ..)
      ((norm_fst_le x).trans (norm_fst_le (x, y))) (norm_nonneg _) h0))
    ((B.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul (le_max_right ..)
      ((norm_snd_le y).trans (norm_snd_le (x, y))) (norm_nonneg _) h0))

private lemma cross_eq {f : Z → Z} {x y : X} :
    cross e B f (x, y) = (y.1, x.2) ↔ f (e x) = e y := by
  unfold cross
  simp only [Prod.mk.injEq, add_eq_left, map_eq_zero_iff _ B.symm.injective, sub_eq_zero]
  rw [eq_comm (a := y.2), ← Prod.ext_iff, e.symm_apply_eq]

variable [CompleteSpace E] [CompleteSpace F]

/-- Cyclic continuation, with an open local side condition `P`. -/
public lemma cycle {z : Z} {P : ι → Z → Prop}
    (h : TendsCAt 1 l f g z) (hz : g z = z)
    (hA : ‖A‖ < 1) (hB : ‖B.symm.toContinuousLinearMap‖ < 1)
    (hd : ∀ v, fderiv ℝ g z (e v) = e (A v.1, B v.2))
    (hp : ∀ᶠ v in l ×ˢ 𝓝 z, P v.1 v.2) :
    ∃ s ∈ l, ∀ N : ℕ, 0 < N → ∀ i : ℕ → ι, (∀ m < N, i m ∈ s) →
      ∃ x : ℕ → Z, x N = x 0 ∧
        ∀ m < N, f (i m) (x m) = x (m + 1) ∧ P (i m) (x m) := by
  obtain ⟨c, rfl⟩ := e.surjective z
  obtain ⟨hc, hd⟩ := tends_cross e h hA hB hd
  have hfix : cross e B g (c, c) = c := (cross_eq e).mpr hz
  have ht : Tendsto (fun v => e v.1) (𝓝 (c, c)) (𝓝 (e c)) :=
    (e.continuous.comp continuous_fst).tendsto _
  obtain ⟨K, r, hK, hr, hgood⟩ := small_ball (P := fun i (v : X × X) => P i (e v.1))
    hc hfix hd ((tendsto_id.prodMap ht).eventually hp)

  refine ⟨_, hgood, ?_⟩
  intro N hN i hi
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨x, hx⟩ := crossed hK hr (fun m : ZMod N => cross e B (f (i m.val)))
    (fun m => (hi _ m.val_lt).1) (fun m => (hi _ m.val_lt).2.1)
  refine ⟨fun m => e (x m), by simp only [ZMod.natCast_self, Nat.cast_zero], ?_⟩
  intro m hm
  constructor
  · simpa only [ZMod.val_natCast_of_lt hm, Nat.cast_add, Nat.cast_one] using
      (cross_eq e).mp (hx m).2
  · exact (hi m hm).2.2 (x m, x m)
      (Prod.dist_eq.trans_le (max_le (hx m).1 (hx m).1))

end

/-!
## A tangential expansion criterion

We test expansion in a hypersurface by a fixed projected seminorm. This
is an open condition and iterates without any coordinate-change errors.
At a fixed point with contracting normal dynamics, we get the exact linear
splitting required by the emitter theorem.
-/

section

open Filter Topology Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Expansion in projected seminorm, on the kernel of `d`. -/
@[expose] public def Gain (p : X →L[ℝ] Y) (d : X →L[ℝ] ℝ) (A : X →L[ℝ] X) : Prop :=
  ∀ x : X, x ≠ 0 → d x = 0 → ‖p x‖ < ‖p (A x)‖

namespace Gain

variable {p : X →L[ℝ] Y} {d d' : X →L[ℝ] ℝ} {A A' : X →L[ℝ] X}

public lemma comp (h : Gain p d A) (h' : Gain p d' A')
    (ha : ∀ x, d x = 0 → d' (A x) = 0) :
    Gain p d (A'.comp A) := by
  intro x hx hd
  have h1 := h x hx hd
  have hn : A x ≠ 0 := by
    intro he
    rw [he, map_zero, norm_zero] at h1
    exact h1.not_ge (norm_nonneg _)
  exact h1.trans (h' _ hn (ha x hd))

local instance : ContinuousEval (X →L[ℝ] Y) X Y :=
  ⟨(ContinuousLinearMap.id ℝ (X →L[ℝ] Y)).continuous₂⟩

public lemma eventually [FiniteDimensional ℝ X] (h : Gain p d A)
    {ι : Type*} {l : Filter ι} {f : ι → X →L[ℝ] ℝ} {g : ι → X →L[ℝ] X}
    (hf : Tendsto f l (𝓝 d)) (hg : Tendsto g l (𝓝 A)) :
    ∀ᶠ i in l, Gain p (f i) (g i) := by
  have e : ∀ᶠ v in l ×ˢ 𝓝ˢ (sphere (0 : X) 1), f v.1 v.2 = 0 →
      ‖p v.2‖ < ‖p (g v.1 v.2)‖ := by
    rw [(isCompact_sphere ..).prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro x hx
    have ht : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    by_cases he : d x = 0
    · have hx0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx).symm ▸ one_ne_zero)
      have tp := tendsto_const_nhds (x := p) (f := l ×ˢ 𝓝 x)
      filter_upwards [(tp.eval ht).norm.eventually_lt
        (tp.eval ((hg.comp tendsto_fst).eval ht)).norm (h x hx0 he)]
        with v hv _ using hv
    · filter_upwards [((hf.comp tendsto_fst).eval ht).eventually_ne he]
        with v hv he using (hv he).elim
  filter_upwards [e.curry] with i hi x hx hd
  have hm : ‖x‖⁻¹ • x ∈ sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have h' := hi.self_of_nhdsSet _ hm
  simp only [map_smul, norm_smul, hd, smul_zero, true_implies] at h'
  exact lt_of_mul_lt_mul_left h' (norm_nonneg _)

public lemma of_split (e : (ℝ × Y) ≃L[ℝ] X) {a : ℝ →L[ℝ] ℝ} {B : Y ≃L[ℝ] Y}
    (hB : ‖B.symm.toContinuousLinearMap‖ < 1)
    (hA : ∀ v, A (e v) = e (a v.1, B v.2)) (hd : ∀ v, d (e v) = v.1) :
    ∃ p : X →L[ℝ] Y, Gain p d A := by
  refine ⟨(ContinuousLinearMap.snd ..).comp e.symm.toContinuousLinearMap, ?_⟩
  intro x hx he
  obtain ⟨v, rfl⟩ := e.surjective x
  rw [hd] at he
  change ‖(e.symm _).2‖ < ‖(e.symm _).2‖
  rw [hA, e.symm_apply_apply, e.symm_apply_apply]
  have hn : v.2 ≠ 0 := fun hz => hx (by rw [show v = 0 from Prod.ext he hz, map_zero])
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff B B.injective).mpr hn)
  calc
    ‖v.2‖ = ‖B.symm (B v.2)‖ := by rw [B.symm_apply_apply]
    _ ≤ _ := B.symm.toContinuousLinearMap.le_opNorm _
    _ < ‖B v.2‖ := mul_lt_of_lt_one_left hp hB

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

open Module ContinuousLinearMap

private lemma equiv (f : X →L[ℝ] Y) (hd : finrank ℝ X = finrank ℝ Y)
    (h : ∀ x, f x = 0 → x = 0) :
    ∃ J : X ≃L[ℝ] Y, ∀ x, J x = f x := by
  have hi : Function.Injective f.toLinearMap := (injective_iff_map_eq_zero _).mpr h
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, hs⟩).toContinuousLinearEquiv, fun _ => rfl⟩

private lemma norm_lt (f : Y →L[ℝ] Y) (h : ∀ y ≠ 0, ‖f y‖ < ‖y‖) : ‖f‖ < 1 := by
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : Y) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ f.continuous.norm.continuousOn
  have hlt : ‖f y‖ < 1 := by
    by_cases he : y = 0
    · simp [he]
    · exact (h y he).trans_le (mem_closedBall_zero_iff.mp hy)
  exact lt_of_le_of_lt (opNorm_le_of_unit_norm (norm_nonneg _) fun z hz =>
    hm (mem_closedBall_zero_iff.mpr hz.le)) hlt

private lemma factor (M : ℝ × Y →L[ℝ] Y)
    (h : ∀ v, v.2 ≠ 0 → ‖v.2‖ < ‖M v‖) :
    ∃ B : Y ≃L[ℝ] Y, ‖B.symm.toContinuousLinearMap‖ < 1 ∧ ∀ v, M v = B v.2 := by
  have zero (v) (hv : M v = 0) : v.2 = 0 := by
    by_contra hn
    have hp := (norm_nonneg _).trans_lt (h v hn)
    rw [hv, norm_zero] at hp
    exact hp.false
  obtain ⟨B, hB⟩ := equiv (M.comp (inr ℝ ℝ Y)) rfl (fun y => zero (0, y))
  change ∀ y, B y = M (0, y) at hB
  refine ⟨B, norm_lt _ ?_, ?_⟩
  · intro y hy
    obtain ⟨y, rfl⟩ := B.surjective y
    have hn : y ≠ 0 := fun he => hy (by rw [he, map_zero])
    change ‖B.symm (B y)‖ < _
    rw [B.symm_apply_apply, hB]
    exact h (0, y) hn
  · intro v
    obtain ⟨y, hy⟩ := B.surjective (M v)
    have he := zero (v - (0, y)) (by rw [map_sub, ← hB, hy, sub_self])
    rw [show v.2 = y from sub_eq_zero.mp he, hy]

/-- Exact splitting from tangential expansion and normal contraction. -/
public lemma split (h : Gain p d A)
    (hd : finrank ℝ X = finrank ℝ (ℝ × Y)) {c : ℝ} (hc : ‖c‖ < 1)
    (he : ∀ x, d (A x) = c * d x) :
    ∃ (e : (ℝ × Y) ≃L[ℝ] X) (a : ℝ →L[ℝ] ℝ) (B : Y ≃L[ℝ] Y),
      ‖a‖ < 1 ∧ ‖B.symm.toContinuousLinearMap‖ < 1 ∧
      (∀ v, A (e v) = e (a v.1, B v.2)) ∧ ∀ v, d (e v) = v.1 := by
  -- Use coordinates d and p ∘ T where T = A - cI maps into ker d.
  let T := A - c • ContinuousLinearMap.id ℝ X
  have t (x) : T x = A x - c • x := rfl
  have dt (x) : d (T x) = 0 := by rw [t, map_sub, he, map_smul, smul_eq_mul, sub_self]
  have inj (x) (hx : d.prod (p.comp T) x = 0) : x = 0 := by
    change (d x, p (T x)) = (0, 0) at hx
    obtain ⟨hx, hy⟩ := Prod.mk.inj hx
    rw [t, map_sub, map_smul, sub_eq_zero] at hy
    by_contra hn
    have gain := h x hn hx
    rw [hy, norm_smul] at gain
    exact gain.not_ge (mul_le_of_le_one_left (norm_nonneg _) hc.le)
  obtain ⟨J, hJ⟩ := equiv _ hd inj
  change ∀ x, J x = (d x, p (T x)) at hJ

  -- In these coordinates, A contracts the first coordinate and
  -- expands the second, even off of ker d.
  let M := ((snd ℝ ℝ Y).comp J.toContinuousLinearMap).comp
    (A.comp J.symm.toContinuousLinearMap)
  have hg (v : ℝ × Y) : v.2 ≠ 0 → ‖v.2‖ < ‖M v‖ := by
    obtain ⟨x, rfl⟩ := J.surjective v
    change _ → _ < ‖(J (A (J.symm (J x)))).2‖
    rw [J.symm_apply_apply, hJ, hJ,
      show T (A x) = A (T x) by rw [t, t, map_sub, map_smul]]
    intro hx
    exact h _ (fun hz => hx (by change p (T x) = 0; rw [hz, map_zero])) (dt x)
  obtain ⟨B, hB, hM⟩ := factor M hg
  have hd' (v) : d (J.symm v) = v.1 := by
    simpa only [J.apply_symm_apply] using congrArg Prod.fst (hJ (J.symm v)).symm
  refine ⟨J.symm, c • ContinuousLinearMap.id ℝ ℝ, B, ?_, hB, ?_, hd'⟩
  · rwa [norm_smul, norm_id, mul_one]
  · intro v
    apply J.injective
    rw [J.apply_symm_apply]
    refine Prod.ext ?_ (hM v)
    rw [hJ]
    change d (A _) = c * v.1
    rw [he, hd']

end Gain

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit
