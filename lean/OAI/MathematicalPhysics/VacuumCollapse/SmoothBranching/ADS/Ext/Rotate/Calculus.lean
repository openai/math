module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Calculus for matching

Local and integral operations on matching terms. In particular:
* matching of clock means (including clock reflection)
* differentiation of matching
* naturality of the optical bracket and trace

In each rule it can suffice to know regularity just on the first side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc

/-! ## Reflecting an integral

Under a clock flip, we want the unit cube average unchanged upon
substituting the reflected coordinates. We don't assume periodicity
for this step (thus we use `1 - θ`, not `-θ`).
-/

variable [Zoom]

section Means

variable [IntegrationTheory]

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

private theorem reflect_k {f : K → B} (hf : Lifts f) :
    ∫ᶻ t, f (1 - t) ∂unitZ = integralZ unitZ f := by
  have h := boxZ_symm_k (a := 0) (b := 1) (hf.restrict _)
  have e (t : K) : Cart.boxMap 1 0 t = 1 - t := by
    change 1 + (0 - 1) * t = _
    rw [zero_sub, neg_one_mul, ← sub_eq_add_neg]
  rw [boxZ_eq_unitZ (hf.restrict _), Cart.content_k, zero_sub, neg_one_smul, neg_inj] at h
  simp only [e] at h
  exact h

omit [IntegrationTheory] in
private theorem lifts_update {X R' : Type} [Reps X R'] {f : X → A} {t : X → K}
    (hf : Lifts f) (i) (ht : Lifts t) :
    Lifts (fun x => Cart.update (f x) i (t x)) := by
  refine LiftsOn.coord_iff.mpr fun j => ?_
  by_cases h : j = i
  · simp only [h, Cart.coord_update_same]
    exact ht
  · simp only [Cart.coord_update_of_ne _ h]
    exact hf.coord.apply j

open Classical in
private theorem reflect_axes (s : Finset (Cart.Index A))
    {f g : A → B} (hf : Lifts f) (hg : Lifts g)
    (h : ∀ x y, (∀ i, Cart.coord y i =
      if i ∈ s then 1 - Cart.coord x i else Cart.coord x i) → f x = g y) :
    integralZ unitZ f = integralZ unitZ g := by
  induction s using Finset.induction_on generalizing f g with
  | empty => rw [show f = g from funext (fun x => h x x (by simp))]
  | @insert i s _ ih =>
    rw [unitZ_update i (hf.restrict _), unitZ_update i (hg.restrict _)]
    have hg' : Lifts (fun t => ∫ᶻ x, g (Cart.update x i t) ∂unitZ) := by
      refine liftsOn_boxZ (.const _) (.const _) ?_
      exact ((lifts_update LiftsOn.id.snd i LiftsOn.id.fst).post hg).restrict _
    rw [← reflect_k hg']
    congr 1
    funext t
    apply ih
    · exact (lifts_update LiftsOn.id i (LiftsOn.const t)).post hf
    · exact (lifts_update LiftsOn.id i (LiftsOn.const _)).post hg
    intro x y e
    refine h _ _ fun j => ?_
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj, Cart.coord_update_of_ne _ hj] using e j

/-- Invariance under reflection of the cube. -/
theorem unitZ_reflect {f : A → B} (hf : Lifts f) :
    ∫ᶻ x, f (Cart.one - x) ∂unitZ = integralZ unitZ f := by
  let := Fintype.ofFinite (Cart.Index A)
  refine reflect_axes Finset.univ ?_ hf ?_
  · exact ((LiftsOn.const _).sub LiftsOn.id).post hf
  · intro x y e
    refine congrArg f (Cart.coord.injective (funext fun i => ?_))
    rw [e, ite_eq_left (Finset.mem_univ _), map_sub, Pi.sub_apply, Cart.coord_one]

/-- Matching integrals with mirrored arguments. -/
theorem unitZ_match {i : Type} [Finite i] {flip : Bool}
    (L : B →ₗ[K] B) {f g : Clock i → B} (hf : Lifts f)
    (h : ∀ ⦃θ θ'⦄, Mirror flip θ θ' → g θ' = L (f θ)) :
    integralZ unitZ g = L (integralZ unitZ f) := by
  cases flip
  · rw [map_integralZ]
    exact integralZ_congr' fun _ _ => h (mirror_false.mpr rfl)
  · rw [← unitZ_reflect hf, map_integralZ]
    refine integralZ_congr' fun θ _ => h (mirror_true.mpr (.inr ?_))
    exact (sub_sub_cancel 1 θ).symm

end

variable {i : Type} [Finite i] {φ : Map} {U : Set K4} {Y : Avg.Port}
  {c : K} {flip : Bool} {d : ℕ}

theorem ProfileMatch.mean {f f' : Raw.Profile (Clock i)}
    (h : ProfileMatch φ U (Mirror flip) f f')
    (hf : ∀ x ∈ U, Lifts (fun θ => f (θ, x))) :
    FieldMatch φ U (Clock.mean f) (Clock.mean f') :=
  fun _ hx => unitZ_match φ.mat.toLinearMap (hf _ hx) (fun _ _ ht => h ht hx)

theorem WaveMatch.mean {f f' : OP i}
    (h : WaveMatch φ Y c (Mirror flip) d f f')
    (hf : ∀ z ∈ Y, Lifts (fun θ => f (θ, z))) :
    PhaseMatch φ Y c d (Clock.mean f) (Clock.mean f') :=
  fun _ hz => unitZ_match (c ^ d • φ.scalar.toLinearMap) (hf _ hz) (fun _ _ ht => h ht hz)

theorem ProfileMatch.osc {f f' : Raw.Profile (Clock i)}
    (h : ProfileMatch φ U (Mirror flip) f f')
    (hf : ∀ x ∈ U, Lifts (fun θ => f (θ, x))) :
    ProfileMatch φ U (Mirror flip) (Clock.osc f) (Clock.osc f') :=
  AdditiveMatch.sub h (h.mean hf).inert

theorem WaveMatch.osc {f f' : OP i}
    (h : WaveMatch φ Y c (Mirror flip) d f f')
    (hf : ∀ z ∈ Y, Lifts (fun θ => f (θ, z))) :
    WaveMatch φ Y c (Mirror flip) d (Clock.osc f) (Clock.osc f') :=
  AdditiveMatch.sub h (h.mean hf).inert

end Means

/-! ## Differentiating a match -/

open Filter

section

variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x : X} {f g : X → A}
variable [ArcTheory] {T : X → X}

/-- Differentiate a local match, when a line through the first point
corresponds to a line through the second point. -/
theorem difZ_match {v w : X} (line : ∀ t : K, T (x + t • v) = T x + t • w)
    (L : A →ₗ[K] A) (hf : HolAt f x)
    (h : ∀ᶠ y in nhdsZ x, g (T y) = L (f y)) :
    difZ g (T x) w = L (difZ f x v) := by
  refine (((hf.hasDifZ v).linear L).congr_line ?_).difZ
  exact ((limZ_line x v).tendsto.eventually h).mono fun t ht => by
    rw [← line, ht]

/-- Criterion relating directions `e` for two frames, for expanding
derivatives in the first frame. Takes a matrix and a separate scale
factor `k`. -/
@[expose]
def FrameRule (T : X → X) (e : Fin 4 → X) (m : RM) (k : K) : Prop :=
  ∀ (x : X) i (t : K), T (x + t • (k • ∑ a, m i a • e a)) = T x + t • e i

variable {e : Fin 4 → X} {m : RM} {k r : K}

private theorem FrameRule.dif_aux (hm : FrameRule T e m k)
    (L : A →ₗ[K] A) (hf : HolAt f x)
    (h : ∀ᶠ y in nhdsZ x, g (T y) = r • L (f y)) (i) :
    difZ g (T x) (e i) = r • L (difZ f x (k • ∑ a, m i a • e a)) :=
  difZ_match (hm x i) (r • L) hf h

theorem FrameRule.dif (hm : FrameRule T e m k)
    (L : A →ₗ[K] A) (hf : HolAt f x)
    (h : ∀ᶠ y in nhdsZ x, g (T y) = r • L (f y)) (i) :
    difZ g (T x) (e i) = ∑ a, m i a • (r * k) • L (difZ f x (e a)) := by
  rw [hm.dif_aux L hf h, hf.difZ_dir_smul, map_smul, ← mul_smul, hf.difZ_dir_sum, map_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [hf.difZ_dir_smul, map_smul, smul_comm]

theorem FrameRule.dif2 (hm : FrameRule T e m k)
    (L : A →ₗ[K] A) (hf : HolAt f x)
    (h : ∀ᶠ y in nhdsZ x, g (T y) = r • L (f y)) (i j) :
    difZ (fun y => difZ g y (e j)) (T x) (e i) =
      ∑ a, m i a • ∑ b, m j b • (r * k * k) • L (difZ (fun y => difZ f y (e b)) x (e a)) := by
  have h₂ := (hf.eventually.and (eventually_eventually_nhdsZ h)).mono fun _ h' =>
    hm.dif_aux L h'.1 h'.2 j
  rw [hm.dif L (hf.holAt_difZ_const _) h₂ i]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have ha := hf.holAt_difZ_const (e a)
  rw [hf.difZ_comm, ha.difZ_dir_smul, map_smul, ← mul_smul, ha.difZ_dir_sum, map_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [ha.difZ_dir_smul, map_smul, smul_comm, hf.difZ_comm]

end

open scoped Matrix

/-! ## Frames for positions and phase points -/

namespace Iso

variable (i : Iso)

theorem sum_axis (j) :
    i.m *ᵥ (∑ a, i.m j a • Pi.single a (1 : K)) = Pi.single j 1 := by
  have h : (∑ a, i.m j a • Pi.single a (1 : K)) = i.mᵀ *ᵥ Pi.single j 1 := by
    ext b
    simp [Pi.single_apply]
  rw [h, Matrix.mulVec_mulVec, orth', Matrix.one_mulVec]

theorem pos_frame :
    FrameRule i.pos (fun j => Pi.single j 1) i.m 1 := by
  intro x j t
  rw [one_smul, pos_add, Matrix.mulVec_smul, sum_axis]

end Iso

namespace Map

theorem x_frame (φ : Map) (c : K) :
    FrameRule (φ.lift c) (fun j => (Pi.single j 1, 0)) φ.iso.m 1 := by
  intro z j t
  apply Prod.ext
  · simp only [lift, Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
    exact φ.iso.pos_frame _ _ _
  · simp [lift, Prod.snd_sum]

theorem p_frame (φ : Map) {c : K} (hc : c ≠ 0) :
    FrameRule (φ.lift c) (fun j => (0, Pi.single j 1)) φ.iso.m c⁻¹ := by
  intro z j t
  apply Prod.ext
  · simp [lift, Prod.fst_sum]
  · simp only [lift, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Matrix.mulVec_add,
      Matrix.mulVec_smul, Iso.sum_axis]
    rw [smul_add, smul_comm c t, smul_inv_smul₀ hc]

end Map

/-! ## Vectors, matrices and contractions -/

namespace Map

variable (φ : Map) (v w : Fin 4 → KC) (b d : KM)

/-- Forward transformation on complex vectors. -/
@[expose]
def vec := φ.iso.mc *ᵥ (φ.scalar ∘ v)

theorem vec_apply (i) : φ.vec v i = ∑ a, φ.iso.m i a • φ.scalar (v a) := by
  simp only [Algebra.smul_def]
  rfl

theorem vec_ofK (x : K4) :
    φ.vec (fun i => x i) = fun i => ((φ.iso.m *ᵥ x) i : KC) := by
  funext i
  simp only [vec, Matrix.mulVec, dotProduct, Iso.mc_apply, Function.comp_apply, scalar_ofK,
    KC.ofK_sum, KC.ofK_mul]

theorem vec_dot : φ.vec v ⬝ᵥ φ.vec w = φ.scalar (v ⬝ᵥ w) := by
  rw [vec, vec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Iso.orth_mc, Matrix.one_mulVec]
  simp only [dotProduct, map_sum, map_mul, Function.comp_apply]

theorem vec_mulVec : φ.vec (b *ᵥ v) = φ.mat b *ᵥ φ.vec v := by
  have h : φ.scalar ∘ (b *ᵥ v) = (b.map φ.scalar) *ᵥ (φ.scalar ∘ v) :=
    funext (φ.scalar.toRingHom.map_mulVec b v)
  rw [vec, h, Matrix.mulVec_mulVec, vec, Matrix.mulVec_mulVec, mat_apply, Iso.mat]
  rw [mul_assoc _ φ.iso.mcᵀ, Iso.orth_mc, mul_one]

theorem mat_entry (i j) :
    φ.mat b i j = ∑ a, φ.iso.m i a • ∑ k, φ.iso.m j k • φ.scalar (b a k) := by
  rw [mat_apply, Iso.mat, mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Algebra.smul_def]
  refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem mat_trace : (φ.mat b).trace = φ.scalar b.trace := by
  rw [mat_apply, Iso.mat, Matrix.trace_mul_comm, ← mul_assoc, Iso.orth_mc, one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

theorem mat_contract :
    ∑ i, ∑ j, φ.mat b i j * φ.mat d i j = φ.scalar (∑ i, ∑ j, b i j * d i j) := by
  have h (x y : KM) : ∑ i, ∑ j, x i j * y i j = (x * yᵀ).trace := rfl
  rw [h, h, ← mat_transpose, ← map_mul, mat_trace]

end Map

/-! ## Optical operations -/

section

variable [ArcTheory] {φ : Map} {Y : Avg.Port} {c : K}

namespace PhaseMatch

open OpticK (Phase brC)

variable {d : ℕ} {F F' G G' : OH} {z : Phase 4}

omit [ArcTheory] in
private theorem near (h : PhaseMatch φ Y c d F F') (hz : NearZ z Y) :
    ∀ᶠ y in nhdsZ z, F' (φ.lift c y) = c ^ d • φ.scalar.toLinearMap (F y) :=
  hz.mono fun _ hy => h hy

theorem dx_match (h : PhaseMatch φ Y c d F F') (hz : NearZ z Y) (hf : HolAt F z) :
    OpticK.dx F' (φ.lift c z) = c ^ d • φ.vec (OpticK.dx F z) := by
  funext i
  have hi := (φ.x_frame c).dif _ hf (h.near hz) i
  rw [mul_one] at hi
  rw [OpticK.dx, hi, Pi.smul_apply, Map.vec_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem dp_match (h : PhaseMatch φ Y c d F F') (hc : c ≠ 0) (hz : NearZ z Y)
    (hf : HolAt F z) :
    OpticK.dp F' (φ.lift c z) = (c ^ d * c⁻¹) • φ.vec (OpticK.dp F z) := by
  funext i
  rw [OpticK.dp, (φ.p_frame hc).dif _ hf (h.near hz) i, Pi.smul_apply, Map.vec_apply,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem hess_match (h : PhaseMatch φ Y c 2 F F') (hc : c ≠ 0) (hz : NearZ z Y)
    (hf : HolAt F z) :
    Matrix.of (fun i j => OpticK.dp (fun y => OpticK.dp F' y j) (φ.lift c z) i) =
    φ.mat (Matrix.of fun i j => OpticK.dp (fun y => OpticK.dp F y j) z i) := by
  refine Matrix.ext fun i j => ?_
  simp only [Map.mat_entry, Matrix.of_apply, OpticK.dp]
  rw [(φ.p_frame hc).dif2 _ hf (h.near hz) i j]
  simp only [pow_two, mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc, one_smul]
  rfl

/-- Bracket with a would-be generator. -/
theorem br (h : PhaseMatch φ Y c d F F') (k : PhaseMatch φ Y c 1 G G')
    (hc : c ≠ 0) (hy : ∀ ⦃y⦄, y ∈ Y → NearZ y Y)
    (hf : ∀ y ∈ Y, HolAt F y) (hg : ∀ y ∈ Y, HolAt G y) :
    PhaseMatch φ Y c d (brC F G) (brC F' G') := by
  have hh (F G : OH) (z) : brC F G z =
      OpticK.dp F z ⬝ᵥ OpticK.dx G z - OpticK.dx F z ⬝ᵥ OpticK.dp G z :=
    Finset.sum_sub_distrib _ _
  intro y hmem
  have hnear := hy hmem
  rw [hh, h.dp_match hc hnear (hf y hmem), k.dx_match hnear (hg y hmem),
    h.dx_match hnear (hf y hmem), k.dp_match hc hnear (hg y hmem), pow_one,
    mul_inv_cancel₀ hc, one_smul, smul_dotProduct, dotProduct_smul, ← mul_smul,
    inv_mul_cancel_right₀ hc, smul_dotProduct, Map.vec_dot, Map.vec_dot, hh, map_sub, smul_sub]

theorem trace_match (h : PhaseMatch φ Y c 2 F F')
    (hc : c ≠ 0) (hy : ∀ ⦃y⦄, y ∈ Y → NearZ y Y)
    (hf : ∀ y ∈ Y, HolAt F y) {M M' : Fin 4 → Fin 4 → OH}
    (hm : ∀ ⦃z⦄, z ∈ Y →
      Matrix.of (fun j k => M' j k (φ.lift c z)) = φ.mat (Matrix.of (fun j k => M j k z))) :
    PhaseMatch φ Y c 0 (Avg.trace M F) (Avg.trace M' F') := by
  intro y hmem
  have hi := φ.mat_contract (Matrix.of (fun j k => M j k y))
    (Matrix.of fun i j => OpticK.dp (fun t => OpticK.dp F t j) y i)
  rw [← hm hmem, ← h.hess_match hc (hy hmem) (hf y hmem)] at hi
  simp only [Matrix.of_apply] at hi
  rw [pow_zero, one_smul, Avg.trace, Avg.trace, hi, map_mul, map_inv₀, map_ofNat]

end PhaseMatch

theorem WaveMatch.br {Θ : Type} {r : Θ → Θ → Prop} {d : ℕ} {f f' g g'}
    (h : WaveMatch φ Y c r d f f') (k : WaveMatch φ Y c r 1 g g')
    (hc : c ≠ 0) (hy : ∀ ⦃y⦄, y ∈ Y → NearZ y Y)
    (hf : ∀ θ, ∀ y ∈ Y, HolAt (Ext.freeze f θ) y) (hg : ∀ θ, ∀ y ∈ Y, HolAt (Ext.freeze g θ) y) :
    WaveMatch φ Y c r d (Avg.br f g) (Avg.br f' g') :=
  fun θ _ ht => (h.freeze ht).br (k.freeze ht) hc hy (hf θ) (hg θ)

end

/-! ## Limits -/

/-- Matching through Picard iteration implies matching at its limit. -/
theorem convs_match {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (L : A →ₗ[K] A) {f g : ℕ → A} {a b}
    (hf : Convs f a) (hg : Convs g b) (h : ∀ n, g n = L (f n)) :
    b = L a := by
  rw [funext h] at hg
  exact hg.limZ.uniq (hf.limZ.linear L)

theorem Map.scalar_convs (φ : Map) (r : K) {f g : ℕ → KC} {a b}
    (hf : Convs f a) (hg : Convs g b) (h : ∀ n, g n = r • φ.scalar (f n)) :
    b = r • φ.scalar a :=
  convs_match (r • φ.scalar.toLinearMap) hf hg h

theorem Map.mat_convs (φ : Map) {f g : ℕ → KM} {a b}
    (hf : Convs f a) (hg : Convs g b) (h : ∀ n, g n = φ.mat (f n)) :
    b = φ.mat a :=
  convs_match φ.mat.toLinearMap hf hg h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
