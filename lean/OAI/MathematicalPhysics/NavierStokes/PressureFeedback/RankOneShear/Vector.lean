module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate
public import OAI.LinearAlgebra.CrossProduct.Adjugate
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.AsymptoticField.Chain

import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Fields on strips and through space: operations
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-!
## Contractive linear and bilinear operations

Predicates on unbundled maps, to require only `Bi b` and use (e.g.)
`Bi.cross.bound` in the vector calculus and price estimates.
They include a sharp (norm) contraction estimate along with linearity,
and so induce CLMs. They will acquire methods for each new quantity;
here we begin with `Lin.smooth` and `Bi.smooth`.
-/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace 𝓡 W]

/-- Linear and contractive. -/
structure Lin (L : X → Y) : Prop where
  add : ∀ x x', L (x + x') = L x + L x'
  smul : ∀ (c : 𝓡) x, L (c • x) = c • L x
  bound : ∀ x, ‖L x‖ ≤ ‖x‖

/-- Bilinear and contractive. -/
structure Bi (B : X → Y → Z) : Prop where
  add_left : ∀ x x' y, B (x + x') y = B x y + B x' y
  smul_left : ∀ (c : 𝓡) x y, B (c • x) y = c • B x y
  add_right : ∀ x y y', B x (y + y') = B x y + B x y'
  smul_right : ∀ (c : 𝓡) x y, B x (c • y) = c • B x y
  bound : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖

namespace Lin
variable {L : X → Y}

def clm (h : Lin L) : X →L[𝓡] Y :=
  (IsLinearMap.mk' L (R := 𝓡) ⟨h.add, h.smul⟩).mkContinuous 1 fun x =>
    by simpa using h.bound x

lemma clm_apply (h : Lin L) (x : X) : h.clm x = L x := rfl

lemma norm (h : Lin L) : ‖h.clm‖ ≤ 1 :=
  h.clm.opNorm_le_bound zero_le_one (fun x => (h.bound x).trans_eq (one_mul _).symm)

lemma of_clm {L : X →L[𝓡] Y} (h : ‖L‖ ≤ 1) : Lin (fun x => L x) :=
  ⟨map_add L, map_smul L, fun x => (L.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) h)⟩

lemma sub (h : Lin L) (x x' : X) : L (x - x') = L x - L x' := map_sub h.clm x x'
lemma zero (h : Lin L) : L 0 = 0 := map_zero h.clm

lemma comp (h : Lin L) {K : W → X} (k : Lin K) : Lin (fun x => L (K x)) :=
  ⟨fun x y => by rw [k.add, h.add], fun c x => by rw [k.smul, h.smul],
    fun x => (h.bound _).trans (k.bound x)⟩

lemma ident : Lin (fun x : X => x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => le_rfl⟩

lemma null : Lin (fun _ : X => (0 : Y)) :=
  ⟨fun _ _ => (zero_add _).symm, fun c _ => (smul_zero c).symm, fun _ => by simp⟩

lemma negative (h : Lin L) : Lin (fun x => -L x) :=
  ⟨fun x y => by rw [h.add, neg_add], fun c x => by rw [h.smul, smul_neg],
    fun x => (norm_neg _).trans_le (h.bound x)⟩

lemma plus [IsUltrametricDist Y] (h : Lin L) {K : X → Y} (k : Lin K) :
    Lin (fun x => L x + K x) :=
  ⟨fun x y => by rw [h.add, k.add, add_add_add_comm],
    fun c x => by rw [h.smul, k.smul, smul_add], fun x =>
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h.bound x) (k.bound x))⟩

lemma sum {ι : Type} [IsUltrametricDist Y] (s : Finset ι)
    {L : ι → X → Y} (h : ∀ i, Lin (L i)) :
    Lin (fun x => ∑ i ∈ s, L i x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction L Lin (fun _ _ h k => plus h k) null (fun i _ => h i)

lemma fst : Lin (fun x : X × Y => x.1) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => le_max_left ..⟩

lemma snd : Lin (fun x : X × Y => x.2) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => le_max_right ..⟩

lemma prod {L : X → Y} {K : X → Z} (h : Lin L) (g : Lin K) :
    Lin (fun x => (L x, K x)) :=
  ⟨fun _ _ => Prod.ext (h.add ..) (g.add ..),
    fun _ _ => Prod.ext (h.smul ..) (g.smul ..),
    fun x => max_le (h.bound x) (g.bound x)⟩

variable {ι : Type} [Fintype ι]

lemma index (i : ι) : Lin (fun x : ι → X => x i) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun x => norm_le_pi_norm x i⟩

lemma single [DecidableEq ι] (i : ι) : Lin (fun x : X => (Pi.single i x : ι → X)) :=
  ⟨Pi.single_add (f := fun _ => X) i,
    Pi.single_smul (f := fun _ => X) (α := 𝓡) i, fun _ => (Pi.norm_single _).le⟩

lemma pi {L : X → ι → Y} (h : ∀ i, Lin (fun x => L x i)) : Lin L :=
  ⟨fun _ _ => funext fun i => (h i).add .., fun _ _ => funext fun i => (h i).smul ..,
    fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).bound x⟩

end Lin

namespace Bi
variable {B : X → Y → Z}

def clm (h : Bi B) : X →L[𝓡] Y →L[𝓡] Z :=
  (LinearMap.mk₂ 𝓡 B h.add_left h.smul_left h.add_right h.smul_right).mkContinuous₂ 1
    fun x y => by rw [one_mul]; exact h.bound x y

lemma norm (h : Bi B) : ‖h.clm‖ ≤ 1 :=
  h.clm.opNorm_le_bound₂ zero_le_one (fun x y => by rw [one_mul]; exact h.bound x y)

lemma sub_right (h : Bi B) (x y y') : B x (y - y') = B x y - B x y' :=
  map_sub (h.clm x) ..

lemma zero_right (h : Bi B) (x) : B x 0 = 0 := map_zero (h.clm x)

lemma fix (h : Bi B) {x} (hx : ‖x‖ ≤ 1) : Lin (B x) :=
  ⟨h.add_right _, fun c y => h.smul_right c x y, fun y =>
    (h.bound x y).trans (mul_le_of_le_one_left (norm_nonneg y) hx)⟩

lemma swap (h : Bi B) : Bi (fun y x => B x y) :=
  ⟨fun _ _ _ => h.add_right .., fun _ _ _ => h.smul_right ..,
    fun _ _ _ => h.add_left .., fun _ _ _ => h.smul_left ..,
    fun y x => (h.bound x y).trans_eq (mul_comm ..)⟩

lemma sub_left (h : Bi B) (x x' y) : B (x - x') y = B x y - B x' y :=
  h.swap.sub_right ..

lemma zero_left (h : Bi B) (y) : B 0 y = 0 := h.swap.zero_right ..

lemma diff (h : Bi B) (x y x' y') :
    B x y - B x' y' = B (x - x') y + B x' (y - y') := by
  rw [h.sub_left, h.sub_right, sub_add_sub_cancel]

lemma before (h : Bi B) {L : W → X} (k : Lin L) : Bi (fun x y => B (L x) y) :=
  ⟨fun x x' y => by rw [k.add, h.add_left], fun c x y => by rw [k.smul, h.smul_left],
    fun x => h.add_right _, fun c x => h.smul_right c _, fun x y =>
      (h.bound ..).trans (mul_le_mul_of_nonneg_right (k.bound x) (norm_nonneg y))⟩

lemma after (h : Bi B) {L : Z → W} (k : Lin L) : Bi (fun x y => L (B x y)) :=
  ⟨fun x x' y => by rw [h.add_left, k.add], fun c x y => by rw [h.smul_left, k.smul],
    fun x y y' => by rw [h.add_right, k.add], fun c x y => by rw [h.smul_right, k.smul],
    fun x y => (k.bound _).trans (h.bound x y)⟩

lemma smul : Bi (fun (c : 𝓡) (x : X) => c • x) :=
  ⟨add_smul, mul_smul, smul_add, fun _ _ _ => smul_comm .., norm_smul_le⟩

lemma pull {X' Y' : Type}
    [NormedAddCommGroup X'] [NormedSpace 𝓡 X'] [NormedAddCommGroup Y'] [NormedSpace 𝓡 Y']
    (h : Bi B) {L : X' → X} {K : Y' → Y} (hl : Lin L) (hk : Lin K) :
    Bi (fun x y => B (L x) (K y)) :=
  ((h.before hl).swap.before hk).swap

lemma prod {C : X → Y → W} (h : Bi B) (k : Bi C) :
    Bi (fun x y => (B x y, C x y)) :=
  ⟨fun _ _ _ => Prod.ext (h.add_left ..) (k.add_left ..),
    fun _ _ _ => Prod.ext (h.smul_left ..) (k.smul_left ..),
    fun _ _ _ => Prod.ext (h.add_right ..) (k.add_right ..),
    fun _ _ _ => Prod.ext (h.smul_right ..) (k.smul_right ..),
    fun _ _ => max_le (h.bound ..) (k.bound ..)⟩

lemma plus [IsUltrametricDist Z] {C : X → Y → Z} (h : Bi B) (k : Bi C) :
    Bi (fun x y => B x y + C x y) :=
  ⟨fun _ _ _ => by rw [h.add_left, k.add_left, add_add_add_comm],
    fun _ _ _ => by rw [h.smul_left, k.smul_left, smul_add],
    fun _ _ _ => by rw [h.add_right, k.add_right, add_add_add_comm],
    fun _ _ _ => by rw [h.smul_right, k.smul_right, smul_add],
    fun x y =>
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h.bound ..) (k.bound ..))⟩

variable {ι : Type}

lemma sum [IsUltrametricDist Z] (s : Finset ι) {B : ι → X → Y → Z} (h : ∀ i, Bi (B i)) :
    Bi (fun x y => ∑ i ∈ s, B i x y) := by
  simp only [← Finset.sum_apply]
  refine Finset.sum_induction B Bi (fun _ _ => plus) ?_ (fun i _ => h i)
  exact ((Bi.smul (X := Y)).before Lin.null).after Lin.null

lemma map_sum (h : Bi B) (s : Finset ι)
    (x) (f : ι → Y) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) :=
  _root_.map_sum (h.clm x) f s

lemma pi [Fintype ι] {B : X → Y → ι → Z} (h : ∀ i, Bi (fun x y => B x y i)) : Bi B :=
  ⟨fun _ _ _ => funext fun i => (h i).add_left ..,
    fun _ _ _ => funext fun i => (h i).smul_left ..,
    fun _ _ _ => funext fun i => (h i).add_right ..,
    fun _ _ _ => funext fun i => (h i).smul_right ..,
    fun x y => (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      fun i => (h i).bound x y⟩

end Bi

end

/-! ## Some contractive operations -/

section

lemma Bi.dot : Bi (fun x y : AsymptoticVector3 => x ⬝ᵥ y) :=
  ⟨add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, norm_dotProduct_le⟩

lemma Bi.cross : Bi (fun x y : AsymptoticVector3 => x ⨯₃ y) :=
  ⟨fun _ _ _ => by rw [map_add]; rfl, fun _ _ _ => by rw [map_smul]; rfl,
    fun x => map_add _, fun _ _ _ => map_smul _ _ _, norm_crossProduct_le⟩

lemma triple_skew (a b c : AsymptoticVector3) : c ⬝ᵥ (a ⨯₃ b) = -(b ⬝ᵥ (a ⨯₃ c)) := by
  rw [← dotProduct_neg, cross_anticomm, triple_product_permutation b]

lemma Bi.mat : Bi (fun x y : AsymptoticMatrix3 => x * y) :=
  ⟨add_mul, smul_mul_assoc, mul_add, mul_smul_comm, norm_matMul_le⟩

lemma Bi.mulVec : Bi (fun (x : AsymptoticMatrix3) (y : AsymptoticVector3) => x *ᵥ y) :=
  ⟨Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    fun c x y => Matrix.mulVec_smul x c y, norm_mulVec_le⟩

lemma Lin.tr : Lin (fun x : AsymptoticMatrix3 => xᵀ) :=
  ⟨Matrix.transpose_add, Matrix.transpose_smul, fun x => x.norm_transpose.le⟩

lemma Lin.row (i : Fin 3) : Lin (fun x : AsymptoticMatrix3 => x i) := index i

lemma Lin.col (i : Fin 3) : Lin (fun x : AsymptoticMatrix3 => x.col i) := (row i).comp tr

/-! ## Axial vector and polarized adjugate -/

lemma Lin.ax : Lin (fun M : AsymptoticMatrix3 => axial M) :=
  ⟨axial_add, axial_linear.map_smul, norm_axial_le⟩

lemma Lin.trace : Lin (fun M : AsymptoticMatrix3 => M.trace) :=
  ⟨Matrix.trace_add, Matrix.trace_smul, norm_trace_ultra⟩

/-- Bilinear operation on matrices, **not** symmetrized. -/
def cof (A B : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  Matrix.of (fun i => A.col (i + 1) ⨯₃ B.col (i + 2))

lemma Bi.cof : Bi cof :=
  Bi.pi (fun _ => Bi.cross.pull (Lin.col _) (Lin.col _))

lemma cof_self (A : AsymptoticMatrix3) : cof A A = A.adjugate :=
  Matrix.ext fun i j => congrFun (adjugate_eq_cross A i).symm j

end

/-! ## Joint regularity toolkit -/

section

open Filter

variable {I : Set 𝓡}

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Spatial derivative along `v`. -/
def dx (v : AsymptoticVector3) (f : Sheet3 X) : Sheet3 X :=
  fun t => dirDerivWithin univ v (f t)

omit [Model X X₀] X₀ in
lemma dt_dirDerivWithin (f : Sheet3 X) (t x) :
    dt f t x = dirDerivWithin univ 1 (f · x) t := by
  exact congrFun (deriv_as_dirDerivWithin _) t

namespace Smooth
variable {f : Sheet3 X}

lemma of_regularOn (ho : IsOpen I) (hf : RegularOn (uncurry f) (I ×ˢ univ)) :
    Smooth I f := ⟨I, ho, Subset.rfl, hf⟩

lemma mono (h : Smooth I f) {I'} (hi : I' ⊆ I) : Smooth I' f := by
  obtain ⟨O, ho, hs, hf⟩ := h
  exact ⟨O, ho, hi.trans hs, hf⟩

lemma joint (h : Smooth I f) : RegularOn (uncurry f) (I ×ˢ univ) := by
  obtain ⟨_, _, hs, hf⟩ := h
  exact hf.mono (prod_mono hs Subset.rfl)

lemma regAt (h : Smooth I f) {t} (ht : t ∈ I) (x) : RegularAt (uncurry f) (t, x) := by
  obtain ⟨_, ho, hs, hf⟩ := h
  exact ⟨_, ho.prod isOpen_univ, ⟨hs ht, trivial⟩, hf⟩

lemma two (h : Smooth I f) {g : Sheet3 Y} (k : Smooth I g) :
    ∃ O, IsOpen O ∧ I ⊆ O ∧ RegularOn (uncurry f)
      (O ×ˢ univ) ∧ RegularOn (uncurry g) (O ×ˢ univ) := by
  obtain ⟨O, ho, hs, hf⟩ := h
  obtain ⟨P, hp, ht, hg⟩ := k
  exact ⟨_, ho.inter hp, subset_inter hs ht,
    hf.mono (prod_mono inter_subset_left Subset.rfl),
    hg.mono (prod_mono inter_subset_right Subset.rfl)⟩

lemma slice (h : Smooth I f) {t} (ht : t ∈ I) : Regular (f t) :=
  h.joint.comp ((.const t : RegularOn (fun _ : AsymptoticVector3 => t) univ).prod .id)
    (fun _ _ => ⟨ht, trivial⟩)

lemma sliceAt (h : Smooth I f) {t} (ht : t ∈ I) (x) : RegularAt (f t) x :=
  (h.slice ht).regAt univ_mem

lemma timeAt (h : Smooth I f) {t} (ht : t ∈ I) (x) : RegularAt (f · x) t :=
  (h.regAt ht x).comp (f := fun t => (t, x)) (RegularAt.id.prod (.const x))

lemma slope (h : Smooth I f) {t} (ht : t ∈ I) (x) : HasDerivAt (f · x) (dt f t x) t :=
  (h.timeAt ht x).diff.hasDerivAt

lemma const (c : X) : Smooth I (fun _ _ => c) :=
  ⟨_, isOpen_univ, subset_univ _, .const c⟩

lemma space : Smooth I (fun _ x => x) :=
  ⟨_, isOpen_univ, subset_univ _, RegularOn.id.snd⟩

lemma time : Smooth I (fun t _ => t) :=
  ⟨_, isOpen_univ, subset_univ _, RegularOn.id.fst⟩

lemma static {f : AsymptoticVector3 → X} (h : Regular f) : Smooth I (fun _ => f) :=
  ⟨_, isOpen_univ, subset_univ _, h.after RegularOn.id.snd⟩

lemma pull (h : Smooth I f) {g} (k : Smooth I g) :
    Smooth I (fun t x => f t (g t x)) := by
  obtain ⟨_, ho, hs, hf, hg⟩ := h.two k
  exact ⟨_, ho, hs, hf.comp (RegularOn.id.fst.prod hg) (fun _ ht => ⟨ht.1, trivial⟩)⟩

lemma retime (h : Smooth I f) {l : 𝓡 → 𝓡} (hl : Regular l) {J} (hj : MapsTo l J I) :
    Smooth J (fun t => f (l t)) := by
  obtain ⟨_, ho, hs, hf⟩ := h
  exact ⟨_, ho.preimage (continuousOn_univ.mp hl.diff.continuousOn), fun _ ht => hs (hj ht),
    hf.comp ((hl.after RegularOn.id.fst).prod RegularOn.id.snd) (fun _ ht => ⟨ht.1, trivial⟩)⟩

lemma dx (h : Smooth I f) (v : AsymptoticVector3) : Smooth I (RankOneShear.dx v f) := by
  obtain ⟨_, ho, hs, hf⟩ := h
  exact ⟨_, ho, hs, hf.sliceCds_right_prod isOpen_univ [v]⟩

lemma dt (h : Smooth I f) : Smooth I (RankOneShear.dt f) := by
  obtain ⟨_, ho, hs, hf⟩ := h
  refine ⟨_, ho, hs, (hf.sliceCds_left_prod ho [1]).congr ?_⟩
  intro ⟨t, x⟩ _
  exact dt_dirDerivWithin f t x

lemma pi {ι : Type} [Fintype ι]
    {f : Sheet3 (ι → X)} (h : ∀ i, Smooth I (fun t x => f t x i)) :
    Smooth I f := by
  choose O ho hs k using h
  exact ⟨_, isOpen_iInter_of_finite ho, subset_iInter hs, RegularOn.pi fun i =>
    (k i).mono (prod_mono (iInter_subset O i) .rfl)⟩

variable [ModelVectorSpace X X₀]

lemma dt_dx (h : Smooth I f) (v : AsymptoticVector3) {t} (ht : t ∈ I) :
    RankOneShear.dt (RankOneShear.dx v f) t = RankOneShear.dx v (RankOneShear.dt f) t := by
  funext x
  rw [dt_dirDerivWithin, show RankOneShear.dt f =
    _ from funext (fun _ => funext (dt_dirDerivWithin f _))]
  exact (h.regAt ht x).dirDerivWithin_swap 1 v

lemma add (h : Smooth I f) {g} (k : Smooth I g) : Smooth I (f + g) := by
  obtain ⟨_, ho, hs, hf, hg⟩ := h.two k
  exact ⟨_, ho, hs, hf.add hg⟩

lemma neg (h : Smooth I f) : Smooth I (-f) := by
  obtain ⟨_, ho, hs, hf⟩ := h
  exact ⟨_, ho, hs, hf.neg⟩

lemma sub (h : Smooth I f) {g} (k : Smooth I g) : Smooth I (f - g) := by
  obtain ⟨_, ho, hs, hf, hg⟩ := h.two k
  exact ⟨_, ho, hs, hf.sub hg⟩

lemma smul {c : Sheet3 𝓡} (hc : Smooth I c) (h : Smooth I f) :
    Smooth I (fun t x => c t x • f t x) := by
  obtain ⟨_, ho, hs, hc, hf⟩ := hc.two h
  exact ⟨_, ho, hs, hc.smul hf⟩

lemma scale (h : Smooth I f) (c : 𝓡) : Smooth I (c • f) :=
  (const c).smul h

end Smooth

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]
variable [FiniteDimensional 𝓡 X] {f : Sheet3 X}

section
variable {W : Type} {W₀ : ℕ → Type} [Model W W₀]
  [NormedAddCommGroup W] [NormedSpace 𝓡 W]
variable {F : W → X} {U : Set W}

lemma Lin.reg {L : X → Y} (h : Lin L) (hf : RegularOn F U) :
    RegularOn (fun x => L (F x)) U :=
  hf.clm h.clm

lemma Bi.reg [FiniteDimensional 𝓡 Y] {D : X → Y → Z} (h : Bi D)
    {g} (hf : RegularOn F U) (hg : RegularOn g U) :
    RegularOn (fun x => D (F x) (g x)) U :=
  hf.bilinear hg h.clm

end

lemma Lin.smooth {L : X → Y} (h : Lin L) (hf : Smooth I f) :
    Smooth I (fun t x => L (f t x)) := by
  obtain ⟨_, ho, hs, hf⟩ := hf
  exact ⟨_, ho, hs, h.reg hf⟩

lemma Bi.smooth [FiniteDimensional 𝓡 Y] {B : X → Y → Z} (h : Bi B) {g}
    (hf : Smooth I f) (hg : Smooth I g) :
    Smooth I (fun t x => B (f t x) (g t x)) := by
  obtain ⟨_, ho, hs, hf, hg⟩ := hf.two hg
  exact ⟨_, ho, hs, h.reg hf hg⟩

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
