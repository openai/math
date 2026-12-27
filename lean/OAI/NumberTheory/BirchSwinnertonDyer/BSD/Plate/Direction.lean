module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth

/-! Differentiating vector-valued functions along complex tangent vectors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Module Filter Blade
open scoped Topology

namespace CVec
variable {E F G : Type}
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
  [AddCommGroup G] [Module ℝ G]

omit [FiniteDimensional ℝ E] in
lemma sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (u : CVec E) :
    ∑ i, u (realDual b i) • vec (b i) = u := by
  refine (realDual b).ext fun j => ?_
  classical
  simp [LinearMap.sum_apply,realDual_basis]

@[elab_as_elim] lemma induction {P : CVec E → Prop} (real : ∀ v, P (vec v))
    (add : ∀ i j, P i → P j → P (i+j))
    (smul : ∀ c : ℂ, ∀ i, P i → P (c • i)) (u) : P u := by
  rw [← sum (finBasis ℝ E) u]
  exact Finset.sum_induction _ P add (by simpa using real 0) fun _ _ => smul _ _ (real _)

variable (E F) in
lemma exists_extend : ∃ t : (E →ₗ[ℝ] F) →ₗ[ℂ] CVec E →ₗ[ℂ] F, ∀ f v, t f (vec v) = f v := by
  let b := finBasis ℝ E
  let t : (E →ₗ[ℝ] F) →ₗ[ℂ] CVec E →ₗ[ℂ] F := {
    toFun := fun f =>
      { toFun := fun u => ∑ i, u (realDual b i) • f (b i)
        map_add' := by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by simp [Finset.smul_sum, mul_smul] }
    map_add' := by intros; ext; simp [smul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c f
      refine LinearMap.ext fun u => ?_
      simp [smul_comm _ c, Finset.smul_sum] }
  refine ⟨t,fun f v => ?_⟩
  change (∑ i, vec v (realDual b i) • f (b i)) = _
  have h (x : ℝ) (w : F) : (x : ℂ) • w = x • w := IsScalarTower.algebraMap_smul ℂ x w
  simp only [vec_apply,realDual_apply,h,← map_smul, ← map_sum,b.sum_repr]

/-- Complex-linear extension from real to complexified vectors. -/
def extend : (E →ₗ[ℝ] F) →ₗ[ℂ] CVec E →ₗ[ℂ] F := (exists_extend E F).choose

lemma extend_vec (f : E →ₗ[ℝ] F) (v) : extend f (vec v) = f v :=
  (exists_extend E F).choose_spec ..


lemma extend_cov (l : Cov E) (u) : extend l u = u l := by
  induction u using induction with
  | real => rw [extend_vec]; rfl
  | add => simp [*]
  | smul => simp [*]

lemma extend_pre [FiniteDimensional ℝ G] (f : E →ₗ[ℝ] F) (p : G →ₗ[ℝ] E) (u) :
    extend (f.comp p) u = extend f (u.comp (pre p)) := by
  induction u using induction with
  | real v =>
    change _ = extend f (vec (p v))
    rw [extend_vec,extend_vec]; rfl
  | add => rw [LinearMap.add_comp,map_add,map_add]; simp [*]
  | smul => rw [LinearMap.smul_comp,map_smul,map_smul]; simp [*]

lemma extend_post [Module ℂ G] [IsScalarTower ℝ ℂ G] (L : F →ₗ[ℂ] G) (f : E →ₗ[ℝ] F) (u) :
    extend ((L.restrictScalars ℝ).comp f) u = L (extend f u) := by
  induction u using induction with
  | real => rw [extend_vec,extend_vec]; rfl
  | add => simp [*]
  | smul => simp [*]

variable (J : Turn E) (f : E →ₗ[ℝ] F)

lemma extend_plus (v) :
    extend f (J.plus v) = (2:ℂ)⁻¹ • (f v - Complex.I • f (J.i v)) := by
  rw [J.plus_eq,map_smul,map_sub,map_smul,extend_vec,extend_vec]

lemma extend_minus (v) :
    extend f (J.minus v) = (2:ℂ)⁻¹ • (f v + Complex.I • f (J.i v)) := by
  rw [J.minus_eq,map_smul,map_add,map_smul,extend_vec,extend_vec]

lemma respects_iff : J.Respects (Turn.std F) f ↔ ∀ v, extend f (J.minus v) = 0 := by
  simp only [extend_minus,smul_eq_zero,inv_eq_zero,OfNat.ofNat_ne_zero,false_or]
  refine forall_congr' fun v => ?_
  rw [Turn.i_std]
  constructor
  · intro h; rw [h,smul_smul,Complex.I_mul_I]; simp
  · intro h
    rw [eq_neg_of_add_eq_zero_left h,smul_neg,smul_smul,Complex.I_mul_I]
    simp

end CVec

namespace Stage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  (M : Stage X) {N : Stage Y} {f g : X → F} {x : X}

/-- Complexified derivative. -/
def cdv (f : X → F) (x) : CVec (M.Tx x) →ₗ[ℂ] F := CVec.extend (M.dv f x)

lemma cdv_vec (f : X → F) (x v) : M.cdv f x (vec v) = M.dv f x v :=
  CVec.extend_vec _ _

lemma cdv_vec_room (f : E → F) (x v : E) :
    (Room E).cdv f x (vec (E := E) v) = (Room E).dv f x v := cdv_vec ..

lemma cdv_complex (f : X → ℂ) (x u) : M.cdv f x u = u (M.dv f x) :=
  CVec.extend_cov _ _

lemma cdv_congr (e : f =ᶠ[𝓝 x] g) : M.cdv f x = M.cdv g x := by
  unfold cdv; rw [M.dv_congr e]

lemma cdv_const (c : F) (x) : M.cdv (fun _ => c) x = 0 := by
  rw [cdv,dv_const,map_zero]

variable {M}
namespace SmoothAt
variable (hf : M.SmoothAt (Room F) f x) (hg : M.SmoothAt (Room F) g x)
include hf

lemma cdv_neg : M.cdv (fun y => -f y) x = - M.cdv f x := by
  unfold cdv; rw [hf.dv_neg,map_neg]

lemma cdv_linear (L : F →ₗ[ℂ] G) (u) :
    M.cdv (fun y => L (f y)) x u = L (M.cdv f x u) := by
  change M.cdv (fun y => (L.restrictScalars ℝ) (f y)) x u = _
  rw [cdv,hf.dv_linear,CVec.extend_post]
  rfl

lemma cdv_const_smul (c : ℂ) : M.cdv (fun y => c • f y) x = c • M.cdv f x :=
  by
    unfold cdv; rw [hf.dv_const_smul,map_smul]

lemma cdv_smul {r} (hr : M.SmoothAt (Room ℂ) r x) (u) :
    M.cdv (fun y => r y • f y) x u = r x • M.cdv f x u + M.cdv r x u • f x := by
  induction u using CVec.induction with
  | real => rw [cdv_vec,cdv_vec,cdv_vec,hr.dv_smul hf,add_comm]
  | add => simp only [map_add, *, smul_add, add_smul]; abel
  | smul c u ih => simp only [map_smul,ih,smul_add,smul_comm c (r x),smul_assoc]

include hg in
lemma cdv_add : M.cdv (fun y => f y + g y) x = M.cdv f x + M.cdv g x := by
  unfold cdv; rw [hf.dv_add hg,map_add]

include hg in
lemma cdv_sub : M.cdv (fun y => f y - g y) x = M.cdv f x - M.cdv g x := by
  unfold cdv; rw [hf.dv_sub hg,map_sub]
omit hf

lemma cdv_trans {r : X → Y} {p} (hr : M.SmoothAt N r x) (hp : N.SmoothAt (Room F) p (r x)) (u) :
    M.cdv (fun y => p (r y)) x u = N.cdv p (r x) (u.comp (pre (M.D N r x))) := by
  unfold cdv; rw [hr.dv_trans hp,CVec.extend_pre]

variable {z : E} {s : E → F} (hs : (Room E).SmoothAt (Room F) s z)
include hs

lemma dv_const_vec (v : E) :
    (Room E).SmoothAt (Room F) (fun y => (Room E).dv s y v) z :=
  smoothAt_clm_iff.mp hs.fderiv v

lemma cdv (u : CVec E) :
    (Room E).SmoothAt (Room F) (fun y => (Room E).cdv s y u) z := by
  induction u using CVec.induction with
  | real => simp only [cdv_vec_room]; exact hs.dv_const_vec _
  | add _ _ h k => simp only [map_add]; exact h.add k
  | smul _ _ h => simp only [map_smul]; exact h.const_smul _

lemma dv_dv (u v : E) :
    (Room E).dv (fun y => (Room E).dv s y u) z v =
    (Room E).dv (fun y => (Room E).dv s y v) z u := by
  let L (v : E) := ContinuousLinearMap.apply ℝ F v
  change (Room E).dv (fun y => L u (_root_.fderiv ℝ s y)) z v =
    (Room E).dv (fun y => L v (_root_.fderiv ℝ s y)) z u
  rw [hs.fderiv.dv_clm,hs.fderiv.dv_clm]
  exact hs.contDiffAt.isSymmSndFDerivAt (by simp) v u

lemma cdv_cdv (u v : CVec E) :
    (Room E).cdv (fun y => (Room E).cdv s y u) z v =
    (Room E).cdv (fun y => (Room E).cdv s y v) z u := by
  induction u using CVec.induction with
  | add => simp only [map_add,(hs.cdv _).cdv_add (hs.cdv _), LinearMap.add_apply, *]
  | smul => simp only [map_smul,(hs.cdv _).cdv_const_smul, LinearMap.smul_apply, *]
  | real u =>
    induction v using CVec.induction with
    | add => simp only [map_add,(hs.cdv _).cdv_add (hs.cdv _), LinearMap.add_apply, *]
    | smul => simp only [map_smul,(hs.cdv _).cdv_const_smul, LinearMap.smul_apply, *]
    | real v => simp only [cdv_vec_room]; exact hs.dv_dv ..

lemma dv_cdv (u : CVec E) (v : E) :
    (Room E).dv (fun y => (Room E).cdv s y u) z v =
    (Room E).cdv (fun y => (Room E).dv s y v) z u := by
  simpa only [cdv_vec_room] using hs.cdv_cdv u (vec v)

omit hs

lemma cdv_mul {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
    {p q} (hp : M.SmoothAt (Room A) p x) (hq : M.SmoothAt (Room A) q x) (u) :
    M.cdv (fun y => p y * q y) x u = M.cdv p x u * q x + p x * M.cdv q x u := by
  induction u using CVec.induction with
  | real => rw [cdv_vec,cdv_vec,cdv_vec,hp.dv_mul hq]
  | add => simp only [map_add, *, mul_add,add_mul]; abel
  | smul => simp only [map_smul, *, smul_add,smul_mul_assoc,mul_smul_comm]

end SmoothAt

namespace Good

variable {α : E → Blade E} {z} (h : (Room E).Good α z)
include h

lemma cdv (u : CVec E) :
    (Room E).Good (fun y => (Room E).cdv α y u) z :=
  good_room_iff.mpr (h.smooth.cdv u)

lemma contract_const (u : CVec E) : (Room E).Good (fun y => contract u (α y)) z :=
  good_room_iff.mpr (h.smooth.linear ((contract u).restrictScalars ℝ))

lemma contract_d (u : CVec E) :
    contract u ((Room E).d α z) + (Room E).d (fun y => contract u (α y)) z =
      (Room E).cdv α z u := by
  let K (u : CVec E) : (Room E).Form := (fun y => contract u (α y))
  induction u using CVec.induction with
  | real v => rw [cdv_vec_room, ← cut_eq]; exact h.cartan v
  | add i j a b =>
    rw [map_add,map_add]
    simp only [LinearMap.add_apply]
    rw [← a, ← b,show (fun y => contract i (α y) + contract j (α y)) = K i + K j from rfl,
      map_add,Pi.add_apply]
    unfold K; abel
  | smul c i a =>
    rw [map_smul,map_smul]
    simp only [LinearMap.smul_apply]
    rw [show (fun y => c • contract i (α y)) = c • K i from rfl,
      map_smul, Pi.smul_apply, ← a, smul_add]


lemma d_cdv (u : CVec E) :
    (Room E).d (fun y => (Room E).cdv α y u) z =
      (Room E).cdv (fun y => (Room E).d α y : E → Blade E) z u := by
  let K (u : CVec E) : (Room E).Form := (fun y => (Room E).cdv α y u)
  induction u using CVec.induction with
  | real v => simp only [cdv_vec_room]; exact h.d_fderiv_vec v
  | add i j a b =>
    simp only [map_add]
    rw [← a, ← b]
    exact congrFun (map_add (Room E).d (K i) (K j)) z
  | smul c i a =>
    simp only [map_smul]
    rw [← a]
    exact congrFun (map_smul (Room E).d c (K i)) z

end Good
end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
