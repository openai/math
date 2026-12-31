module

public import OAI.NumberTheory.Langlands.AG.BComplex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import OAI.NumberTheory.Langlands.IsBC.MapTensor
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor of complexes
-/

@[expose] public section
open TensorProduct
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {P P' : BComplex R} {Q Q' : BComplex S} {Z Z' : BComplex T}

/-- Grading involution -/
def sign (P : BComplex R) : P.M →ₗ[R] P.M :=
  P.join fun i => if i % 2 = 0 then LinearMap.id else -LinearMap.id

lemma Deg.sign {x : P.M} {i} (h : P.Deg i x) :
    P.sign x = if i % 2 = 0 then x else -x := by
  rw [BComplex.sign,h.join]
  split <;> rfl

lemma Deg.signed {x : P.M} {i} (h : P.Deg i x) : P.Deg i (P.sign x) := by
  rw [h.sign]
  split
  · exact h
  · exact h.neg

@[simp] lemma p_sign (P : BComplex R) (i x) :
    P.p i (P.sign x) = P.sign (P.p i x) :=
  p_comm (fun _ _ h => h.signed) i x

@[simp] lemma sign_sign (P : BComplex R) (x) : P.sign (P.sign x) = x := by
  induction x using P.inductionOn with
  | deg i x h => rw [h.signed.sign,h.sign]; split <;> simp
  | add => simp [*]

@[simp] lemma sign_d (P : BComplex R) (x) : P.sign (P.d x) = -P.d (P.sign x) := by
  induction x using P.inductionOn with
  | deg i x h => rw [h.d.sign,h.sign]; split_ifs <;> first | omega | simp
  | add => simp [*,add_comm]

@[simp] lemma sign_m (f : Map σ P Q) (x) : Q.sign (f.m x) = f.m (P.sign x) := by
  induction x using P.inductionOn with
  | deg i x h => rw [(h.map f).sign,h.sign]; split <;> simp
  | add => simp [*]

section
variable (A B : BComplex R)

/-- Induct by degree of left factor -/
@[elab_as_elim] lemma tensorInd {motive : A.M ⊗[R] B.M → Prop} (x)
    (mem : ∀ n x y, A.Deg n x → motive (x ⊗ₜ y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  induction x with
  | tmul x y =>
    induction x using A.inductionOn with
    | deg => exact mem _ _ _ ‹_›
    | add => rw [add_tmul]; exact add _ _ ‹_› ‹_›
  | add => exact add _ _ ‹_› ‹_›

def tensorP (i : ℤ) : (A.M ⊗[R] B.M) →ₗ[R] (A.M ⊗[R] B.M) :=
  TensorProduct.lift (A.join fun n => TensorProduct.curry (TensorProduct.map LinearMap.id (B.p (i-n))))

def tensorD : (A.M ⊗[R] B.M) →ₗ[R] (A.M ⊗[R] B.M) :=
  TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sign B.d

lemma tensorP_tmul (i : ℤ) {x n} (h : A.Deg n x) (y) :
    tensorP A B i (x ⊗ₜ y) = x ⊗ₜ B.p (i-n) y := by
  rw [tensorP, TensorProduct.lift.tmul, h.join]
  simp

@[simp] lemma tensorD_tmul (x y) :
    tensorD A B (x ⊗ₜ y) = A.d x ⊗ₜ y + A.sign x ⊗ₜ B.d y := by simp [tensorD]

@[elab_as_elim] lemma tensorInd₂ {motive : A.M ⊗[R] B.M → Prop} (x)
    (mem : ∀ n m x y, A.Deg n x → B.Deg m y → motive (x ⊗ₜ y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  refine tensorInd A B x ?_ add
  intro n x y h
  induction y using B.inductionOn with
  | deg => exact mem _ _ _ _ h ‹_›
  | add => rw [tmul_add]; exact add _ _ ‹_› ‹_›

lemma tensorP_sep (x y) (h : ∀ i, tensorP A B i x = tensorP A B i y) : x = y := by
  let t := (A.grades ×ˢ B.grades).image fun i => i.1 + i.2
  have e (x) : ∑ i ∈ t, tensorP A B i x = x := by
    induction x using tensorInd₂ A B with
    | mem n m x y h g =>
      by_cases hn : n ∈ A.grades
      · by_cases hm : m ∈ B.grades
        · have ht : m+n ∈ t := Finset.mem_image.mpr ⟨(n,m),by simp [hn,hm],add_comm _ _⟩
          simp [tensorP_tmul A B _ h, g.p, sub_eq_iff_eq_add, apply_ite, ht]
        · simp [g.eq.symm.trans (p_of_notMem hm y)]
      · simp [h.eq.symm.trans (p_of_notMem hn x)]
    | add => simp [Finset.sum_add_distrib, *]
  rw [← e x, ← e y]
  simp [h]

/-- Tensor product -/
abbrev tensor : BComplex R where
  M := ModuleCat.of R (A.M ⊗[R] B.M)
  p := tensorP A B
  d := tensorD A B
  p_p i j x := by
    induction x using tensorInd A B with
    | mem n x y h => by_cases e : i = j <;> simp [tensorP_tmul A B _ h,e]
    | add => split <;> simp_all
  bound := by
    obtain ⟨l,u,h⟩ := A.bound
    obtain ⟨s,t,g⟩ := B.bound
    refine ⟨l+s,u+t,fun i hi x => ?_⟩
    induction x using tensorInd A B with
    | mem n x y hx =>
      by_cases e : n < l ∨ u < n
      · simp [hx.eq.symm.trans (h _ e x)]
      · rw [tensorP_tmul A B _ hx, g _ (by omega), tmul_zero]
    | add => simp [*]
  sep := tensorP_sep A B
  p_d i x := by
    induction x using tensorInd A B with
    | mem n x y h =>
      rw [tensorD_tmul, map_add, tensorP_tmul A B _ h.d, tensorP_tmul A B _ h.signed,
        tensorP_tmul A B _ h, tensorD_tmul, p_d, show i-(n+1) = i-1-n by omega,
        show i-n-1 = i-1-n by omega]
    | add => simp [*]
  d_d x := by
    induction x using tensorInd A B with
    | mem => simp [neg_tmul]
    | add => simp [*]

@[simp] lemma d_tmul (x y) :
    (A.tensor B).d (x ⊗ₜ y) = A.d x ⊗ₜ y + A.sign x ⊗ₜ B.d y := tensorD_tmul ..

lemma p_tmul {x n} (h : A.Deg n x) (i y) :
    (A.tensor B).p i (x ⊗ₜ y) = x ⊗ₜ B.p (i - n) y := tensorP_tmul _ _ _ h _

end

lemma Deg.tensor {n m x y} (h : P.Deg n x) (g : P'.Deg m y) :
    (P.tensor P').Deg (n+m) (x ⊗ₜ y) := by
  rw [Deg,p_tmul _ _ h,show n+m-n=m by omega,g.eq]

/-- Tensor maps -/
def Map.tensor (f : Map σ P Q) (g : Map σ P' Q') : Map σ (P.tensor P') (Q.tensor Q') where
  m := TensorProduct.map f.m g.m
  p_m i x := by
    induction x using tensorInd P P' with
    | mem n x y h => rw [map_tmul, p_tmul _ _ (h.map f), Map.p_m, p_tmul _ _ h, map_tmul]
    | add => simp [*]
  d_m x := by
    induction x using tensorInd P P' with
    | mem => simp
    | add => simp [*]

@[simp] lemma tensor_m (f : Map σ P Q) (g : Map σ P' Q') (x y) :
    (f.tensor g).m (x ⊗ₜ y) = f.m x ⊗ₜ g.m y := map_tmul ..

lemma Rel.tensor₁ {f f' : Map σ P Q} (h : f ≈ₕ f') (g : Map σ P' Q') :
    f.tensor g ≈ₕ f'.tensor g := by
  obtain ⟨u,p,d⟩ := h
  have hu {n x} (hx : P.Deg n x) : Q.Deg (n-1) (u x) := by simp [Deg,p,hx.eq]
  refine ⟨TensorProduct.map u g.m, fun i z => ?_, fun z => ?_⟩
  · induction z using tensorInd P P' with
    | mem n x y hx =>
      rw [map_tmul,p_tmul _ _ (hu hx),p_tmul _ _ hx,map_tmul,Map.p_m,
        show i-(n-1)=i+1-n by omega]
    | add => simp [*]
  · induction z using tensorInd P P' with
    | mem n x y hx =>
      have e : u (P.sign x) = -Q.sign (u x) := by
        rw [hx.sign,(hu hx).sign]
        split_ifs <;> first | omega | simp
      rw [tensor_m,tensor_m, ← sub_tmul,d]
      simp [e,add_tmul,neg_tmul]
      abel
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, hx, hy]
      abel

lemma Rel.tensor₂ {g g' : Map σ P' Q'} (h : g ≈ₕ g') (f : Map σ P Q) :
    f.tensor g ≈ₕ f.tensor g' := by
  obtain ⟨u,p,d⟩ := h
  refine ⟨TensorProduct.map (f.m.comp P.sign) u, fun i z => ?_, fun z => ?_⟩
  · induction z using tensorInd P P' with
    | mem n x y hx =>
      rw [map_tmul,LinearMap.comp_apply,p_tmul _ _ (hx.signed.map f),p_tmul _ _ hx,
        map_tmul,p,show i-n+1=i+1-n by omega]
      rfl
    | add => simp [*]
  · induction z using tensorInd P P' with
    | mem =>
      rw [tensor_m,tensor_m, ← tmul_sub,d]
      simp [tmul_add,neg_tmul]
      abel
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, hx, hy]
      abel

lemma Rel.tensor {f f' : Map σ P Q} {g g' : Map σ P' Q'}
    (h : f ≈ₕ f') (j : g ≈ₕ g') : f.tensor g ≈ₕ f'.tensor g' :=
  (h.tensor₁ g).trans (j.tensor₂ f')

lemma tensor_ext {f g : Map σ (P.tensor P') Q}
    (e : ∀ x y, f.m (x ⊗ₜ y) = g.m (x ⊗ₜ y)) : f = g :=
  Map.ext (TensorProduct.ext' e)

lemma tensor_comp (f : Map σ P Q) (g : Map σ P' Q') (i : Map τ Q Z) (j : Map τ Q' Z') :
    (i.tensor j).comp (f.tensor g) = (i.comp f).tensor (j.comp g) :=
  tensor_ext (fun x y => by rw [comp_m, tensor_m, tensor_m, tensor_m, comp_m, comp_m])

lemma tensor_id (P P' : BComplex R) : P.id.tensor P'.id = (P.tensor P').id :=
  tensor_ext (fun x y => by rw [tensor_m]; rfl)

lemma Map.IsEqv.tensor {A B : BComplex R} {f : Hom P A} {g : Hom P' B}
    (hf : f.IsEqv) (hg : g.IsEqv) : (f.tensor g).IsEqv := by
  obtain ⟨i,h₁,h₂⟩ := hf
  obtain ⟨j,h₃,h₄⟩ := hg
  refine ⟨i.tensor j, ?_, ?_⟩
  · rw [tensor_comp,←tensor_id]
    exact h₁.tensor h₃
  · rw [tensor_comp,←tensor_id]
    exact h₂.tensor h₄

lemma Map.IsCart.tensor {f : Map σ P Q} {g : Map σ P' Q'}
    (hf : f.IsCart) (hg : g.IsCart) : (f.tensor g).IsCart := by
  obtain ⟨A,u,i,hu,hi,hf⟩ := hf
  obtain ⟨B,v,j,hv,hj,hg⟩ := hg
  exact ⟨A.tensor B,u.tensor v,i.tensor j,hu.tensor hv,hi.tensor hj,
    by rw [tensor_comp]; exact hf.tensor hg⟩

lemma IsPerf.tensor (h : P.IsPerf) (i : P'.IsPerf) : (P.tensor P').IsPerf := by
  have := h.projective
  have := i.projective
  have := h.finite
  have := i.finite
  change FiniteProjective R (P.M ⊗[R] P'.M)
  constructor <;> infer_instance

lemma IsZero.tensor (h : P.IsZero ∨ P'.IsZero) : (P.tensor P').IsZero := by
  rw [IsZero,←tensor_id]
  rcases h with h|h
  · refine (Rel.tensor₁ h _).trans (Rel.of (tensor_ext fun x y => ?_))
    rw [tensor_m]; simp
  · refine (Rel.tensor₂ h _).trans (Rel.of (tensor_ext fun x y => ?_))
    rw [tensor_m]; simp

end OAI.NumberTheory.Langlands.AG.BComplex
