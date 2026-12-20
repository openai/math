module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Eval
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Primitive
import OAI.NumberTheory.BSD.RADCOM.EC.AG.PB
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG Sheet

variable {k : Type} [Field k] {X : Space k} {C : Sheet} [C.Linear k] {W : C.Ob}
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

namespace Spot

variable (P : Spot X)
  {U : Bundle X ι} {V : Bundle X κ} {Z : Bundle X τ}
  {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn} {e'' : Matrix τ τ P.aff.Fn}
  {f : Matrix κ ι X.Fn} {g : Matrix τ κ X.Fn}

theorem readMat_back (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V) :
    e' * ((P.readMat e e' f).map (Spec.coord k P.A)) * e⁻¹ = f.map P.y.comap := by
  rw [P.readMat_spec he he' hf, Matrix.mul_assoc, he.mul_inv, Matrix.mul_one]

theorem readMat_splitMono_iff (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) :
    Mat.SplitMono (P.readMat e e' f) ↔ Mat.SplitMono (f.map P.y.comap) := by
  rw [← Spec.splitMono_coord_iff k (P.readMat e e' f)]
  constructor
  · intro h
    rw [← P.readMat_back he he' hf]
    exact ((Mat.SplitMono.of_unit he'.unit).mul h).mul (.of_unit (Mat.unit_inv he.unit))
  · intro h
    rw [P.coord_readMat he he' hf]
    exact ((Mat.SplitMono.of_unit (Mat.unit_inv he'.unit)).mul h).mul (.of_unit he.unit)

theorem readMat_splitMono (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (h : Mat.SplitMono f) :
    Mat.SplitMono (P.readMat e e' f) :=
  (P.readMat_splitMono_iff he he' hf).mpr (h.map _)

theorem readMat_splitEpi_iff (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) :
    Mat.SplitEpi (P.readMat e e' f) ↔ Mat.SplitEpi (f.map P.y.comap) := by
  rw [← Spec.splitEpi_coord_iff k (P.readMat e e' f)]
  constructor
  · intro h
    rw [← P.readMat_back he he' hf]
    exact ((Mat.SplitEpi.of_unit he'.unit).mul h).mul (.of_unit (Mat.unit_inv he.unit))
  · intro h
    rw [P.coord_readMat he he' hf]
    exact ((Mat.SplitEpi.of_unit (Mat.unit_inv he'.unit)).mul h).mul (.of_unit he.unit)

theorem readMat_splitEpi (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (h : Mat.SplitEpi f) :
    Mat.SplitEpi (P.readMat e e' f) :=
  (P.readMat_splitEpi_iff he he' hf).mpr (h.map _)

theorem readMat_split_iff (he : P.Frame U e) (he' : P.Frame V e') (he'' : P.Frame Z e'')
    (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) :
    Mat.Split (P.readMat e e' f) (P.readMat e' e'' g) ↔
      Mat.Split (f.map P.y.comap) (g.map P.y.comap) := by
  rw [← Spec.split_coord_iff k (P.readMat e e' f)]
  constructor
  · intro h
    have hh := h.conj (Mat.unit_inv he.unit) (Mat.unit_inv he'.unit) (Mat.unit_inv he''.unit)
    rwa [Matrix.nonsing_inv_nonsing_inv e'
        ((Matrix.isUnit_iff_isUnit_det _).mp he'.unit),
      Matrix.nonsing_inv_nonsing_inv e''
        ((Matrix.isUnit_iff_isUnit_det _).mp he''.unit),
      P.readMat_back he he' hf, P.readMat_back he' he'' hg] at hh
  · intro h
    rw [P.coord_readMat he he' hf, P.coord_readMat he' he'' hg]
    exact h.conj he.unit he'.unit he''.unit

theorem readMat_split (he : P.Frame U e) (he' : P.Frame V e') (he'' : P.Frame Z e'')
    (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) (h : Mat.Split f g) :
    Mat.Split (P.readMat e e' f) (P.readMat e' e'' g) :=
  (P.readMat_split_iff he he' he'' hf hg).mpr (h.map _)

end Spot

namespace Op

variable (P : Op W X)
  {s : C.Stack ι} {t : C.Stack κ} {r : C.Stack τ}

/-- Evaluate an actor matrix. -/
@[expose] noncomputable def actArr (s : C.Stack ι) (t : C.Stack κ) (M : Matrix κ ι P.A) : C.Arr :=
  s.opMat t (M.map P.act)

section
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

theorem actArr_on {M : Matrix κ ι P.A} : P.actArr s t M :ₒ s.total ⟶ t.total := ⟨rfl,rfl⟩

@[simp] theorem src_actArr (M : Matrix κ ι P.A) :
    (P.actArr s t M).src = s.total := rfl

@[simp] theorem tgt_actArr (M : Matrix κ ι P.A) :
    (P.actArr s t M).tgt = t.total := rfl

theorem actArr_zero : P.actArr s t 0 = s.total.zero t.total := by
  rw [actArr, Matrix.map_zero _ (map_zero _), Stack.opMat_zero]

theorem actArr_add (M N : Matrix κ ι P.A) :
    P.actArr s t (M + N) = P.actArr s t M + P.actArr s t N := by
  unfold actArr
  rw [Matrix.map_add _ (map_add _), Stack.opMat_add]

theorem actArr_mul (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (hr : ∀ i, r.part i = W) (N : Matrix τ κ P.A) (M : Matrix κ ι P.A) :
    P.actArr s r (N * M) = P.actArr t r N ⊚ P.actArr s t M := by
  unfold actArr
  rw [Matrix.map_mul, s.opMat_mul t r hs ht hr]
end

theorem actArr_one (hs : ∀ i, s.part i = W) :
    P.actArr s s 1 = s.total.id := by
  rw [actArr, Matrix.map_one _ (map_zero _) (map_one _), s.opMat_one hs]

theorem actArr_exact (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (hr : ∀ i, r.part i = W) {M : Matrix κ ι P.A} {N : Matrix τ κ P.A}
    (h : Mat.Split M N) :
    Sheet.Exact (P.actArr s t M) (P.actArr t r N) := by
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Arr.mem_im.mp hy
    refine Arr.mem_ker.mpr ⟨(P.actArr s t M).apply_mem x, ?_⟩
    rw [← Arr.comp_apply, ← P.actArr_mul hs ht hr, h.zero, P.actArr_zero]
    rfl
  · intro y hy
    obtain ⟨hy₁,hy₂⟩ := Arr.mem_ker.mp hy
    obtain ⟨_,R,S,_,_,hsum⟩ := h
    refine Arr.mem_im.mpr ⟨_, (P.actArr t s R).apply_mem y, ?_⟩
    have heq := congrArg (P.actArr t t) hsum
    rw [P.actArr_add, P.actArr_mul ht hs ht, P.actArr_mul ht hr ht, P.actArr_one ht] at heq
    have he := congrArg (fun f : C.Arr => f.run y) heq
    rw [Arr.add_apply, Arr.comp_apply, Arr.comp_apply, hy₂, map_zero, add_zero,
      Ob.id_apply (show y ∈ t.total.full from hy₁)] at he
    · exact he
    · exact ⟨rfl,rfl⟩

variable {U : Bundle X ι} {V : Bundle X κ} {Z : Bundle X τ}
  {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn} {e'' : Matrix τ τ P.aff.Fn}
  {f : Matrix κ ι X.Fn} {g : Matrix τ κ X.Fn}

omit [DecidableEq ι] in
theorem arr_eq_actArr : P.arr s t e e' f = P.actArr s t (P.readMat e e' f) := rfl

theorem mat_leftInverse (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (h : Mat.SplitMono f) :
    ∃ M : Matrix ι κ W.End, M * P.mat e e' f = 1 := by
  obtain ⟨A,hA⟩ := P.readMat_splitMono he he' hf h
  use A.map P.act
  rw [mat, ← Matrix.map_mul, hA, Matrix.map_one _ (map_zero _) (map_one _)]

theorem arr_mono (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (h : Mat.SplitMono f) :
    (P.arr s t e e' f).Mono :=
  let ⟨M,hM⟩ := P.mat_leftInverse he he' hf h
  s.mono_opMat t hs ht _ M hM

theorem mat_rightInverse (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (h : Mat.SplitEpi f) :
    ∃ M : Matrix ι κ W.End, P.mat e e' f * M = 1 := by
  obtain ⟨A,hA⟩ := P.readMat_splitEpi he he' hf h
  use A.map P.act
  rw [mat, ← Matrix.map_mul, hA, Matrix.map_one _ (map_zero _) (map_one _)]

theorem arr_epi (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (h : Mat.SplitEpi f) :
    (P.arr s t e e' f).Epi :=
  let ⟨M,hM⟩ := P.mat_rightInverse he he' hf h
  s.epi_opMat t hs ht _ M hM

theorem arr_iso (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (hm : Mat.SplitMono f) (hp : Mat.SplitEpi f) :
    (P.arr s t e e' f).Iso :=
  ⟨P.arr_mono hs ht he he' hf hm, P.arr_epi hs ht he he' hf hp⟩

theorem arr_change_iso {s' : C.Stack ι} {d : Matrix ι ι P.aff.Fn}
    (hs : ∀ i, s.part i = W) (hs' : ∀ i, s'.part i = W)
    (he : P.Frame U e) (hd : P.Frame U d) :
    (P.arr s s' e d 1).Iso :=
  P.arr_iso hs hs' he hd U.one_mem (.of_unit isUnit_one) (.of_unit isUnit_one)

theorem arr_exact (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (hr : ∀ i, r.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e') (he'' : P.Frame Z e'')
    (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) (h : Mat.Split f g) :
    Sheet.Exact (P.arr s t e e' f) (P.arr t r e' e'' g) :=
  P.actArr_exact hs ht hr (P.readMat_split he he' he'' hf hg h)

end Op

end OAI.NumberTheory.BSD.RADCOM.C11
