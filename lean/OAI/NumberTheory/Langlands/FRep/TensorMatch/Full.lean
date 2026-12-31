module

public import OAI.NumberTheory.Langlands.Endpoint
public import OAI.NumberTheory.Langlands.FRep.TensorBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.SchurChar

/-!
# Schur compatibility of tensor matching
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

namespace TensorMatch

open Langlands

variable {W : FRep (QpBar p') (AbsGal F)}
variable {h : X.TensorMatch ι Y ι'}

private theorem generated_schur {k G : Type} [Field k] [Group G]
    {X V : FRep k G} (m : X.TensorGenerated V)
    {n : ℕ} (s : _root_.Equiv.Perm (Fin n) → ℤ) :
    X.TensorGenerated (V.schur s) := by
  refine TensorGenerated.isSubquotient ?_ (V.schur_subquotient s)
  rw [← cl_mem_tensorClasses, cl_tensorPower]
  exact pow_mem (cl_mem_tensorClasses.mpr m) _

theorem Matches.schur (m : h.Matches V W)
    {n : ℕ} (s : _root_.Equiv.Perm (Fin n) → ℤ) :
    h.Matches (V.schur s) (W.schur s) := by
  refine ⟨generated_schur m.left _, generated_schur m.right _, ?_⟩
  filter_upwards [m.roots.degreeOne] with v hv
  have he (k : ℕ) :
      ∃ t, V.char (v.aFrob ^ k) = ι t ∧ W.char (v.aFrob ^ k) = ι' t := by
    rw [← sum_roots, ← sum_roots, roots_pow, roots_pow]
    exact (hv.pow k).sum
  choose t ht ht' using he
  rw [aFrobTrace, aFrobTrace]
  refine ⟨MvPolynomial.eval₂Hom (Rat.castHom _) t (schurPoly s), ?_, ?_⟩
  · rw [MvPolynomial.map_eval₂Hom, Subsingleton.elim (ι.comp _) (Rat.castHom _)]
    exact V.char_schur' _ _ fun j _ => (ht j).symm
  · rw [MvPolynomial.map_eval₂Hom, Subsingleton.elim (ι'.comp _) (Rat.castHom _)]
    exact W.char_schur' _ _ fun j _ => (ht' j).symm

variable (h) in
include h in
theorem full : X.FullMatch ι Y ι' where
  toTensorMatch := h
  equivalence := ⟨h.equiv, fun hv hw => h.equiv_cl hv hw⟩
  simple m := Matches.simple_iff (h := h) m
  multiplicity m n := Matches.multiplicity (h := h) m n
  dual m := Matches.dual (h := h) m
  galRes m _ _ _ f :=
    ⟨m.1.comp _, m.2.1.comp _,
      m.2.2.galRes f (h.left.ok m.1).2 (h.right.ok m.2.1).2⟩
  schur m _ s := Matches.schur (h := h) m s

end TensorMatch

end OAI.NumberTheory.Langlands.FRep
