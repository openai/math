module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Gesso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Bushel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Application of bead splittings to pool flags
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.SplitImpl
open _root_.CategoryTheory CategoryTheory Log Zest

variable {C : Context} {U V W : Primary} {i : U ⟶ V} {q : V ⟶ W} {P : Pool C}

lemma tends {f : P.D U ⟶ P.D V} (a : P.Follows f) : P.Filtered f := by
  have t := Retains.fil.keep .fil a
  have k := congrArg (fun g => P.incF U ≫ g ≫ P.projJ V) t
  simpa [Filtered] using k.symm

public theorem exists_splitFamily (C : Context) (h : Coeff.Designated i.hom q.hom) :
    Nonempty (SplitFamily C i q) := by
  obtain ⟨d,r,s,a,b⟩ := splittingD C i q h
  exact ⟨⟨fun P => ⟨d P, tends (a P), tends (b P)⟩, r,s⟩⟩

def poolTint (P : Pool C) (p : Nat.Primes) : Tint P.funD p where
  Q := Raw (C.R.F p)
  pen := dip C p
  scl := (Raw.unit C.R.A).finite p
  jet V := P.jetD V p
  col := P.jetD_mapD p

lemma zero {f : P.D U ⟶ P.D V} (h : P.Filtered f) (p : Nat.Primes) :
    (P.jetD U p).Carries (P.jetD V p) (U.flag p 0) (V.flag p 0) ((dip C p).map f) := by
  intro v hv
  have t : _ ≫ (dip C p).map (P.incF U) = (P.jetD U p).col v :=
    P.jetF_incF U p ⟨_,hv⟩
  rw [← t,Category.assoc, ← Functor.map_comp, ← h.inc,Functor.map_comp]
  exact ((P.lands_incF V p).pre _).pre _

public lemma follows (t : P.FilteredSplit i q) (h : Coeff.Designated i.hom q.hom) :
    P.Follows t.r ∧ P.Follows t.s :=
  let k (p j) := (poolTint P p).first (i := i) (q := q) h t.toSplitting (zero t.filtered_s p) j
  ⟨fun p j => (k p j).1, fun p j => (k p j).2⟩

variable (P)

local instance (q : Nat.Primes) :
    (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af q)).Faithful := by
  have := Raw.faithful_baseChange _ C.R.W.aAQ_injective
  have := Raw.faithful_baseChange _ (C.R.af_injective q)
  infer_instance

private lemma vanish {X : Raw C.R.A} (q : Nat.Primes)
    (e : (𝟙 (X.finite q)) = 0) :
    Limits.IsZero X := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af q)).map_injective
  rw [CategoryTheory.Functor.map_id,Functor.map_zero]
  exact e

public theorem vanishJ (w : V.obj.DRWeights 0 0) : Limits.IsZero (P.J V) := by
  obtain ⟨q⟩ := (show Nonempty Nat.Primes from ⟨⟨2,Nat.prime_two⟩⟩)
  have ht : V.fil q = ⊤ := ((MatRep.drWeights_iff ..).mp (w.localRep q)).2.1
  apply vanish q
  apply (P.jetJ V q).col_ext
  intro x
  obtain ⟨x,rfl⟩ := V.tan_surjective q x
  have e : V.tan q x = 0 := by rw [← LinearMap.mem_ker,V.ker_tan,ht]; trivial
  rw [e,Columns.col_zero]; simp

public theorem vanishF (w : V.obj.DRWeights 1 1) : Limits.IsZero (P.F V) := by
  obtain ⟨q⟩ := (show Nonempty Nat.Primes from ⟨⟨2,Nat.prime_two⟩⟩)
  have ht : V.fil q = ⊥ := ((MatRep.drWeights_iff ..).mp (w.localRep q)).2.2
  apply vanish q
  apply (P.jetF V q).col_ext
  intro x
  have e : x = 0 := Subtype.ext (Submodule.mem_bot ℚ_[q] |>.mp (ht ▸ x.property))
  rw [e,Columns.col_zero]; simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.SplitImpl
