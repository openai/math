module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Card
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding

/-!
# The Tate-normal elliptic family
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard

variable {R S : Type} [CommRing R] [CommRing S]
variable {k : Type} [Field k]

open Polynomial

variable (s : TCard)

def B := Localization.Away (s.δ (X : ℤ[X]))

noncomputable instance : CommRing s.B :=
  inferInstanceAs (CommRing (Localization.Away (s.δ (X : ℤ[X]))))

local instance : Algebra ℤ[X] s.B :=
  inferInstanceAs (Algebra ℤ[X] (Localization.Away (s.δ (X : ℤ[X]))))

local instance : IsLocalization.Away (s.δ (X : ℤ[X])) s.B :=
  inferInstanceAs (IsLocalization.Away (s.δ (X : ℤ[X])) (Localization.Away (s.δ (X : ℤ[X]))))

def T : s.B := algebraMap ℤ[X] s.B X

lemma unit_T : IsUnit (s.δ s.T) := by
  rw [T, ← map_δ]
  exact IsLocalization.Away.algebraMap_isUnit ..

lemma unit_δ (a : s.B →+* R) : IsUnit (s.δ (a s.T)) := by
  rw [← map_δ]
  exact s.unit_T.map a

lemma B_ext (f g : s.B →+* R) (h : f s.T = g s.T) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (s.δ (X : ℤ[X]))) <|
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) h

def lift (x : R) (hx : IsUnit (s.δ x)) : s.B →+* R :=
  IsLocalization.Away.lift (g := (aeval x).toRingHom)
    (s.δ (X : ℤ[X])) (by rw [map_δ]; simpa)

@[simp] lemma lift_T (x : R) (hx : IsUnit (s.δ x)) :
    s.lift x hx s.T = x := by simp [lift, T, IsLocalization.Away.lift_eq]

instance : (s.W s.T).IsElliptic := (s.isElliptic_W s.T).mpr s.unit_T

@[expose] def E := Cubic.grp (s.W s.T)

lemma abDim : s.E.AbDim 1 := by
  have h := Cubic.space_good (s.W s.T)
  have := h.2
  refine ⟨h.1, ?_, ⟨(Cubic.space (s.W s.T)).model, ?_⟩⟩
  · change AlgebraicGeometry.IsProper (Cubic.space (s.W s.T)).scheme.hom
    infer_instance
  · change AlgebraicGeometry.GeometricallyConnected (Cubic.space (s.W s.T)).scheme.hom
    exact GS.geomConn_of_geomInt _

instance : IsDomain s.B := by
  have hd : s.δ (X : ℤ[X]) ≠ 0 := by
    intro h
    have := congrArg (aeval (1:ℤ)) h
    rw [map_δ, aeval_X, map_zero, δ] at this
    split at this <;> contradiction
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard
