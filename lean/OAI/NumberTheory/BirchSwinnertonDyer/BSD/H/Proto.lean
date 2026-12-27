module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CPlus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open BSD.Flat

/-- Algebraic numbers in the enhanced local field. -/
def CAlg (p : Nat.Primes) : Type := algebraicClosure ℚ (CPlus p)

variable {F : Type} [Field F] [NumberField F] [Places F]

namespace CAlg

section
variable {p : Nat.Primes}

instance : NormedField (CAlg p) := by unfold CAlg; infer_instance
instance : CharZero (CAlg p) := (inferInstance : CharZero (algebraicClosure ℚ (CPlus p)))
instance : IsUltrametricDist (CAlg p) :=
  (inferInstance : IsUltrametricDist (algebraicClosure ℚ (CPlus p)))
instance : IsAlgClosure ℚ (CAlg p) :=
  algebraicClosure.isAlgClosure ℚ (CPlus p)
instance : IsAlgClosed (CAlg p) := IsAlgClosure.isAlgClosed ℚ

def incl : CAlg p →+* CPlus p :=
  (algebraicClosure ℚ (CPlus p)).val.toRingHom

@[simp] lemma incl_norm (x : CAlg p) : ‖incl x‖ = ‖x‖ := rfl

lemma range_incl {x : CPlus p} : x ∈ Set.range incl ↔ IsAlgebraic ℚ x := by
  rw [← mem_algebraicClosure_iff]
  exact ⟨by rintro ⟨⟨_,h⟩,rfl⟩; exact h, fun h => ⟨⟨_,h⟩,rfl⟩⟩

end

def embed (v : FPlace F) : F →+* CAlg v.p :=
  (CPlus.embed v).codRestrict (algebraicClosure ℚ _) fun x =>
    mem_algebraicClosure_iff.mpr
      ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map
        (CPlus.embed v).toRatAlgHom).isAlgebraic

@[simp] lemma incl_embed (v : FPlace F) (x : F) :
    incl (embed v x) = CPlus.embed v x := rfl

@[simp] lemma norm_embed (v : FPlace F) (x : F) :
    ‖embed v x‖ = v.abs x := CPlus.norm_embed v x

end CAlg

variable {P : Type} [Dist P]

/-- The admissible local tensor functionals in a pre-concentration system. -/
structure Admissible (g : TF P F) (v : FPlace F) (t : ℕ+)
    (p : TF P (CAlg v.p)) : Prop where
  realizes : p.Realizes
  temp : p.AtTemp (t:ℝ)
  le (a : Ten P F) (ha : a.BasicAt v) : p (a.mapCoeff (CAlg.embed v)) ≤ g a

/-- The pre-concentration system needed by the adelic lemma (a weak form of
the geometric product formula). Here it suffices to specialize to one number
field at a time, allow only algebraic coefficients in local functionals, and
use just a one-tensor adversarial test instead of constructing a law. -/
structure Proto (dil : ℝ → P → P) (g : TF P F) : Prop where
  realizes : g.Realizes
  triv : g.Triv
  homog : g.Homogeneous dil
  productFormula (t : ℕ+) (a : Ten P F) (ha : a.NZ) (s : Finset (FPlace F))
      (hs : a.GoodOutside s) (ε : ℝ) (he : 0 < ε) :
    ∃ p : ∀ v : FPlace F, TF P (CAlg v.p),
      (∀ v, Admissible g v t (p v)) ∧
      ∑ v ∈ s, wf v * (g.real a - (p v).real (a.mapCoeff (CAlg.embed v)))
        ≤ a.logHeight / (t:ℝ) + ε

/-- Spaces upstream of the adelic lemma. -/
abbrev ProtoBase (n : ℕ) := PiLp 2 (fun _ : Fin (n+1) => Base)
abbrev ProtoD (n : ℕ) := Fin 7 ⊕ Fin n

def ProtoExists (F : Type) [Field F] [NumberField F] [Places F] : Prop :=
  ∀ n, ∃ g : TF (Space (ProtoBase n) (ProtoD n)) F, Proto Space.dilate g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
