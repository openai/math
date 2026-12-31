module

public import OAI.AlgebraicGeometry.Langlands.Stability.StabilityAPI
public import OAI.AlgebraicGeometry.Langlands.Stability.Residue
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Valuation.Integral

/-! Copied coefficients, reduction homomorphisms. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open IsLocalRing

def Faint (k L : Type) [Field k] [NormedField L] [Algebra k L] : Prop :=
  ∀ x, ‖algebraMap k L x‖ ≤ 1

variable {k L : Type} [Field k] [NormedField L] [Algebra k L]

lemma Represents.faint (h : Represents k L) : Faint k L := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (h.1 x hx).le

variable [IsUltrametricDist L]

def Faint.reduce (h : Faint k L) : k →+* Res L :=
  (residue (ballRing L)).comp ((algebraMap k L).codRestrict _ h)

lemma Faint.lifts (h : Faint k L) (x : k) :
    Lifts (algebraMap k L x) (h.reduce x) :=
  ⟨h x,rfl⟩

lemma Faint.unit (h : Faint k L) {x : k} (hx : x ≠ 0) :
    ‖algebraMap k L x‖ = 1 :=
  (h.lifts x).unit.mp ((map_ne_zero _).mpr hx)

lemma Faint.rep (h : Faint k L) :
    Represents k L ↔ Function.Surjective h.reduce := by
  constructor
  · intro e a
    obtain ⟨x,hx⟩ := exists_lift a
    obtain ⟨t,ht⟩ := e.2 x hx.le
    exact ⟨t,((hx.eq_iff (h.lifts t)).mpr ht).symm⟩
  · refine fun s => ⟨fun _ hx => h.unit hx, fun x hx => ?_⟩
    obtain ⟨a,ha⟩ := lifts_of_mem hx
    obtain ⟨t,rfl⟩ := s a
    exact ⟨t,(ha.eq_iff (h.lifts t)).mp rfl⟩

lemma Faint.alg (h : Faint k L) :
    Faint (algebraicClosure k L) L := by
  let O := (valNorm L).integer
  let := ((algebraMap k L).codRestrict O h).toAlgebra
  have : IsScalarTower k O L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rintro ⟨x,hx⟩
  have q : IsIntegral O x := (mem_algebraicClosure_iff.mp hx).isIntegral.tower_top
  exact (Valuation.integer.integers _).mem_of_integral q

variable (k L) in
def Paint [Algebra k (Res L)] : Prop :=
  ∀ x, Lifts (algebraMap k L x) (algebraMap k (Res L) x)

variable [Algebra k (Res L)]

lemma Paint.faint (h : Paint k L) : Faint k L := fun x => (h x).le

variable (h : Paint k L) (R : IntermediateField k L)

def Paint.reduce (f : Faint R L) : R →ₐ[k] Res L where
  __ := f.reduce
  commutes' x := (f.lifts _).unique (h x)

def Paint.copy (w : Represents R L) : R ≃ₐ[k] Res L :=
  AlgEquiv.ofBijective (h.reduce R w.faint)
    ⟨(h.reduce R w.faint).injective,w.faint.rep.mp w⟩


end OAI.AlgebraicGeometry.Langlands.Stability
