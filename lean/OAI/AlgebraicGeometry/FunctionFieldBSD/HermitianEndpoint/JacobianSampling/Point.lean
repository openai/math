module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Interpolation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.High
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Rational point divisors
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample

open ModSh

variable {X : Scheme.{0}} {k : Type} [Field k]

structure Point (π : X ⟶ Sp k) where
  i : Sp k ⟶ X
  base : i ≫ π = 𝟙 _
  L : X.Line
  s : X.Raw
  reg : L.Reg s
  nn : ∀ x, IsRegular (s x)
  cut : i.IsHypersurface s

namespace Point

variable {π : X ⟶ Sp k} (P : Point π)

instance : IsClosedImmersion P.i := P.cut.closed

def x : X := P.i (IsLocalRing.closedPoint k)

def Q : X.Mod := (Sp k).𝒪.self.fwd P.i

lemma degree [IsProper π] (hd : Order.krullDim X ≤ 1) :
    P.L.degree π = 1 :=
  P.cut.degree_one P.base hd P.reg P.nn

lemma fp [IsProper π] : P.Q.FP := by
  have := π.noetherian_dom
  exact (Sp k).𝒪.vbOfRank_self.fp.fwd _

lemma acyclic : P.Q.Acyclic := by
  have h := (Sp k).𝒪.vbOfRank_self.fp.qc
  exact (((Sp k).𝒪.self.isPush_counit P.i).acyclic_iff h).mpr h.acyclic

lemma cutExact (A : X.Line) :
    ∃ (u : (A * P.L⁻¹).toMod.Hom A.toMod) (v : A.toMod.Hom P.Q),
      ShortExact u v ∧ ∀ t : A.toMod.Sections,
        v.sections t = 0 ↔ ¬ IsUnit (M := X.Os P.x) (t P.x () : X.Os P.x) := by
  let L := P.i.lineMap A
  have he : P.Q = L.toMod.fwd P.i := by
    rw [OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.single L, LineBundle.toMod_one]; rfl
  rw [he, mul_comm A, LineBundle.toMod_mul]
  refine ⟨_, _, P.cut.shortExact_cut_vb P.reg
    (fun x ↦ isRegular_iff_mem_nonZeroDivisors.mp (P.nn x))
    A.vb (P.i.map𝒪.isBC_mapLine A), fun t ↦ ?_⟩
  rw [← map_eq_zero_iff _ (L.toMod.isPush_counit P.i).bijective_sections.injective]
  let y : Sp k := IsLocalRing.closedPoint k
  have ev (s : L.toMod.Sections) : s = 0 ↔ s y () = 0 := by
    constructor
    · rintro rfl; rfl
    · intro h; ext z _
      obtain rfl := Subsingleton.elim z y
      exact h
  rw [ev]
  change (P.i.map𝒪.counitMod L.toMod) y (((P.i.map𝒪.mapLine A).transpose) _ _) = 0 ↔ _
  erw [Map.counitMod_transpose]
  change P.i.mapOs y (t P.x ()) = 0 ↔ _
  have hf : IsField ((Sp k).Os y) := by
    rw [Subsingleton.elim y (genericPoint (Sp k))]
    exact Field.toIsField (Sp k).functionField
  let := hf.toField
  erw [← isUnit_map_iff (P.i.mapOs y) _, isUnit_iff_ne_zero, not_not]

lemma cutO :
    ∃ (u : (P.L⁻¹).toMod.Hom X.𝒪.self) (v : X.𝒪.self.Hom P.Q),
      ShortExact u v := by
  rw [← one_mul P.L⁻¹, ← LineBundle.toMod_one]
  obtain ⟨u, v, h, _⟩ := P.cutExact 1
  exact ⟨u, v, h⟩

lemma h0 : P.Q.h π 0 = 1 := by
  have e : P.Q.euler π = 1 := by
    rw [Q, euler_fwd _ (Sp k).𝒪.vbOfRank_self.fp.qc, P.base, euler_self_sp]
  rw [euler_of_acyclic _ P.acyclic] at e
  exact_mod_cast e

end Point

lemma exists_point [IsAlgClosed k] [ConnectedSpace X]
    (π : X ⟶ Sp k) [Smooth π] [IsProper π] (hd : Order.krullDim X = 1)
    (x : X) (hx : IsClosed {x}) : ∃ P : Point π, P.x = x := by
  -- Same calculation as Degree.Marked.exists_degree_one
  have d y : π.rdim y = 1 := by
    have e := π.rdim_eq_dim y
    rw [Scheme.topologicalKrullDim_eq, hd] at e
    exact_mod_cast e
  have hi := pointOfClosedPoint_comp π x hx
  obtain ⟨L, s, reg, nn, cut⟩ := Scheme.Hom.cut_section d hi
  refine ⟨⟨_, hi, L, s, reg, nn, cut⟩, ?_⟩
  exact pointOfClosedPoint_apply π x hx _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample
