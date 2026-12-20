module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Point
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SectionScalar

/-!
# Simultaneous nonspecial line
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample

open ModSh

attribute [local instance] IsProjective.isProper

variable {X : Scheme.{0}} {k : Type} [Field k]

def FreeAt (A : X.Line) (x : X) : Prop :=
  ∃ t : A.toMod.Sections, IsUnit (M := X.Os x) (t x ())

section

variable {π : X ⟶ Sp k}

lemma freeAt_cut (P : Point π) {A : X.Line} (ha : (A * P.L⁻¹).toMod.Acyclic) :
    A.toMod.Acyclic ∧ FreeAt A P.x := by
  obtain ⟨_, v, h, hv⟩ := P.cutExact A
  let := P.Q.sectionScalar π
  have : Nontrivial P.Q.Sections := by
    apply Module.nontrivial_of_finrank_pos (R := k)
    rw [finrank_sections π, P.h0]
    decide
  obtain ⟨w, hw⟩ := exists_ne (0 : P.Q.Sections)
  obtain ⟨t, rfl⟩ := h.surjective_sections ha w
  exact ⟨h.acyclic_mid ha P.acyclic, t, not_not.mp (mt (hv t).mpr hw)⟩

lemma acyclic_cut (P : Point π) {A : X.Line} (ha : A.toMod.Acyclic) (hf : FreeAt A P.x) :
    (A * P.L⁻¹).toMod.Acyclic := by
  obtain ⟨_, v, h, hv⟩ := P.cutExact A
  refine h.acyclic_left ha P.acyclic ?_
  let := P.Q.sectionScalar π
  let := A.toMod.sectionScalar π
  obtain ⟨t, ht⟩ := hf
  refine surjective_of_nonzero_of_finrank_eq_one (f := v.sectionsScalar π)
    ((finrank_sections π _).trans P.h0) ?_
  exact fun e ↦ (hv t).mp (DFunLike.congr_fun e t) ht

open Topology Filter

lemma freeAt_generically [IsIntegral X] [IsProper π] (hd : Order.krullDim X ≤ 1)
    {A : X.Line} (h : -(1 : X.Line).euler π < A.degree π) :
    ∀ᶠ x in 𝓝 (genericPoint X), FreeAt A x := by
  obtain ⟨t, ht, nt⟩ := LineBundle.exists_section_of_degree hd h
  have hm : genericPoint X ∈ X.unitOpen t :=
    ht.mem_unitOpen.mpr ((isUnit_iff_ne_zero (G₀ := X.functionField)).mpr ((ht.isRegular nt _).ne_zero))
  filter_upwards [(X.unitOpen t).isOpen.mem_nhds hm] with x hx
  exact ⟨A.sectionOfReg t ht, ht.mem_unitOpen.mp hx⟩

end

open Topology Filter

variable [IsAlgClosed k] [IsIntegral X]
  (π : X ⟶ Sp k) [Smooth π] [IsProjective π] (hd : Order.krullDim X = 1)

include hd

lemma exists_of_generic {p : X → Prop} (h : ∀ᶠ x in 𝓝 (genericPoint X), p x) :
    ∃ P : Point π, p P.x := by
  have := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨U, hU, o, ne⟩ := mem_nhds_iff.mp h
  obtain ⟨x, hx, c⟩ := nonempty_inter_closedPoints ⟨_, ne⟩ o.isLocallyClosed
  obtain ⟨P, rfl⟩ := exists_point π hd x c
  exact ⟨P, hU hx⟩

lemma exists_degree (d : ℤ) : ∃ L : X.Line, L.degree π = d := by
  obtain ⟨L, hL⟩ := Scheme.Hom.exists_degree_one π hd
  exact ⟨L ^ d, by rw [LineBundle.degree_zpow π hd.le, hL, mul_one]⟩

theorem simultaneous {ι : Type*} [Finite ι] (L : ι → X.Line) (d : ℤ)
    (h : ∀ i, -(1 : X.Line).euler π ≤ (L i).degree π + d) :
    ∃ A : X.Line, A.degree π = d ∧ ∀ i, ((L i) * A).toMod.Acyclic := by
  obtain ⟨b, hb⟩ := LineBundle.exists_acyclic_of_degree hd.le π
  obtain ⟨n, hn⟩ := exists_nat_gt (b + (1 : X.Line).euler π)
  have high i : b ≤ (L i).degree π + (d + n) := by specialize h i; omega
  clear hn
  induction n generalizing d with
  | zero =>
      obtain ⟨A, hA⟩ := exists_degree π hd d
      exact ⟨A, hA, fun i ↦ hb _ (by rw [LineBundle.degree_mul π hd.le, hA]; simpa using high i)⟩
  | succ n ih =>
      obtain ⟨A, hA, a⟩ := ih (d + 1) (fun i ↦ by specialize h i; omega)
        (fun i ↦ by specialize high i; omega)
      have generic : ∀ᶠ x in 𝓝 (genericPoint X), ∀ i, FreeAt (L i * A) x :=
        eventually_all.mpr fun i ↦ freeAt_generically (π := π) hd.le
          (by rw [LineBundle.degree_mul π hd.le, hA]; specialize h i; omega)
      obtain ⟨P, hP⟩ := exists_of_generic π hd generic
      exact ⟨A * P.L⁻¹, by
        rw [LineBundle.degree_mul π hd.le, hA, LineBundle.degree_inv π hd.le, P.degree hd.le]; omega,
        fun i ↦ by rw [← mul_assoc]; exact acyclic_cut P (a i) (hP i)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample
