module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Generated
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
import OAI.NumberTheory.Transcendence.Deep.Frob.LiftExchange
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Frames from global sections

Choose sections forming a basis at a point, or at finitely many points
simultaneously over an infinite field.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Set Function Module IsLocalRing

namespace OAI.NumberTheory.Transcendence.ModSh.Generated

variable {X : Scheme.{0}} {M : X.Mod}

public lemma avoid (h : M.Generated) {x : X} {P : Submodule (X.𝒪 x) (M x)}
    (hP : P ≠ ⊤) : ∃ s : M.Sections, s x () ∉ P := by
  by_contra! hn
  refine hP (top_unique ?_)
  rw [← generated_iff_sections.mp h x]
  exact Submodule.span_le.mpr (range_subset_iff.mpr hn)

variable {k : Type} [Field k] [Infinite k]

public lemma avoid_many (h : M.Generated) (f : X ⟶ Sp k)
    {κ : Type} [Finite κ] (x : κ → X) (P : ∀ i, Submodule (X.𝒪 (x i)) (M (x i)))
    (hP : ∀ i, P i ≠ ⊤) : ∃ s : M.Sections, ∀ i, s (x i) () ∉ P i := by
  let := Module.compHom M.Sections f.spSections
  let Q (i : κ) : Submodule k M.Sections := {
    carrier := {s | s (x i) () ∈ P i}
    add_mem' := (P i).add_mem
    zero_mem' := (P i).zero_mem
    smul_mem' := fun a s hs => (P i).smul_mem (f.spSections a (x i) ()) hs }
  refine Submodule.exists_forall_notMem_of_forall_ne_top Q fun i he => ?_
  obtain ⟨s,hs⟩ := h.avoid (hP i)
  exact hs (show s ∈ Q i by rw [he]; trivial)

local instance localStalk (x : X) : IsLocalRing (X.𝒪 x) :=
  inferInstanceAs (IsLocalRing (X.Os x))

variable {ι : Type} [Finite ι]

lemma simultaneous {κ : Type} (x : κ → X)
    (hb : ∀ j, Nonempty (Basis ι (X.𝒪 (x j)) (M (x j))))
    (ha : ∀ P : ∀ j, Submodule (X.𝒪 (x j)) (M (x j)), (∀ j, P j ≠ ⊤) →
      ∃ s : M.Sections, ∀ j, s (x j) () ∉ P j) :
    ∃ u : (X.𝒪.free ι).Hom M, ∀ j, Bijective (u (x j)) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ I : Finset ι, ∃ (s : ι → M.Sections)
     (b : ∀ j, Basis ι (X.𝒪 (x j)) (M (x j))),
      ∀ j, ∀ i ∈ I, b j i = s i (x j) () by
    obtain ⟨s,b,he⟩ := h Finset.univ
    refine ⟨fromFree s,fun j => ?_⟩
    rw [fromFree_stalk, ← show ⇑(b j) = _ from
      funext fun i => he j i (Finset.mem_univ _), ← funext ((b j).repr_symm_apply)]
    exact (b j).repr.symm.bijective

  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun j => (hb j).some, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨s,b,e⟩ := ih
    -- Replace the i-th vector at each point by a common section.
    let P (j : κ) := Submodule.comap ((b j).coord i) (maximalIdeal _)
    have hP (j) : P j ≠ ⊤ := by
      intro he
      have : b j i ∈ P j := he.symm ▸ Submodule.mem_top
      rw [show P j = _ from rfl, Submodule.mem_comap] at this
      apply notMem_maximalIdeal.mpr _ this
      simp [Basis.coord_apply]
    obtain ⟨t,ht⟩ := ha P hP
    choose b' e' h' using fun j => (b j).exists_exchange i (t (x j) ())
      (notMem_maximalIdeal.mp (ht j))
    refine ⟨update s i t,b',fun j m hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl|hm
    · rw [e',update_self]
    have hne : m ≠ i := by rintro rfl; contradiction
    rw [h' j _ hne,update_of_ne hne,e j m hm]

public lemma frame_at (h : M.Generated) {r : ℕ} (hr : M.VBOfRank r) (x : X) :
    ∃ u : (X.𝒪.free (Fin r)).Hom M, Bijective (u x) := by
  obtain ⟨u,hu⟩ := simultaneous (fun _ : Unit => x) (fun _ => hr.exists_basis x)
    (fun P hP =>
      let ⟨s,hs⟩ := h.avoid (hP ())
      ⟨s,fun _ => hs⟩)
  exact ⟨u,hu ()⟩

public lemma frame (h : M.Generated) {r : ℕ} (hr : M.VBOfRank r) (f : X ⟶ Sp k)
    {S : Set X} (hS : S.Finite) :
    ∃ u : (X.𝒪.free (Fin r)).Hom M, ∀ x ∈ S, Bijective (u x) := by
  have := hS.to_subtype
  obtain ⟨u,hu⟩ := simultaneous (fun j : S => j.1) (fun j => hr.exists_basis j)
    (h.avoid_many f _)
  exact ⟨u,fun x hx => hu ⟨x,hx⟩⟩

end OAI.NumberTheory.Transcendence.ModSh.Generated
