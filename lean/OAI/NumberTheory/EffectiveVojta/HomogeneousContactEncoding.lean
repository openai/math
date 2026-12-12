module

public import OAI.NumberTheory.EffectiveVojta.HomogeneousPresentation
public import OAI.NumberTheory.EffectiveVojta.HeightGraphEquations
public import OAI.NumberTheory.EffectiveVojta.ContactCode.Exclusions
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Encoding homogeneous contact

`HomInput` uses guards for excluded places, graph equations for patch
transitions, local laws for the embedding, and homogeneous equations.
The general statement also allows other transition recipes. On the
standard patches of the contact embedding the identity recipe suffices.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

variable {α : K} {a : Patch π} {e : ProjectiveEmbedding π}

/-- Embedding given directly on this patch. -/
theorem LocalLaws.presented {r : Recipe} (h : LocalLaws a α e.j e.index r) :
    e.Presented α a r :=
  fun x hx => ⟨(h.eval x hx).1, fun _ hw => (h.eval x hx).2 hw⟩

/-- Using transition recipes. -/
theorem Routes.Valid.presented {R : Routes}
    (h : Routes.Valid (𝟙 X) a α (fun b : Patch π => LocalLaws b α e.j e.index) R) :
    e.Presented α a (R.compile a.n) := by
  intro F _ x hx
  have hx' := h.rep (Category.id_comp π) x
  rw [Scheme.pt.pt_id] at hx'
  exact ⟨(hx' hx).1, fun _ hw => (hx' hx).2 hw⟩

open Primrec

-- Primcodable on nested products
set_option synthInstance.maxSize 512

namespace ContactCode

/-- Assemble the statement input. -/
@[expose] def homogeneous (gs : List Coeff) (r : Recipe) (B : List Poly) : ContactCode :=
  (gs, true, [(r, B)])

theorem primrec_homogeneous :
    Primrec fun p : List Coeff × Recipe × List Poly => homogeneous p.1 p.2.1 p.2.2 :=
  pair fst (pair (const _) (list_cons.comp snd (const _)))

end ContactCode

variable [NumberField K] {D : Set X}

theorem HomogContact.presented (c : HomogContact π D)
    {gs : List Coeff} {r : Recipe} {B : List Poly}
    (hc : ContactCode.Covers α c.S gs)
    (hr : c.embedding.Presented α a r)
    (hB : B.map (fun p => p.val α c.embedding.n) = c.equations) :
    c.Presented α a (ContactCode.homogeneous gs r B) :=
  ⟨hc, rfl, _, _, rfl, hr, hB⟩

/-- Guards, embedding via other patches, homogeneous equations. -/
abbrev HomInput := List Coeff × Via × List Poly

namespace HomInput

@[expose] def Valid (c : HomogContact π D) (a : Patch π) (α : K) (i : HomInput) : Prop :=
  ContactCode.Covers α c.S i.1 ∧
  Via.Valid π (𝟙 X) a α c.embedding.j c.embedding.index i.2.1 ∧
  i.2.2.map (fun p => p.val α c.embedding.n) = c.equations

@[expose] def compile (n : ℕ) (i : HomInput) : ContactCode :=
  ContactCode.homogeneous i.1 (i.2.1.compile n) i.2.2

theorem primrec_compile : Primrec₂ compile :=
  .mk (ContactCode.primrec_homogeneous.comp (pair (fst.comp snd)
    (pair (Via.primrec_compile.comp fst (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd)))))

theorem Valid.sound {c : HomogContact π D} {i : HomInput} (h : Valid c a α i) :
    c.Presented α a (i.compile a.n) :=
  c.presented h.1
    (fun x hx => ⟨(h.2.1.eval_id x hx).1, fun _ hw => (h.2.1.eval_id x hx).2 hw⟩) h.2.2

theorem exists_valid [IsProper π] (c : HomogContact π D) (a : Patch π)
    {q : Coeff} (hα : q.Represents α) :
    ∃ i, Valid c a α i := by
  obtain ⟨gs, hgs⟩ := ContactCode.exists_covers α c.S
  obtain ⟨v, hv⟩ := Via.exists_valid π (𝟙 X) a (Category.id_comp π) hα
    c.embedding.j c.embedding.index
  obtain ⟨B, hB⟩ := (Poly.val_surjective hα _).list_map c.equations
  exact ⟨(gs, v, B), hgs, hv, hB⟩

end HomInput

end OAI.NumberTheory.EffectiveVojta
