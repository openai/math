module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits

/-!
# Moving to comparable forms in a bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


namespace Bridge

variable {C : ∀ i, (R i).Bundle} {D : S.Bundle} {b : Bridge p A B} {c : Bridge p C D}

theorem exists_genMor_integral (b : Bridge p A B) (c : Bridge p C D)
    (f : ∀ i, Mor (A i).gen (C i).gen)
    (hi : ∀ᶠ i in U.f, (A i).Integral (C i) (f i)) :
    ∃ g, b.GenMor c f g ∧ B.Integral D g := by
  classical
  let x := fun i => if h : (A i).Integral (C i) (f i) then h.lift else 0
  refine ⟨_,(b.GenMor_mor c x).congr ?_,B.integral_map _ _⟩
  filter_upwards [hi] with i h
  simp only [x, dite_eq_left h, h.map_lift]

theorem GenMor.integral {f g} (h : b.GenMor c f g)
    (hi : ∀ᶠ i in U.f, (A i).Integral (C i) (f i)) :
    B.Integral D g := by
  obtain ⟨g',k,l⟩ := b.exists_genMor_integral c f hi
  exact h.unique k ▸ l

theorem GenMor.reframe_eq
    {f : ∀ i, IsoA (A i).gen (C i).gen} {g : IsoA B.gen D.gen}
    (h : b.GenMor c (fun i => (f i).hom) g.hom)
    (hi : ∀ᶠ i in U.f, (A i).form.reframe (f i) = (C i).form) :
    B.form.reframe g = D.form := by
  simp only [Form.reframe_eq_iff, Bundle.integral_form] at *
  exact ⟨h.integral (hi.mono fun _ t => t.1),
    h.iso_inv.integral (hi.mono fun _ t => t.2)⟩

/-- Integral on one side suffices for existence (with sign allowed to depend on i). -/
theorem exists_genMor_iso (b : Bridge p A B) (c : Bridge p C D)
    (f : ∀ i, IsoA (A i).gen (C i).gen)
    (hi : ∀ᶠ i in U.f, (A i).Integral (C i) (f i).hom ∨ (C i).Integral (A i) (f i).inv) :
    ∃ g : IsoA B.gen D.gen, b.GenMor c (fun i => (f i).hom) g.hom := by
  rcases Ultrafilter.eventually_or.mp hi with t|t
  · obtain ⟨g,h,_⟩ := b.exists_genMor_integral c _ t
    exact ⟨(h.isIso (.of_forall fun i => (f i).hom_isIso)).iso, h⟩
  · obtain ⟨g,h,_⟩ := c.exists_genMor_integral b _ t
    let e := (h.isIso (.of_forall fun i => (f i).inv_isIso)).iso
    exact ⟨e.symm,h.iso_inv (e := (fun i => (f i).symm)) (e' := e)⟩

/-- Moving between two frames. -/
theorem enter (b : Bridge p A B) (D : S.Bundle) (g : IsoA B.gen D.gen)
    (eq : B.form.reframe g = D.form) :
    ∃ d : Bridge p A D, b.GenMor d (fun _ => aid _) g.hom := by
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form] at eq
  have h : B.Fits D g := ⟨eq.1,eq.2⟩
  exact ⟨_,h.map_lift_hom ▸ b.GenMor_via h.lift⟩


/-- An identification comparable with an existing bridge determines
a form on the existing generic, with an aligned bridge. -/
theorem comparable_form (b : Bridge p A B) (u : UI U C)
    (f : ∀ i, IsoA (A i).gen (C i).gen)
    (hi : ∀ᶠ i in U.f, (A i).Integral (C i) (f i).hom ∨ (C i).Integral (A i) (f i).inv) :
    ∃ (L : Form B.gen) (c : Bridge p C L.rep),
      b.GenMor c (fun i => (f i).hom) (aid _) := by
  obtain ⟨g,h⟩ := b.exists_genMor_iso (p.bridge u) f hi
  let L := (p.lim u).form.reframe g.symm
  obtain ⟨c,k⟩ := (p.bridge u).enter L.rep g.symm L.form_rep.symm
  refine ⟨L,c,?_⟩
  simpa only [Mor.seq_aid,IsoA.symm_hom,g.hom_inv] using h.seq k

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
