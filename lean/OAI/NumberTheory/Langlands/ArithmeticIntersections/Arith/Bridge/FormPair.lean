module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.GenMorForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Pairing forms through a bridge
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

/-- Pair a family of forms with a form on the other side of a bridge.
They have to be UI and pass to one another over the prescribed generic
identification. No bounded-rank requirement beyond that of the bridge. -/
def FormPair (q : Bridge p A B)
    (X : ∀ i, Form (A i).gen) (Y : Form B.gen) : Prop :=
  ∃ d : Bridge p (fun i => (X i).rep) Y.rep,
    q.GenMor d (fun _ => aid _) (aid _)

variable {C : ∀ i, (R i).Bundle} {D : S.Bundle}

/-- Rebase the source and target, on both sides. -/
theorem rebase (b : Bridge p A B) (f : ∀ i, IsoA (A i).gen (C i).gen)
    (g : IsoA B.gen D.gen)
    (hf : ∀ᶠ i in U.f, (A i).form.reframe (f i) = (C i).form)
    (hg : B.form.reframe g = D.form) :
    ∃ c : Bridge p C D, b.GenMor c (fun i => (f i).hom) g.hom := by
  have hh := hf
  simp only [Form.reframe_eq_iff, Bundle.integral_form] at hh
  have := p.coherent_src
  have u : UI U C := b.ui.of_iso (hh.mono fun _ h => ⟨h.1.liftIso h.2⟩)
  obtain ⟨e,h⟩ := b.exists_genMor_iso (p.bridge u) f
    (hh.mono fun _ t => .inl t.1)
  have k : (p.lim u).form.reframe (e.symm.trans g) = D.form := by
    rw [← h.reframe_eq hf, ← Form.reframe_trans,
      show e.trans (e.symm.trans g) = g from IsoA.ext (e.hom_inv_seq _)]
    exact hg
  obtain ⟨c,hc⟩ := (p.bridge u).enter D _ k
  refine ⟨c, ?_⟩
  simpa only [Mor.seq_aid, IsoA.trans_hom,IsoA.symm_hom,IsoA.hom_inv_seq] using h.seq hc

variable {b : Bridge p A B} {c : Bridge p C D}

theorem GenMor.form_pair {f : ∀ i, IsoA (A i).gen (C i).gen}
    {g : IsoA B.gen D.gen} (h : b.GenMor c (fun i => (f i).hom) g.hom) :
    c.FormPair (fun i => (A i).form.reframe (f i)) (B.form.reframe g) := by
  obtain ⟨d,k⟩ := b.rebase (C := fun i => ((A i).form.reframe (f i)).rep)
    (D := (B.form.reframe g).rep) f g
    (.of_forall fun _ => (Form.form_rep _).symm) (Form.form_rep _).symm
  refine ⟨d,?_⟩
  have z := h.iso_inv.seq k
  rw [g.inv_hom] at z
  exact z.congr (.of_forall fun i => (f i).inv_hom)


theorem formPair (b : Bridge p A B) : b.FormPair (fun i => (A i).form) B.form := by
  simpa using b.GenMor_aid.form_pair (f := fun _ => .refl _) (g := .refl _)

variable {X X' : ∀ i, Form (A i).gen} {Y Y' : Form B.gen}
  {Z : ∀ i, Form (C i).gen} {W : Form D.gen}

private theorem symm_pair {d : Bridge p (fun i => (X i).rep) Y.rep}
    (h : b.GenMor d (fun _ => aid _) (aid _)) :
    d.GenMor b (fun _ => aid _) (aid _) :=
  h.inverse (.of_forall fun _ => ⟨Mor.aid_seq _,Mor.aid_seq _⟩)
    (Mor.aid_seq _) (Mor.aid_seq _)

theorem GenMor.through_forms {f g} (h : b.GenMor c f g)
    (hb : b.FormPair X Y) (hc : c.FormPair Z W)
    (hi : ∀ᶠ i in U.f, (X i).Integral (Z i) (f i)) :
    Y.Integral W g := by
  obtain ⟨_,hb⟩ := hb
  obtain ⟨_,hc⟩ := hc
  have k := (symm_pair hb).seq (h.seq hc)
  simp only [Mor.aid_seq,Mor.seq_aid] at k
  exact k.integral hi

namespace FormPair

theorem ui (h : b.FormPair X Y) : UI U (fun i => (X i).rep) :=
  h.choose.ui

theorem tendsto_deg (h : b.FormPair X Y) : Tendsto (fun i => (X i).deg) U.f (𝓝 Y.deg) :=
  h.choose.tendsto_deg


theorem mono (h : b.FormPair X Y) (k : b.FormPair X' Y')
    (hi : ∀ᶠ i in U.f, X i ≤ X' i) : Y ≤ Y' := by
  simp only [Form.le_iff] at hi ⊢
  exact b.GenMor_aid.through_forms h k hi

theorem unique (h : b.FormPair X Y) (k : b.FormPair X Y') : Y = Y' :=
  le_antisymm (h.mono k (.of_forall fun _ => le_rfl)) (k.mono h (.of_forall fun _ => le_rfl))

theorem reframe {f : ∀ i, IsoA (A i).gen (C i).gen} {g : IsoA B.gen D.gen}
    (h : b.FormPair X Y) (k : b.GenMor c (fun i => (f i).hom) g.hom) :
    c.FormPair (fun i => (X i).reframe (f i)) (Y.reframe g) := by
  obtain ⟨_,hd⟩ := h
  have j := (symm_pair hd).seq k
  simp only [Mor.aid_seq] at j
  simpa only [Form.form_rep] using j.form_pair

theorem tensor (h : b.FormPair X Y) (k : c.FormPair Z W) :
    (b.tensor c).FormPair (fun i => (X i).tensor (Z i)) (Y.tensor W) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  have j := (symm_pair hd).tMap (symm_pair he)
  simp only [tMap_aid] at j
  have t := GenMor.form_pair (b := d.tensor e) (c := b.tensor c)
    (f := fun _ => .refl _) (g := .refl _) j
  simp only [Form.reframe_refl, ← Bundle.tensor_form, Form.form_rep] at t
  exact t

private theorem span_le {P : S.G} {L M : Form P} (h : L ≤ M) :
    ∃ f : Mor L.rep.obj M.rep.obj, f.Monic ∧ (S.η.map f).Epic := by
  obtain ⟨f,hf⟩ := (Form.le_iff ..).mp h
  refine ⟨f,(L.rep.monic_map_iff M.rep _).mp ?_,?_⟩
  · rw [hf]
    exact (Mor.IsIso.aid _).monic
  · have : S.η.map f = L.rep.iso.hom ≫ₐ L.rep.map M.rep f ≫ₐ M.rep.iso.inv := by
      simp [Bundle.map]
    erw [this,hf,Mor.aid_seq]
    exact L.rep.iso.hom_epic.seq M.rep.iso.inv_epic

theorem between (h : b.FormPair X Y) (k : b.FormPair X' Y')
    (Z : ∀ i, Form (A i).gen)
    (lo : ∀ᶠ i in U.f, X i ≤ Z i) (hi : ∀ᶠ i in U.f, Z i ≤ X' i) :
    ∃ W, b.FormPair Z W := by
  have := p.coherent_src
  have ui : UI U (fun i => (Z i).rep) := by
    apply UI.sandwich h.ui k.ui
    filter_upwards [lo,hi] with i l r
    obtain ⟨f,_,hf⟩ := span_le l
    obtain ⟨g,hg,_⟩ := span_le r
    exact ⟨f,g,hf,hg⟩
  obtain ⟨c,hc⟩ := h
  obtain ⟨W,d,hd⟩ := c.comparable_form ui (fun _ => .refl _)
    (lo.mono fun i t => .inl ((Form.le_iff ..).mp t))
  refine ⟨W,d,?_⟩
  have u := hc.seq hd
  simp only [IsoA.refl_hom,Mor.aid_seq] at u
  exact u

end FormPair
end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
