module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Integral arrows of forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P Q U V : R.G} (A B : R.Bundle)

namespace Form

variable (L : Form P) (M : Form Q)

theorem accepts_iff (A : R.Bundle) (f : Mor A.gen P) :
    L.accepts A f ↔ A.Integral L.rep f :=
  iff_of_eq (congrFun (congrFun L.represented.choose_spec _) _)

@[simp] theorem integral_aid : L.Integral L (aid _) :=
  Bundle.integral_aid _

theorem Integral.seq {L : Form P} {M : Form Q} {N : Form U}
    {f : Mor P Q} {g : Mor Q U} (hf : L.Integral M f) (hg : M.Integral N g) :
    L.Integral N (f ≫ₐ g) :=
  Bundle.Integral.seq hf hg

theorem le_iff (M : Form P) : L ≤ M ↔ L.Integral M (aid _) := by
  constructor
  · intro h
    apply (M.accepts_iff ..).mp
    apply h
    exact (L.accepts_iff ..).mpr (Bundle.integral_aid _)
  · intro h A f hf
    rw [accepts_iff] at hf ⊢
    have t : A.Integral M.rep (f ≫ₐ aid _) := Bundle.Integral.seq hf h
    simpa using t

end Form

namespace Bundle

theorem integral_toRep : A.Integral A.form.rep (aid _) :=
  (A.form.accepts_iff ..).mp (A.integral_aid)

theorem integral_ofRep : A.form.rep.Integral A (aid _) :=
  (A.form.accepts_iff ..).mpr (Bundle.integral_aid _)

@[simp] theorem integral_form (f : Mor A.gen B.gen) :
    A.form.Integral B.form f ↔ A.Integral B f := by
  change A.form.rep.Integral B.form.rep f ↔ _
  constructor
  · intro h
    simpa using A.integral_toRep.seq (h.seq B.integral_ofRep)
  · intro h
    simpa using A.integral_ofRep.seq (h.seq B.integral_toRep)


theorem integral_reframe_hom (e : IsoA A.gen Q) :
    A.Integral (A.reframe e) e.hom := by
  refine ⟨aid _, ?_⟩
  simp [map, reframe]

theorem integral_reframe_inv (e : IsoA A.gen Q) :
    (A.reframe e).Integral A e.inv := by
  refine ⟨aid _, ?_⟩
  simp [map, reframe]

end Bundle

namespace Form

variable (L : Form P) (M : Form Q)

theorem integral_reframe_hom (e : IsoA P Q) :
    L.Integral (L.reframe e) e.hom := by
  unfold reframe
  nth_rw 1 [← L.form_rep]
  exact (Bundle.integral_form ..).mpr (Bundle.integral_reframe_hom ..)

theorem integral_reframe_inv (e : IsoA P Q) :
    (L.reframe e).Integral L e.inv := by
  unfold reframe
  nth_rw 2 [← L.form_rep]
  exact (Bundle.integral_form ..).mpr (Bundle.integral_reframe_inv ..)

theorem reframe_le_iff (e : IsoA P Q) :
    L.reframe e ≤ M ↔ L.Integral M e.hom := by
  rw [le_iff]
  constructor
  · intro h
    simpa using (L.integral_reframe_hom e).seq h
  · intro h
    simpa using (L.integral_reframe_inv e).seq h

theorem le_reframe_iff (e : IsoA P Q) :
    M ≤ L.reframe e ↔ M.Integral L e.inv := by
  rw [le_iff]
  constructor
  · intro h
    simpa using h.seq (L.integral_reframe_inv e)
  · intro h
    simpa using h.seq (L.integral_reframe_hom e)

theorem reframe_eq_iff (e : IsoA P Q) :
    L.reframe e = M ↔ L.Integral M e.hom ∧ M.Integral L e.inv := by
  rw [le_antisymm_iff, reframe_le_iff, le_reframe_iff]

@[simp] theorem reframe_refl : L.reframe (IsoA.refl _) = L := by
  rw [reframe_eq_iff]; exact ⟨L.integral_aid, L.integral_aid⟩

theorem reframe_trans (e : IsoA P Q) (d : IsoA Q U) :
    L.reframe (e.trans d) = (L.reframe e).reframe d := by
  rw [reframe_eq_iff]
  exact ⟨(L.integral_reframe_hom e).seq ((L.reframe e).integral_reframe_hom d),
    ((L.reframe e).integral_reframe_inv d).seq (L.integral_reframe_inv e)⟩

theorem reframe_mono {L L' : Form P} (h : L ≤ L') (e : IsoA P Q) :
    L.reframe e ≤ L'.reframe e := by
  rw [le_iff] at h
  rw [reframe_le_iff]
  simpa using h.seq (L'.integral_reframe_hom e)

theorem Integral.tensor {L : Form P} {M : Form Q} {L' : Form U} {M' : Form V}
    {f : Mor P Q} {g : Mor U V} (hf : L.Integral M f) (hg : L'.Integral M' g) :
    (L.tensor L').Integral (M.tensor M') (f ⊗ₐ g) :=
  (Bundle.integral_form ..).mpr (Bundle.Integral.tensor hf hg)

theorem tensor_mono {L L' : Form P} {M M' : Form Q} (h : L ≤ L') (k : M ≤ M') :
    L.tensor M ≤ L'.tensor M' := by
  rw [le_iff] at h k ⊢
  simpa using h.tensor k

theorem tensor_reframe (e : IsoA P U) (d : IsoA Q V) :
    (L.reframe e).tensor (M.reframe d) = (L.tensor M).reframe (e.tensor d) := by
  rw [eq_comm, reframe_eq_iff]
  exact ⟨(L.integral_reframe_hom e).tensor (M.integral_reframe_hom d),
    (L.integral_reframe_inv e).tensor (M.integral_reframe_inv d)⟩

theorem Integral.bip {L : Form P} {M : Form Q} {L' : Form U} {M' : Form V}
    {f : Mor P Q} {g : Mor U V} (hf : L.Integral M f) (hg : L'.Integral M' g) :
    (L.bip L').Integral (M.bip M') (_root_.OAI.NumberTheory.Langlands.bip.map f g) :=
  (Bundle.integral_form ..).mpr (Bundle.Integral.bip hf hg)

theorem bip_mono {L L' : Form P} {M M' : Form Q} (h : L ≤ L') (k : M ≤ M') :
    L.bip M ≤ L'.bip M' := by
  rw [le_iff] at h k ⊢
  simpa using h.bip k

theorem bip_reframe (e : IsoA P U) (d : IsoA Q V) :
    (L.reframe e).bip (M.reframe d) = (L.bip M).reframe (bip.iso e d) := by
  rw [eq_comm, reframe_eq_iff]
  exact ⟨(L.integral_reframe_hom e).bip (M.integral_reframe_hom d),
    (L.integral_reframe_inv e).bip (M.integral_reframe_inv d)⟩

end Form

namespace Bundle

theorem reframe_form (e : IsoA A.gen Q) :
    A.form.reframe e = (A.reframe e).form := by
  rw [Form.reframe_eq_iff, integral_form, integral_form]
  exact ⟨A.integral_reframe_hom e, A.integral_reframe_inv e⟩

theorem tensor_form :
    A.form.tensor B.form = (A.tensor B).form := by
  unfold Form.tensor
  rw [le_antisymm_iff, Form.le_iff, Form.le_iff, integral_form, integral_form]
  constructor
  · simpa using! A.integral_ofRep.tensor B.integral_ofRep
  · simpa using! A.integral_toRep.tensor B.integral_toRep

theorem bip_form :
    A.form.bip B.form = (A.bip B).form := by
  unfold Form.bip
  rw [le_antisymm_iff, Form.le_iff, Form.le_iff, integral_form, integral_form]
  constructor
  · simpa using! A.integral_ofRep.bip B.integral_ofRep
  · simpa using! A.integral_toRep.bip B.integral_toRep

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
