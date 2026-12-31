module

public import OAI.NumberTheory.Langlands.IsAbelian
public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare

/-! # One-relation and two-relation cokernels -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {C D : Ac.{0}} {A B X T A' B' X' T' U : C}

abbrev Present (f : Mor A X) (q : Mor X T) := CokernelA f q

variable [Abel C] [Abel D]

abbrev co (f : Mor A X) := f.range.quot
abbrev proj (f : Mor A X) : Mor X (co f) := f.range.proj

theorem present (f : Mor A X) : Present f (proj f) :=
  cokernelA_iff.mpr ⟨f.exact_range,f.range.proj_epic⟩

namespace Present

variable {f : Mor A X} {g : Mor B X} {q : Mor X T}
  {f' : Mor A' X'} {g' : Mor B' X'} {q' : Mor X' T'}
  {F : AF C D}

theorem epic (h : Present f q) : q.Epic := (cokernelA_iff.mp h).2

theorem exact (h : Present f q) : ExactA f q := (cokernelA_iff.mp h).1

theorem map (h : Present f q) (r : F.RightExact) : Present (F.map f) (F.map q) :=
  cokernelA_iff.mpr (r h.exact h.epic)

def compare (h : Present f q) (h' : Present f' q')
    (a : IsoA A A') (x : IsoA X X')
    (e : f ≫ₐ x.hom = a.hom ≫ₐ f') : IsoA T T' :=
  h.exact.cokIso h'.exact h.epic h'.epic a x e

def iso (h : Present f q) : IsoA (co f) T :=
  (present f).compare h (.refl _) (.refl _) (by simp)


theorem map₂ (h : Present (bip.desc f g) q) (r : F.RightExact) :
    Present (bip.desc (F.map f) (F.map g)) (F.map q) := by
  rw [← F.bipIso_desc]
  exact (h.map r).seq (Mor.cancelLeft_iff.mpr (F.bipIso ..).inv_epic)

omit [Abel C] in
theorem test (k : Mor X T) (hf : f ≫ₐ k = 0) (hg : g ≫ₐ k = 0) :
    bip.desc f g ≫ₐ k = 0 := by
  apply bip.ext_out <;> simp [hf,hg]

omit [Abel C] in
private theorem test' {k : Mor X T} (h : bip.desc f g ≫ₐ k = 0) :
    f ≫ₐ k = 0 ∧ g ≫ₐ k = 0 := by
  constructor
  · simpa using congrArg (bip.inl ≫ₐ ·) h
  · simpa using congrArg (bip.inr ≫ₐ ·) h

omit [Abel C] in
theorem left (h : Present (bip.desc f g) q) : f ≫ₐ q = 0 := (test' h.zero).1

omit [Abel C] in
theorem right (h : Present (bip.desc f g) q) : g ≫ₐ q = 0 := (test' h.zero).2

omit [Abel C] in
theorem desc (h : Present (bip.desc f g) q)
    (k : Mor X U) (hf : f ≫ₐ k = 0) (hg : g ≫ₐ k = 0) :
    ∃ a, q ≫ₐ a = k := (h.cokernel k (test k hf hg)).exists


theorem adjoin (h : Present f q) {s : Mor B' T} {r : Mor T U}
    (h' : Present s r) {p : Mor B B'} (hp : p.Epic)
    (e : g ≫ₐ q = p ≫ₐ s) :
    Present (bip.desc f g) (q ≫ₐ r) := by
  refine CokernelA.of_cancel (Mor.cancelLeft_iff.mpr (h.epic.seq h'.epic))
    (test _ ?_ ?_) ?_
  · rw [← Mor.seq_assoc, h.zero, Mor.zero_seq]
  · rw [← Mor.seq_assoc,e,Mor.seq_assoc,h'.zero,Mor.seq_zero]
  intro W k hk
  obtain ⟨hf,hg⟩ := test' hk
  obtain ⟨j,rfl⟩ := (h.cokernel k hf).exists
  have hj : s ≫ₐ j = 0 := by
    apply hp.cancel.mp
    rw [← Mor.seq_assoc, ← e, Mor.seq_assoc, hg, Mor.seq_zero]
  obtain ⟨a,rfl⟩ := (h'.cokernel j hj).exists
  exact ⟨a, Mor.seq_assoc ..⟩

def coAdjoin (h : Present f q) {s : Mor B' T}
    {p : Mor B B'} (hp : p.Epic) (e : g ≫ₐ q = p ≫ₐ s) :
    IsoA (co (bip.desc f g)) (co s) :=
  (h.adjoin (present s) hp e).iso


def compare₂ (h : Present (bip.desc f g) q) (h' : Present (bip.desc f' g') q')
    (a : IsoA A A') (b : IsoA B B') (x : IsoA X X')
    (e : f ≫ₐ x.hom = a.hom ≫ₐ f') (d : g ≫ₐ x.hom = b.hom ≫ₐ g') : IsoA T T' :=
  h.compare h' (bip.iso a b) x (by
    apply bip.ext_out <;> simp [bip.iso,e,d])

end Present
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
