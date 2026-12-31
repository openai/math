module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Restriction and quotient of forms

Presented first by the universal property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {X P Q : R.G}

/-- L is the restriction of M to i. -/
structure IsSub (M : Form X) (i : Mor P X) (L : Form P) : Prop where
  monic : i.Monic
  test {Y : R.G} (N : Form Y) (f : Mor Y P) :
    N.Integral L f ↔ N.Integral M (f ≫ₐ i)

/-- L is the quotient of M along p. -/
structure IsQuot (M : Form X) (p : Mor X P) (L : Form P) : Prop where
  epic : p.Epic
  test {Y : R.G} (N : Form Y) (f : Mor P Y) :
    L.Integral N f ↔ M.Integral N (p ≫ₐ f)

variable {M M' : Form X} {L L' : Form P} {N : Form Q}

namespace IsSub

variable {i : Mor P X} (h : M.IsSub i L)
include h

theorem le_iff (L' : Form P) : L' ≤ L ↔ L'.Integral M i := by
  rw [Form.le_iff, h.test, Mor.aid_seq]

theorem integral : L.Integral M i :=
  (h.le_iff _).mp le_rfl

theorem mono (g : M'.IsSub i L') (k : M ≤ M') : L ≤ L' := by
  rw [g.le_iff]
  simpa only [Mor.seq_aid] using h.integral.seq ((Form.le_iff ..).mp k)

theorem unique (g : M.IsSub i L') : L = L' :=
  le_antisymm (h.mono g le_rfl) (g.mono h le_rfl)

theorem trans {j : Mor Q P} (k : L.IsSub j N) : M.IsSub (j ≫ₐ i) N where
  monic := k.monic.seq h.monic
  test := by intros; rw [k.test, h.test, Mor.seq_assoc]

end IsSub

namespace IsQuot

variable {p : Mor X P} (h : M.IsQuot p L)
include h

theorem le_iff (L' : Form P) : L ≤ L' ↔ M.Integral L' p := by
  rw [Form.le_iff, h.test, Mor.seq_aid]

theorem integral : M.Integral L p :=
  (h.le_iff _).mp le_rfl

theorem mono (g : M'.IsQuot p L') (k : M ≤ M') : L ≤ L' := by
  rw [h.le_iff]
  simpa only [Mor.aid_seq] using ((Form.le_iff ..).mp k).seq g.integral

theorem unique (g : M.IsQuot p L') : L = L' :=
  le_antisymm (h.mono g le_rfl) (g.mono h le_rfl)

theorem trans {q : Mor P Q} (k : L.IsQuot q N) : M.IsQuot (p ≫ₐ q) N where
  epic := h.epic.seq k.epic
  test := by intros; rw [k.test, h.test, Mor.seq_assoc]

end IsQuot


theorem isSub_reframe (M : Form X) (e : IsoA X P) :
    M.IsSub e.inv (M.reframe e) where
  monic := e.inv_monic
  test _ _ :=
    ⟨fun h => h.seq (M.integral_reframe_inv e), fun h => by
      simpa using h.seq (M.integral_reframe_hom e)⟩

theorem isQuot_reframe (M : Form X) (e : IsoA X P) :
    M.IsQuot e.hom (M.reframe e) where
  epic := e.hom_epic
  test _ _ :=
    ⟨fun h => (M.integral_reframe_hom e).seq h, fun h => by
      simpa using (M.integral_reframe_inv e).seq h⟩

@[simp] theorem isSub_reframe_hom (M : Form X) (e : IsoA X P) :
    (M.reframe e).IsSub e.hom M := by
  simpa [← reframe_trans] using (M.reframe e).isSub_reframe e.symm

@[simp] theorem isQuot_reframe_inv (M : Form X) (e : IsoA X P) :
    (M.reframe e).IsQuot e.inv M := by
  simpa [← reframe_trans] using (M.reframe e).isQuot_reframe e.symm

variable {Y : R.G}

theorem IsSub.reframe {i : Mor P X} (h : M.IsSub i L)
    (d : IsoA X Y) (e : IsoA P Q) {j : Mor Q Y}
    (he : i ≫ₐ d.hom = e.hom ≫ₐ j) :
    (M.reframe d).IsSub j (L.reframe e) := by
  have hi := ((M.isSub_reframe_hom d).trans h).trans (L.isSub_reframe e)
  rw [he] at hi
  simpa using hi

theorem IsQuot.reframe {p : Mor X P} (h : M.IsQuot p L)
    (d : IsoA X Y) (e : IsoA P Q) {q : Mor Y Q}
    (he : p ≫ₐ e.hom = d.hom ≫ₐ q) :
    (M.reframe d).IsQuot q (L.reframe e) := by
  have hp := (M.isQuot_reframe_inv d).trans (h.trans (L.isQuot_reframe e))
  rw [he] at hp
  simpa using hp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
