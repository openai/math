module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Elementary

/-!
# Pricing evaluated matrices

The archimedean half of the cost statements: comparison of packet and
geometric matrices with a saving exponent for the error.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Cal Filter Sample H.Row
open Mat

variable {A E F : Slot}

structure Match (gain c : ℝ) (x y : Op A E) : Prop where
  model : spine.Cost y c
  error : spine.Cost (x - y) (c-gain)

namespace Match
variable {g c d : ℝ} {x y : Op A E}

lemma actual (h : Match g c x y) (hg : 0 ≤ g) : spine.Cost x c := by
  simpa using (h.error.mono (sub_le_self _ hg)).add h.model

lemma self (h : spine.Cost x c) : Match g c x x :=
  ⟨h, by rw [sub_self]; apply Place.Cost.zero⟩

lemma mono (h : Match g c x y) (he : c ≤ d) : Match g d x y :=
  ⟨h.model.mono he,h.error.mono (sub_le_sub_right he _)⟩

lemma mm (hg : 0 ≤ g) (h : Match g c x y) {u v : Op E F}
    (k : Match g d u v) :
    Match g (c+d) (x ◆ u) (y ◆ v) := by
  refine ⟨h.model.mm k.model,?_⟩
  rw [← sub_add_sub_cancel (x ◆ u) (y ◆ u), ← sub_mm, ← mm_sub]
  exact ((h.error.mm (k.actual hg)).mono (by linarith)).add
    ((h.model.mm k.error).mono (by linarith))

end Match

/-- Negative cost discrepancy (for tracking idealized shears). -/
@[expose] def Whisper (x y : Op A E) : Prop :=
  ∃ d, d < 0 ∧ spine.Cost (x-y) d

lemma Whisper.self (x : Op A E) : Whisper x x :=
  ⟨-1,by norm_num,by rw [sub_self]; apply Place.Cost.zero⟩

lemma Whisper.mm {x y : Op A E} (h : Whisper x y) {u v : Op E F} (h' : Whisper u v)
    (hy : spine.Cost y 0) (hv : spine.Cost v 0) :
    Whisper (x ◆ u) (y ◆ v) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := h'
  let g := -(max c d)
  have e : 0 - g = max c d := by dsimp [g]; ring
  have hx : Match g 0 x y := ⟨hy,e.symm ▸ h.mono (le_max_left _ _)⟩
  have hu : Match g 0 u v := ⟨hv,e.symm ▸ k.mono (le_max_right _ _)⟩
  have hn := max_lt hc hd
  exact ⟨_,by linarith,(Match.mm (by linarith : 0 ≤ g) hx hu).error⟩

open Common.TruncPath
variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
  {b : Batch B t a} {T : Tile}

namespace Lab.Ray

variable {W : Lab b T} (r : W.Ray) (j : ℕ)

@[expose] def Snap (C : ℝ) (p : Reindex A A) (q : Reindex E E)
    (G : Mat A E Poly) (y : Op A E) : Prop :=
  Match W.gain (C * W.wear j) (eval G r.g.1 r.z)
    (p.symm.mat ℂ ◆ y ◆ q.mat ℂ)

variable {r j} {C D : ℝ} {p : Reindex A A} {q : Reindex E E} {s : Reindex F F}
  {G : Mat A E Poly} {x : Op A E}

lemma Snap.mono (h : r.Snap j C p q G x) (he : C ≤ D) :
    r.Snap j D p q G x :=
  Match.mono h (mul_le_mul_of_nonneg_right he (W.wear_pos j).le)

lemma Snap.mm {H : Mat E F Poly} {y : Op E F} (h : r.Snap j C p q G x)
    (k : r.Snap j D q s H y) :
    r.Snap j (C+D) p s (G ◆ H) (x ◆ y) := by
  rw [Snap,add_mul]
  simpa using Match.mm W.gain_pos.le h k

lemma Snap.one : r.Snap j 0 p p 1 1 := by
  simp [Snap]
  exact Match.self Place.Cost.one

lemma Snap.perm {e : Reindex E A} (h : x ◆ q.mat ℂ = p.mat ℂ ◆ e.mat ℂ) :
    r.Snap j 0 p q (e.mat Poly) x := by
  simp [Snap,h]
  exact Match.self (Place.Cost.perm _)

end Lab.Ray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
