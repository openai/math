module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Jacobians

/-!
# Orthogonal splittings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open H.Row Mat

variable {A B C D E F : Slot}

structure OPair (f : Op B A) (p : Op C B) : Prop where
  left : f.adj ◆ f = 1
  right : p ◆ p.adj = 1
  zero : p ◆ f = 0
  whole : f ◆ f.adj + p.adj ◆ p = 1

namespace OPair
variable {f : Op B A} {p : Op C B}

theorem zero' (h : OPair f p) : f.adj ◆ p.adj = 0 := by rw [← adj_mm, h.zero, adj_zero]

theorem splits (h : OPair f p) : Splits f p :=
  .of_resolve _ _ h.left h.right h.zero h.zero' h.whole

theorem inj (h : OPair f p) : f.Inj := h.splits.inj
theorem surj (h : OPair f p) : p.Surj := h.splits.surj

/-- Its orthogonal frame. -/
@[simps] def frame (h : OPair f p) : BasisChange B (A + C) where
  mat := f.cols p.adj
  inv := f.adj.rows p
  mi := by rw [cols_rows, h.whole]
  im := by
    apply ext_rows <;> apply ext_cols <;> simp [h.left, h.right, h.zero, h.zero']

theorem unitary (h : OPair f p) : h.frame.Unitary := by simp [BasisChange.Unitary]

theorem adj (h : OPair f p) : OPair p.adj f.adj where
  left := by simpa using h.right
  right := by simpa using h.left
  zero := h.zero'
  whole := by rw [add_comm]; simpa using h.whole

theorem inl : OPair (inl A B ℂ) (snd A B ℂ) :=
  ⟨by simp, by simp, by simp, by simpa using sum_proj (R:=ℂ) (A:=A) (B:=B)⟩

theorem inr : OPair (inr A B ℂ) (fst A B ℂ) := by simpa using (inl (A:=A) (B:=B)).adj

theorem of_card (hc : B.card = (A + C).card)
    (hf : f.adj ◆ f = 1) (hp : p ◆ p.adj = 1) (h : p ◆ f = 0) : OPair f p := by
  refine ⟨hf, hp, h, ?_⟩
  have k : f.adj ◆ p.adj = 0 := by rw [← adj_mm, h, adj_zero]
  let m := f.cols p.adj
  let n := f.adj.rows p
  have e : n ◆ m = 1 := by
    apply ext_rows <;> apply ext_cols <;> simp [n, m, hf, hp, h, k]
  obtain ⟨r⟩ := Reindex.of_card_eq (congrFun hc.symm)
  have v : (r.mat ℂ ◆ n) ◆ (m ◆ r.symm.mat ℂ) = 1 := by
    rw [mm_assoc, ← mm_assoc n, e, one_mm, r.xs]
  have w := BasisChange.of_square_right_inv v
  rw [mm_assoc, r.sx_assoc] at w
  simpa [m, n] using w

theorem of_unitary {u : BasisChange B (A + C)} (hu : u.Unitary) :
    OPair (u.mat ◆ Mat.inl A C ℂ) (snd A C ℂ ◆ u.inv) :=
  of_card u.card (by simp [hu.adj_mat]) (by simp [hu.adj_inv]) (by simp)

theorem exists_isometry (hf : f.adj ◆ f = 1) : ∃ (C : Slot) (p : Op C B), OPair f p := by
  have hi : f.Inj := ⟨_, hf⟩
  obtain ⟨C, hc⟩ := hi.exists_card
  obtain ⟨u, hu, rfl⟩ := BasisChange.complete_iso hf hc
  exact ⟨_, _, of_unitary hu⟩

theorem add_right (h : OPair f p) (D : Slot) :
    OPair (Mat.inl B D ℂ ◆ f) (p.bidi (1 : Op D D)) := by
  refine of_card ?_ (by simp [h.left]) (by simp [bidi_mm, h.right]) (by simp [h.zero])
  funext i
  rw [Shape.card_add, h.splits.card]; simp [add_assoc]

theorem kron_right (h : OPair f p) (D : Slot) :
    OPair (f ⍟ (1 : Op D D)) (p ⍟ (1 : Op D D)) :=
  of_card (h.splits.kron_right D).card (by simp [kron_mm, h.left])
    (by simp [kron_mm, h.right]) (by simp [kron_mm, h.zero])

theorem kron_left (h : OPair f p) (D : Slot) :
    OPair ((1 : Op D D) ⍟ f) ((1 : Op D D) ⍟ p) :=
  of_card (h.splits.kron_left D).card (by simp [kron_mm, h.left])
    (by simp [kron_mm, h.right]) (by simp [kron_mm, h.zero])

theorem bidi (h : OPair f p) {g : Op E D} {q : Op F E} (k : OPair g q) :
    OPair (f.bidi g) (p.bidi q) := by
  apply of_card
  · funext i
    rw [Shape.card_add, h.splits.card, k.splits.card]
    simp only [Shape.card_add]; ac_rfl
  · simp [bidi_mm, h.left, k.left]
  · simp [bidi_mm, h.right, k.right]
  · simp only [bidi_mm, h.zero, k.zero]
    apply ext_rows <;> apply ext_cols <;> simp

theorem left_only : OPair (1 : Op A A) (0 : Op 0 A) where
  left := by simp
  right := by ext i a b : 3; cases a
  zero := by simp
  whole := by simp

theorem right_only : OPair (0 : Op A 0) (1 : Op A A) := by
  simpa using (left_only (A:=A)).adj

end OPair

namespace BasisChange

/-- Distribution. -/
def distr (A B C : Slot) : BasisChange ((A + B) * C) (A * C + B * C) :=
  (OPair.inl.kron_right C).frame

theorem distr_unitary : (distr A B C).Unitary := OPair.unitary _

theorem distr_mat :
    (distr A B C).mat =
      cols (inl A B ℂ ⍟ (1 : Op C C)) (inr A B ℂ ⍟ (1 : Op C C)) := by
  simp [distr]

theorem distr_inv :
    (distr A B C).inv =
      rows (fst A B ℂ ⍟ (1 : Op C C)) (snd A B ℂ ⍟ (1 : Op C C)) := by
  simp [distr]

theorem distr_cols (f : Op D A) (g : Op D B) (h : Op E C) :
    (f.cols g ⍟ h) ◆ (distr A B C).mat = (f ⍟ h).cols (g ⍟ h) := by
  simp [distr_mat, mm_cols, kron_mm]

theorem distr_rows (f : Op A D) (g : Op B D) (h : Op C E) :
    (distr A B C).inv ◆ (f.rows g ⍟ h) = (f ⍟ h).rows (g ⍟ h) := by
  simp [distr_inv, rows_mm, kron_mm]

theorem distr_bidi (f : Op D A) (g : Op E B) (h : Op F C) :
    (distr D E F).inv ◆ (f.bidi g ⍟ h) ◆ (distr A B C).mat = (f ⍟ h).bidi (g ⍟ h) := by
  apply ext_rows <;> apply ext_cols <;> simp [distr_inv, distr_mat, kron_mm]

end BasisChange
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
