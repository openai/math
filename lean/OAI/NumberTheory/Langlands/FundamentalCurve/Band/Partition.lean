module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Heads
public import OAI.NumberTheory.Langlands.RankPP.RankLip

/-! CRT and width change for colengths. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

section
variable {α : Type*} [Lattice α] [OrderTop α] [Ranked α]

lemma col_sup (u v : α) : col (u ⊔ v) = col u + col v - col (u ⊓ v) := by
  unfold col
  linarith [rk_sup_add_rk_inf u v]

lemma col_via {x k : α} (hx : x ≤ k) (m) :
    col (k ⊔ m) = col k + col (x ⊔ m) - col (k ⊓ (x ⊔ m)) := by
  rw [← col_sup, ← sup_assoc, sup_eq_left.mpr hx]

/-- Splitting colengths at shorter duration (adding m) via
splitting at longer duration and splitting for base x's. -/
lemma col_split {x x₀ x₁ k k₀ k₁ m : α}
    (hx₀ : x ≤ x₀) (hx₁ : x ≤ x₁) (hs : x₀ ⊔ x₁ = ⊤)
    (hk₀ : k ≤ k₀) (hk₁ : k ≤ k₁)
    (hx : x ≤ k) (h₀ : x₀ ≤ k₀) (h₁ : x₁ ≤ k₁)
    (whole : col k = col k₀ + col k₁)
    (base : col (x ⊔ m) = col (x₀ ⊔ m) + col (x₁ ⊔ m)) :
    col (k ⊔ m) = col (k₀ ⊔ m) + col (k₁ ⊔ m) := by
  have add {u v : α} (hu : x₀ ≤ u) (hv : x₁ ≤ v) :
      col (u ⊓ v) = col u + col v :=
    col_inf (top_unique (hs ▸ sup_le_sup hu hv))
  have ek : k = k₀ ⊓ k₁ :=
    col_ext (le_inf hk₀ hk₁) (whole.trans (add h₀ h₁).symm)
  have em : x ⊔ m = (x₀ ⊔ m) ⊓ (x₁ ⊔ m) :=
    col_ext (le_inf (sup_le_sup_right hx₀ _) (sup_le_sup_right hx₁ _))
      (base.trans (add le_sup_left le_sup_left).symm)
  rw [col_via hx, col_via h₀, col_via h₁, whole, base, ek, em, inf_inf_inf_comm,
      add (le_inf h₀ le_sup_left) (le_inf h₁ le_sup_left)]
  ring

end

open scoped Ac

variable {C : Ac} {S : RankPP C} {X Y : C}

lemma gap_gc (f : Mor X Y) (u : S.pred X) (v : S.pred Y) :
    gap u (S.pre f v) = gap (S.map f u) v := by
  apply le_antisymm
  · exact (gap_mono_left ((S.gc f).le_u_l u) _).trans (S.gap_pre ..)
  · exact (gap_anti_right ((S.gc f).l_u_le v) _).trans (S.gap_map ..)

lemma fills (f : Mor X Y) (v : S.pred Y)
    (h : col (S.pre f v) = col v) :
    S.map f ⊤ ⊔ v = ⊤ := by
  rw [col_gap, gap_gc, gap_eq, col] at h
  exact eq_of_le_of_rk_ge le_top (by linarith)

lemma col_width (f : Mor X Y) {k x m : S.pred X} {k' x' m' : S.pred Y}
    (split : S.pre f x' = x)
    (hx : x ≤ k) (hx' : x' ≤ k')
    (hk : S.map f k ≤ k') (hm : S.map f m ≤ m')
    (cx : col x = col x')
    (whole : col k = col k') (base : col (x ⊔ m) = col (x' ⊔ m')) :
    col (k ⊔ m) = col (k' ⊔ m') := by
  have cf {z} (hz : x' ≤ z) : col (S.pre f z) = col z := by
    have hs := fills f x' (by rw [split, cx])
    have hs' : S.map f ⊤ ⊔ z = ⊤ := top_unique (hs ▸ sup_le_sup le_rfl hz)
    rw [col_gap, gap_gc, gap_eq, hs', col]
  have ek := col_ext (((S.gc f) _ _).mp hk) (whole.trans (cf hx').symm)
  have le : x ⊔ m ≤ S.pre f (x' ⊔ m') :=
    sup_le (split ▸ (S.gc f).monotone_u le_sup_left)
      (((S.gc f) _ _).mp (hm.trans le_sup_right))
  have em := col_ext le (base.trans (cf le_sup_left).symm)
  rw [col_via hx, col_via hx', whole, base, ek, em, ← (S.gc f).u_inf,
      cf (le_inf hx' le_sup_left)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
