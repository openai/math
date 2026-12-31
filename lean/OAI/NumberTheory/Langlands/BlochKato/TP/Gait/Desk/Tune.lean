module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

/-!
# Tuning a spectator pole
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (d : Desk K)

abbrev tune (z : ℕ) (p : Pole K) : Desk K := { d with v := d.v.update z p }

variable {x z : ℕ} {a b : Pole K}

lemma tune_self (z) : d.tune z (d.v z) = d := by simp [tune]

lemma tune_width (z a) : (d.tune z a).width z = d.b z + Pole.width a := by
  simp [width]

lemma tune_width_ne (xz : x ≠ z) (a) : (d.tune z a).width x = d.width x := by
  simp [width,xz]

lemma Valid.tune {d : Desk K} (hd : d.Valid) (h : 0 < d.b z + Pole.width a) :
    (d.tune z a).Valid where
  warm y := by
    rcases eq_or_ne y z with rfl|ne
    · rw [tune_width]; exact h
    · rw [tune_width_ne _ ne]; exact hd.warm _
  openWindow := hd.openWindow

lemma tune_header (xz : x ≠ z) (a) : (d.tune z a).header x = d.header x := by
  rw [header, tune_width_ne _ xz]; rfl

lemma tune_pad (xz : x ≠ z) (a u) :
    (d.tune z a).pad x u = (d.pad x u).update z a := by
  rw [pad,zero,tune_header _ xz,pad,zero]
  ext y : 1
  rcases eq_or_ne y z with rfl|ne
  · simp [tune,xz]
  · simp [outlay,ne]

lemma tune_page (xz : x ≠ z) (a k) :
    (d.tune z a).page x k = (d.page x k).update z a :=
  d.tune_pad xz a _

lemma tune_flush (xz : x ≠ z) (a t) :
    (d.tune z a).flush x t = d.flush x t := by
  rw [flush,tune_header _ xz]; rfl

lemma tune_shave (xz : x ≠ z) (a t) :
    (d.tune z a).shave x t = (d.shave x t).update z a := by
  rw [shave,tune_flush _ xz]; exact d.tune_pad xz a _

lemma tune_v_le (z) (ab : a ≤ b) : (d.tune z a).v ≤ (d.tune z b).v := by
  intro y
  by_cases e : y = z <;> simp [e,ab]

lemma tune_pad_le (ab : a ≤ b) (xz : x ≠ z) (u) :
    (d.tune z a).pad x u ≤ (d.tune z b).pad x u := by
  rw [pad,zero,tune_header _ xz,pad,zero,tune_header _ xz]
  exact add_le_add (sub_le_sub (d.tune_v_le z ab) le_rfl) le_rfl

lemma tune_page_le (ab : a ≤ b) (xz : x ≠ z) (k) :
    (d.tune z a).page x k ≤ (d.tune z b).page x k :=
  d.tune_pad_le ab xz _

lemma tune_shave_le (ab : a ≤ b) (xz : x ≠ z) (t) :
    (d.tune z a).shave x t ≤ (d.tune z b).shave x t := by
  rw [shave,tune_flush _ xz,shave,tune_flush _ xz]
  exact d.tune_pad_le ab xz _

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
