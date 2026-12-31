module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Dry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef

/-! # Pages on the ambient space -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable (D : Desk)

/-- Ambient pulse group (nonnegative frequencies). -/
abbrev Folio (G : Coef) : Type := D.hall (G := G)

variable {G : Coef}

def sheet (c : D.U) : AddSubgroup (D.Folio G) :=
  (D.page c).comap D.hall.subtype

/-- Upper frequency at most s. -/
def initial (x : Q) (s : ℝ) : AddSubgroup (D.Folio G) :=
  (D.early x s).comap D.hall.subtype

/-- Gap at least s. -/
def finalGap (p : Needle) (s : ℝ) : AddSubgroup (D.Folio G) :=
  (D.gap p s).comap D.hall.subtype

/-- Lower frequency at least s. -/
abbrev finalFreq (x : Q) := D.finalGap (G := G) (stamp x 0)

theorem sheet_mono : Monotone (D.sheet (G := G)) :=
  fun _ _ h _ a => D.turn h a

theorem initial_mono (x) : Monotone (D.initial (G := G) x) :=
  fun _ _ h _ a => D.early_mono x h a

theorem final_anti (p) : Antitone (D.finalGap (G := G) p) :=
  fun _ _ h _ a => D.gap_anti p h a

variable {D} {p : Needle} {x : Q} {s w : ℝ} {c : D.U} {v : D.Folio G}

theorem final_zero (hs : s ≤ 0) (v : D.Folio G) : v ∈ D.finalGap p s :=
  gap_nonpos hs (D.hall_late _ v.prop)

theorem initial_final (h : v ∈ D.initial p.x s) (g : v ∈ D.finalGap p s) : v = 0 :=
  Subtype.ext (early_gap h g)

theorem final_iff : v ∈ D.finalFreq x s ↔ v.val ∈ D.late x s := by
  rcases le_total s 0 with hs|hs
  · exact iff_of_true (final_zero hs v) (D.late_anti x hs (D.hall_late x v.prop))
  · rw [← D.gap_origin x hs]; rfl

theorem initial_freq (h : v ∈ D.initial x s) (g : v ∈ D.finalFreq x s) : v = 0 :=
  initial_final (p := stamp x 0) h g

theorem initial_zero (h : v ∈ D.initial x s) (hs : s ≤ 0) : v = 0 :=
  initial_freq h (final_zero hs v)

theorem initial_limit (h : ∀ ε : ℝ, 0 < ε → v ∈ D.initial x (s+ε)) :
    v ∈ D.initial x s := early_closed h

theorem final_limit (h : ∀ ε : ℝ, 0 < ε → v ∈ D.finalGap p (s-ε)) :
    v ∈ D.finalGap p s := gap_closed h

/-- Dry page with specified upper endpoint. -/
structure Frame (D : Desk) (x : Q) (w : ℝ) (c : D.U) : Prop where
  dry : Dry c
  roof : D.roofline x c = w

namespace Frame

theorem add (h : D.Frame x w c) {d} (hd : Dry d) (he : D.hi x d = 0) :
    D.Frame x w (c+d) :=
  ⟨h.dry.add hd,by rw [roofline_add,h.roof,he,add_zero]⟩

theorem span (h : D.Frame x w c) : D.span x c = w :=
  (h.dry.span x).trans h.roof

theorem initial (h : D.Frame x w c) (hv : v ∈ D.sheet c) : v ∈ D.initial x w :=
  ⟨c,hv,h.roof.le⟩

theorem fee (h : D.Frame x w c) (i P) : D.Frame x w (c+D.fare i P) :=
  h.add (.fare _ _) rfl

theorem gone (h : D.Frame x w c) (hw : w ≤ 0) (hv : v ∈ D.sheet c) : v = 0 :=
  initial_zero (h.initial hv) hw

end Frame

/-- Set upper endpoint. -/
def fit (D : Desk) (x : Q) (c : D.U) (w : ℝ) :=
  c + (w-D.roofline x c) • D.top x

theorem Dry.fit (h : Dry c) (x w) : D.Frame x w (D.fit x c w) :=
  ⟨h.add (.smul _ (.top x)), by simp [Desk.fit,roofline_add]⟩

theorem Frame.fit (h : D.Frame x w c) {y} (hne : y ≠ x) (t) :
    D.Frame x w (D.fit y c t) :=
  h.add (.smul _ (.top _)) (by simp [hne])

theorem sheet_fit (hv : v ∈ D.sheet c) (hw : v ∈ D.initial x w) :
    v ∈ D.sheet (D.fit x c w) :=
  fold_early hw hv (by simp)

theorem get_sheet (v : D.Folio G) : ∃ c, Dry c ∧ v ∈ D.sheet c := v.prop

theorem get_frame (hv : v ∈ D.initial x w) :
    ∃ c, D.Frame x w c ∧ v ∈ D.sheet c := by
  obtain ⟨_,h,hc⟩ := get_sheet v
  exact ⟨_,h.fit x w,sheet_fit hc hv⟩

theorem get_two {y t} (hne : x ≠ y)
    (hx : v ∈ D.initial x w) (hy : v ∈ D.initial y t) :
    ∃ c, D.Frame x w c ∧ D.Frame y t c ∧ v ∈ D.sheet c := by
  obtain ⟨_,h,hc⟩ := get_frame hy
  exact ⟨_,h.dry.fit x w,h.fit hne w,sheet_fit hc hx⟩

theorem get_initial (v : D.Folio G) (x s) : ∃ t, s ≤ t ∧ v ∈ D.initial x t := by
  obtain ⟨c,_,h⟩ := get_sheet v
  exact ⟨_,le_max_left s (D.roofline x c),c,h,le_max_right ..⟩

/-- Family of endomorphisms of the ambient pulse space. -/
abbrev Pool (D : Desk) := (G : Coef) → AddMonoid.End (D.Folio G)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
