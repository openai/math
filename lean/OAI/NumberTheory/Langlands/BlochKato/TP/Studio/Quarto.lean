module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SwatchFee

/-!
# Rectangular gauges in a larger palette
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


variable (P : Packets K) (b : ℕ → ℝ)

/-- High rectangle in the full palette. -/
def Quarto (d : Paint K) : Prop := d.2 = 0 ∧ (P.bar b).High d

variable {P b}

lemma exists_rect_of_snd {d : Paint K} (h : d.2 = 0) : ∃ z, d = rect z :=
  ⟨d.1,Prod.ext rfl h⟩

lemma boxWidth_eq {d : Paint K} (h : d.2 = 0) (i : ℕ) :
    boxWidth b d.1 i = (P.bed b).w d i := by
  obtain ⟨_,rfl⟩ := exists_rect_of_snd h
  exact ((P.bed b).w_rect ..).symm

lemma boxVol_eq {d : Paint K} (h : d.2 = 0) :
    boxVol b d.1 = Raw.vol P b d := by
  simp [boxVol, Raw.vol, boxWidth_eq (P := P) h]

variable {d e : Paint K}

lemma Quarto.high (h : Quarto P b d) : BoxHigh b d.1 := by
  intro i
  rw [boxWidth_eq (P := P) h.1]
  exact h.2.2 i

lemma quarto_of_box (hr : d.2 = 0) (h : BoxHigh b d.1) : Quarto P b d := by
  refine ⟨hr,?_,?_⟩
  · obtain ⟨_,rfl⟩ := exists_rect_of_snd hr
    simp
  · intro i
    simpa only [boxWidth_eq (P := P) hr] using! h i

lemma Quarto.larger (h : Quarto P b d) (he : e.2 = 0) (hle : d ≤ e) :
    Quarto P b e :=
  quarto_of_box he (h.high.mono hle.1)


variable (P b) (E : Point) {V : Type} [AddCommGroup V] [Module E.R V]

/-- A rectangular gauge inside the palette. -/
structure PrintOK (X : Paint K → Submodule E.R V)
    (m : ℕ) (C : ℝ) (low : Paint K → ℝ → Set V) : Prop where
  swatch : Swatch E b (X ∘ rect) m C (low ∘ rect)

namespace PrintOK

variable {P b E} {X : Paint K → Submodule E.R V} {m : ℕ} {C : ℝ}
    {low : Paint K → ℝ → Set V} (h : PrintOK b E X m C low)

include h

lemma one_le : 1 ≤ C := h.swatch.one_le

lemma mem (hd : Quarto P b d) {r : ℝ} (hr : 1 ≤ r) :
    low d r ⊆ (X d : Set V) := by
  obtain ⟨d,rfl⟩ := exists_rect_of_snd hd.1
  exact fun _ hx => h.swatch.mem hd.high hr hx

lemma larger (hd : Quarto P b d) (he : e.2 = 0) (hle : d ≤ e) {r : ℝ} (hr : 1 ≤ r) :
    low d r ⊆ low e r := by
  obtain ⟨d,rfl⟩ := exists_rect_of_snd hd.1
  obtain ⟨e,rfl⟩ := exists_rect_of_snd he
  exact h.swatch.larger hd.high hle.1 hr

lemma ball (hd : Quarto P b d) : Expense.Ball E (low d) := by
  obtain ⟨d,rfl⟩ := exists_rect_of_snd hd.1
  exact h.swatch.ball hd.high

lemma ballW (hd : Quarto P b d) :
    Expense.Ball E (fun r => {x : X d | x.val ∈ low d r}) :=
  gauge_within (h.ball hd) _


lemma radius (hd : Quarto P b d) :
    Radius E m (Raw.vol P b d) C (fun r => {x : X d | x.val ∈ low d r}) := by
  rw [← boxVol_eq hd.1]
  obtain ⟨d,rfl⟩ := exists_rect_of_snd hd.1
  exact h.swatch.radius hd.high

lemma patch (hd : Quarto P b d) (i : ℕ)
    {g} (hg : Grid.Apart g) (hc : Pole.width (Grid.whole g) = (P.bed b).w d i)
    {r : ℝ} (hr : 1 ≤ r) (x : V) (hx : x ∈ X d)
    (read : ∀ p ∈ g, ∃ (a : Pole K) (y : V), a ⊓ p = 0 ∧
      y ∈ low (d + mark i a) r ∧
      x - y ∈ X (d + mark i a - mark i p))
    {H : ℝ} (hH : 2 ≤ H) :
    E.Force (C * Raw.vol P b d / H) (fun t => t • x ∈ low d (H ^ C * r)) := by
  rw [← boxVol_eq hd.1]
  rw [← boxWidth_eq hd.1] at hc
  obtain ⟨d,rfl⟩ := exists_rect_of_snd hd.1
  refine h.swatch.patch (d := d) hd.high i hg hc hr x hx ?_ hH
  simpa only [Function.comp_apply, map_sub, map_add, rect_single] using read

lemma fee (hd : Quarto P b d) (he : Quarto P b e) (f : X d →ₗ[E.R] X e) (i : ℕ)
    {g} (hg : Grid.Apart g) (hc : Pole.width (Grid.whole g) = (P.bed b).w e i)
    {B H : ℝ} (hB : 1 ≤ B) (hH : 2 ≤ H)
    (read : ∀ (x : X d), ∀ p ∈ g, ∃ (a : Pole K) (j : ℤ), a ⊓ p = 0 ∧
      d ≤ e + mark i a ∧ |(j : ℝ)| ≤ B ∧
      (f x).val - j • x.val ∈ X (e + mark i a - mark i p)) :
    Expense E (fun r => {x | x.val ∈ low d r}) (fun r => {x | x.val ∈ low e r})
      f (H ^ C * (4 * B)) (C * Raw.vol P b e / H) := by
  rw [← boxVol_eq he.1]
  rw [← boxWidth_eq he.1] at hc
  obtain ⟨d,rfl⟩ := exists_rect_of_snd hd.1
  obtain ⟨e,rfl⟩ := exists_rect_of_snd he.1
  refine h.swatch.fee (d := d) (e := e) hd.high he.high f i hg hc hB hH ?_
  intro x p hp
  obtain ⟨a,j,ha,hde,hj,mem⟩ := read x p hp
  exact ⟨a,j,ha,hde.1,hj, by rw [Function.comp_apply, map_sub, map_add]; exact mem⟩

end PrintOK

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
