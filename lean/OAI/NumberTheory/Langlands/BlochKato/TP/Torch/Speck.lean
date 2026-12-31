module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Slack weights on rational places

Any summable positive weights work. Normalize the archimedean one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter _root_.NumberField

lemma over_eventually (a : AlgClosure ℚ) : ∀ᶠ F : GField in atTop, a ∈ F.subfield := by
  obtain ⟨F,y,rfl⟩ := GField.exists_emb a
  exact (eventually_ge_atTop F).mono fun _ h => h (F.emb_mem_subfield y)

abbrev noon : Place ℚ := .infinite default

variable {x : PinPoint}

lemma finite_restrict_of_ne (h : x.rational ≠ noon) (F : LField) :
    ∃ v : FinPlace F, x.place F = .finite v := by
  have hr := x.rational_place F
  cases hx : x.place F with
  | finite v => exact ⟨_, rfl⟩
  | infinite v =>
    rw [hx, Place.restrict_infinite] at hr
    exact (h (hr.symm.trans (congrArg _ (Subsingleton.elim _ _)))).elim

lemma finite_nonarch (h : x.rational ≠ noon) : IsNonarchimedean x.abv := by
  intro a b
  obtain ⟨F,ha,hb⟩ := ((over_eventually a).and (over_eventually b)).exists
  obtain ⟨a, rfl⟩ := LField.mem_subfield.mp ha
  obtain ⟨b, rfl⟩ := LField.mem_subfield.mp hb
  obtain ⟨v, hv⟩ := finite_restrict_of_ne h F
  simp only [← map_add, ← PinPoint.abv_place, hv]
  exact v.isNonarchimedean ..

local instance : Encodable (Place ℚ) := Encodable.ofCountable _
def fleck (v : Place ℚ) : ℝ := (1/2)^(Encodable.encode v)
lemma fleck_pos (v : Place ℚ) : 0 < fleck v := by unfold fleck; positivity
lemma summable_fleck : Summable fleck :=
  (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).comp_injective
    (Encodable.encode_injective (α := Place ℚ))

def dust (v : Place ℚ) : ℝ := fleck v / fleck noon
def speck (x : PinPoint) : ℝ := dust x.rational
lemma dust_pos (v : Place ℚ) : 0 < dust v := div_pos (fleck_pos _) (fleck_pos _)
lemma summable_dust : Summable dust := summable_fleck.div_const _
lemma dust_noon : dust noon = 1 := div_self (fleck_pos _).ne'
lemma speck_pos (x : PinPoint) : 0 < speck x := dust_pos _
lemma speck_arch (h : x.rational = noon) : speck x = 1 := by rw [speck,h,dust_noon]


lemma speck_bdd (p : Pin) : ∃ C : ℝ, 0 < C ∧ ∀ x, |p x| ≤ C * speck x := by
  obtain ⟨D, hD⟩ := p.bdd
  let s := {v : Place ℚ | ∀ x : PinPoint, x.rational = v → p x = 0}
  have h : sᶜ.Finite := p.finite
  obtain ⟨C, hC⟩ := (h.image (fun v => D / dust v)).bddAbove
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun x => ?_⟩
  by_cases hx : x.rational ∈ s
  · rw [hx x rfl, abs_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_right ..)) (speck_pos _).le
  · apply (hD x).trans
    exact (div_le_iff₀ (speck_pos _)).mp ((hC ⟨_, hx, rfl⟩).trans (le_max_left ..))

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
