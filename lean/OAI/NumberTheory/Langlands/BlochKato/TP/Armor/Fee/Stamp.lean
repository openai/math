module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Law
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Toll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Face

/-!
# Stamp payments for movement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio



open Pixel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {p m : ℕ} {D : Finset (Place ℚ)} {C b r : ℝ} {e : Seam K}

lemma Fee.of_safe (h : Safe p D) {g : Pin} (hn : 0 ≤ g)
    (all : ∀ x : PinPoint, x.rational ∈ D → C*b ≤ g x)
    (prime : ∀ x : PinPoint, x.rational ∈ D → ∀ v : FinPlace ℚ,
      x.rational = .finite v → v.p.val = p → C*b*(m+1) ≤ g x) :
    Fee p m D C e b g where
  nn := hn
  fin _ := all _
  prime hx hv := prime _ (hx ▸ h.prime _ hv) _ hx hv
  arch hx _ := all _ (hx ▸ h.arch _)

lemma Fee.stamp (h : Safe p D) (hr : 0 ≤ r) (hp : C*b*(m+1) ≤ r) :
    Fee p m D C e b (Pixel.stamp D r) := by
  apply Fee.of_safe h (stamp_nonneg _ hr)
  · intro x hx
    rw [stamp_apply, ite_eq_left hx]
    exact le_of_mul_le_mul_right
      (hp.trans (le_mul_of_one_le_right hr (by simp))) (by positivity)
  · intro x hx _ _ _
    rw [stamp_apply, ite_eq_left hx]
    exact hp

lemma Fee.stamp_add [Fact p.Prime] (h : Safe p D) (hr : 0 ≤ r) (hp : C*b ≤ r) :
    ∃ u : ℝ, 0 ≤ u ∧ Fee p m D C e b
      (Pixel.stamp D r + u • Pin.base (Local.rat p).toPlace) := by
  refine ⟨r*m, by positivity, ?_⟩
  have hn := stamp_nonneg {(Local.rat p).toPlace} (a := r*m) (by positivity)
  rw [stamp_singleton] at hn
  apply Fee.of_safe h (add_nonneg (stamp_nonneg _ hr) hn)
  · intro x hx
    exact le_add_of_le_of_nonneg (by rwa [stamp_apply, ite_eq_left hx]) (hn x)
  · intro x hx v hxv hv
    have hv' : v = Local.rat p :=
      FinPlace.ratEquiv.injective (by erw [Local.rat, Equiv.apply_symm_apply]; exact Subtype.ext hv)
    have he : x.rational = (Local.rat p).toPlace := by rw [hxv,hv']
    change _ ≤ Pixel.stamp D r x + ((r*m) • Pin.base (Local.rat p).toPlace : Pin) x
    rw [stamp_apply, ite_eq_left hx]
    simpa [he, mul_add, add_comm] using
      mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ m+1)
