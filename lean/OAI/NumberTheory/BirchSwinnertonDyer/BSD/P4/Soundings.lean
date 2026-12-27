module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideGauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.TightPole.Tight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Choosing depth thresholds

One family varying over all finite places, with controlled growth
in the lane index, used simultaneously for different omission sets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Depth threshold table. -/
structure Soundings where
  β : Nat.Primes → ℤ → ℝ
  one_le (p : Nat.Primes) (i : ℤ) : 1 ≤ β p i
  ceil_eq (p : Nat.Primes) (i : ℤ) : (⌈β p i⌉ : ℝ) = β p i
  poly (p : Nat.Primes) : Poly (↑) (β p)
  slow (p : Nat.Primes) (i j : ℤ) (h : |j-i| ≤ 2) : β p j ≤ 2 * β p i

namespace Soundings

instance : Preorder Soundings := Preorder.lift β

variable (s : Soundings)

lemma nonneg (p : Nat.Primes) (i : ℤ) : 0 ≤ s.β p i := le_trans zero_le_one (s.one_le p i)

open Filter Topology

private lemma slope (n : ℕ) :
    ∃ R : ℝ, (∃ z : ℤ, (z : ℝ) = R) ∧ 2 ≤ R ∧ (1 + 2/R)^n ≤ 2 := by
  have h : Tendsto (fun R : ℝ => (1 + 2/R)^n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ => 2/R) _ _)).pow n
  obtain ⟨z,hz⟩ := (tendsto_intCast_atTop_atTop.eventually
    ((eventually_ge_atTop 2).and (h.eventually (ge_mem_nhds (show (1:ℝ)<2 by norm_num))))).exists
  exact ⟨_, ⟨z,rfl⟩, hz⟩

private lemma exists_slow {u : ℤ → ℝ} (h : Poly (↑) u) :
    ∃ v : ℤ → ℝ, u ≤ v ∧ (1 ≤ v) ∧ (∀ i, (⌈v i⌉ : ℝ) = v i) ∧ Poly (↑) v ∧
      ∀ i j, |j-i| ≤ 2 → v j ≤ 2 * v i := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨n,hn⟩ := P.power
  obtain ⟨R,z,hR,r⟩ := slope n
  have R0 : 0 < R := by linarith
  refine ⟨fun i => (R + |(i:ℝ)|)^n, fun i => ?_, fun i => ?_, fun i => ?_,
    ((Poly.const _ R).add (Poly.refl _).abs).pow n, ?_⟩
  · exact le_trans (le_abs_self _) ((hP i).trans ((hn _ (abs_nonneg _)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) n)))
  · exact one_le_pow₀ ((show 1 ≤ R by linarith).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · obtain ⟨z,rfl⟩ := z
    dsimp only
    rw [← Int.cast_abs, ← Int.cast_add, ← Int.cast_pow, Int.ceil_intCast]
  · intro i j hij
    have diff : |(j:ℝ)| - |(i:ℝ)| ≤ 2 :=
      (abs_sub_abs_le_abs_sub _ _).trans (by exact_mod_cast hij)
    calc
      _ ≤ ((1+2/R) * (R + |(i:ℝ)|))^n := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_mul, mul_add (2/R), div_mul_cancel₀ _ R0.ne']
        linarith [show 0 ≤ 2/R * |(i:ℝ)| by positivity]
      _ ≤ _ := by rw [mul_pow]; gcongr

lemma exists_ge (u : Nat.Primes → ℤ → ℝ) (h : ∀ p, Poly (↑) (u p)) :
    ∃ s : Soundings, u ≤ s.β := by
  choose v le nn iz po sl using fun p => exists_slow (h p)
  exact ⟨⟨v,nn,iz,po,sl⟩, le⟩

instance : Nonempty Soundings := by
  obtain ⟨s,_⟩ := exists_ge 0 (fun _ => Poly.const _ _)
  exact ⟨s⟩

instance : IsDirectedOrder Soundings := by
  constructor
  intro s t
  obtain ⟨r,h⟩ := exists_ge (s.β ⊔ t.β) (fun p => (s.poly p).max (t.poly p))
  exact ⟨r, (sup_le_iff.mp h).1, (sup_le_iff.mp h).2⟩

/-- Arbitrarily high thresholds, simultaneously for all places and lanes. -/
lemma eventually_ge (u : Nat.Primes → ℤ → ℝ) (h : ∀ p, Poly (↑) (u p)) :
    ∀ᶠ s : Soundings in atTop, u ≤ s.β := by
  obtain ⟨r,h⟩ := exists_ge u h
  exact (eventually_ge_atTop r).mono fun _ e => le_trans h e

lemma eventually_ge_const (u : Nat.Primes → ℝ) :
    ∀ᶠ s : Soundings in atTop, ∀ p i, u p ≤ s.β p i :=
  eventually_ge _ (fun _ => Poly.const _ _)

/-- Threshold when closing all finite places, positively on S. -/
def depth (S : Finset Nat.Primes) (i : ℤ) (p : Nat.Primes) : ℝ :=
  if p ∈ S then s.β p i else 0

variable {S T : Finset Nat.Primes} {p : Nat.Primes} {i : ℤ}

lemma depth_mem (h : p ∈ S) : s.depth S i p = s.β p i := _root_.ite_eq_left h

lemma depth_nonmem (h : p ∉ S) : s.depth S i p = 0 := _root_.ite_eq_right h

lemma depth_congr (h : p ∈ S ↔ p ∈ T) : s.depth S i p = s.depth T i p :=
  if_congr h rfl rfl

lemma depth_nonneg (S i p) : 0 ≤ s.depth S i p := by
  unfold depth
  split
  · exact s.nonneg ..
  · exact le_rfl

lemma depth_le (S i p) : s.depth S i p ≤ s.β p i := by
  unfold depth
  split
  · exact le_rfl
  · exact s.nonneg ..

lemma depth_mono (h : S ⊆ T) : s.depth S ≤ s.depth T := by
  intro i p
  by_cases e : p ∈ S
  · rw [s.depth_mem e, s.depth_mem (h e)]
  · rw [s.depth_nonmem e]
    exact s.depth_nonneg ..

lemma depth_poly (S p) : Poly (↑) (fun i => s.depth S i p) :=
  (s.poly p).of_le' fun _ =>
    (abs_of_nonneg (s.depth_nonneg ..)).trans_le (s.depth_le ..)

/-- A 1000-fold depth estimate implies the corresponding one
relative to thresholds, with an arbitrary requested additional gain. -/
lemma gain (i j : ℤ) (h : |j-i| ≤ 2) (p : Nat.Primes) (d M : ℝ)
    (hM : M ≤ s.β p i) :
    s.β p j + (1000*d + M) ≤ 1000 * (s.β p i + d) := by
  linarith [s.slow p i j h, s.nonneg p i]

end Soundings

open Wide

/-- Single-place threshold, as pole (sign reversed). -/
def pdepth (p : Nat.Primes) (d : ℝ) : Pole (Place ℚ) :=
  Finsupp.single (.finite p) (-d)

@[simp] lemma pdepth_apply (p : Nat.Primes) (d : ℝ) :
    pdepth p d (.finite p) = -d := Finsupp.single_eq_same

lemma pdepth_other (p : Nat.Primes) (d : ℝ) {v : Place ℚ} (h : v ≠ .finite p) :
    pdepth p d v = 0 := Finsupp.single_eq_of_ne h

@[simp] lemma pdepth_zero (p : Nat.Primes) : pdepth p 0 = 0 := by simp [pdepth]

lemma pdepth_anti (p : Nat.Primes) : Antitone (pdepth p) := by
  intro d e de v
  by_cases h : v = .finite p
  · simpa [h] using de
  · rw [pdepth_other p _ h, pdepth_other p _ h]

lemma pdepth_bound (p : Nat.Primes) (d : ℝ) (a : Pole (Place ℚ))
    (h : a ≤ 0) (b : a (.finite p) ≤ -d) :
    a ≤ pdepth p d := by
  intro v
  by_cases e : v = .finite p
  · rw [e, pdepth_apply]; exact b
  · rw [pdepth_other p _ e]; exact h v

lemma tight_pdepth {I : Type} {u d : I → ℝ} (h : Poly u d) (p : Nat.Primes) :
    TightPole u (fun i => pdepth p (d i)) :=
  TightPole.single _ h.neg

namespace Soundings
variable (s : Soundings)

/-- Punctured threshold table as poles (sign reversed). -/
def pin (S : Finset Nat.Primes) (i : ℤ) : Pole (Place ℚ) :=
  ∑ p ∈ S, pdepth p (s.β p i)

@[simp] lemma pin_finite (S : Finset Nat.Primes) (i : ℤ) (p : Nat.Primes) :
    s.pin S i (.finite p) = -s.depth S i p := by
  rw [pin, Finsupp.finsetSum_apply]
  by_cases h : p ∈ S
  · rw [Finset.sum_eq_single_of_mem p h, pdepth_apply, s.depth_mem h]
    intro q _ e
    exact pdepth_other _ _ (fun f => e <| Place.finite.inj f.symm)
  · rw [s.depth_nonmem h, neg_zero]
    refine Finset.sum_eq_zero fun q hq => pdepth_other _ _ ?_
    intro f
    exact h ((Place.finite.inj f).symm ▸ hq)

@[simp] lemma pin_infinite (S : Finset Nat.Primes) (i : ℤ) (v : IPlace ℚ) :
    s.pin S i (.infinite v) = 0 := by
  rw [pin, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun _ _ => pdepth_other _ _ ?_
  rintro ⟨⟩

lemma pin_nonpos (S : Finset Nat.Primes) (i : ℤ) :
    s.pin S i ≤ 0 := by
  rintro (p|v)
  · simpa using s.depth_nonneg S i p
  · simp

lemma pin_anti : Antitone s.pin := by
  intro _ _ h i
  rintro (p|v)
  · simpa using s.depth_mono h i p
  · simp

lemma pin_off {S : Finset Nat.Primes} {p : Nat.Primes} (h : p ∉ S) (i : ℤ) :
    s.pin S i (.finite p) = 0 := by
  rw [pin_finite, s.depth_nonmem h, neg_zero]

lemma pin_le_pdepth (S : Finset Nat.Primes) (i : ℤ) (p : Nat.Primes) :
    s.pin S i ≤ pdepth p (s.depth S i p) :=
  pdepth_bound _ _ _ (s.pin_nonpos S i) (s.pin_finite ..).le

lemma pin_tight (S : Finset Nat.Primes) :
    TightPole (↑) (s.pin S) := by
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [show s.pin ∅ = (fun _ => 0) by ext; simp [pin]]
    exact TightPole.const _ _
  | @insert p S h ih =>
    rw [show s.pin (insert p S) = (fun i => pdepth p (s.β p i)) + s.pin S by
      funext i
      simp only [Pi.add_apply, pin, Finset.sum_insert h]]
    exact (tight_pdepth (s.poly p) p).add ih

end Soundings
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
