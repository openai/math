module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Activation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.QueryOperations
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallOscillation
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
Passing tests via shear through a slide; cf. PeriodBounds.CuspComparison.QueryOperations and Pull.
Absolute costs.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Arena CuspComparison Theta
open scoped Alphabet

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
variable (e : Engine)

abbrev Bit := Set.Icc (-1:ℤ) 0

private lemma size_bit (i : Bit) : ‖((i:ℤ):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_le.mpr ⟨i.property.1,i.property.2.trans zero_le_one⟩

def fuzz := 16 + 2 * √(width (Bit × Bit))

open OAI.NumberTheory.Transcendence.Schanuel (shear)

private lemma borrow {X : Type} [AddCommGroup X]
    {a b : e.arena X} (ha : Lower 0 a) (hb : Lower 0 b)
    {z : X → ℂ} {D : ℝ} (q : (glass e).Quiet 1 b z 2 D)
    (v : Bit × Bit → ℂ) (hv : ∀ i, ‖v i‖ ≤ 2)
    (add : ∀ x y, ∃ i, z (x+y) = z x + z y + v i) :
    (glass e).Quiet 1 a z 2 (2 * D + 2 * displacement id a b + fuzz) := by
  intro Q _ w sw hw
  choose f hf using fun xy : X × X => add xy.2 xy.1
  let g : Equiv.Perm (X × X) := shear id
  have d : dist (run g.symm (a ⊠ b)) (a ⊠ b) = displacement id a b := by
    rw [← dist_run g, show run g (run g.symm (a ⊠ b)) = _ from run_inv g.symm (a ⊠ b), dist_comm]
    rfl
  apply ((law e).pull zero_le_one ha hb z z g.symm f v hf zero_le_two zero_le_two hv sw hw).trans
  rw [d]
  unfold fuzz
  linarith only [q Q w sw hw]

variable {B : DigitBand Duo}
  (hB : Straddles B)

abbrev later (B : DigitBand Duo) (j : ℕ) := B.shift (fun _ => j)
abbrev slide (B : DigitBand Duo) (j : ℕ) : Labels B ≃+ Labels (later B j) :=
  B.slide (fun _ => j)

abbrev pod (τ : ℂ) : Labels B → ℂ := ask (pairQ τ)
abbrev sVol (j : ℕ) := (tick (j:ℤ))⁻¹

include hB in
private lemma part_add (i) (x y : Labels B) :
    ∃ r : Bit, part i (x+y) = part i x + part i y + (r : ℤ) := by
  obtain ⟨r,q⟩ := frac_add hB x y
  have t := congrFun q i
  refine ⟨r i,?_⟩
  unfold part
  simp only [Pi.add_apply,fracVec] at t
  exact_mod_cast t

variable {j : ℕ}

include hB in
private lemma sound {a b : e.arena (Labels (later B j))}
    (ha : Lower 0 a) (hb : Lower 0 b) {τ : ℂ} (ht : ‖τ‖ = 1)
    {D : ℝ} (q : (glass e).Quiet 1 b (pod τ ∘ (slide B j).symm) 2 D) :
    (glass e).Quiet 1 a (pod τ ∘ (slide B j).symm) 2
      (2 * D + 2 * displacement id a b + fuzz) := by

  refine borrow e ha hb q (fun i => (i.1:ℤ) + τ * (i.2:ℤ)) (fun i => (norm_add_le ..).trans ?_) ?_
  · rw [norm_mul,ht,one_mul]
    exact (add_le_add (size_bit _) (size_bit _)).trans (by norm_num)
  intro x y
  let t := (slide B j).symm
  obtain ⟨r,g⟩ := part_add hB ((), false) (t x) (t y)
  obtain ⟨s,h⟩ := part_add hB ((), true) (t x) (t y)
  refine ⟨(r,s),?_⟩
  simp only [Function.comp_apply,map_add]
  rw [show pod τ = fun v : Labels B => part ((),false) v + τ * part ((),true) v from rfl]
  simp only
  rw [g,h]
  ring

private def rust (i : Duo) (x : Labels (later B j)) :=
  part i ((slide B j).symm x) - sVol j * part i x

lemma sv_le : sVol j ≤ 1 := by
  have h : (1:ℝ) ≤ Digit.val := by exact_mod_cast Digit.prime.one_lt.le
  rw [sVol,tick_nat]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

lemma sv_pos : 0 < sVol j := inv_pos.mpr (tick_pos _)

private lemma predict (i : Duo) :
    Refines (coarse (B := later B j)) (rust i) := by
  let n := Digit.val ^ j
  have t : tick (j:ℤ) = n := by unfold n; rw [tick_nat,Nat.cast_pow]
  have eq x :
      rust i ((slide B j) x) =
        (sVol j:ℂ) * (coarse ((slide B j) x) i) -
          ↑(coarse ((slide B j) x) i / (n:ℤ)) := by
    have xy : (((slide B j) x) i).xy = tick (j:ℤ) * (x i).xy :=
      DigitBand.slide_xy _ _ _
    have h : (x i).xy = (((slide B j) x) i).xy / n := by
      rw [xy, ← t,mul_div_cancel_left₀ _ (tick_pos _).ne']
    rw [rust,AddEquiv.symm_apply_apply]
    unfold part coarse Labels.xy
    rw [h]
    simp only [Int.fract,Int.floor_div_natCast,sVol,t]
    push_cast
    ring
  intro x y p
  rcases (slide B j).surjective x with ⟨_,rfl⟩
  rcases (slide B j).surjective y with ⟨_,rfl⟩
  rw [eq,eq,p]

private lemma bound_part (i) (x : Labels B) : ‖part i x‖ ≤ 1 := by
  rw [part, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

abbrev zeroStep (e : Engine) (B : DigitBand Duo) := B.step e.arena .unit 0

variable (hL : Straddles (later B j))
include hB hL in
private lemma mute {a : e.arena (Labels (later B j))}
    (ha : Lower 0 a) (i : Duo) :
    (glass e).Quiet 1 a (rust i) 2
      (2 * 8 + 2 * displacement id a (zeroStep e (later B j)) + fuzz) := by
  have gap (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      ‖x - sVol j * y‖ ≤ 2 := by
    apply (norm_sub_le ..).trans
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg sv_pos.le]
    exact (add_le_add hx ((mul_le_of_le_one_left (norm_nonneg _) sv_le).trans hy)).trans
      (by norm_num)
  have q : (glass e).Quiet 1 (zeroStep e (later B j)) (rust i) 2 8 := by
    rw [zeroStep,hL.step]
    intro Q _ w _ hw
    refine ((law e).read_hot zero_le_one _ _ (fun x y h => ?_)).trans ?_
    · funext r
      rw [tone,tone,predict i h]
    · exact (gauge_uniform zero_le_two zero_le_two
        (fun x => gap _ _ (bound_part ..) (bound_part ..)) hw).trans (by norm_num)

  have lo : Lower 0 (zeroStep e (later B j)) := by
    rw [zeroStep,hL.step]; exact lower_reread zero_le_one _
  refine borrow e ha lo q (fun p => (p.1:ℤ) - (sVol j:ℂ) * (p.2:ℤ))
    (fun p => gap _ _ (size_bit _) (size_bit _)) (fun x y => ?_)
  obtain ⟨r,g⟩ := part_add hB i ((slide B j).symm x) ((slide B j).symm y)
  obtain ⟨s,h⟩ := part_add hL i x y
  refine ⟨(r,s),?_⟩
  rw [rust,rust,rust,map_add,g,h]
  ring

include hB hL in
theorem sounding {a p n : e.arena (Labels (later B j))}
    (ha : Lower 0 a) (hp : Lower 0 p) (hn : Lower 0 n) {D : ℝ}
    (qp : (glass e).Quiet 1 p (pod Complex.I ∘ (slide B j).symm) 2 D)
    (qn : (glass e).Quiet 1 n (pod (-Complex.I) ∘ (slide B j).symm) 2 D)
    (i : Duo) :
    (glass e).Quiet 1 a (fun x => sVol j * part i x) 2
      ((2 * D + 2 * displacement id a p + fuzz) +
        (2 * D + 2 * displacement id a n + fuzz) +
        (2 * 8 + 2 * displacement id a (zeroStep e (later B j)) + fuzz)) := by
  have pair :
      ∃ c d : ℂ, ‖c‖ * 2 ≤ 2 ∧ ‖d‖ * 2 ≤ 2 ∧
        ∀ v : Labels B, part i v = c * pod Complex.I v + d * pod (-Complex.I) v := by
    have r τ (v : Labels B) : pod τ v = part ((),false) v + τ * part ((),true) v := rfl
    rcases i with ⟨⟨⟩,_|_⟩
    · exact ⟨1/2,1/2, by norm_num,by norm_num, fun v => by rw [r,r]; ring⟩
    · exact ⟨-Complex.I/2,Complex.I/2, by norm_num, by norm_num,fun v => by
        rw [r,r]
        linear_combination part ((),true) v * Complex.I_sq⟩
  obtain ⟨c,d,hc,hd,cd⟩ := pair

  intro Q _ w sw hw
  have hp' := (sound e hB ha hp (by simp) qp).scale c hc Q w sw hw
  have hn' := (sound e hB ha hn (by simp) qn).scale d hd Q w sw hw
  apply ((law e).sub_tone _ _ (part i ∘ (slide B j).symm) ..).trans
  refine add_le_add ?_ (mute e hB hL ha i Q w sw hw)
  rw [show part i ∘ (slide B j).symm =
      (fun x => c * (pod Complex.I ∘ (slide B j).symm) x) +
      (fun x => d * (pod (-Complex.I) ∘ (slide B j).symm) x) from funext fun x => cd _]
  exact ((law e).toneAdd ..).trans (add_le_add hp' hn')

end OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
