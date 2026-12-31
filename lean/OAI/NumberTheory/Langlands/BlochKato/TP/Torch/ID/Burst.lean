module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Hot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ink
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox

/-!
# Preparing deep jets

A ray via Dirichlet ink, shifted by a fixed large integer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open _root_.NumberField Real Filter
open scoped Topology

variable {F : GField}

lemma burst [InkAPI] (v : InfinitePlace F) (u : FinPlace F) {H : ℝ} (hH : 0 < H)
    (η : ℕ → ℝ) (he : Tendsto η atTop (𝓝 0)) (pos : ∀ᶠ n in atTop, 0 < η n) :
    ∃ (D : ℕ → F) (c : ℝ), Jets v H η D ∧ 0 < c ∧
      ∀ᶠ n in atTop, η n * log (u.toPlace.abv (D n)) ≤ -c := by
  classical
  let a := H * (Place.infinite v).weight / u.toPlace.weight
  have ha : 0 < a := div_pos (mul_pos hH (Place.weight_pos _)) (Place.weight_pos _)
  let p := H • Pin.stud F (.infinite v) - a • Pin.stud F u.toPlace
  have hw : Pin.width p = 0 := by
    simp [p,Pin.width_stud,a, div_mul_cancel₀ _ (Place.weight_pos _).ne']
  obtain ⟨C,_,ink⟩ := ink_ray F (((Pin.through_stud _ _).smul _).sub
    ((Pin.through_stud _ _).smul _)) hw
  choose x hx using fun n => ink (η n)⁻¹
  have nz n : x n ≠ 0 := fun h => (hx n).ne (by rw [h,map_zero])
  let pt := Pin.over F
  have place z : (pt z).place F = z := Pin.place_over ..
  obtain ⟨M,big⟩ := exists_nat_gt (exp (100+C))
  have mpos := (exp_pos _).trans big
  have mne : (M : F) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mp mpos).ne'
  let D (n : ℕ) := (M : F)*x n
  have reading (z : Place F) n :
      |log (z.abv (D n)) - log (z.abv M) - (η n)⁻¹ * p (pt z)| ≤ C*speck (pt z) := by
    rw [show D n = _ from rfl,map_mul, log_mul
      ((z.abv.pos_iff.mpr mne).ne') ((z.abv.pos_iff.mpr (nz n)).ne'), add_sub_cancel_left]
    have h := (hx n).error (pt z)
    rw [←(pt z).abv_place,place] at h
    exact h
  have lim (z : Place F) : Tendsto (fun n => η n * log (z.abv (D n))) atTop (𝓝 (p (pt z))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have b := he.mul_const (C*speck (pt z) + |log (z.abv M)|)
    rw [zero_mul] at b
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ b
    filter_upwards [pos] with n hn
    rw [Real.norm_eq_abs,← mul_inv_cancel_left₀ hn.ne' (p (pt z)),← mul_sub,
      abs_mul,abs_of_pos hn]
    apply mul_le_mul_of_nonneg_left _ hn.le
    have h := reading z n
    rw [abs_le] at h ⊢
    constructor <;> linarith [le_abs_self (log (z.abv M)),neg_le_abs (log (z.abv M))]
  have arch (z : InfinitePlace F) : p (pt (.infinite z)) = if z = v then H else 0 := by
    simp [p,Pin.stud_apply,place,FinPlace.toPlace]
  have fin (z : FinPlace F) : p (pt (.finite z)) = if z = u then -a else 0 := by
    simp [p,Pin.stud_apply,place,FinPlace.toPlace]
    split <;> simp
  refine ⟨D,a/2,⟨?_,?_,?_,?_⟩,half_pos ha,?_⟩
  · filter_upwards [pos] with n hn
    refine ⟨mul_ne_zero mne (nz _), IsIntegral.mul ?_ ?_⟩
    · exact isIntegral_natCast _
    obtain ⟨y,e⟩ := FinPlace.integral_of_forall (x n) (by
      intro z
      let t := pt (.finite z)
      have hz : t.rational ≠ noon := by
        rw [← t.rational_place F,place,Place.restrict_finite]; simp [noon]
      have small := (hx n).small t hz (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn).le
        (show p t ≤ 0 by rw [fin]; split <;> linarith))
      rw [← t.abv_place,place] at small
      exact small)
    rw [←e]; exact y.property
  · have h := lim (.infinite v); rw [arch,ite_eq_left rfl] at h; exact h
  · intro z ne; have h := lim (.infinite z); rw [arch,ite_eq_right ne] at h; exact h
  · filter_upwards [pos] with n hn z
    have h := reading (.infinite z) n
    have hz : (pt (.infinite z)).rational = noon := by
      rw [← PinPoint.rational_place _ F,place,Place.restrict_infinite]
      exact congrArg Place.infinite (Subsingleton.elim ..)
    have nn : 0 ≤ p (pt (.infinite z)) := by rw [arch]; split <;> linarith
    rw [speck_arch hz,Place.abv_infinite,Place.abv_infinite,InfinitePlace.map_natCast,abs_le] at h
    linarith [mul_nonneg (inv_pos.mpr hn).le nn,(Real.lt_log_iff_exp_lt mpos).mpr big]
  · have h := lim (.finite u)
    rw [fin,ite_eq_left rfl] at h
    exact h.eventually (ge_mem_nhds (by linarith))

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
