module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Active.Pair
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallOscillation
import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Cylinder
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
A small fractional-part test makes a deeper block hot.
Cylinder estimate adapted from PeriodBounds.CuspComparison.SubharmonicEstimate. Also cf. PeriodBounds.CuspComparison.DigitPhases, Pull.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel hiding Alphabet StateSpace
open Circuit Arena CuspComparison Theta
open scoped Alphabet

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

variable (e : Engine)
  {M N : ℕ} [NeZero M] [NeZero N] [Alphabet (ZMod M)] [Alphabet (ZMod N)]
  {Y : Type} [Alphabet Y]

omit [Alphabet (ZMod M)] in
private lemma carry_digit (a b : ZMod M) :
    ∃ i : Bool, digit (a+b) = digit a + digit b - (if i then (1:ℂ) else 0) := by
  unfold digit
  rw [ZMod.val_add]
  by_cases h : a.val+b.val < M
  · rw [Nat.mod_eq_of_lt h]
    exact ⟨false,by simp; ring⟩
  have h' : M ≤ a.val+b.val := le_of_not_gt h
  rw [Nat.mod_eq_sub_mod h',Nat.mod_eq_of_lt (by have := a.val_lt; have := b.val_lt; omega)]
  refine ⟨true,?_⟩
  simp only [↓reduceIte, Nat.cast_sub h', Nat.cast_add]
  have : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp

private lemma carry_quiet {b : e.arena Y} (hb : Lower 0 b) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (j : Y → ZMod M) {D : ℝ}
    (h : (glass e).Quiet 1 b (fun y => s * digit (j y)) 2 D) :
    (glass e).Quiet 1 ((e.arena.anchor (ZMod M) 0) ⊠ b)
      (fun v => s * (digit (v.1 + j v.2) - digit v.1)) 2 (D+10) := by
  intro Q _ w sw hw
  choose f eq using fun v : ZMod M × Y => carry_digit v.1 (j v.2)
  let r := fun v => -(s:ℂ) * (if f v then (1:ℂ) else 0)

  have rn v : ‖r v‖ ≤ 1 := by unfold r; split <;> simp [abs_of_pos hs,hs']
  rw [show (fun v : ZMod M × Y => s * (digit (v.1 + j v.2) - digit v.1)) =
      (fun v => s * digit (j v.2)) + r by funext v; simp only [eq v,Pi.add_apply,r]; ring]
  refine ((law e).toneAdd ..).trans (add_le_add ?_ ?_)
  · exact ((law e).toneRight 1 (e.arena.anchor (ZMod M) 0) b (fun y => s * digit (j y)) w).trans_le (h _ _ sw hw)
  · refine ((law e).toneShift zero_le_one (Lower.pack (lower_anchor e.arena 0) hb) zero_le_two
      zero_le_one sw hw rn f (by intro a b g; simp [r,g])).trans ?_
    have m : √(OAI.NumberTheory.Transcendence.PeriodBounds.shannon f) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨zero_le_one,(shannon_le_target f).trans ?_⟩
      simpa [OAI.NumberTheory.Transcendence.PeriodBounds.width, Nat.card_eq_fintype_card, show (2:ℝ)-1=1 by norm_num] using
        Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith

omit [Alphabet (ZMod M)] [Alphabet (ZMod N)] in
private lemma endpoint (k : ℝ) (hk : 0 < k) (dv : N ∣ M)
    (a : ZMod M) (j : ZMod M) (v : ZMod N)
    (eq : ZMod.castHom dv (ZMod N) j = v) (q : ZMod N × ZMod N) :
    let c : ℝ := M * (N:ℝ) / k
    let τ : ℂ := (2 * Real.pi / N) * Complex.I
    Complex.exp (k * (c * τ * (digit (a+j) - digit a) * wave N 1 q)) =
      Complex.exp (k * (digit v * whistle k N q)) := by
  have d : (N:ℤ) ∣ (((a+j).val:ℤ) - a.val) - v.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have n (x : ZMod M) : (x.val:ZMod N) = ZMod.castHom dv (ZMod N) x := by
      rw [← map_natCast (ZMod.castHom dv (ZMod N)) x.val,ZMod.natCast_zmod_val]
    push_cast
    rw [n,n,map_add,eq,ZMod.natCast_zmod_val]
    ring
  obtain ⟨z,hz⟩ := d
  have h : ((a+j).val:ℂ) = a.val + (v.val + N * (z:ℂ)) := by
    exact_mod_cast show (((a+j).val):ℤ) = a.val + (v.val + N*z) by linarith only [hz]
  have : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'

  simp only [Complex.exp_eq_exp_iff_exists_int,whistle,wave,digit,spike,h]
  refine ⟨z * (q.1.val - (q.2.val:ℤ)),?_⟩
  push_cast
  field_simp
  ring

/-- The deeper modulus must be hot provided `M*N*(3-log s)` is not much
bigger than k. -/
theorem echo (dv : N ∣ M) (hk' : M * (N:ℝ) ≤ e.k)
    {b : e.arena Y} (hb : Lower 0 b) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (j : Y → ZMod M) (v : Y → ZMod N)
    (eq : ∀ y, ZMod.castHom dv (ZMod N) (j y) = v y) {D : ℝ}
    (h : (glass e).Quiet 1 b (fun y => s * digit (j y)) 2 D) :
    defect v b (e.arena.anchor (ZMod N) 1) ≤ √(Real.log N) *
      (2 * (D+10 + 64 * (M * (N:ℝ) / e.k) * (3 - Real.log s))) := by
  let c : ℝ := M * (N:ℝ) / e.k
  have hk : 0 < e.k := zero_lt_one.trans_le e.fuel.k_one
  have hc : 0 < c := by unfold c; have := NeZero.pos M; have := NeZero.pos N; positivity
  have c1 : c ≤ 1 := (div_le_one hk).mpr hk'
  let p (z : ℂ) (v : ZMod M × Y) := c * z * (digit (v.1 + j v.2) - digit v.1)
  let a := e.arena.anchor (ZMod M) 0
  let f := fun z => (glass e).fee 1 (a ⊠ b) (tone (p z) (wave N 1))
  have ps : OAI.Analysis.Harmonic.Subharmonic f Set.univ := by
    let g : ZMod M ◇ Y ⇝ ZMod M ◇ Y := swapG ⨟ shear (-j) ⨟ swapG

    have fix : run g (a ⊠ b) = a ⊠ b := by
      unfold g
      rw [run_seq,run_seq,run_swap,fix_shear (-j) hb (upper_anchor e.arena 0),run_swap]
    have g1 v : (g v).1 = v.1 + j v.2 := sub_neg_eq_add ..
    unfold f p
    simpa only [g1,mul_sub] using! paired_psh e zero_le_one b g fix
      (even_wave N 1) (fun z x => c * z * digit x) (by intros; fun_prop)
  let τ : ℂ := (2 * Real.pi / N) * Complex.I
  have endpt : (glass e).fee 1 b (tone (digit ∘ v) (whistle e.k N)) = f τ := by
    rw [← (law e).toneRight 1 a b]
    symm
    apply (law e).periodic
    intro v q
    exact endpoint e.k hk dv _ _ _ (eq v.2) q
  apply ((law e).test_defect hk zero_le_one hb v).trans
  rw [endpt]
  gcongr
  refine (DigitPhase.corona ps ?_ (b := 16 * c) (by positivity) ?_ (D := D+10) (half_pos hs)
    (by gcongr) ?_ τ (by simp [τ])).trans ?_
  · intro z w per
    apply (law e).periodic
    intro x q
    rw [Complex.exp_eq_exp_iff_exists_int] at per ⊢
    obtain ⟨i,rfl⟩ := per
    refine ⟨i * ((x.1 + j x.2).val - (x.1.val:ℤ)) * (q.1.val - (q.2.val:ℤ)), ?_⟩

    have : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have : (e.k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [tone, p, wave, digit, c]
    push_cast
    field_simp
  · refine ⟨2 * dist (a ⊠ b) (e.arena.anchor _ 1),
      fun z => ((law e).lip _ _ (e.arena.anchor _ 1) _).trans ?_⟩
    rw [add_comm]
    refine add_le_add le_rfl ?_
    rw [show 16 * c * ‖z‖ = 4 * (((c * ‖z‖) * 2) * 2) by ring]
    apply (law e).lower (lower_anchor e.arena 1) (by positivity) (even_wave N 1)
    intro x q
    rw [tone, norm_mul]
    refine mul_le_mul ?_ (by simpa using norm_wave 1 q) (norm_nonneg _) (by positivity)
    simp only [p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    gcongr
    exact (norm_sub_le ..).trans ((add_le_add (norm_digit _) (norm_digit _)).trans (by norm_num))
  · intro z hz
    have E : tone (p z) (wave N 1) = tone (fun x => s * (digit (x.1 + j x.2) - digit x.1)) (wave N (c*z/s)) := by
      have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      ext x q
      simp only [tone, wave, p]
      field_simp
    unfold f
    rw [E]
    apply carry_quiet e hb hs hs' j h _ _ (even_wave ..)
    intro q
    refine (norm_wave _ q).trans (mul_le_of_le_one_right (by norm_num) ?_)
    rw [norm_div, norm_mul]
    simp only [Complex.norm_real, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hs.le]
    exact (div_le_one hs).mpr ((mul_le_of_le_one_left (norm_nonneg z) c1).trans (by linarith))
  · rw [Real.log_div hs.ne' (by norm_num), ← mul_assoc 4 16, show (4:ℝ)*16 = 64 by norm_num]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
      (mul_nonneg (by norm_num) hc.le))

end OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
