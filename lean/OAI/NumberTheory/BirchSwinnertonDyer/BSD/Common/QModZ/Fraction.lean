module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The embedding of Qp/Zp in Q/Z
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ
open Filter Topology

section finite
variable (n : ℕ) [NeZero n]

/-- Send 1 to 1/n. -/
def ofZMod : ZMod n →+ QModZ :=
  ZMod.lift n ⟨(zmultiplesHom QModZ (generator n)), by
    change (n : ℤ) • generator n = 0
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, order_generator]⟩

lemma ofZMod_intCast_smul (i : ℤ) :
    ofZMod n i = i • generator n := by
  simp [ofZMod]

lemma ofZMod_intCast (i : ℤ) : ofZMod n i = (↑(i / n : ℚ) : QModZ) := by
  rw [ofZMod_intCast_smul, generator, ← AddCircle.coe_zsmul,
    zsmul_eq_mul, mul_one_div]

lemma ofZMod_natCast (i : ℕ) : ofZMod n i = (↑(i / n : ℚ) : QModZ) := by
  simpa using ofZMod_intCast n i

lemma ofZMod_val (x : ZMod n) : ofZMod n x = (↑(x.val / n : ℚ) : QModZ) := by
  rw [← ofZMod_natCast, ZMod.natCast_zmod_val]

lemma ofZMod_injective : Function.Injective (ofZMod n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [ofZMod_intCast_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero,
    order_generator, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact id

lemma ofZMod_range : (ofZMod n).range = torsion n := by
  rw [torsion_eq]
  ext
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨i,(ofZMod_intCast_smul ..).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,ofZMod_intCast_smul ..⟩

lemma ofZMod_cast (m : ℕ) [NeZero m] (k : ℕ) (h : m = n * k) (x : ZMod m) :
    ofZMod n (ZMod.castHom (show n ∣ m from ⟨_,h⟩) _ x) =
      k • ofZMod m x := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ofZMod_intCast, ofZMod_intCast, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  rw [mul_div_assoc', div_eq_div_iff (NeZero.ne _) (NeZero.ne _), h, Nat.cast_mul]
  ring

end finite

variable {p : ℕ} [Fact p.Prime]

/-- Send x to x/pⁿ mod 1. -/
def padicStep (n : ℕ) : ℤ_[p] →+ QModZ :=
  (ofZMod _).comp (PadicInt.toZModPow n).toAddMonoidHom

lemma padicStep_apply (n : ℕ) (x : ℤ_[p]) :
    padicStep n x = ofZMod _ (PadicInt.toZModPow n x) := by rfl

lemma padicStep_succ (n : ℕ) (x : ℤ_[p]) :
    p • padicStep (n+1) x = padicStep n x := by
  rw [padicStep_apply, padicStep_apply, ← ofZMod_cast _ _ _ (pow_succ _ _),
    ZMod.castHom_apply, PadicInt.cast_toZModPow n (n+1) (Nat.le_succ _)]

lemma padicStep_eq_iff (n : ℕ) (x y : ℤ_[p]) :
    padicStep n x = padicStep n y ↔ PadicInt.toZModPow n x = PadicInt.toZModPow n y :=
  (ofZMod_injective _).eq_iff

lemma padicStep_ext (x y : ℤ_[p]) (h : ∀ n, padicStep n x = padicStep n y) : x = y :=
  PadicInt.ext_of_toZModPow.mp fun n => (padicStep_eq_iff ..).mp (h n)

lemma padicStep_eq_zero (n : ℕ) (x : ℤ_[p]) :
    padicStep n x = 0 ↔ ‖x‖ ≤ ‖(p : ℚ_[p]) ^ n‖ := by
  rw [padicStep_apply, map_eq_zero_iff _ (ofZMod_injective _),
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    zpow_neg, zpow_natCast, norm_pow, Padic.norm_p, inv_pow]

lemma padicStep_range (n : ℕ) : (padicStep (p := p) n).range = torsion (p ^ n) := by
  rw [← ofZMod_range]
  ext
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(padicStep_apply ..).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val, by rw [padicStep_apply, map_natCast, ZMod.natCast_zmod_val]⟩

lemma padicStep_lc (n : ℕ) : IsLocallyConstant (padicStep (p := p) n) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Metric.ball x ‖(p : ℚ_[p]) ^ n‖, Metric.isOpen_ball, Metric.mem_ball_self ?_, ?_⟩
  · exact norm_pos_iff.mpr (pow_ne_zero _ (NeZero.ne _))
  · intro y hy
    rw [← sub_eq_zero, ← map_sub, padicStep_eq_zero, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hy).le

lemma exists_padicStep (q : ℕ → QModZ) (q₀ : q 0 = 0)
    (step : ∀ n, p • q (n+1) = q n) :
    ∃ x : ℤ_[p], ∀ n, padicStep n x = q n := by
  have cl (n : ℕ) : IsClosed {x : ℤ_[p] | padicStep n x = q n} :=
    (padicStep_lc _).isClosed_fiber _
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => {x : ℤ_[p] | padicStep n x = q n}) (by
      rintro n x (h : padicStep (n+1) x = q (n+1))
      show padicStep n x = q n
      rw [← padicStep_succ, h, step]) (by
      intro n
      show q n ∈ (padicStep (p := p) n).range
      rw [padicStep_range, mem_torsion]
      induction n with
      | zero => rw [q₀, smul_zero]
      | succ n ih => rw [pow_succ, mul_smul, step, ih]) (cl _).isCompact cl
  exact ⟨x,Set.mem_iInter.mp hx⟩

private def Shows (n : ℕ) (x : ℚ_[p]) (q : QModZ) : Prop :=
  ∃ z : ℤ_[p], (z : ℚ_[p]) = x * p^n ∧ padicStep n z = q

private lemma Shows.up {n m : ℕ} {x : ℚ_[p]} {q : QModZ} (h : Shows n x q)
    (nm : n ≤ m) : Shows m x q := by
  induction m, nm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    refine ⟨p • z, ?_, by rw [map_nsmul, padicStep_succ]⟩
    rw [nsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast, hz, pow_succ]
    ring

private lemma Shows.agree {n m : ℕ} {x : ℚ_[p]} {a b : QModZ}
    (h : Shows n x a) (k : Shows m x b) : a = b := by
  obtain ⟨z,hz,rfl⟩ := h.up (le_max_left _ m)
  obtain ⟨w,hw,rfl⟩ := k.up (le_max_right n _)
  rw [PadicInt.ext (hz.trans hw.symm)]

private lemma shows_exists (x : ℚ_[p]) : ∃ q, ∃ n, Shows n x q := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one).const_mul ‖x‖).eventually
    (ge_mem_nhds (show ‖x‖ * 0 < 1 by simp)) |>.exists
  have h : ‖x*p^n‖ ≤ 1 := by rw [norm_mul, norm_pow]; exact hn
  exact ⟨_, n, ⟨_,h⟩,rfl,rfl⟩

/-- Canonical fractional part map to Q/Z with kernel Zp. -/
def ofPadic : ℚ_[p] →+ QModZ where
  toFun x := (shows_exists x).choose
  map_zero' := by
    obtain ⟨n,h⟩ := (shows_exists (0 : ℚ_[p])).choose_spec
    exact h.agree (m := 0) ⟨0, by simp, map_zero _⟩
  map_add' x y := by
    obtain ⟨n,hn⟩ := (shows_exists x).choose_spec
    obtain ⟨m,hm⟩ := (shows_exists y).choose_spec
    obtain ⟨z,hz,kz⟩ := hn.up (le_max_left _ m)
    obtain ⟨w,hw,kw⟩ := hm.up (le_max_right n _)
    obtain ⟨_,h⟩ := (shows_exists (x+y)).choose_spec
    exact h.agree (m := max n m) ⟨z+w, by rw [PadicInt.coe_add, hz, hw, add_mul],
      by rw [map_add, kz, kw]⟩

lemma ofPadic_step (n : ℕ) (z : ℤ_[p]) :
    ofPadic ((z : ℚ_[p]) / (p : ℚ_[p])^n) = padicStep n z := by
  obtain ⟨_,h⟩ := (shows_exists ((z : ℚ_[p]) / (p : ℚ_[p])^n)).choose_spec
  exact h.agree (m := n) ⟨z,(div_mul_cancel₀ _ (pow_ne_zero _ (NeZero.ne _))).symm,rfl⟩

lemma ofPadic_int_div (i : ℤ) (n : ℕ) :
    ofPadic (i / p^n : ℚ_[p]) = (↑(i / p^n : ℚ) : QModZ) := by
  rw [← PadicInt.coe_intCast, ofPadic_step, padicStep_apply,
    map_intCast, ofZMod_intCast, Nat.cast_pow]

lemma ofPadic_eq_zero (x : ℚ_[p]) :
    ofPadic x = 0 ↔ ‖x‖ ≤ 1 := by
  obtain ⟨n,z,h,k⟩ := (shows_exists x).choose_spec
  change _ = ofPadic x at k
  have : ‖z‖ = ‖x‖ * ‖(p : ℚ_[p])^n‖ := by
    change ‖(z : ℚ_[p])‖ = _
    rw [h, norm_mul]
  rw [← k, padicStep_eq_zero, this, mul_le_iff_le_one_left]
  exact norm_pos_iff.mpr (pow_ne_zero _ (NeZero.ne _))

lemma ofPadic_eq_iff (x y : ℚ_[p]) :
    ofPadic x = ofPadic y ↔ ‖x-y‖ ≤ 1 := by
  rw [← ofPadic_eq_zero, map_sub, sub_eq_zero]

lemma ofPadic_lc : IsLocallyConstant (ofPadic (p := p)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  exact ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
    fun y hy => (ofPadic_eq_iff ..).mpr (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ
