module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Cash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Bridge


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

attribute [-simp] End.one_def End.mul_def

namespace BSD.P3.Invisible

open Vol SharedCat
open Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {T : Probe} [T.Saturated] {W : Lat T}

structure Chase (L : Subring W.A) (c : ℝ) where
  limit : W.A
  stage : ℕ → W.A
  bill : Bill limit c (fun _ => 0)
  mem (j) : stage j ∈ L
  change (j) : Change L (stage j)
  conv : Lat.Converges (fun j => run (stage j)) (run limit)

namespace Chase

variable {L : Subring W.A} {c : ℝ} (t : Chase L c)

theorem support : t.limit ∈ edge L := ⟨_,t.mem,t.conv⟩

theorem not_iso (hc : 0 < c) : ¬ IsIso (run t.limit) := by
  rw [Lat.isIso_iff_isIso_toQ, ← Lat.homQ_form (run t.limit) (integral_run _)]
  exact t.bill.not_rationalIso (fun _ => rfl) hc.ne'

lemma unity (j) : IsUnit (W.toΛ (t.stage j)) := (t.change j).unitΛ (t.mem j)

instance (j) : IsIso (run (t.stage j)) := (t.change j).iso (t.mem j)

def reverse (j : ℕ) : W ⟶ W := inv (run (t.stage j))

theorem cauchy :
    Tendsto (fun p : ℕ × ℕ => (t.reverse p.1 - t.reverse p.2).rank) (atTop ×ˢ atTop) (𝓝 0) := by
  have k := (t.conv.rank.comp tendsto_fst).add (t.conv.rank.comp tendsto_snd)
  rw [add_zero] at k
  refine squeeze_zero (fun _ => Lat.Hom.rank_nonneg _) ?_ k
  · intro p
    have e : t.reverse p.1 - t.reverse p.2 =
        t.reverse p.1 ≫ (run (t.stage p.2) - run (t.stage p.1)) ≫ t.reverse p.2 := by
      simp [reverse]
    rw [e]
    refine (Lat.rank_comp_le_right ..).trans ((Lat.rank_comp_le_left ..).trans ?_)
    exact (Lat.rank_sub_comm ..).le.trans ((Lat.rank_triangle _ (run t.limit) _).trans
      (add_le_add le_rfl (Lat.rank_sub_comm ..).le))

theorem not_tendsto (hc : 0 < c) (y : W ⟶ W) :
    ¬ Tendsto (fun j => (t.reverse j - y).rank) atTop (𝓝 0) := by
  intro h
  refine t.not_iso hc ⟨y, ?_, ?_⟩
  · refine Lat.unique_of_rank ?_ (Lat.Converges.const (𝟙 _)).rank
    have k := (t.conv.rank.add h)
    rw [add_zero] at k
    refine squeeze_zero (fun _ => Lat.Hom.rank_nonneg _) (fun j => ?_) k
    simpa [reverse] using Lat.rank_sub_comp (run (t.stage j)) _ (t.reverse j) y
  · refine Lat.unique_of_rank ?_ (Lat.Converges.const (𝟙 _)).rank
    have k := h.add t.conv.rank
    rw [add_zero] at k
    refine squeeze_zero (fun _ => Lat.Hom.rank_nonneg _) (fun j => ?_) k
    simpa [reverse] using Lat.rank_sub_comp (t.reverse j) y (run (t.stage j)) _

def zero (L : Subring W.A) : Chase L 0 where
  limit := 1
  stage _ := 1
  mem _ := L.one_mem
  change _ := .one _
  conv := .const _
  bill := by
    constructor
    · simp [arrow]; infer_instance
    · apply Profile.of_isZero
      simp [arrow]
      exact isZero_cokernel_of_epi _

end Chase

structure Spill (L : Subring W.A) (a : ℕ) (ρ : ℝ) extends Chase L (ρ * Real.log a) where
  ha : 2 ≤ a
  positive : 0 < ρ
  close : (run limit - 𝟙 W).rank ≤ ρ
  coupon (j) : ∃ Z : Lat T, Z.dim = ρ / 2 ^ j ∧
    Nonempty (cokernel (arrow (stage j)) ≅ modN (a ^ (2 ^ j)) Z.form)
  healthy : Weight (fun j : ℕ => j) (fun _ => 0) (fun j => (toChase.reverse j).arch)

namespace Spill

variable {L : Subring W.A} {a : ℕ} {ρ : ℝ} (s : Spill L a ρ)

include s in
lemma apos : 0 < a := lt_of_lt_of_le (by norm_num) s.ha

include s in
lemma rate : 0 < ρ * Real.log a :=
  mul_pos s.positive (Real.log_pos (by exact_mod_cast show 1 < a from s.ha))

theorem stage_bill (j) : Bill (s.stage j) (ρ * Real.log a) (fun p => ρ * tax a p) := by
  obtain ⟨Z,hz,⟨e⟩⟩ := s.coupon j
  refine ⟨(s.change j).mono, ?_⟩
  have h := (profile_scalar Z (pow_pos s.apos _)).iso e.symm
  rw [hz, Nat.cast_pow, Real.log_pow] at h
  convert h using 1
  · push_cast; field_simp
  · funext p; simp [tax]; field_simp

theorem payment (j m : ℕ) :
    (m • s.reverse j).denom.toReal =
      ρ * Real.log a - ρ / 2 ^ j * Real.log (m.gcd (a ^ (2 ^ j))) := by
  obtain ⟨Z,hz,⟨e⟩⟩ := s.coupon j
  rw [Chase.reverse, cash_amount (pow_pos s.apos _) _ Z e, hz, Nat.cast_pow, Real.log_pow]
  push_cast
  field_simp

theorem persists (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (hp : Poly (fun j : ℕ => j) (fun j => Real.log (m j))) :
    Tendsto (fun j => (m j • s.reverse j).denom.toReal) atTop (𝓝 (ρ * Real.log a)) := by
  let g (j : ℕ) := Real.log ((m j).gcd (a ^ (2 ^ j)))
  have h : Poly (fun j : ℕ => j) g := by
    refine hp.of_le' (fun j => ?_)
    have h₁ : (1:ℝ) ≤ (m j).gcd (a ^ (2 ^ j)) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left _ (hm j)
    rw [abs_of_nonneg (Real.log_nonneg h₁)]
    exact Real.log_le_log (by linarith)
      (by exact_mod_cast Nat.le_of_dvd (hm j) (Nat.gcd_dvd_left ..))
  have k := h.tendsto_mul_exp tendsto_natCast_atTop_atTop
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
  simp_rw [neg_mul, mul_comm (Real.log 2), Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at k
  have l := (k.const_mul ρ).const_sub (ρ * Real.log a)
  rw [mul_zero, sub_zero] at l
  refine l.congr fun j => ?_
  rw [s.payment]; unfold g; ring

theorem not_healthy : ¬ Lat.DenomTame (fun j : ℕ => j) s.toChase.reverse := by
  rintro ⟨P,h⟩
  choose m hm hb hd using fun j : ℕ => h (j+1) (by simp)
  have p : Poly (fun j : ℕ => j) (fun j => Real.log (m j)) := by
    refine ⟨P.comp (Growth.id + Growth.const 1), fun j => ?_⟩
    have mj : (1:ℝ) ≤ m j := by exact_mod_cast hm j
    rw [abs_of_nonneg (Real.log_nonneg mj)]
    simpa using (Real.log_le_log (by linarith) (hb j))
  have q : Tendsto (fun j : ℕ => Real.exp (-(j+1:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine s.rate.not_ge (le_of_tendsto_of_tendsto' (s.persists _ hm p) q (fun j => ?_))
  simpa [Lat.err, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono (Lat.err_lt_top _).ne (hd j j (by simp))

end Spill

namespace Wheel

variable (s : Wheel W)

/-- Explicit stage inverse, used for archimedean bound. -/
def factor (a : ℕ) {j} (i k : Cog j) : ℚ :=
  if i ≤ k then (a : ℚ)⁻¹ ^ (k.val+1-i.val) else 0

def loan (a j : ℕ) : W ⟶ W :=
  ∑ i, ∑ k, factor a i k • run (s.e j k i)

lemma loan_ι (a j i) :
    (s.p j).ι i ≫ s.loan a j = ∑ k, factor a i k • (s.p j).ι k := by
  simp only [loan, Preadditive.comp_sum]
  rw [Finset.sum_eq_single i]
  · simp [s.run_e]
  · intro k _ h
    simp [s.run_e, Parts.ι_π_ne_assoc _ (Ne.symm h)]
  · simp

lemma factor_step {a : ℕ} (ha : 0 < a) {j} (i k : Cog j) :
    (a : ℚ) * factor a i k =
      (if k = i then 1 else 0) +
        if h : i.val + 1 < 2 ^ j then factor a ⟨_,h⟩ k else 0 := by
  have h : (a : ℚ) ≠ 0 := by positivity
  rcases lt_trichotomy i k with e|rfl|e
  · have : i.val < k.val := e
    rw [_root_.ite_eq_right e.ne', _root_.dite_eq_left (by omega), zero_add, factor, factor,
      _root_.ite_eq_left e.le, _root_.ite_eq_left (by exact e)]
    dsimp
    rw [show k.val + 1 - i.val = (k.val + 1 - (i.val + 1)) + 1 by omega,
      pow_succ', ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  · simp [factor, Fin.le_def, h]
  · rw [factor, _root_.ite_eq_right e.not_ge, _root_.ite_eq_right e.ne, zero_add, mul_zero]
    split
    · rw [factor, _root_.ite_eq_right (by have : k.val < i.val := e; simp only [Fin.le_def]; omega)]
    · rfl

lemma loan_step {a : ℕ} (ha : 0 < a) (j) :
    run ((a : W.A) - s.shift 1 j) ≫ s.loan a j = 𝟙 _ := by
  apply (s.p j).ι_ext
  intro i
  rw [run_sub, show run (a : W.A) = a • 𝟙 _ by simp [run],
    Preadditive.sub_comp, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_sub,
    Preadditive.comp_nsmul, ← Category.assoc, Category.comp_id, loan_ι,
    ← Nat.cast_smul_eq_nsmul ℚ, Finset.smul_sum]
  simp_rw [smul_smul, factor_step ha, add_smul, Finset.sum_add_distrib]
  by_cases hi : i.val + 1 < 2 ^ j
  · rw [s.ι_nudge i ⟨_,hi⟩ (by simp), loan_ι]
    simp [hi, ite_smul]
  · have k : (s.p j).ι i ≫ run (s.shift 1 j) = 0 := by
      rw [ι_shift]
      exact Finset.sum_eq_zero fun k _ => _root_.ite_eq_right (by omega)
    rw [k, zero_comp, sub_zero]
    simp [hi, ite_smul]

lemma loan_weight {a : ℕ} (ha : 0 < a) :
    Weight (fun j : ℕ => j) (fun _ => 0) (fun j => (s.loan a j).arch) := by
  simp_rw [loan, Lat.sum_arch, Lat.smul_arch, ← Rat.cast_smul_eq_qsmul ℝ]
  refine .sum cog_small (.sum (cog_small.comp Sigma.fst) ?_)
  let I := Σ p : Σ j, Cog j, Cog p.1
  have w := s.grip.weight.reindex (fun t : I => ⟨t.1.1,t.2,t.1.2⟩)
  have k (t : I) : ‖(factor a t.1.2 t.2 : ℝ)‖ ≤ Real.exp 0 := by
    rw [factor]
    split
    · simp
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ a from ha)))
    · simp
  simpa only [zero_add, s.run_e] using w.smul k

end Wheel

lemma Inset.fill_right {X : Lat T} (s : Inset X W) {x : X.A} {y : X ⟶ X}
    (h : run x ≫ y = 𝟙 _) :
    run (s.fill x) ≫ (𝟙 _ + s.p ≫ (y - 𝟙 _) ≫ s.i) = 𝟙 _ := by
  rw [s.run_fill]
  simp
  rw [← Category.assoc _ y, h, Category.id_comp]
  abel

open P2
namespace MonoBox

variable {R : Realization} {D : R.Rect} (b : MonoBox R D)

theorem spill (a : ℕ) (ha : 2 ≤ a) {ρ : ℝ} (hr : (R.V D).dim = ρ)
    (hb : Bill ((a : (R.V D).A) - b.wheel.turn.val)
      (ρ * Real.log a) (fun _ => 0)) :
    Nonempty (Spill (hatch R .base {b.i}) a ρ) := by
  have hp : 0 < ρ := by rw [← hr, b.dim]; exact div_pos b.pos (Box.ref_pos R.ref)
  let s := b.inset
  let t := b.wheel
  let x := (a : (R.V D).A) - t.turn
  let y (j) := (a : (R.V D).A) - t.shift 1 j
  have ap : 0 < a := by omega
  let z : Chase (hatch R .base {b.i}) (ρ * Real.log a) := {
    limit := s.fill x
    stage j := s.fill (y j)
    bill := s.bill hb
    mem j := add_mem (one_mem _) (b.onTrack.put_hatch _
      (sub_mem (sub_mem (natCast_mem _ a) (t.shift_mem b.hatch_e 1 j)) (one_mem _)))
    change j := s.change b.onTrack.put_hatch
      (Change.nil (t.shift_mem b.hatch_e 1 j) (t.nilpotent _) ap)
    conv := s.converges (by simpa [x,y] using (Lat.Converges.const (run (a : (R.V D).A))).sub t.pos)
  }
  refine ⟨⟨z,ha,hp,(s.span x).trans_eq hr,fun j => ?_,?_⟩⟩
  · refine ⟨_, (t.dim j).trans (by rw [hr]), ⟨(s.cokernel_fill _).some.symm ≪≫
      (t.cash a j).some⟩⟩
  have e (j) : z.reverse j =
      𝟙 _ + s.p ≫ (t.loan a j - 𝟙 _) ≫ s.i := by
    have : IsIso (run (z.stage j)) := (z.change j).iso (z.mem j)
    rw [← cancel_epi (run (z.stage j)), Chase.reverse, IsIso.hom_inv_id]
    exact (s.fill_right (t.loan_step ap j)).symm
  simp_rw [e, Lat.add_arch, Lat.comp_arch, Lat.sub_arch, Lat.id_arch]
  refine .add .id ?_
  simpa only [zero_add] using (s.pt.const _).weight.comp
    (((t.loan_weight ap).sub .id).comp (s.it.const _).weight)


theorem at_width (R : Realization) (i : ℝ) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ ≤ 1) :
    ∃ D, ∃ b : MonoBox R D, b.i = i ∧ (R.V D).dim = ρ := by
  have hr : 0 < R.ref.width := Box.ref_pos R.ref
  let b : MonoBox R (.single i (ρ • R.ref)) := {
    i := i
    live := by
      intro k h
      by_contra ne
      exact h (Box.single_of_ne ne _)
    pos := by rw [Box.single_self, Pole.width_smul]; exact mul_pos hp hr
    bound := by rw [Box.single_self, Pole.width_smul]; exact mul_le_of_le_one_left hr.le hl
  }
  refine ⟨_, b, rfl, ?_⟩
  rw [b.dim]
  simp only [b, Box.single_self]
  rw [Pole.width_smul, mul_div_cancel_right₀ _ hr.ne']

end MonoBox

lemma Chase.of_spill {L : Subring W.A}
    (h : ∀ (a : ℕ) (_ : 2 ≤ a) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → Nonempty (Spill L a ρ))
    {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ t : Chase L c, (run t.limit - 𝟙 _).rank < ε := by
  rcases hc.eq_or_lt with rfl|hc
  · exact ⟨.zero _, by simpa [Chase.zero]⟩
  obtain ⟨a,ha,hl⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (c / min 1 ε)))).exists

  have hlog : 0 < Real.log a := Real.log_pos (by exact_mod_cast show 1 < a from ha)
  have e : c / Real.log a < min 1 ε := by
    rw [div_lt_iff₀ hlog, mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < min 1 ε)).mp hl
  obtain ⟨s⟩ := h a ha _ (div_pos hc hlog) (e.trans_le (min_le_left ..)).le
  rw [← div_mul_cancel₀ c hlog.ne']
  exact ⟨_, s.close.trans_lt (e.trans_le (min_le_right ..))⟩

end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
