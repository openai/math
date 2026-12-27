module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.CostsBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardImpl.FinImpl

/-!
# Diagonal pin arithmetic
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real

namespace BSD.P2
open Guard Rx

variable {F : Level} {p : Profile} {A D : Pole}
variable {b C : ℝ}

open GuardImpl in
/-- Localized variant of `cost_fin_pin` requiring only estimates at
actual interactions. -/
lemma cost_fin_pair {w : FPlace F} {T : ℝ}
    (hC : 0 ≤ C) (ht : ∀ x, 0 < p x → x.t ≤ b) (hc : ∀ x, p x ≤ C)
    (h : ∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      exp b * (A.down F (x.g • Place.finite w) + 2*C*period w) ≤ T) :
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal T := by
  apply cost_fin_of_base
  intro x hx ha
  apply le_trans _ (ENNReal.ofReal_le_ofReal (h x hx ha))
  have := period_pos w
  rw [mul_add, show exp b * (2*C*period w) = period w * ((exp b*C)*2) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (ht (F.liftTime x) hx)) ha.le)
  · rw [ENNReal.ofReal_mul this.le, ENNReal.ofReal_mul (show 0 ≤ exp b*C by positivity),
      ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_ofNat]
    refine mul_le_mul' le_rfl (base_half_line w ?_ ?_ _)
    · exact fun z hz => ht (F.liftTime z) (yw_ne.mp hz)
    · intro z; rw [yw]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hc (F.liftTime z)))

lemma guards_of_fin_pair (hC : 0 ≤ C) (ht : ∀ x, 0 < p x → x.t ≤ b) (hc : ∀ x, p x ≤ C)
    (ha : ∀ v : AbsPlace, v.IsArch → A (.inl v) = 0)
    (hd : 0 ≤ D) (hpin : D.IsPin)
    (h : ∀ x : TimeAxis, ∀ v : AbsPlace, 0 < p x → 0 < A (.inl (x.g • v)) →
      exp b * (A (.inl (x.g • v)) + 2*C*log v.base.size) ≤ D (.inl v)) :
    Guards (ofSeam p) (ofX A) D := by
  obtain ⟨K,hp,hA,hD⟩ := ((ofSeam p).eventually_atLevel.and
    ((ofX A).eventually_atLevel.and D.eventually_atLevel)).exists
  refine ⟨K, hd, hpin, hp, hA, hD, fun w => ?_⟩
  have eq (x : K.Time) :
      A.down K (x.g • w) = A (.inl ((K.liftTime x).g • K.above w)) := by
    have k : A.AtLevel K := hA.x
    have e : K.res (K.liftTime x).g = x.g := congrArg TimeType.g (K.resTime_liftTime x)
    rw [← k.down_res, AbsPlace.res_smul, e, K.res_above]
  cases w with
  | infinite w =>
    rw [cost_zero_pin]
    · exact zero_le
    · intro x _
      rw [eq, ha _ ((AbsPlace.isArch_smul ..).mpr
        (AbsPlace.isArch_of_res (K.res_above _)))]
      exact lt_irrefl _
  | finite w =>
    apply cost_fin_pair hC ht hc
    intro x hx
    rw [eq]
    have e : log (K.above (.finite w)).base.size = period w := by
      rw [← (K.above (.finite w)).below K, K.res_above, Place.below_finite, Place.size_finite,
        period, ← FPlace.p_below ℚ w]
      rfl
    rw [← e]
    have z := h _ (K.above (.finite w)) hx
    rw [← hD.down_res, K.res_above] at z
    exact z

end BSD.P2

namespace BSD.P3.Adj
open P2 Pole Filter Marker
open scoped LocalNorm in
private lemma abs₀ (F : Level) (a : F) {p : Nat.Primes} (hu : F.Unram p) :
    ∃ y : ℚ_[p], (PlaceOver.origin (.finite (ratPlace p))).val.abs a = ‖y‖ := by
  let v := ratPlace p
  change ∃ y : v.Completion, ‖v.prolong (a : Qbar)‖ = ‖y‖
  apply exists_norm_eq_of_inertia_fixed
  intro σ hσ
  apply (Place.loc_apply (.finite v) σ _).symm.trans
  rw [← F.coe_res, hu.res_eq_one (g := (Place.finite v).loc σ) ⟨σ,hσ,rfl⟩]
  rfl

private lemma abs₁ (F : Level) (a : F) {p : Nat.Primes} (hu : F.Unram p)
    (v : AbsPlace) (hv : v.base = .finite (ratPlace p)) : ∃ y : ℚ_[p], v.abs a = ‖y‖ := by
  obtain ⟨g,rfl⟩ := AbsPlace.exists_smul_eq
    ((PlaceOver.origin (.finite (ratPlace p))).property.trans hv.symm)
  rw [AbsPlace.abs_smul, ← F.coe_res]
  exact abs₀ F _ hu

private lemma bad_places (F : Level) :
    ∃ U : Pole, 0 ≤ U ∧ ∀ (a : F) (v : AbsPlace), U (.inl v) < -log (v.abs a) →
      log (v.base.size : ℝ) ≤ -log (v.abs a) := by
  classical
  have hk : {p | ¬ F.Unram p}.Finite := F.eventually_unram
  let f (p : Nat.Primes) := log (p.val : ℝ) • atBase (.finite (ratPlace p))
  have hf (p) : 0 ≤ f p :=
    smul_nonneg (log_nonneg (by exact_mod_cast p.property.one_le)) (atBase_nonneg _)
  let U := ∑ p ∈ hk.toFinset, f p
  have hU : 0 ≤ U := Finset.sum_nonneg (fun p _ => hf p)
  refine ⟨U,hU,fun a v h => ?_⟩
  have h' : log (v.abs a) < 0 := neg_pos.mp (lt_of_le_of_lt (hU _) h)
  cases hv : v.base with
  | infinite => simpa using neg_nonneg.mpr h'.le
  | finite p =>
    by_cases hu : F.Unram p.p
    · obtain ⟨y,e⟩ := abs₁ F a hu v hv
      rw [e] at h' ⊢
      have hy : 0 < ‖y‖ := (norm_nonneg _).lt_of_ne (fun h => by simp [← h] at h')
      have k := (log_neg_iff hy).mp h'
      have l := Padic.norm_lt_pow_iff_norm_le_pow_sub_one y 0
      simp at l
      simpa using! neg_le_neg (log_le_log hy (l.mp k))
    · apply le_trans _ h.le
      refine le_trans ?_ ((Finset.single_le_sum (fun q _ => hf q)
        (hk.mem_toFinset.mpr hu)) (.inl v))
      simp only [f, Pole.smul_apply, atBase_inl]
      rw [_root_.ite_eq_left (show v.base = .finite (ratPlace p.p) from hv), mul_one]; rfl

variable {a b : Qbar}

lemma saving_fin (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b)
    {v : AbsPlace} (hv : ¬v.IsArch) :
    saving a b (.inl v) = -log (v.abs (a - b)) := by
  rw [saving_inl, _root_.ite_eq_left ⟨hv, AbsPlace.abs_le_one hv ha, AbsPlace.abs_le_one hv hb⟩]

lemma saving_arch (a b : Qbar) {v : AbsPlace} (hv : v.IsArch) :
    saving a b (.inl v) = 0 := by simp [saving_inl,hv]

private lemma width_shift (ha : IsIntegral ℤ a) (j : ℕ) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, log N - C ≤ (saving (a + N) j).width := by
  refine ⟨hgt (j-a) + log 2, ?_⟩
  obtain ⟨B,hB⟩ := (AbsPlace.finite_range_abs (j-a)).bddAbove
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 + B))]
    with N hN
  have e : a + N - j + (j - a) = (N : Qbar) := by ring
  have := hgt_add_le (a + N - j) (j - a)
  rw [e, hgt_natCast, ← width_negPart_growth] at this
  refine le_trans (by linarith : _ ≤ (growth (a+N-j))⁻.width) (width_le_width ?_)
  rintro (v|t)
  · rw [negPart_apply, growth_inl]
    by_cases hv : v.IsArch
    · rw [saving_arch _ _ hv]
      apply sup_le _ le_rfl
      rw [neg_nonpos]
      apply log_nonneg
      have l := v.abs.add_le (a+N-j) (j-a)
      rw [e, hv.abs_natCast] at l
      linarith [show v.abs (j-a) ≤ B from hB ⟨v,rfl⟩]
    · refine sup_le ?_ (saving_nonneg _ _ _)
      rw [saving_fin (ha.add (isIntegral_natCast (R := ℤ) _)) (isIntegral_natCast (R := ℤ) _) hv]
  · simp [saving_pin _ _ t]

private lemma saving_separate {c : Qbar}
    (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hc : IsIntegral ℤ c) (hne : b ≠ c) :
    saving a b ⊓ saving a c ≤ saving b c := by
  rintro (v|t)
  · rw [inf_apply]
    by_cases hv : v.IsArch
    · simp [saving_arch _ _ hv]
    rw [saving_fin ha hb hv, saving_fin ha hc hv, saving_fin hb hc hv]
    rw [← neg_sup, neg_le_neg_iff]
    have h := AbsPlace.nonarch hv (-(a-b)) (a-c)
    rw [show -(a-b)+(a-c) = b-c by ring, AbsoluteValue.map_neg] at h
    have p := (v.abs.pos_iff).mpr (sub_ne_zero.mpr hne)
    rcases le_sup_iff.mp h with h|h
    · exact le_sup_of_le_left (log_le_log p h)
    · exact le_sup_of_le_right (log_le_log p h)
  · simp [saving_pin _ _ t]

/-- J large, pairwise disjoint pins realized by savings from the corresponding
diagonal, and wherever active the proximity is at least one log-period. -/
private lemma cards (ha : IsIntegral ℤ a) (J : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∃ R : Fin J → Pole,
      (Pairwise fun i j => R i ⊓ R j = 0) ∧
      J * r * log N - C ≤ (∑ j, R j).width ∧
      ∀ j : Fin J, 0 ≤ R j ∧ R j ≤ r • saving (a + N) j.val ∧
        ∀ v : AbsPlace, 0 < R j (.inl v) →
          log v.base.size ≤ saving (a + N) j.val (.inl v) := by
  choose C hC using fun j : Fin J => width_shift ha j.val
  obtain ⟨F,hF⟩ := Level.exists_mem a
  obtain ⟨U,hU,hpin⟩ := bad_places F
  let f (p : Fin J × Fin J) := saving p.1.val p.2.val
  let W := U + ∑ p, f p
  have hw : U ≤ W := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => saving_nonneg _ _)
  refine ⟨∑ j, r * (C j + W.width), ?_⟩
  filter_upwards [eventually_all.mpr hC] with N h
  let g (j : Fin J) := saving (a + N) j.val
  have ha' := ha.add (isIntegral_natCast (R := ℤ) N)
  let R (j : Fin J) := r • (g j - W)⁺
  have hrj (j) : 0 ≤ R j := smul_nonneg hr (posPart_nonneg _)
  have active (j) (v) (hv : 0 < R j v) : W v < g j v := by
    by_contra! h
    simp [R,posPart_eq_zero.mpr (sub_nonpos.mpr h)] at hv
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i j hne
    have c : g i ⊓ g j ≤ W := calc
      _ ≤ f (i,j) := saving_separate ha' (isIntegral_natCast (R := ℤ) _) (isIntegral_natCast (R := ℤ) _)
        (by exact_mod_cast Fin.val_ne_of_ne hne)
      _ ≤ ∑ p, f p :=
        Finset.single_le_sum (fun p _ => show 0 ≤ f p from saving_nonneg _ _) (Finset.mem_univ (i,j))
      _ ≤ W := le_add_of_nonneg_left hU
    refine le_antisymm ?_ (le_inf (hrj _) (hrj _))
    intro v
    by_contra! h
    exact (lt_min (active i v (lt_min_iff.mp h).1) (active j v (lt_min_iff.mp h).2)).not_ge (c v)
  · rw [width_sum, show J*r*log N = ∑ _j : Fin J, r*log N by simp [mul_assoc],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← mul_sub, sub_add_eq_sub_sub, show (R j).width = _ from width_smul ..]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (width_le_width (le_posPart (g j - W)))) hr
    rw [width_sub]
    exact sub_le_sub (h j) le_rfl
  · intro j
    refine ⟨hrj j, smul_le_smul_of_nonneg_left (sup_le (sub_le_self _ (hU.trans hw))
      (saving_nonneg _ _)) hr, ?_⟩
    intro v hv
    have hv' := lt_of_le_of_lt (hw _) (active j _ hv)
    unfold g at hv'
    by_cases h : v.IsArch
    · rw [saving_arch _ _ h] at hv'
      exact False.elim (hv'.not_ge (hU _))
    rw [saving_fin ha' (isIntegral_natCast (R := ℤ) _) h] at hv' ⊢
    exact hpin ⟨_, F.toIntermediateField.sub_mem
      (F.toIntermediateField.add_mem hF (F.toIntermediateField.natCast_mem N))
      (F.toIntermediateField.natCast_mem j.val)⟩ v hv'


variable {E : Profile} {B d : ℝ}

/-- Uniform thickness and delay bound; compact in particular for effective profile. -/
structure Bounded (E : Profile) (B : ℝ) : Prop where
  one : 1 ≤ B
  thick (t) : E t ≤ B
  span (t) : 0 < E t → |t.t| ≤ B

lemma Bounded.pos (h : Bounded E B) : 0 < B := lt_of_lt_of_le one_pos h.one
lemma Bounded.top (h : Bounded E B) (t) (ht : 0 < E t) : t.t ≤ B :=
  (le_abs_self _).trans (h.span t ht)

/-- Matching global integer pair. -/
structure Pair (E : Profile) where
  a : Qbar
  b : Qbar
  ha : IsIntegral ℤ a
  hb : IsIntegral ℤ b
  matchEq (t) : 0 < E t → a = t.g b

namespace Pair
variable (u v : Pair E)

def diag (E : Profile) (j : ℕ) : Pair E :=
  ⟨j,j,isIntegral_natCast (R := ℤ) _,isIntegral_natCast (R := ℤ) _,fun _ _ => by simp⟩

def shift (N : ℕ) : Pair E where
  a := u.a + N
  b := u.b + N
  ha := u.ha.add (isIntegral_natCast (R := ℤ) _)
  hb := u.hb.add (isIntegral_natCast (R := ℤ) _)
  matchEq _ h := by rw [u.matchEq _ h, map_add, map_natCast]

lemma saving_eq (t) (ht : 0 < E t) (w : AbsPlace) :
    saving u.a v.a (.inl (t.g • w)) = saving u.b v.b (.inl w) := by
  by_cases h : w.IsArch
  · rw [saving_arch _ _ ((AbsPlace.isArch_smul ..).mpr h), saving_arch _ _ h]
  · rw [saving_fin u.ha v.ha (by simpa), saving_fin u.hb v.hb h,
      u.matchEq t ht, v.matchEq t ht, ← map_sub, AbsPlace.abs_smul_apply]

/-- Comparison pins A,B paid by savings depth d. -/
structure Compares (d : ℝ) (A D : Pole) : Prop where
  nonneg : 0 ≤ A
  pin : A.IsPin
  guards : Guards (.ofSeam E) (.ofX A) D
  left : A ≤ d • saving u.a v.a
  right : D ≤ d • saving u.b v.b

private lemma compares_of_card (h : Bounded E B) (hd : 2 * B * exp B ≤ d)
    (A : Pole) (ha : 0 ≤ A)
    (hl : A ≤ (d / exp B) • saving u.a v.a)
    (hw : ∀ w : AbsPlace, 0 < A (.inl w) → log w.base.size ≤ saving u.a v.a (.inl w)) :
    ∃ D, u.Compares v (2*d) A D := by
  have := h.pos
  have hd' : 0 ≤ d := le_trans (by positivity) hd
  let D := (2*d) • saving u.b v.b
  refine ⟨D,ha,fun t => ?_, ?_, hl.trans (smul_le_smul_of_nonneg_right ?_
    (saving_nonneg _ _)),le_rfl⟩
  · have hi := hl (.inr t)
    rw [Pole.smul_apply, saving_pin, mul_zero] at hi
    exact le_antisymm hi (ha _)
  · refine guards_of_fin_pair h.pos.le h.top h.thick ?_
      (smul_nonneg (by positivity) (saving_nonneg _ _)) ((saving_pin _ _).smul _) ?_
    · intro w hw
      have hi := hl (.inl w)
      rw [Pole.smul_apply, saving_arch _ _ hw, mul_zero] at hi
      exact le_antisymm hi (ha _)
    · intro t w ht hw'
      have hi := hl (.inl (t.g • w))
      have hj := hw _ hw'
      rw [Pole.smul_apply, saving_eq _ _ t ht] at hi
      rw [AbsPlace.base_smul, saving_eq _ _ t ht] at hj
      let l := saving u.b v.b (.inl w)
      have hl' : 0 ≤ l := saving_nonneg _ _ _
      calc
        _ ≤ exp B * (d / exp B * l + 2 * B * l) := by gcongr
        _ = (d + 2 * B * exp B) * l := by field_simp
        _ ≤ 2*d*l := by gcongr; linarith
  · exact le_trans (div_le_self hd' (one_le_exp h.pos.le)) (by linarith)

lemma shift_diag (h : Bounded E B) (hd : 2 * B * exp B ≤ d) (J : ℕ) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∃ R : Fin J → Pole,
      (Pairwise fun i j => R i ⊓ R j = 0) ∧
      J * (d / exp B) * log N - C ≤ (∑ j, R j).width ∧
      ∀ j, ∃ D, (u.shift N).Compares (diag E j.val) (2*d) (R j) D := by
  have := h.pos
  have hd' : 0 ≤ d := le_trans (by positivity) hd
  obtain ⟨C,hC⟩ := cards u.ha J (by positivity : 0 ≤ d / exp B)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with N hN
  obtain ⟨R,hR,hW,hj⟩ := hN
  exact ⟨R,hR,hW,fun j => compares_of_card _ _ h hd _ (hj j).1 (hj j).2.1 (hj j).2.2⟩

lemma self_shift (h : Bounded E B) (hd : 4 * B * exp B ≤ d)
    (p : Nat.Primes) (s : NNReal) :
    ∀ᶠ n : ℕ in atTop, ∃ D, u.Compares (u.shift (p.val^n)) d (Pole.window p s) D := by
  have hp : 0 ≤ log (p.val : ℝ) := (Phase.period_pos p).le
  have hb := h.pos
  have hr : 1 ≤ d/2/exp B := by
    rw [le_div_iff₀ (exp_pos _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.one) (exp_pos B).le, exp_pos B]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 1 (s : ℝ)))]
    with n hn
  let v := u.shift (p.val^n)
  have k (w : AbsPlace) (hw : w.base = .finite (ratPlace p)) :
      saving u.a v.a (.inl w) = n * log p.val := by
    have hwp : w.abs p.val = (p.val : ℝ)⁻¹ := by
      have := w.abs_base p.val
      rw [hw, Rat.cast_natCast] at this
      rw [this]
      change ‖algebraMap ℚ ℚ_[p] p.val‖ = _
      rw [map_natCast, Padic.norm_p]
    rw [saving_fin u.ha v.ha (by simp [AbsPlace.IsArch,hw])]
    change -log (w.abs (u.a - (u.a + (p.val^n : ℕ)))) = _
    simp [hwp, log_pow]
  rw [show d = 2*(d/2) by ring]
  apply compares_of_card _ v h (by linarith) _ (map_nonneg _ s.coe_nonneg)
  · refine le_trans (b := saving u.a v.a) ?_ (le_smul_of_one_le_left (saving_nonneg _ _) hr)
    rintro (w|t)
    · rw [window_inl]
      split
      · rename_i hw
        rw [k w hw]
        exact mul_le_mul_of_nonneg_right (max_le_iff.mp hn).2 hp
      · exact saving_nonneg _ _ _
    · rw [window_inr, saving_pin]
  · intro w
    rw [window_inl]
    split
    · rename_i hw
      rw [hw,k w hw]
      intro _
      exact le_mul_of_one_le_left hp (max_le_iff.mp hn).1
    · simp

end Pair
end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
