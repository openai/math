module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Packing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi

/-!

# The digit-cost argument

Let H be a rational subspace on d wires. Suppose for each single
coordinate, its intersection with that lattice axis is preserved
by Mask tests on some active set. Then recovering the digits of
elements of the intersection gives exact log-linear growth of each
axis cost, with max and sum bounding the cost of H. Thus the near-full
property implies equality.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat P3 Real
open scoped ENNReal

variable {r : Realization} {i : Type} {H : (Q r i).Part}

def axis (r : Realization) (a : i) : r.W.disc ⟶ Q r i :=
  basis _ a ≫ into r i

def Mobile (H : (Q r i).Part) : Prop :=
  ∃ A, ∀ ⦃U : r.sat.C⦄ (t : Mask.Test r A U) (a : i) (x : r.W.disc U),
    H (axis r a x) → H (axis r a (t.nom (𝟙 U) x))

structure Rational (H : (Q r i).Part) : Prop where
  group : H.IsGroup
  sat {U : r.sat.C} {x : Q r i U} {n : ℕ} : 0 < n → H (n • x) → H x

def packed (r : Realization) (k n : ℕ) : D r (Fin n) ⟶ r.W.disc :=
  ∑ j, k ^ j.val • coord _ j

lemma packed_eq {n : ℕ} {U} (x : D r (Fin n) U) (k : ℕ) :
    packed r k n x = ∑ j : Fin n, k ^ j.val • x j := by
  rw [packed,sum_apply]; rfl

lemma recovers [r.World] (g : Rational H) (m : Mobile H) (a : i) (k n : ℕ) (hk : 1 ≤ k) :
    Part.pi (fun _ => digit r (k-1)) ⊓
      (H.preimage (axis r a)).preimage (packed r k n) ≤
      Part.pi (fun _ => H.preimage (axis r a)) := by
  obtain ⟨A,m⟩ := m
  let w := g.group.preimage (axis r a)
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    rintro U x ⟨small,h⟩
    rw [Part.pi_apply] at small ⊢
    intro j
    rw [← w.part_subobject]
    refine Mask.packing_m r A zero_lt_one k n w.subobject w.subobject ?_ ?_ x small ?_ j
    · intro V z d hd
      rw [w.part_subobject,Part.preimage_apply,PreAb.Hom.app_nsmul]
      exact fun h => g.sat hd h
    · intro V t _ _ z
      rw [w.part_subobject]
      exact m t a z
    · rw [w.part_subobject, ← packed_eq x]
      exact h

lemma digit_mono : Monotone (digit r) :=
  fun _ _ st => Part.preimage_mono _ (r.W.arch.gauge.ball_mono st)

open Stone Privacy

lemma digit_floor (s : ℝ) : digit r s = digit r ⌊s⌋₊ := by
  change ((r.V .base).arch.ball s).preimage (r.V .base).incl =
    ((r.V .base).arch.ball _).preimage (r.V .base).incl
  rw [r.V_ibox_preimage,r.V_ibox_preimage,Nat.floor_natCast]

lemma pack_bound (k n : ℕ) (hk : 1 ≤ k) :
    Part.pi (fun _ => digit r (k-1)) ≤
      (digit r (((k ^ n : ℕ) : ℝ) - 1)).preimage (packed r k n) := by
  intro U x hx
  rw [Part.pi_apply] at hx
  rw [digit, Part.preimage_apply, packed_eq, Part.preimage_apply,apply_sum]
  simp_rw [PreAb.Hom.app_nsmul]
  rw [Nat.cast_pow, ← geom_sum_mul, Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range]
  have pos : 0 ≤ (k : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk)
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    refine r.W.arch.gauge.add_mem (by positivity) (by positivity) ?_ ih
    rw [← Nat.cast_pow]
    exact scale_ball _ _ (hx j)

private lemma digit_embed (k : ℕ) (hk : 1 ≤ k) :
    (digit r (k-1)).image (r.embed .base (.of ℤ ℤ)) =
      (r.field .base).ibox r.q.up (k-1) := by
  rw [← Nat.cast_one, ← Nat.cast_sub hk]
  simpa only [Nat.floor_natCast] using! r.V_ibox .base (k-1 : ℕ)

lemma packed_image (k n : ℕ) (hk : 1 ≤ k) :
    (Part.pi (fun _ => digit r (k-1))).image (packed r k n) =
      digit r (((k ^ n : ℕ) : ℝ) - 1) := by
  apply le_antisymm (Part.image_le_iff_le_preimage.mpr (pack_bound k n hk))
  have hn := one_le_pow₀ hk (n := n)
  rw [← Part.image_le_image_iff (r.embed .base (.of ℤ ℤ)),digit_embed _ hn]
  refine box_le fun U x xr hx => ?_
  obtain ⟨w,hr,e⟩ := xr.lift
    (fun i (w : Fin n → Fin k) => ((finFunctionFinEquiv w).val : ℤ) = i) (by
      intro u
      obtain ⟨l,h⟩ := hx u
      refine ⟨finFunctionFinEquiv.symm ⟨(x u).toNat, by omega⟩, ?_⟩
      rw [Equiv.apply_symm_apply]; exact Int.toNat_of_nonneg l)
  let y (j : Fin n) := w.map fun v => ((v j).val : ℤ)
  have e' : ∑ j : Fin n, k ^ j.val • y j = x := by
    ext u
    change (LocallyConstant.evalRingHom u) _ = x u
    rw [map_sum, ← e u, finFunctionFinEquiv_apply]
    simp only [map_mul,map_natCast,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  let f := r.embed .base (.of ℤ ℤ)
  have hy (j) : ((digit r (k-1)).image f) (r.q.up.cls (y j)) := by
    unfold f
    rw [digit_embed _ hk]
    refine r.q.up.cls_box (hr.map _) (fun u => ?_)
    change ((w u j).val : ℤ) ∈ _
    exact ⟨by positivity, by omega⟩
  choose z hz e'' using fun j => (Part.image_apply_of_mono ..).mp (hy j)
  have k' : f (packed r k n z) = r.q.up.cls x := by
    rw [packed_eq, apply_sum, ← e', map_sum]
    simp only [PreAb.Hom.app_nsmul, e'',map_nsmul]
  rw [← k']
  refine Part.mem_image _ (Part.mem_image _ ?_)
  rw [Part.pi_apply]
  exact hz

lemma digit_power [r.World] (g : Rational H) (m : Mobile H) (a : i) (k n : ℕ) (hk : 1 ≤ k) :
    h (digit r (((k ^ n : ℕ) : ℝ) - 1)) (H.preimage (axis r a)) =
      n * h (digit r (k-1)) (H.preimage (axis r a)) := by
  let S := H.preimage (axis r a)
  rw [← packed_image k n hk,h_image]
  calc
    _ = h (Part.pi (fun _ : Fin n => digit r (k-1))) (Part.pi (fun _ => S)) := by
      apply le_antisymm
      · refine h_anti_right _ ?_
        intro U x hx
        rw [Part.pi_apply] at hx
        rw [Part.preimage_apply,packed_eq]
        let G := (g.group.preimage (axis r a)).subgroup U
        exact G.sum_mem (fun j _ => G.nsmul_mem (hx j) _)
      · refine (h_anti_right _ (recovers g m a k n hk)).trans ?_
        rw [h_inf_self]
    _ = _ := by simp [S,h_pi_finite]

private lemma letter_rates {u : ℕ → ℝ} {c : ℝ} (pos : 0 ≤ c)
    (pack : ∀ k n : ℕ, 1 ≤ k → u (k^n) = n * u k)
    (mono : Monotone u) (bin : u 2 = c * log 2)
    (k : ℕ) (hk : 1 ≤ k) : u k = c * log k := by
  -- Raise k to a large power and squeeze.
  refine sub_eq_zero.mp (abs_eq_zero.mp ?_)
  by_contra h
  obtain ⟨n,b⟩ := exists_nat_gt ((c * log 2) / |u k - c * log k|)
  rw [div_lt_iff₀ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h))] at b
  apply (not_le.mpr b)
  have om := one_le_pow₀ hk (n := n)
  obtain ⟨i,l,h'⟩ := exists_nat_pow_near om (show (1:ℕ) < 2 by decide)
  have d₁ := mono l
  have d₂ := mono h'.le
  rw [pack 2 _ (by decide),pack k _ hk,bin] at d₁ d₂
  have e₁ : log ((2 : ℝ)^i) ≤ log ((k : ℝ)^n) :=
    log_le_log (by positivity) (by exact_mod_cast l)
  have e₂ : log ((k : ℝ)^n) ≤ log ((2 : ℝ)^(i+1)) :=
    log_le_log (by positivity) (by exact_mod_cast h'.le)
  rw [log_pow,log_pow] at e₁ e₂
  rw [Nat.cast_add,Nat.cast_one] at d₂ e₂
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _), ← abs_mul]
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left e₂ pos],
    by linarith [mul_le_mul_of_nonneg_left e₁ pos]⟩

def rate (H : (Q r i).Part) (a : i) : ℝ :=
  (h (digit r 1) (H.preimage (axis r a))).toReal / log 2

lemma rate_nonneg (H : (Q r i).Part) (a : i) : 0 ≤ rate H a :=
  div_nonneg ENNReal.toReal_nonneg (log_pos (by norm_num : (1:ℝ) < 2)).le

lemma digit_h_ne_top (S : r.W.disc.Part) (s : ℝ) : h (digit r s) S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [digit_h]; exact ENNReal.ofReal_ne_top) (h_anti_right _ bot_le)

lemma rate_le (H : (Q r i).Part) (a : i) : rate H a ≤ 1 := by
  have t := log_pos (by norm_num : (1:ℝ)<2)
  rw [rate,div_le_one t]
  refine (ENNReal.toReal_mono (digit_h_ne_top _ _) (h_anti_right _ bot_le)).trans ?_
  rw [digit_h,Nat.floor_one,Nat.cast_one,one_add_one_eq_two,ENNReal.toReal_ofReal t.le]

theorem digit_h_rate [r.World] (g : Rational H) (m : Mobile H) (a : i) (s : ℝ) :
    h (digit r s) (H.preimage (axis r a)) =
      ENNReal.ofReal (rate H a * log (⌊s⌋₊ + 1)) := by
  let u (k : ℕ) := (h (digit r (k-1)) (H.preimage (axis r a))).toReal
  have e : u (⌊s⌋₊+1) = rate H a * log (⌊s⌋₊+1 : ℕ) := by
    apply letter_rates (rate_nonneg _ _)
    · intro k n hk
      simp only [u,digit_power g m a k n hk,ENNReal.toReal_mul,ENNReal.toReal_natCast]
    · intro k l le
      exact ENNReal.toReal_mono (digit_h_ne_top _ _)
        (h_mono_left (digit_mono (by gcongr)) _)
    · rw [rate,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
      norm_num [u]
    · omega
  simp only [u,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at e
  rw [digit_floor s, ← e,ENNReal.ofReal_toReal (digit_h_ne_top _ _)]

variable [Fintype i]

theorem wire_rate_lower [r.World] (g : Rational H) (m : Mobile H) (a : i) (s : ℝ) :
    ENNReal.ofReal (rate H a * log (⌊s⌋₊ + 1)) ≤ h (ball r i s) H := by
  classical
  rw [← digit_h_rate g m]
  refine (h_mono_left ?_ _).trans (h_preimage_le ..)
  intro U x hx
  rw [Part.preimage_apply, axis,comp_apply,ball_into_iff]
  intro b
  rw [basis_apply]
  split
  · exact hx
  · simp

theorem wire_rate_upper [r.World] (g : Rational H) (m : Mobile H) (s : ℝ) :
    h (ball r i s) H ≤ ∑ a, ENNReal.ofReal (rate H a * log (⌊s⌋₊ + 1)) := by
  rw [ball_image,h_image]
  simp_rw [← digit_h_rate g m]
  rw [← h_pi_finite]
  refine h_anti_right _ ?_
  intro U v hv
  rw [Part.pi_apply] at hv
  rw [Part.preimage_apply,← id_apply v,← basis_total,sum_apply,apply_sum]
  exact (g.group.subgroup _).sum_mem (fun a _ => hv a)

lemma recover_of_zero [r.World] (g : Rational H) (m : Mobile H)
    (e : ∀ a, rate H a ≤ 0) : ⊤ ≤ H := by
  have b (s) : ball r i s ≤ H := by
    rw [← h_eq_zero]
    have e' a := (e a).antisymm (rate_nonneg _ _)
    simpa only [e',zero_mul,ENNReal.ofReal_zero,Finset.sum_const_zero, nonpos_iff_eq_zero]
      using wire_rate_upper g m s
  intro U x _
  refine H.of_loc ((loc_box x).mono ?_)
  rintro V u ⟨n,hn,hx⟩
  apply g.sat hn
  refine H.of_loc (((B r i).gauge.loc (ar r i (n • (Q r i).res u x))).mono ?_)
  rintro V' v ⟨s,-,h⟩
  rw [PreAb.Hom.natural] at h
  exact b s ⟨(box r i).res v hx,h⟩

lemma digit_cost [r.World] (g : Rational H) (m : Mobile H) (a : i) (n : ℕ) :
    n * ENNReal.ofReal (rate H a) ≤ h (ball r i (exp n)) H := by
  refine le_trans ?_ (wire_rate_lower g m a _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left ?_ (rate_nonneg _ _)
  exact (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le

def Full (H : (Q r i).Part) :=
  Near (fun t => ball r i (exp t) ⊓ H) (Fintype.card i)

theorem digit_recovery [r.World] (g : Rational H) (m : Mobile H) (f : Full H) :
    ⊤ ≤ H := by
  apply recover_of_zero g m
  intro a
  rw [← ENNReal.ofReal_eq_zero]
  refine Near.tight f (C := 2) (one_lt_exp_iff.mpr one_pos) (by norm_num) ?_
  intro n
  rw [log_exp,← exp_nat_mul,mul_one]
  refine (add_le_add ((digit_cost g m a n).trans (h_anti_right _ inf_le_right)) le_rfl).trans
    ((h_add_le_sub ..).trans (h_mono_left ?_ _))
  rw [Part.sub_le_iff,mul_two]
  exact fun _ _ _ hx hy => ball_sub (by positivity) (by positivity) hx hy.1

lemma digit_of_finite [r.World] (g : Rational H) (m : Mobile H) (f : h ⊤ H < ⊤) :
    ⊤ ≤ H := by
  apply recover_of_zero g m
  intro a
  rw [← ENNReal.ofReal_eq_zero]
  by_contra e
  refine f.not_ge ?_
  rw [← ENNReal.top_mul e, ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
  exact iSup_le fun n => (digit_cost g m a n).trans (h_mono_left le_top _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
