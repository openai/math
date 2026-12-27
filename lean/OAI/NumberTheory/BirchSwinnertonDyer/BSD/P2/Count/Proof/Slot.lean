module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Near
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Tight


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


namespace Count.Proof

open Filter

variable {σ : Scale} (c : Coords σ) (F : Level) (h d : ℝ) (I : Index)

private lemma tight {I : Index} {K : Type} [NontriviallyNormedField K] [ProperSpace K]
    {x : Lists I c K} {r a : ℝ} (hx : Near σ r x) (ha : 0 < a) :
    ∀ᶠ ij in pairs σ I, ∀ j, ‖delta x ij j‖ ≤ a * σ.rad ij.n r := by
  obtain ⟨y,hy,e⟩ := hx
  filter_upwards [hy.tight c ha, (cost_sub_zero_iff_pairs ..).mp e] with ij hj he
  rwa [he]

section

variable (v : FPlace F)

private lemma rho_lower (k : ℕ) :
    (v.p.val : ℝ)⁻¹ * Real.exp (k * h) ≤ ‖rho F v k h‖ := by
  rw [← Real.exp_log (norm_pos_iff.mpr (rho_ne_zero F v k h))]
  have ht := Real.exp_le_exp.mpr (log_norm_rho_bounds F v k h).1.le
  rwa [Real.exp_sub, Real.exp_log (by exact_mod_cast v.p.property.pos),
    div_eq_inv_mul] at ht

private lemma tail_test (k : ℕ) (x : LocalInt v.Completion)
    (hx : ‖rho F v k h * (x : v.Completion)‖ ≤
      (v.p.val : ℝ)⁻¹ ^ 2 * Real.exp (k * (h-d))) :
    x ∈ tail F v (tailLog F v k d) := by
  have hp : 0 < (v.p.val : ℝ) := by exact_mod_cast v.p.property.pos
  change ‖(x : v.Completion)‖ ≤ (v.p.val : ℝ)⁻¹ ^ tailLog F v k d
  rcases le_total d 0 with hd|hd
  · rw [← tailLog_posPart, posPart_of_nonpos hd]
    simp [tailLog]; exact x.property
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (rho_ne_zero F v k h))
  rw [← norm_mul]
  apply hx.trans
  rw [mul_sub, Real.exp_sub, pow_two, mul_div_assoc', mul_right_comm (v.p.val : ℝ)⁻¹,
    mul_div_assoc]
  apply mul_le_mul (rho_lower ..) _ (by positivity) (norm_nonneg _)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_inv, Real.log_exp,
    Real.log_pow, Real.log_inv]
  have ht := (tailLog_bounds F v k d).2.le
  rw [posPart_of_nonneg hd] at ht
  linarith

private lemma finite_cover {x : Lists I c v.Completion} (hx : LocalBB σ h x) :
    ∃ z, Near σ (h-d) (x - slotDecode c F (.finite v) h d I z) := by
  have hp : 0 < (v.p.val : ℝ) := by exact_mod_cast v.p.property.pos
  obtain ⟨g,hg,he⟩ := pairs_center (hx.tight c (inv_pos.mpr hp))
  let u := center g x
  have he' : ∀ᶠ n in σ.f, ∃ a : I n → c n → LocalInt v.Completion,
      ∀ i, u n i = scaleSlot c F v h n (a i) := by
    filter_upwards [he] with n hn
    let r := rho F v (σ.k n) h
    have hr : r ≠ 0 := rho_ne_zero _ _ _ _
    refine ⟨fun i j => ⟨u n i j / r, ?_⟩, fun i => ?_⟩
    · change ‖_ / _‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr hr)]
      exact (hn i j).trans (rho_lower ..)
    · funext j; exact (mul_div_cancel₀ _ hr).symm
  obtain ⟨s,hs,ha⟩ := eventually_iff_exists_mem.mp he'
  choose! a ha using ha
  refine ⟨fun n i => reduceSlot c F v h d n (a n i), ?_⟩
  rw [← sub_add_sub_cancel x u]
  refine .add (.of_cost (cost_sub_center hg x)) (.of_bound (LocalBound.of_exact ?_))
  filter_upwards [hs] with n hn ij
  rw [Pi.sub_apply,Pi.sub_apply,ha _ hn,slotDecode,slotLift_finite]
  exact scaleSlot_close c F v h d n (reduce_lift ..).symm _

private lemma finite_realization : SlotRealization c F (.finite v) h d I where
  bound z := scaleSlot_bound c F v h (fun n i => liftSlot c F v h d n (z n i))
  carry z z' := by
    refine .of_bound (LocalBound.of_exact (Eventually.of_forall fun n ij => ?_))
    rw [Pi.sub_apply,Pi.add_apply,Pi.sub_apply,Pi.add_apply,slotDecode,slotDecode,slotDecode,
      slotLift_finite,slotLift_finite,slotLift_finite,← map_add]
    exact scaleSlot_close c F v h d n (by simp) _
  cover hx := finite_cover c F h d I v hx
  faithful z hz := by
    have hp : 0 < (v.p.val : ℝ) := by exact_mod_cast v.p.property.pos
    rw [cost_zero_iff_pairs]
    filter_upwards [tight c hz (sq_pos_of_pos (inv_pos.mpr hp))] with r hr
    rw [← reduce_lift c F v h d r.n (z _ r.i), ← reduce_lift c F v h d r.n (z _ r.j),
      reduce_eq]
    intro j
    specialize hr j
    rw [delta,slotDecode,slotDecode,slotLift_finite,slotLift_finite,← map_sub] at hr
    exact tail_test F h d v _ _ hr

end

section

variable {F} (v : IPlace F)

private def coord : v.Completion ≃L[ℝ] (Fin v.localDegree → ℝ) :=
  (Module.finBasis ℝ v.Completion).equivFun.toContinuousLinearEquiv

variable {I c}

private lemma coord_bound {x : Lists I c v.Completion}
    (hx : ∀ n i j b, |coord v (x n i j) b| ≤ σ.rad n h) : LocalBB σ h x := by
  let L := (coord v).symm.toContinuousLinearMap
  refine LocalBound.of_const_mul (C := ‖L‖) (Eventually.of_forall fun n ij => ?_)
  rw [← (coord v).symm_apply_apply (x n ij.1 ij.2)]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  exact (pi_norm_le_iff_of_nonneg (σ.rad_pos ..).le).mpr (hx _ _ _)

private lemma coord_tight {x : Lists I c v.Completion} (hx : Near σ h x) :
    ∀ᶠ r in pairs σ I, ∀ j b, |coord v (delta x r j) b| < σ.rad r.n h := by
  let L := (coord v).toContinuousLinearMap
  have hp : 0 < ‖L‖ + 1 := by positivity
  filter_upwards [tight c hx (inv_pos.mpr hp)] with r hr j b
  refine (norm_le_pi_norm (L (delta x r j)) b).trans_lt ((L.le_opNorm _).trans_lt ?_)
  apply (mul_le_mul_of_nonneg_left (hr j) (norm_nonneg L)).trans_lt
  rw [← mul_assoc, ← div_eq_mul_inv]
  exact mul_lt_of_lt_one_left (σ.rad_pos ..) ((div_lt_one hp).mpr (by linarith))

private lemma arch_coord (z : ∀ n, I n → slot c F (.infinite v) h d n) (n i j b) :
    coord v (slotDecode c F (.infinite v) h d I z n i j) b =
      ((z n i j b).val : ℝ) * σ.rad n (h-d) := by
  change coord v ((coord v).symm _) b = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma arch_bound (z : ∀ n, I n → slot c F (.infinite v) h d n) :
    LocalBB σ h (slotDecode c F (.infinite v) h d I z) := by
  refine coord_bound h v (fun n i j b => ?_)
  rw [arch_coord, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (σ.rad_pos ..).le)]
  apply le_trans (b := σ.rad n d * σ.rad n (h-d))
  · exact mul_le_mul_of_nonneg_right (Nat.lt_ceil.mp (ZMod.val_lt (z n i j b))).le (σ.rad_pos ..).le
  rw [← Scale.rad_add, add_sub_cancel]

private def Represents (x : Lists I c v.Completion)
    (z : ∀ n, I n → slot c F (.infinite v) h d n) : Prop :=
  ∀ n i j b, ∃ m : ℤ, coord v (x n i j) b = m * σ.rad n (h-d) ∧ z n i j b = m

private lemma represents_decode (z : ∀ n, I n → slot c F (.infinite v) h d n) :
    Represents h d v (slotDecode c F (.infinite v) h d I z) z := by
  intro n i j b
  exact ⟨(z n i j b).val, by rw [arch_coord,Int.cast_natCast],
    by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩

variable {v} {x y : Lists I c v.Completion} {z z' : ∀ n, I n → slot c F (.infinite v) h d n}
  {h d}

private lemma Represents.sub (hx : Represents h d v x z) (hy : Represents h d v y z') :
    Represents h d v (x-y) (z-z') := by
  intro n i j b
  obtain ⟨m,hm,em⟩ := hx n i j b
  obtain ⟨k,hk,ek⟩ := hy n i j b
  refine ⟨m-k, by simp [hm,hk,sub_mul], ?_⟩
  rw [Int.cast_sub,← em,← ek]; rfl

private lemma Represents.deltaPair (hx : Represents h d v x z) (r : Pair I) (j b) :
    ∃ m : ℤ, coord v (delta x r j) b = m * σ.rad r.n (h-d) ∧
      z r.n r.i j b - z r.n r.j j b = m := by
  obtain ⟨m,hm,em⟩ := hx r.n r.i j b
  obtain ⟨k,hk,ek⟩ := hx r.n r.j j b
  exact ⟨m-k, by simp [delta,hm,hk,sub_mul], by rw [Int.cast_sub,em,ek]⟩

private lemma Represents.cost_zero (hx : Represents h d v x 0) (hb : LocalBB σ h x) :
    cost σ x = 0 := by
  rw [cost_zero_iff_pairs]
  filter_upwards [coord_tight h v (.of_bound hb)] with r hr
  funext j
  rw [← sub_eq_zero]
  apply (coord v).injective
  rw [map_zero]
  change coord v (delta x r j) = 0
  funext b
  obtain ⟨m,hm,em⟩ := hx.deltaPair r j b
  have he : (m : Digit (σ.k r.n) d) = 0 := em.symm.trans (sub_self _)
  specialize hr j b
  rw [hm,abs_mul, abs_of_pos (σ.rad_pos ..)] at hr
  have hl : |(m : ℝ)| < σ.rad r.n d := by
    rw [← mul_lt_mul_iff_left₀ (σ.rad_pos r.n (h-d)), ← Scale.rad_add, add_sub_cancel]
    exact hr
  have ht : |m| < modulus (σ.k r.n) d := by exact_mod_cast hl.trans_le (rad_le_modulus ..)
  have hm0 : m = 0 := by
    by_contra hn
    apply not_le.mpr ht
    apply Int.le_of_dvd (abs_pos.mpr hn)
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
    rcases le_total 0 m with ha|ha
    · rwa [abs_of_nonneg ha]
    · rwa [abs_of_nonpos ha,dvd_neg]
  simpa [hm0] using hm

private lemma Represents.faithful (hx : Represents h d v x z) (hb : Near σ (h-d) x) :
    cost σ z = 0 := by
  rw [cost_zero_iff_pairs]
  filter_upwards [coord_tight (h-d) v hb] with r hr
  funext j b
  obtain ⟨m,hm,em⟩ := hx.deltaPair r j b
  specialize hr j b
  rw [hm,abs_mul, abs_of_pos (σ.rad_pos ..)] at hr
  have hl : |(m : ℝ)| < 1 := by
    rw [← mul_lt_mul_iff_left₀ (σ.rad_pos r.n (h-d)), one_mul]
    exact hr
  have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hl)
  exact sub_eq_zero.mp (by rw [em,hm0,Int.cast_zero])

variable (h d)

private lemma rounded (x : Lists I c v.Completion) :
    ∃ y z, Represents h d v y z ∧ LocalBB σ (h-d) (x-y) := by
  let m n i j b := ⌊coord v (x n i j) b / σ.rad n (h-d)⌋
  let y n i j := (coord v).symm fun b => m n i j b * σ.rad n (h-d)
  have he n i j b : coord v (y n i j) b = m n i j b * σ.rad n (h-d) := by
    unfold y; rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨y, fun n i j b => m n i j b, fun n i j b => ⟨_,he n i j b,rfl⟩,
    coord_bound (h-d) v (fun n i j b => ?_)⟩
  have hp := σ.rad_pos n (h-d)
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,map_sub,Pi.sub_apply,he,
    ← div_le_one hp, ← abs_of_pos hp, ← abs_div, abs_of_pos hp,
    sub_div, mul_div_cancel_right₀ _ hp.ne']
  exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le

variable (c I v)

private lemma arch_realization : SlotRealization c F (.infinite v) h d I where
  bound z := arch_bound h d v z
  carry z z' := by
    have h := ((represents_decode h d v (z+z')).sub
      (represents_decode h d v z)).sub (represents_decode h d v z')
    rw [sub_sub,sub_sub,sub_self] at h
    exact .of_cost (h.cost_zero ((arch_bound _ _ _ _).sub
      ((arch_bound _ _ _ _).add (arch_bound _ _ _ _))))
  faithful z hz := (represents_decode h d v z).faithful hz
  cover {x} hx := by
    rcases le_total d 0 with hd|hd
    · exact ⟨0,.of_bound ((hx.sub (arch_bound h d v _)).mono (by linarith))⟩
    obtain ⟨y,z,hy,he⟩ := rounded h d (v := v) x
    have hb := hx.sub (he.mono (sub_le_self _ hd))
    rw [sub_sub_cancel] at hb
    have hr := hy.sub (represents_decode h d v z)
    rw [sub_self] at hr
    refine ⟨z, ?_⟩
    rw [← sub_add_sub_cancel x y]
    exact .add (.of_bound he) (.of_cost (hr.cost_zero (hb.sub (arch_bound _ _ _ _))))

end

theorem slot_realization (c : Coords σ) (F : Level) (v : Place F) (h d : ℝ)
    (I : Index) : SlotRealization c F v h d I := by
  cases v
  · apply finite_realization
  · apply arch_realization

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Proof
