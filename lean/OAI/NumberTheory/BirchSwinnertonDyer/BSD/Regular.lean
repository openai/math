module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ValpInt

/-!
# Regularity, embeddings, poles
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.EdgeProfile
open Common.Hodge

variable {p : Nat.Primes} (h k : EdgeProfile p)

attribute [instance] subsingleton_zero complete_p complete_X

lemma toPunct_injective : Function.Injective h.toPunct :=
  IsLocalization.injective (M := Submonoid.powers h.X) _ (by
    rintro _ ⟨n,rfl⟩; exact (h.isRegular_X.pow n).mem_nonZeroDivisors)

lemma punct_clear (a : h.Punct) :
    ∃ n : ℕ, ∃ b, h.toPunct h.X ^ n * a = h.toPunct b := by
  obtain ⟨n,b,e⟩ := IsLocalization.Away.surj h.X a
  exact ⟨n,b,(mul_comm ..).trans e⟩

lemma cancel_pow_X (m n : ℕ) (a : h.R) :
    (p : h.R)^m ∣ h.X^n * a → (p : h.R)^m ∣ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact fun H ↦ ih (h.cancel_X _ _ H)

/-- Clearing a denominator in a divisibility. -/
lemma punct_dvd {a b : h.R} (H : h.toPunct a ∣ h.toPunct b) :
    ∃ n : ℕ, a ∣ h.X^n * b := by
  obtain ⟨c,e⟩ := H
  obtain ⟨n,d,E⟩ := h.punct_clear c
  exact ⟨n,d,h.toPunct_injective (by rw [map_mul, map_mul, ← E, e, map_pow, mul_left_comm])⟩

lemma pow_dvd_punct_iff (m : ℕ) (a : h.R) :
    (p : h.Punct)^m ∣ h.toPunct a ↔ (p : h.R)^m ∣ a := by
  rw [← map_natCast h.toPunct, ← map_pow]
  exact ⟨fun H ↦ by obtain ⟨_,e⟩ := h.punct_dvd H; exact h.cancel_pow_X _ _ _ e, map_dvd _⟩

instance : IsHausdorff (pIdeal p h.Punct) h.Punct := by
  constructor
  intro a ha
  obtain ⟨n,b,e⟩ := h.punct_clear a
  have : b = 0 := by
    refine pHaus p fun m ↦ ?_
    rw [← pow_dvd_punct_iff, ← e, (h.isUnit_X.pow _).dvd_mul_left]
    simpa [SModEq.sub_mem, mem_pIdeal_pow] using ha m
  rw [this, map_zero] at e
  exact (h.isUnit_X.pow n).mul_right_eq_zero.mp e

lemma punct_isRegular_p : IsRegular (p : h.Punct) := by
  refine isLeftRegular_iff_isRegular.mp fun a b e ↦ sub_eq_zero.mp ?_
  obtain ⟨n,c,E⟩ := h.punct_clear (a-b)
  have : c = 0 := by
    apply h.isRegular_p.left
    dsimp only at e ⊢
    apply h.toPunct_injective
    rw [map_mul, ← E, map_natCast, mul_left_comm, mul_sub, e]; simp
  rw [this, map_zero] at E
  exact (h.isUnit_X.pow n).mul_right_eq_zero.mp E

lemma punct_toLaurent_injective : Function.Injective (PComp.of p (A := h.Punct)) :=
  PComp.of_injective p

lemma toLaurent_injective : Function.Injective h.toLaurent :=
  h.punct_toLaurent_injective.comp h.toPunct_injective

lemma pow_dvd_laurent_iff (m : ℕ) (a : h.R) :
    (p : h.Laurent)^m ∣ h.toLaurent a ↔ (p : h.R)^m ∣ a := by
  rw [← of_toPunct, PComp.pow_dvd_of_iff, pow_dvd_punct_iff]

lemma laurent_isRegular_p : IsRegular (p : h.Laurent) :=
  PComp.isRegular p h.punct_isRegular_p

/-- Any element becoming a unit in the Laurent ring is regular,
also modulo powers of p. -/
lemma regular_of_isUnit (w : h.R) (hw : IsUnit (h.toLaurent w)) : IsRegular w :=
  isLeftRegular_iff_isRegular.mp fun _ _ e ↦
    h.toLaurent_injective (hw.mul_left_cancel (by rw [← map_mul, ← map_mul]; exact congrArg _ e))

lemma cancel_of_isUnit (w : h.R) (hw : IsUnit (h.toLaurent w)) (m : ℕ) (a : h.R) :
    (p : h.R)^m ∣ w * a ↔ (p : h.R)^m ∣ a := by
  rw [← pow_dvd_laurent_iff, map_mul, hw.dvd_mul_left, pow_dvd_laurent_iff]

lemma cancel_pow_p (w : h.R) (hw : IsUnit (h.toLaurent w)) (m : ℕ) (a : h.R) :
    w ∣ (p : h.R)^m * a ↔ w ∣ a := by
  refine ⟨?_, fun d ↦ dvd_mul_of_dvd_right d _⟩
  rintro ⟨b,e⟩
  obtain ⟨c,rfl⟩ := (h.cancel_of_isUnit w hw m b).mp ⟨_, e.symm⟩
  rw [mul_left_comm] at e
  exact ⟨c, (h.isRegular_p.pow m).left e⟩

lemma isUnit_Y : IsUnit (h.toPunct h.Y) := by
  obtain ⟨n,d⟩ := h.Y_dvd_pow_X
  exact isUnit_of_dvd_unit (map_dvd h.toPunct d) (by rw [map_pow]; exact h.isUnit_X.pow _)

lemma isUnit_toLaurent_Y : IsUnit (h.toLaurent h.Y) := h.isUnit_Y.map (PComp.of p)

private lemma isUnit_zPow (x : AInf p →ₐ[ℤ_[p]] h.R) (u : IsUnit (h.toPunct (x (AInf.z p))))
    (s : ℚ≥0) : IsUnit (h.toPunct (x (AInf.zPow p s))) := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  have d : AInf.zPow p s ∣ AInf.z p ^ n := by
    rw [← AInf.zPow_one, ← AInf.zPow_mul_natCast, one_mul]
    exact ⟨AInf.zPow p (n - s), by rw [← AInf.zPow_add, add_tsub_cancel_of_le hn.le]⟩
  exact isUnit_of_dvd_unit (map_dvd h.toPunct (map_dvd x d)) (by rw [map_pow, map_pow]; exact u.pow _)

lemma isUnit_x_zPow (s : ℚ≥0) :
    IsUnit (h.toPunct (h.x (AInf.zPow p s))) := h.isUnit_zPow _ h.isUnit_X s

lemma isUnit_y_zPow (s : ℚ≥0) :
    IsUnit (h.toPunct (h.y (AInf.zPow p s))) := h.isUnit_zPow _ h.isUnit_Y s

lemma isUnitL_x_zPow (s : ℚ≥0) :
    IsUnit (h.toLaurent (h.x (AInf.zPow p s))) := (h.isUnit_x_zPow s).map (PComp.of p)

lemma isUnitL_y_zPow (s : ℚ≥0) :
    IsUnit (h.toLaurent (h.y (AInf.zPow p s))) := (h.isUnit_y_zPow s).map (PComp.of p)

lemma nnrat_split {D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E) {s : ℚ≥0} (hs : D + E < s) :
    ∃ t u : ℚ≥0, D < (t : ℝ) ∧ E < (u : ℝ) ∧ s = t + u := by
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show D < s - E by linarith)
  let t : ℚ≥0 := ⟨r, by exact_mod_cast hd.trans hr.le⟩
  have eq : (r : ℝ) = t := by exact_mod_cast (show r = (t : ℚ) from rfl)
  rw [eq] at hr hr'
  have ts : t ≤ s := by exact_mod_cast (show (t : ℝ) ≤ s by linarith)
  refine ⟨t,s-t,hr,?_,(add_tsub_cancel_of_le ts).symm⟩
  rw [← add_tsub_cancel_of_le ts, NNRat.cast_add] at hr'
  linarith

namespace HasPoleBound

variable {h k} {D E : ℝ} {a b : h.Laurent}

lemma mono (ha : h.HasPoleBound D a) (de : D ≤ E) : h.HasPoleBound E a :=
  fun _ hs ↦ ha _ (de.trans_lt hs)

lemma integral (w : h.R) : h.HasPoleBound D (h.toLaurent w) :=
  fun _ _ ↦ ⟨_,map_mul _ _ _⟩

lemma zero : h.HasPoleBound D 0 := by simpa using integral (D := D) (0 : h.R)

lemma add (ha : h.HasPoleBound D a) (hb : h.HasPoleBound D b) :
    h.HasPoleBound D (a+b) := by
  intro s hs
  obtain ⟨x,hx⟩ := ha s hs
  obtain ⟨y,hy⟩ := hb s hs
  exact ⟨x+y,by rw [map_add, hx, hy, mul_add]⟩

lemma neg (ha : h.HasPoleBound D a) : h.HasPoleBound D (-a) := by
  intro s hs
  obtain ⟨x,hx⟩ := ha s hs
  exact ⟨-x,by rw [map_neg, hx, mul_neg]⟩

lemma sum {ι : Type*} {S : Finset ι} {f : ι → h.Laurent}
    (H : ∀ i ∈ S, h.HasPoleBound D (f i)) :
    h.HasPoleBound D (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (H i (by simp)).add (ih (fun j hj ↦ H j (by simp [hj])))

lemma mul_integral (ha : h.HasPoleBound D a) (w : h.R) :
    h.HasPoleBound D (a * h.toLaurent w) := by
  intro s hs
  obtain ⟨x,hx⟩ := ha s hs
  exact ⟨x*w,by rw [map_mul, hx, mul_assoc]⟩

lemma mul (ha : h.HasPoleBound D a) (hb : h.HasPoleBound E b)
    (hd : 0 ≤ D) (he : 0 ≤ E) : h.HasPoleBound (D+E) (a*b) := by
  intro s hs
  obtain ⟨t,u,ht,hu,rfl⟩ := nnrat_split hd he hs
  obtain ⟨x,hx⟩ := ha t ht
  obtain ⟨y,hy⟩ := hb u hu
  exact ⟨x*y,by rw [map_mul, hx, hy, AInf.zPow_add, map_mul, map_mul, mul_mul_mul_comm]⟩

lemma punct (ha : h.HasPoleBound D a) : ∃ b : h.Punct, PComp.of p b = a := by
  obtain ⟨n, hn⟩ := exists_nat_gt D
  obtain ⟨w,hw⟩ := ha n (by simpa)
  obtain ⟨b,hb⟩ := (h.isUnit_x_zPow n).dvd (a := h.toPunct w)
  refine ⟨b,(h.isUnitL_x_zPow n).mul_left_cancel ?_⟩
  rw [← hw, ← of_toPunct, ← map_mul, ← hb]; rfl

lemma res (ha : h.HasPoleBound D a) (le : k ≤ h) :
    k.HasPoleBound D (h.resL k le a) := by
  intro s hs
  obtain ⟨x,hx⟩ := ha s hs
  exact ⟨h.res k le x, by rw [← resL_toLaurent, hx, map_mul, resL_toLaurent, res_x]⟩

lemma align_iff (g : WeilGroup p) :
    (h.align g).HasPoleBound D (h.alignEquivL g a) ↔ h.HasPoleBound D a := by
  unfold HasPoleBound
  apply forall₂_congr; intro s _
  simp only [Set.mem_range]
  rw [← (h.alignEquiv g).exists_congr_right]
  simp [← (h.alignEquivL g).injective.eq_iff]

/-- Pole bound on all powers of the ratio. -/
lemma ratio (hd : h.OnDegree 0) (t : ℚ≥0)
    (e : h.toLaurent (h.x (AInf.zPow p t)) * a = h.toLaurent (h.y (AInf.zPow p t))) :
    h.HasPoleBound (h.height 0) a := by
  intro s hs
  have d : h.x (AInf.zPow p t) ∣ h.x (AInf.zPow p s) * h.y (AInf.zPow p t) := by
    rcases le_total t s with hts|hst
    · apply dvd_mul_of_dvd_left
      rw [← add_tsub_cancel_of_le hts, AInf.zPow_add, map_mul]
      exact dvd_mul_right _ _
    · obtain ⟨u,rfl⟩ := exists_add_of_le hst
      rw [AInf.zPow_add, map_mul]
      apply mul_dvd_mul_left
      rw [← AInf.zPow_add]
      exact h.xy_dvd hd _ _ (by rw [NNRat.cast_add]; linarith)
  obtain ⟨b,db⟩ := d
  exact ⟨b,(h.isUnitL_x_zPow t).mul_left_cancel (by
    rw [← map_mul, ← db, map_mul, ← e, mul_left_comm])⟩

lemma ratio_inv (hd : h.OnDegree 0) (t : ℚ≥0)
    (e : h.toLaurent (h.y (AInf.zPow p t)) * a = h.toLaurent (h.x (AInf.zPow p t))) :
    h.HasPoleBound (h.height 0) a := by
  intro s hs
  obtain ⟨b,d⟩ := h.yx_dvd hd t (s+t) (by rw [NNRat.cast_add]; linarith)
  exact ⟨b,(h.isUnitL_y_zPow t).mul_left_cancel (by
    rw [← map_mul, ← d, AInf.zPow_add, map_mul, map_mul, ← e, mul_left_comm])⟩

end HasPoleBound

end BSD.P3.EdgeProfile

namespace BSD.Common.Hodge.AInf

variable {p : Nat.Primes}

/-- Divisibility modulo p. -/
lemma exists_z_pow_mod (w : AInf p) (hw : red w ≠ 0) :
    ∃ (n : ℕ) (a : AInf p), (p : AInf p) ∣ z p ^ n - w * a := by
  have hlt : Tilt.v (red w).val < ⊤ := (valp_lt_top _).mpr (fun H ↦ hw (Subtype.ext H))
  obtain ⟨v, ev⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
  obtain ⟨n, hn⟩ := exists_nat_gt v
  have d : red w ∣ red (z p ^ n) := by
    rw [← valp_le_iff_dvd p, map_pow, red_z, SubmonoidClass.coe_pow,
      AddValuation.map_pow, v_pFlat, ← ev]
    simpa using (WithTop.coe_le_coe.mpr hn.le)
  obtain ⟨a,e⟩ := d
  exact ⟨n, teich a, by rw [← red_eq_zero, map_sub, map_mul, red_teich, e, sub_self]⟩

/-- Useful also for unary Laurent rings. -/
lemma isUnit_of_z {S : Type*} [CommRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (f : AInf p →+* S) (hz : IsUnit (f (z p))) {w : AInf p} (hw : red w ≠ 0) :
    IsUnit (f w) := by
  obtain ⟨n,a,d⟩ := exists_z_pow_mod w hw
  have mem : f w * f a - f (z p)^n ∈ Ideal.span {(p : S)} := by
    rw [← neg_sub, neg_mem_iff, Ideal.mem_span_singleton]
    simpa using map_dvd f d
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (hz.pow n)
  have u := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _ mem) b
  rw [sub_mul, hb, sub_add_cancel, mul_assoc] at u
  exact isUnit_of_dvd_unit (dvd_mul_right _ _) u

end BSD.Common.Hodge.AInf

namespace BSD.P3.EdgeProfile
open Common.Hodge

variable {p : Nat.Primes} (h : EdgeProfile p) {w : AInf p}

lemma isUnitL_x (hw : AInf.red w ≠ 0) : IsUnit (h.toLaurent (h.x w)) :=
  AInf.isUnit_of_z (h.toLaurent.comp h.x).toRingHom h.isUnit_toLaurent_X hw

lemma isUnitL_y (hw : AInf.red w ≠ 0) : IsUnit (h.toLaurent (h.y w)) :=
  AInf.isUnit_of_z (h.toLaurent.comp h.y).toRingHom h.isUnit_toLaurent_Y hw

end BSD.P3.EdgeProfile

end OAI.NumberTheory.BirchSwinnertonDyer
