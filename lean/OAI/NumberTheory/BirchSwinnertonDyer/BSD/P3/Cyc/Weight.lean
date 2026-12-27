module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Regular

/-!
# Weight estimates

Use unshifted products. To trade depth between axes we repeatedly
replace a meshed parameter on one axis by a factor plus the other
axis's parameter, preserving the weight budget upon deleting the
factor. This works both ways, and also in mixed degrees by scaling
the budget conservatively.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge

variable {p : Nat.Primes} {R : Type*} [CommRing R]

/-- An elementary weight argument. A source term u of weight r+δ
can be written as one of weight r times (multiple of factor +
coefficient of weight δ on target axis). -/
lemma trade {α : Type*} {s : Multiset α} {F : α → R} (φ : TiltInt p →* R)
    {δ C : ℝ} (hp : 0 < δ) (hc : 0 < C)
    (hs : mp s F = 0) (S : ℝ → R → Prop)
    (step : ∀ x ∈ s, ∀ r u, δ ≤ r → S r u →
      ∃ w a b, S (r-δ) w ∧ ↑(δ/C) ≤ v b ∧ u = w * (a * F x + φ b))
    {r d : ℝ} {u : R} {z : TiltInt p}
    (hu : S r u) (hz : v z = ↑d)
    (h : C*d + s.card * δ ≤ r) :
    φ z ∣ u := by
  obtain ⟨n,hn⟩ := exists_lt_nsmul hp r
  rw [nsmul_eq_mul] at hn
  suffices aux : ∀ n t (_ : t ⊆ s) a, a * mp t F = 0 →
      ∀ r u (c : ℝ) (b : TiltInt p), r < (n:ℕ)*δ → S r u → ↑c ≤ v b →
      C*d + t.card * δ ≤ r + C*c → φ z ∣ a * u * φ b by
    simpa using aux n s (fun _ hx => hx) 1 (by rw [one_mul]; exact hs)
      r u 0 1 hn hu (by simp) (by simpa using h)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht a ha r u c b bound su vb e
    rcases t.empty_or_exists_mem with hh|⟨x,hx⟩
    · simp [hh] at ha
      simp [ha]
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one] at e
    by_cases he : d ≤ c
    · apply dvd_mul_of_dvd_right
      apply map_dvd
      rw [← v_le_iff_dvd,hz]
      exact (WithTop.coe_le_coe.mpr he).trans vb
    have hr : δ ≤ r := by
      have := mul_lt_mul_of_pos_left (not_le.mp he) hc
      linarith [show 0 ≤ (t.card:ℝ)*δ by positivity]
    obtain ⟨w,k,y,hw,hy,rfl⟩ := step x (ht hx) _ _ hr su
    cases n with
    | zero => simp at bound; linarith
    | succ n =>
      have bound' : r-δ < (n:ℝ)*δ := by push_cast at bound; linarith
      rw [show a * (w * (k * F x + φ y)) * φ b =
        k * (a * F x * w * φ b) + a * w * φ (b*y) by rw [map_mul]; ring]
      apply dvd_add
      · apply dvd_mul_of_dvd_right
        exact ih n (by omega) t (fun _ hi => ht (Multiset.mem_cons_of_mem hi)) _
          (by rwa [mul_assoc, ← mp_cons]) _ _ _ _ bound' hw vb (by linarith)
      · refine ih n (by omega) _ ht _ ha _ _ _ _ bound' hw (le_v_mul vb hy) ?_
        rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,mul_add C,mul_div_cancel₀ _ hc.ne']
        linarith

private lemma trade_v {α : Type*} {s : Multiset α} {F : α → R} (φ ψ : TiltInt p →* R)
    {δ C : ℝ} (hp : 0 < δ) (hc : 0 < C) (hs : mp s F = 0)
    (step : ∀ x ∈ s, ∃ a b, v a ≤ ↑(C*δ) ∧ ↑(δ/C) ≤ v b ∧ F x ∣ ψ a - φ b)
    {r d : ℝ} {u z : TiltInt p}
    (hu : ↑(C*r) ≤ v u) (hz : v z = ↑d)
    (h : C*d + s.card * δ ≤ r) :
    φ z ∣ ψ u := by
  refine trade φ hp hc hs (fun r w => ∃ a, ↑(C*r) ≤ v a ∧ w = ψ a)
    ?_ ⟨u,hu,rfl⟩ hz h
  rintro x hx r _ er ⟨u,eu,rfl⟩
  obtain ⟨a,b,ha,hb,k,hk⟩ := step x hx
  obtain ⟨c,rfl⟩ := v_le_iff_dvd.mp (ha.trans
    ((WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left er hc.le)).trans eu))
  refine ⟨ψ c,k,b,⟨c,le_v_of_mul ?_ ha,rfl⟩,hb,?_⟩
  · rwa [← mul_add,add_sub_cancel]
  rw [map_mul,mul_comm k, ← hk, sub_add_cancel, mul_comm]

@[expose] def tm (f : AInf p →+* R) : TiltInt p →* R :=
  f.toMonoidHom.comp AInf.teich.toMonoidHom

lemma trade_sample (A : Chart p) (D : Axes p R) (s : Sample p)
    (hs : A.product D false s = 0)
    {C : ℝ} (hc1 : 1 ≤ C)
    (scale_bound : ∀ g ∈ s.labels, 1/C ≤ scale p g.deg ∧ scale p g.deg ≤ C)
    {t d : ℝ} {u z : TiltInt p} (hu : ↑t ≤ v u) (hz : v z = ↑d)
    (h : C*d + s.labels.card * A.beta s.n ≤ t/C) :
    D.x (AInf.teich z) ∣ D.y (AInf.teich u) ∧ D.y (AInf.teich z) ∣ D.x (AInf.teich u) := by
  have hc := zero_lt_one.trans_le hc1
  rw [← mul_div_cancel₀ t hc.ne'] at hu
  have hp := A.beta_pos s.n
  refine ⟨trade_v (tm D.x) (tm D.y) hp hc hs ?_ hu hz h,
    trade_v (tm D.y) (tm D.x) hp hc hs ?_ hu hz h⟩
  · intro g hg
    refine ⟨root s.n A.t, g.hatTilt (root s.n A.t), ?_, ?_, dvd_rfl⟩
    · rw [A.v_root,WithTop.coe_le_coe]
      exact le_mul_of_one_le_left hp.le hc1
    · rw [A.v_hat_root,WithTop.coe_le_coe,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (scale_bound g hg).1 hp.le
  · intro g hg
    refine ⟨g.hatTilt (root s.n A.t), root s.n A.t, ?_, ?_, ?_⟩
    · rw [A.v_hat_root,WithTop.coe_le_coe,mul_comm C]
      exact mul_le_mul_of_nonneg_left (scale_bound g hg).2 hp.le
    · rw [A.v_root,WithTop.coe_le_coe]
      exact div_le_self hp.le hc1
    · rw [← neg_sub, dvd_neg]
      exact dvd_rfl

open Filter Topology MeasureTheory
variable (h : EdgeProfile p)

@[expose] def width := moment h (fun _ => 1)

lemma width_eq (hd : h.OnDegree 0) : width h = h.mass := by
  refine integral_congr_ae (.of_forall fun g => ?_)
  by_cases m : g ∈ h.support
  · simp [rho,hd g m,scale]
  · simp [rho,h.notMem_support.mp m]

lemma tendsto_width (A : Chart p) :
    Tendsto (fun s : Sample p => s.labels.card * A.beta s.n)
      (A.sampling h) (𝓝 (width h)) := by
  have ht : A.GoodTest (fun _ => 1) := ⟨IsLocallyConstant.const _,fun _ _ _ => rfl⟩
  simpa [Chart.emp,ms_const,mul_comm,width] using A.test h ht

structure Fits (C : ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ g ∈ h.support, 1/C ≤ scale p g.deg ∧ scale p g.deg ≤ C

lemma fits_one (hd : h.OnDegree 0) : Fits h 1 :=
  ⟨le_rfl,fun g hg => by simp [hd g hg,scale]⟩

lemma exists_fits : ∃ C, Fits h C := by
  let f (d : ℤ) := max (1 / scale p d) (scale p d)
  obtain ⟨c,hc⟩ := (h.degrees.finite_toSet.image f).bddAbove
  refine ⟨max 1 c,le_max_left _ _,fun g hg => ?_⟩
  have hf := max_le_iff.mp (show f g.deg ≤ max 1 c from
    (hc ⟨_,h.mem_degrees.mpr ⟨g,hg,rfl⟩,rfl⟩).trans (le_max_right ..))
  exact ⟨(div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' (scale_pos _)).mp hf.1),hf.2⟩


variable {u z : TiltInt p} {t d C : ℝ}

private lemma trade_stage (hf : Fits h C)
    (hu : ↑t ≤ v u) (hz : v z = ↑d) (he : C*d + width h < t/C)
    (i : (basis h).Stage) :
    (L h).π i (h.x (AInf.teich z)) ∣ (L h).π i (h.y (AInf.teich u)) ∧
    (L h).π i (h.y (AInf.teich z)) ∣ (L h).π i (h.x (AInf.teich u)) := by
  obtain ⟨A,ha⟩ := (Chart.stable_profile h).exists
  have hw := ((tendsto_width h A).const_add (C*d)).eventually (ge_mem_nhds he)
  obtain ⟨s,hs,hw,hp⟩ := ((A.eventually_on h).and
    (hw.and (i.openIdeal.falls_self A ha))).exists
  rw [pi_x,pi_y,pi_y,pi_x]
  refine trade_sample A ((amb p).map i.q) s ?_ hf.one
    (fun g hg => hf.bound g (hs g hg)) hu hz hw
  rw [← A.map_product,i.zero_iff]
  exact hp _

lemma v_pFlat_pow (p : Nat.Primes) (n : ℕ) :
    v (pFlat p ^ n) = ↑(n : ℝ) := by simp

lemma emb_x_teich (hz : v z = ↑d) : (L h).Embedded (h.x (AInf.teich z)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt d
  have div : z ∣ pFlat p ^ n := by
    rw [← v_le_iff_dvd,hz,v_pFlat_pow]
    exact WithTop.coe_le_coe.mpr hn.le
  refine ((emb_X h).pow n).of_dvd fun i => map_dvd _ ?_
  simpa [EdgeProfile.X,AInf.z] using map_dvd h.x (map_dvd AInf.teich div)

private lemma trade_power (hz : v z = ↑d) :
    ∃ n : ℕ, ∀ i,
      (L h).π i (h.x (AInf.teich z)) ∣ (L h).π i (h.Y ^ n) ∧
      (L h).π i (h.y (AInf.teich z)) ∣ (L h).π i (h.X ^ n) := by
  obtain ⟨C,hf⟩ := exists_fits h
  obtain ⟨n,hn⟩ := exists_nat_gt ((C*d + width h)*C)
  refine ⟨n,fun i => ?_⟩
  simpa only [map_pow,EdgeProfile.Y,EdgeProfile.X,AInf.z] using
    trade_stage h hf (v_pFlat_pow p n).ge hz ((lt_div_iff₀ (zero_lt_one.trans_le hf.one)).mpr hn) i

lemma emb_y_teich (hz : v z = ↑d) : (L h).Embedded (h.y (AInf.teich z)) :=
  let ⟨n,hn⟩ := trade_power h hz
  ((emb_X h).pow n).of_dvd (fun i => (hn i).2)

lemma X_dvd_pow_Y : ∃ n : ℕ, h.X ∣ h.Y^n :=
  let ⟨n,hn⟩ := trade_power h (d := 1) v_pFlat
  ⟨n,(emb_X h).dvd (fun i => (hn i).1)⟩

lemma Y_dvd_pow_X : ∃ n : ℕ, h.Y ∣ h.X^n :=
  let ⟨n,hn⟩ := trade_power h (d := 1) v_pFlat
  ⟨n,(emb_y_teich h (d := 1) v_pFlat).dvd (fun i => (hn i).2)⟩

lemma trade_inertia (hd : h.OnDegree 0) (hu : ↑t ≤ v u) (hz : v z = ↑d)
    (he : d + h.mass < t) :
    h.x (AInf.teich z) ∣ h.y (AInf.teich u) ∧
    h.y (AInf.teich z) ∣ h.x (AInf.teich u) :=
  let H := trade_stage h (fits_one h hd) hu hz (by simpa [width_eq h hd])
  ⟨(emb_x_teich h hz).dvd (fun i => (H i).1), (emb_y_teich h hz).dvd (fun i => (H i).2)⟩

lemma trade_z (hd : h.OnDegree 0) (s t : ℚ≥0) (hst : (s : ℝ) + h.height 0 < t) :
    h.x (AInf.zPow p s) ∣ h.y (AInf.zPow p t) ∧
    h.y (AInf.zPow p s) ∣ h.x (AInf.zPow p t) := by
  have le : h.mass ≤ h.height 0 := by
    simpa using EdgeProfile.mass_mono hd.le_constant
  exact trade_inertia h hd (v_pFlatPow t).ge (v_pFlatPow s) (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
