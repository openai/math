module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Adding angle responses

Reflecting proof, ADS isynth. Elementary closure properties:
`Clean` is midpoint convex and insensitive to `Lint` perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Zoom]

variable {ℓ : K} {q q' : K → K → K} {ρ ρ' : KS2 → K}

/-- Band description accurate up to an error tiny in longitude Lipschitz norm. -/
structure Pastiche (ℓ : K) (q : K → K → K) (ρ : KS2 → K) : Prop where
  lifts : Lifts ρ
  support (x : KS2) : ρ x ≠ 0 → |x.1 2| ≤ 1/2
  lip : ∃ T, High 0 T ∧ ∀ y, Lip (T / weight y) (band ρ ℓ y - q y)

private theorem lip_add {s t : K} {b c : K → K} (h : Lip s b) (g : Lip t c) :
    Lip (s+t) (b+c) := by
  refine ⟨fun φ => (abs_add_le ..).trans (add_le_add (h.value φ) (g.value φ)), ?_⟩
  intro φ a
  simpa only [Pi.add_apply, add_sub_add_comm, add_mul] using
    (abs_add_le ..).trans (add_le_add (h.diff φ a) (g.diff φ a))

private theorem lip_smul {s : K} {b : K → K} (h : Lip s b) (k : K) :
    Lip (|k| * s) (k • b) := by
  constructor
  · intro φ
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
      mul_le_mul_of_nonneg_left (h.value φ) (abs_nonneg k)
  intro φ a
  simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left (h.diff φ a) (abs_nonneg k)

private theorem band_add (y : K) : band (ρ+ρ') ℓ y = band ρ ℓ y + band ρ' ℓ y := by
  funext φ
  exact mul_add ..

private theorem band_smul (a y : K) : band (a • ρ) ℓ y = a • band ρ ℓ y := by
  funext φ
  exact mul_left_comm ..

theorem Pastiche.add (h : Pastiche ℓ q ρ) (k : Pastiche ℓ q' ρ') :
    Pastiche ℓ (q + q') (ρ + ρ') := by
  refine ⟨h.lifts.add k.lifts, ?_, ?_⟩
  · intro x hx
    by_cases e : ρ x = 0
    · exact k.support x (by simpa [e] using hx)
    · exact h.support x e
  obtain ⟨s, hs, hs'⟩ := h.lip
  obtain ⟨t, ht, ht'⟩ := k.lip
  refine ⟨s+t, hs.add ht, fun y => ?_⟩
  rw [band_add, Pi.add_apply, add_sub_add_comm, add_div]
  exact lip_add (hs' y) (ht' y)

theorem Pastiche.smul (h : Pastiche ℓ q ρ) {a : K} (ha : Price 0 a) :
    Pastiche ℓ (a • q) (a • ρ) := by
  refine ⟨(LiftsOn.const a).smul h.lifts, fun x hx => ?_, ?_⟩
  · exact h.support x (fun e => hx (by simp [e]))
  obtain ⟨s, hs, hs'⟩ := h.lip
  refine ⟨|a| * s, by simpa using ha.abs.mul_high hs, fun y => ?_⟩
  rw [band_smul, Pi.smul_apply, ← smul_sub, mul_div_assoc]
  exact lip_smul (hs' y) _

theorem pastiche_zero : Pastiche ℓ 0 ρ ↔ Lint ℓ ρ := by
  constructor
  · intro h
    exact ⟨h.lifts, h.support, by simpa only [Pi.zero_apply, sub_zero] using h.lip⟩
  · intro h
    exact ⟨h.lifts, h.support, by simpa only [Pi.zero_apply, sub_zero] using h.lip⟩

theorem Lint.add (h : Lint ℓ ρ) (k : Lint ℓ ρ') : Lint ℓ (ρ + ρ') :=
  pastiche_zero.mp (zero_add (0 : K → K → K) ▸
    (pastiche_zero.mpr h).add (pastiche_zero.mpr k))

private theorem sq_mid (a b : K) :
    ((1/2)*(a+b))^2 ≤ (1/2)*(a^2+b^2) := by
  apply sub_nonneg.mp
  convert sq_nonneg ((a-b)/2) using 1
  ring

private theorem zyg_step [IntegrationTheory] [GenericTheory] {T : K} {f g : K → K}
    (hf : Lifts f) (hg : Lifts g)
    (a : (∫ᶻ x in 0..(2*K.pi), f x ^ 2) ≤ T)
    (b : (∫ᶻ x in 0..(2*K.pi), g x ^ 2) ≤ T) :
    (∫ᶻ x in 0..(2*K.pi), ((1/2)*(f x+g x))^2) ≤ T := by
  have := boxZ_pos_of_le (a := (0 : K)) (b := 2*K.pi)
    (by exact fun _ => mul_nonneg (by norm_num) K.pi_pos.le)
  have k : 0 ≤ (1/2 : K) := by norm_num
  calc
    _ ≤ ∫ᶻ x in 0..(2*K.pi), (1/2 : K) • (f x ^ 2 + g x ^ 2) :=
      integralZ_mono
        ((((LiftsOn.const _).mul (hf.add hg)).pow _).mono (Set.subset_univ _)).integrableZ
        (((LiftsOn.const _).smul ((hf.pow _).add (hg.pow _))).mono (Set.subset_univ _)).integrableZ
        (fun _ _ => sq_mid ..)
    _ ≤ (1/2)*(T+T) := by
      rw [integralZ_smul, integralZ_add]
      exact mul_le_mul_of_nonneg_left (add_le_add a b) k
    _ = T := by ring

theorem Zyg.mid [IntegrationTheory] [GenericTheory] {T : K} {f g : K → K}
    (hf : Zyg T f) (hg : Zyg T g) (lf : Lifts f) (lg : Lifts g) :
    Zyg T ((1/2 : K) • (f + g)) := by
  constructor
  · intro φ
    have k : 0 ≤ (1/2 : K) := by norm_num
    rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, abs_of_nonneg k]
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) k).trans
    exact (mul_le_mul_of_nonneg_left (add_le_add (hf.value _) (hg.value _)) k).trans
      (le_of_eq (by ring))
  intro h hp hle
  let Δ := fun (b : K → K) φ => b (φ+h) - 2*b φ + b (φ-h)
  have lift {b} (l : Lifts b) : Lifts (Δ b) :=
    (((LiftsOn.id.add (.const h)).post l).sub ((LiftsOn.const (2 : K)).mul l)).add
      ((LiftsOn.id.sub (.const h)).post l)
  refine (le_of_eq (integralZ_congr ?_)).trans
    (zyg_step (lift lf) (lift lg) (hf.diff h hp hle) (hg.diff h hp hle))
  intro φ _
  apply congrArg (· ^ 2)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Δ]
  ring

private theorem lifts_band (ℓ : K) (h : Lifts ρ) : Lifts (Function.uncurry (band ρ ℓ)) := by
  have l : Lifts (Function.uncurry KS2.longitude) :=
    ⟨Function.uncurry S2.longitude, fun _ _ _ h => h.fst.longitude h.snd⟩
  exact (LiftsOn.const (ℓ/2)).mul
    (((LiftsOn.id.snd.pair ((LiftsOn.const ℓ).mul LiftsOn.id.fst)).post l).post h)

private theorem lifts_marginal [IntegrationTheory] [GenericTheory] (ℓ : K) (h : Lifts ρ)
    (hs : ∀ x, ρ x ≠ 0 → |x.1 2| ≤ 1/2) : Lifts (marginal ρ ℓ) := by
  refine LiftsOn.integralZ ((LiftsOn.id.snd.pair LiftsOn.id.fst).post (lifts_band ℓ h)) ?_
  refine ⟨_, (boxZ (- (1 / |ℓ|)) (1 / |ℓ|)).compact_set, ?_, ?_⟩
  · rw [volumeZ_set]
    exact Set.subset_univ _
  intro φ _ y _ hy
  change _ * ρ (KS2.longitude φ (ℓ*y)) ≠ 0 at hy
  obtain ⟨hn, hr⟩ := mul_ne_zero_iff.mp hy
  have hn' : 0 < |ℓ| := abs_pos.mpr (fun e => hn (by simp [e]))
  obtain ⟨ha, hb⟩ := abs_le.mp (hs _ hr)
  rw [KS2.longitude_val'] at ha hb
  change _ ≤ min 1 (max (-1) (ℓ*y)) at ha
  change min 1 (max (-1) (ℓ*y)) ≤ _ at hb
  have hlo := (le_max_iff.mp (le_min_iff.mp ha).2).resolve_left (by norm_num)
  have hhi := (max_le_iff.mp ((min_le_iff.mp hb).resolve_left (by norm_num))).2
  have b : |y| ≤ 1 / |ℓ| := by
    rw [le_div_iff₀ hn', mul_comm, ← abs_mul]
    exact (abs_le.mpr ⟨hlo, hhi⟩).trans (by norm_num)
  rw [boxZ_set_k]
  exact Set.Icc_subset_uIcc (abs_le.mp b)

section

variable [KmanTheory] [ArcTheory]

private theorem kr_mid (i) (h : SmoothZ ρ Set.univ) (g : SmoothZ ρ' Set.univ) :
    kRderiv i ((1/2 : K) • (ρ+ρ')) = (1/2 : K) • (kRderiv i ρ + kRderiv i ρ') := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, g⟩ := g
  funext x
  exact ((((h.hol x trivial).has_kRderiv i).add
    ((g.hol x trivial).has_kRderiv i)).const_smul _).difZ

omit [ArcTheory] in
private theorem smooth_scaled (ℓ) (h : SmoothZ ρ Set.univ) :
    SmoothZ (scaledLap ℓ ρ) Set.univ := by
  apply SmoothZ.smul (.const _)
  unfold KS2.lap
  rw [show (∑ i, kRderiv i (kRderiv i ρ)) =
      fun x => ∑ i, kRderiv i (kRderiv i ρ) x by funext; rw [Finset.sum_apply]]
  exact SmoothZ.sum (fun i _ => (h.op (kRderiv i)).op (kRderiv i))

private theorem scaled_mid (ℓ) (h : SmoothZ ρ Set.univ) (g : SmoothZ ρ' Set.univ) :
    scaledLap ℓ ((1/2 : K) • (ρ+ρ')) = (1/2 : K) • (scaledLap ℓ ρ + scaledLap ℓ ρ') := by
  have t i := kr_mid i (h.op (kRderiv i)) (g.op (kRderiv i))
  unfold scaledLap KS2.lap
  simp_rw [fun i => kr_mid i h g, t]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, smul_comm, ← smul_add]

omit [ArcTheory] in
private theorem smooth_iter (ℓ) (h : SmoothZ ρ Set.univ) (k : ℕ) :
    SmoothZ ((scaledLap ℓ)^[k] ρ) Set.univ := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact smooth_scaled _ ih

private theorem iter_mid (ℓ) (h : SmoothZ ρ Set.univ) (g : SmoothZ ρ' Set.univ) (k : ℕ) :
    (scaledLap ℓ)^[k] ((1/2 : K) • (ρ+ρ')) =
      (1/2 : K) • ((scaledLap ℓ)^[k] ρ + (scaledLap ℓ)^[k] ρ') := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact scaled_mid _ (smooth_iter _ h k) (smooth_iter _ g k)

end

variable [Request] [Design] {sat : Bool} {vert : K} {B : KS2 → K}

theorem Clean.lint (h : Clean sat ℓ vert B ρ) (k : Lint ℓ ρ') :
    Clean sat ℓ vert B (ρ + ρ') := by
  obtain ⟨C,D,hc,hd,rfl⟩ := h
  exact ⟨C, D+ρ', hc, hd.add k, add_assoc ..⟩

variable [KmanTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem Veil.mid (h : Veil sat ℓ vert ρ) (g : Veil sat ℓ vert ρ') :
    Veil sat ℓ vert ((1/2 : K) • (ρ + ρ')) := by
  have t := iter_mid ℓ h.smooth g.smooth
  refine ⟨(SmoothZ.const _).smul (h.smooth.add g.smooth), ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases e : ρ x = 0
    · exact g.support x (fun r => hx (by simp [e, r]))
    · exact h.support x e
  · intro k y
    rw [t, band_smul, band_add]
    apply (h.zyg k y).mid (g.zyg k y)
    · exact ((LiftsOn.const y).pair .id).post
        (lifts_band _ (smooth_iter ℓ h.smooth k).liftsOn)
    · exact ((LiftsOn.const y).pair .id).post
        (lifts_band _ (smooth_iter ℓ g.smooth k).liftsOn)
  · intro hv k y φ
    rw [t, band_smul, band_add]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [h.zonal hv k y φ, g.zonal hv k y φ]
  · intro he
    have : marginal ((1/2 : K) • (ρ+ρ')) ℓ =
        (1/2 : K) • (marginal ρ ℓ + marginal ρ' ℓ) := by
      funext φ
      simp_rw [marginal, band_smul, band_add, Pi.smul_apply, Pi.add_apply]
      rw [integralZ_smul, integralZ_add]
      rfl
    rw [this]
    exact (h.ordinary he).mid (g.ordinary he)
      (lifts_marginal _ h.smooth.liftsOn h.support)
      (lifts_marginal _ g.smooth.liftsOn g.support)

theorem Clean.mid (h : Clean sat ℓ vert B ρ) (k : Clean sat ℓ vert B ρ') :
    Clean sat ℓ vert B ((1/2 : K) • (ρ+ρ')) := by
  obtain ⟨C,D,hc,hd,rfl⟩ := h
  obtain ⟨C',D',hc',hd',rfl⟩ := k
  refine ⟨_, (1/2 : K) • (D+D'), hc.mid hc', ?_, ?_⟩
  · have p : Price 0 (1/2 : K) := by simpa [map_ofNat] using Price.real (1/2)
    simpa only [smul_zero, pastiche_zero] using (pastiche_zero.mpr (hd.add hd')).smul p
  · module

/-- One at a time is sufficient for checking additive closure,
provided we can double the individual correction sizes repeatedly. -/
theorem Clean.shift {ι : Type*} {s : Finset ι} {f : ι → KS2 → K} (h : Clean sat ℓ vert B ρ)
    (hcor : ∀ i ∈ s, ∀ n : ℕ, Clean sat ℓ vert B (ρ + (n : K) • f i)) :
    Clean sat ℓ vert B (ρ + ∑ i ∈ s, f i) := by
  classical
  suffices ∀ n : ℕ, Clean sat ℓ vert B (ρ + (n : K) • ∑ i ∈ s, f i) from
    by simpa only [Nat.cast_one, one_smul] using this 1
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    intro n
    rw [Finset.sum_insert hi]
    convert (hcor i (by simp) (2*n)).mid
      (ih (fun j hj => hcor j (by simp [hj])) (2*n)) using 1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    module

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle
