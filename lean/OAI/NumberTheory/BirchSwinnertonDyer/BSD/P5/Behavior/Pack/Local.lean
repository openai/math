module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Loud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Disk estimates for restored factors

For individual factors, reduce to disks at zero by periodicity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Pack

open Common P3.Potential MeasureTheory Filter Set Metric Real Function

variable {f g : ℂ → ℝ}

@[expose] def vol (f : ℂ → ℝ) (S : Set ℂ) := ∑ᶠ z ∈ S, |residue f z|
@[expose] def area (f : ℂ → ℝ) (S : Set ℂ) := ∫ z in S, |f z|
@[expose] def count (f : ℂ → ℝ) (S : Set ℂ) := ((S ∩ support (residue f)).ncard : ℝ)

variable {S T : Set ℂ}

lemma vol_mono (h : Atomic f) (s : IsCompact S) (t : IsCompact T) (st : S ⊆ T) :
    vol f S ≤ vol f T := by
  rw [vol, vol, ← h.total_atoms s (subset_univ _), ← h.total_atoms t (subset_univ _)]
  exact measureReal_mono st (h.atoms_finite.total t (subset_univ _)).ne

lemma area_mono (h : Atomic f) (t : IsCompact T) (st : S ⊆ T) :
    area f S ≤ area f T :=
  setIntegral_mono_set (h.locallyIntegrable.integrableOn_isCompact t).abs
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => @st _)

lemma count_mono (h : Atomic f) (t : IsCompact T) (st : S ⊆ T) :
    count f S ≤ count f T :=
  Nat.cast_le.mpr (ncard_le_ncard (inter_subset_inter_left _ st)
    (h.finite_residues t (subset_univ _)))

lemma vol_add (h : Atomic f) (k : Atomic g) (s : IsCompact S) :
    vol (f+g) S ≤ vol f S + vol g S := by
  have hu := subset_univ S
  refine (((h.hasCurvature isOpen_univ).add
    (k.hasCurvature isOpen_univ)).le_total (h.add k) s hu).trans ?_
  rw [Mass.total_add, measureReal_add_apply
      (h.atoms_finite.total s hu).ne (k.atoms_finite.total s hu).ne,
    h.total_atoms s hu, k.total_atoms s hu]
  exact le_rfl

lemma area_add (h : Atomic f) (k : Atomic g) (s : IsCompact S) :
    area (f+g) S ≤ area f S + area g S := by
  have fi := h.locallyIntegrable.integrableOn_isCompact s
  have gi := k.locallyIntegrable.integrableOn_isCompact s
  unfold area
  rw [← integral_add fi.abs gi.abs]
  exact integral_mono (fi.add gi).abs (fi.abs.add gi.abs) (fun _ => abs_add_le ..)

lemma count_add (h : Atomic f) (k : Atomic g) (s : IsCompact S) :
    count (f+g) S ≤ count f S + count g S := by
  rw [count,count,count, ← Nat.cast_add, Nat.cast_le]
  refine (ncard_le_ncard ?_ ((h.finite_residues s (subset_univ _)).union
    (k.finite_residues s (subset_univ _)))).trans (ncard_union_le ..)
  rw [← inter_union_distrib_left]
  rintro z ⟨hz,hz'⟩
  refine ⟨hz,?_⟩
  simp only [mem_union, mem_support] at *
  rw [(h.at_point z).residue_add (k.at_point z)] at hz'
  contrapose! hz'
  rw [hz'.1,hz'.2,add_zero]

lemma vol_smul (h : Atomic f) (a : ℝ) : vol (a • f) S = |a| * vol f S := by
  simp [vol, mul_finsum_mem, fun z => (h.at_point z).residue_smul a, abs_mul]

lemma area_smul (a : ℝ) : area (a • f) S = |a| * area f S := by
  simp [area, abs_mul,integral_const_mul]

lemma count_smul (h : Atomic f) (a : ℝ) (s : IsCompact S) :
    count (a • f) S ≤ count f S := by
  refine Nat.cast_le.mpr (ncard_le_ncard ?_ (h.finite_residues s (subset_univ _)))
  rintro z ⟨hz,hz'⟩
  exact ⟨hz, fun e => hz' (by rw [(h.at_point z).residue_smul,e,mul_zero])⟩

@[expose] def height (y : ℝ) := 1 + log (2+|y|)
@[expose] def threshold (y : ℝ) := 1 + log (height y)

lemma height_ge (y : ℝ) : 1 ≤ height y :=
  le_add_of_nonneg_right (log_nonneg (by linarith [abs_nonneg y]))

lemma threshold_ge (y : ℝ) : 1 ≤ threshold y :=
  le_add_of_nonneg_right (log_nonneg (height_ge _))

private lemma both {C D R x : ℝ} {d e : ℕ} (hc : 1 ≤ C) (hd : 1 ≤ D) (hx : 1 ≤ x)
    (hR : (C+D) * x^max d e ≤ R) : C * x^d ≤ R ∧ D * x^e ≤ R :=
  ⟨le_trans (by gcongr; linarith; exact le_max_left ..) hR,
    le_trans (by gcongr; linarith; exact le_max_right ..) hR⟩

lemma full_add (h : Full f) (k : Full g) : Full (f+g) := by
  refine ⟨h.atomic.add k.atomic, ?_, ?_⟩
  · obtain ⟨d,C,hc,fv⟩ := h.loud
    obtain ⟨e,D,hd,gv⟩ := k.loud
    refine ⟨max d e,C+D, by linarith, ?_⟩
    intro y R hr
    obtain ⟨hR,hR'⟩ := both hc hd (threshold_ge y) hr
    have s := isCompact_closedBall (Complex.I * y) R
    simp only [add_mul]
    exact ⟨(vol_add h.atomic k.atomic s).trans (add_le_add (fv y R hR).1 (gv y R hR').1),
      (area_add h.atomic k.atomic s).trans (add_le_add (fv y R hR).2 (gv y R hR').2)⟩
  · obtain ⟨d,C,hc,fv⟩ := h.cubic
    obtain ⟨e,D,hd,gv⟩ := k.cubic
    refine ⟨max d e,C+D, by linarith, ?_⟩
    intro y R hr
    obtain ⟨hR,hR'⟩ := both hc hd (height_ge y) hr
    rw [add_mul]
    exact (count_add h.atomic k.atomic (isCompact_closedBall ..)).trans
      (add_le_add (fv y R hR) (gv y R hR'))

lemma full_smul (h : Full f) (a : ℝ) : Full (a • f) := by
  refine ⟨h.atomic.smul a, ?_, ?_⟩
  · obtain ⟨d,C,hc,fv⟩ := h.loud
    have le : C ≤ max |a| 1 * C := le_mul_of_one_le_left (by positivity) (le_max_right ..)
    refine ⟨d,max |a| 1 * C,hc.trans le, ?_⟩
    intro y R hR
    have th := threshold_ge y
    obtain ⟨v,w⟩ := fv y R ((mul_le_mul_of_nonneg_right le
      (by positivity : 0 ≤ threshold y ^ d)).trans hR)
    constructor
    · change vol .. ≤ _
      rw [vol_smul h.atomic, mul_assoc (max _ _), mul_assoc (max _ _)]
      exact mul_le_mul (le_max_left ..) v
        (finsum_nonneg fun _ => finsum_nonneg fun _ => abs_nonneg _) (by positivity)
    · change area .. ≤ _
      rw [area_smul, mul_assoc (max _ _), mul_assoc (max _ _)]
      exact mul_le_mul (le_max_left ..) w
        (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  · obtain ⟨d,C,hc,fv⟩ := h.cubic
    exact ⟨d,C,hc,fun y R hR =>
      (count_smul h.atomic a (isCompact_closedBall ..)).trans (fv y R hR)⟩

lemma full_neg (h : Full f) : Full (-f) := by simpa using full_smul h (-1)

lemma full_sub (h : Full f) (k : Full g) : Full (f-g) := by
  rw [sub_eq_add_neg]
  exact full_add h (full_neg k)

lemma full_congr (h : Full f) (e : f =ᵐ[volume] g) : Full g := by
  refine ⟨h.atomic.ae_congr e, ?_, ?_⟩
  · obtain ⟨d,C,hc,fv⟩ := h.loud
    refine ⟨d,C,hc, ?_⟩
    intro y R hR
    rw [← h.atomic.residue_eq e, ← integral_congr_ae (ae_restrict_of_ae
      (show (fun z => |f z|) =ᵐ[volume] fun z => |g z| from
        e.mono fun _ hw => congrArg abs hw))]
    exact fv y R hR
  · rw [DiscsCubic, ← h.atomic.residue_eq e]
    exact h.cubic

variable {t : ℝ}

private lemma period_shift (h : Atomic f) (ht : 0 < t)
    (pf : Periodic f (Complex.I * t))
    (pg : Periodic (residue f) (Complex.I * t)) (y R : ℝ) (hr : t ≤ R) :
    vol f (closedBall (Complex.I * y) R) ≤ vol f (closedBall 0 (2*R)) ∧
    area f (closedBall (Complex.I * y) R) ≤ area f (closedBall 0 (2*R)) ∧
    count f (closedBall (Complex.I * y) R) ≤ count f (closedBall 0 (2*R)) := by
  let w := ⌊y/t⌋ • (Complex.I * t)
  have hyw : ‖Complex.I * y - w‖ ≤ R := by
    rw [show Complex.I * y - w = Complex.I * ↑(y - ⌊y/t⌋ * t) by
      dsimp [w]
      rw [zsmul_eq_mul]; push_cast; ring]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      norm_of_nonneg (Int.sub_floor_div_mul_nonneg y ht)]
    exact (Int.sub_floor_div_mul_lt y ht).le.trans hr
  have sub : (· - w) '' closedBall (Complex.I * y) R ⊆ closedBall 0 (2*R) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall_zero_iff, two_mul, ← dist_eq_norm]
    exact (dist_triangle _ _ _).trans (add_le_add hz (by rwa [dist_eq_norm]))
  have emb : MeasurableEmbedding (· - w) := (Homeomorph.subRight w).measurableEmbedding
  have ic := isCompact_closedBall (0:ℂ) (2*R)
  refine ⟨le_trans ?_ (vol_mono h ((isCompact_closedBall ..).image
      (by fun_prop)) ic sub),
    le_trans ?_ (area_mono h ic sub), le_trans ?_ (count_mono h ic sub)⟩
  · rw [vol, vol, finsum_mem_image emb.injective.injOn]
    simp only [w, pg.sub_zsmul_eq, le_refl]
  · rw [area, area, (measurePreserving_sub_right volume w).setIntegral_image_emb emb]
    simp only [w, pf.sub_zsmul_eq, le_refl]
  · have e : (· - w) ⁻¹' support (residue f) = support (residue f) := by
      ext; simp only [mem_preimage, mem_support, w, pg.sub_zsmul_eq]
    rw [count, count, ← image_inter_preimage, emb.injective.injOn.ncard_image,e]

private lemma doubled {v : ℝ → ℝ} {n : ℕ}
    (h : Asymptotics.IsBigO atTop v (fun R => R^n)) :
    ∃ A : ℝ, ∀ R, A ≤ R → v (2*R) ≤ A * R^n := by
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨B,hB⟩ := eventually_atTop.mp hC
  refine ⟨max (max B 0) (C*2^n), fun R hr => ?_⟩
  obtain ⟨⟨b,r⟩,c⟩ := show (B ≤ R ∧ 0 ≤ R) ∧ C*2^n ≤ R by simpa using hr
  have hr := hB (2*R) (by linarith)
  rw [norm_of_nonneg (by positivity : 0 ≤ (2*R)^n), mul_pow, ← mul_assoc] at hr
  exact (le_abs_self _).trans (hr.trans (by gcongr; exact le_max_right ..))

lemma full_periodic (h : FiniteGrowth f) (ht : 0 < t)
    (pf : Periodic f (Complex.I * t))
    (pg : Periodic (residue f) (Complex.I * t)) : Full f := by
  refine ⟨h.atomic, ?_, ?_⟩
  · obtain ⟨A,hA⟩ := doubled (h.toDiskQuadratic.residue_mass h.atomic)
    obtain ⟨B,hB⟩ := doubled h.growth
    let C := max 1 (max t (max A B))
    have hc : 1 ≤ C := le_max_left ..
    have ⟨tC,aC,bC⟩ : t ≤ C ∧ A ≤ C ∧ B ≤ C := by simpa using
      (show max t (max A B) ≤ C from le_max_right ..)
    refine ⟨0,C,hc,fun y R hr => ?_⟩
    rw [pow_zero,mul_one] at hr
    obtain ⟨v,w,-⟩ := period_shift h.atomic ht pf pg y R (tC.trans hr)
    have r := hc.trans hr
    have x : R ≤ R + (1 + log (2+|y|)) :=
      le_add_of_nonneg_right (zero_le_one.trans (height_ge y))
    refine ⟨(v.trans (hA R (aC.trans hr))).trans ?_, (w.trans (hB R (bC.trans hr))).trans ?_⟩
    · rw [sq, ← mul_assoc]
      exact mul_le_mul (by gcongr) x (by positivity) (by positivity)
    · rw [pow_succ, ← mul_assoc]
      exact mul_le_mul (by gcongr) x (by positivity) (by positivity)
  · obtain ⟨D,hD⟩ := doubled h.cubic.count
    refine ⟨0,max 1 (max t D),le_max_left ..,fun y R hr => ?_⟩
    have ⟨r,tR,dR⟩ : 1 ≤ R ∧ t ≤ R ∧ D ≤ R := by simpa using hr
    exact ((period_shift h.atomic ht pf pg y R tR).2.2.trans (hD R dR)).trans
      (by gcongr; exact le_max_of_le_right (le_max_right ..))

lemma full_zero : Full 0 :=
  full_periodic .zero one_pos (fun _ => rfl) fun _ => by simp [AtomicAt.residue_zero]

variable {ι : Type} [Euler.Base ι] {E : Euler ι} {σ : ℝ}

lemma full_local (v : ι) (h : (E v).Monic) : Full (fun z => log ‖E.D v z‖) := by
  let t := 2 * π / log (Euler.q v)
  have hv := Euler.log_q_pos v
  have ht : 0 < t := by unfold t; positivity
  have hp : Periodic (E.D v) (Complex.I * t) := by
    intro z
    have he : (log (Euler.q v) : ℂ) * -(z+Complex.I*t) =
        ↑(log (Euler.q v)) * -z - 2 * π * Complex.I := by
      dsimp [t]
      have : (log (Euler.q v) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp
      ring
    rw [Euler.D, Euler.D, Euler.q_cpow, Euler.q_cpow, he, Complex.exp_periodic.sub_eq]
  refine full_periodic (D_growth v h).1 ht (hp.comp (fun w => log ‖w‖)) ?_
  intro z
  have hm := meromorphicOrderAt_comp_of_deriv_ne_zero (f := E.D v)
    (show AnalyticAt ℂ (· + Complex.I * t) z by fun_prop) (by simp)
  rw [show E.D v ∘ (· + Complex.I * t) = _ from funext hp] at hm
  rw [residue_log_norm (E.analyticAt_D _ _).meromorphicAt,
    residue_log_norm (E.analyticAt_D _ _).meromorphicAt, hm]

lemma full_euler (h : E.Good σ) (S : Finset ι) : Full (fun z => log ‖E.DS S z‖) := by
  classical
  have nz (S) : ∀ᵐ z ∂volume, E.DS S z ≠ 0 := by
    rw [← Measure.restrict_univ (μ := volume)]
    apply ae_restrict_le_codiscreteWithin MeasurableSet.univ
    exact AnalyticOnNhd.preimage_zero_mem_codiscreteWithin (fun _ _ => E.analyticAt_DS S _)
      (h.DS_ne_zero (z := σ + 1) (by simp) S) (mem_univ _) isConnected_univ
  induction S using Finset.induction_on with
  | empty => simpa [Euler.DS] using! full_zero
  | @insert v S hv ih =>
    refine full_congr (full_add (full_local v (h.monic v)) ih) ?_
    filter_upwards [nz (insert v S)] with z hz
    rw [E.DS_insert hv] at hz ⊢
    rw [norm_mul, log_mul
      (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hz))
      (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hz))]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Pack
