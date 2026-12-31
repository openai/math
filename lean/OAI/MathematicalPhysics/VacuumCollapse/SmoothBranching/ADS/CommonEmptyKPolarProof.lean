module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Regularity in exponential coordinates at zoom scale

To pass through the axis, use the real smooth germ and transfer on
the width-zero disc there. Away from it we can exploit exact price of
the radius (which also handles large arguments: exponentiation
of an arbitrarily large vector, or logging near the antipode).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

open Set ZoomCalc Ultra
open scoped Topology ContDiff

section
variable [Zoom]

lemma rateZ_of_real
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {a : A} {x : R} {f : R → S} (h : ContDiffAt ℝ ∞ f x) (hx : Reads a x) :
    RateZ f (disc 0 a) 0 0 := by
  intro b hb y hy n
  have hn : Near (𝓝 x) y := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    have g := (hy.sub hx).high_norm_iff.mp hb
    simp only [stepR_zero] at g
    exact (Asymptotics.isLittleO_one_iff ℝ).mp g.strict.little.littleO
  have h' : ContDiffAt ℝ n f x := h.of_le (by
    rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨hn.ev (h'.eventually (by simp)), ?_⟩
  simp only [mul_zero, sub_zero, stepR_zero]
  exact thin.of_bound (.of_big (((h'.continuousAt_iteratedFDeriv le_rfl).norm.tendsto.comp
    hn.tendsto).isBigO_one ℝ))

open KS3

/-! ## Exponential and polar -/

lemma rate_exp : RateZ (fun v => (S3.exp v).1) (disc 0 (0 : Fin 3 → K)) 0 0 :=
  rateZ_of_real (cmAt_flat_iff.mp (sph.cdAt_iff_cm_incl.mp (S3.cd_exp 0))) .zero

lemma models_exp :
    ModelsOn (fun v => (exp v).1) (fun v => (S3.exp v).1) (disc 0 0) :=
  fun _ _ _ h => h.ks3_exp.ksph_val

lemma has_exp [TransferTheory] (v : Fin 3 → K) :
    HasDifZ (fun v => (exp v).1) 0 v (packQ v 0) :=
  have h := Reads.rep v
  (models_exp.hasDifZ_of_tame rate_exp.tame (.disc ..) v).congr_value
    ((models_exp.reads_difZ rate_exp.tame (.disc ..) .zero h).eq (h.packQ .zero)
      (.of_forall (S3.fderiv_incl_exp_zero _)))

lemma polar_aux [ElemTheory] {r : K → K} {n : K → KS2} (h : Arc r) (g : Arc n)
    (hp : ∀ t ∈ delta, Price 0 (r t - r 0)) : Arc (fun t => polar (r t) (n t)) := by
  change Arc (fun t => (polar (r t) (n t)).1)
  simp only [val_polar]
  intro i
  cases i using Fin.lastCases with
  | last => exact h.cos hp
  | cast i =>
    simp only [packQ_castSucc]
    exact ((h.sin hp).smul g.ksph_val).apply i

lemma exact_aux {n : ℕ} {v : K → Fin n → K} (hv : Low 0 (v 0))
    (h : ∀ t ∈ delta, High 0 (v t - v 0)) :
    ∃ p, ∀ t ∈ delta, ExactPrice p (v t) := by
  obtain ⟨p,hp⟩ := exists_exact hv.ne_zero
  exact ⟨p, fun t ht => add_sub_cancel (v 0) (v t) ▸ hp.add ((h t ht).mono (hp.price.le hv))⟩

lemma arc_exp [ArcTheory] [ElemTheory] [KGeom] [TransferTheory]
    {v : K → Fin 3 → K} (h : Arc v)
    (hp : ∀ t ∈ delta, Price 0 (v t - v 0)) :
    Arc (fun t => exp (v t)) := by
  by_cases h0 : High 0 (v 0)
  · apply (models_exp.hol_of_rate rate_exp) h
    intro t ht
    change High 0 (v t - 0)
    rw [sub_zero]
    exact add_sub_cancel (v 0) (v t) ▸ h0.add (h.high_sub_zero hp ht)
  obtain ⟨p,hp'⟩ := exact_aux h0 (fun _ => h.high_sub_zero hp)
  refine (polar_aux (h.krad hp') (h.toSph hp')
    (fun t ht => price_krad_sub (hp t ht))).congr fun t _ => ?_
  dsimp only
  rw [polar_exp, KSph.krad_smul_toSph]

/-! ## Logarithm -/

lemma chi_aux [ArcTheory] [ElemTheory] [KGeom] {q : K → KS3} (h : Arc q) {p : ℝ}
    (he : ∀ t ∈ delta, ExactPrice p (xyz (q t))) :
    Arc (fun t => chi (q t)) := by
  apply arc_of_sin_cos
  · simp only [sin_chi]
    exact (tightZ_xyz.arc h).krad he
  · simp only [cos_chi]
    exact tightZ_ks3_z.arc h
  · intro t _
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (chi_nonneg _)).trans (chi_le_pi _),
       (sub_le_self _ (chi_nonneg _)).trans (chi_le_pi _)⟩

lemma log_of_exact {q : KS3} {p : ℝ} (h : ExactPrice p (xyz q)) :
    chi q • (KSph.toSph (xyz q)).1 = log q := by
  have hc : chi q < K.pi :=
    lt_of_le_of_ne (chi_le_pi q) fun he =>
      (exactPrice_krad_iff.mpr h).ne_zero (by rw [← sin_chi, he, K.sin_pi])
  have hv : krad (chi q • (KSph.toSph (xyz q)).1) < K.pi := by
    rwa [krad_smul, KSph.krad_val, abs_of_nonneg (chi_nonneg _), mul_one]
  refine (log_exp hv).symm.trans ?_
  rw [← polar_exp, polar_chi]

lemma arc_log' [ArcTheory] [ElemTheory] [KGeom] {q : K → KS3} (h : Arc q) {p : ℝ}
    (he : ∀ t ∈ delta, ExactPrice p (xyz (q t))) :
    Arc (fun t => log (q t)) :=
  ((chi_aux h he).smul ((tightZ_xyz.arc h).toSph he).ksph_val).congr
    fun t ht => log_of_exact (he t ht)

lemma low_one : Low 0 (1 + z 1) :=
  ExactPrice.one.low.of_abs_le (by
    rw [abs_one, z_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_abs_self _))

lemma low_ball [KGeom] {x y : KS3} (hx : Low 0 (1 + z x)) (hy : y ∈ kBall 0 x) :
    Low 0 (1 + z y) := by
  have h : High 0 (z y - z x) := tightZ_ks3_z.mapsTo le_rfl _ (mem_univ _) hy
  simpa only [add_assoc, add_sub_cancel] using hx.add h

lemma chi_lt {x : KS3} (hx : Low 0 (1 + z x)) : chi x < K.pi :=
  lt_of_le_of_ne (chi_le_pi _) fun e =>
    hx.ne_zero (by rw [← cos_chi, e, K.cos_pi, add_neg_cancel])

lemma high_one {x : KS3} (hx : Low 0 (1 + z x)) (h : High 0 (xyz x)) :
    x ∈ kBall 0 (1 : KS3) := by
  have hs := (high_krad_iff.mpr h)
  have g := (hs.mul hs).div hx
  have e : krad (xyz x) * krad (xyz x) / (1 + z x) = 1 - z x := by
    rw [div_eq_iff hx.ne_zero, ← sin_chi, ← cos_chi]
    linear_combination K.sin_sq_add_cos_sq (chi x)
  rw [e, zero_add, sub_self] at g
  apply high_pi_iff.mpr
  intro i
  cases i using Fin.lastCases with
  | last =>
    change High 0 (z x - z 1)
    simpa only [z_one, neg_sub] using g.neg
  | cast i =>
    change High 0 (xyz x i - xyz 1 i)
    rw [xyz_one, Pi.zero_apply, sub_zero]
    exact h.apply _

lemma log_one_aux [KGeom] [TransferTheory] :
    Hol (fun x => log (KSph.toSph x)) (disc 0 (1 : KS3).1) := by
  have hc : S3.chi 1 < Real.pi := by
    rw [← S3.exp_zero, S3.chi_exp (by rw [rad_zero]; exact Real.pi_pos.le), rad_zero]
    exact Real.pi_pos
  have hd : CdAt (flat 4) (flat 3) ∞ (S3.log ∘ sph.toSph) (sph.incl (1 : S3)) :=
    .comp _ (S3.cdAt_log (by rwa [sph.toSph_incl])) (sph.cdAt_toSph (sph.incl_ne_zero _))
  refine ModelsOn.hol_of_rate ?_ (rateZ_of_real (cmAt_flat_iff.mp hd.cmAt) Reads.oneQ)
  intro v hv x hx
  have he := exactPrice_ksph_val (1 : KS3)
  have he' : ExactPrice 0 v := add_sub_cancel (1 : KS3).1 v ▸ he.add hv
  have hm := (tightZ_toSph _).mapsTo le_rfl _ he hv
  rw [KSph.toSph_val_self] at hm
  exact (hx.toSph he'.ne_zero).ks3_log (chi_lt (low_ball low_one hm))

lemma arc_log [ArcTheory] [ElemTheory] [KGeom] [TransferTheory]
    {q : K → KS3} (h : Arc q) (hp : Low 0 (1 + z (q 0))) :
    Arc (fun t => log (q t)) := by
  by_cases hv : High 0 (xyz (q 0))
  · have hd (t) (ht : t ∈ delta) : q t ∈ kBall 0 (1 : KS3) :=
      kBall_trans (h.ksph_val.high_sub (fun _ _ => (exactPrice_ksph_val _).price) ht
        zero_mem_delta) (high_one hp hv)
    have g := log_one_aux h.ksph_val (fun _ => hd _)
    simpa only [KSph.toSph_val_self] using g
  obtain ⟨p,he⟩ := exact_aux (v := fun t => xyz (q t)) hv
    (fun _ ht => (tightZ_xyz.arc h).high_sub (fun _ _ => price_xyz _) ht zero_mem_delta)
  exact arc_log' h he

/-! ## Widths -/

section

variable [ArcTheory] [ElemTheory] [KGeom] [TransferTheory]

lemma regular_exp : RegularZ 0 exp univ := by
  refine ⟨⟨S3.exp, fun _ _ _ h => h.ks3_exp⟩, ?_⟩
  intro x _ v h m
  refine arc_exp h fun _ ht => ?_
  have : High 0 (v _ - v 0) := kBall_trans (m ht) (kBall_symm (m zero_mem_delta))
  exact this.price

lemma tight_exp (c : Fin 3 → K) :
    TightZ exp {x | Price 0 (x - c)} := by
  refine ⟨⟨S3.exp, fun _ _ _ h => h.ks3_exp⟩, ?_, ?_⟩
  · intro v h m
    have hp : ∀ t ∈ delta, Price 0 (v t - c) := fun _ ht =>
      let ⟨_, hx, hy⟩ := m ht
      (High.price hy).sub_trans hx
    exact arc_exp h fun _ ht => (hp _ ht).sub_trans (hp _ zero_mem_delta).sub_symm
  · intro r hr x _ y hy
    have g : Hol (fun v => (exp v).1) (disc 0 x) := regular_exp.hol _ (mem_univ _)
    have d := g.high_sub_disc (fun _ _ => (exactPrice_ksph_val _).price)
      (kBall_anti hr hy) mem_disc_self hy
    rw [zero_add, sub_zero] at d
    exact d

lemma tight_log : TightZ log {x | Low 0 (1 + z x)} := by
  let s := {x | Low 0 (1 + z x)}
  have ms : kThick 0 s ⊆ s := fun _ ⟨_, hx, hy⟩ => low_ball hx hy
  have h : Hol log (kThick 0 s) :=
    fun _ ha m => arc_log ha (ms (m zero_mem_delta))
  refine ⟨⟨S3.log, fun _ hx _ g => g.ks3_log (chi_lt (ms hx))⟩, h, ?_⟩
  intro r hr x hx y hy
  have g := (h.mono (kBall_subset_kThick (ms hx))).pull_ksph le_rfl
  have hp v (hv : v ∈ disc 0 x.1) : Price 0 (log (KSph.toSph v)) := by
    have hm := (tightZ_toSph _).mapsTo le_rfl _ (exactPrice_ksph_val x) hv
    rw [KSph.toSph_val_self] at hm
    exact price_log (chi_lt (low_ball (ms hx) hm))
  have d := g.high_sub_disc hp (y := y.1) (kBall_anti hr hy) mem_disc_self hy
  rw [zero_add, sub_zero, KSph.toSph_val_self, KSph.toSph_val_self] at d
  exact d

end

/-! ## Coordinate assembly -/

section
variable {X R : Type} [Reps X R] [KClose X] [Arcs X] {s : Set X} {n : ℕ}
    {f : X → Fin n → K}

lemma tight_apply (h : TightZ f s) (i : Fin n) : TightZ (fun x => f x i) s :=
  ⟨h.lifts.apply i, h.hol.apply i,
    fun _ hr _ hx _ hy => High.apply (h.mapsTo_thick hr _ hx hy) i⟩

lemma tight_pi (h : ∀ i, TightZ (fun x => f x i) s) : TightZ f s :=
  ⟨.pi (fun i => (h i).lifts), fun _ ha m i => (h i).hol ha m,
    fun _ hr _ hx _ hy => high_pi_iff.mpr fun i => (h i).mapsTo_thick hr _ hx hy⟩

lemma tight_space {s : Set (Fin 4 → K)} : TightZ space s :=
  tight_pi fun i => tight_apply .id i.succ

lemma tight_vec {a : X → K} {b : X → Fin 3 → K} (h : TightZ a s) (g : TightZ b s) :
    TightZ (fun x => vecT (a x) (b x)) s := by
  apply tight_pi
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    simp only [vecT_succ]
    exact tight_apply g i

end

lemma low_of_one_le {x : K} (h : 1 ≤ x) : Low 0 x :=
  ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact h.trans (le_abs_self _))

lemma low_of_two {x : K} (hx : 0 ≤ x) (hx' : x ≤ 2) : Low 0 (1 + K.cos x) := by
  have hpi : 3 ≤ K.pi :=
    (Reads.ofNat 3).le .pi_const (.of_forall Real.pi_gt_three.le)
  have h : 1 ≤ K.pi - x := by linarith only [hpi, hx']
  intro g
  apply low_of_one_le h
  apply High.of_one_sub_cos
  · rw [abs_of_nonneg (zero_le_one.trans h)]
    exact sub_le_self _ hx
  · rwa [K.cos_pi_sub, sub_neg_eq_add]

lemma low_factor {x : Fin 3 → K} (hx : Price 0 x) : Low 0 (KSph.factor x) := by
  have h := hx.kdot hx
  rw [zero_add] at h
  have h₂ : Low 0 (2 : K) := low_of_one_le (by norm_num)
  simpa only [sub_zero, KSph.factor] using
    h₂.div (Price.one.add h) (KSph.one_add_dot_pos x).ne'

variable [ArcTheory] [ElemTheory] [KGeom] [TransferTheory]

lemma tight_cylExp (c : Fin 3 → K) :
    TightZ KESU.exp {x | Price 0 (space x - c)} :=
  (tight_apply .id 0).pair ((tight_exp c).comp tight_space (fun _ hx => hx))

lemma tight_cylLog : TightZ KESU.log {q | Low 0 (1 + KESU.z q)} :=
  tight_vec TightZ.id.fst (tight_log.comp TightZ.id.snd (fun _ hx => hx))

lemma tight_transition :
    TightZ kPolarToDisk {x | krad (space x) ≤ 2} := by
  have e : TightZ KESU.exp {x | krad (space x) ≤ 2} := by
    apply (tight_cylExp 0).mono
    intro x hx
    change Price 0 (space x - 0)
    rw [sub_zero, ← price_krad_iff]
    exact (Price.ofNat 2).of_le (krad_nonneg _) hx
  refine tight_vec e.fst ((tightZ_stereo 3 true).comp e.snd ?_)
  intro x hx
  change Low 0 (1 + 1 * KESU.z (KESU.exp x))
  rw [one_mul, KESU.z_exp]
  exact low_of_two (krad_nonneg _) hx

lemma tight_reverse : TightZ kDiskToPolar {x | Price 0 (space x)} := by
  have g : TightZ KESU.unstereo {x | Price 0 (space x)} :=
    (tight_apply .id 0).pair ((tightZ_unstereo 3 true).comp tight_space (fun _ hx => hx))
  refine tight_cylLog.comp g ?_
  intro x hx
  change Low 0 (1 + KESU.z (KESU.unstereo x))
  rw [KESU.z_unstereo, kZ, add_sub_cancel]
  exact low_factor hx

end

public theorem makeKPolar [ArcTheory] [ElemTheory] [KmanTheory] [TransferTheory] :
    KPolarAPI :=
  ⟨chi_aux, polar_aux, arc_exp, arc_log, arc_log', tight_exp, tight_log, regular_exp,
    has_exp, tight_cylExp, tight_cylLog, tight_transition, tight_reverse⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.makeKPolar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
