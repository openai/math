module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanHopf
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The charts of the mixing angle

Regularity and identities at wide angles; decomposition of nonzero
(AF ordered or small) terms to detect incidence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.ZMove

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open Pack.Mixer Pack.Mixer.Sweep

/-! ## Wide laws -/

/-- Determinant multiplier common to the operators in angle. -/
def D (p : Duo) : K := detSq p / 2

lemma lifts_D : Lifts D :=
  lifts_detSq.div (.const _) (fun _ _ => two_ne_zero)

lemma hol_D : Hol D Set.univ := by
  unfold D
  simp only [div_eq_mul_inv]
  exact hol_detSq.mul (.const _)

lemma kip_veil (a b : Twin) :
    kip2 (veil D a) b = kip2 a (veil D b) := by
  simp only [kip2, veil, kip_real_left, kip_real_right]

lemma vLaw : MixLaws (veil D) := MixLaws.of_veil lifts_D hol_D

lemma wide_eq (s : K) (a : Twin) :
    wide_mix s a = avg (boxZ 0 K.pi) (fun θ => wideCut s θ • mixAvg a θ) :=
  rfl

private lemma invariant (d : Duo → K) (h : ∀ θ φ p, d (mixPt θ φ p) = d p)
    (s : K) (a : Twin) :
    wide_mix s (veil d a) = veil d (wide_mix s a) := by
  have inner (θ φ : K) (p : Duo) : mix (veil d a) θ φ p = d p • mix a θ φ p := by
    rw [mix, mix, veil, h]
    exact (helMap false θ φ).map_smul ..
  funext p
  simp only [wide_mix, mixAvg_circle, inner, veil, integralZ_smul]
  simp_rw [smul_comm _ (d p), integralZ_smul]

variable {s : K} {a b : Twin}

section

-- Common contracts for analysis in this file. Internal lemmas here use a
-- common context rather than varying subsets of the analysis contracts.

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory]

set_option linter.unusedSectionVars false

lemma quadLaws (θ : K) : MixLaws (fun a => mixAvg a θ) where
  lifts ha := lifts_mixAvg ha (.const _)
  arc ha la := arc_mixAvg ha la _
  band _ ha := band_mixAvg ha _
  fubini ha := funext (mixAvg_integralZ ha θ)

private lemma lift_angle {X R : Type} [Reps X R] {U : Set X} {f : X → Twin} {θ : X → K}
    (hs : 0 < s) (hθ : LiftsOn θ U) (hf : LiftPacket f U) :
    LiftPacket (fun t => wideCut s (θ t) • mixAvg (f t) (θ t)) U :=
  ((lifts_wideCut hs).comp (hθ.comp (.fst .id) (fun _ h => h)) (Set.mapsTo_univ _ _)).smul
    (lifts_mixAvg hf hθ)

lemma mixLaw (hs : 0 < s) : MixLaws (wide_mix s) := by
  simp only [funext (wide_eq s)]
  exact MixLaws.average
    (fun θ _ => (MixLaws.of_veil (.const (wideCut s θ)) (.const _)).comp (quadLaws θ))
    (fun h _ => lift_angle hs h)

lemma adj_mix (hs : 0 < s) (ha : SoftZ a) (hb : SoftZ b) :
    kip2 (wide_mix s a) b = kip2 a (wide_mix s b) := by
  rw [wide_eq, wide_eq, avg_kip hb (lift_angle hs .id (.constFamily ha.lifts)),
    kip_avg ha (lift_angle hs .id (.constFamily hb.lifts))]
  simp only [kip2_real_left, kip2_real_right, kip2_mixAvg ha hb]

lemma swap_mix (s : K) (ha : Lifts a) :
    wide_mix s (twSwap a) = twSwap (wide_mix s a) := by
  funext v i j
  rw [wide_mix]
  simp_rw [← twSwap_mixAvg ha]
  simp only [twSwap, wide_mix, integralZ_apply, Pi.smul_apply]

lemma opLaw (hs : 0 < s) : MixLaws (wide_op s) :=
  vLaw.comp (mixLaw hs)

lemma swap_op (s : K) (ha : Lifts a) :
    wide_op s (twSwap a) = twSwap (wide_op s a) := by
  unfold wide_op
  rw [swap_mix s ha]
  funext v i j
  simp only [twSwap, detSq_swap, Pi.smul_apply]

lemma adj_op (hs : 0 < s) (ha : SoftZ a) (hb : SoftZ b) :
    kip2 (wide_op s a) b = kip2 a (wide_op s b) := by
  exact (kip_veil _ _).trans ((adj_mix hs ha (vLaw.soft hb)).trans (by
    rw [invariant D (by intros; simp only [D, detSq_mixPt])]
    rfl))

variable {x y w z : Rad}

lemma box_eq (hs : 0 < s)
    (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) :
    wide_box s x y w z = kip2 (pair w z) (wide_op s (pair x y)) :=
  kip2_contract_eq ((opLaw hs).lift (soft_pair hx hy).lifts) hw.integrableZ hz.integrableZ

lemma laws (hs : 0 < s) : WideLaws s where
  lifts_wideCut := lifts_wideCut hs
  mix := mixLaw hs
  adj_mix := adj_mix hs
  weight_mix := invariant detSq detSq_mixPt s
  swap_mix := swap_mix s
  band hp _ _ _ hx hy hz :=
    band_contract ((opLaw hs).band hp (band_pair hx hy)) hz.softZ
  lifts ax ay az hz :=
    lifts_contract ((opLaw hs).lifts (lifts_pair ax ay)) az (fun t ht => (hz t ht).support)
  arc ax ay az hx hy hz :=
    arc_contract ((opLaw hs).arc (arc_pair ax ay) (fun t h =>
      (soft_pair (hx t h) (hy t h)).lifts)) az
      (fun t h => ((opLaw hs).soft (soft_pair (hx t h) (hy t h))).integrableZ)
      (fun t h => (hz t h).integrableZ)
  swap hx hy hw hz := by
    have h := soft_pair hx hy
    rw [box_eq hs hx hy hw hz, box_eq hs hy hx hz hw,
      ← kip2_twSwap (soft_pair hw hz) ((opLaw hs).soft h),
      ← swap_op s h.lifts, twSwap_pair, twSwap_pair]
  adj hx hy hw hz := by
    rw [box_eq hs hx hy hw hz, box_eq hs hw hz hx hy, kip2_conj_symm,
      adj_op hs (soft_pair hx hy) (soft_pair hw hz)]

/-! ## Incidence for the ordered interaction -/

section
variable [AFTheory]

/-- The θ integrand, after restoring the determinant, probes the φ
average without its diagonal subtraction as soon as we have disjoint
position supports. -/
def full (a : Twin) (θ : K) : Twin :=
  (mixCut θ / K.sin θ) • (mixAvg a θ - a)

private lemma joint_full (ha : SoftZ a) :
    LiftPacket (full a) (boxZ 0 K.pi).set := by
  obtain ⟨p, ha⟩ := ha
  rw [boxZ_set_k]
  exact (AFTheory.lifts_mixFM_integrand (s := Set.univ)
    (fun _ _ => ha) (.constFamily ha.lifts)).comp
    (.pair (.const (0 : K)) .id) (fun _ h => ⟨trivial, h⟩)

private lemma kip_sep (h : ∀ p, b p ≠ 0 → a p = 0) (d : Duo → K) :
    kip2 b (veil d a) = 0 := by
  suffices kip2 b (veil d a) = ∫ᶻ _ : Duo, (0 : KC) by
    rwa [integralZ_zero] at this
  refine integralZ_congr fun p _ => ?_
  by_cases e : b p = 0
  · rw [e, kip_zero_left]
  · rw [veil, h p e, smul_zero, kip_zero_right]

lemma offdiag (ha : SoftZ a) (hb : SoftZ b)
    (h : ∀ p, b p ≠ 0 → a p = 0) (L : K) :
    kip2 b (afOrderOp L a) =
      ∫ᶻ θ in 0..K.pi, (mixCut θ / K.sin θ) • kip2 (veil D b) (mixAvg a θ) := by
  change kip2 b (veil _ a + veil D (avg _ (full a))) = _
  rw [kip2_add_right, kip_sep h, zero_add, ← kip_veil, kip_avg (vLaw.soft hb) (joint_full ha)]
  refine integralZ_congr fun θ _ => ?_
  have zero : kip2 (veil D b) a = 0 := (kip_veil _ _).trans (kip_sep h D)
  rw [full, kip2_real_right, kip2_sub_right, zero, sub_zero]

lemma lifts_afOp (ha : SoftZ a) (L : K) :
    Lifts (afOrderOp L a) := by
  have mix : Lifts (mixFM a) := by
    obtain ⟨p, b⟩ := ha
    exact (AFTheory.band_mixFM (le_max_right p 0)
      (b.mono (le_max_left ..) (le_max_left ..))).lifts
  exact ((AFTheory.lifts_afWeight.comp (.pair (.const _) .id) (Set.mapsTo_univ _ _)).smul
    ha.lifts).add (lifts_D.smul mix)

lemma offdiag_meet (ha : SoftZ a) (hb : SoftZ b)
    (h : ∀ p, b p ≠ 0 → a p = 0) {L : K}
    (ne : kip2 b (afOrderOp L a) ≠ 0) :
    ∃ θ ∈ Set.Icc 0 K.pi, mixCut θ ≠ 0 ∧
      ∃ φ, meet D (mixPt θ φ) (mixHel θ φ) a b ≠ 0 := by
  rw [offdiag ha hb h] at ne
  obtain ⟨θ, hθ, hn⟩ := point_of_int ne
  refine ⟨θ, ?_, fun e => hn (by rw [e, zero_div, zero_smul]), ?_⟩
  · rwa [boxZ_set_k, Set.uIcc_of_le K.pi_pos.le] at hθ
  have non : kip2 (veil D b) (mixAvg a θ) ≠ 0 := fun e => hn (by rw [e, smul_zero])
  have ee : mixAvg a θ = avg circleZ (mix a θ) := funext (mixAvg_circle a θ)
  have hm : LiftPacket (mix a θ) circleZ.set :=
    (compressed false).lifts (.constFamily ha.lifts) (.const θ) .id
  rw [ee, kip_avg (vLaw.soft hb) hm] at non
  obtain ⟨φ, _, hh⟩ := point_of_int non
  rw [kip_veil] at hh
  exact ⟨φ, hh⟩

section
variable [RotateTheory] [FourierTheory]

/-- The plane test as a matching of tagged centers. Used for
purity of primary packets. -/
lemma ordered_gate {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hx : RadBand p x) (hy : RadBand p y) (hz : Band p z)
    {P Q R} (tx : Tagged u P x) (ty : Tagged u Q y) (tz : Tagged u R z)
    (h : ∀ p, y p ≠ 0 → z p = 0) {L : K} (ne : afOrder L x y z ≠ 0) :
    ∃ θ ∈ Set.Icc 0 K.pi, mixCut θ ≠ 0 ∧ ∃ φ X Y W Z,
      P X ∧ Q Y ∧ R Z ∧ Aligned (-u) (mixPt θ φ) X Y W Z := by
  obtain ⟨w, hw, tw, hn⟩ := probe hu (AFTheory.afOrder_laws.band hp hx hy hz L).softZ ne
  have ha := soft_pair hx.band.softZ hy.band.softZ
  have hb := soft_pair hw hz.softZ
  rw [afOrder, AFTheory.kip2_contract (lifts_afOp ha _) hw hz.softZ] at hn
  have sep p (nz : pair w z p ≠ 0) : pair x y p = 0 := by
    by_contra ny
    exact (pair_ne nz).2 (h _ (pair_ne ny).2)
  obtain ⟨θ, hθ, cut, φ, meet⟩ := offdiag_meet ha hb sep hn
  obtain ⟨X, Y, W, Z, hx, hy, -, hz, align⟩ :=
    gate (pt_orth false _ _) (hel_linear false _ _) lifts_D hol_D ha.lifts hb tx ty tw tz meet
  exact ⟨θ, hθ, cut, φ, X, Y, W, Z, hx, hy, hz, align⟩

end
end
end

/-! ## Small angles -/

variable {x y z : Rad}

private lemma at_contract {a b : Twin} (ne : contract a z ≠ contract b z) :
    ∃ p, z p.2 ≠ 0 ∧ a p ≠ b p := by
  by_contra! h
  apply ne
  funext u i
  refine integralZ_congr fun v _ => ?_
  by_cases e : z v = 0
  · rw [e, kip_zero_left, kip_zero_left]
  · dsimp only
    rw [h (u, v) e]

lemma small_active {L : K} (ne : small_order L s x y z ≠ 0) :
    ∃ p, z p.2 ≠ 0 ∧
      (pair x y p ≠ 0 ∨
        ∃ θ ∈ Set.Icc 0 K.pi, mixCut θ ≠ 0 ∧
          iris ((K.sin (θ/2) / K.cos (θ/2)) / s) ≠ 0 ∧
          ∃ φ, pair x y (mixPt θ φ p) ≠ 0) := by
  rw [small_order, afOrder, wide_order, sub_ne_zero] at ne
  obtain ⟨p, hz, h⟩ := at_contract ne
  refine ⟨p, hz, ?_⟩
  by_contra! nh
  apply h
  rw [afOrderOp, wide_op, nh.1, smul_zero, zero_add, mixFM, wide_mix]
  refine congrArg _ (integralZ_congr fun θ hθ => ?_)
  rw [nh.1, sub_zero, wideCut]
  by_cases cut : mixCut θ = 0
  · rw [cut, zero_div, zero_mul]
  by_cases ir : iris ((K.sin (θ/2) / K.cos (θ/2)) / s) = 0
  · rw [ir, sub_zero, mul_one]
  have avg : mixAvg (pair x y) θ p = 0 := by
    rw [boxZ_set_k, Set.uIcc_of_le K.pi_pos.le] at hθ
    rw [mixAvg_circle]
    exact (integralZ_congr' (fun φ _ => show mix _ θ φ p = 0 by
      rw [mix, nh.2 θ hθ cut ir φ]; exact (hel_linear false _ _).map_zero)).trans
      (integralZ_zero _)
  rw [avg, smul_zero, smul_zero]

/-! ## SU(2) -/

open KSpin

/-- Quaternion action mixing the slots. -/
def tilt (q : Sp) (p : Duo) : Duo :=
  (spC (qa q) p.1 + spC (-conj (qb q)) p.2,
   spC (qb q) p.1 + spC (conj (qa q)) p.2)

lemma free_tilt : FreeBil tilt where
  add_left _ _ _ := by
    refine Prod.ext ?_ ?_ <;> simp only [tilt, Prod.fst_add, Prod.snd_add,
      free_qa.add, free_qb.add, map_add, neg_add, add_spC] <;> abel
  add_right _ _ _ := by
    refine Prod.ext ?_ ?_ <;> simp only [tilt, Prod.fst_add, Prod.snd_add, spC_add] <;> abel
  smul_left _ _ _ := by
    refine Prod.ext ?_ ?_ <;> simp [tilt, free_qa.smul, free_qb.smul,
      smul_add, KC.smul_def, mul_spC, ofK_spC]
  smul_right _ _ _ := by
    refine Prod.ext ?_ ?_ <;> simp [tilt, spC_smul, smul_add]
  price hx hy :=
    ⟨(free_spC.price (free_qa.price hx) hy.fst).add
      (free_spC.price (free_qb.price hx).conj.neg hy.snd),
     (free_spC.price (free_qb.price hx) hy.fst).add
      (free_spC.price (free_qa.price hx).conj hy.snd)⟩

lemma tilt_mul (q r : KS3) (p : Duo) :
    tilt (q*r).1 p = tilt q.1 (tilt r.1 p) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [tilt, qa_mul, qb_mul, map_add, map_mul, starRingEnd_self_apply,
      sub_eq_add_neg, spC_add, neg_add, neg_mul, add_spC, ← mul_spC, mul_neg,
      map_neg] <;> abel

lemma qa_one : qa (1 : KS3).1 = 1 := by
  simpa [qmat_eq, mat2] using congrArg (fun m => m 0 0) qmat_one

lemma qb_one : qb (1 : KS3).1 = 0 := by
  simpa [qmat_eq, mat2] using congrArg (fun m => m 1 0) qmat_one

lemma tilt_one (p : Duo) : tilt (1 : KS3).1 p = p := by
  simp [tilt, qa_one, qb_one]

lemma tilt_adj (q : KS3) (x y : Duo) :
    pairZ (tilt q.1 x) y = pairZ x (tilt q⁻¹.1 y) := by
  simp only [pairZ_prod, pairZ_spIP, ← KC.add_re]
  congr 1
  simp only [tilt, qa_inv, qb_inv, spIP_add_left, spIP_add_right,
    spIP_spC_left, spIP_spC_right, map_neg, starRingEnd_self_apply]
  ring

lemma tilt_orth (q : KS3) : KOrth (tilt q.1) := by
  intro x y
  rw [tilt_adj, ← tilt_mul, inv_mul_cancel, tilt_one]

lemma qa_hopf (θ φ α : K) :
    qa (kHopf θ φ α).1 = K.cos (θ/2) • KC.phase α := by
  ext <;> simp [qa, kHopf_val]

lemma qb_hopf (θ φ α : K) :
    qb (kHopf θ φ α).1 = mixB θ φ * KC.phase (-α) := by
  rw [mixB, smul_mul_assoc, ← KC.phase_add]
  ext <;> simp [qb, kHopf_val, sub_eq_add_neg]

def phaseOpp (α : K) (p : Duo) : Duo :=
  (KSpin.phase α p.1, KSpin.phase (-α) p.2)

lemma tilt_hopf (θ φ α : K) (p : Duo) :
    tilt (kHopf θ φ α).1 p = phaseOpp α (mixPt θ φ p) := by
  simp only [tilt, qa_hopf, qb_hopf, phaseOpp, mixPt_spinor, phase_eq_spC,
    KC.smul_def, map_mul, KC.conj_phase, neg_neg, spC_add, spC_smul,
    ← mul_spC, mul_neg]
  rw [mul_comm (conj (mixB ..)), mul_comm (mixB ..), KC.conj_ofK]
  simp only [mul_spC, ofK_spC]

/-- Mixer on helicities at a unit quaternion. -/
def coat (q : Sp) (v : HH) : HH :=
  let a := qa q ^ 8
  let b := qb q ^ 8
  arr2 (arr2 (v 0 0) (a * v 0 1 + b * v 1 0))
    (arr2 (conj a * v 1 0 + conj b * v 0 1) (v 1 1))

lemma coat_linear (q : Sp) : IsLinearMap KC (coat q) where
  map_add x y := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [coat]
      <;> ring
  map_smul c x := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [coat]
      <;> ring

def roll (α : K) (v : HH) : HH :=
  fun i j => KC.phase ((winding j - winding i)*α) * v i j

lemma coat_hopf (θ φ α : K) (v : HH) :
    coat (kHopf θ φ α).1 v = mixHel θ φ (roll α v) := by
  have pow (t : K) : KC.phase t ^ 8 = KC.phase (8*t) := by
    have p (n : ℕ) : KC.phase t ^ n = KC.phase (n*t) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, ← KC.phase_add, Nat.cast_succ, add_mul, one_mul]
    simpa using p 8
  simp only [coat, qa_hopf, qb_hopf, KC.smul_def, mixHel, roll, mul_pow, pow, winding,
    KC.ofK_pow, map_mul, map_pow, KC.conj_ofK, KC.conj_phase]
  norm_num
  simp only [mul_assoc]

def rotor (q : Sp) (a : Twin) : Twin :=
  pull (tilt q) (coat q) a

def spinback (α : K) (a : Twin) : Twin :=
  pull (phaseOpp α) (roll α) a

lemma rotor_hopf (θ φ α : K) (a : Twin) :
    rotor (kHopf θ φ α).1 a = mix (spinback α a) θ φ := by
  funext p
  rw [rotor, pull, tilt_hopf, coat_hopf]
  rfl

lemma spinback_eq (α : K) :
    spinback α = rotor (kHopf 0 0 α).1 := by
  funext a p
  rw [rotor_hopf]
  simp [mix, mixPt_spinor, mixHel, mixB]
  funext i j
  fin_cases i <;> fin_cases j <;> simp

lemma restore_eq_avg (a : Twin) :
    restore a = avg circleZ (fun α => spinback α a) := by
  funext p i j
  simp only [restore, avg, spinback, pull, phaseOpp, roll, integralZ_apply]

variable {X R : Type} [Reps X R] {U : Set X}

lemma arc_coat {q : K → Sp} {v : K → HH} (hq : Arc q) (hv : Arc v) :
    Arc (fun t => coat (q t) (v t)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [coat] <;>
    zmove [free_qa.arc hq, free_qb.arc hq, hv]

lemma lifts_coat {q : X → Sp} {v : X → HH}
    (hq : LiftsOn q U) (hv : LiftsOn v U) :
    LiftsOn (fun t => coat (q t) (v t)) U := by
  refine .pi fun i => .pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [coat] <;>
    zmove [free_qa.lifts hq, free_qb.lifts hq, hv]

lemma lifts_rotor {q : X → Sp} {a : X → Twin}
    (hq : LiftsOn q U) (ha : LiftPacket a U) :
    LiftPacket (fun t => rotor (q t) (a t)) U :=
  have hq' := hq.comp (LiftsOn.id (U := (Prod.fst : X × Duo → X) ⁻¹' U)).fst (fun _ h => h)
  lifts_coat hq' (ha.evalJoint (.fst .id) (free_tilt.lifts hq' (.snd .id)) (fun _ h => h))

lemma laws_rotor (q : KS3) : MixLaws (rotor q.1) :=
  MixLaws.of_pull (tilt_orth q) (coat_linear _)

lemma laws_restore [GenericTheory] [IntegrationTheory] : MixLaws restore := by
  simp only [funext restore_eq_avg, spinback_eq]
  refine MixLaws.average (fun t _ => laws_rotor (kHopf 0 0 t)) ?_
  intro X R _ U α a hα _ ha
  refine lifts_rotor ?_ ha
  refine .pi fun i => ?_
  fin_cases i <;> simp [kHopf_val] <;> zmove [hα]

/-! ## Haar formula -/

def mass (s : K) (q : Sp) : K :=
  weight s (qb q).normSq

def row (s : K) (q : Sp) (a : Twin) : Twin :=
  mass s q • rotor q a

lemma lifts_mass (hs : 0 < s) : Lifts (mass s) :=
  (lifts_weight hs).comp (free_qb.lifts .id).normSq (Set.mapsTo_univ _ _)

lemma lifts_row (hs : 0 < s) (ha : Lifts a) :
    LiftPacket (fun q : KS3 => row s q.1 a) Set.univ :=
  ((lifts_mass hs).comp ((LiftsOn.id.fst).ksph_val) (Set.mapsTo_univ _ _)).smul
    (lifts_rotor (LiftsOn.id.ksph_val) (.constFamily ha))

lemma mass_hopf (s θ φ α : K) :
    mass s (kHopf θ φ α).1 = weight s (K.sin (θ/2)^2) := by
  simp [mass, qb_hopf, mixB, KC.smul_def]

private lemma hopf_inner (s θ φ : K) (a : Twin) (p : Duo) :
    (∫ᶻ α, row s (kHopf θ φ α).1 a p ∂circleZ) =
      weight s (K.sin (θ/2)^2) • mix (restore a) θ φ p := by
  simp only [row, rotor_hopf, Pi.smul_apply, mass_hopf, integralZ_smul, restore_eq_avg]
  exact congrArg _ (map_integralZ circleZ (fun α => spinback α a (mixPt θ φ p))
    (helMap false θ φ)).symm

/-- Haar formula for the restored large mixing sector. -/
lemma large_haar [KHopfTheory] (hs : 0 < s) (ha : Lifts a) :
    large_mix s a = avg kProb3 (fun q => row s q.1 a) := by
  funext p
  rw [large_mix, wide_mix, avg, kProb_hopf
    ((lifts_row hs ha).evalJoint .id (.const p) (fun _ h => h))]
  simp only [wideCut_eq, mixAvg_circle, ← circleZ_eq_boxZ]
  simp only [hopf_inner, integralZ_smul, smul_smul]

/-! ## Scalar matrix elements -/

/-- Matrix element after restoring the angle. -/
def view (s : K) (a b : Twin) : KC :=
  kip2 b (veil D (large_mix s a))

lemma view_ne (h : view s a b ≠ 0) : large_mix s a ≠ 0 := by
  intro e
  rw [view, ← kip_veil, e, kip2_zero_right] at h
  contradiction

/-- Matrix element at a given rotation. -/
def noteAt (q : KS3) (a b : Twin) : KC :=
  meet D (tilt q.1) (coat q.1) a b

lemma note_eq (q : KS3) (a b : Twin) :
    noteAt q a b = kip2 (veil D b) (rotor q.1 a) :=
  (kip_veil _ _).symm

lemma view_haar [KHopfTheory] [KAreaRender] [GenericTheory] [IntegrationTheory]
    (hs : 0 < s) (ha : Lifts a) (hb : SoftZ b) :
    view s a b = ∫ᶻ q, mass s q.1 • noteAt q a b ∂kProb3 := by
  rw [view, ← kip_veil, large_haar hs ha, kip_avg (vLaw.soft hb) (μ := kProb3) (lifts_row hs ha)]
  simp only [note_eq, row, kip2_real_right]

private lemma lift_kip [KIPTheory] {a b : X → Twin} {p : ℝ}
    (ha : LiftPacket a U) (hb : LiftPacket b U)
    (band : ∀ t ∈ U, Band p (b t)) :
    LiftsOn (fun t => kip2 (b t) (a t)) U :=
  liftsOn_kip2 (hb.mono (fun _ h => h.1)) (ha.mono (fun _ h => h.1))
    (fun t ht v hv _ => (band t ht).support v hv)

lemma lifts_note [KIPTheory] (ha : Lifts a) (hb : SoftZ b) :
    Lifts (fun q => noteAt q a b) := by
  simp only [note_eq]
  obtain ⟨p, hp⟩ := vLaw.soft hb
  exact lift_kip (lifts_rotor (LiftsOn.id.ksph_val) (.constFamily ha))
    (.constFamily hp.lifts) (fun _ _ => hp)

section
variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory]

lemma laws_large (hs : 0 < s) : MixLaws (large_mix s) :=
  (mixLaw hs).comp laws_restore

lemma lift_view (hs : 0 < s) {a b : X → Twin} {p : ℝ}
    (ha : LiftPacket a U) (hb : LiftPacket b U)
    (band : ∀ t ∈ U, Band p (b t)) :
    LiftsOn (fun t => view s (a t) (b t)) U :=
  lift_kip (vLaw.lifts ((laws_large hs).lifts ha)) hb band

variable {μ : MeasureZ X} [μ.Finite]

lemma view_left (hs : 0 < s) {a : X → Twin}
    (ha : LiftPacket a μ.set) (hb : SoftZ b) :
    view s (avg μ a) b = ∫ᶻ t, view s (a t) b ∂μ := by
  have h := vLaw.comp (laws_large hs)
  exact (congrArg (kip2 b) (h.left_avg ha)).trans (kip_avg hb (h.lifts ha))

lemma view_right (hs : 0 < s) {b : X → Twin}
    (ha : SoftZ a) (hb : LiftPacket b μ.set) :
    view s a (avg μ b) = ∫ᶻ t, view s a (b t) ∂μ :=
  avg_kip (vLaw.soft ((laws_large hs).soft ha)) hb

lemma box_view (hs : 0 < s) {w : Rad}
    (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z)
    (ex : helic x) (ey : helic y) :
    wide_box s x y w z = view s (pair x y) (pair w z) := by
  rw [box_eq hs hx hy hw hz, view, large_mix_eq (twinHelic_pair ex ey)]
  rfl

end

def spool (μ : MeasureZ X) (x : X → Rad) : Rad :=
  fun p => ∫ᶻ t, x t p ∂μ

lemma spool_left (μ : MeasureZ X) (x : X → Rad) (y : Rad) :
    pair (spool μ x) y = avg μ (fun t => pair (x t) y) := by
  funext p i j
  simp only [spool, pair, avg, integralZ_apply, integralZ_mul_const_c]

lemma spool_right (μ : MeasureZ X) (x : Rad) (y : X → Rad) :
    pair x (spool μ y) = avg μ (fun t => pair x (y t)) := by
  funext p i j
  simp only [spool, pair, avg, integralZ_apply, integralZ_const_mul_c]

/-! ## Rotation algebra for tracking -/

section
variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {b p q : ℝ} {f : K → A} {g : K → B}

lemma trail_lin {L : A → B} (h : FreeLin L)
    (hf : Trail b p f) : Trail b p (fun t => L (f t)) :=
  hf.linear h.toLinearMap (fun hx => h.price hx)

lemma trail_bil {L : A → B → C} (h : FreeBil L)
    (hf : Trail b p f) (hg : Trail b q g) :
    Trail b (p+q) (fun t => L (f t) (g t)) :=
  hf.bilinear hg h.toBilin (fun hx hy => h.price hx hy)

end

def qmul (x y : Sp) : Sp :=
  ofCol (qa x * qa y - conj (qb x) * qb y)
    (qb x * qa y + conj (qa x) * qb y)

lemma qmul_val (x y : KS3) : qmul x.1 y.1 = (x*y).1 := by
  rw [qmul, ← qa_mul, ← qb_mul, ofCol_qa_qb]

lemma qprice (q : KS3) : Price 0 q.1 :=
  KSph.price_zero q

lemma free_qmul : FreeBil qmul := by
  change FreeBil (fun x y => Function.uncurry ofCol
    (qa x * qa y - conj (qb x) * qb y, qb x * qa y + conj (qa x) * qb y))
  constructor
  case price =>
    intro _ _ _ _ hx hy
    exact free_ofCol.price ⟨((free_qa.price hx).mul (free_qa.price hy)).sub
      ((free_qb.price hx).conj.mul (free_qb.price hy)),
     ((free_qb.price hx).mul (free_qa.price hy)).add
      ((free_qa.price hx).conj.mul (free_qb.price hy))⟩
  all_goals
    intros
    simp only [← free_ofCol.add, ← free_ofCol.smul]
    apply congrArg
    refine Prod.ext ?_ ?_ <;>
      simp only [free_qa.add, free_qa.smul, free_qb.add, free_qb.smul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, KC.smul_def, map_mul, map_add, KC.conj_ofK] <;>
      ring

lemma lifts_mul {f g : X → KS3} (hf : LiftsOn f U) (hg : LiftsOn g U) :
    LiftsOn (fun x => f x * g x) U := by
  apply liftsOn_ksph_iff.mpr
  simp only [← qmul_val]
  exact free_qmul.lifts hf.ksph_val hg.ksph_val

section
variable [KAreaRender] [KAreaSym] {f : KS3 → KC}

lemma haar_left (p : KS3) (hf : Lifts f) :
    (∫ᶻ q, f (p*q) ∂kProb3) = ∫ᶻ q, f q ∂kProb3 := by
  rw [kProb_integral (hf.comp (lifts_mul (.const p) .id) (Set.mapsTo_univ _ _)),
    kArea3_mul_left _ hf, kProb_integral hf]

lemma haar_right (p : KS3) (hf : Lifts f) :
    (∫ᶻ q, f (q*p) ∂kProb3) = ∫ᶻ q, f q ∂kProb3 := by
  rw [kProb_integral (hf.comp (lifts_mul .id (.const p)) (Set.mapsTo_univ _ _)),
    kArea3_mul_right _ hf, kProb_integral hf]

end

lemma low_diag (hs : 0 < s) (q : KS3) (h : mass s q.1 ≠ 0) :
    Low 0 (qa q.1) := by
  obtain ⟨hi, -⟩ := weight_ne hs h
  have hh : 1/4 ≤ (qa q.1).normSq := by linarith only [hi, qa_qb q]
  zprice +sign [hh]

lemma low_off (hs : 0 < s) {k : ℝ} (lo : Low k s) (q : KS3) (h : mass s q.1 ≠ 0) :
    Low k (qb q.1) := by
  obtain ⟨-, hi⟩ := weight_ne hs h
  zprice +sign [lo, hi]

lemma price_mass (hs : 0 < s) {p : ℝ} (q : KS3) (lo : Low p (qb q.1)) :
    Price (-2*p) (mass s q.1) := by
  unfold mass
  zprice [lo, price_weight_mul (J := (qb q.1).normSq) hs]

lemma arc_mass [ElemTheory] [ArcTheory] (hs : 0 < s) {q : K → KS3}
    (arc : Arc (fun t => (q t).1))
    {c : K} (hc : c ∈ delta) (ne : mass s (q c).1 ≠ 0)
    (stable : ∀ p, ExactPrice p (qb (q c).1) → ∀ t ∈ delta,
      High p (qb (q t).1 - qb (q c).1)) :
    Arc (fun t => mass s (q t).1) := by
  unfold mass at *
  refine arc_weight hs ?_ ?_ hc ne ?_
  · zmove [free_qb.arc arc, KC.normSq_apply]
  · intro t _
    exact ⟨KC.normSq_nonneg _, by linarith only [qa_qb (q t), KC.normSq_nonneg (qa (q t).1)]⟩
  · intro l hl t ht
    let x := qb (q c).1
    let y := qb (q t).1
    have h : ExactPrice (l/2) x := by unfold x; zprice [hl]
    have k : High (l/2) (y-x) := stable _ h t ht
    change High l (y.normSq - x.normSq)
    rw [show y.normSq - x.normSq = (y-x).re*(y+x).re + (y-x).im*(y+x).im by
      simp [KC.normSq_apply]; ring]
    zprice [h, k]

/-! ## The bracket test

We demodulate center phases by averaging with an extra small rotation
and testing moment in its parameter. The action to first order is the
corresponding component of the off-diagonal twistor bracket.
-/

namespace Test

variable {r m k n : ℝ}

/-- Small unit-quaternion rotation by stereographic parameter.
Here D is a unit pure quaternion. -/
def err (D : Sp) (v : K) : Sp :=
  (-2/(1+v*v)) • ((1 : KS3).1 + v • D)

def slide (d : KS3) (hd : (1 : KS3).1 ⬝ᵥ d.1 = 0) (v : K) : KS3 :=
  ⟨(1 : KS3).1 + (2*v) • d.1 + (v*v) • err d.1 v, by
    have hd' : d.1 ⬝ᵥ (1 : KS3).1 = 0 := (dotProduct_comm ..).trans hd
    simp only [err, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      hd, hd', d.2, (1 : KS3).2, smul_eq_mul]
    have nv : 1 + v*v ≠ 0 := by linarith only [mul_self_nonneg v]
    field_simp
    ring⟩

variable {d : KS3} (hd : (1 : KS3).1 ⬝ᵥ d.1 = 0)

lemma lift_slide : Lifts (slide d hd) := by
  apply liftsOn_ksph_iff.mpr
  simp only [slide, err]
  zmove
  intro v _
  linarith only [mul_self_nonneg v]

lemma err_trail [ArcTheory] {v : K → K} (hv : Trail 0 n v) (hn : 0 ≤ n)
    (d : KS3) : Trail 0 0 (fun t => err d.1 (v t)) := by
  have lo : Low 0 (1 + v 0 * v 0) :=
    ExactPrice.one.low.of_abs_le (by
      rw [abs_one, abs_of_nonneg (by linarith only [mul_self_nonneg (v 0)])]
      linarith only [mul_self_nonneg (v 0)])
  have h := (Trail.const Price.one).add
    ((hv.mul hv).mono (add_nonneg hn hn))
  have j := (Trail.const (show Price 0 (-2 : K) by zprice [])).div h lo (by norm_num)
  exact (j.smul ((Trail.const (qprice 1)).add
    ((hv.smul (Trail.const (qprice d))).mono (by linarith only [hn])))).mono (by norm_num)

lemma deviation [ArcTheory] {v : K → K} (hv : Trail 0 n v) (hn : 0 ≤ n) :
    Trail 0 n (fun t => (slide d hd (v t)).1 - (1 : KS3).1) := by
  simp only [slide, add_assoc, add_sub_cancel_left]
  exact ((((Trail.const (show Price 0 (2 : K) by zprice [])).mul hv).smul
    (Trail.const (qprice d))).mono (by linarith only : n ≤ _)).add
      (((hv.mul hv).smul (err_trail hv hn d)).mono (by linarith only [hn]))

lemma tilt_diff (q : KS3) (x : Duo) :
    tilt q.1 x - x = tilt (q.1 - (1 : KS3).1) x := by
  rw [free_tilt.sub_left, tilt_one]

lemma centered [ArcTheory] (hm : 0 ≤ m) (hr : m ≤ r) (hne : r+m ≤ n)
    {x P : Duo} (hp : Price (-r) P) {u : K} (hu : Price 0 u)
    (h : Price (-m) (tilt (slide d hd (mon n * u)).1 x - P)) :
    Price (-r) x ∧ Price (-m) (x-P) := by
  have px : Price (-r) x := (tilt_orth _).price_iff.mp <| by
    simpa using (h.mono (neg_le_neg hr)).add hp
  have e : Price n ((slide d hd (mon n * u)).1 - (1 : KS3).1) :=
    (deviation hd (Trail.const (show Price n (mon n * u) by zprice [hu]))
      (by linarith only [hm, hr, hne])).start
  have e' := free_tilt.price e px
  rw [← tilt_diff] at e'
  exact ⟨px, by simpa using h.sub (e'.mono (by linarith only [hne, hm]))⟩

def linearPhase (P Z : Duo) (d : KS3) : K :=
  2 * pairZ Z (tilt d.1 P)

/-- At the rotation scale, the error in replacing the phase by the
linear term is bounded. -/
lemma err_price [ArcTheory] (hm : 0 ≤ m) (hne : r+m ≤ n)
    (hn : 0 ≤ n) {x P Z : Duo} (hx : Price (-r) x)
    (he : Price (-m) (x-P)) (hz : Price (-r) Z)
    {v : K} (hv : Price n v) :
    Price 0 (pairZ Z (tilt (slide d hd v).1 x - x) - linearPhase P Z d * v) := by
  have pt : Price 0 (2 : K) := by zprice []
  have r1 := hz.pairZ (free_tilt.price (qprice d) he)
  have r2 := hz.pairZ (free_tilt.price ((err_trail (Trail.const hv) hn d).start) hx)
  have h := (((pt.mul hv).mul r1).mono (by linarith only [hne] : 0 ≤ 0+n+(-r+(0+-m)))).add
    (((hv.mul hv).mul r2).mono (by linarith only [hne, hm]))
  rw [tilt_diff]
  simp only [slide, add_assoc, add_sub_cancel_left, linearPhase, free_tilt.add_left,
    free_tilt.smul_left, pairZ_add_right, pairZ_smul_right]
  rw [free_tilt.sub_right, pairZ_sub_right] at h
  exact (congrArg (Price 0) (by ring)).mpr h

def label (P Z : Duo) (a : Twin) : Twin :=
  fun x => KC.phase (-pairZ Z x) • a (P+x)

lemma strip (a : Twin) (P Z x : Duo) :
    a x = KC.phase (pairZ Z (x-P)) • label P Z a (x-P) := by
  rw [label, smul_smul, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_smul,
    add_sub_cancel]

lemma lift_label {P Z : Duo} (hl : Lifts (label P Z a)) : Lifts a := by
  conv => arg 1; ext x; rw [strip a P Z x]
  exact ((LiftsOn.const _).pairZ (.sub .id (.const _))).phase.smul
    (hl.comp (.sub .id (.const _)) (Set.mapsTo_univ _ _))

variable [ArcTheory] [ElemTheory]

lemma arc_base {P Z x : Duo} (hm : 0 ≤ m) (hne : r+m ≤ n) (hn : 0 ≤ n)
    (hx : Price (-r) x) (he : Price (-m) (x-P)) (hz : Price (-r) Z)
    (ha : Band m (label P Z a)) {v : K → K} (hv : Trail 0 n v) :
    Arc (fun t => KC.phase (-(linearPhase P Z d * v t)) •
      a (tilt (slide d hd (v t)).1 x)) := by
  let y t := tilt (slide d hd (v t)).1 x - x
  have ty : Trail 0 (n + -r) y :=
    (trail_bil free_tilt (deviation hd hv hn) (.const hx)).congr
      (fun _ _ => (tilt_diff ..).symm)
  have h : Arc (fun t => KC.phase (pairZ Z (y t) - linearPhase P Z d * v t)) :=
    ((ty.arc.linear (pairZLinear Z)).sub ((Arc.const (linearPhase P Z d)).mul hv.arc)).phase
      (fun _ ht => (err_price hd hm hne hn hx he hz (hv.price ht)).sub
        (err_price hd hm hne hn hx he hz hv.start))
  have q : Arc (fun t => label P Z a (y t + (x-P))) := by
    refine ha.hol (y 0 + (x-P)) (ty.arc.add (.const _)) ?_
    intro t ht
    change High m (_ - _)
    simpa using (ty.move ht).mono (by linarith only [hne] : m ≤ 0 + (n + -r))
  refine ((Arc.const (KC.phase (pairZ Z (x-P)))).smul' (h.smul' q)).congr ?_
  intro t _
  dsimp only
  rw [strip a P Z, show y t + (x-P) = tilt (slide d hd (v t)).1 x - P by unfold y; abel]
  simp only [smul_smul, ← KC.phase_add, pairZ_sub_right, y]
  congr 2
  abel

lemma arc_row {P Z : Duo} (hm : 0 ≤ m) (hne : r+m ≤ n)
    (hn : 0 ≤ n) (hs : 0 < s) (lo : Low n s)
    (hz : Price (-r) Z) (ha : Band m (label P Z a))
    (q : KS3) (x : Duo)
    (hx : Price (-r) (tilt q.1 x)) (he : Price (-m) (tilt q.1 x - P))
    {v : K → K} (hv : Trail 0 n v) :
    Arc (fun t => KC.phase (-(linearPhase P Z d * v t)) •
      row s (slide d hd (v t) * q).1 a x) := by
  let Q t := slide d hd (v t) * q
  have dev : Trail 0 n (fun t => (Q t).1 - q.1) := by
    have h := trail_bil free_qmul (deviation hd hv hn) (.const (qprice q))
    rw [add_zero] at h
    exact h.congr fun t _ => by simp only [free_qmul.sub_left, qmul_val, one_mul, Q]
  have arc : Arc (fun t => (Q t).1) := by simpa using dev.arc.add (.const q.1)
  have ma : Arc (fun t => mass s (Q t).1) := by
    by_cases h : ∀ t ∈ delta, mass s (Q t).1 = 0
    · exact (Arc.const (0:K)).congr fun _ ht => (h _ ht).symm
    push Not at h
    obtain ⟨c, hc, ne⟩ := h
    refine arc_mass hs arc hc ne ?_
    intro p hp t ht
    have e := (trail_lin free_qb dev).between ht hc
    simp only [free_qb.sub, sub_sub_sub_cancel_right, zero_add] at e
    zprice [e, hp, low_off hs lo (Q c) ne]
  refine (ma.smul (arc_coat arc (arc_base hd hm hne hn hx he hz ha hv))).congr ?_
  intro t _
  dsimp only [row, rotor, pull, Pi.smul_apply, Q]
  rw [(coat_linear _).map_smul, smul_comm, tilt_mul]

variable [KAreaRender] [KAreaSym] [KHopfTheory]
  [RotateTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]

include hd in
lemma price_linear (hm : 0 ≤ m) (hr : m ≤ r) (hne : r+m ≤ n)
    (hs : 0 < s) (lo : Low n s)
    {P Z : Duo} (hp : Price (-r) P) (hz : Price (-r) Z)
    (ha : Band m (label P Z a)) (ne : large_mix s a ≠ 0) :
    Price (-n) (linearPhase P Z d) := by
  have la := lift_label ha.lifts
  rw [large_haar hs la] at ne
  obtain ⟨x, hn⟩ := Function.ne_iff.mp ne
  obtain ⟨i, hn⟩ := Function.ne_iff.mp hn
  obtain ⟨j, hn⟩ := Function.ne_iff.mp hn
  rw [avg, integralZ_apply, integralZ_apply] at hn
  let f (q : KS3) := row s q.1 a x i j
  have lf : Lifts f :=
    (((lifts_row hs la).evalJoint .id (.const x) (fun _ h => h)).apply i).apply j
  let g q u := f (slide d hd (mon n * u) * q)
  have lg : LiftsOn (Function.uncurry g) (kProb3.set ×ˢ Set.univ) :=
    lf.comp (lifts_mul ((lift_slide hd).comp (.mul (.const _) (.snd .id))
      (Set.mapsTo_univ _ _)) (.fst .id)) (Set.mapsTo_univ _ _)
  have supp : SupportZ (fun p => kVac p.2 * g p.1 p.2) (kProb3.set ×ˢ Set.univ) := by
    obtain ⟨t, c, sub, supp⟩ := (band_kVac (A := K)).softZ.integrableZ.support
    rw [volumeZ_set] at supp sub
    exact ⟨_, kProb3.compact_set.prod c, Set.prod_mono le_rfl sub,
      fun _ h nz => ⟨h.1, supp _ h.2 (left_ne_zero_of_mul nz)⟩⟩
  obtain ⟨q, -, ⟨u, pu, nz⟩, stat⟩ :=
    orbit_stationary lg supp (fun u => haar_left _ lf) hn
  let q' := slide d hd (mon n * u) * q
  have pos := ha.support (tilt q'.1 x - P) (by
    intro e
    apply nz
    change row s q'.1 a x i j = 0
    rw [row, rotor, Pi.smul_apply, pull, strip a P Z, e, smul_zero, (coat_linear _).map_zero,
      smul_zero]
    rfl)
  unfold q' at pos
  rw [tilt_mul] at pos
  obtain ⟨hx, he⟩ := centered hd hm hr hne hp pu pos
  suffices Price 0 (linearPhase P Z d * mon n) by zprice [this]
  refine stat _ ?_
  intro w pw c hc disc
  have tc : Trail 0 0 c :=
    ⟨hc, fun _ ht => by simpa using (High.price (disc ht)).add pw,
      fun _ ht => by simpa using High.sub (disc ht) (disc zero_mem_delta)⟩
  have tv := (Trail.const (b := 0) (show Price n (mon n) by zprice [])).mul tc
  rw [add_zero] at tv
  have h := arc_row hd hm hne (by linarith only [hm, hr, hne]) hs lo hz ha q x hx he tv
  simp only [pairZ_k, mul_assoc]
  exact (h.apply i).apply j

lemma bracket (hm : 0 ≤ m) (hr : m ≤ r) (hs : 0 < s) (lo : Low k s)
    {Z W : Zond} (hz : Price (-r) Z) (hw : Price (-r) W)
    (ha : Band m (focusTwin Z W a)) (hne : large_mix s a ≠ 0) :
    Price (-max k (r+m)) (twX Z W) := by
  let X := spIP Z.1 W.2 - spIP Z.2 W.1
  have bnd (z : KC) (h : z.normSq = 1) : Price (-max k (r+m)) ((conj z * X).re) := by
    let g : KS3 := ⟨ofCol 0 z, by simp [dot_ofCol, h]⟩
    have hg : (1 : KS3).1 ⬝ᵥ g.1 = 0 := by
      rw [← ofCol_qa_qb (1 : KS3).1, qa_one, qb_one]
      simp [dotProduct, g, ofCol, Fin.sum_univ_four]
    have band : Band m (label (Z.1, W.1) (Z.2, W.2) a) := by
      rw [show label (Z.1, W.1) (Z.2, W.2) a = focusTwin Z W a from funext fun p => by
        rw [label, pairZ_prod, neg_add, focusTwin, sub_eq_add_neg]; rfl]
      exact ha
    have paid := price_linear (P := (Z.1, W.1)) (Z := (Z.2, W.2)) hg hm hr (le_max_right k _) hs
      (lo.mono (le_max_left ..)) ⟨hz.fst, hw.fst⟩ ⟨hz.snd, hw.snd⟩ band hne
    have eq : linearPhase (Z.1, W.1) (Z.2, W.2) g = 2 * (conj z * X).re := by
      simp [linearPhase, g, pairZ_prod, tilt, pairZ_spIP, X]
      rw [spIP_spC_right, spIP_spC_right, ← conj_spIP Z.1 W.2]
      simp only [KC.mul_re, KC.conj_re, KC.conj_im]
      ring
    rw [eq] at paid
    zprice [paid]
  have px : Price (-max k (r+m)) X :=
    ⟨by simpa using bnd 1 (by simp), by simpa using bnd KC.I (by simp)⟩
  change Price _ (X / 2)
  zprice [px]

end Test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt
