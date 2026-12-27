module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! Intersection number dictionary; sharpness laws. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Local

open MeasureTheory
open scoped ENNReal Classical
open ENNReal (ofReal)
open P2.Displacement
variable {F : P2.Level}

lemma ramDist_here (w : FPlace F) (u : ℝ) (g : F.G) :
    (if g ∈ upper (here F (.finite w)) u then
      (Nat.card (upper (here F (.finite w)) u) : ℝ≥0∞)⁻¹ else 0)
      = ofReal (w.ramDist ℚ u g) := by
  rw [FPlace.ramDist, Common.Law.subgroup_apply]
  split
  next h =>
    rw [upper_here] at h
    rw [_root_.ite_eq_left (by exact h), ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.card_pos), ENNReal.ofReal_natCast,upper_here]
    rfl
  next h =>
    rw [upper_here] at h
    rw [_root_.ite_eq_right (by exact h), ENNReal.ofReal_zero]

lemma frobDist_here (w : FPlace F) (j : ℤ) (g : F.G) (a : ℝ) (ha : 0 ≤ a) :
    (if g ∈ frob (here F (.finite w)) j then ofReal a / d (here F (.finite w)) else 0)
      = ofReal (a * w.frobDist ℚ j g) := by
  rw [FPlace.frobDist,Common.Law.coset_apply]
  split
  next h =>
    rw [frob_here] at h
    rw [_root_.ite_eq_left (by exact h),d_here,ENNReal.ofReal_mul ha, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.card_pos),
      ENNReal.ofReal_natCast]; rfl
  next h =>
    rw [frob_here] at h
    rw [_root_.ite_eq_right (by exact h),mul_zero,ENNReal.ofReal_zero]

lemma gamma_fin (w : FPlace F) (f : Z (level.symm F) → ℝ≥0∞) :
    gamma (here F (.finite w)) f =
      ∫⁻ x, f (zhere F x) ∂P2.gamma F (.finite w) := by
  rw [gamma,_root_.ite_eq_right (not_arch_fin w), P2.gamma, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [atomBand, lintegral_sum_measure]
  refine tsum_congr fun g => ?_
  change F.G at g
  dsimp only
  rw [lintegral_smul_measure,lintegral_dirac,period_here,smul_eq_mul,
    mul_comm _ (f _),mul_assoc,P2.Displacement.weight]
  refine congrArg (f (zhere F (atom w j g)) * ·) ?_
  split
  · split
    · rw [mul_zero, ENNReal.ofReal_zero]
    · rw [ENNReal.ofReal_mul (log_pos w).le,
        ofReal_integral_eq_lintegral_ofReal (integrableOn_ramDist w ‹_›)
          (Filter.Eventually.of_forall (fun u => Common.Law.nonneg _ _))]
      exact congrArg (ofReal _ * ·) (lintegral_congr fun u => ramDist_here w u g)
  · rw [mul_assoc,ENNReal.ofReal_mul (log_pos w).le]
    exact congrArg (ofReal _ * ·) (frobDist_here w j g _ (by positivity))

lemma gamma_here (w : BSD.Place F) (f : Z (level.symm F) → ℝ≥0∞)
    (hf : Measurable (fun x => f (zhere F x))) :
    gamma (here F w) f = ∫⁻ x, f (zhere F x) ∂P2.gamma F w := by
  cases w with
  | finite => exact gamma_fin ..
  | infinite w =>
    rw [gamma,_root_.ite_eq_left (arch_inf w),conj_here,P2.lintegral_gamma_infinite w hf]
    refine congrArg₂ (· + ·) (lintegral_congr_ae ?_) (lintegral_congr fun t => ?_)
    · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
      have h : 0 < |1 - Real.exp (-t)| := by
        rw [abs_pos,Ne, sub_eq_zero,eq_comm]
        simpa
      rw [idDensity,one_div,ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,mul_comm _ (f _)]
      rfl
    · rw [conjDensity,one_div,ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,mul_comm _ (f _)]
      rfl

open P2 Prescription in
private lemma nonneg_pinTerm (P Q : P2.Prescription) (w : BSD.Place F) (x) :
    0 ≤ P.pinTerm Q w x :=
  mul_nonneg (P.pos _) (Pole.down_nonneg Q.nonneg _)

private lemma nonneg_seamTerm (P Q : P2.Prescription) (w : BSD.Place F) (x) :
    0 ≤ P.seamTerm Q w x :=
  integral_nonneg fun _ => mul_nonneg (P.pos _) (Q.pos _)

lemma nonneg_integrand (P Q : P2.Prescription) (w : BSD.Place F) (x) :
    0 ≤ P.integrand Q w x :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg (add_nonneg (nonneg_seamTerm ..)
    (nonneg_pinTerm ..)) (nonneg_pinTerm ..))

lemma nonneg_number (P Q : P2.Prescription) (w : BSD.Place F) :
    0 ≤ P.number Q w :=
  mul_nonneg (F.mass_pos _).le (integral_nonneg (nonneg_integrand P Q w))

variable {A B : Prescription} (P : Presentation (level.symm F) A)
  (Q : Presentation (level.symm F) B)

lemma p_down (x : F.Time) : P.p (zhere F x) = (prescribe A).p.down F x := p_here ..

lemma h_down (w : BSD.Place F) : P.h (here F w) = (prescribe A).a.down F w := h_here ..

lemma seamTerm_here (w : BSD.Place F) (hd : Apart A B) (t : ℝ) (g : Gal(↥(level.symm F)/ℚ)) :
    gamma (here F w) (fun y => ofReal (P.p (t,g) * Q.p (t+y.1,g*y.2))) =
      ofReal ((prescribe A).seamTerm (prescribe B) w ⟨t,g⟩) := by
  let f (y : Z (level.symm F)) := ofReal (P.p (t,g) * Q.p (t+y.1,g*y.2))
  have e : (fun y => f (zhere F y)) =
      fun y => ofReal ((prescribe A).p.down F ⟨t,g⟩ *
        (prescribe B).p.down F ((⟨t,g⟩ : F.Time) * y)) := by
    simp_rw [← p_down P, ← p_down Q]
    rfl
  have hm : Measurable (fun y => f (zhere F y)) := by
    rw [e]
    exact (measurable_const.mul
      (((prescribe B).p.measurable_down F).comp (measurable_const.mul measurable_id))).ennreal_ofReal
  refine (gamma_here w f hm).trans ?_
  rw [P2.Prescription.seamTerm,
    ofReal_integral_eq_lintegral_ofReal
      (P2.Prescription.integrable_inner P.isLevel Q.isLevel hd.disjoint w ⟨t,g⟩)
      (.of_forall fun _ => mul_nonneg ((prescribe A).pos _) ((prescribe B).pos _))]
  exact lintegral_congr (congrFun e)

lemma integral_outer (f : F.Time → ℝ) (hf : Integrable f) (hn : 0 ≤ f) :
    ofReal (∫ x, f x) = (∑' g : F.G, ∫⁻ t, ofReal (f ⟨t,g⟩)) / degree F := by
  rw [P2.TimeType.integral_eq_sum hf,smul_eq_mul,← div_eq_inv_mul,
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun g _ => integral_nonneg (fun t => hn ⟨t,g⟩))]
  exact congrArg (· / (degree F : ℝ≥0∞)) (Finset.sum_congr rfl fun g _ =>
    ofReal_integral_eq_lintegral_ofReal (P2.TimeType.integrable_iff_finite.mp hf g)
      (.of_forall fun _ => hn _))

lemma contact_here (w : BSD.Place F) (hd : Apart A B) :
    contact (here F w) P Q = ofReal ((prescribe A).number (prescribe B) w) := by
  have hm : placeMass (level.symm F) (here F w) = F.mass w := mass_places (level.symm F) w
  rw [P2.Prescription.number,ENNReal.ofReal_mul (F.mass_pos w).le, contact, hm,
    integral_outer _ (P2.Prescription.integrable P.isLevel Q.isLevel hd.disjoint w)
      (nonneg_integrand _ _ w), div_eq_mul_inv,mul_assoc]
  refine congrArg (fun x => ofReal (F.mass w) * (x / degree F))
    (tsum_congr fun g => lintegral_congr fun t => ?_)
  rw [P2.Prescription.integrand,P2.TimeType.R,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_add (add_nonneg (nonneg_seamTerm ..) (nonneg_pinTerm ..)) (nonneg_pinTerm ..),
    ENNReal.ofReal_add (nonneg_seamTerm ..) (nonneg_pinTerm ..),
    seamTerm_here P Q _ hd]
  rw [act_here,h_down,h_down,P2.Prescription.pinTerm,P2.Prescription.pinTerm,
    ← p_down P,← p_down Q]
  rfl

lemma tsum_contact (hd : Apart A B) {y : ℝ}
    (hy : HasSum ((prescribe A).number (prescribe B) : BSD.Place F → ℝ) y) :
    ofReal y = ∑' w, contact w P Q := by
  rw [← hy.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (nonneg_number _ _ ·) hy.summable, ← (here F).tsum_eq (fun w => contact w P Q)]
  exact tsum_congr fun w => (contact_here P Q w hd).symm

end Local


/-! ## Sharpness -/

lemma good (P : Prescription) (v : PinCut) : (imposeRx P v).Good where
  nonneg := ⟨(prescribe P).pos, pins_nonneg _, pins_nonneg _⟩
  pinned := ⟨pins_pin _,pins_pin _⟩
  smooth := (prescribe P).p.smooth
  compact := (prescribe P).compact

variable {P Q : Prescription}

lemma Apart.disj (h : Apart P Q) : rx P ⊓ rx Q = 0 := by
  refine P2.Rx.ext (P2.Profile.ext fun z => ?_)
    ((P2.Pole.apart_iff (prescribe P).nonneg (prescribe Q).nonneg).mp h.disjoint.2)
    (inf_idem (0 : P2.Pole))
  change min ((prescribe P).p z) ((prescribe Q).p z) = 0
  rcases h.disjoint.1 z with hz | hz
  · rw [hz]; exact min_eq_left ((prescribe Q).pos z)
  rw [hz]; exact min_eq_right ((prescribe P).pos z)

lemma Apart.guard (h : Apart P Q) : ∃ V, Local.Guard P Q V := by
  obtain ⟨v,hv⟩ := P2.exists_guards h.disj (good P _).smooth (good Q _).smooth
    (good P _).compact (good Q _).compact
  obtain ⟨V,rfl⟩ := pins_surj _ hv.nonneg hv.pin
  exact ⟨V, Local.guard_iff.mpr hv⟩


lemma Apart.split (h : Apart P Q) {V} (hv : Local.Guard P Q V) :
    P2.Rx.Split (rx P) (rx Q) (pins V) :=
  ⟨good ..,good ..,rfl,rfl,h.disj,Local.guard_iff.mp hv⟩

lemma Controlled.ctrl {n} {s : Fin n → Seam} {c : ℝ} (h : Controlled weights s c P)
    (v : PinCut) (hv : weights.width v.val ≤ c) :
    P2.Synthetic.Controlled (fun i => seams (s i)) c (imposeRx P v) := by
  obtain ⟨hp,a,ha,e⟩ := h
  refine ⟨hp,hv,a,ha,?_⟩
  change (seams P.s).toProfile = _
  simp [e]

lemma Controlled.ctrl_rx {n} {s : Fin n → Seam} {c : ℝ} (h : Controlled weights s c P) :
    P2.Synthetic.Controlled (fun i => seams (s i)) c (rx P) := by
  apply h.ctrl
  exact le_trans (P2.Pole.width_le_width (pins_nonneg _)) h.1

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
variable (W : P2.Wire C)

lemma lowered_eq {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
    [SharedCat.TensorExact C] [SharedCat.Length C]
    [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    (W : P2.Wire C) (A B : Pole) (U V : PinCut) :
    lowered (wire W) A B U V = W.square.lower (poles A,poles B) (pins U,pins V) := by
  rw [P2.PairSheet.lower_eq_cut _ _ _ ⟨pins_nonneg _,pins_nonneg _⟩]
  rfl

lemma imposed_eq (A B : Pole) (P : Prescription) (V : PinCut) :
    imposed (wire W) A B P V = W.square.kernel (poles A,poles B) (imposeRx P V) := by
  rw [P2.PairSheet.kernel_eq,imposed,lowered_eq,jointKernel_eq,inf_comm]
  rfl

theorem sharp (hw : P2.Synthetic.PairRules W.square) : Sharp weights (wire W) where
  toVanishing := vanishing W hw
  guard _ _ := Apart.guard
  rules s c := by
    obtain ⟨r,hr⟩ := P2.eventually_wideRects.mp (hw.uniform (fun i => seams (s i)) c)
    refine ⟨r, fun A B ha hb P hp => ?_⟩
    specialize hr (poles A,poles B) ha hb
    constructor
    · intro V hv
      rw [imposed_eq,sub_sub,sub_sub (weights.width B)]
      exact (hr _ (good ..) (hp.ctrl _ hv)).1
    · intro Q hq hd V hv
      rw [lowered_eq,imposed_eq,imposed_eq]
      exact (hr _ (good ..) hp.ctrl_rx).2 _ _ (hd.split hv) hq.ctrl_rx

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
