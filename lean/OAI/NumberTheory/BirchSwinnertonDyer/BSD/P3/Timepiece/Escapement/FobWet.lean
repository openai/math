module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Fob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rotation

/-! # Chart normalization and sector shading of the wet axis -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory
open scoped ENNReal

namespace BSD.P3.Timepiece.Escapement
open P2
variable {p : Nat.Primes}

namespace Fob

variable (X : Fob p) (R : Realization) (α : ℝ) (w : WeilGroup p)

lemma rep_rot (φ : Phase p) :
    (X.rot α).rep φ = dial (-α) * X.rep (dial α • φ) := by
  have dial_mk (a : ℝ) : (⟨a,1⟩ : TimeAxis) = dial a := rfl
  simp only [rep, rot_a, rot_g, dial_mk, show X.a - α = -α + X.a by ring,
    show -(-α + X.a) = -X.a + α by ring, dial_add, mul_smul, mul_assoc]

lemma dot_rot (φ : Phase p) :
    (X.rot α).dot φ = Real.exp α * X.dot (dial α • φ) := by
  rw [dot, dot, rep_rot, TimeType.mul_R, show (dial (-α)).R = _ from Real.exp_neg α,
    div_mul_eq_div_div, div_inv_eq_mul, mul_comm α.exp, div_mul_eq_mul_div]

lemma rate_rot : (X.rot α).rate = Real.exp α • wetRot α X.rate := by
  apply Lp.ext
  filter_upwards [(X.rot α).rate_ae, Lp.coeFn_smul (Real.exp α) (wetRot α X.rate), wetRot_ae α X.rate,
    (dial_pres p α).quasiMeasurePreserving.ae X.rate_ae] with φ ha he hw hv
  rw [ha,dot_rot,he,Pi.smul_apply,hw,hv,smul_eq_mul]

lemma weight_rot : (X.rot α).weight = Real.exp α * X.weight := by
  rw [← mass_rate, rate_rot, Duration.mass_smul, mass_wetRot, mass_rate]

/-- Axis multiplier from wet units to chart lengths. -/
def kappa : ℝ := R.b / X.weight

lemma kappa_pos : 0 < X.kappa R := div_pos R.b_pos X.weight_pos

lemma kappa_shift (w : WeilGroup p) (R : Realization) :
    (X.shift w).kappa R = (p : ℝ)^w.deg * X.kappa R := by
  rw [kappa, kappa, weight_shift, div_div_eq_mul_div, mul_comm R.b, mul_div_assoc]

lemma kappa_rot (α : ℝ) (R : Realization) :
    (X.rot α).kappa R = Real.exp (-α) * X.kappa R := by
  rw [kappa, kappa, weight_rot, Real.exp_neg, mul_comm α.exp, ← div_div, div_eq_inv_mul _ α.exp]

def normed : Wet R p where
  val := X.kappa R • X.rate
  nonneg := smul_nonneg (X.kappa_pos R).le X.rate_nonneg
  mass_val := by
    rw [Duration.mass_smul,mass_rate,kappa,div_mul_cancel₀ _ X.weight_pos.ne']

/-- Unit wet depth. Implemented to depend definitionally just on the
real origin. -/
def wet : Wet R p := normed ⟨X.a,1⟩ R

lemma wet_val : (X.wet R).val = X.kappa R • X.rate := by
  have : (⟨X.a,1⟩ : Fob p) = X.shift X.g⁻¹ := Fob.ext rfl (mul_inv_cancel _).symm
  have ppos : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
  rw [wet,normed,this]
  dsimp
  rw [kappa_shift,rate_shift,mul_comm _ (X.kappa R),smul_smul,mul_assoc,
    mul_inv_cancel₀ (zpow_pos ppos _).ne',mul_one]

lemma rate_eq : X.rate = (X.kappa R)⁻¹ • (X.wet R).val := by
  rw [wet_val,inv_smul_smul₀ (X.kappa_pos R).ne']

@[simp] lemma wet_shift (w : WeilGroup p) (R : Realization) :
    (X.shift w).wet R = X.wet R := rfl

lemma wet_rot (α : ℝ) (R : Realization) :
    (X.rot α).wet R = (X.wet R).rot α := by
  apply Wet.ext
  rw [Wet.rot_val, wet_val, wet_val, wetRot_smul, kappa_rot, rate_rot, smul_smul,
    mul_comm _ (X.kappa R),mul_assoc,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]

end Fob

lemma strength_rot (X Y : Fob p) (α : ℝ) (E : Seam) (φ ψ : Phase p) (w : WeilGroup p) :
    strength (X.rot α) (Y.rot α) E φ ψ w =
      Real.exp (-α) * strength X Y E (dial α • φ) (dial α • ψ) w := by
  rw [strength,strength,X.rep_rot,Y.rep_rot,TimeType.mul_R,mul_assoc,mul_assoc,
    dial_mul_comm (-α) (X.rep _ * _), dial_mul_comm (-α),mul_div_mul_right_eq_div]
  rfl

/-! ## Sector shading -/

open RefinedPole

lemma wetRot_cut {U : Set (Phase p)} (hU : MeasurableSet U) (α : ℝ) (d : Duration p) :
    wetRot α (Duration.cut U d) =
      Duration.cut ((dial α • ·) ⁻¹' U) (wetRot α d) := by
  apply Lp.ext
  filter_upwards [wetRot_ae α (Duration.cut U d),
    Duration.cut_ae ((dial_pres p α).measurable hU) (wetRot α d), wetRot_ae α d,
    (dial_pres p α).quasiMeasurePreserving.ae (Duration.cut_ae hU d)]
    with φ h k e cmp
  rw [h, k, cmp]
  by_cases hm : dial α • φ ∈ U <;> simp [hm,e]

namespace Rim

open scoped Classical
variable (r : Rim p) (U : Set (Phase p))

def tint : Duration p :=
  if r.live then Duration.cut U r.depth else r.depth

private lemma tint_le : r.tint U ≤ r.depth := by
  unfold tint
  split
  · exact Duration.cut_le r.nonneg
  · exact le_rfl

/-- Tail over the event: restrict depth, keep lower end fixed. -/
def shade : Rim p where
  pole := r.lower + ofDuration (r.tint U)
  live := r.live
  depth := r.tint U
  nonneg := by
    unfold tint
    split
    · exact map_nonneg _ r.nonneg
    · exact r.nonneg
  good h := by
    simpa [tint,h,lower] using r.good h

@[simp] lemma live_shade : (r.shade U).live ↔ r.live := .rfl

lemma depth_shade (h : r.live) : (r.shade U).depth = Duration.cut U r.depth :=
  _root_.ite_eq_left h

lemma depth_shade_le : (r.shade U).depth ≤ r.depth := tint_le _ _

@[simp] lemma lower_shade : (r.shade U).lower = r.lower := add_sub_cancel_right ..

lemma pole_shade (h : r.live) :
    (r.shade U).pole = r.lower + ofDuration (Duration.cut U r.depth) := by
  rw [← depth_shade r U h]; rfl

lemma shade_le : r.shade U ≤ r where
  pole := (add_le_add le_rfl (map_rel _ (tint_le r U))).trans_eq (sub_add_cancel ..)
  live := id
  lower _ := (lower_shade ..).le

variable {U} {V : Set (Phase p)}

lemma lower_ext {r s : Rim p} (h : r.lower = s.lower) (k : r.live ↔ s.live)
    (e : r.depth = s.depth) : r = s := by
  refine Rim.ext ?_ (propext k) e
  simpa [lower,e] using h

lemma shade_dead (h : ¬r.live) : r.shade U = r :=
  lower_ext (lower_shade ..) .rfl (_root_.ite_eq_right h)

lemma shade_self (hU : MeasurableSet U) (h : r.depth.Supported U) :
    r.shade U = r := by
  by_cases l : r.live
  · exact lower_ext (lower_shade ..) .rfl
      ((r.depth_shade _ l).trans ((Duration.supported_iff hU).mp h))
  · exact shade_dead r l

@[simp] lemma shade_univ : r.shade univ = r :=
  shade_self _ .univ (by simp [Duration.Supported])

lemma shade_inter (hU : MeasurableSet U) (hV : MeasurableSet V) :
    r.shade (U ∩ V) = (r.shade V).shade U := by
  by_cases l : r.live
  · refine lower_ext (by simp) .rfl ?_
    rw [depth_shade _ _ l, depth_shade (r.shade _) _ l, depth_shade _ _ l, Duration.cut_inter hU hV]
  · simp [shade_dead _ l]

lemma shade_rot (hU : MeasurableSet U) (α : ℝ) :
    (r.rot α).shade ((dial α • ·) ⁻¹' U) = (r.shade U).rot α := by
  by_cases l : r.live
  · refine lower_ext (by simp) .rfl ?_
    rw [depth_shade (r.rot _) _ l, depth_rot, depth_rot, depth_shade _ _ l, wetRot_cut hU]
  · rw [shade_dead (r.rot _) l, shade_dead _ l]

lemma away_shade : (r.shade U).pole.away = r.lower.away := by
  simp [shade]

lemma here_shade (hU : MeasurableSet U) (h : r.live) :
    (r.shade U).pole.here =
      Duration.cut U r.pole.here + Duration.cut Uᶜ r.lower.here := by
  rw [pole_shade _ _ h]
  change r.lower.here + Duration.cut U _ = _
  conv_lhs => rw [← Duration.cut_add_cut_compl hU r.lower.here,add_right_comm,
    ← map_add]
  simp [lower]

lemma shade_mono (hU : MeasurableSet U) {r s : Rim p} (l : r.live) (h : r ≤ s) :
    r.shade U ≤ s.shade U where
  pole := by
    constructor
    · rw [away_shade,away_shade]
      exact (h.lower l).1
    · rw [here_shade _ hU l, here_shade _ hU (h.live l)]
      exact add_le_add (map_rel _ h.pole.2) (map_rel _ (h.lower l).2)
  live := h.live
  lower _ := by simpa using h.lower l

/-- Keep upper pole but restore depth from another rim. -/
def restore (t : Rim p) : Rim p :=
  { r with depth := t.depth, nonneg := t.nonneg }

@[simp] lemma pole_restore (t) : (r.restore t).pole = r.pole := rfl
@[simp] lemma live_restore (t) : (r.restore t).live ↔ r.live := .rfl
@[simp] lemma depth_restore (t) : (r.restore t).depth = t.depth := rfl

lemma restore_le {t} (h : r.depth ≤ t.depth) : r.restore t ≤ r :=
  ⟨le_rfl,id,fun _ => sub_le_sub le_rfl (map_rel _ h)⟩

end Rim

namespace State

variable {I : Type} (s : State p I)

/-- Restore depths from t. -/
def restore (t : State p I) : State p I :=
  ⟨fun i => (s.rim i).restore (t.rim i), s.seam, s.good⟩

@[simp] lemma rim_restore (t i) : (s.restore t).rim i = (s.rim i).restore (t.rim i) := rfl
@[simp] lemma seam_restore (t) : (s.restore t).seam = s.seam := rfl
@[simp] lemma live_restore (t i) : (s.restore t).Live i ↔ s.Live i := .rfl
@[simp] lemma allLive_restore (t) : (s.restore t).AllLive ↔ s.AllLive := .rfl

lemma restore_le {t : State p I} (h : ∀ i, (s.rim i).depth ≤ (t.rim i).depth) :
    s.restore t ≤ s :=
  ⟨fun _ => Rim.restore_le _ (h _),le_rfl⟩

variable [DecidableEq I] (i j : I) (U : Set (Phase p))

/-- Tail over the event on one axis. -/
def shade : State p I :=
  ⟨fun j => if j = i then (s.rim j).shade U else s.rim j, s.seam,
   fun j h => s.good j (by split at h <;> exact h)⟩

@[simp] lemma rim_shade : (s.shade i U).rim j =
    if j = i then (s.rim j).shade U else s.rim j := rfl

@[simp] lemma seam_shade : (s.shade i U).seam = s.seam := rfl

@[simp] lemma live_shade : (s.shade i U).Live j ↔ s.Live j := by
  rw [Live,rim_shade]; split <;> rfl

@[simp] lemma allLive_shade : (s.shade i U).AllLive ↔ s.AllLive := by
  simp [AllLive]

lemma rim_shade_self : (s.shade i U).rim i = (s.rim i).shade U := _root_.ite_eq_left rfl

lemma depth_shade (l : s.Live i) :
    ((s.shade i U).rim i).depth = Duration.cut U (s.rim i).depth := by
  rw [rim_shade_self,Rim.depth_shade _ _ l]

lemma shade_support (l : s.Live i) :
    ((s.shade i U).rim i).depth.Supported U := by
  rw [depth_shade _ _ _ l]
  apply Duration.supported_cut

lemma depth_shade_le : ((s.shade i U).rim j).depth ≤ (s.rim j).depth := by
  rw [rim_shade]
  split
  · apply Rim.depth_shade_le
  · exact le_rfl

lemma shade_le : s.shade i U ≤ s where
  rim k := by
    rw [rim_shade]
    split
    · apply Rim.shade_le
    · exact le_rfl
  seam := le_rfl

variable {U}

lemma shade_self (hU : MeasurableSet U) (h : (s.rim i).depth.Supported U) : s.shade i U = s :=
  State.ext (funext fun k => by by_cases e : k=i <;> simp [e,Rim.shade_self _ hU h]) rfl

@[simp] lemma shade_univ : s.shade i univ = s :=
  shade_self _ _ .univ (by simp [Duration.Supported])

lemma shade_comm {V : Set (Phase p)} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (s.shade i U).shade j V = (s.shade j V).shade i U := by
  refine State.ext (funext fun k => ?_) rfl
  simp only [rim_shade]
  split_ifs <;> try rfl
  rw [← Rim.shade_inter _ hU hV, ← Rim.shade_inter _ hV hU, inter_comm]

lemma shade_rot (hU : MeasurableSet U) (α : ℝ) :
    (s.rot α).shade i ((dial α • ·) ⁻¹' U) = (s.shade i U).rot α :=
  State.ext (funext fun k => by by_cases e : k=i <;> simp [e,Rim.shade_rot _ hU]) rfl

lemma shade_mono (hU : MeasurableSet U) {s t : State p I} {i : I} (l : s.Live i) (h : s ≤ t) :
    s.shade i U ≤ t.shade i U where
  rim k := by
    rw [rim_shade,rim_shade]
    split
    · subst k; exact Rim.shade_mono hU l (h.rim i)
    · exact h.rim _
  seam := h.seam

end State

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
