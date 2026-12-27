module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

/-!
# Two-edge formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll

open P2 Absolute SharedCat Set Filter _root_.MeasureTheory MeasureTheory
open Nat (Primes)
open scoped Cut ENNReal

variable {I : Type} {p : Primes}

variable {g : Schedule I p} {E Q : Cut Seam} {F : Level} {U V : Set (Phase p)} {a b : Stop p}

/-! ## Rates on places -/

section

/-- Potential at an absolute label. -/
def vat (F : Level) (w : Place F) (Q : Cut Seam) (z : TimeAxis) :=
  ENNReal.ofReal (potential F w Q.val (F.resTime z))

/-- Share of total contact; linearity as a budget even off the disjointness locus. -/
def rate (F : Level) (E Q : Cut Seam) (w : Place F) :=
  ENNReal.ofReal (F.mass w) * ∫⁻ z, depth E z * vat F w Q z

def purse (F : Level) (E Q : Cut Seam) : Measure (Place F) :=
  Measure.count.withDensity (rate F E Q)

variable {w : Place F}

lemma measurable_potential (w : Place F) (Q : Cut Seam) :
    Measurable (potential F w Q.val) := by
  unfold potential
  refine Measurable.mul ?_ (StronglyMeasurable.integral_prod_right ?_).measurable
  · fun_prop
  · exact ((Q.val.measurable_down F).comp (measurable_fst.mul measurable_snd)).stronglyMeasurable

@[fun_prop] lemma measurable_vat (w : Place F) (Q : Cut Seam) : Measurable (vat F w Q) :=
  ((measurable_potential w Q).comp F.continuous_resTime.measurable).ennreal_ofReal

lemma linear_rate (w : Place F) (Q : Cut Seam) : LinearBudget (fun E => rate F E Q w) := by
  intro E R
  simp only [rate, depth_add, add_mul, ← mul_add]
  rw [lintegral_add_left (by fun_prop)]

namespace Dyad

private lemma phase (h : Dyad F E Q) :
    E.val.Phase F ∧ Q.val.Phase F ∧ (∀ᵐ z, E.val z * Q.val z = 0) :=
  ⟨⟨E.property,h.ck,h.lvl,E.val.bv⟩,⟨Q.property,h.ck',h.lvl',Q.val.bv⟩,
    .of_forall fun z => mul_eq_zero.mpr (h.apart z)⟩

lemma rate_eq (h : Dyad F E Q) (w : Place F) :
    rate F E Q w = ENNReal.ofReal (seamContact F w E.val Q.val) := by
  obtain ⟨e,q,d⟩ := h.phase
  have res : MeasurePreserving F.resTime :=
    TimeType.measurePreserving_map F.res F.continuous_res F.surjective_res
  have nn x : 0 ≤ E.val.down F x := E.property _
  have nn' := potential_nonneg Q.property w
  rw [rate,seamContact, ENNReal.ofReal_mul (F.mass_pos w).le,
    ofReal_integral_eq_lintegral_ofReal (e.integrable_potential q d w)
      (.of_forall fun x => mul_nonneg (nn x) (nn' x)),
    ← res.lintegral_comp (f := fun x => ENNReal.ofReal (E.val.down F x * potential F w Q.val x))
      ((E.val.measurable_down F).mul (measurable_potential w Q)).ennreal_ofReal]
  simp_rw [ENNReal.ofReal_mul (nn _),h.lvl.down_resTime]
  rfl

lemma budget (h : Dyad F E Q) :
    purse F E Q univ = ENNReal.ofReal (E.val.contact Q.val) := by
  obtain ⟨e,q,d⟩ := h.phase
  have sum := e.hasSum_seamContact q d
  rw [purse,withDensity_apply _ .univ,Measure.restrict_univ,lintegral_count, ← sum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (seamContact_nonneg E.property Q.property) sum.summable]
  simp_rw [h.rate_eq]

lemma finite (h : Dyad F E Q) (S) : purse F E Q S ≠ ⊤ :=
  ((measure_mono (subset_univ S)).trans_eq h.budget).trans_lt ENNReal.ofReal_lt_top |>.ne

end Dyad

lemma purse_single (w : Place F) : purse F E Q {w} = rate F E Q w := by
  rw [purse,withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
  simp

def home (p : Primes) (F : Level) : Set (Place F) :=
  {w | w.below ℚ = .finite (ratPlace p)}

lemma finite_home : (home p F).Finite := F.finite_base _

def locus (F : Level) (ψ : Phase p) := ψ.place.1.res F

lemma locus_mem (ψ : Phase p) : locus F ψ ∈ home p F := by
  change (ψ.place.1.res F).below ℚ = _
  simpa using ψ.place.2

lemma measurable_locus : Measurable (locus F (p := p)) :=
  (AbsPlace.continuous_res F).measurable.comp
    (measurable_subtype_coe.comp Phase.measurable_place)

lemma volume_locus (hw : w ∈ home p F) :
    volume {ψ : Phase p | locus F ψ = w} = ENNReal.ofReal (F.mass w) := by
  have m : MeasurableSet {x : AbsPlace | x.res F = w} :=
    (measurableSet_singleton _).preimage (AbsPlace.continuous_res F).measurable
  change volume ((fun ψ : Phase p => ψ.place.1) ⁻¹' {x : AbsPlace | x.res F = w}) = _
  rw [Phase.measurePreserving_absPlace.measure_preimage m.nullMeasurableSet,
    Measure.restrict_apply m, inter_eq_self_of_subset_left,AbsPlace.measure_res]
  rintro x (e : x.res F = w)
  subst w
  change (x.res F).below ℚ = _ at hw
  simpa using hw

lemma purse_finset (S : Finset (Place F)) :
    purse F E Q S = ∑ w ∈ S, rate F E Q w := by
  rw [purse,withDensity_apply _ (Finset.measurableSet _),lintegral_finset]
  simp

def localVAT (F : Level) (Q : Cut Seam) (t : Phase p × TimeAxis) : ℝ≥0∞ :=
  vat F (locus F t.1) Q t.2

lemma measurable_localVAT : Measurable (localVAT F (p := p) Q) := by
  have h : Measurable (fun t : Place F × TimeAxis => vat F t.1 Q t.2) :=
    measurable_from_prod_countable_right fun w => measurable_vat w Q
  exact h.comp ((measurable_locus.comp measurable_fst).prodMk measurable_snd)

def share (F : Level) (E Q : Cut Seam) (V : Set (Phase p)) : Measure (Phase p) :=
  income (localVAT F Q) V E

lemma share_eq (mU : MeasurableSet U) : share F E Q V U = two U V F E Q :=
  income_eq mU measurable_localVAT

lemma share_split (mV : MeasurableSet V) :
    share F E Q V univ + share F E Q Vᶜ univ =
      share F E Q (univ : Set (Phase p)) univ := by
  simp only [share,income_univ measurable_localVAT]
  rw [lintegral_add_compl _ mV,Measure.restrict_univ]

lemma share_all :
    share F E Q (univ : Set (Phase p)) univ = purse F E Q (home p F) := by
  let X (w : Place F) := {ψ : Phase p | locus F ψ = w}
  have m w : MeasurableSet (X w) := (measurableSet_singleton _).preimage measurable_locus
  have all : (⋃ w ∈ (finite_home (p := p) (F := F)).toFinset, X w) = univ :=
    eq_univ_of_forall fun ψ => mem_iUnion₂.mpr ⟨locus F ψ, by simpa using locus_mem (F := F) ψ, rfl⟩
  rw [share,income_univ measurable_localVAT,← all,lintegral_biUnion_finset _ (fun w _ => m w)]
  swap
  · exact fun _ _ _ _ ne => disjoint_left.mpr fun _ e e' => ne (e.symm.trans e')
  conv_rhs => rw [← finite_home.coe_toFinset,purse_finset]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  rw [setLIntegral_congr_fun (g := fun _ => ∫⁻ z, depth E z * vat F w Q z) (m w)]
  · rw [setLIntegral_const, rate,mul_comm]
    rw [show volume (X w) = _ from volume_locus (by simpa using hw)]
  · rintro ψ (e : locus F ψ = w)
    subst w
    rfl

lemma point_income (r s : ℝ≥0∞)
    (le : ∀ z, E.val z ≠ 0 → r ≤ vat F w Q z + s) :
    em E * (r * ENNReal.ofReal (F.mass w)) ≤
      rate F E Q w + em E * (s * ENNReal.ofReal (F.mass w)) := by
  rw [rate, mul_comm (ENNReal.ofReal _), ← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_left
  rw [← depth_mu, ← lintegral_mul_const _ (measurable_depth _),
    ← lintegral_mul_const _ (measurable_depth _), ← lintegral_add_right _ (by fun_prop)]
  refine lintegral_mono fun z => ?_
  by_cases e : E.val z = 0
  · simp [depth,e]
  · rw [← mul_add]
    exact mul_le_mul_right (le _ e) _

open Rx

def stopgap (F : Level) (E Q : Cut Seam) :=
  leastGuard F (ofSeam E.val) (ofSeam Q.val)

lemma stopgap_nn : 0 ≤ stopgap F E Q := leastGuard_nonneg _ _ _

lemma Tight.stopgap_le (h : Dyad F E Q) {A : Finset (Place F)}
    {η : ℝ} (pos : 0 < η) (t : Tight E Q A η) (hw : w ∈ A) (z) (hz : E.val z ≠ 0) :
    ENNReal.ofReal ((stopgap F E Q).down F w) ≤ vat F w Q z + ENNReal.ofReal η := by
  rw [← h.lvl.down_resTime] at hz
  have nn := potential_nonneg Q.property w (F.resTime z)
  rw [vat, ← ENNReal.ofReal_add nn pos.le]
  exact ENNReal.ofReal_le_ofReal (leastGuard_le (add_nonneg nn pos.le) (t w hw _ hz))

end

/-! ## Bounds on places -/

section

open Rx
open scoped Classical

def shadow (p : Primes) : Cut Pole →+o Axe p := cutMap (ordinary _)

def DY (p : Primes) (F : Level) (E Q : Cut Seam) : Axe p :=
  shadow p ⟨stopgap F E Q, stopgap_nn⟩

variable {S : Set (Place F)} {w : Place F}

lemma stopgap_inl (x : AbsPlace) :
    stopgap F E Q (.inl x) = (stopgap F E Q).down F (x.res F) :=
  ((leastGuard_level ..).down_res x).symm

def atom (F : Level) (E Q : Cut Seam) (w : Place F) : Cut Pole :=
  ⟨(stopgap F E Q).down F w • (Cell.place F w).pole,
   smul_nonneg (Pole.down_nonneg stopgap_nn w) (Cell.pole_nonneg _)⟩

lemma atom_inl (x : AbsPlace) : (atom F E Q w).val (.inl x) =
    if x.res F = w then stopgap F E Q (.inl x) else 0 := by
  by_cases e : x.res F = w <;> simp [atom,e,stopgap_inl]

lemma atom_inr (z : TimeAxis) : (atom F E Q w).val (.inr z) = 0 := by simp [atom]

def mote (p : Primes) (F : Level) (E Q : Cut Seam) (w : Place F) :=
  shadow p (atom F E Q w)

lemma stone_mote : Stone (mote p F E Q w) :=
  stone_of_pin (atom ..) atom_inr

lemma em_mote :
    em (mote p F E Q w) = ENNReal.ofReal ((stopgap F E Q).down F w) *
      ENNReal.ofReal (F.mass w) := by
  change ENNReal.ofReal (mass ((ordinary (RefinedPole p)) _)) = _
  rw [RefinesPole.mass_ordinary]
  simp [atom, ENNReal.ofReal_mul (Pole.down_nonneg stopgap_nn w)]

def stock (F : Level) (E Q : Cut Seam) (S : Set (Place F)) :=
  ((stopgap F E Q).finite_support_down F |>.inter_of_left S).toFinset

lemma stock_sub : (stock F E Q S : Set _) ⊆ S := by
  rw [stock,Finite.coe_toFinset]
  exact inter_subset_right

def plate (F : Level) (E Q : Cut Seam) (S : Set (Place F)) :=
  ∑ w ∈ stock F E Q S, atom F E Q w

lemma plate_val : (plate F E Q S).val = ∑ w ∈ stock F E Q S, (atom F E Q w).val := by
  let f : Cut Pole →+ Pole := ⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩
  exact map_sum f _ _

lemma plate_inr (z : TimeAxis) : (plate F E Q S).val (.inr z) = 0 := by simp [plate_val,atom_inr]

lemma plate_inl (x : AbsPlace) :
    (plate F E Q S).val (.inl x) = if x.res F ∈ S then stopgap F E Q (.inl x) else 0 := by
  simp [plate_val,atom_inl,stock,stopgap_inl]
  by_cases e : (stopgap F E Q).down F (x.res F) = 0 <;> simp [e]

def panel (p : Primes) (F : Level) (E Q : Cut Seam) (S : Set (Place F)) : Axe p :=
  shadow p (plate F E Q S)

lemma panel_sum : panel p F E Q S = ∑ w ∈ stock F E Q S, mote p F E Q w :=
  map_sum (shadow p) _ _

lemma panel_compl (S : Set (Place F)) :
    panel p F E Q S + panel p F E Q Sᶜ = DY p F E Q := by
  rw [panel,panel,← map_add]
  refine congrArg _ (Subtype.ext ?_)
  change (plate F E Q S).val + _ = stopgap F E Q
  ext (x|z)
  · by_cases e : x.res F ∈ S <;> simp [plate_inl,e]
  · rw [Pole.add_apply,plate_inr,plate_inr,zero_add]
    exact (leastGuard_pin _ _ _ z).symm

lemma panel_mote : panel p F E Q {w} = mote p F E Q w := by
  rw [panel,mote]
  refine congrArg _ (Subtype.ext ?_)
  ext (x|z)
  · simp [plate_inl,atom_inl]
  · rw [plate_inr,atom_inr]

lemma panel_apart (E' : Cut Seam) (hw : w ∉ S) :
    apart (mote p F E' Q w).val (panel p F E Q S).val := by
  refine RefinesPole.apart_ordinary ?_
  rintro (x|z)
  · by_cases e : x.res F = w <;> simp [plate_inl,atom_inl,e,hw]
  · simp [atom_inr]

lemma panel_home :
    panel p F E Q (home p F) = stamp (here (DY p F E Q)) := by
  have h : (plate F E Q (home p F)).val = RefinedPole.localPart p (stopgap F E Q) := by
    ext (x|z)
    · simp [plate_inl,RefinedPole.localPart_apply,home]
    · simp [plate_inr,RefinedPole.localPart_apply]
  refine Subtype.ext ?_
  change ordinary (RefinedPole p) (plate ..).val = _
  rw [h,RefinedPole.ordinary_localPart]
  rfl

namespace Valid
variable (v : Valid g) {D : T I p} {L : List (Job I p)}
include v

lemma insert_DY (h : Dyad F E Q) (eg : g.bar E ∈ L) (qg : g.bar Q ∈ L) :
    g.fee D L ≤ g.fee D (g.Y (DY p F E Q) :: L) := by
  have rule : g.Implied (g.bar E) (g.bar Q) (g.Y (DY p F E Q)) := v.rule (h.ruleY v.ne)
  exact rule _ _ ⟨_,eg,le_rfl⟩ ⟨_,qg,le_rfl⟩

private lemma point_shard {E₀ : Cut Seam} (h : Dyad F E Q) {η : ℝ} (pos : 0 < η)
    (t : Tight E Q ({w} : Finset (Place F)) η) :
    g.fee D [g.bar E,g.Y (mote p F E₀ Q w),g.bar Q] ≤
      g.c * (rate F E Q w + em E * (ENNReal.ofReal η * ENNReal.ofReal (F.mass w))) := by
  refine le_trans (v.clip (v.insert_DY h (by simp) (by simp))
    (panel_compl {w}) (by simp) (panel_apart (w := w) E₀ (by simp))) ?_
  rw [panel_mote]
  calc
    _ ≤ g.fee D [g.bar E,g.Y (mote p F E Q w)] := v.sub (by simp)
    _ = _ := v.strip _ stone_mote h.ck
    _ ≤ _ := by
      rw [em_mote]
      exact mul_le_mul_right (point_income _ _ (t.stopgap_le h pos (by simp))) _

private lemma point (h : Dyad F E Q) :
    g.fee D [g.Y (mote p F E Q w),g.bar E,g.bar Q] ≤ g.c * rate F E Q w := by
  rw [v.swap]
  refine v.slice h _ (linear_rate w Q) {w} (ENNReal.ofReal (F.mass w))
    ENNReal.ofReal_ne_top ?_ D
  exact fun _ pos _ h _ t _ => v.point_shard h pos t

private lemma panel_upper (h : Dyad F E Q) :
    g.fee D [g.Y (panel p F E Q S),g.bar E,g.bar Q] ≤ g.c * purse F E Q S := by
  refine le_trans ?_ (mul_le_mul_right (measure_mono (stock_sub (E := E) (Q := Q))) _)
  rw [panel_sum,purse_finset]
  generalize stock F E Q S = A
  induction A using Finset.induction_on generalizing D with
  | empty =>
    rw [Finset.sum_empty,map_zero,v.zero]
    exact zero_le
  | @insert w A ne ih =>
    rw [Finset.sum_insert ne,Finset.sum_insert ne,map_add,mul_add]
    exact (v.split ..).trans (add_le_add (v.point h) ih)

/-- Double prices at each place, by saturation with the global contact. -/
lemma place_sector (h : Dyad F E Q) (S : Set (Place F)) :
    g.fee D [g.Y (panel p F E Q S),g.bar E,g.bar Q] = g.c * purse F E Q S := by
  have m : MeasurableSet S := .of_discrete
  refine v.exact_piece ?_ ?_ (v.panel_upper h) (fun _ => v.panel_upper (S := Sᶜ) h)
  · rw [measure_add_measure_compl m]
    exact h.finite _
  rw [← map_add g.Y,panel_compl,measure_add_measure_compl m,h.budget, ← v.pair D h]
  exact v.insert_DY h (by simp) (by simp)

lemma home_sector (h : Dyad F E Q) :
    g.fee D [g.B (here (DY p F E Q)),g.bar E,g.bar Q] =
      g.c * share F E Q (univ : Set (Phase p)) univ := by
  rw [share_all, ← v.place_sector (D := D) h,panel_home]
  rfl

end Valid

end

/-! ## Joint phase sectors -/

section

private lemma tight_home (h : Dyad F E Q) {η : ℝ} (pos : 0 < η)
    (t : Tight E Q (finite_home (p := p) (F := F)).toFinset η)
    (mV : MeasurableSet V) :
    ∀ᵐ ψ, ψ ∈ V → ∀ z, E.val z ≠ 0 →
      band (portion (here (DY p F E Q)) V) ψ ≤ localVAT F Q (ψ,z) + ENNReal.ofReal η := by
  let d := here (DY p F E Q)
  filter_upwards [Duration.cut_ae mV d.val,
    RefinedPole.duration_ae p (stopgap F E Q)] with ψ e e'
  intro m z hz
  change ENNReal.ofReal (Duration.cut V d.val ψ) ≤ _
  rw [e,indicator_of_mem m,show d.val ψ = _ from e',stopgap_inl]
  exact t.stopgap_le h pos (finite_home.mem_toFinset.mpr (locus_mem ψ)) z hz

namespace Valid
variable (v : Valid g) {D : T I p} {L : List (Job I p)}
include v

private lemma per_guard (ck : E.val.Compact) (mU : MeasurableSet U)
    (eg : g.bar E ∈ L) (bg : g.B b ∈ L)
    (region : U = univ ∨ ∃ a, g.A a ∈ L ∧ On a U) :
    g.fee D L ≤ g.c * source E b U := by
  rcases region with rfl|⟨a,ag,ha⟩
  · rw [source_univ, ← v.strip_B (D := D) ck]
    exact v.sub (by simp [eg,bg])
  · refine le_trans ?_ (v.upper (D := D) ck mU ha)
    exact v.sub (by simp [ag,eg,bg])

lemma joint_upper (h : Dyad F E Q) (mU : MeasurableSet U) (mV : MeasurableSet V)
    (onV : On b V) (qg : g.bar Q ∈ L) (bg : g.B b ∈ L)
    (region : U = univ ∨ ∃ a, g.A a ∈ L ∧ On a U) :
    g.fee D (g.bar E :: L) ≤ g.c * share F E Q V U := by
  refine v.slice h _ (linear_income mU measurable_localVAT V)
    (finite_home (p := p)).toFinset 1 ENNReal.one_ne_top ?_ D
  rintro η pos R dy _ t D
  simp only [mul_one]
  refine le_trans (v.clip_phase (v.insert_DY dy (by simp) (by simp [qg]))
    (by simp [bg]) mV onV) ?_
  refine le_trans (v.per_guard dy.ck mU (by simp) List.mem_cons_self ?_) ?_
  · exact region.imp_right (fun ⟨a,h,h'⟩ => ⟨a,by simp [h],h'⟩)
  exact mul_le_mul_right
    (source_error mU mV portion_on measurable_localVAT _ (tight_home dy pos t mV)) _

open Rx

omit v in
private lemma share_finite (h : Dyad F E Q) (p : Primes) :
    share F E Q (univ : Set (Phase p)) univ ≠ ⊤ := by
  rw [share_all]
  exact h.finite _

lemma exact_marginal (h : Dyad F E Q) (mV : MeasurableSet V) (onV : On b V)
    (tgt : portion (here (DY p F E Q)) V ≤ b) :
    g.fee D [g.B b,g.bar E,g.bar Q] = g.c * share F E Q V univ := by
  refine v.exact_sector (fun V => share F E Q V univ) g.B ?_ (share_finite h p) (share_split mV)
    (v.home_sector h).ge mV onV tgt
  intro D U mU a ha
  rw [v.swap]
  exact v.joint_upper h .univ mU ha (by simp) (by simp) (.inl rfl)

lemma exact_joint (h : Dyad F E Q) (mU : MeasurableSet U) (mV : MeasurableSet V)
    (onU : On a U) (onV : On b V)
    (src : portion (here (guard p F (ofSeam E.val.transpose) (ofSeam Q.val.transpose))) U ≤ a)
    (tgt : portion (here (DY p F E Q)) V ≤ b) :
    g.fee D [g.A a,g.B b,g.bar E,g.bar Q] = g.c * two U V F E Q := by
  let H := guard p F (ofSeam E.val.transpose) (ofSeam Q.val.transpose)
  rw [← share_eq mU]
  refine v.exact_src _ ?_ h.ck (by simp) (b := b) (by simp) ?_
    (v.exact_marginal h mV onV tgt).symm (H := H) ?_ mU onU src
  · have hf := share_finite h p
    rw [← share_split mV] at hf
    exact (ENNReal.add_ne_top.mp hf).1
  · intro D U mU a ha
    have e := v.joint_upper (L := [g.A a,g.B b,g.bar Q]) (D := D) h mU mV onV
      (by simp) (by simp) (.inr ⟨a,by simp,ha⟩)
    exact (v.sub (by simp)).trans e
  · have rule : g.Implied (g.bar E) (g.bar Q) (g.X H) := v.rule (h.ruleX v.ne)
    exact rule _ _ ⟨_,by simp,le_rfl⟩ ⟨_,by simp,le_rfl⟩

end Valid

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll
