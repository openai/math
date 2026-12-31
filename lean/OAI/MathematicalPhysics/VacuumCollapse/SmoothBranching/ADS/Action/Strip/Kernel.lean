module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAdapterRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Strip prices of retarded homotopies

Work on the open physical half and open strip (`weave T`).
`Shaft` fixes one strip of comparison, price rulers and scales.
`Gain` covers the retarded operators of the recovery identities
on the physical half.

* `Gain.pay` : mid price (amplitude / width) maps to low price (amplitude).
* `Gain.spike` : input with spike cancellation has output of mid price.
* Vertical special case: `Shaft.recover` for time primitives.

Inputs are differences of histories, vanishing before the active strip.
Near the center we apply the straight-line kernel representation at
short lags and the integration estimates of `Ruler`.
In the exterior, where the rulers are isotropic, use the retarded
sup estimate on cutoff data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction

open Ultra Filter Set
open scoped FastInstances FastInstances.Normed
open scoped Real ContDiff Topology
sb_fix_matrix

open Ruler Reflection RM MeasureTheory

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Gain (O : (ESU → E) → ESU → F) : Prop where
  half : HalfGain O
  op : ∃ H : PhysicalOp E F, ∃ R : S3 → E → E,
    Retarded H ∧ (∀ v, Cm S3 ∞ (fun q => R q v)) ∧
      (∀ q, IsLinearMap ℝ (R q)) ∧ O = oneSide H R

section
variable [ReflectionAPI] [Primitive] [PrimitivePhysical] [Recovery]
open ReflectionAPI

lemma gainA₂ : Gain halfA₂ := by
  have t := turnTwo_turns turnAlg_unit.toTurns
  refine ⟨gain_halfA₂, _, _, retarded_ha₂, fun x => (t.smooth x).neg, fun q => ?_, rfl⟩
  constructor
  · intro x y
    rw [(t.lin q).map_add, neg_add]
  · intro a x
    rw [(t.lin q).map_smul, smul_neg]

lemma gainC₂ : Gain halfC₂ := by
  have t := turnTwo_turns turnLor_unit.toTurns
  exact ⟨gain_halfC₂, _, _, retarded_hc₂, t.smooth, t.lin, rfl⟩

lemma gainC₃ : Gain halfC₃ := by
  have t := turnTri_turns turnLor_unit.toTurns
  exact ⟨gain_halfC₃, _, _, retarded_hc₃, t.smooth, t.lin, rfl⟩

lemma gainR₂ : Gain halfR₂ := by
  have t := turnTwo_turns turnLor_unit.toTurns
  exact ⟨gain_halfR₂, _, _, retarded_rc₂, t.smooth, t.lin, rfl⟩

end

private def flip (p : ESU) : ESU :=
  if 0 ≤ ESU.z p then p else ESU.mirror p

private lemma flip_time (p : ESU) : (flip p).1 = p.1 := by unfold flip; split <;> rfl

private lemma flip_inside {p : ESU} (hp : ESU.z p ≠ 0) : 0 < ESU.z (flip p) := by
  unfold flip
  split
  · exact lt_of_le_of_ne ‹_› (Ne.symm hp)
  · rw [ESU.z_mirror]
    exact neg_pos.mpr (lt_of_not_ge ‹_›)

private lemma zCont : Continuous ESU.z := (ESU.cm_z (k := 0)).continuous

private lemma doubleZero {R : S3 → E → E} (hl : ∀ q, IsLinearMap ℝ (R q))
    {f : ESU → E} {p} (hz : f (flip p) = 0) :
    doubled R f p = 0 := by
  unfold doubled; unfold flip at hz
  split
  · rwa [ite_eq_left ‹_›] at hz
  · rw [ite_eq_right ‹_›] at hz
    change R _ (f (ESU.mirror _)) = _
    rw [hz, (hl _).map_zero]

section

variable [FiniteDimensional ℝ E] {R : S3 → E → E}
    (hd : ∀ v, Cm S3 ∞ (fun q => R q v))
    (hl : ∀ q, IsLinearMap ℝ (R q))
include hd hl

private def reflector (hl : ∀ q, IsLinearMap ℝ (R q)) (p : ESU) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap ((hl p.2).mk' _)

private lemma smooth_reflector : Cm ESU ∞ (reflector hl) :=
  fun p => cmAt_of_apply_CLM fun v => (hd v).comp (cd_snd S3.reg) p

private lemma doublePW {f : ESU → E} (hf : Cm ESU ∞ f) : PW univ (doubled R f) := by
  apply Twin.pw (a := f) (b := fun p => reflector hl p (f (ESU.mirror p)))
  constructor
  · exact fun p hp => ite_eq_left (le_of_lt hp.2)
  · exact fun p hp => ite_eq_right (not_le_of_gt hp.2)
  · exact fun _ _ => Eventually.of_forall hf
  · exact fun _ _ => Eventually.of_forall
      ((smooth_reflector hd hl).clm_apply (hf.comp ESU.cd_mirror))

private lemma double_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {f}, Cm ESU ∞ f →
    ∀ p, ESU.z p ≠ 0 → eNorm k (doubled R f) p ≤ C * eNorm k f (flip p) := by
  have l : Cm ESU k (reflector hl) := (smooth_reflector hd hl).of_le (by exact_mod_cast le_top (α := ℕ∞))
  obtain ⟨C,hC,hc⟩ := ESU.isCylFrame.frNorm_bound_stationary (k := k)
    (f := reflector hl) isCompact_univ (fun _ _ => l _) (fun _ _ => rfl)
  obtain ⟨D,hD,hb⟩ := ESU.isCylFrame.exists_frNorm_comp ESU.isCylFrame E
    (P := ESU.mirror) (k := k) isCompact_univ (fun _ _ => ESU.cd_mirror _) (fun _ _ => rfl)
  refine ⟨max 1 (2^k * C * D), by positivity, ?_⟩
  intro f hf p hp
  unfold eNorm flip
  split
  · have he : doubled R f =ᶠ[𝓝 p] f :=
      (zCont.continuousAt.eventually (lt_mem_nhds (lt_of_le_of_ne ‹_› hp.symm))).mono
        fun _ h => ite_eq_left (le_of_lt h)
    rw [frNorm_congr he]
    exact le_mul_of_one_le_left frNorm_nonneg (le_max_left ..)
  · have he : doubled R f =ᶠ[𝓝 p] fun x => reflector hl x ((f ∘ ESU.mirror) x) :=
      (zCont.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge ‹_›))).mono
        fun _ h => ite_eq_right (not_le_of_gt h)
    have m : Cm ESU k f := hf.of_le (by exact_mod_cast le_top (α := ℕ∞))
    rw [frNorm_congr he]
    refine (ESU.isDFrame.frNorm_clm_apply (l p) ((m.comp ESU.cd_mirror) p)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) frNorm_nonneg)
    rw [mul_assoc _ D]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hc _ trivial) (by positivity))
      (hb p trivial f (m _)) frNorm_nonneg (by positivity)

end

lemma lockFinite {α : Type*} {s : Finset α} {x : Hy α}
    (h : Ev (x ∈ s)) : ∃ y ∈ s, Ev (x = y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty _ h.exists.choose_spec).elim
  | @insert a s _ ih =>
    rcases ev_or.mp (h.mono fun h => Finset.mem_insert.mp h) with he|he
    · exact ⟨a, by simp, he⟩
    · obtain ⟨y,hy,he⟩ := ih he
      exact ⟨y, by simp [hy], he⟩

private lemma chargeWords {b : Budget} {f : Hy (ESU → E)} {p : Hy ESU} {k : ℕ} {A : Hy ℝ}
    (h : ∀ w : List (Fin 4), w.length ≤ k → ‖Ederivs w f p‖ ≲[b] A) :
    eNorm k f p ≲[b] A := by
  have hm : Ev (∃ w ∈ frWords 4 k, eNorm k f p = ‖Ederivs w f p‖) :=
    .of_forall (Finset.exists_mem_eq_sup' (frWords_nonempty 4 k) _)
  obtain ⟨w, hw⟩ := ev_exists.mp hm
  obtain ⟨v,hv,he⟩ := lockFinite hw.left
  have ht : Ev (eNorm k f p = ‖Ederivs v f p‖) := by
    filter_upwards [hw, he] with i hw he
    exact he ▸ hw.2
  aprice [ht, h v (mem_frWords.mp hv)]

/-- The short-lag specialization of `Retarded.sup`.
At order j give eNorm a loss `l ^ (-j)`. -/
private lemma price_sup {b : Budget} {H : PhysicalOp E F} (hr : Retarded H)
    (w : List (Fin 4)) {l A : Hy ℝ} (hl : Ev (0 < l ∧ l ≤ 1))
    {p : Hy ESU} {f : Hy (ESU → E)}
    (hp : Ev (ESU.z p ≠ 0)) (hf : Ev (PW univ f))
    (he : Ev (∀ y ∈ splitSlab (lagPast p), y.1 < p.1 - l → f =ᶠ[𝓝 y] 0))
    (hj : ∀ j ≤ w.length, ∀ y : Hy ESU, Ev (y ∈ splitSlab (lagPast p)) →
      eNorm j f y ≲[b] A / l ^ j) :
    ‖Ederivs w (H f) p‖ ≲[b] (A / l ^ w.length) * l := by
  obtain ⟨C,hC,hc⟩ := hr.sup w.length
  obtain ⟨D,ho,hD,hd⟩ := b.uniform
    (fun z : ℕ × ESU => z.1 ≤ w.length ∧ z.2 ∈ splitSlab (lagPast p))
    (fun z => eNorm z.1 f z.2) (fun z => A / l ^ z.1) (by
      intro z hz
      obtain ⟨j,hk,hzj⟩ := lockFinite (s := Finset.Iic w.length)
        (hz.left.mono fun h => Finset.mem_Iic.mpr h)
      have hx := hj j (Finset.mem_Iic.mp hk) z.2 hz.right
      obtain ⟨D,ho,hD,hx'⟩ := hx
      exact ⟨D,ho,hD, (hzj.and hx').mono fun h => by
        change |eNorm z.1 f z.2| ≤ D * |A / l ^ z.1|
        rw [h.1]; exact h.2⟩)
  let B : Hy ℝ := D * |A / l ^ w.length|
  have hb : Ev (‖Ederivs w (H f) p‖ ≤ C * (B * l + l * B)) := by
    filter_upwards [hl,hp,hf,he,hD,hd] with i hl hp hf he hD hd
    have l0 := hl.1
    let s : Set ℝ := Icc (p.1 - l) p.1
    let L := s.indicator (fun _ => B)
    have hL : IntegrableOn L (lagPast p) volume :=
      (integrableOn_const (s := lagPast p) (C := B) measure_Icc_lt_top.ne).indicator measurableSet_Icc
    have ha : 0 ≤ B*l := by unfold B; positivity
    have hI : ∫ t in lagPast p, L t = l * B := by
      have hs : lagPast p ∩ s = s :=
        inter_eq_self_of_subset_right (Icc_subset_Icc_left (sub_le_sub_left hl.2 _))
      dsimp only [L]
      rw [setIntegral_indicator measurableSet_Icc, hs, setIntegral_const]
      unfold s
      rw [Real.volume_real_Icc, sub_sub_cancel, max_eq_left l0.le, smul_eq_mul]
    rw [← hI]
    refine hc hp hf ha hL ?_ ?_ w rfl
    · intro v hv y hy
      refine (norm_frDs_le_frNorm (le_refl v.length)).trans ?_
      refine (le_abs_self _).trans ((hd (v.length,y) ⟨hv.le,hy⟩).trans ?_)
      change D * |A / l ^ v.length| ≤ D * |A / l ^ w.length| * l
      simp only [abs_div, abs_pow, abs_of_pos l0, mul_assoc, div_mul_eq_mul_div]
      gcongr 1
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one l0.le hl.2 hv) (abs_nonneg _)
    · intro v hv y hy
      refine (norm_frDs_le_frNorm hv.le).trans ?_
      unfold L
      rcases lt_or_ge y.1 (p.1 - l) with hy'|hy'
      · have hy'' : y.1 ∉ s := fun h => not_le_of_gt hy' h.1
        rw [frNorm_congr (he y hy hy'), frNorm_zero_fun, indicator_of_notMem hy'']
      · rw [indicator_of_mem (show y.1 ∈ s from ⟨hy',hy.1.2⟩)]
        exact (le_abs_self _).trans (hd (w.length,y) ⟨le_rfl,hy⟩)
  unfold B at hb
  have hc' : D ≲[b] 1 := b.of_at ho (hD.mono fun d => by rw [abs_of_pos d, abs_one, mul_one])
  aprice [hb,hc']

/-! ### Geometry of short rays -/

lemma center_z {x : V 4} (hx : ρ x < π / 2) : 0 < ESU.z (ESU.exp x) := by
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨(neg_neg_of_pos Real.pi_div_two_pos).trans_le (rad_nonneg _),hx⟩

lemma mapsLogInterior {I} {p : ESU} (hp : p.1 ∈ I) (hz : 0 < ESU.z p) :
    ESU.log p ∈ core I := by
  have hχ : ESU.chi p < π / 2 := Real.arccos_lt_pi_div_two.mpr hz
  exact ⟨hp, (ESU.rad_log (hχ.trans (half_lt_self Real.pi_pos))).trans_lt hχ⟩

variable [Request] [Design]

section

variable [Moment]

private def tick : ℝ := 32 * r2

private lemma tick_pos : 0 < tick := mul_pos (by norm_num) r2_pos

lemma weave_open {T} : IsOpen (weave T) := openCore isOpen_Ioo

lemma weave_slab {T x} (hx : x ∈ weave T) : ESU.exp x ∈ iSlab (Iic T) :=
  ⟨hx.1.2.le,(center_z hx.2).le⟩

private lemma tick_old {T u} (ht : T ∈ tops) (hu : u ≤ T) : u - tick < time (-9) := by
  have := hu.trans ht.2
  unfold tick; unfold time at *
  linarith only [this, r2_pos]

private lemma headroom {x : V 4} {v : V 3} (hv : rad v ≤ 1/2) (hg : ρ x + tick*2 < π/2)
    {t} (ht : t ∈ Icc (-tick) 0) : ρ (x + t • vecT 1 v) < π/2 := by
  have hd := (le_abs_self _).trans (ρ_sub (x+t • vecT 1 v) x)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonpos ht.2] at hd
  have hs := mul_le_mul (neg_le.mp ht.1) (vector_le hv) (norm_nonneg _) tick_pos.le
  linarith only [hd,hs,hg]

private theorem in_weave {T x} (hx : x ∈ weave T) (ha : time (-9) ≤ x 0)
    {v : V 3} (hv : rad v ≤ 1/2) (hg : v = 0 ∨ ρ x + tick*2 < π/2)
    {t} (ht : t ∈ Icc (-tick) 0) :
    x + t • vecT 1 v ∈ weave T := by
  constructor
  · change x 0 + t * 1 ∈ _
    have := hx.1.2
    obtain ⟨l,u⟩ := ht
    constructor
    · unfold tick at l
      unfold time at *
      linarith only [l, ha, r2_pos]
    · linarith only [u, this]
  rcases hg with rfl|hg
  · have he : space (x+t • vecT 1 0) = space x := by
      ext i
      fin_cases i <;>
        change _ + t * 0 = _ <;> rw [mul_zero, add_zero] <;> rfl
    unfold ρ; rw [he]; exact hx.2
  · exact headroom hv hg ht

def OldZero (f : ESU → E) := EqOn f 0 (iSlab (Iic (time (-9))))

private lemma OldZero.double {R : S3 → E → E} (hl : ∀ q, IsLinearMap ℝ (R q))
    {f} (hf : OldZero f) {p : ESU} (hp : p.1 ≤ time (-9)) (hz : ESU.z p ≠ 0) :
    doubled R f p = 0 :=
  doubleZero hl (hf ⟨(flip_time p).trans_le hp, (flip_inside hz).le⟩)

end

variable [Scene]
variable {T : Hy ℝ} {x : Hy (V 4)} {f : Hy (ESU → E)}

structure Shaft (q : Hy (V 4 → ℝ)) (n ν T : Hy ℝ) : Prop where
  scales : Scales n ν
  top : Ev (T ∈ tops)
  cells : Across (mat T) (Cell q)

structure Backed (T : Hy ℝ) (g : Hy (V 4 → G)) : Prop where
  smooth : Across (weave T) fun y => Ev (ContDiffAt ℝ ∞ g y)
  zero : Across (weave T) fun y => Ev (y 0 < time (-9)) → Ev (g =ᶠ[𝓝 y] 0)

structure Spool (f : Hy (ESU → E)) : Prop where
  smooth : Ev (Cm ESU ∞ f)
  zero : Ev (OldZero f)

lemma Spool.backed (hf : Spool f) : Backed T (read f) where
  smooth _ _ := hf.smooth.mono fun h => cd_read (h _)
  zero := by
    intro x hx ha
    filter_upwards [hf.zero,hx,ha] with i hf hx ha
    filter_upwards [weave_open.mem_nhds hx,
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds ha)] with y hy he
    exact hf ⟨(show y 0 < _ from he).le,(weave_slab hy).2⟩

lemma Spool.apply {O : (ESU → E) → ESU → F} (hf : Spool f) (h : HalfGain O) : Spool (O f) :=
  ⟨hf.smooth.mono h.cm, hf.zero.mono h.through_zero⟩

private structure Run (T : Hy ℝ) (x : Hy (V 4)) (v : Hy (V 3)) : Prop where
  ok : Ev (x ∈ weave T ∧ time (-9) ≤ x 0)
  slow : Ev (rad v ≤ 1/2)
  room : Ev (v = 0 ∨ ρ x + tick*2 < π/2)

variable {v : Hy (V 3)}

private lemma Run.weave (h : Run T x v) {t : Hy ℝ} (ht : Ev (t ∈ Icc (-tick) 0)) :
    Ev (x + t • vecT 1 v ∈ weave T) := by
  filter_upwards [h.ok,h.slow,h.room,ht] with i hx hv hr ht
  exact in_weave hx.1 hx.2 hv hr ht

private lemma Run.tail (h : Run T x v) (htop : Ev (T ∈ tops))
    {g : Hy (V 4 → G)} (hg : Backed T g) :
    Ruler.Tail (vecT 1 v) x (-tick) g where
  smooth := ev_forall.mpr fun _ => ev_imp.mpr fun ht => hg.smooth (h.weave ht)
  bottom := by
    have ht : Ev (-tick ∈ Icc (-tick) 0) :=
      .of_forall ⟨le_rfl,neg_nonpos.mpr tick_pos.le⟩
    refine hg.zero (h.weave ht) ?_
    filter_upwards [h.ok,htop] with i hx ht
    change x 0 + -tick * 1 < _
    rw [mul_one, ← sub_eq_add_neg]
    exact tick_old ht hx.1.1.2.le

variable {q : Hy (V 4 → ℝ)} {n ν A : Hy ℝ} {k : ℕ}

lemma Shaft.cell (hs : Shaft q n ν T) (hx : Ev (x ∈ weave T)) : Cell q x :=
  hs.cells (hx.mono fun h => toMat _ h)

variable [Sparse]

private lemma Run.line (h : Run T x v) (hs : Shaft q n ν T) :
    Ruler.Line coin q (vecT 1 v) x r2 n (-tick) where
  toTrim := hs.scales.trim
  neg := .of_forall (neg_neg_of_pos tick_pos)
  len := by unfold tick; aprice []
  reg _ ht := (hs.cell (h.weave ht)).regular v h.slow

lemma Shaft.spot (hs : Shaft q n ν T) (hx : Ev (x ∈ weave T)) :
    Spot coin q r2 (waist q n x) x := (hs.cell hx).spot hs.scales

lemma Shaft.recover [CompleteSpace G] (hs : Shaft q n ν T)
    {g : Hy (V 4 → G)} (hg : Backed T g)
    (hd : Across (weave T) (fun x => Mid coin k q r2 n x A (along up g))) :
    Across (weave T) (fun x => Low coin k q r2 n x A g) := by
  intro x hx
  by_cases ha : Ev (time (-9) ≤ x 0)
  · have hr : Run T x 0 :=
      ⟨hx.and ha, .of_forall (by simp), .of_forall (.inl rfl)⟩
    exact (hr.line hs).recover (hr.tail hs.top hg) fun _ ht => hd (hr.weave ht)
  · exact Tight.zero.congr (hg.zero hx ((ev_not.mpr ha).mono fun h => lt_of_not_ge h))

/-! ### Isotropic prices by the sup estimate -/

private lemma tick_small (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : Ev (C * tick < δ) := by
  unfold tick; aprice [hδ,r2Fine]

private lemma tick_short {δ : ℝ} (hδ : 0 < δ) : Ev (0 < tick ∧ tick ≤ δ) :=
  (tick_small 1 hδ).mono fun h => ⟨tick_pos, by simpa using h.le⟩

omit [Sparse] in
private lemma tick_pow (k : ℕ) : tick ^ k ≐[coin] r2 ^ k := by
  have he : Ev (tick ^ k = 32 ^ k * r2 ^ k) := .of_forall (mul_pow _ _ _)
  aprice [he, show (0:ℝ)<32^k by positivity]

variable {O : (ESU → E) → ESU → F}

private lemma Gain.isotropic [FiniteDimensional ℝ E]
    (h : Gain O) (hs : Shaft q n ν T) (hx : Ev (x ∈ weave T)) (hf : Spool f)
    (hf' : ∀ j ≤ k, Across (weave T)
      (fun y => eNorm j f (ESU.exp y) ≲[coin] (A / r2) / r2 ^ j)) :
    Low coin k q r2 n x A (read (O f)) := by
  apply (hs.spot hx).of_words (hf.smooth.mono fun hd => h.half.cm hd _)
  obtain ⟨H,R,hr,hd,hl,rfl⟩ := h.op
  intro w hw
  have hp := hx.mono fun h => center_z h.2
  have pw := hf.smooth.mono fun h => doublePW hd hl h
  have eq : Ev (Ederivs w (oneSide H R f) (ESU.exp x) =
      Ederivs w (H (doubled R f)) (ESU.exp x)) := by
    filter_upwards [hp] with i hp
    apply frDs_congr
    exact (zCont.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hz =>
      halfExt_half (le_of_lt hz)
  have old : Ev (∀ y : ESU, ESU.z y ≠ 0 → y.1 < time (-9) →
      doubled R f =ᶠ[𝓝 y] 0) := by
    filter_upwards [hf.zero] with i he
    intro y hz ha
    filter_upwards [zCont.continuousAt.eventually_ne hz,
      continuous_fst.continuousAt.eventually (gt_mem_nhds ha)] with z hz ha
    exact he.double hl (le_of_lt ha) hz
  have low : ‖Ederivs w (H (doubled R f)) (ESU.exp x)‖ ≲[coin]
      ((A / r2) / tick ^ w.length) * tick := by
    refine price_sup hr w (tick_short zero_lt_one)
      (hp.mono fun h => h.ne') pw ?_ ?_
    · filter_upwards [hx,hs.top,old] with i hx ht he
      exact fun y hy ha => he y hy.2 (ha.trans (tick_old ht hx.1.2.le))
    · intro j hj y hy
      by_cases ha : Ev (time (-9) ≤ y.1)
      · have he : Ev (ESU.log (flip y) ∈ weave T) := by
          filter_upwards [ha,hx,hy] with i ha hx hy
          refine mapsLogInterior ?_ (flip_inside hy.2)
          rw [flip_time]
          exact ⟨(time_mono (by norm_num)).trans_le ha, hy.1.2.trans_lt hx.1.2⟩
        obtain ⟨C,hC,hc⟩ := double_le hd hl j
        have hd : Ev (|eNorm j (doubled R f) y| ≤
            C * eNorm j f (ESU.exp (ESU.log (flip y)))) := by
          filter_upwards [hf.smooth,hy] with i hf hy
          rw [abs_of_nonneg frNorm_nonneg, halfEL (flip_inside hy.2).le]
          exact hc hf y hy.2
        aprice [hd,hf' j (hj.trans hw) he,tick_pow j]
      · have he : Ev (eNorm j (doubled R f) y = 0) := by
          filter_upwards [old,hy,ev_not.mpr ha] with i old hy ha
          exact (frNorm_congr (old y hy.2 (lt_of_not_ge ha))).trans frNorm_zero_fun
        aprice [he]
  have tc : tick ≐[coin] r2 := by simpa using tick_pow 1
  aprice [low,eq.mono (fun h => congrArg norm h),tc,tick_pow w.length,r2Fine]

/-! ### Exterior localization -/

omit [Request] [Design] [Scene] [Sparse] in
private lemma exteriorCut {a : ℝ} (ha : 0 < a) (hs : 2*a < π) :
    ∃ β : ESU → ℝ, Cm ESU ∞ β ∧
      (∀ p, ESU.chi p < a → β p = 0) ∧ (∀ p, 2*a < ESU.chi p → β p = 1) := by
  have haa : a < 2*a := by linarith
  let u := Real.cos a
  let v := Real.cos (2*a)
  have hv : 0 < u-v := sub_pos.mpr (Real.strictAntiOn_cos
    ⟨ha.le,(haa.trans hs).le⟩ ⟨by positivity,hs.le⟩ haa)
  let F (t : ℝ) := Real.smoothTransition ((u-t)/(u-v))
  have hF : ContDiff ℝ ∞ F :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  refine ⟨F ∘ ESU.z, ESU.cm_z.postcomp hF, ?_, ?_⟩
  · intro p hp
    have h : u ≤ ESU.z p := by
      by_contra! h
      have : a ≤ ESU.chi p :=
        (Real.arccos_cos ha.le (haa.trans hs).le).symm.trans_le
          (Real.arccos_le_arccos h.le)
      exact hp.not_ge this
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hv.le)
  · intro p hp
    have h : ESU.z p ≤ v := by
      by_contra! h
      have : ESU.chi p ≤ 2*a :=
        (Real.arccos_le_arccos h.le).trans_eq (Real.arccos_cos (by positivity) hs.le)
      exact hp.not_ge this
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div hv).mpr (sub_le_sub_left h _))

omit [Request] [Design] [Scene] [Sparse] in
private lemma flip_far {a : ℝ} {χ : ℝ} (h₁ : 3*a < χ) (h₂ : χ ≤ π/2)
    {p : ESU} (hp : |ESU.chi p - χ| < a) : 2*a < ESU.chi (flip p) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hp
  unfold flip; split
  · linarith
  · rw [show ESU.chi (ESU.mirror p) = π - ESU.chi p by
      change Real.arccos (ESU.z _) = _
      rw [ESU.z_mirror, Real.arccos_neg]
      rfl]
    linarith

private lemma Gain.abate [FiniteDimensional ℝ E] (h : Gain O)
    (ht : Ev (T ∈ tops)) (hx : Ev (x ∈ weave T))
    {a : ℝ} (ha : 0 < a) (hoff : Ev (3*a < ρ x)) (hf : Spool f)
    (hf' : Ev (∀ p, 2*a < ESU.chi p → f p = 0)) :
    Ev (read (O f) =ᶠ[𝓝 x] 0) := by
  obtain ⟨H,R,hr,hd,hl,rfl⟩ := h.op
  obtain ⟨δ,C,hδ,_,hc⟩ := hr.speed
  filter_upwards [ht,hx,hoff,hf.zero,hf.smooth,hf',tick_short hδ,tick_small C ha]
    with i ht hx hoff h0 hf hf' htick hC
  filter_upwards [weave_open.mem_nhds hx,
    continuous_ρ.continuousAt.eventually (lt_mem_nhds hoff)] with y hy hy'
  refine (halfExt_half (weave_slab hy).2).trans (hc htick.1 htick.2 (doublePW hd hl hf) ?_ ?_)
  · exact fun p hp => h0.double hl (hp.1.2.trans (tick_old ht hy.1.2.le).le) hp.2
  · intro p _ hp
    rw [ESU.chi_exp (hy.2.trans (half_lt_self Real.pi_pos)).le] at hp
    exact doubleZero hl (hf' _ (flip_far hy' hy.2.le (hp.trans_lt hC)))

private def Off (T : Hy ℝ) (k : ℕ) (q : Hy (V 4 → ℝ)) (n A : Hy ℝ)
    (f : Hy (ESU → E)) : Prop :=
  Across (weave T) fun y => Ev (waist q n y = r2) → Low coin k q r2 n y (A / r2) (read f)

private lemma Gain.exterior [FiniteDimensional ℝ E] (h : Gain O) (hs : Shaft q n ν T)
    (hx : Ev (x ∈ weave T))
    {a : ℝ} (ha : 0 < a) (ha' : 2*a < π) (hoff : Ev (3*a < ρ x)) (hf : Spool f)
    (hcost : Off T k q n A f) :
    Low coin k q r2 n x A (read (O f)) := by
  obtain ⟨β,hd,hβ,hβ'⟩ := exteriorCut ha ha'
  let g : Hy (ESU → E) := fun p => β p • f p
  have hg : Spool g := by
    refine ⟨hf.smooth.mono (fun h => hd.smul h), hf.zero.mono ?_⟩
    intro i h p hp
    change β p • f p = 0
    rw [show f p = 0 from h hp, smul_zero]
  have hsub : Spool (f-g) :=
    ⟨(hf.smooth.and hg.smooth).mono (fun h => h.1.sub h.2),
     (hf.zero.and hg.zero).mono fun h _ hp =>
      sub_eq_zero.mpr ((h.1 hp).trans (h.2 hp).symm)⟩
  have eq := h.abate hs.top hx ha hoff hsub (.of_forall (by
    intro i p hp
    change f p - β p • f p = 0
    rw [hβ' p hp, one_smul, sub_self]))
  refine Tight.congr (h.isotropic hs hx hg ?_) (eq.mono fun he =>
    he.mono fun y hy => by
      change O (f - g) (ESU.exp y) = 0 at hy
      rw [h.half.sub] at hy
      exact sub_eq_zero.mp hy)
  intro j hj y hy
  by_cases hr : Ev (ρ y < a)
  · have he : Ev (eNorm j g (ESU.exp y) = 0) := by
      filter_upwards [hy,hr] with i hy hr
      have he : ESU.chi (ESU.exp y) < a :=
        (ESU.chi_exp (hy.2.trans (half_lt_self Real.pi_pos)).le).trans_lt hr
      refine (frNorm_congr ?_).trans frNorm_zero_fun
      filter_upwards [ESU.continuous_chi.continuousAt.eventually (gt_mem_nhds he)]
        with p hp
      change β p • f p = 0
      rw [hβ p hp, zero_smul]
    aprice [he]
  · have hw : Ev (waist q n y = r2) := by
      apply (hs.cell hy).full hs.scales
      have ha₀ : Ev (1.19*r0 < a) := by unfold r0; price [ha]
      exact ((ev_not.mpr hr).and ha₀).mono fun h he => h.1 (he.2.trans h.2)
    have hs' := hs.spot hy
    have βlow : Low coin k q r2 n y 1 (read β) :=
      hs'.tight (.of_compact compactDish
        (fun _ _ => (cd_read (hd _)).of_le (by exact_mod_cast le_top (α := ℕ∞))) hs'.here)
    have glow : Low coin k q r2 n y (A/r2) (read g) :=
      fun _ _ _ _ hp => ((βlow hp).smul (hcost hy hw hp) (.const ..)).mono (by aprice [])
    refine chargeWords fun w hwj => ?_
    have hb := hs'.words (hg.smooth.mono fun h => h _) glow w (hwj.trans hj)
    have hpow : Ev (r2 ^ j ≤ waist q n y ^ w.length ∧ 0 < r2 ^ j) := by
      have : Ev (r2 < 1) := by aprice [r2Fine]
      filter_upwards [hw,this] with i hw hr
      rw [hw]
      exact ⟨pow_le_pow_of_le_one r2_pos.le hr.le hwj,pow_pos r2_pos _⟩
    aprice [hb,hpow]

/-! ### The center integral -/

private def disk : Set (V 3) := {v | rad v ≤ 1/2}

omit [Request] [Design] [Scene] [Sparse] in
private lemma diskCompact : IsCompact disk :=
  (isCompact_closedBall (0 : V 3) (1/2)).of_isClosed_subset
    (isClosed_le continuous_rad continuous_const)
    (fun _ hv => Metric.mem_closedBall.mpr
      ((dist_zero_right _).trans_le ((norm_le_rad _).trans hv)))

private def lapel (K : V 4 × V 3 × ℝ → E →L[ℝ] F) (v : V 3) (z : V 4 × ℝ) :=
  K (z.1,v,-z.2)

omit [Scene] [Sparse] in
private lemma centerIntegral [Moment]
    {K : V 4 × V 3 × ℝ → E →L[ℝ] F}
    (hk : ∀ x v s, 1/2 < rad v → K (x, v, s) = 0)
    {y : V 4} (h : ρ y + tick*2 < π/2)
    (R : S3 → E → E) (f : ESU → E) :
    (∫ v, ∫ s in Ioc 0 tick,
      K (y,v,s) (doubled R f (ESU.exp (y-s • vecT 1 v)))) =
      ∫ v in disk, lag (vecT 1 v) (-tick) (lapel K v) (read f) y := by
  have ht : -tick ≤ 0 := neg_nonpos.mpr tick_pos.le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk)]
  · refine setIntegral_congr_fun diskCompact.measurableSet fun v hv => ?_
    let g (s : ℝ) := K (y,v,s) (doubled R f (ESU.exp (y-s • vecT 1 v)))
    rw [← intervalIntegral.integral_of_le tick_pos.le]
    have he := intervalIntegral.integral_comp_neg (a := -tick) (b := 0) g
    rw [neg_zero,neg_neg] at he
    refine he.symm.trans (intervalIntegral.integral_congr ?_)
    rw [uIcc_of_le ht]
    intro t ht
    dsimp only [g,doubled]
    rw [neg_smul, sub_neg_eq_add, ite_eq_left (center_z (headroom hv h ht)).le]
    rfl
  · intro v hv
    have he := fun s => hk y v s (lt_of_not_ge hv)
    simp only [he, zero_apply, integral_zero]

private lemma lapel_coat
    {L : V 3 → V 4 × ℝ → E}
    (hl : ContDiff ℝ ∞ (Function.uncurry L))
    (hx : Ev (x ∈ dish)) (hv : Ev (v ∈ disk)) :
    Coated coin k x (-tick) (L v) := by
  intro t ht
  have hm : Ev ((x,t) ∈ dish ×ˢ Icc (-1) 0) := by
    filter_upwards [hx,ht,tick_short zero_lt_one] with i hx ht hs
    exact ⟨hx,(neg_le_neg hs.2).trans ht.1,ht.2⟩
  have hK := compactDish.prod (isCompact_Icc (a := (-1:ℝ)) (b := 0))
  have hL : JetAt coin k 1 (Function.uncurry L) (v,x,t) :=
    .of_compact (diskCompact.prod hK)
      (fun _ _ => hl.contDiffAt.of_le (by exact_mod_cast le_top (α := ℕ∞))) (hv.and hm)
  have hv' : Ev (‖v‖ ≤ 1/2) := hv.mono fun h => (norm_le_rad _).trans h
  have hj : JetAt coin k 1 (fun z => (v,z)) (x,t) :=
    .prodMk (.const (by aprice [hv'])) (.of_compact hK (fun _ _ => contDiffAt_id) hm)
  exact ⟨.of_forall (hl.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)),
    hj.ruMap hL (.of_forall rfl)⟩

variable [FiniteDimensional ℝ E]

private lemma Gain.test
    (h : Gain O) (hs : Shaft q n ν T) (hx : Ev (x ∈ weave T))
    (hf : Spool f) (hoff : Off T k q n A f)
    (center : ∀ v : Hy (V 3), Run T x v →
      ∀ K : Hy (V 4 × ℝ → E →L[ℝ] F), (∀ j, Coated coin j x (-tick) K) →
        Low coin k q r2 n x A (lag (vecT 1 v) (-tick) K (read f))) :
    Low coin k q r2 n x A (read (O f)) := by
  by_cases ha : Ev (x 0 < time (-9))
  · exact Tight.zero.congr ((hf.apply h.half).backed.zero hx ha)
  obtain ⟨H,R,hr,hd,hl,rfl⟩ := h.op
  obtain ⟨δ,hδ,K,hK,hk,he⟩ := hr.kernel
  obtain ⟨a,ha₀,h₁,h₂⟩ : ∃ a : ℝ, 0 < a ∧ 3*a < δ ∧ 3*a < π/2 := by
    obtain ⟨a,u,v⟩ := exists_between (lt_min hδ Real.pi_div_two_pos)
    exact ⟨a/3, by positivity, by rw [mul_div_cancel₀ _ (by norm_num)]; exact lt_min_iff.mp v⟩
  by_cases hext : Ev (3*a < ρ x)
  · exact h.exterior hs hx ha₀ (by linarith) hext hf hoff
  have hx' : Ev (ρ x < δ ∧ ρ x + tick*2 < π/2) := by
    filter_upwards [ev_not.mpr hext,tick_small 2 (sub_pos.mpr h₂)] with i hle hu
    exact ⟨(le_of_not_gt hle).trans_lt h₁,by linarith⟩
  let J : Hy (V 3 → V 4 → F) :=
    fun v => lag (vecT 1 v) (-tick) (lapel K v) (read f)
  refine Tight.congr (tight_integral (J := J) (μ := volume) diskCompact ?_) ?_
  · intro v hv
    have hrun : Run T x v :=
      ⟨hx.and ((ev_not.mpr ha).mono fun h => le_of_not_gt h),hv,
        hx'.right.mono fun h => .inr h⟩
    have hL : ContDiff ℝ ∞ (Function.uncurry (lapel K)) :=
      hK.comp ((contDiff_snd.fst).prodMk (contDiff_fst.prodMk contDiff_snd.snd.neg))
    refine ⟨?_, center v hrun _ (fun _ => lapel_coat hL (hs.cell hx).inside hv)⟩
    have hv' : ContDiff ℝ ∞ (vecT (1 : ℝ)) := joinT.contDiff.comp (contDiff_const.prodMk contDiff_id)
    exact hf.smooth.mono fun h => lag_cd (neg_nonpos.mpr tick_pos.le)
      hv'.contDiffAt hL (fun _ _ => cd_read (h _))
  · filter_upwards [hx,hx',hs.top,hf.smooth,hf.zero,tick_short hδ]
      with i hx hx' ht hs h0 htick
    filter_upwards [weave_open.mem_nhds hx,
      continuous_ρ.continuousAt.eventually (gt_mem_nhds hx'.1),
      continuous_ρ.continuousAt.eventually (gt_mem_nhds (lt_sub_iff_add_lt.mpr hx'.2))]
      with y hy hy₁ hy₂
    refine (halfExt_half (weave_slab hy).2).trans
      ((he htick.1 htick.2 (le_of_lt hy₁) (doublePW hd hl hs) ?_).trans
        (centerIntegral hk (lt_sub_iff_add_lt.mp hy₂) R f))
    exact fun p hp => h0.double hl (hp.1.2.trans (tick_old ht hy.1.2.le).le) hp.2

/-! ### The strip estimates -/

lemma Gain.pay (h : Gain O) (hs : Shaft q n ν T) (hf : Spool f)
    (hf' : Across (weave T) (fun x => Mid coin k q r2 n x A (read f))) :
    Across (weave T) (fun x => Low coin k q r2 n x A (read (O f))) := by
  intro x hx
  refine h.test hs hx hf (fun y hy hw => (hf' hy).mono (by aprice [hw])) ?_
  intro v hr K hK
  exact (hr.line hs).save (hK k) (hr.tail hs.top hf.backed)
    (fun _ ht => hf' (hr.weave ht))

lemma Gain.spike [CompleteSpace F] (h : Gain O) (hs : Shaft q n ν T) (hf : Spool f)
    {g : Hy (V 4 → G)} (hg : Backed T g) {B : Hy (V 4 → (V 4 →L[ℝ] G) →L[ℝ] E)}
    (hf' : Across (weave T) (fun x => Spike coin k q r2 n x A (read f) g B)) :
    Across (weave T) (fun x => Mid coin k q r2 n x A (read (O f))) := by
  intro x hx
  refine h.test hs hx hf ?_ ?_
  · intro y hy hw
    have sy := hs.spot hy
    have sp := hf' hy
    have lead : Low coin k q r2 n y ((A / waist q n x) / r2)
        (fun z => B z (fderiv ℝ g z)) := by
      have jb := sy.lower (sy.tight sp.coat.jet) (Nat.le_succ k)
      have jd := sy.diff sp.potential
      intro _ _ _ _ hp
      exact ((jb hp).clm_apply (jd hp) (.const ..)).mono (by aprice [hw,hs.scales.facts q x])
    refine ((sp.remainder.mono ?_).add lead).congr ?_
    · aprice [hw,hs.scales.facts q x]
    · exact .of_forall (Eventually.of_forall (fun _ => (sub_add_cancel ..).symm))
  · intro v hr K hK
    exact (hr.line hs).tipCost (hK _) (fun _ ht => hf' (hr.weave ht))
      (hr.tail hs.top hf.backed) (hr.tail hs.top hg)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
