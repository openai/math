module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Warm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Table
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Journey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Hull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Tiny
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Attaching kites on fresh scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
open Real (log)

set_option autoImplicit false

open PF

namespace Kite
variable [VerticalSystem] {V : Venue} {I X L : Type} [Finite X] [Finite L]
  (k : Kite I X) (x : L → X)

/-- Scaling ray through the given mast. -/
def ray (t : ℝ) (s : I → ℝ) : Payload V L :=
  fun r => k.mast x (r⁺ • s) (r⁺ * t)

lemma ray_one (t s) : k.ray (V := V) x t s 1 = k.mast x s t := by simp [ray]

variable [SaveAPI]

lemma mono {t u s r}
    (h : ∀ i q, k.form t s i q ≤ (k.form u r i q)⁺) :
    k.mast (V := V) x s t ≤ k.mast x r u :=
  iSup_mono fun _ => chisel_mono _ (k.depth _ _ _) (.of_forall (h _))

lemma low {s t} (hs : s ≤ 0) (ht : t ≤ 0) :
    k.mast (V := V) x s t = axis (info x) 0 := by
  apply le_antisymm _ (k.axial x s t)
  apply iSup_le; intro i
  rw [← chisel_zero (y := k.y i) (m := 1)]
  apply chisel_mono _ (k.depth _ _ _) (.of_forall fun _ => ?_)
  simpa [form,posPart_eq_zero.mpr ht] using hs i

omit [VerticalSystem] [SaveAPI] in
private lemma positive_part (d t : ℝ) (hd : 0 ≤ d) : (d*t)⁺ = d*t⁺ := by
  change max _ 0 = d * max _ 0; rw [mul_max_of_nonneg _ _ hd,mul_zero]


lemma ray_base :
    k.ray (V := V) x 1 0 = k.mast x 0 := by
  funext r
  unfold ray
  rcases le_total 0 r with h | h
  · simp [posPart_eq_self.mpr h]
  · simp [posPart_eq_zero.mpr h,k.low x le_rfl h,k.low x le_rfl le_rfl]

omit [VerticalSystem] [SaveAPI] [Finite X] in
lemma scaled (d t s i q) :
    k.form (d⁺ * t) (d⁺ • s) i q = d⁺ * k.form t s i q := by
  simp only [form,positive_part _ _ (posPart_nonneg _),Pi.smul_apply,smul_eq_mul]
  ring

variable [Fintype I]

lemma arc (z) {t u v s r w}
    (h : z ∈ Set.Icc 0 1 → ∀ i q,
      k.form v w i q ≤ (1-z) * (k.form t s i q)⁺ + z * (k.form u r i q)⁺) :
    Pad.Arc (V := V) z (k.mast x w v) (k.mast x s t) (k.mast x r u) := by
  apply Pad.Arc.iSup
  intro i
  convert! chisel_arc z 0 0 (k.depth _ _ i) (k.depth _ _ i) (k.depth _ _ i)
    (fun hz => .of_forall (h hz i)) using 2
  simp



lemma shape_ray (_land : k.P.F ∈ V.fields) (t) {s} (hs : s ≤ 0) : Shape (k.ray (V := V) x t s) where
  dil y := by
    rcases le_or_gt t 0 with ht | ht
    · apply ((shape_axis (V := V) (info x)).dil 0).congr
      intro z _
      rw [smul_zero,ray,k.low]
      · exact fun i => mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg _) (hs i)
      · exact mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg _) ht
    · apply (((V.M.dil_sensor _ _ k.integral (k.valid
        (Finset.mem_singleton_self 0) ht hs)).pull x).reparam (posPart_nonneg y)).congr
      intro z hz
      rw [ray,smul_eq_mul,positive_part _ _ hz]
      exact k.sensor_scale x (mul_nonneg hz (posPart_nonneg _))
  arc z a b := by
    apply k.arc
    rintro ⟨hz,hz'⟩ i q
    rw [k.scaled,k.scaled,k.scaled,positive_part _ _ (posPart_nonneg _),
      positive_part _ _ (posPart_nonneg _), ← mul_assoc, ← mul_assoc z, ← add_mul]
    apply mul_le_mul_of_nonneg_left (le_posPart _) (posPart_nonneg _) |>.trans
    apply mul_le_mul_of_nonneg_right _ (posPart_nonneg _)
    have := sub_nonneg.mpr hz'
    exact sup_le (add_le_add (mul_le_mul_of_nonneg_left (le_posPart _) this)
      (mul_le_mul_of_nonneg_left (le_posPart _) hz))
      (add_nonneg (mul_nonneg this (posPart_nonneg _)) (mul_nonneg hz (posPart_nonneg _)))


lemma ok (land : k.P.F ∈ V.fields) (t) {s} (hs : s ≤ 0) : (k.mast (V := V) x s t).OK := by
  rw [← k.ray_one]
  exact (k.shape_ray x land t hs).ok _

variable [Nonempty L]

omit [Fintype I] in
lemma pays (t) {s} (hs : s ≤ 0) :
    ∃ c, Pays (axis (info x) 0) (k.mast (V := V) x s t) c := by
  let v := t⁺ • k.pole.axis
  have h : Pays (axis (info x) 0) (record (V.ap.site v) (info x))
      (dist 0 v * (info x).size) := by
    simpa [axis_eq] using pay_record V.ap 0 v (info x)
  exact ⟨_,((Pays.free le_rfl).sup h).mono le_rfl (iSup_le fun i =>
    chisel_site v (k.depth _ _ _) (.of_forall fun q => by
      rw [real_inner_smul_left,Pole.inner_axis]
      refine (add_le_of_nonpos_right (hs i)).trans (le_trans ?_ (le_posPart _))
      exact mul_le_mul_of_nonneg_left ((min_le_left ..).trans (sub_le_self _ (k.band i).ha.le))
        (posPart_nonneg _))) le_rfl⟩

lemma safe_ray (land : k.P.F ∈ V.fields) (t) {s} (hs : s ≤ 0) :
    Safe (k.ray (V := V) x t s) (info x) where
  shape := k.shape_ray x land t hs
  zero := by simp [ray,k.low x le_rfl le_rfl]
  cost _ _ := k.pays x _ fun i => mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg _) (hs i)

lemma safe (land : k.P.F ∈ V.fields) : Safe (k.mast (V := V) x 0) (info x) := by
  rw [← k.ray_base]
  exact k.safe_ray x land _ le_rfl


def smallFee (W : I → ℝ) (arch : ℝ) :=
  ∑ i, arch * ((1/(k.band i).a) * 10 + (k.band i).breadth * W i)

def Small (W : I → ℝ) :=
  0 ≤ W ∧ ∀ i l (σ : k.P.F →+* ℂ), ‖σ (k.ink i l)‖ ≤ Real.exp (W i)

omit [Nonempty L] in
lemma compare {W} (h : k.Small W) {w t F} (hw : 0 ∈ w) (ht : 0 < t)
    (hF : Shield k.pole w t F) (E) :
    V.M.Compare E (fun _ => (k.rig x w t 0).pack) (k.rig x w t 0).pack
      (k.smallFee W F.arch) := by
  rw [← k.sensor_rig]
  apply ((V.M.compare_tiny _ _ E k.integral (k.valid hw ht le_rfl) h.1 h.2).pull x).cost
  rw [smallFee,finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_add,← mul_assoc,← mul_assoc _ _ (W i)]
  exact add_le_add (mul_le_mul_of_nonneg_right (k.aperture hw ht hF _) (by norm_num))
    (mul_le_mul_of_nonneg_right (k.exposure hw ht hF _) (h.1 i))

lemma postage (land : k.P.F ∈ V.fields) {W} (h : k.Small W) :
    Postage (k.mast (V := V) x 0) (info x) (k.smallFee W 1) where
  toSafe := k.safe x land
  compare t ht E _ := by
    rw [← k.rig_min]
    exact k.compare x h (by simp) ht (shield_wideOpen _ _ _) E


omit [Fintype I] [Nonempty L] in
lemma monotone : Monotone (k.mast (V := V) x 0) := by
  intro t u h
  apply k.mono
  intro i q
  rcases le_or_gt (k.form t 0 i q) 0 with ht | ht
  · exact ht.trans (posPart_nonneg _)
  · apply le_trans _ (le_posPart _)
    exact add_le_add_left (mul_le_mul_of_nonneg_right (sup_le_sup h le_rfl)
      (k.positive le_rfl ht).le) _

omit [Fintype I] in
lemma tag (A : Stack V L) (b : Post) (n : ℕ) (w : View V) (i) :
    w.Tag (focus (append A b (k.mast x 0) n) b.clock)
      k.P k.pole (k.band i).a (k.band i).b 1 (k.y i ∘ x) := by
  rw [focus_append]
  let u := focus A b.clock ⊔ fun σ => k.mast x 0 (σ n)
  have hx : w.Home u (info x) :=
    w.free fun _ => le_sup_of_le_right (k.axial x _ _)
  refine ⟨hx.comp _, fun q hq d => ⟨hx.comp _,?_⟩⟩
  rw [w.depth_comp u _ hx]
  let t := d / (k.band i).tent k.pole q
  have h := ((k.band i).tent_pos ..).mpr hq.2
  have hd : d ≤ k.form t 0 i q := by
    rw [form,Pi.zero_apply,add_zero,← div_le_iff₀ h]
    exact le_posPart _

  have hc : w.Free u (still (chisel k.P 1 x (k.y i) (k.form t 0 i) 0)) := by
    apply w.free_of_eventually
    filter_upwards [(Scale.tendsto_coord n).eventually (eventually_ge_atTop t)] with σ hσ
    exact le_sup_of_le_right (le_trans (le_iSup (fun j =>
      chisel k.P 1 x (k.y j) (k.form t 0 j) 0) i) (k.monotone x hσ))
  exact (ENNReal.ofReal_le_ofReal hd).trans
    (((View.chisel_iff (k.cheap t le_rfl i)).mp hc).2 q (inside_ne hq))

end Kite

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

/-!
# Moving with lowered kites

Trial at the forward copy. Use reading profile transport
and estimate the repayment from any wall records. Two cases:
we have literal walls for charging at the aperture,
or we can lower to move freely (no walls).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
open Real (log)

set_option autoImplicit false

namespace Kite

variable {I X : Type} (k : Kite I X)

private lemma stretch {w F D t r} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hf : Shield k.pole w (t+D) F) (i q) {L : ℝ≥0∞}
    (h : ENNReal.ofReal (k.form t 0 i q - D*k.pole.v q) ≤ L)
    (hw : ∀ z ∈ w, ENNReal.ofReal (⟪z,q⟫ - D*k.pole.v q) ≤ L) :
    ENNReal.ofReal (k.form t (-r) i q) - L ≤
      ((k.band i).patch k.pole F).indicator
        (fun q => ENNReal.ofReal (D*k.pole.v q - r i)) q := by
  rcases le_or_gt (ENNReal.ofReal (k.form t (-r) i q)) L with hlow|hpos
  · rw [tsub_eq_zero_of_le hlow]
    exact zero_le
  have hp := k.positive (neg_nonpos.mpr hr)
    (ENNReal.ofReal_pos.mp (zero_le.trans_lt hpos))
  have hm := ((k.band i).tent_pos ..).mp hp
  have hq : q ∈ (k.band i).patch k.pole F := by
    refine ⟨hf _ ((k.band i).ha.trans hm.1) (fun z hz => ?_),hm⟩
    have hl : ⟪z,q⟫ - D*k.pole.v q < k.form t (-r) i q :=
      lt_of_not_ge fun bad => hpos.not_ge ((ENNReal.ofReal_le_ofReal bad).trans (hw z hz))


    have ho : k.form t (-r) i q ≤ t*k.pole.v q := by
      rw [form,posPart_eq_self.mpr ht]
      exact (add_le_of_nonpos_right (neg_nonpos.mpr (hr i))).trans
        (mul_le_mul_of_nonneg_left ((min_le_left ..).trans (sub_le_self _ (k.band i).ha.le)) ht)
    linarith
  rw [Set.indicator_of_mem hq,tsub_le_iff_right]
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [show k.form t (-r) i q =
    D*k.pole.v q - r i + (k.form t 0 i q - D*k.pole.v q) by
      simp only [form,Pi.neg_apply,Pi.zero_apply]; ring]
  exact ENNReal.ofReal_add_le


variable [VerticalSystem] [SaveAPI] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  [Fintype I] [Finite X] (x : L → X) {D t : ℝ} {r : I → ℝ}

lemma ride {w F} (ht : 0 ≤ t) (hr : 0 ≤ r) (hf : Shield k.pole w (t+D) F)
    {c : I → ℝ} (hc : ∀ i, Clears ((k.band i).tollage k.pole F D (r i)) (c i))
    {a b} {S : Pad V L} (he : b - a = k.pole.sign * D)
    (hm : (k.mast x 0 t).vert a ≤ S)
    (hb : axis (info x) b ≤ S)
    (hw : ∀ z ∈ w, record (V.ap.atTime a z) (info x) ≤ S) :
    Pays S ((k.mast x (-r) t).vert b) (∑ i, c i) := by
  rw [axis,record_info] at hb
  simp only [record_info] at hw
  simp only [mast,Pad.vert_iSup,vert_chisel (k.depth _ _ _),zero_add] at hm ⊢
  apply Pays.iSup
  intro i p j
  apply (Probe.gap_le_ofReal_iff (hc i).nonneg).mp
  let l := V.B.loc p j
  let R := Reading.arith (k.P.emb V.B p j) 1 (k.y i)
  have valid : R.Valid := Reading.valid_branch ..
  have old := (l.test_le_iff valid (k.depth t 0 i)).mp (iSup_le_iff.mp hm i p (j,j,0))
  have hb' := l.held_iff.mpr (hb p (j,j,0))

  refine (l.test_cost (a := V.ap) hb' valid (k.depth t (-r) i)).trans ?_
  rw [← (hc i).eq,Band.tollage, ← lintegral_indicator ((k.band i).patch_meas ..)]
  refine lintegral_mono_ae ?_
  filter_upwards [old.ae] with q hold
  rw [show R.weight = 1 from Nat.cast_one, ENNReal.ofReal_one, one_mul]
  have h (d) := ((l.spectrum _).profile_transport old.1 hb' V.ap valid d q).mp
  rw [show (b-a)*q.im = D*k.pole.v q by rw [he,Pole.v]; ring] at h
  exact k.stretch ht hr hf i q (h _ hold) fun z hz => h _
    ((l.spectrum _).profile_site old.1 (l.held_iff.mpr (hw z hz p (j,j,0))) valid q)


variable {A : Stack V L} {b : Post}

private lemma fare (land : k.P.F ∈ V.fields) (s : Sound A) (hb : b.pole = k.pole)
    {w F} (ht : 0 ≤ t) (hr : 0 ≤ r) (hf : Shield k.pole w (t+D) F)
    {c : I → ℝ} (hc : ∀ i, Clears ((k.band i).tollage k.pole F D (r i)) (c i)) {σ}
    (hw : ∀ z ∈ w, record (V.ap.atTime (b.clock.read σ) z) (info x) ≤ A σ 0) :
    -(∑ i, c i) ≤ (trial A b (info x) (k.mast x 0) D σ t).rate -
      (front A b (info x) (k.mast x (-r)) D σ t).rate := by
  rw [neg_le_sub_iff_le_add]
  let S := trial A b (info x) (k.mast x 0) D σ t
  have h : Pays S ((k.mast x (-r) t).vert (b.time σ D)) (∑ i, c i) :=
    k.ride x ht hr hf hc (a := b.clock.read σ) (by simp [Post.time,hb])
      (le_sup_of_le_left le_sup_right) le_sup_right
      (fun z hz => le_sup_of_le_left (le_sup_of_le_left (hw z hz)))
  have h' : Pays S (front A b (info x) (k.mast x (-r)) D σ t) (∑ i, c i) :=
    h.keep.mono le_rfl (sup_le_sup (sup_le_sup le_sup_left le_rfl) le_rfl) le_rfl
  exact h'.rate (((s.base σ).sup ((k.ok x land t le_rfl).vert _)).sup (b.ok ..))
    ((query_nice s ..).sup ((k.ok x land t (neg_nonpos.mpr hr)).vert _))


lemma free_move (land : k.P.F ∈ V.fields) (s : Sound A) (hb : b.pole = k.pole)
    (hd : 0 ≤ D) (hr : ∀ i, D*(k.band i).b ≤ r i) :
    CanMove A b (info x) (k.mast x 0) (k.mast x (-r)) D 0 := by
  have h : 0 ≤ r := fun i => (mul_nonneg hd (k.band i).hb.le).trans (hr i)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine ⟨k.ok x land t (neg_nonpos.mpr h),k.pays x t (neg_nonpos.mpr h),
    Reaches.const.mono (.of_forall fun σ => ?_)⟩
  simpa using k.fare x land s hb ht h (shield_wideOpen _ ∅ _)
    (fun i => (k.band i).tollage_zero _ _ hd (hr i)) (σ := σ) (by simp)

lemma shielded_move (land : k.P.F ∈ V.fields) (C : Literal.Hood) (s : Sound A) (hb : b.pole = k.pole)
    {slot : ℕ}
    (wall : ∀ σ z, z ∈ C.vertices k.pole (σ slot) →
      record (V.ap.atTime (b.clock.read σ) z) (info x) ≤ A σ 0)
    (hd : 0 ≤ D) (hr : 0 ≤ r) (hr' : ∀ i, r i ≤ D*(k.band i).a) :
    CanMove A b (info x) (k.mast x 0) (k.mast x (-r)) D
      (∑ i, C.arch * (D*(k.band i).toll - r i*(k.band i).breadth)) := by
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine ⟨k.ok x land t (neg_nonpos.mpr hr),k.pays x t (neg_nonpos.mpr hr),?_⟩
  intro ε he

  obtain ⟨F,hF,h⟩ := C.shield_pick k.pole
    (fun u => ∑ i, u * (D*(k.band i).toll - r i*(k.band i).breadth)) (by fun_prop) he
  filter_upwards [(Scale.tendsto_coord slot).eventually (h (t+D))] with σ hσ
  have := k.fare x land s hb ht hr hσ (fun i =>
    (k.band i).tollage_clears _ _ hd (hr i) (hr' i)) (wall σ)
  linarith

def loss (C : Literal.Hood) := ∑ i, C.arch * (k.band i).toll

def levy (C : Literal.Hood) (r : I → ℝ) := ∑ i, C.arch * (r i * (k.band i).breadth)

variable {C : Literal.Hood} {e : ℝ} {n : ℕ} (hb : b.pole = k.pole)
    {slot : ℕ}
    (wall : ∀ σ z, z ∈ C.vertices k.pole (σ slot) →
      record (V.ap.atTime (b.clock.read σ) z) (info x) ≤ A σ 0)
    (p : Ready A {⟨b,info x,e⟩}) (f : Fresh A b n)
include hb wall p f

lemma loss_bound (land : k.P.F ∈ V.fields) :
    e - k.loss C ≤ energy (append A b (k.mast x 0) n) b (info x) := by
  have m := k.shielded_move x land C p.sound hb wall zero_le_one (le_refl 0)
    (fun i => mul_nonneg zero_le_one (k.band i).ha.le)
  simp at m
  rw [sub_le_comm,loss]
  simpa using m.bound (k.safe x land) zero_le_one p f


lemma levy_drop (land : k.P.F ∈ V.fields) (hr : 0 ≤ r)
    (sharp : energy (append A b (k.mast x 0) n) b (info x) = e - k.loss C) :
    Reaches through (fun σ =>
      (append A b (k.mast x 0) n σ 0).rate - (append A b (k.mast x (-r)) n σ 0).rate)
      (k.levy C r) := by
  have h : ∀ᶠ D in atTop, ∀ i, r i ≤ D*(k.band i).a :=
    eventually_all.mpr fun i => (eventually_ge_atTop _).mono
      fun _ => (div_le_iff₀ (k.band i).ha).mp
  obtain ⟨D,h',hd⟩ := (h.and (eventually_ge_atTop 0)).exists
  have m := k.shielded_move x land C p.sound hb wall hd hr h'
  convert! m.effect (k.safe x land) hd p f using 1
  rw [sharp,loss,levy,sub_sub_cancel,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Kite

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
