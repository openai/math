module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisButtonTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution

/-!
# Ruling streams and buttons

Proof of `Axis.RingTheory`. These streams couple the actual operators
to local ruling integrals (along segments or after changing variables
to slope). Endpoint choices need not be coordinated: a stream is unchanged
by changing either endpoint while retaining the switch datum there.

The second part of the file uses these results to solve the change-of-frame
problem for the WKB formulas along a segment: evaluation of pulses agrees
with boosted responses. Finally we prove `Axis.ButtonTheory`: with
button and aperture geometry, coupling formulas for one ruling suffice
to control spacetime fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Ext

open DSL ZoomCalc Raw Axis

section
variable [Zoom]

namespace Wing.Channel

variable {f : Wing K} {l : Launch K} (h : f.Channel l) {s t a b : K}
    {v v' : K → KC}
include h

/-! ## Paths in the support -/

private theorem latch_left (ht : f.latch l t = 0) (hst : s ≤ t) :
    f.latch l s = 0 :=
  le_antisymm ((h.mono hst).trans (le_of_eq ht)) (h.latch _).1

private theorem latch_right (hs : f.latch l s = 1) (hst : s ≤ t) :
    f.latch l t = 1 :=
  le_antisymm (h.latch _).2 ((ge_of_eq hs).trans (h.mono hst))

private theorem tick_left (ht : f.latch l t = 0) : f.tick l t = 0 := by
  apply zero_of_price
  intro p
  obtain ⟨r,hr⟩ := h.hasDif t p
  have hh := hr (-mon r) (Price.mon _).neg (neg_ne_zero.mpr (mon_pos _).ne')
  rw [smul_eq_mul _ 1, mul_one, h.latch_left ht (by simp [(mon_pos r).le]), ht] at hh
  simpa using hh.neg

private theorem tick_right (ht : f.latch l t = 1) : f.tick l t = 0 := by
  apply zero_of_price
  intro p
  obtain ⟨r,hr⟩ := h.hasDif t p
  have hh := hr (mon r) (Price.mon _) (mon_pos _).ne'
  rw [smul_eq_mul _ 1, mul_one, h.latch_right ht (by simp [(mon_pos r).le]), ht] at hh
  simpa using hh.neg

theorem tick_mem' (ht : f.tick l t ≠ 0) : f.latch l t ∈ Set.Ioo 0 1 :=
  ⟨(h.latch t).1.lt_of_ne (fun e => ht (h.tick_left e.symm)),
    (h.latch t).2.lt_of_ne (fun e => ht (h.tick_right e))⟩

private theorem tick_pass (ht : f.tick l t ≠ 0) : f.Pass l s t := by
  have hb := h.tick_mem' ht
  rcases lt_trichotomy t s with ht | ht | ht
  · exact .inr (.inl ⟨ht,hb.1.ne'⟩)
  · exact .inl ht
  · exact .inr (.inr ⟨ht,hb.2.ne⟩)

theorem above_pass' (hst : s ≤ t) {o} (ht : f.aboveFactor l o t ≠ 0) : f.Pass l s t := by
  cases o with
  | C => exact h.tick_pass ht
  | T =>
    rcases hst.eq_or_lt with e | e
    · exact .inl e.symm
    · exact .inr (.inr ⟨e,sub_ne_zero.mp ht⟩)

theorem below_pass' (hts : t ≤ s) {o} (ht : f.belowFactor l o t ≠ 0) : f.Pass l s t := by
  cases o with
  | C => exact h.tick_pass ht
  | T =>
    rcases hts.eq_or_lt with e | e
    · exact .inl e
    · exact .inr (.inl ⟨e,ht⟩)

private theorem left_pass (ha : f.latch l a = 0) (ht : t ∈ Set.uIcc a s)
    (hn : f.latch l t ≠ 0) : f.Pass l s t :=
  h.below_pass'
    ((le_max_iff.mp ht.2).resolve_left (fun e => hn (h.latch_left ha e))) (o := .T) hn

private theorem right_pass (hb : f.latch l b = 1) (ht : t ∈ Set.uIcc b s)
    (hn : f.latch l t ≠ 1) : f.Pass l s t :=
  h.above_pass'
    ((min_le_iff.mp ht.1).resolve_left (fun e => hn (h.latch_right hb e)))
    (o := .T) (sub_ne_zero.mpr hn)

theorem samples_pass' {r} (hr : f.Lined l r) (t) (ht : t ∈ r.samples) :
    f.Pass l r.now t := by
  have ha := hr.left
  have hb := hr.right
  rw [hr.switch] at ha hb
  rcases ht with ⟨ht,hn⟩|⟨ht,hn⟩
  · rw [hr.switch] at hn
    exact h.left_pass ha ht hn
  · rw [hr.switch] at hn
    exact h.right_pass hb ht hn

/-! ## Free endpoints -/

/-- Same formula with other endpoints. -/
def stream (f : Wing K) (l : Launch K) (a b : K) (v : K → KC) (s : K) : Use → KC
  | .C => ∫ᶻ t in a..b, f.tick l t • v t
  | .T => (∫ᶻ t in a..s, f.latch l t • v t) +
          ∫ᶻ t in b..s, (1 - f.latch l t) • v t

variable {g : Wing K} {m : Launch K}

private theorem pair_stream (h' : g.Channel m) (ha : f.latch l a = 0)
    (hb : f.latch l b = 1) (ha' : g.latch m a = 0) (hb' : g.latch m b = 1)
    (he : ∀ t, f.Pass l s t ∨ g.Pass m s t →
      f.latch l t = g.latch m t ∧ f.tick l t = g.tick m t ∧ v t = v' t)
    (o) :
    stream f l a b v s o = stream g m a b v' s o := by
  cases o with
  | C =>
    apply integralZ_congr
    intro t _
    dsimp only
    by_cases ht : f.Pass l s t ∨ g.Pass m s t
    · rw [(he t ht).2.1, (he t ht).2.2]
    push Not at ht
    rw [not_not.mp (mt h.tick_pass ht.1), not_not.mp (mt h'.tick_pass ht.2),
      zero_smul, zero_smul]
  | T =>
    apply congrArg₂ (· + ·)
    all_goals
      apply integralZ_congr
      rw [boxZ_set_k]
      intro t hx
      dsimp only
      by_cases ht : f.Pass l s t ∨ g.Pass m s t
      · rw [(he t ht).1, (he t ht).2.2]
      push Not at ht
    · rw [not_not.mp (mt (h.left_pass ha hx) ht.1),
        not_not.mp (mt (h'.left_pass ha' hx) ht.2), zero_smul, zero_smul]
    · rw [not_not.mp (mt (h.right_pass hb hx) ht.1),
        not_not.mp (mt (h'.right_pass hb' hx) ht.2), sub_self, zero_smul, zero_smul]

theorem ring_congr' (he : ∀ t, f.Pass l s t → v t = v' t) (o) :
    f.ring l o v s = f.ring l o v' s := by
  have e := h.pair_stream h h.low h.high h.low h.high
    (s := s) (fun t ht => ⟨rfl, rfl, he t (or_self_iff.mp ht)⟩) o
  cases o <;> exact e

omit h in
private theorem vanishes (hv : ∀ t ∈ Set.uIcc a b, v t = 0) :
    integralZ (boxZ a b) v = 0 := by
  have e : Set.EqOn v (fun _ => 0) (boxZ a b).set := by
    rw [boxZ_set_k]
    exact fun t ht => hv t ht
  rw [integralZ_congr e, integralZ_zero]

variable [IntegrationTheory]

omit h in
private theorem join (hv : Lifts v) (a b c : K) :
    integralZ (boxZ a c) v = integralZ (boxZ a b) v + integralZ (boxZ b c) v :=
  (boxZ_add_k (hv.mono (Set.subset_univ _))).symm

theorem ring_stream (hv : Lifts v) (ha : f.latch l a = 0) (hb : f.latch l b = 1) (s) (o) :
    f.ring l o v s = stream f l a b v s o := by
  have ea t (ht : t ∈ Set.uIcc (f.low l) a) : f.latch l t = 0 :=
    (le_max_iff.mp ht.2).elim (h.latch_left h.low) (h.latch_left ha)
  have eb t (ht : t ∈ Set.uIcc (f.high l) b) : f.latch l t = 1 :=
    (min_le_iff.mp ht.1).elim (h.latch_right h.high) (h.latch_right hb)
  cases o with
  | C =>
    have hl := h.tick.smul hv
    rw [ring, stream, join hl (f.low l) a, join hl a b,
      vanishes (a := f.low l), vanishes (a := b), zero_add, add_zero]
    · intro t ht
      rw [Set.uIcc_comm] at ht
      simp only [h.tick_right (eb t ht), zero_smul]
    · exact fun t ht => by simp only [h.tick_left (ea t ht), zero_smul]
  | T =>
    rw [ring, stream, join (h.lifts.smul hv) (f.low l) a,
      join (((LiftsOn.const 1).sub h.lifts).smul hv) (f.high l) b,
      vanishes (a := f.low l), vanishes (a := f.high l), zero_add, zero_add]
    · exact fun t ht => by simp only [eb t ht, sub_self, zero_smul]
    · exact fun t ht => by simp only [ea t ht, zero_smul]

theorem ring_pair' (h' : g.Channel m) (hv : Lifts v) (hv' : Lifts v')
    (he : ∀ t, f.Pass l s t ∨ g.Pass m s t →
      f.latch l t = g.latch m t ∧ f.tick l t = g.tick m t ∧ v t = v' t)
    (o) : f.ring l o v s = g.ring m o v' s := by
  have ha := h.latch_left h.low (min_le_left _ (g.low m))
  have hb := h.latch_right h.high (le_max_left _ (g.high m))
  have ha' := h'.latch_left h'.low (min_le_right (f.low l) _)
  have hb' := h'.latch_right h'.high (le_max_right (f.high l) _)
  rw [h.ring_stream hv ha hb, h'.ring_stream hv' ha' hb']
  exact h.pair_stream h' ha hb ha' hb' he o

theorem carry_rail' {r} (hr : f.Lined l r) {v} (hv : Lifts v) (s) :
    f.carry l .C v s = r.average v ∧ f.carry l .T v s = r.take v s := by
  have ha := hr.left
  have hb := hr.right
  rw [hr.switch] at ha hb
  constructor
  · funext j
    rw [carry, h.ring_stream (hv.apply j) ha hb, Rail.average, hr.left, hr.right,
      sub_self, zero_smul, zero_smul, zero_add, zero_add, integralZ_apply]
    unfold Rail.slope
    rw [hr.switch]
    rfl
  · funext j
    rw [carry, h.ring_stream (hv.apply j) ha hb, Rail.take, hr.switch,
      Pi.add_apply, integralZ_apply, integralZ_apply]
    rfl

/-! ## Split move formula -/

theorem split (hv : Lifts v) (ha : f.latch l a = 0) (hb : f.latch l b = 1) (s) (o) :
    f.ring l o v s =
      (∫ᶻ t in a..s, f.belowFactor l o t • v t) +
        ∫ᶻ t in s..b, f.aboveFactor l o t • v t := by
  rw [h.ring_stream hv ha hb]
  cases o with
  | C => exact join (h.tick.smul hv) a s b
  | T =>
    have hr := ((LiftsOn.const 1).sub h.lifts).smul hv
    rw [stream, boxZ_symm_k (hr.mono (Set.subset_univ _)), ← integralZ_neg]
    simp only [belowFactor, aboveFactor, ← neg_smul, neg_sub]

variable [ArcTheory] [TransferTheory] [FilterTheory]

omit h in
private theorem change (hb : f.Bent l) {w} (hw : Lifts w)
    (hv : Lifts v')
    (he : ∀ u ∈ Set.uIcc a b, w (f.warp.aff (l,u)) ≠ 0 →
      v (f.warp.aff (l,u)) = v' (f.warp.aff (l,u))) :
    integralZ (boxZ a b) (f.bySlope l w v) =
      ∫ᶻ t in f.warp.aff (l,a)..f.warp.aff (l,b), w t • v' t := by
  obtain ⟨_,ha⟩ := hb.aff
  rw [← boxZ_subst (hw.smul hv) (ha.lifts.mono (Set.subset_univ _))
    ((ha.difZ_dir 1).lifts.mono (Set.subset_univ _))
    (fun u _ => ArcTheory.hasDifZ ⟨_,ha.hol u⟩ 1)]
  apply integralZ_congr
  rw [boxZ_set_k]
  intro u hu
  dsimp only [bySlope]
  rw [mul_smul]
  by_cases hz : w (f.warp.aff (l,u)) = 0
  · rw [hz, zero_smul, zero_smul]
  · rw [he u hu hz]

/-- Formula in slope variables with fixed length moves. -/
theorem ring_bent' (hb : f.Bent l) (hs : f.warp.slope (l,s) ∈ Set.Icc (-1) 1)
    (hv : Lifts v') (he : ∀ t, f.Pass l s t → v t = v' t) (o) :
    f.ring l o v s = f.bentRing l o v (f.warp.slope (l,s)) := by
  let y := f.warp.slope (l,s)
  change _ = f.bentRing l o v y
  have hl : Lifts (f.belowFactor l o) := by cases o; exact h.tick; exact h.lifts
  have hr : Lifts (f.aboveFactor l o) := by
    cases o; exact h.tick; exact h.lifts.sub (.const 1)
  have ha := h.latch_left h.low (hb.mono (show y-3 ≤ -2 by unfold y; linarith only [hs.2]))
  have hc := h.latch_right h.high (hb.mono (show 2 ≤ y+3 by unfold y; linarith only [hs.1]))
  have hy : f.warp.aff (l,y) = s := hb.inverse s
  rw [h.ring_congr' he, h.split hv ha hc, bentRing,
    change hb hl hv, change hb hr hv, hy]
  · rw [Set.uIcc_of_le (by linarith only : y ≤ y+3)]
    exact fun u hu hn => he _ (h.above_pass' ((ge_of_eq hy).trans (hb.mono hu.1)) hn)
  · rw [Set.uIcc_of_le (by linarith only : y-3 ≤ y)]
    exact fun u hu hn => he _ (h.below_pass' ((hb.mono hu.2).trans (le_of_eq hy)) hn)

end Wing.Channel

namespace Axis

/-! ## Congruence on a rail -/

namespace Rail.Good

variable {r : Rail} {fee : ℝ} {D : Set K4} {z : K4} (h : r.Good fee D z)
    {v v' : K → SW.Lane KC}
include h

private theorem average_eq (he : Set.EqOn v v' r.domain) : r.average v = r.average v' := by
  rw [average, average, he (h.left Set.left_mem_uIcc), he (h.right Set.left_mem_uIcc)]
  congr 1
  apply integralZ_congr
  have hu : Set.uIcc r.left r.right ⊆ r.domain :=
    Set.uIcc_subset_uIcc_union_uIcc.trans
      (Set.union_subset h.left (by rw [Set.uIcc_comm]; exact h.right))
  rw [boxZ_set_k]
  exact fun t ht => congrArg (_ • ·) (he (hu ht))

private theorem take_eq (he : Set.EqOn v v' r.domain) :
    NearZ r.now {t | r.take v t = r.take v' t} := by
  obtain ⟨p,hp⟩ := h.near
  use p
  intro t ht
  have hu : Set.uIcc r.now t ⊆ r.domain :=
    fun _ hx => hp (High.of_abs_le ht (Set.abs_sub_left_of_mem_uIcc hx))
  have hh {a} (ha : Set.uIcc a r.now ⊆ r.domain) : (boxZ a t).set ⊆ r.domain := by
    rw [boxZ_set_k]
    exact Set.uIcc_subset_uIcc_union_uIcc.trans (Set.union_subset ha hu)
  exact congrArg₂ (· + ·)
    (integralZ_congr fun x hx => congrArg (_ • ·) (he (hh h.left hx)))
    (integralZ_congr fun x hx => congrArg (_ • ·) (he (hh h.right hx)))

end Rail.Good

namespace Window

/-! ## Change of frame -/

open SW

namespace Good

variable {w : Window} {z : K4} (h : w.Good) (hz : z ∈ w.S)
include h hz

variable {y f a : MF}

theorem via_virtual (hs : w.secular = false)
    (ha : w.UsesLocal z (w.pixel z).virtual y f a) :
    w.Y a z = w.taper z • w.algebraic y f z := by
  unfold UsesLocal at ha
  rw [Y_enter, ha, (w.lin_enter z).map_smul, (w.lin_enter z).map_sub]
  simp only [Pixel.virtual, h.enter_slice hz, h.enter_invert hz hs, algebraic]

theorem via_plugged (hs : w.secular = true)
    (ha : w.UsesLocal z ((w.pixel z).plugged (w.socket z)) y f a) :
    w.Y a z = w.taper z • w.plugged y f z := by
  unfold UsesLocal at ha
  have he := w.lin_enter z
  rw [Y_enter, ha, he.map_smul, he.map_sub]
  dsimp only [Pixel.plugged]
  rw [he.map_add, h.enter_slice hz, h.enter_comp hz hs, h.enter_emit hz,
    ← (w.lin_render z).map_smul, smul_comm _ (w.socket z), make_pixel,
    plugged, algebraic, sub_add_eq_sub_sub]

end Good

/-! ## Coupling along a ruling -/

/-- Lane values prepared for streaming. -/
def Segment.data (s : Segment) (o : Use) (y : MF) (t : K) : SW.Lane KC :=
  (s.pulse t).send o (y (s.pos t))

/-- Arriving lane values. -/
def Segment.recv (s : Segment) (o : Use) (y : MF) (t : K) : SW.Lane KC :=
  s.wing.carry s.l o (s.data o y) t

namespace Tuned

variable [IntegrationTheory] {w : Window} {r : Rail} {s : Segment}
    (hs : w.Tuned r s) {z : K4} (hr : r.Good w.fee w.S z)
    {q : KC} (hq : q ≠ 0) (he : ∀ t ∈ r.domain, s.pulse t = w.toned (r.curve t) q)
include hs hr hq he

private theorem recv_C {y} (ly : Lifts y) (t) :
    q⁻¹ • s.recv .C y t = r.average (fun t => w.label y (r.curve t)) := by
  have hl : Lifts (q⁻¹ • s.data .C y) := (LiftsOn.const q⁻¹).smul (hs.send _ _ ly)
  rw [Segment.recv, ← Pi.smul_apply, ← (s.wing.carry_linear ..).map_smul,
    (hs.channel.carry_rail' hs.lined hl t).1]
  apply hr.average_eq
  intro u hu
  simp only [Pi.smul_apply, Segment.data, he u hu, toned, Pulse.tone, Pixel.along,
    hs.pos u hu, div_eq_mul_inv, mul_smul, inv_smul_smul₀ hq, label_pixel]

private theorem recv_T {f} (lf : Lifts f) :
    NearZ r.now {t | q⁻¹ • s.recv .T f t = r.take (fun t => w.make f (r.curve t)) t} := by
  have hl : Lifts (q⁻¹ • s.data .T f) := (LiftsOn.const q⁻¹).smul (hs.send _ _ lf)
  have eq t : q⁻¹ • s.recv .T f t = r.take (q⁻¹ • s.data .T f) t := by
    rw [Segment.recv, ← Pi.smul_apply, ← (s.wing.carry_linear ..).map_smul]
    exact (hs.channel.carry_rail' hs.lined hl t).2
  simp only [eq]
  apply hr.take_eq
  intro u hu
  simp only [Pi.smul_apply, Segment.data, he u hu, toned, Pulse.tone, Pixel.along,
    hs.pos u hu, div_eq_mul_inv, mul_smul, inv_smul_smul₀ hq, make_pixel]

end Tuned

theorem Good.via_along [IntegrationTheory]
    {w : Window} (h : w.Good) (hs : w.secular = true)
    {z} (hz : z ∈ w.S) {r} (hr : w.rail z = some r)
    {s} (ht : w.Tuned r s) {y f a} (ly : Lifts y) (lf : Lifts f)
    (ha : w.UsesSegment r s y f a) :
    NearZ r.now {t | w.Y a (r.curve t) = w.taper (r.curve t) • w.along y f r t} := by
  have hg := h.rail hs z hz r hr
  obtain ⟨q,hq,he⟩ := ht.tone
  apply (hg.near.inter (NearZ.inter ha (ht.recv_T hg hq he lf))).mono
  rintro t ⟨hd,ha,hT⟩
  simp only [Set.mem_ofPred_eq] at ha hT ⊢
  change a (s.pos t) = w.taper (r.curve t) •
    (((s.pulse t).point .C (y (s.pos t)) - (s.pulse t).emit (s.recv .C y t)) -
      ((s.pulse t).point .T (f (s.pos t)) + (s.pulse t).emit (s.recv .T f t))) at ha
  have hu := hg.maps hd
  have hlin := w.lin_enter (r.curve t)
  rw [ht.pos t hd, he t hd] at ha
  rw [Y_enter, ha, hlin.map_smul, hlin.map_sub, hlin.map_sub, hlin.map_add,
    h.enter_toned hu, h.enter_toned hu, hT, ht.recv_C hg hq he ly]
  dsimp only [toned, Pulse.tone, Pixel.along]
  rw [h.enter_slice hu, h.enter_comp hu hs, along, algebraic, (w.lin_render _).map_add,
    sub_add_eq_sub_sub, sub_right_comm (w.slice y _), ← sub_add_eq_sub_sub]

end Window
end Axis
end

theorem Axis.makeRingTheory [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] : RingTheory where
  tick_mem h := fun ht => h.tick_mem' ht
  above_pass h := fun e _ ht => h.above_pass' e ht
  below_pass h := fun e _ ht => h.below_pass' e ht
  ring_congr h := fun e => h.ring_congr' e
  ring_pair h := fun h' _ _ v v' _ e => h.ring_pair' h' v v' e
  ring_bent h := fun b _ s _ _ v e => h.ring_bent' b s v e
  samples_pass h := fun r => h.samples_pass' r
  carry_rail h := fun r _ v => h.carry_rail' r v
  virtual h := fun s _ z _ _ _ a => h.via_virtual z s a
  plugged h := fun s _ z _ _ _ a => h.via_plugged z s a
  along h := fun s _ z _ r _ t _ _ _ y f a => h.via_along s z r t y f a

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Axis.makeRingTheory

end Ext
end

/-!
# Buttons

Using aperture theory we prove results on spacetime fields. We play pairs
of pulses over the face of a stave wing. We also need liftability, including
when everything varies across a parameter set.
-/

namespace Ext

open ZoomCalc Stave DSL Raw

variable [Zoom] {X R : Type} [Reps X R] {S : Set X}

/-! ## Liftability -/

namespace Stave.Tonic

private theorem re_arg {Y T Z U : Type} [Reps Y T] [Reps Z U]
    {t : Stave K → Y → Z} {s : X → Stave K} {P Q : Type} [Reps P Q] {f : X → P}
    {s' : P → Stave K} (hf : LiftsOn f S) (he : ∀ x ∈ S, s x = s' (f x))
    (ht : LiftsOn (fun v : P × Y => t (s' v.1) v.2) (Prod.fst ⁻¹' Set.univ)) :
    LiftsOn (fun v : X × Y => t (s v.1) v.2) (Prod.fst ⁻¹' S) := by
  refine (ht.comp ((hf.comp LiftsOn.id.fst (fun _ h => h)).pair LiftsOn.id.snd)
    (fun _ _ => trivial)).congr ?_
  exact fun v h => congrArg (fun x => t x v.2) (he v.1 h).symm

private theorem pullback {P Q : Type} [Reps P Q]
    {s' : P → Stave K} (hs : Tonic Set.univ s')
    {f} (hf : LiftsOn f S) {s} (he : ∀ x ∈ S, s x = s' (f x)) :
    Tonic S s where
  pick e j := re_arg (t := fun s (u : K × K4) => (s.wing e).pick e u.1 j u.2) hf he (hs.pick e j)
  pad e := re_arg (t := fun s => (s.wing e).chart.pad) hf he (hs.pad e)
  share e j := re_arg (t := fun s => (s.wing e).chart.share j) hf he (hs.share e j)
  taper e := re_arg (t := fun s (u : K × Coord K) => s.taper e u.1 u.2) hf he (hs.taper e)
  hit e := re_arg (t := fun s (u : K × Coord K) => (s.wing e).hit u.1 u.2) hf he (hs.hit e)
  aff e := re_arg (t := fun s => (s.wing e).warp.aff) hf he (hs.aff e)
  hinge e := re_arg (t := fun s => (s.wing e).hinge) hf he (hs.hinge e)
  tick e := re_arg (t := fun s (u : Coord K) => (s.wing e).tick u.1 u.2) hf he (hs.tick e)

omit [Zoom] in
private theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.stream_comp {Y T Z U : Type}
    [Reps Y T] [Reps Z U] {f : X → Y} {g : Y → Z}
    (hg : Lifts g) (hf : LiftsOn f S) :
    LiftsOn (fun x => g (f x)) S :=
  hg.comp hf (Set.mapsTo_univ ..)

theorem of_rich [ShadeTheory] {r g s₀} (h : Rich r g s₀)
    {s} (he : ∀ x ∈ S, s x = s₀) : Tonic S s := by
  suffices h₀ : Tonic Set.univ (fun _ : X => s₀) from h₀.pullback .id he
  have hf e := (h.pen e).smooth
  exact {
    pick e j := by
      have hx := @LiftsOn.id (X × K × K4) _ _ (Prod.fst ⁻¹' Set.univ)
      have ha := ((hf e).chart_back j).lifts.stream_comp hx.snd.snd
      have ht := (hf e).theta.lifts.stream_comp ha.fst
      have hl := ht.add ((LiftsOn.const (Wing.sign e)).mul hx.snd.fst)
      have hz := (hf e).recv.lifts.stream_comp (hl.pair ha)
      exact hz.pair ((hf e).leave.lifts.stream_comp (hz.pair ha))
    pad e := (hf e).chart_pad.lifts.stream_comp LiftsOn.id.snd
    share e j := ((hf e).chart_share j).lifts.stream_comp LiftsOn.id.snd
    taper e := (h.taper e).lifts.stream_comp LiftsOn.id.snd
    hit e := (hf e).hit.lifts.stream_comp LiftsOn.id.snd
    aff e := (hf e).warp_aff.lifts.stream_comp LiftsOn.id.snd
    hinge e := (hf e).hinge.lifts.stream_comp LiftsOn.id.snd
    tick e := (h.pen e).tick.lifts.stream_comp LiftsOn.id.snd
  }

theorem of_quality [ShadeTheory] [Stave.Theory] {ρ : Type} [Finite ρ]
    {r g} {t : (ρ → K) → Stave K} (h : Quality r g t) {f} (hf : LiftsOn f S)
    {s} (he : ∀ x ∈ S, s x = t (f x)) : Tonic S s := by
  suffices h₀ : Tonic Set.univ t from h₀.pullback hf he
  exact {
    pick e j := by
      have hx := @LiftsOn.id ((ρ → K) × K × K4) _ _ (Prod.fst ⁻¹' Set.univ)
      have ha := ((h.wing e).chart.back j).lifts.stream_comp (hx.fst.pair hx.snd.snd)
      have ht := (h.wing e).theta.lifts.stream_comp (hx.fst.pair ha.fst)
      have hl := ht.add ((LiftsOn.const (Wing.sign e)).mul hx.snd.fst)
      have hz := (h.varies e).recv.lifts.stream_comp (hl.pair (hx.fst.pair ha))
      exact hz.pair ((h.varies e).leave.lifts.stream_comp (hz.pair (hx.fst.pair ha)))
    pad e := (h.wing e).chart.pad.lifts
    share e j := ((h.wing e).chart.share j).lifts
    taper e := by
      have hx := @LiftsOn.id ((ρ → K) × K × Coord K) _ _ (Prod.fst ⁻¹' Set.univ)
      have ha := (h.taper_joint e).lifts.stream_comp (hx.snd.fst.pair (hx.fst.pair hx.snd.snd))
      exact ha
    hit e := by
      have hx := @LiftsOn.id ((ρ → K) × K × Coord K) _ _ (Prod.fst ⁻¹' Set.univ)
      have ha := (h.varies e).hit.lifts.stream_comp (hx.snd.fst.pair (hx.fst.pair hx.snd.snd))
      exact ha
    aff e := (h.wing e).warp.aff.lifts
    hinge e := (h.wing e).hinge.lifts
    tick e := (h.tick_joint e).lifts
  }

theorem lifts_sound' {s} (h : Tonic S s) {clk} (hc : LiftsOn clk S)
    {B Y : Type} [Reps B Y] [AddCommGroup B] [Module KC B]
    [AddCommGroup Y] [SMul ℂ Y] [RepsGroup B Y] [RepsSMul KC ℂ B Y]
    {u : X → Bool → K → Coord K → B}
    (hu : ∀ e, LiftsOn (fun v : X × K × Coord K => u v.1 e v.2.1 v.2.2)
      (Prod.fst ⁻¹' S)) :
    LiftsOn (fun v : X × K4 => (s v.1).sound (clk v.1) (u v.1) v.2) (Prod.fst ⁻¹' S) := by
  have hx := @LiftsOn.id (X × K4) _ _ (Prod.fst ⁻¹' S)
  have ht := hx.fst.pair ((hc.comp hx.fst (fun _ h => h)).pair hx.snd)
  unfold sound
  dsimp only
  apply LiftsOn.sum
  intro e _
  apply LiftsOn.smul
  · exact (((LiftsOn.const _).mul (h.pad e)).sub (.const 1)).smoothTransition.ofK
  apply LiftsOn.sum
  intro j _
  have hp := (h.pick e j).comp ht (fun _ h => h)
  have ha := (hu e).comp (hx.fst.pair hp) (fun _ h => h)
  exact (h.share e j).ofK.smul ha

end Stave.Tonic

namespace Axis.Button
namespace Ready

private theorem lift_box [IntegrationTheory] {a b : X → K} {g : X × K → KC}
    (ha : LiftsOn a S) (hb : LiftsOn b S) (hg : LiftsOn g (Prod.fst ⁻¹' S)) :
    LiftsOn (fun x => ∫ᶻ t in a x..b x, g (x,t)) S :=
  liftsOn_boxZ ha hb (hg.mono fun _ h => h.1)

private theorem lift_carry [IntegrationTheory] {f : X → Wing K} {l : X → Launch K}
    {v : X → K → SW.Lane KC} {t : X → K}
    (hl : LiftsOn (fun x => (f x).low (l x)) S)
    (hh : LiftsOn (fun x => (f x).high (l x)) S)
    (hs : LiftsOn (fun x : X × K => (f x.1).latch (l x.1) x.2) (Prod.fst ⁻¹' S))
    (hd : LiftsOn (fun x : X × K => (f x.1).tick (l x.1) x.2) (Prod.fst ⁻¹' S))
    (hv : LiftsOn (Function.uncurry v) (Prod.fst ⁻¹' S)) (ht : LiftsOn t S) (o : Use) :
    LiftsOn (fun x => (f x).carry (l x) o (v x) (t x)) S := by
  apply LiftsOn.pi
  intro j
  cases o with
  | C => exact lift_box hl hh (hd.smul (hv.apply j))
  | T =>
    exact (lift_box hl ht (hs.smul (hv.apply j))).add
      (lift_box hh ht (((LiftsOn.const 1).sub hs).smul (hv.apply j)))

local notation "V" => X × K × Coord K
local notation "U" => (Prod.fst ⁻¹' S : Set V)

variable {b : X → Button} (h : Ready S b) {f : X → MF}
    (hf : LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' S))
include h hf

private theorem input (e : Bool) :
    LiftsOn (fun x : V =>
      (x.1, x.2.1, x.2.2, f x.1 (((b x.1).stave.wing e).hit x.2.1 x.2.2))) U :=
  let hx := @LiftsOn.id V _ _ U
  let hy := hf.comp (hx.fst.pair (h.tonic.hit e)) (fun _ h => h)
  hx.fst.pair (hx.snd.fst.pair (hx.snd.snd.pair hy))

private theorem data (e o) :
    LiftsOn (fun x : V =>
      ((b x.1).segment e x.2.1 x.2.2.1).data o (f x.1) x.2.2.2) U :=
  (h.pulse.send e o).comp (h.input hf e) (fun _ h => h)

variable [IntegrationTheory]

private theorem recv (e o) :
    LiftsOn (fun x : V =>
      ((b x.1).segment e x.2.1 x.2.2.1).recv o (f x.1) x.2.2.2) U := by
  have hx := @LiftsOn.id V _ _ U
  have ha t := (h.tonic.aff e).comp (hx.fst.pair (hx.snd.snd.fst.pair (.const t))) (fun _ h => h)
  have hy := @LiftsOn.id (V × K) _ _ (Prod.fst ⁻¹' U)
  have hp := hy.fst.snd.snd.fst.pair hy.snd
  have hz := hy.fst.fst.pair hp
  have hs := (h.tonic.hinge e).comp hz (fun _ h => h)
  have hd := (h.tonic.tick e).comp hz (fun _ h => h)
  have hv := (h.data hf e o).comp (hy.fst.fst.pair (hy.fst.snd.fst.pair hp)) (fun _ h => h)
  exact lift_carry (f := fun x : V => (b x.1).stave.wing e) (l := fun x => x.2.2.1)
    (v := fun x => ((b x.1).segment e x.2.1 x.2.2.1).data o (f x.1))
    (ha (-2)) (ha 2) hs hd hv hx.snd.snd.snd o

theorem lifts_op' (o) :
    LiftsOn (fun v : X × K4 => (b v.1).op o (f v.1) v.2) (Prod.fst ⁻¹' S) := by
  unfold op
  refine h.tonic.lifts_sound' h.clk (u := fun x e z a =>
    ((b x).stave.taper e z a : KC) • ((b x).segment e z a.1).eval o (f x) a.2) ?_
  intro e
  apply (h.tonic.taper e).ofK.smul
  have hx := @LiftsOn.id V _ _ U
  have hp := (h.pulse.point e o).comp (h.input hf e) (fun _ h => h)
  have hz := hx.fst.pair (hx.snd.fst.pair (hx.snd.snd.pair (h.recv hf e o)))
  have he := (h.pulse.emit e).comp hz (fun _ h => h)
  cases o with
  | C => exact hp.sub he
  | T => exact hp.add he

end Ready

/-! ## Good snapshot -/

/-- Collect hypotheses on a button in a snapshot. -/
structure StreamPlay (b : Button) (r : Gear) (g : K4 → Wing.M4) : Prop where
  rich : b.stave.Rich r g
  split : b.stave.Split r
  linear : b.Linear
  lifts : ∀ {y}, Lifts y → ∀ o, Lifts (b.op o y)
  data (e z l o) : ∀ {y}, Lifts y → Lifts ((b.segment e z l).data o y)

theorem Ready.streamPlay [IntegrationTheory] {b : X → Button} (h : Ready S b)
    {x} (hx : x ∈ S) (hc : (b x).CanPlay) : ∃ r g, (b x).StreamPlay r g := by
  obtain ⟨hl,r,g,hr,hs⟩ := hc
  have hk {y : MF} (hy : Lifts y) :
      LiftsOn (Function.uncurry (fun _ : X => y)) (Prod.fst ⁻¹' S) :=
    hy.stream_comp LiftsOn.id.snd
  refine ⟨r,g,hr,hs,hl,?_,?_⟩
  · intro y hy o
    have ha := ((LiftsOn.const x).pair (@LiftsOn.id K4 _ _ Set.univ))
    have ho := (h.lifts_op' (f := fun _ => y) (hk hy) o).comp ha (fun _ _ => hx)
    exact ho
  intro e z l o y hy
  have ht := @LiftsOn.id K _ _ Set.univ
  have ha := (LiftsOn.const x).pair ((LiftsOn.const z).pair ((LiftsOn.const l).pair ht))
  have hd := (h.data (f := fun _ => y) (hk hy) e o).comp ha (fun _ _ => hx)
  exact hd

namespace StreamPlay

private theorem lin_sound (s : Stave K) (clk : K) :
    IsLinearMap KC (s.sound (B := KM) clk) where
  map_add u v := by
    funext x
    simp only [sound, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul c u := by
    funext x
    simp only [sound, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [smul_comm c, smul_comm c]

variable {b : Button} {r g} (h : b.StreamPlay r g)
include h

theorem lin_eval (e z l o) : IsLinearMap KC ((b.segment e z l).eval o) :=
  let s := b.segment e z l
  have hf : IsLinearMap KC (fun y : MF => y ∘ s.pos) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  linear_comp (Pulse.eval_linear (p := s.pulse) s.wing l o
    (fun t => h.linear e z (l,t))) hf

theorem lin_op (o) : IsLinearMap KC (b.op o) := by
  let f := fun y e z a =>
    (b.stave.taper e z a : KC) • (b.segment e z a.1).eval o y a.2
  have hf : IsLinearMap KC f := by
    constructor
    · intro x y
      funext e z a
      simp only [f, (h.lin_eval e z a.1 o).map_add, Pi.add_apply, smul_add]
    · intro c x
      funext e z a
      simp only [f, (h.lin_eval e z a.1 o).map_smul, Pi.smul_apply]
      exact smul_comm ..
  exact linear_comp (lin_sound b.stave b.clk) hf

/-! ## Evaluating on the face -/

variable {e : Bool} {z z' : K} {a a' : Coord K} {y y' : MF}

omit h in
private theorem eval_eq
    (hp : b.pulse e z a = b.pulse e z' a')
    (hy : y ((b.stave.wing e).hit z a) = y' ((b.stave.wing e).hit z' a'))
    (o)
    (hr : (b.segment e z a.1).recv o y a.2 = (b.segment e z' a'.1).recv o y' a'.2) :
    (b.segment e z a.1).eval o y a.2 = (b.segment e z' a'.1).eval o y' a'.2 := by
  have hpt : (b.pulse e z a).point o (y ((b.stave.wing e).hit z a)) =
      (b.pulse e z' a').point o (y' ((b.stave.wing e).hit z' a')) := by rw [hp,hy]
  have hem : (b.pulse e z a).emit ((b.segment e z a.1).recv o y a.2) =
      (b.pulse e z' a').emit ((b.segment e z' a'.1).recv o y' a'.2) := by rw [hp,hr]
  cases o with
  | C => exact congrArg₂ (· - ·) hpt hem
  | T => exact congrArg₂ (· + ·) hpt hem

variable [RingTheory] [ShadeTheory] {cut : Cut}

theorem eval_pass (ha : b.stave.Gated b.clk e z a)
    (he : ∀ t, (b.stave.wing e).Pass a.1 a.2 t →
      y ((b.stave.wing e).hit z (a.1,t)) = y' ((b.stave.wing e).hit z (a.1,t)))
    (o) :
    (b.segment e z a.1).eval o y a.2 = (b.segment e z a.1).eval o y' a.2 := by
  refine eval_eq (a := a) (a' := a) rfl (he _ (.inl rfl)) o ?_
  funext j
  simp only [Window.Segment.recv, Window.Segment.data, segment, Wing.carry]
  apply ((h.rich.pen e).channel ha.shine_pos).ring_congr
  intro t ht
  rw [he t ht]

/-- Deck invariance. Along passes, matched pulses and switches give matched streams. -/
theorem eval_mate (hc : b.On cut)
    (ha : b.stave.Allows b.clk cut e z a)
    (hm : (b.stave.wing e).Mate a a') (hz : IntK (z - z'))
    (ly : Lifts y) (o) :
    (b.segment e z a.1).eval o y a.2 =
      (b.segment e z' a'.1).eval o y a'.2 := by
  have ha' := h.rich.mate_allows hc.saturated ha hm hz
  have hf := h.rich.pen e
  have hu := hf.twins hm
  have hx := hu.hit hz
  refine eval_eq (hc.deck _ _ _ ha _ _ ha' hx) (congrArg y hx) o ?_
  rw [← hu.snd]
  have hg := ha.1.gated
  have hg' := ha'.1.gated
  funext j
  refine (hf.channel hg.shine_pos).ring_pair (hf.channel hg'.shine_pos)
    ((h.data e z a.1 o ly).apply j) ((h.data e z' a'.1 o ly).apply j) ?_ o
  intro t ht
  have hp : (b.stave.wing e).Pass a.1 a.2 t := by
    rcases ht with ht|ht
    · exact ht
    rw [hu.snd] at ht
    exact (hf.mate_pass ⟨hm.right,hm.left,hm.same.symm⟩ hg'.shine_pos hg'.canvas_pos ht).1
  obtain ⟨hp',hm'⟩ := hf.mate_pass hm hg.shine_pos hg.canvas_pos hp
  have hk := hf.twins hm'
  refine ⟨hk.hinge, by rw [hf.tick_eq, hf.tick_eq, hk.hinge_dif], ?_⟩
  dsimp only [Window.Segment.data, segment]
  rw [hc.deck _ _ _ (h.rich.allows_pass ha hp)
    _ _ (h.rich.allows_pass ha' hp') (hk.hit hz), hk.hit hz]

theorem formula (hc : b.On cut) (ha : b.stave.Allows b.clk cut e z a)
    (ly : Lifts y) (o) :
    b.op o y ((b.stave.wing e).hit z a) =
      ((b.stave.wing e).fringe a : KC) • (b.segment e z a.1).eval o y a.2 := by
  rw [op]
  refine h.rich.sound_at_gate h.split ?_ ha.1.gated ?_
  · intro e z a he
    have ht := not_not.mp (mt gate_of_taper (not_not.mpr he))
    simp [ht]
  intro z' a' hm hz
  have ha' := h.rich.mate_through ha.1 hm hz
  rw [← h.eval_mate hc ha hm hz ly, ha'.face.toOpen.taper_eq,
    Wing.fringe, Wing.fringe, ((h.rich.pen e).twins hm).canvas]

theorem locality (hc : b.On cut) (ha : b.stave.Allows b.clk cut e z a)
    (ly : Lifts y) (ly' : Lifts y')
    (he : ∀ t, (b.stave.wing e).Pass a.1 a.2 t →
      y ((b.stave.wing e).hit z (a.1,t)) = y' ((b.stave.wing e).hit z (a.1,t)))
    (o) :
    b.op o y ((b.stave.wing e).hit z a) = b.op o y' ((b.stave.wing e).hit z a) := by
  rw [h.formula hc ha ly, h.formula hc ha ly', h.eval_pass ha.1.gated he]

/-- Box support doesn't require the button to be specially matched
on that box. We use its launch definition and saturation. -/
theorem support (hc : b.stave.Saturated b.clk cut)
    (hy : ∀ x, x ∉ b.stave.box b.clk cut → y x = 0)
    (o) (x) (hx : x ∉ b.stave.box b.clk cut) : b.op o y x = 0 := by
  rw [op]
  apply h.rich.sound_zero
  intro e z a hl _ he
  by_cases ht : b.stave.taper e z a = 0
  · simp [ht]
  have hg : b.stave.Gated b.clk e z a := ⟨gate_of_taper ht,hl⟩
  rw [h.eval_pass (y' := 0) hg, (h.lin_eval ..).map_zero, Pi.zero_apply, smul_zero]
  intro t hp
  apply hy
  intro hy
  have ha := h.rich.gated_in_box h.split hc (h.rich.gated_pass hg hp) hy
  have ho : b.stave.Open e z a.1 := ha.1.face.toOpen
  rw [ho.taper_eq] at ht
  exact hx ⟨e,z,a,⟨⟨ho.fringe ht,hl⟩,ha.2⟩,he.symm⟩

/-! ## Window inversion -/

variable {w : Window} {f : MF}

private theorem local_use (hc : b.On cut) (ly : Lifts y) (lf : Lifts f) {x p}
    (hl : b.Local cut w x p) :
    w.UsesLocal x p y f (b.op .C y - b.op .T f) := by
  obtain ⟨e,z,a,ha,hx,ht,hp,he⟩ := hl
  have eval o y : (b.segment e z a.1).eval o y a.2 =
      p.point o (y ((b.stave.wing e).hit z a)) := by
    rw [← hp, Window.Segment.eval, Pulse.eval_local]
    · rfl
    · exact he
  rw [Window.UsesLocal, hx, Pi.sub_apply, h.formula hc ha ly, h.formula hc ha lf,
    eval, eval, ht, smul_sub]

theorem answers (hc : b.On cut) (hw : w.Good) (hp : b.Plays cut w)
    (ly : Lifts y) (lf : Lifts f) :
    w.Answers y f (b.op .C y - b.op .T f) where
  virtual hs x hx := RingTheory.virtual hw hs hx (h.local_use hc ly lf (hp.virtual hs x hx))
  plugged hs x hx hn :=
    RingTheory.plugged hw hs hx (h.local_use hc ly lf (hp.plugged hs x hx hn))
  along hs x hx r hr := by
    obtain ⟨e,z,l,ha,he,ht,hl,hq⟩ := hp.along hs x hx r hr
    have hg := hw.rail hs x hx r hr
    have hu : w.Tuned r (b.segment e z l) := {
      channel := (h.rich.pen e).channel (ha _ hg.near.mem).1.gated.shine_pos
      lined := hl
      pos := fun t h => (he t h).symm
      tone := hq
      send := fun o _ hy => h.data e z l o hy
    }
    apply RingTheory.along hw hs hx hr hu ly lf
    apply hg.near.mono
    intro t hd
    have hpos : (b.segment e z l).pos t = (b.stave.wing e).hit z (l,t) := rfl
    rw [Set.mem_ofPred_eq, hpos, Pi.sub_apply, h.formula hc (ha t hd) ly,
      h.formula hc (ha t hd) lf, ht t hd, smul_sub]

theorem law : b.Law where
  linear := h.lin_op
  lifts := h.lifts
  send := h.data
  support hc _ hy := h.support hc hy
  formula hc _ _ _ ha _ ly := h.formula hc ha ly
  answers hc _ hw hp _ _ ly lf := h.answers hc hw hp ly lf
  locality hc _ _ _ ha _ _ ly ly' he := h.locality hc ha ly ly' he

end StreamPlay
end Axis.Button

omit [Zoom] in
theorem Axis.makeButtonTheory [Stave.Theory] [ShadeTheory] [RingTheory]
    [IntegrationTheory] : ButtonTheory where
  tonic_fixed h _ e := Tonic.of_rich h e
  tonic_family h _ f _ e := Tonic.of_quality h f e
  lifts_sound h _ c _ _ _ _ _ _ _ _ _ _ u := h.lifts_sound' c u
  lifts_op h _ f := h.lifts_op' f
  law h _ hx hc := by
    obtain ⟨_,_,p⟩ := h.streamPlay hx hc
    exact p.law

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Axis.makeButtonTheory

end Ext

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
