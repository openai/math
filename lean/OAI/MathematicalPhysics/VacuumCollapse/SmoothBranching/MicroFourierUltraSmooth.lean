module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Smooth Fourier series over hyperreals

Nice physical fields and sequences have all standard orders (with
no bounds on size). This is weaker than internal smoothness. We also use
cases with size bounds on every standard seminorm; the bounds can use a
budget or little-oh (`RPer`, `RSeq`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Micro
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter
open scoped Topology ComplexConjugate

open Ultra

variable {n : ℕ} {I J : Type}
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f g : Hy (V n → E)} {u : Hy (V n → ℂ)} {v : Hy (V n → I → ℂ)}
variable {a : Hy (Arr (Λ n))} {x : Hy (FSeq n I)}
variable {s t : ℝ} {k : ℕ}

/-! ## Nice fields and sequences -/

structure NicePer (f : Hy (V n → E)) : Prop where
  per : Ev (TPer f)
  smooth (k : ℕ) : Ev (ContDiff ℝ k f)

def NiceArr (a : Hy (Arr (Λ n))) : Prop := ∀ s : ℝ, Ev (Fits (sob s) a)

def NiceSeq (x : Hy (FSeq n I)) : Prop := ∀ s : ℝ, Ev (Fits (vsob s) x)

theorem NicePer.continuous (hf : NicePer f) : Ev (Continuous f) :=
  (hf.smooth 0).mono fun h => h.continuous

theorem NicePer.congr (hf : NicePer f) (h : Ev (f = g)) : NicePer g := by
  constructor
  · filter_upwards [hf.per, h] with _ hp he
    rwa [← he]
  · intro k
    filter_upwards [hf.smooth k, h] with _ hd he
    rwa [← he]

theorem nicePer_zero : NicePer (n := n) (E := E) 0 :=
  ⟨.of_forall (by intro _ x k; rfl), fun _ => .of_forall contDiff_const⟩

theorem NicePer.add (hf : NicePer f) (hg : NicePer g) : NicePer (f + g) :=
  ⟨(hf.per.and hg.per).mono fun h => h.1.add h.2, fun k =>
    ((hf.smooth k).and (hg.smooth k)).mono fun h => h.1.add h.2⟩

theorem NicePer.neg (hf : NicePer f) : NicePer (-f) :=
  ⟨hf.per.mono fun h => h.neg, fun k => (hf.smooth k).mono fun h => h.neg⟩

theorem NicePer.sub (hf : NicePer f) (hg : NicePer g) : NicePer (f - g) :=
  (hf.add hg.neg).congr (.of_forall (sub_eq_add_neg _ _).symm)

theorem NicePer.post (hf : NicePer f) {h : Hy (E → F)}
    (hh : ∀ k : ℕ, Ev (ContDiff ℝ k h)) : NicePer (fun x => h (f x)) :=
  ⟨hf.per.mono fun hp => hp.map h, fun k =>
    ((hf.smooth k).and (hh k)).mono fun hd => hd.2.comp hd.1⟩

theorem NicePer.map (hf : NicePer f) (L : Hy (E →L[ℝ] F)) :
    NicePer (fun x => L (f x)) :=
  hf.post fun _ => .of_forall L.contDiff

theorem NicePer.prodMk (hf : NicePer f) {h : Hy (V n → F)} (hh : NicePer h) :
    NicePer (fun x => (f x, h x)) :=
  ⟨(hf.per.and hh.per).mono fun hp x p => by simp only [hp.1 x p, hp.2 x p], fun k =>
    ((hf.smooth k).and (hh.smooth k)).mono fun hd => hd.1.prodMk hd.2⟩

theorem NicePer.bilinear (hf : NicePer f) {h : Hy (V n → F)} (hh : NicePer h)
    (L : Hy (E →L[ℝ] F →L[ℝ] G)) :
    NicePer (fun x => L (f x) (h x)) :=
  (hf.prodMk hh).post (h := fun z => L z.1 z.2)
    fun _ => .of_forall ((L.contDiff.comp contDiff_fst).clm_apply contDiff_snd)

theorem NicePer.pds (hf : NicePer f) (l : List (Fin n)) : NicePer (pds l f) :=
  ⟨hf.per.mono fun h => h.pds _, fun k =>
    (hf.smooth (k + l.length)).mono fun h => h.pds l (by simp)⟩

theorem NicePer.pd (hf : NicePer f) (i : Hy (Fin n)) : NicePer (pd i f) :=
  ⟨hf.per.mono fun h => h.pd _, fun k =>
    (hf.smooth (k+1)).mono fun h => h.pd _ (by simp)⟩

theorem NicePer.mem (hf : NicePer f) (s : ℝ) : Ev ((torGauge (sob s)).mem f) :=
  (hf.per.and (hf.smooth ⌈s⌉₊)).mono fun h => tor_mem_sob h.1 h.2 (Nat.le_ceil s)

theorem nicePer_iff [FiniteDimensional ℝ E] :
    NicePer f ↔ ∀ s : ℝ, Ev ((torGauge (sob s)).mem f) := by
  refine ⟨NicePer.mem, fun h => ⟨?_, fun k => ?_⟩⟩
  · exact (h 0).mono fun hi => hi.choose_spec.per
  · exact (h _).mono fun hi => TorBall.contDiff hi.choose_spec (lt_add_one _)

/-! ## Fourier transform on Nice inputs -/

theorem NiceArr.congr (ha : NiceArr a) {y : Hy (Arr (Λ n))} (h : Ev (a = y)) :
    NiceArr y := by
  intro s
  filter_upwards [ha s, h] with _ hi he
  rwa [← he]

theorem NiceArr.summable (ha : NiceArr a) : Ev (Summable a) :=
  (ha _).mono fun h => h.summable_sob (lt_add_one _)

theorem NicePer.analyze (hu : NicePer u) : NiceArr (analyze u) := fun s =>
  (hu.per.and (hu.smooth ⌈s⌉₊)).mono fun h => fits_analyze_sob h.1 h.2 (Nat.le_ceil s)

theorem NiceArr.synth (ha : NiceArr a) : NicePer (synth a) :=
  ⟨.of_forall (tper_synth _), fun _ => (ha _).mono fun h => h.contDiff_synth (lt_add_one _)⟩

theorem NiceArr.analyze_synth (ha : NiceArr a) : Ev (analyze (Micro.synth a) = a) :=
  ha.summable.mono fun h => Micro.analyze_synth h

theorem NicePer.synth_analyze (hu : NicePer u) : Ev (synth (Micro.analyze u) = u) :=
  ((hu.per.and hu.continuous).and hu.analyze.summable).mono fun h =>
    Micro.synth_analyze h.1.1 h.1.2 h.2

theorem NicePer.analyze_pds (hu : NicePer u) (l : List (Fin n)) :
    Ev (Micro.analyze (SmoothBranching.pds l u) = diffsOp l (Micro.analyze u)) :=
  (hu.per.and (hu.smooth l.length)).mono fun h =>
    Micro.analyze_pds h.1 _ h.2

theorem NicePer.analyze_pd (hu : NicePer u) (i : Hy (Fin n)) :
    Ev (Micro.analyze (SmoothBranching.pd i u) = diffOp i (Micro.analyze u)) := by
  filter_upwards [hu.per, hu.smooth 1] with _ hp hc
  exact Micro.analyze_pd hp (by simpa) _

theorem NiceArr.pds_synth (ha : NiceArr a) (l : List (Fin n)) :
    Ev (pds l (Micro.synth a) = Micro.synth (diffsOp l a)) :=
  (ha _).mono fun h => h.pds_synth (lt_add_one _)

theorem NiceArr.pd_synth (ha : NiceArr a) (i : Hy (Fin n)) :
    Ev (pd i (Micro.synth a) = Micro.synth (diffOp i a)) := by
  filter_upwards [ha (1+n/2+1)] with _ h
  simpa [pds_cons, diffsOp_cons] using h.pds_synth (l := [i]) (by simp)

section

theorem NiceSeq.congr (hx : NiceSeq x) {y : Hy (FSeq n I)} (h : Ev (x = y)) :
    NiceSeq y := by
  intro s
  filter_upwards [hx s, h] with _ hi he
  rwa [← he]

variable [Fintype I]

theorem NiceSeq.summable (hx : NiceSeq x) : Ev (Summable x) :=
  (hx _).mono fun h => h.summable_vsob (lt_add_one _)

theorem NicePer.vanalyze (hv : NicePer v) : NiceSeq (vanalyze v) := fun s =>
  (hv.per.and (hv.smooth ⌈s⌉₊)).mono fun h => fits_vanalyze_sob h.1 h.2 (Nat.le_ceil s)

theorem NiceSeq.vsynth (hx : NiceSeq x) : NicePer (vsynth x) :=
  ⟨.of_forall (tper_vsynth _), fun _ => (hx _).mono fun h => h.contDiff_vsynth (lt_add_one _)⟩

theorem NiceSeq.vanalyze_vsynth (hx : NiceSeq x) : Ev (vanalyze (Micro.vsynth x) = x) :=
  hx.summable.mono fun h => Micro.vanalyze_vsynth' h

theorem NicePer.vsynth_vanalyze (hv : NicePer v) : Ev (vsynth (Micro.vanalyze v) = v) :=
  ((hv.per.and hv.continuous).and hv.vanalyze.summable).mono fun h =>
    Micro.vsynth_vanalyze h.1.1 h.1.2 h.2

theorem NicePer.vanalyze_pds (hv : NicePer v) (l : List (Fin n)) :
    Ev (Micro.vanalyze (SmoothBranching.pds l v) = vdiffsOp l (Micro.vanalyze v)) :=
  (hv.per.and (hv.smooth l.length)).mono fun h =>
    Micro.vanalyze_pds h.1 _ h.2

theorem NicePer.vanalyze_pd (hv : NicePer v) (i : Hy (Fin n)) :
    Ev (Micro.vanalyze (SmoothBranching.pd i v) = vdiffOp i (Micro.vanalyze v)) := by
  filter_upwards [hv.per, hv.smooth 1] with _ hp hc
  exact Micro.vanalyze_pd hp (by simpa) _

theorem NiceSeq.pds_vsynth (hx : NiceSeq x) (l : List (Fin n)) :
    Ev (pds l (Micro.vsynth x) = Micro.vsynth (vdiffsOp l x)) :=
  (hx _).mono fun h => h.pds_vsynth (lt_add_one _)

theorem NiceSeq.pd_vsynth (hx : NiceSeq x) (i : Hy (Fin n)) :
    Ev (pd i (Micro.vsynth x) = Micro.vsynth (vdiffOp i x)) := by
  filter_upwards [hx (1+n/2+1)] with _ h
  simpa [pds_cons, vdiffsOp_cons] using h.pds_vsynth (l := [i]) (by simp)

end

theorem NiceArr.add (ha : NiceArr a) {y : Hy (Arr (Λ n))} (hy : NiceArr y) :
    NiceArr (a + y) := fun s => ((ha s).and (hy s)).mono fun h => h.1.add h.2

theorem NiceArr.sub (ha : NiceArr a) {y : Hy (Arr (Λ n))} (hy : NiceArr y) :
    NiceArr (a - y) := fun s => ((ha s).and (hy s)).mono fun h => h.1.sub h.2

theorem NiceArr.smul (ha : NiceArr a) (c : Hy ℂ) : NiceArr (c • a) :=
  fun s => (ha s).mono fun h => h.smul _

theorem NiceArr.map (ha : NiceArr a) {T : Hy (Op (Λ n) (Λ n))}
    (hT : ∀ s : ℝ, ∃ t : ℝ, Ev (Maps (sob t) (sob s) T)) :
    NiceArr (T a) := by
  intro s
  obtain ⟨t, ht⟩ := hT s
  exact (ht.and (ha t)).mono fun h => h.1.ap h.2

theorem NiceArr.diff (ha : NiceArr a) (i : Hy (Fin n)) : NiceArr (diffOp i a) :=
  ha.map fun _ => ⟨_, .of_forall (bd_diffOp_sob _ _).maps⟩

theorem NiceArr.diffs (ha : NiceArr a) (l : List (Fin n)) : NiceArr (diffsOp l a) :=
  ha.map fun _ => ⟨_, .of_forall (bd_diffsOp_sob _ _).maps⟩

theorem NiceSeq.add (hx : NiceSeq x) {y : Hy (FSeq n I)} (hy : NiceSeq y) :
    NiceSeq (x + y) := fun s => ((hx s).and (hy s)).mono fun h => h.1.add h.2

theorem NiceSeq.sub (hx : NiceSeq x) {y : Hy (FSeq n I)} (hy : NiceSeq y) :
    NiceSeq (x - y) := fun s => ((hx s).and (hy s)).mono fun h => h.1.sub h.2

theorem NiceSeq.smul (hx : NiceSeq x) (c : Hy ℂ) : NiceSeq (c • x) :=
  fun s => (hx s).mono fun h => h.smul _

theorem NiceSeq.map (hx : NiceSeq x) {T : Hy (FOp n I J)}
    (hT : ∀ s : ℝ, ∃ t : ℝ, Ev (Maps (vsob t) (vsob s) T)) :
    NiceSeq (T x) := by
  intro s
  obtain ⟨t, ht⟩ := hT s
  exact (ht.and (hx t)).mono fun h => h.1.ap h.2

theorem NiceSeq.diff (hx : NiceSeq x) (i : Hy (Fin n)) : NiceSeq (vdiffOp i x) :=
  hx.map fun _ => ⟨_, .of_forall (bd_vdiffOp_sob _ _).maps⟩

theorem NiceSeq.diffs (hx : NiceSeq x) (l : List (Fin n)) : NiceSeq (vdiffsOp l x) :=
  hx.map fun _ => ⟨_, .of_forall (bd_vdiffsOp_sob _ _).maps⟩

theorem NicePer.maps_mul (hu : NicePer u) (s : ℝ) :
    Ev (Maps (sob s) (sob s) (mulOp u)) :=
  (hu.per.and (hu.smooth ⌈|s|⌉₊)).mono fun h => maps_mulOp_sob h.1 h.2 (Nat.le_ceil _)

theorem NiceArr.mulOp_apply (ha : NiceArr a) (hu : NicePer u) : NiceArr (mulOp u a) :=
  ha.map fun s => ⟨s, hu.maps_mul s⟩

theorem NicePer.synth_mul (hu : NicePer u) (ha : Ev (Fits (sob s) a)) (hs : (n : ℝ) / 2 < s) :
    Ev (synth (mulOp u a) = u * synth a) :=
  (ha.and (hu.per.and (hu.smooth ⌈s⌉₊))).mono fun h =>
    h.1.synth_mulOp hs h.2.1 h.2.2 (Nat.le_ceil _)

theorem NiceArr.synth_mul (ha : NiceArr a) (hu : NicePer u) :
    Ev (Micro.synth (mulOp u a) = u * Micro.synth a) :=
  hu.synth_mul (ha _) (lt_add_one _)

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

section
variable [Fintype I] [Fintype J] {M : Hy (V n → Matrix J I ℂ)}

theorem NicePer.maps_vmul (hM : NicePer M) (s : ℝ) :
    Ev (Maps (vsob s) (vsob s) (vmulOp M)) :=
  (hM.per.and (hM.smooth ⌈|s|⌉₊)).mono fun h => maps_vmulOp_sob h.1 h.2 (Nat.le_ceil _)

theorem NiceSeq.vmulOp_apply (hx : NiceSeq x) (hM : NicePer M) : NiceSeq (vmulOp M x) :=
  hx.map fun s => ⟨s, hM.maps_vmul s⟩

theorem NicePer.synth_vmul (hM : NicePer M) (hx : Ev (Fits (vsob s) x))
    (hs : (n : ℝ) / 2 < s) :
    Ev (vsynth (vmulOp M x) = fun y => (M y).mulVec (vsynth x y)) :=
  (hx.and (hM.per.and (hM.smooth ⌈s⌉₊))).mono fun h =>
    h.1.vsynth_vmulOp hs h.2.1 h.2.2 (Nat.le_ceil _)

theorem NiceSeq.synth_vmul (hx : NiceSeq x) (hM : NicePer M) :
    Ev (Micro.vsynth (vmulOp M x) = fun y => (M y).mulVec (Micro.vsynth x y)) :=
  hM.synth_vmul (hx _) (lt_add_one _)

end

/-! ## Bounds -/
variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ}

section
variable (R : Hy ℝ → Hy ℝ → Prop)

/-- Physical bounds at all Sobolev orders. In finite dimensions, equivalently
bounds at all jet orders (`rPer_iff`). -/
def RPer (f : Hy (V n → E)) (r : Hy ℝ) : Prop :=
  ∀ s : ℝ, GBound R (torGauge (sob s)) f r

def RArr (a : Hy (Arr (Λ n))) (r : Hy ℝ) : Prop :=
  ∀ s : ℝ, RBall R (sob s) a r

def RSeq (x : Hy (FSeq n I)) (r : Hy ℝ) : Prop :=
  ∀ s : ℝ, RBall R (vsob s) x r

end

theorem RPer.nice [FiniteDimensional ℝ E] (h : RPer R f r) : NicePer f :=
  nicePer_iff.mpr fun s => (h s).mem

theorem RArr.nice (h : RArr R a r) : NiceArr a := fun s => (h s).fits

theorem RSeq.nice (h : RSeq R x r) : NiceSeq x := fun s => (h s).fits

theorem RPer.congr (h : RPer R f r) (he : Ev (f = g)) : RPer R g r :=
  fun s => (h s).congr he

theorem RArr.congr (h : RArr R a r) {a' : Hy (Arr (Λ n))} (he : Ev (a = a')) : RArr R a' r :=
  fun s => (h s).congr he

theorem RSeq.congr (h : RSeq R x r) {y : Hy (FSeq n I)} (he : Ev (x = y)) : RSeq R y r :=
  fun s => (h s).congr he

/-! ## Single-order transfers -/

theorem RBall.tor_synth (h : RBall R (sob s) a r) (hs : (n : ℝ) / 2 < s) :
    GBound R (torGauge (sob s)) (synth a) r :=
  GBound.map h (.of_forall (fun _ hb => Ball.tor_synth hb hs))

theorem RBall.tor_vsynth [Fintype I] (h : RBall R (vsob s) x r) (hs : (n : ℝ) / 2 < s) :
    GBound R (torGauge (sob s)) (vsynth x) r :=
  GBound.map h (.of_forall (fun _ hb => Ball.tor_vsynth hb hs))

theorem RBall.tor_analyze (h : RBall R (sob s) (analyze u) r)
    (hp : Ev (TPer u)) (hc : Ev (Continuous u)) :
    GBound R (torGauge (sob s)) u r :=
  GBound.map h ((hp.and hc).mono fun he _ hb => Ball.torBall_sob hb he.1 he.2)

theorem RBall.tor_vanalyze [Fintype I] (h : RBall R (vsob s) (vanalyze v) r)
    (hp : Ev (TPer v)) (hc : Ev (Continuous v)) :
    GBound R (torGauge (sob s)) v r :=
  GBound.map h ((hp.and hc).mono fun he _ hb => Ball.torBall_vsob hb he.1 he.2)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.tor_pd_down (h : GBound R (torGauge (sob s)) f r)
    (hc : Ev (ContDiff ℝ 1 f)) (i : Hy (Fin n)) :
    GBound R (torGauge (sob (s-1))) (pd i f) r :=
  GBound.map h (hc.mono fun hd _ hf => TorBall.pd_lower hf hd _)

section
variable [rel : GRel R B]
include rel

private theorem c_cost (c : ℝ) {u : Hy ℝ} (h : R u r) : R (c * u) r :=
  GRel.pre (B.of_bound (.const_mul _ (.refl _))) h

private theorem cost_le {u v : Hy ℝ} (h : R u r) (hv : Ev (0 ≤ v ∧ v ≤ u)) : R v r :=
  GRel.pre (B.of_bound (.of_abs_le (hv.mono fun he =>
    (abs_of_nonneg he.1).le.trans (he.2.trans (le_abs_self _))))) h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.tor_analyze (h : GBound R (torGauge (sob s)) u r) :
    RBall R (sob s) (analyze u) r :=
  let ⟨_, hd, hr⟩ := h
  ⟨_, hd.mono fun hb => TorBall.analyze_ball hb, c_cost _ hr⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.tor_vanalyze [Fintype I]
    (h : GBound R (torGauge (sob s)) v r) : RBall R (vsob s) (vanalyze v) r :=
  let ⟨_, hd, hr⟩ := h
  ⟨_, hd.mono fun hb => TorBall.vanalyze_sob hb, c_cost _ (c_cost _ hr)⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.tor_jnorm [FiniteDimensional ℝ E]
    (h : GBound R (torGauge (sob s)) f r) (hs : k + (n : ℝ)/2 < s) (y : Hy (V n)) :
    Ev (ContDiff ℝ k f) ∧ R (jnorm k f y) r :=
  let ⟨_, hd, hr⟩ := h
  ⟨hd.mono fun hb => TorBall.contDiff hb hs,
    cost_le (c_cost _ hr) (hd.mono fun hb =>
      ⟨jnorm_nonneg .., TorBall.jnorm_le hb hs y⟩)⟩

omit rel in
private theorem finite_value {α : Type*} [Finite α] (j : Hy α) : ∃ i : α, Ev (i = j) := by
  by_contra! h
  have h' : Ev (∀ i : α, i ≠ j) :=
    eventually_all.2 fun i => ev_not.mpr (h i)
  exact let ⟨_, h''⟩ := h'.exists_point; h'' _ rfl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.tor_pd_up (h : GBound R (torGauge (sob s)) f r)
    (hc : Ev (ContDiff ℝ 1 f))
    (hd : ∀ i : Fin n, GBound R (torGauge (sob s)) (pd i f) r) :
    GBound R (torGauge (sob (s+1))) f r := by
  let d : Hy (Option (Fin n) → V n → E) := fun j => j.elim f (fun i => pd i f)
  have hh (j : Hy (Option (Fin n))) : GBound R (torGauge (sob s)) (d j) r := by
    obtain ⟨i, he⟩ := finite_value j
    have ht : GBound R (torGauge (sob s)) (d i) r := by
      cases i with
      | none => exact h
      | some i => exact hd i
    exact ht.congr (he.mono fun e => congrArg d e)
  obtain ⟨t, hr, _, ht⟩ := (torGauge_evValid (sob s)).uniform_const
    (fun _ => True) d r (fun j _ => hh j)
  refine ⟨_, ?_, c_cost (n+1) hr⟩
  filter_upwards [ht, hc] with _ ht hc
  exact TorBall.pd_higher (ht none trivial) hc (fun i => ht i trivial)

theorem tor_gbound_of_jnorm (hp : Ev (TPer f)) (hc : Ev (ContDiff ℝ k f))
    (h : ∀ y : Hy (V n), R (jnorm k f y) r) :
    GBound R (torGauge (sob k)) f r := by
  obtain ⟨_, hr, _, ht⟩ := Testable.uniformOn_const
    (fun _ => True) (jnorm k f) r (fun y _ => h y)
  refine ⟨_, ?_, c_cost ((n+1)^k) hr⟩
  filter_upwards [hp, hc, ht] with _ hp hc ht
  exact torBall_of_jnorm hp hc (fun y => (le_abs_self _).trans (ht y trivial))

end

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.tor_jet [FiniteDimensional ℝ E]
    (h : GBound B.Bound (torGauge (sob s)) f r) (hs : k + (n : ℝ)/2 < s)
    (y : Hy (V n)) : JetAt B k r f y :=
  let ⟨hc, hj⟩ := h.tor_jnorm hs y
  ⟨hc.mono fun hd => hd.contDiffAt, hj⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.tor_of_jet (hp : Ev (TPer f))
    (h : ∀ y : Hy (V n), JetAt B k r f y) :
    GBound B.Bound (torGauge (sob k)) f r := by
  have hc : Ev (∀ y, ContDiffAt ℝ k f y) := ev_forall.mpr fun y => (h y).cd
  exact tor_gbound_of_jnorm hp (hc.mono fun hd => contDiff_iff_contDiffAt.mpr hd)
    (fun y => (h y).bound)

/-! ## Physical bounds at all orders -/

section
variable [rel : GRel R B]
include rel

theorem RPer.jnorm [FiniteDimensional ℝ E] (hf : RPer R f r) (k : ℕ) (y : Hy (V n)) :
    R (jnorm k f y) r :=
  ((hf _).tor_jnorm (lt_add_one _) y).2

theorem RPer.of_jnorm (hf : NicePer f)
    (h : ∀ (k : ℕ) (y : Hy (V n)), R (SmoothBranching.jnorm k f y) r) :
    RPer R f r :=
  fun s => (tor_gbound_of_jnorm hf.per (hf.smooth ⌈s⌉₊) (h _)).map
    (.of_forall (fun _ hb => TorBall.wmono hb (sob_mono (Nat.le_ceil _))))

theorem rPer_iff [FiniteDimensional ℝ E] :
    RPer R f r ↔ NicePer f ∧ ∀ (k : ℕ) (y : Hy (V n)), R (jnorm k f y) r :=
  ⟨fun hf => ⟨hf.nice, hf.jnorm⟩, fun h => .of_jnorm h.1 h.2⟩

end

theorem RPer.jet [FiniteDimensional ℝ E] (hf : RPer B.Bound f r)
    (k : ℕ) (y : Hy (V n)) : JetAt B k r f y :=
  (hf _).tor_jet (lt_add_one _) y

theorem RPer.of_jet (hp : Ev (TPer f))
    (h : ∀ (k : ℕ) (y : Hy (V n)), JetAt B k r f y) :
    RPer B.Bound f r :=
  fun s => (GBound.tor_of_jet hp (h ⌈s⌉₊)).map
    (.of_forall (fun _ hb => TorBall.wmono hb (sob_mono (Nat.le_ceil _))))

theorem RPer.pd [FiniteDimensional ℝ E] (hf : RPer R f r)
    (i : Hy (Fin n)) : RPer R (pd i f) r := by
  intro s
  simpa using (hf (s+1)).tor_pd_down (by simpa using hf.nice.smooth 1) i

theorem RPer.pds [FiniteDimensional ℝ E] (hf : RPer R f r)
    (l : List (Fin n)) : RPer R (pds l f) r := by
  induction l with
  | nil => exact hf
  | cons i _ ih => exact ih.pd i

variable {c d : Hy ℝ}

section
variable [rel : GRel R B]
include rel

theorem RPer.bound (hf : RPer R f r) : RPer B.Bound f r :=
  fun s => (hf s).bound

theorem RPer.trans (hf : RPer R f r) (h : r ≲[B] c) : RPer R f c :=
  fun s => (hf s).trans h

theorem RPer.add (hf : RPer R f r) (hg : RPer R g r) : RPer R (f + g) r :=
  fun s => (torGauge_evValid _).add (hf s) (hg s)

theorem RPer.sub (hf : RPer R f r) (hg : RPer R g r) : RPer R (f - g) r :=
  fun s => (torGauge_evValid _).sub (hf s) (hg s)

theorem RPer.map_op (hf : RPer R f r) {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[B] c) :
    RPer R (fun y => L (f y)) (c * r) := by
  intro s
  obtain ⟨_, hb, hr⟩ := hf s
  exact ⟨_, hb.mono fun h => TorBall.clm h L, GRel.mul_right hL hr⟩

theorem RPer.map (hf : RPer R f r) (L : E →L[ℝ] F) :
    RPer R (fun y => L (f y)) r := by
  intro s
  obtain ⟨_, hb, hr⟩ := hf s
  exact ⟨_, hb.mono fun h => TorBall.clm h L, c_cost _ hr⟩

theorem RPer.bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hf : RPer R f r) {g' : Hy (V n → F)} (hg : RPer B.Bound g' d)
    (L : E →L[ℝ] F →L[ℝ] G) :
    RPer R (fun y => L (f y) (g' y)) (r * d) :=
  .of_jnorm (hf.nice.bilinear hg.nice L) fun k y =>
    cost_le (c_cost ‖L‖ (GRel.mul_left (c_cost (2^k) (hf.jnorm k y)) (hg.jnorm k y)))
      (((hf.nice.smooth k).and (hg.nice.smooth k)).mono fun h =>
        ⟨jnorm_nonneg .., jnorm_bilinear L h.1.contDiffAt h.2.contDiffAt⟩)

theorem RPer.analyze (hu : RPer R u r) : RArr R (analyze u) r :=
  fun s => (hu s).tor_analyze

theorem RPer.vanalyze [Fintype I] (hv : RPer R v r) : RSeq R (vanalyze v) r :=
  fun s => (hv s).tor_vanalyze

end

theorem RArr.synth (ha : RArr R a r) : RPer R (synth a) r :=
  fun s => RBall.tor_analyze ((ha s).congr (ha.nice.analyze_synth.mono fun h => h.symm))
    ha.nice.synth.per ha.nice.synth.continuous

theorem RSeq.vsynth [Fintype I] (hx : RSeq R x r) : RPer R (vsynth x) r :=
  fun s => RBall.tor_vanalyze ((hx s).congr (hx.nice.vanalyze_vsynth.mono fun h => h.symm))
    hx.nice.vsynth.per hx.nice.vsynth.continuous

/-! ## Multiplier bounds -/

section
variable [rel : GRel R B]
include rel

private theorem uniform_jet (h : ∀ y : Hy (V n), R (jnorm k f y) r) :
    ∃ c : Hy ℝ, R c r ∧ Ev (∀ y, jnorm k f y ≤ c) := by
  obtain ⟨c, hr, _, ht⟩ := Testable.uniformOn_const
    (fun _ => True) (jnorm k f) r (fun y _ => h y)
  exact ⟨c, hr, ht.mono fun hb y => (le_abs_self _).trans (hb y trivial)⟩

variable {s' : Hy ℝ}

theorem rBd_mulOp_jet (hp : Ev (TPer u)) (hc : Ev (ContDiff ℝ k u))
    (hj : ∀ y : Hy (V n), R (jnorm k u y) r) (hk : Ev (|s'| ≤ k)) :
    RBd R (sob s') (sob s') (mulOp u) r := by
  obtain ⟨_, hr, ht⟩ := uniform_jet hj
  refine ⟨_, ?_, c_cost ((2*(n+1))^k) hr⟩
  filter_upwards [hp, hc, ht, hk] with _ hp hc ht hk
  exact bd_mulOp_jet hp hc ht hk

theorem RPer.bd_mul (hu : RPer R u r) (s : ℝ) : RBd R (sob s) (sob s) (mulOp u) r :=
  rBd_mulOp_jet hu.nice.per (hu.nice.smooth _) (hu.jnorm _) (.of_forall (Nat.le_ceil _))

variable [Fintype I] [Fintype J] {M : Hy (V n → Matrix J I ℂ)}

theorem rBd_vmulOp_jet (hp : Ev (TPer M)) (hc : Ev (ContDiff ℝ k M))
    (hj : ∀ y : Hy (V n), R (jnorm k M y) r) (hk : Ev (|s'| ≤ k)) :
    RBd R (vsob s') (vsob s') (vmulOp M) r := by
  obtain ⟨_, hr, ht⟩ := uniform_jet hj
  refine ⟨_, ?_, c_cost (Fintype.card J * Fintype.card I * (2*(n+1))^k) hr⟩
  filter_upwards [hp, hc, ht, hk] with _ hp hc ht hk
  exact bd_vmulOp_jet hp hc ht hk

theorem RPer.bd_vmul (hM : RPer R M r) (s : ℝ) : RBd R (vsob s) (vsob s) (vmulOp M) r :=
  rBd_vmulOp_jet hM.nice.per (hM.nice.smooth _) (hM.jnorm _) (.of_forall (Nat.le_ceil _))

theorem rBd_mulOp_sup (hc : Ev (Continuous u)) (h : ∀ y : Hy (V n), R ‖u y‖ r) :
    RBd R 1 1 (mulOp u) r := by
  obtain ⟨_, hr, _, ht⟩ := Testable.uniformOn_const (fun _ => True)
    (fun y => ‖u y‖) r (fun y _ => h y)
  refine ⟨_, ?_, hr⟩
  filter_upwards [hc, ht] with _ hc ht
  exact bd_mulOp hc (fun y => (le_abs_self _).trans (ht y trivial))

theorem rBd_vmulOp_sup (hc : Ev (Continuous M)) (h : ∀ y : Hy (V n), R ‖M y‖ r) :
    RBd R 1 1 (vmulOp M) r := by
  obtain ⟨_, hr, _, ht⟩ := Testable.uniformOn_const (fun _ => True)
    (fun y => ‖M y‖) r (fun y _ => h y)
  refine ⟨_, ?_, c_cost (Fintype.card J * Fintype.card I) hr⟩
  filter_upwards [hc, ht] with _ hc ht
  exact bd_vmulOp hc (fun y _ _ => (Matrix.norm_entry_le_entrywise_sup_norm _).trans
    ((le_abs_self _).trans (ht y trivial)))

theorem rBd_conv_sup (ha : Ev (Summable a)) (h : ∀ y : Hy (V n), R ‖synth a y‖ r) :
    RBd R 1 1 (convOp a) r := by
  obtain ⟨_, hr, _, ht⟩ := Testable.uniformOn_const (fun _ => True)
    (fun y => ‖synth a y‖) r (fun y _ => h y)
  refine ⟨_, ?_, hr⟩
  filter_upwards [ha, ht] with _ ha ht
  exact bd_convOp_of_synth ha (fun y => (le_abs_self _).trans (ht y trivial))

/-- Tame first-order product estimate. The unweighted convolution operator bounds
can for instance come from sup bounds on syntheses (`rBd_conv_sup`). -/
theorem RBall.conv_one {b : Hy (Arr (Λ n))} {e j : Hy ℝ}
    (ha : RBall R (sob 1) a r) (hb : OBall B (sob 1) b e)
    (hA : RBd R 1 1 (convOp a) c) (hB : OBd B 1 1 (convOp b) d)
    (h : d * r ≲[B] j) (h' : c * e ≲[B] j) :
    RBall R (sob 1) (convOp a b) j := by
  obtain ⟨_, ha, hr⟩ := ha
  obtain ⟨_, hb, he⟩ := hb
  obtain ⟨_, hA, hc⟩ := hA
  obtain ⟨_, hB, hd⟩ := hB
  refine ⟨_, ?_, c_cost (n+1) (GRel.add (GRel.post (GRel.mul_right hd hr) h)
    (GRel.post (GRel.mul_left hc he) h'))⟩
  filter_upwards [ha, hb, hA, hB] with _ ha hb hA hB
  exact Ball.conv_one ha hb hA hB

end

/-! ## Sequence API -/

section
variable [rel : GRel R B]
include rel

theorem RBall.of_coord_weight {w : Hy (Wt I)} {z : Wt I} {y : Hy (Arr I)}
    (hz : Fits z⁻¹ 1)
    (h : ∀ j : Hy I, R ((w * z : Wt I) j * ‖y j‖) r) :
    RBall R w y r := by
  obtain ⟨C, hC, hc, ht⟩ := Testable.uniformOn_const (fun _ => True)
    (fun j => (w * z : Wt I) j * ‖y j‖) r (fun j _ => h j)
  refine ⟨_, ?_, c_cost (wnorm z⁻¹ 1) hC⟩
  filter_upwards [hc, ht] with _ hc ht
  change Ball w y _
  have hb := hz.self.rsmul C
  rw [abs_of_nonneg hc] at hb
  rw [mul_comm]
  apply hb.dom
  intro i
  simp [abs_of_nonneg hc]
  rw [le_inv_mul_iff₀ (z.pos i), ← mul_assoc, mul_comm (z i)]
  exact (le_abs_self _).trans (ht i trivial)

theorem rArr_iff_coord :
    RArr R a r ↔ ∀ (s : ℝ) (p : Hy (Λ n)), R (sob s p * ‖a p‖) r := by
  refine ⟨fun h s => (h s).coord, fun h s => RBall.of_coord_weight
    (fits_one_sob (lt_add_one _)) (fun p => ?_)⟩
  simpa only [← sob_add] using h (s + (n/2+1)) p

theorem rSeq_iff_coord [Finite I] :
    RSeq R x r ↔ ∀ (s : ℝ) (p : Hy (Λ n × I)), R (vsob s p * ‖x p‖) r := by
  refine ⟨fun h s => (h s).coord, fun h s => RBall.of_coord_weight
    (fits_one_vsob (lt_add_one _)) (fun p => ?_)⟩
  simpa only [← vsob_add] using h (s + (n/2+1)) p

theorem RArr.bound (ha : RArr R a r) : RArr B.Bound a r :=
  fun s => (ha s).bound

theorem RArr.trans (ha : RArr R a r) (h : r ≲[B] c) : RArr R a c :=
  fun s => (ha s).trans h

theorem RArr.add (ha : RArr R a r) {y : Hy (Arr (Λ n))} (hy : RArr R y r) :
    RArr R (a + y) r := fun s => (ha s).add (hy s)

theorem RArr.sub (ha : RArr R a r) {y : Hy (Arr (Λ n))} (hy : RArr R y r) :
    RArr R (a - y) r := fun s => (ha s).sub (hy s)

theorem RArr.smul (ha : RArr R a r) {z : Hy ℂ} (hz : ‖z‖ ≲[B] c) :
    RArr R (z • a) (c*r) := fun s => (ha s).smul hz

theorem RArr.map (ha : RArr R a r) {T : Hy (Op (Λ n) (Λ n))}
    (hT : ∀ s : ℝ, ∃ t : ℝ, OBd B (sob t) (sob s) T c) :
    RArr R (T a) (c*r) := by
  intro s
  obtain ⟨t, ht⟩ := hT s
  exact ht.ap_right (ha t)

theorem RArr.map_rel (ha : RArr B.Bound a r) {T : Hy (Op (Λ n) (Λ n))}
    (hT : ∀ s : ℝ, ∃ t : ℝ, RBd R (sob t) (sob s) T c) :
    RArr R (T a) (c*r) := by
  intro s
  obtain ⟨t, ht⟩ := hT s
  exact ht.ap (ha t)

omit rel in
theorem RArr.diff (ha : RArr R a r) (i : Hy (Fin n)) :
    RArr R (diffOp i a) r := by
  intro s
  apply RBall.diffOp
  simpa only [← sob_add] using ha (s+1)

omit rel in
theorem RArr.diffs (ha : RArr R a r) (l : List (Fin n)) :
    RArr R (diffsOp l a) r := by
  induction l with
  | nil => simpa
  | cons i l ih => simpa only [diffsOp_cons, LinearMap.comp_apply] using ih.diff i

theorem RSeq.bound (hx : RSeq R x r) : RSeq B.Bound x r :=
  fun s => (hx s).bound

theorem RSeq.trans (hx : RSeq R x r) (h : r ≲[B] c) : RSeq R x c :=
  fun s => (hx s).trans h

theorem RSeq.add (hx : RSeq R x r) {y : Hy (FSeq n I)} (hy : RSeq R y r) :
    RSeq R (x + y) r := fun s => (hx s).add (hy s)

theorem RSeq.sub (hx : RSeq R x r) {y : Hy (FSeq n I)} (hy : RSeq R y r) :
    RSeq R (x - y) r := fun s => (hx s).sub (hy s)

theorem RSeq.smul (hx : RSeq R x r) {z : Hy ℂ} (hz : ‖z‖ ≲[B] c) :
    RSeq R (z • x) (c*r) := fun s => (hx s).smul hz

theorem RSeq.map (hx : RSeq R x r) {T : Hy (FOp n I J)}
    (hT : ∀ s : ℝ, ∃ t : ℝ, OBd B (vsob t) (vsob s) T c) :
    RSeq R (T x) (c*r) := by
  intro s
  obtain ⟨t, ht⟩ := hT s
  exact ht.ap_right (hx t)

theorem RSeq.map_rel (hx : RSeq B.Bound x r) {T : Hy (FOp n I J)}
    (hT : ∀ s : ℝ, ∃ t : ℝ, RBd R (vsob t) (vsob s) T c) :
    RSeq R (T x) (c*r) := by
  intro s
  obtain ⟨t, ht⟩ := hT s
  exact ht.ap (hx t)

omit rel in
theorem RSeq.diff (hx : RSeq R x r) (i : Hy (Fin n)) :
    RSeq R (vdiffOp i x) r := by
  intro s
  apply RBall.vdiffOp
  simpa only [← vsob_add] using hx (s+1)

omit rel in
theorem RSeq.diffs (hx : RSeq R x r) (l : List (Fin n)) :
    RSeq R (vdiffsOp l x) r := by
  induction l with
  | nil => simpa
  | cons i l ih => simpa only [vdiffsOp_cons, LinearMap.comp_apply] using ih.diff i

theorem RArr.mulOp_apply (ha : RArr R a r) (hu : RPer B.Bound u c) :
    RArr R (mulOp u a) (c*r) := ha.map fun s => ⟨s, hu.bd_mul _⟩

theorem RSeq.vmulOp_apply [Fintype I] [Fintype J] (hx : RSeq R x r)
    {M : Hy (V n → Matrix J I ℂ)} (hM : RPer B.Bound M c) :
    RSeq R (vmulOp M x) (c*r) := hx.map fun s => ⟨s, hM.bd_vmul _⟩

end

end Micro

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
