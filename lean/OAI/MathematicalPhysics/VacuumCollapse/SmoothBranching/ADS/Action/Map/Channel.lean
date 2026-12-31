module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Restart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.APIEnergyPrologue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# Continuation for smooth solutions in retarded gauge

An experiment has a given short seed and a target time to reach.
Both may vary continuously with a compact parameter. Admissible
partial runs continue the seed by actual physical evolution; we
stop by a continuous load functional of the run (for example,
a Sobolev maximum). Inputs:

* persistence: through stops all smooth norms stay bounded
* restart conditions (including solder admissibility)
* for the parameter dependence results: uniqueness through stops

Then:

* compactness through stops
* if load never reaches threshold, one runs to target
* having a full run below threshold is open
* smooth dependence (continuity with all derivatives)

No uniform times in the local restart theory are needed.
We apply this to construct the domain and solution family of the
reversal experiment, and provide `Vessel`, `VesselOK` and `Spine`.
Compare ADS `xlocal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map

open scoped RealArith

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set RM CEFE
open scoped Topology ContDiff FastInstances FastInstances.Normed

lemma book_mono [StagePt] {a b u f} (hb : Book a b f) (hu : u ≤ b) : Book a u f where
  smooth := hb.smooth
  before := hb.before
  good p hp := hb.good p (through_mono hu hp)
  wall p hp := hb.wall p (hp.trans hu)
  actual p hp := hb.actual p ⟨⟨hp.1.1, hp.1.2.trans hu⟩, hp.2⟩

lemma gauged_mono [StagePt] [Primitive] {b u f} (hg : Gauged b f) (hu : u ≤ b) :
    Gauged u f :=
  ⟨fun p hp => hg.conn p (hp.trans hu), fun p hp => hg.potential p (hp.trans hu)⟩

lemma paper_smooth [StagePt] (hb : Cm ESU ∞ pump) {f} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (paper f) :=
  ((Along.fixed (K := univ) hf).to_paper hb).cm ()

/-- A real observable of history through an end time. -/
abbrev Load := ℝ → (ESU → Phase) → ℝ

variable {X : Type} [TopologicalSpace X]

structure Load.Regular (l : Load) (s : ℝ) : Prop where
  mono {t u} (ht : s ≤ t) (hu : t ≤ u) {f g}
    (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) (e : EqOn f g (through t)) : l t f ≤ l u g
  cont {Y : Type} [TopologicalSpace Y] {t : Y → ℝ} (ht : Continuous t) (hs : ∀ y, s ≤ t y)
    {f : Y → ESU → Phase} (hf : Joint (rangeTop t) f) : Continuous (fun y => l (t y) (f y))

lemma Load.Regular.congr {l : Load} {s} (h : l.Regular s) {t} (ht : s ≤ t) {f g}
    (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) (e : EqOn f g (through t)) : l t f = l t g :=
  le_antisymm (h.mono ht le_rfl hf hg e) (h.mono ht le_rfl hg hf e.symm)

/-- Seed through `s`, physical from `a`, with target `top`. -/
structure Channel (X : Type) where
  a : ℝ
  s : ℝ
  seed : X → ESU → Phase
  top : X → ℝ
  load : Load

namespace Channel
variable [StagePt] [Primitive] (C : Channel X)

/-- Closed constraints through a partial run. -/
structure Run (x : X) (t : ℝ) (f : ESU → Phase) : Prop extends Book C.a t f where
  gauged : Gauged t f
  agrees : EqOn f (C.seed x) (through C.s)
  time : t ∈ Icc C.s (C.top x)
  bound : C.load t f ≤ 1

/-- Inputs to the continuation argument. -/
structure Sound : Prop where
  nonneg : 0 ≤ C.s
  begun : C.a < C.s
  top (x) : C.s ≤ C.top x
  cont : Continuous C.top
  joint : Joint (rangeTop fun _ => C.s) C.seed
  book (x) : Book C.a C.s (C.seed x)
  gauged (x) : Gauged C.s (C.seed x)
  regular : C.load.Regular C.s
  background : Ambient
  wall {x : X} {t} (ht : t ∈ Icc C.s (C.top x)) :
    ∀ᶠ r in 𝓝 t, ∀ p : ESU, p.1 = r → ESU.z p = 0 → BackgroundWall pump p
  thread {x t f} (hr : C.Run x t f) : ∀ p ∈ through t, Thread (f p).solder 0
  high (k : ℕ) : ∃ B : ℝ, ∀ x t f, C.Run x t f → cost k (-1) t (paper f) ≤ B

def Unique : Prop :=
  ∀ {x t f g}, C.Run x t f → C.Run x t g → EqOn f g (through t)

def OpenRun (x : X) : Prop :=
  ∃ f, C.Run x (C.top x) f ∧ C.load (C.top x) f < 1

def finals : Set X := {x | ∃ f, C.Run x (C.top x) f}

variable {C}

namespace Sound
variable (h : C.Sound)
include h

lemma start {x} (hx : C.load C.s (C.seed x) ≤ 1) : C.Run x C.s (C.seed x) :=
  ⟨h.book x, h.gauged x, eqOn_refl _ _, ⟨le_rfl, h.top x⟩, hx⟩

lemma mono {x t f} (hr : C.Run x t f) {u} (hu : C.s ≤ u) (ht : u ≤ t) :
    C.Run x u f :=
  ⟨book_mono hr.toBook ht, gauged_mono hr.gauged ht, hr.agrees, ⟨hu, ht.trans hr.time.2⟩,
    (h.regular.mono hu ht hr.smooth hr.smooth (eqOn_refl ..)).trans hr.bound⟩

lemma congr [Adapter.SplitAPI] [Recovery] {x t f} (hr : C.Run x t f)
    {g} (hg : Cm ESU ∞ g) (e : EqOn f g (through t)) : C.Run x t g where
  toBook := book_congr (h.nonneg.trans hr.time.1) hr.toBook hg e
  gauged := gauged_congr h.background hr.smooth hg e hr.gauged
  agrees := (e.symm.mono (through_mono hr.time.1)).trans hr.agrees
  time := hr.time
  bound := (h.regular.congr hr.time.1 hr.smooth hg e).symm.trans_le hr.bound

lemma panel_bound [LocalPWAPI] (k : ℕ) : ∃ B : ℝ, ∀ x t f, C.Run x t f →
    DSup k (f - pump) (panel t) B := by
  let L : State →L[ℝ] Phase := ContinuousLinearMap.fst ..
  obtain ⟨B, hb⟩ := h.high (k+3)
  obtain ⟨c, hc, hm⟩ := cost_sup (E := Phase) k
  refine ⟨c * (‖L‖ * B), fun x t f hf w hw p hp => ?_⟩
  have ht : -1 + 1 / 4 ≤ t := le_trans (by norm_num) (h.nonneg.trans hf.time.1)
  apply (hm ht (hf.smooth.sub h.background.smooth) w hw p hp).trans
  apply mul_le_mul_of_nonneg_left _ hc
  exact ((dgood (paper_smooth h.background.smooth hf.smooth)).dNorm_clm L).trans
    (mul_le_mul_of_nonneg_left (hb x t f hf) (norm_nonneg _))

lemma atlas [HalfTheory] [LocalPWAPI] [Recovery] [Adapter.SplitAPI] [EdgeAPI]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {x : B → X} (hx : Continuous x) {t : B → ℝ} (ht : Continuous t) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
        (b : Y → B) (f : Y → ESU → Phase),
      Atlas t (fun a => C.Run (x a) (t a)) b f := by
  refine getAtlas _ _ h.background.smooth (fun hr =>
    ⟨h.nonneg.trans hr.time.1, hr.smooth, hr.before⟩) (fun hr => h.congr hr) ?_ ?_
  · intro Z _ _ j f hj hf s hs hs' z
    have htime z : t (j z) ∈ Icc C.s (C.top (x (j z))) :=
      ⟨every hs (isClosed_le continuous_const (ht.comp hj)) (fun _ hz => (hs' _ hz).time.1) z,
       every hs (isClosed_le (ht.comp hj) (h.cont.comp (hx.comp hj)))
        (fun _ hz => (hs' _ hz).time.2) z⟩
    have hf' := hf.mono (subset_univ (rangeTop (t ∘ j)))
    have hs'' z := (htime z).1
    exact ⟨book_dense h.background.smooth (ht.comp hj) (fun _ => h.nonneg.trans (hs'' _))
        (fun _ => h.begun.le.trans (hs'' _)) hs hf' (fun _ hz => (hs' _ hz).toBook) z,
      gauged_dense h.background.smooth (ht.comp hj) hs hf' (fun _ hz => (hs' _ hz).gauged) z,
      every_before hs (hf.value.mono (subset_univ _))
        (h.joint.pull (hx.comp hj) (fun _ hp => hp)).value (fun _ hz => (hs' _ hz).agrees) z,
      htime z, every hs (isClosed_le (h.regular.cont (ht.comp hj) hs'' hf') continuous_const)
        (fun _ hz => (hs' _ hz).bound) z⟩
  · intro k
    obtain ⟨D, hd⟩ := h.panel_bound k
    exact ⟨D, fun _ => hd _ _⟩

lemma extend [Restart] {x t f} (hr : C.Run x t f) (hl : C.load t f < 1)
    (ht : t < C.top x) : ∃ u g, t < u ∧ C.Run x u g := by
  obtain ⟨b, hb, g, hg, hgg, e⟩ := Restart.local_extension h.background (h.wall hr.time)
    (h.nonneg.trans hr.time.1) (h.begun.trans_le hr.time.1) hr.toBook hr.gauged (h.thread hr)
  have hc : ContinuousOn (fun u => C.load u g) (Ici t) :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      h.regular.cont continuous_subtype_val (fun u => hr.time.1.trans u.2)
        (Along.fixed hg.smooth)
  have hl' : C.load t g < 1 := (h.regular.congr hr.time.1 hg.smooth hr.smooth e).trans_lt hl
  have hnear : ∀ᶠ u in 𝓝[>] t, t < u ∧ u ≤ b ∧ u ≤ C.top x ∧ C.load u g < 1 :=
    Filter.Eventually.and self_mem_nhdsWithin ((eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds hb)).and ((eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds ht)).and (((hc t self_mem_Ici).mono Ioi_subset_Ici_self)
          (Iio_mem_nhds hl'))))
  obtain ⟨u, tu, ub, ut, hul⟩ := hnear.exists
  exact ⟨u, g, tu, book_mono hg ub, gauged_mono hgg ub,
    (e.mono (through_mono hr.time.1)).trans hr.agrees, ⟨hr.time.1.trans tu.le, ut⟩, hul.le⟩

variable [HalfTheory] [LocalPWAPI] [Recovery] [Adapter.SplitAPI] [EdgeAPI]

/-- Open-closed continuation. -/
lemma finish [Restart] {x}
    (start : C.load C.s (C.seed x) ≤ 1)
    (strict : ∀ t f, C.Run x t f → C.load t f < 1) :
    C.OpenRun x := by
  obtain ⟨Y, _, _, t, f, a⟩ := h.atlas (x := fun _ => x) continuous_const
    (t := fun t : Icc C.s (C.top x) => t.val) continuous_subtype_val
  have cov {u g} (hr : C.Run x u g) : ∃ y, (t y).val = u := by
    obtain ⟨y, e, -⟩ := a.represents (a := ⟨u, hr.time⟩) hr
    exact ⟨y, congrArg Subtype.val e⟩
  obtain ⟨y₀, _⟩ := cov (h.start start)
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨y₀, trivial⟩
    a.base.subtype_val.continuousOn
  have hr := a.valid y
  have hl := strict _ _ hr
  rcases hr.time.2.eq_or_lt with e | e
  · exact ⟨f y, e ▸ hr, e ▸ hl⟩
  · obtain ⟨u, g, hu, hg⟩ := h.extend hr hl e
    obtain ⟨z, rfl⟩ := cov hg
    exact (hu.not_ge (hy (mem_univ z))).elim

variable [CompactSpace X] [T2Space X]

/-- Hitting the threshold is closed, even at an intermediate time. -/
lemma hit_closed : IsClosed {x | ∃ t f, C.Run x t f ∧ C.load t f = 1} := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image h.cont.continuousOn
  obtain ⟨Y, _, _, z, f, a⟩ := h.atlas (B := X × Icc C.s M)
    continuous_fst continuous_snd.subtype_val
  have hc := h.regular.cont a.base.snd.subtype_val (fun y => (z y).2.2.1)
    (a.joint.mono (subset_univ _))
  convert ((isClosed_eq hc (continuous_const (y := 1))).isCompact.image a.base.fst).isClosed
    using 1
  ext x
  constructor
  · rintro ⟨t, g, hr, hl⟩
    have ht : t ∈ Icc C.s M := ⟨hr.time.1, hr.time.2.trans (hM ⟨x, trivial, rfl⟩)⟩
    obtain ⟨y, e, he⟩ := a.represents (a := (x, ⟨t, ht⟩)) hr
    refine ⟨y, ?_, congrArg Prod.fst e⟩
    change C.load (z y).2 (f y) = 1
    rw [e]
    exact (h.regular.congr hr.time.1 (a.joint.cm y) hr.smooth he.symm).trans hl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, _, a.valid y, hy⟩

/-- The finish locus with strict inequality. Indeed, it can be characterized
as the intersection of the seed strict inequality and the complement of
the hitting set. -/
lemma isOpen [Restart] (uniq : C.Unique) : IsOpen {x | C.OpenRun x} := by
  have hc := h.regular.cont continuous_const (fun _ => le_rfl) h.joint
  convert (isOpen_lt hc (continuous_const (y := 1))).inter h.hit_closed.isOpen_compl using 1
  ext x
  constructor
  · rintro ⟨f, hr, hl⟩
    refine ⟨(h.regular.mono le_rfl (h.top _) (h.joint.cm x) hr.smooth hr.agrees.symm).trans_lt hl,
      ?_⟩
    rintro ⟨t, g, hg, he⟩
    exact he.not_lt ((h.regular.mono hg.time.1 hg.time.2 hg.smooth hr.smooth
      (uniq hg (h.mono hr hg.time.1 hg.time.2))).trans_lt hl)
  · rintro ⟨hl : C.load C.s (C.seed x) < 1, he⟩
    exact h.finish hl.le (fun _ _ hr => hr.bound.lt_of_ne (fun e => he ⟨_, _, hr, e⟩))

omit [T2Space X] in
lemma compact : IsCompact C.finals := by
  obtain ⟨Y, _, _, x, f, a⟩ := h.atlas continuous_id h.cont
  convert isCompact_range a.base using 1
  ext
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨y, e, -⟩ := a.represents hg
    exact ⟨y, e⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, a.valid y⟩

/-- Continuity with all derivatives, through varying target time. -/
lemma family (uniq : C.Unique) {f : C.finals → ESU → Phase}
    (hf : ∀ x : C.finals, C.Run x.val (C.top x) (f x)) :
    Joint (rangeTop fun x : C.finals => C.top x) f := by
  let := isCompact_iff_compactSpace.mp h.compact
  obtain ⟨Y, _, _, x, g, a⟩ := h.atlas (B := C.finals) continuous_subtype_val
    (h.cont.comp continuous_subtype_val)
  refine ⟨fun x => (hf x).smooth, fun w _ => descend a.base ?_ ?_⟩
  · intro p _
    obtain ⟨y, e, -⟩ := a.represents (hf p.1)
    exact ⟨y, e⟩
  · refine ((a.joint.word w).mono (subset_univ _)).congr (fun p hp => ?_)
    exact through_word (hf _).smooth (a.joint.cm p.1) (uniq (hf _) (a.valid _)) w hp

end Sound
end Channel

/-! ## Sobolev windows as a load -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bound on every unit box. `p` is indexed by left endpoints. -/
def Boxed (k : ℕ) (p : ℝ → ℝ) (a t : ℝ) (u : ESU → E) : Prop :=
  ∀ x, a ≤ x → x+1 ≤ t → cost k x (x+1) u ≤ p x

def boxes (k : ℕ) (p : ℝ → ℝ) (a t : ℝ) (u : ESU → E) : ℝ :=
  sSup ((fun x => cost k x (x+1) u / p x) '' Icc a (t-1))

variable {k : ℕ} {p : ℝ → ℝ} {a b : ℝ} {u : ESU → E}

lemma boxes_le_iff (hp : Continuous p) (hpos : ∀ x, 0 < p x)
    (h : a+1 ≤ b) (hu : Cm ESU ∞ u) {r} :
    boxes k p a b u ≤ r ↔ Boxed k (fun x => r * p x) a b u := by
  have hc : Continuous (fun x => cost k x (x+1) u / p x) := by
    simpa only [add_sub_cancel_right] using!
      (cost_unit (Along.fixed hu) (continuous_id'.add continuous_const)
        (r := fun x => x+1) (fun _ => le_rfl) k).div hp (fun x => (hpos x).ne')
  have hn : (Icc a (b-1)).Nonempty := nonempty_Icc.mpr (le_sub_iff_add_le.mpr h)
  rw [boxes, csSup_le_iff (isCompact_Icc.bddAbove_image hc.continuousOn) (hn.image _)]
  rw [forall_mem_image]
  simp [Boxed, mem_Icc, le_sub_iff_add_le, div_le_iff₀ (hpos _)]

lemma boxes_mono (hp : Continuous p) (hpos : ∀ x, 0 < p x) (h : a+1 ≤ b)
    {t} (ht : b ≤ t) (hu : Cm ESU ∞ u) {v} (hv : Cm ESU ∞ v) (e : EqOn u v (through b)) :
    boxes k p a b u ≤ boxes k p a t v := by
  rw [boxes_le_iff hp hpos h hu]
  intro x hx hb
  have eq : EqOn u v (iSlab (Icc x (x+1))) :=
    fun _ hz => e ⟨hz.1.2.trans hb, hz.2⟩
  rw [cost_congr eq]
  exact (boxes_le_iff hp hpos (h.trans ht) hv).mp le_rfl x hx (hb.trans ht)

lemma boxes_cont (hp : Continuous p) (hpos : ∀ x, 0 < p x)
    {t : X → ℝ} (ht : Continuous t) (hs : ∀ x, a+1 ≤ t x) {f : X → ESU → E}
    (hf : Joint (rangeTop t) f) :
    Continuous (fun x => boxes k p a (t x) (f x)) := by
  unfold boxes
  apply Escape.continuous_max_Icc continuous_const (ht.sub continuous_const)
    (fun _ => le_sub_iff_add_le.mpr (hs _))
  apply ContinuousOn.div _ (hp.comp continuous_snd).continuousOn (fun x _ => (hpos x.2).ne')
  rw [continuousOn_iff_continuous_domRestrict]
  let Z := {x : X × ℝ | x.2 ∈ Icc a (t x.1 - 1)}
  let i (z : Z) := z.val.1
  have hj : Joint (rangeTop (t ∘ i)) (f ∘ i) :=
    hf.pull continuous_subtype_val.fst (fun _ hz => hz)
  simpa only [Pi.add_apply, add_sub_cancel_right] using!
    cost_unit hj (continuous_subtype_val.snd.add continuous_const)
      (fun z => le_sub_iff_add_le.mp z.2.2) k

lemma Boxed.mass {B} (h : Boxed k (fun _ => B) a b u)
    (hu : Cm ESU ∞ u) (hb : a+1 ≤ b) (n : ℕ) (hn : b ≤ a+1+n) :
    cost k a b u ≤ (n+1 : ℝ)*B := by
  induction n generalizing b with
  | zero =>
    have e : b = a+1 := le_antisymm (by simpa using hn) hb
    subst b
    simpa using h a le_rfl le_rfl
  | succ n ih =>
    let c := max (a+1) (b-1)
    have hc : a+1 ≤ c := le_max_left _ _
    have hc' : c ≤ b := max_le hb (by rarith)
    have hh := ih (fun x hx hj => h x hx (hj.trans hc')) hc (max_le
      (le_add_of_nonneg_right (by positivity)) (by rw [Nat.cast_succ] at hn; rarith [hn]))
    apply (cost_split hu c).trans
    have hf := h (b-1) (by rarith [hb]) (by simp)
    rw [sub_add_cancel] at hf
    apply (add_le_add hh ((cost_mono hu (le_max_right _ _) le_rfl).trans hf)).trans
    rw [Nat.cast_succ, add_mul (_+1) 1, one_mul]

lemma boxes_sup [LocalPWAPI] [FiniteDimensional ℝ E] (j : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {a b : ℝ}, a+1 ≤ b →
      ∀ {u : ESU → E}, Cm ESU ∞ u →
      ∀ {B : ℝ} {k : ℕ}, j+3 ≤ k → Boxed k (fun _ => B) a b u →
      DSup j u (iSlab (Icc a b)) (c*B) := by
  obtain ⟨c, hc, hm⟩ := cost_sup (E := E) j
  refine ⟨c, hc, ?_⟩
  intro a b hb u hu B k hk h w hw p hp
  let x := min p.1 (b-1)
  have hx : a ≤ x := le_min hp.1.1 (le_sub_iff_add_le.mpr hb)
  have hb' : x+1 ≤ b := le_sub_iff_add_le.mp (min_le_right ..)
  have hp' : p.1 ≤ x+1 := sub_le_iff_le_add.mp (le_min (by rarith) (by rarith [hp.1.2]))
  apply (hm (show x+1/4 ≤ x+1 by rarith) hu w hw p ⟨⟨min_le_left .., hp'⟩, hp.2⟩).trans
  exact mul_le_mul_of_nonneg_left ((cost_order hk).trans (h x hx hb')) hc

/-- The restart admissibility follows already from small connection. -/
lemma thread_radius [MaxwellAPI] :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Phase, ‖u.a‖ ≤ r → Thread u.solder 0 := by
  let e (g : Frm TAlg) := legsMat (legs (ESU.A₀ + g))
  have hc : Continuous e := by
    refine continuous_matrix (fun i j => ?_)
    have ca : Continuous (fun g : Frm TAlg => (ESU.A₀ + g) j) :=
      (continuous_apply j).comp (continuous_const.add continuous_id)
    exact (continuous_apply i).comp ca.snd.fst
  have h0 : e 0 = 1 := by
    unfold e
    rw [add_zero]
    ext i j
    exact (Pi.single_apply _ _ _).trans Matrix.one_apply.symm
  have ht : Thread (e 0) 0 := by
    rw [h0]
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · rw [inv_one]
      change 0 < (1:ℝ) ∧ -(1*1)+(0*0+0*0+0*0) < 0
      norm_num
    · rw [Matrix.one_mulVec]
      change 0 < (1:ℝ) ∧ -(1*1)+(0*0+0*0+0*0) < 0
      norm_num
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((MaxwellAPI.open_thread.preimage (hc.prodMk continuous_const)).mem_nhds ht)
  exact ⟨r, hr, fun v hv => h (mem_closedBall_zero_iff.mpr hv)⟩

end
end

/-! ## The reversal vessel

Use as load an upper bound on the perturbation of the connection,
and an order `D` Sobolev bound (on windows). Make these generous:
solutions with classical bootstrap score at most 1 will have the
load strictly below threshold.

The same construction with higher fixed order and a more restrictive
bound gives the short runs at the starting face of the degree argument.
-/

noncomputable section
section
namespace Reversal
open Set RM CEFE Ultra Years Energy
open scoped Topology ContDiff FastInstances FastInstances.Normed Years.TimePrice

variable [Request] [Design] [Scene]

section
variable [UIdx]

def headroom := N ^ (-kap)

lemma head_pos : 0 < headroom := Real.rpow_pos_of_pos N_pos _

lemma lower_L : 1 ≤ L :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos d_pos d_lt_one.le (by norm_num)

lemma seed_nonneg : 0 ≤ Strip.time 6 :=
  add_nonneg r0_pos.le (mul_nonneg (by norm_num) r2_pos.le)

lemma wide {t : ℝ} (ht : Strip.time 6 ≤ t) : -L + 1 ≤ t := by
  rarith [ht, lower_L, seed_nonneg]

lemma inhabited {t : ℝ} (ht : Strip.time 6 ≤ t) : (iSlab (Icc (-L) t)).Nonempty :=
  ⟨(t, 1), ⟨by rarith [wide ht], le_rfl⟩, show (0:ℝ) ≤ 1 from zero_le_one⟩

lemma seed_small : Strip.time 6 ≤ 7 := by
  unfold Strip.time
  rarith [r0_lt_h, h_lt_d, d_lt_one, r2_lt_r1, r1_lt_r0]

def peak (t : ℝ) (v : ESU → State) :=
  sSup ((fun p => ‖(v p).vals.a‖) '' iSlab (Icc (-L) t)) / (2 * headroom)

variable [Stage]

def meter (k : ℕ) (B : ℝ) (t : ℝ) (f : ESU → Phase) :=
  max (peak t (paper f)) (boxes k (fun _ => B) (-L) t (paper f))

lemma meter_le {k : ℕ} {B t : ℝ} (hB : 0 < B) (ht : Strip.time 6 ≤ t)
    {f : ESU → Phase} (hf : Cm ESU ∞ (paper f)) {r : ℝ} :
    meter k B t f ≤ r ↔
      (∀ p ∈ iSlab (Icc (-L) t), ‖(paper f p).vals.a‖ ≤ r * (2 * headroom)) ∧
        Boxed k (fun _ => r*B) (-L) t (paper f) := by
  have hc : Continuous (fun p => ‖(paper f p).vals.a‖) :=
    hf.continuous.fst.fst.norm
  rw [meter, max_le_iff, boxes_le_iff continuous_const (fun _ => hB) (wide ht) hf, peak,
    div_le_iff₀ (mul_pos zero_lt_two head_pos),
    csSup_le_iff ((SlabLaw.compact_half isCompact_Icc).bddAbove_image hc.continuousOn)
      ((inhabited ht).image _), forall_mem_image]

lemma regular_meter [Adapter.SplitAPI] {k : ℕ} {B : ℝ} (hB : 0 < B)
    (hp : Cm ESU ∞ pump) :
    Load.Regular (meter k B) (Strip.time 6) where
  mono := by
    intro t u ht hu f g hf hg e
    have eb := paper_congr hp hf hg e
    apply max_le_max
    · apply div_le_div_of_nonneg_right _ (mul_pos zero_lt_two head_pos).le
      refine csSup_le_csSup ((SlabLaw.compact_half isCompact_Icc).bddAbove_image
        (paper_smooth hp hg).continuous.fst.fst.norm.continuousOn) ((inhabited ht).image _) ?_
      rintro _ ⟨p, hp', rfl⟩
      refine ⟨p, ⟨⟨hp'.1.1, hp'.1.2.trans hu⟩, hp'.2⟩, ?_⟩
      dsimp only
      rw [eb ⟨hp'.1.2, hp'.2⟩]
    · exact boxes_mono continuous_const (fun _ => hB) (wide ht) hu
        (paper_smooth hp hf) (paper_smooth hp hg) eb
  cont := by
    intro Y _ t ht hs f hf
    have hj := hf.to_paper hp
    refine Continuous.max (Continuous.div_const ?_ _) (boxes_cont continuous_const
      (fun _ => hB) ht (fun _ => wide (hs _)) hj)
    apply Escape.continuous_max_iSlab continuous_const ht (fun y => by rarith [wide (hs y)])
    exact hj.value.fst.fst.norm.mono (fun _ h => ⟨h.1.2, h.2⟩)

end

section
variable [UIdx]

lemma dose_iff {k : ℕ} {B t : ℝ} {v : ESU → State} :
    Dose k B t v ↔ Boxed k (fun _ => B) (-L) t v := by
  constructor
  · intro h x hx ht
    specialize h (x+1/2) ⟨by rarith [hx], by rarith [ht]⟩
    rw [Escape.box, add_sub_cancel_right, show x+1/2+1/2 = x+1 by ring] at h
    exact h
  · rintro h q ⟨hq, hq'⟩
    have g := h (q-1/2) (by rarith [hq]) (by rarith [hq'])
    rw [show q-1/2+1 = q+1/2 by ring] at g
    exact g

variable [Pace] [Dial]

def targetTime (w : Control) := duration w + 2*L

def freight (z : Control × ℝ) :=
  letI := leg z.1
  Escape.priceD z.2

def ceiling :=
  2 * max 1 (sSup (freight '' (controlSet ×ˢ Icc (-L) (fullT + 2*L))))

lemma ceiling_one : 1 ≤ ceiling :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..)

lemma ceiling_pos : 0 < ceiling := zero_lt_one.trans_le ceiling_one

end

variable [Pace] [Dial] [Fleet] [Stage] [Primitive] [Strip.Seed]

/-! ### Choosing the runs -/

section
variable [Voyage] [UIdx]

def trial (k : ℕ) (B : ℝ) : Channel controlSet where
  a := Strip.time (-1)
  s := Strip.time 6
  seed := fun x => Strip.seed x
  top := fun x => targetTime x
  load := meter k B

def main := trial D ceiling

def arrived (w : Control) : Prop := ∃ hw : w ∈ controlSet, main.OpenRun ⟨w, hw⟩

def Land (w : Control) (f : ESU → Phase) :=
  ∃ hw : w ∈ controlSet, main.Run ⟨w, hw⟩ (targetTime w) f

def field (w : Control) : ESU → Phase := Classical.epsilon (Land w)

lemma field_run {x} (hx : x ∈ main.finals) :
    main.Run x (targetTime x) (field x) := by
  obtain ⟨f, hf⟩ := hx
  have he : ∃ f, Land x f := ⟨f, x.property, hf⟩
  obtain ⟨_, h⟩ := Classical.epsilon_spec he
  exact h

end

/-- Vessel: use the open-success domain; for paths pick solutions to the
closed problem, to see continuity all the way up to thresholds. -/
@[instance_reducible] public def vessel : Vessel where
  afloatAt := arrived
  phVAt w := paper (field w)

attribute [local instance] vessel

lemma wet_iff [Voyage] [UIdx] (x : controlSet) : x.val ∈ wet ↔ main.OpenRun x :=
  ⟨fun h => h.2.choose_spec, fun h => ⟨x.property, x.property, h⟩⟩

lemma wet_final [Voyage] [UIdx] {w} (hw : w ∈ wet) :
    (⟨w, hw.1⟩ : controlSet) ∈ main.finals := by
  obtain ⟨f, h, -⟩ := (wet_iff ⟨w, hw.1⟩).mp hw
  exact ⟨f, h⟩

public theorem provideSpine : Spine where
  written := by
    intro _
    refine .of_forall (fun w hw => ?_)
    let := leg w
    have he : actualAt w = field w := by
      funext p
      exact add_sub_cancel _ _
    rw [he]
    have hr := field_run (wet_final hw)
    exact ⟨rfl, hr.toBook, hr.gauged, hr.agrees⟩

section
variable [Voyage]

/-- Input estimates and specifications for continuation. -/
structure Prepared [UIdx] : Prop where
  background : Ambient
  wall : ∀ p : ESU, p.1 ∈ active → ESU.z p = 0 → BackgroundWall pump p
  thread (p : ESU) (u : Phase) :
    ‖u.a - (pump p).a‖ ≤ 2 * headroom → Thread u.solder 0
  full : 10 * L ≤ fullT
  room [Horizon] : TimeOK → Room
  seeds : ∀ w ∈ controlSet, Strip.Initial w
  family : Strip.Family Strip.seed
  low : ∀ w ∈ controlSet, Low (Strip.time 6) (Strip.seed w)
  uniq : ∀ w t f g, OK w t f → OK w t g → EqOn f g (through t)
  high : ∀ (B : ℝ) (k : ℕ), ∃ C : ℝ, ∀ w t f, OK w t f →
    cost D (-L) t (paper f) ≤ B → cost k (-L) t (paper f) ≤ C

lemma prepared [StageOK] [StageActive] [Timing] [Sparse] [Strip.Basic] [Prologue]
    [MaxwellAPI] : Ev Prepared := by
  obtain ⟨c, hc⟩ := Strip.Basic.cost 0
  obtain ⟨r, hr, hth⟩ := thread_radius
  have hbudget : Ev (2 * headroom + M ^ (0.483 : ℝ) ≤ r ∧ m * M ^ c ≤ 2 * headroom) := by
    unfold headroom
    price [hr]
  filter_upwards [StageOK.background, StageActive.wall, StageOK.small [], Timing.full_ok,
      Timing.room_all, Strip.Basic.valid, Strip.Basic.cont, Prologue.uniq, Prologue.high,
      hc, hbudget]
    with i hb hw hp hf hr' hs hj hu hh hc' hv
  refine ⟨⟨hb.smooth, hb.good, hb.c_zero⟩, hw, ?_, hf, hr', hs, hj.1, ?_, hu, hh⟩
  · intro p u hub
    exact hth u ((norm_le_norm_sub_add _ _).trans
      ((add_le_add hub ((norm_fst_le _).trans (hp p))).trans hv.1))
  · intro w hx p hp'
    exact (hc' [] le_rfl w hx p ⟨hp'.1.2, hp'.2⟩).conn.trans hv.2

namespace Prepared
variable [UIdx] (h : Prepared)
include h

lemma length (x : controlSet) : Strip.time 6 ≤ targetTime x := by
  unfold targetTime
  rarith [seed_small, lower_L, (duration_bounds x.property h.full).1]

lemma end_le (x : controlSet) : targetTime x ≤ fullT + 2*L :=
  add_le_add_left (duration_bounds x.property h.full).2 _

lemma space (x : controlSet) : letI := leg x; Room :=
  letI := leg x; h.room (duration_bounds x.property h.full)

variable {k : ℕ} {B : ℝ} {x : controlSet} {t : ℝ} {f : ESU → Phase}

lemma report (hB : 0 < B) (hr : (trial k B).Run x t f) :
    OK x t f ∧ Dose k B t (paper f) := by
  have hg := (meter_le hB hr.time.1 (paper_smooth h.background.smooth hr.smooth)).mp hr.bound
  simp only [one_mul] at hg
  exact ⟨⟨x.property, hr.time, ⟨hr.toBook, hr.gauged, hr.agrees⟩, hg.1⟩, dose_iff.mpr hg.2⟩

lemma initial (x : controlSet) : OK x (Strip.time 6) (Strip.seed x) :=
  ⟨x.property, ⟨le_rfl, h.length x⟩,
    ⟨(h.seeds _ x.property).book, (h.seeds _ x.property).gauged, eqOn_refl ..⟩, h.low _ x.property⟩

lemma unique (hB : 0 < B) : (trial k B).Unique :=
  fun hf hg => h.uniq _ _ _ _ (h.report hB hf).1 (h.report hB hg).1

lemma sound [Adapter.SplitAPI] (hk : D ≤ k) (hB : 0 < B) : (trial k B).Sound where
  nonneg := seed_nonneg
  begun := Strip.time_mono (by norm_num)
  top := h.length
  cont := (duration_cont.comp continuous_subtype_val).add continuous_const
  joint := ⟨fun y => (h.seeds _ y.property).book.smooth, fun w _ =>
    (h.family.phase w).comp' (continuous_fst.subtype_val.prodMk continuous_snd).continuousOn
      (fun p hp => ⟨p.1.property, hp⟩)⟩
  book y := (h.seeds _ y.property).book
  gauged y := (h.seeds _ y.property).gauged
  regular := regular_meter hB h.background.smooth
  background := h.background
  wall := by
    intro y u hu
    have hn : active ∈ 𝓝 u := Icc_mem_nhds
      (lt_of_lt_of_le (by rarith [lower_L]) (seed_nonneg.trans hu.1))
      (lt_of_le_of_lt (hu.2.trans (h.end_le y)) (by rarith [lower_L]))
    filter_upwards [hn] with r hr p e
    exact h.wall p (e.symm ▸ hr)
  thread := by
    intro y u g hr p hp
    apply h.thread
    by_cases hm : -L ≤ p.1
    · exact (h.report hB hr).1.low p ⟨⟨hm, hp.1⟩, hp.2⟩
    · have he : g p = pump p := hr.before ⟨show p.1 ≤ 0 by rarith [lower_L, hm], hp.2⟩
      rw [he, sub_self, norm_zero]
      exact (mul_pos zero_lt_two head_pos).le
  high j := by
    obtain ⟨n, hn⟩ := exists_nat_ge (fullT + 3*L)
    obtain ⟨C, hc⟩ := h.high ((n+1)*B) j
    refine ⟨C, fun y u g hr => ?_⟩
    obtain ⟨hok, hd⟩ := h.report hB hr
    have cg := paper_smooth h.background.smooth hr.smooth
    have hu := hr.time.2.trans (h.end_le y)
    exact (cost_mono cg (neg_le_neg lower_L) le_rfl).trans (hc y u g hok ((cost_order hk).trans
      ((dose_iff.mp hd).mass cg (wide hr.time.1) n (by rarith [hu, hn]))))

lemma freight_le (x : controlSet) : letI := leg x
    ∀ q ∈ Escape.times, Escape.priceD q ≤ 1 / 2 * ceiling := by
  have hc : ContinuousOn freight (controlSet ×ˢ Icc (-L) (fullT + 2*L)) := by
    intro z hz
    let := leg z.1
    have hz' : Room := h.space ⟨z.1, hz.1⟩
    have c := (duration_cont.comp (continuous_fst (Y := ℝ))).prodMk continuous_snd
    exact (((hz'.mu_cd z.2).continuousAt.mul ((hz'.P_cd z.2).continuousAt.pow (D+100))).comp
      (x := z) c.continuousAt).continuousWithinAt
  let := leg x
  rintro q ⟨h₁, h₂⟩
  change q ≤ targetTime x - 1/2 at h₂
  have hq : q ∈ Icc (-L) (fullT + 2*L) :=
    ⟨by rarith [h₁], by rarith [h₂, h.end_le x]⟩
  rw [ceiling, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num), one_mul]
  exact le_max_of_le_right (le_csSup ((compact_controlSet.prod isCompact_Icc).bddAbove_image hc)
    ⟨(x, q), ⟨x.property, hq⟩, rfl⟩)

lemma certified (hx : x ∈ main.finals) (hs : classicalScoreAt x ≤ 1) :
    x.val ∈ wet := by
  let := leg x
  have hr := field_run hx
  have cv := paper_smooth h.background.smooth hr.smooth
  obtain ⟨hd, hl⟩ := (Escape.score_le_iff 1 (h.space x)
    (fun w _ => (cv.Ederivs w).continuous.continuousOn)).mp hs
  simp only [one_mul] at hd hl
  refine (wet_iff x).mpr ⟨field x, hr, lt_of_le_of_lt
    ((meter_le ceiling_pos (h.length x) cv).mpr ⟨?_, dose_iff.mp ?_⟩)
      (show (1:ℝ) / 2 < 1 by norm_num)⟩
  · intro p hp
    rw [← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num), one_mul]
    exact (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (P_pos _).le)).trans (hl p hp)
  · exact fun q hq => (hd q hq).trans (h.freight_le x q hq)

variable [Adapter.SplitAPI]

lemma main_sound : main.Sound := h.sound le_rfl ceiling_pos

variable [HalfTheory] [LocalPWAPI] [Recovery] [EdgeAPI]

lemma open_set [Restart] : IsOpen {x : controlSet | x.val ∈ wet} := by
  let := isCompact_iff_compactSpace.mp compact_controlSet
  simp_rw [wet_iff]
  exact h.main_sound.isOpen (h.unique ceiling_pos)

lemma data (w : List (Fin 4)) :
    ContinuousOn (fun p : main.finals × ESU => Ederivs w (phVAt p.1.val) p.2)
      {p | letI := leg p.1.val; p.2 ∈ iSlab history} := by
  let := isCompact_iff_compactSpace.mp compact_controlSet
  have hj := h.main_sound.family (h.unique ceiling_pos)
    (f := fun x => field x.val) (fun x => field_run x.property)
  exact ((hj.to_paper h.background.smooth).word w).mono (fun _ hp => ⟨hp.1.2, hp.2⟩)

lemma cont (w : List (Fin 4)) :
    ContinuousOn (fun p : Control × ESU => Ederivs w (phVAt p.1) p.2)
      {p | letI := leg p.1; p.1 ∈ wet ∧ p.2 ∈ iSlab history} := by
  let := isCompact_iff_compactSpace.mp compact_controlSet
  let := isCompact_iff_compactSpace.mp h.main_sound.compact
  exact descend (Y := main.finals) continuous_subtype_val.subtype_val
    (fun _ hp => ⟨⟨_, wet_final hp.1⟩, rfl⟩) ((h.data w).mono (fun _ hp => hp.2))

lemma compact : IsCompact {w | w ∈ wet ∧ classicalScoreAt w ≤ 1} := by
  let := isCompact_iff_compactSpace.mp compact_controlSet
  let := isCompact_iff_compactSpace.mp h.main_sound.compact
  have hc : Continuous (fun x : main.finals => classicalScoreAt x.val) :=
    Escape.continuous_score (v := fun x : main.finals => phVAt x.val)
      (horizon := fun x => leg x.val)
      (duration_cont.comp continuous_subtype_val.subtype_val) (fun x => h.space x.val)
      (fun w _ => h.data w)
  convert (isClosed_le hc (continuous_const (y := 1))).isCompact.image
    continuous_subtype_val.subtype_val using 1
  ext
  constructor
  · rintro ⟨hw, hs⟩
    exact ⟨⟨_, wet_final hw⟩, hs, rfl⟩
  · rintro ⟨x, hs, rfl⟩
    exact ⟨h.certified x.property hs, hs⟩

end Prepared

end

variable [StageOK] [StageActive] [Timing] [Sparse] [Strip.Basic] [Prologue]
    [MaxwellAPI] [HalfTheory] [LocalPWAPI] [Recovery] [Adapter.SplitAPI] [EdgeAPI] [Restart]

/-- Short experiments: use the same continuation with a tighter threshold. -/
lemma starters [Voyage] (j : ℕ) :
    ∃ r : ℝ, Ev (∀ w ∈ controlSet, w.1 = 0 → letI := leg w
      afloatAt w ∧ DSup j (phVAt w) (iSlab history) (m * M ^ r)) := by
  let k := max D (j+3)
  have kd : D ≤ k := le_max_left ..
  obtain ⟨c, hc⟩ := Prologue.start k kd
  obtain ⟨S, hS, bs⟩ := boxes_sup (E := State) j
  have budget : Ev (0 < m * M ^ c ∧ m * M ^ c ≤ 1 ∧
      S * ((m*M^c)/2) ≤ m * M ^ (c-1) ∧ m * M ^ (c-1) ≤ headroom) := by
    unfold headroom
    price [hS]
  refine ⟨c-1, ?_⟩
  filter_upwards [prepared, hc, budget] with i h hi hi'
  intro w hw hz
  let x : controlSet := ⟨w, hw⟩
  let := leg w
  let B := m * M ^ c
  have pos : 0 < B := hi'.1
  have small : B ≤ ceiling := hi'.2.1.trans ceiling_one

  have improve {t f} (ho : OK w t f)
      (hd : t = Strip.time 6 ∨ Dose k B t (paper f)) :
      meter k B t f < 1 ∧ meter D ceiling t f < 1 ∧
        DSup j (paper f) (iSlab (Icc (-L) t)) (m * M ^ (c-1)) := by
    have box : Boxed k (fun _ => B/2) (-L) t (paper f) :=
      dose_iff.mp (hi w t f ho hz hd)
    have cf := paper_smooth h.background.smooth ho.spine.smooth
    have ds : DSup j (paper f) (iSlab (Icc (-L) t)) (m * M ^ (c-1)) :=
      fun v hv p hp =>
        (bs (wide ho.time.1) cf (le_max_right ..) box v hv p hp).trans hi'.2.2.1
    have read (l : ℕ) (hl : l ≤ k) (C : ℝ) (hC : B ≤ C) : meter l C t f < 1 := by
      refine lt_of_le_of_lt ((meter_le (pos.trans_le hC) ho.time.1 cf).mpr ⟨?_, ?_⟩)
        (show (1:ℝ)/2 < 1 by norm_num)
      · intro p hp
        rw [← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num), one_mul]
        exact ((norm_fst_le _).trans (norm_fst_le _)).trans
          ((ds [] (Nat.zero_le _) p hp).trans hi'.2.2.2)
      · exact fun s hs ht => (cost_order hl).trans ((box s hs ht).trans
          (show B/2 ≤ _ by rarith [hC]))
    exact ⟨read _ le_rfl _ le_rfl, read _ kd _ small, ds⟩

  have reach : (trial k B).OpenRun x :=
    (h.sound kd pos).finish
      (improve (h.initial x) (.inl rfl)).1.le
      (fun _ _ hr => (improve (h.report pos hr).1 (.inr (h.report pos hr).2)).1)
  obtain ⟨f, hr, -⟩ := reach
  obtain ⟨ho, hd⟩ := h.report pos hr
  obtain ⟨-, hm, hs⟩ := improve ho (.inr hd)
  have hf : main.Run x (targetTime w) f :=
    ⟨hr.toBook, hr.gauged, hr.agrees, hr.time, hm.le⟩
  refine ⟨⟨hw, f, hf, hm⟩, ?_⟩

  have hr' := field_run (x := x) ⟨f, hf⟩
  have e := paper_congr h.background.smooth hr'.smooth hf.smooth
    (h.unique ceiling_pos hr' hf)
  intro v hv p hp
  exact le_of_eq_of_le (congrArg norm (through_word
    (paper_smooth h.background.smooth hr'.smooth) (paper_smooth h.background.smooth hf.smooth)
    e v (show p ∈ through _ from ⟨hp.1.2, hp.2⟩))) (hs v hv p hp)

public theorem provideVesselOK : VesselOK where
  wetOpen := prepared.mono fun h => h.open_set
  compact := prepared.mono fun h => h.compact
  cont := prepared.mono fun h => h.cont
  start := by
    intro _
    obtain ⟨_, h⟩ := starters 0
    exact h.mono fun hi w hw hz => (hi w hw hz).1
  short j := by
    obtain ⟨r, h⟩ := starters j
    refine ⟨r, ?_⟩
    filter_upwards [h, GoodShot.course, AtStart.ev] with i hi hc hz
    specialize hi control hc.1 hz
    rw [hc.leg_eq] at hi
    exact hi.2

end Reversal
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Map.Reversal.vessel
  SmoothBranching.ADS.Action.Map.Reversal.provideVesselOK
  SmoothBranching.ADS.Action.Map.Reversal.provideSpine

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map
