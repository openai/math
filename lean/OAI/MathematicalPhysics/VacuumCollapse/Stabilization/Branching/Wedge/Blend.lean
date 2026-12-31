module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Stagecraft
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

open scoped Names

open_stabilization_methods

/-!
# The wedge stage

Three parts: the setup for a smooth booth and cancellation tests,
the joint zoom console, and finally blending in pure signals.
-/

/-!
# The smooth booth: common setup for wedge and capsule

`Booth` holds the smooth data of a wedge evolution; `Scroll` its variation,
and `Program` adds the (infinite) tapes. Uniformly controlled either on the
sector or on a halo around the tip. With slot laws (`LiveSet`, `LivePart`)
we can test against the tip cancellation theorem for Shell, and so,
after joint interpolation, fulfill the assumptions of the triangle
calculus at every tiny beat in the sector. `bass` and `treble` are convenient
weights (use `upar [h.turf]` for comparisons).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

namespace Stagecraft

open Capsule Capsule.Packet Shell

local notation "FF" => V 4 → Ten ℝ
variable {θ : Turf} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Ledger
open scoped Cusp.Fast

def SafeValue (u : Hy (Ten ℝ)) : Prop := ∃ z, Near (𝓝 z) u ∧ Reduced.Good z

def LitStage (θ : Turf) (c : Hy Capsule) : Prop := ∃ r : Rates, Near (𝓝 r) c.S.r ∧ Bright θ r

def Times (U : Hy (Set X)) (B : Budget) (A : Hy (ℝ → ℝ)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Hy (X → ℝ → E)) : Prop :=
  ∀ p : Hy X, Ev (p ∈ U) → ∀ t : Hy ℝ, AllJetAt B (A t) (fun z => q z.1 z.2) (p, t)

/-- Rough admissibility on all of time. -/
structure Loft (U : Hy (Set X)) (c : Hy Capsule) (g : Hy (X → Packet θ)) : Prop
    extends Hall θ U c where
  time : Ev (c.S.time = univ)
  rates : Ev (∀ p ∈ U, (g p).i.r = c.S.r)
  bright : LitStage θ c
  well : Ev (∀ p ∈ U, (g p).i.Well c.cut univ)
  central : Ev (∀ p ∈ U, ∀ x ∈ c.S.domain, ‖sp ((g p).chart x)‖ < 0.6)
  safe (p : Hy X) : Ev (p ∈ U) → ∀ x : Hy (V 4), Ev (x ∈ c.S.domain ∨ sp x = 0) →
    SafeValue (stem g p ((g p).chart x))
  frame (p : Hy X) : Ev (p ∈ U) → ∀ t : Hy ℝ, ∃ s, Near (𝓝 s) ((g p).i.frame t) ∧ s.OK

/-- Smooth packet family inputs; rates fixed. Tape not tested yet. -/
structure Booth (U : Hy (Set X)) (c : Hy Capsule) (g : Hy (X → Packet θ)) : Prop
    extends Loft U c g where
  stem_j : JointDomain .base U univ 1 (stem g)
  settings : JointDomain .base U univ 1 (fun p => (g p).i.s.uncurry)
  slots : Times U .base 1 (fun p => (g p).i.q)

/-- Variation. Zero field-setting variation; rates may vary. -/
structure Scroll (B : Budget) (U : Hy (Set X)) (A : Hy (ℝ → ℝ)) (v : Hy (X → Packet θ)) : Prop where
  steady : Steady A
  stem_j : JointDomain B U univ A (stem v)
  settings : Ev (∀ p ∈ U, (v p).i.s = 0)
  slots : Times U B A (fun p => (v p).i.q)
  rates : Times U B A (fun p _ => (v p).i.r)

variable {B : Budget} {U : Hy (Set X)} {A : Hy (ℝ → ℝ)} {a t : Hy ℝ} {k : ℕ}

/-! ## Trace jets -/

def tipMap (n : ℕ) : (ℝ × Slot n) →L[ℝ] V 4 :=
  let L : Slot n →L[ℝ] V 3 := (Slot.lin_X 0).mk' _ |>.toContinuousLinearMap
  (txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ..).prod (L.comp (ContinuousLinearMap.snd ..)))

lemma jet_pt {n : ℕ} {z : Hy X} {s : Hy (X → ℝ)} {F : Hy (X → Slot n)}
    (hs : JetAt B k 1 (fun w => s w - s z) z) (hf : JetAt B k 1 F z) :
    JetAt B k 1 (fun w => (F w).pt (s w) - (F z).pt (s z)) z := by
  refine ((hs.prodMk (hf.sub (.const hf.val))).map (tipMap n)).congr ?_
  exact .of_forall (Eventually.of_forall fun w => ((tipMap n).map_sub (s w, F w) (s z, F z)).symm)

lemma jet_move {n : ℕ} {z : Hy X} {F : Hy (X → Slot n)}
    (hf : JetAt B k a F z) :
    JetAt B k a (fun w => (F w).pt 0) z :=
  (JetAt.zero.prodMk hf).map (tipMap n)

section

variable {i v : Hy (Cusp.Input θ)}

lemma tip_pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (hq : JetAt B k 1 i.q t) (hf : JetAt B k a f (i.tip t)) :
    JetAt B k a (fun s => f (i.tip s)) t :=
  hf.comp_centered (f := i.tip) (jet_pt (jet_sub_id k) hq.fst) (.const _)

lemma lens_jet (hq : JetAt B k 1 i.q t) (hg : AllJetAt B 1 i.g (i.tip t)) (hr : ‖i.r‖ ≲[B] 1)
    (n : ℕ) : JetAt B k 1 (i.lens n) t :=
  (JetAt.const hr).prodMk (hq.prodMk (tip_pull hq (f := jar n i.g) (.pi fun _ => hg.pds _ k)))

lemma dlens_jet (hq : JetAt B k 1 i.q t) (hg : AllJetAt B 1 i.g (i.tip t))
    (hv : JetAt B k a v.q t) (hu : AllJetAt B a v.g (i.tip t)) (hr : ‖v.r‖ ≲[B] a)
    (n : ℕ) : JetAt B k a (i.dlens v n) t := by
  have base := tip_pull hq (f := jar (n + 1) i.g) (a := 1) (.pi fun _ => hg.pds _ k)
  refine (JetAt.const hr).prodMk (hv.prodMk
    ((tip_pull hq (f := jar n v.g) (.pi fun _ => hu.pds _ k)).add (.sum fun j _ => ?_)))
  exact (((jet_move hv.fst).apply j).smul (base.map (Jar.up j)) (.const _)).mono (B := a) (by simp; exact .refl _)

end

variable {c : Hy Capsule} {g v : Hy (X → Packet θ)} {p : Hy X} {x : Hy (V 4)}

namespace Booth

variable (h : Booth U c g) (hp : Ev (p ∈ U))
include h hp

omit h [NormedSpace ℝ X] in
lemma param_germ (hu : Ev (IsOpen U)) (t : Hy ℝ) :
    Ev (∀ᶠ z in 𝓝 (p, t), z.1 ∈ U) := by
  filter_upwards [hp, hu] with _ hp hu using continuous_fst.continuousAt (hu.mem_nhds hp)

lemma tip_step (t : Hy ℝ) :
    Step .base (fun z => (z.1, (g z.1).i.tip z.2)) (p, t) := by
  have hg : AllJetAt .base 1 _ (p, t) := jet_sub_id
  exact fun k => (hg k).fst.prodMk (jet_pt (hg k).snd (h.slots _ hp t k).fst)

lemma trace (t : Hy ℝ) :
    AllJetAt .base 1 (fun z => eye (g z.1) z.2) (p, t) := by
  refine AllJetAt.prodMk ?_ ((h.slots _ hp t).prodMk
    ((h.tip_step hp t).run (h.stem_j _ hp _ (.of_forall trivial))))
  obtain ⟨_, hn, _⟩ := h.bright
  apply (AllJetAt.const (Budget.bound_base.mpr (limited hn))).congr
  filter_upwards [param_germ hp h.openU t, h.rates] with _ he hr
  exact he.mono fun _ hz => hr _ hz

lemma dtrace (hv : Scroll B U A v) (t : Hy ℝ) :
    AllJetAt B (A t) (fun z => deye (g z.1) (v z.1) z.2) (p, t) := by
  have s : Step B (fun z => (z.1, (g z.1).i.tip z.2)) (p, t) :=
    AllJetAt.mono_budget (h.tip_step hp t) B.base_le
  exact (hv.rates _ hp t).prodMk ((hv.slots _ hp t).prodMk
    ((s.run (hv.stem_j _ hp _ (.of_forall trivial))).add
      ((s.run ((jet_right (h.stem_j _ hp _ (.of_forall trivial))).mono_budget B.base_le)).scaled_apply
        fun k => jet_move (hv.slots _ hp t k).fst)))

end Booth

namespace Loft

omit [NormedSpace ℝ X]
variable (h : Loft U c g) (hp : Ev (p ∈ U))
include h hp

lemma near_r : ∃ r, Near (𝓝 r) (g p).i.r ∧ Bright θ r := by
  obtain ⟨r, hr, hb⟩ := h.bright
  refine ⟨r, hr.congr ?_, hb⟩
  filter_upwards [hp, h.rates] with _ hp he using (he _ hp).symm

lemma tip_safe (t : Hy ℝ) : SafeValue (stem g p ((g p).i.tip t)) := by
  simpa [Packet.chart, Frame.chart, Input.tip, Slot.pt] using
    h.safe _ hp (tx t 0) (.of_forall (.inr (by simp)))

lemma near_eye {w : Cusp.View θ} (hw : Near (𝓝 w) (eye (g p) t)) : w.Fine := by
  obtain ⟨_, hr, hb⟩ := h.near_r hp
  obtain ⟨_, hf, ho⟩ := h.frame _ hp t
  obtain ⟨_, hs, hg⟩ := h.tip_safe hp t

  obtain rfl := hr.unique hw.fst
  obtain rfl := hf.unique hw.snd.fst.fst
  obtain rfl := hs.unique hw.snd.snd
  exact ⟨hb, ho, hg⟩

omit hp in
/-- For the first global smoothing step. Enough to have the first view jet in time. -/
lemma cast (he : ∀ p : Hy X, Ev (p ∈ U) → ∀ t : Hy ℝ, JetAt .base 1 1 (eye (g p)) t) :
    Cast U c g where
  toHall := h.toHall
  setup := by
    apply ev_forall.mpr
    intro p
    apply ev_imp.mpr
    intro hp
    obtain ⟨P, hP, hPe⟩ := h.period
    have hd : Ev (Differentiable ℝ (eye (g p))) := by
      apply ev_forall.mpr
      intro t
      filter_upwards [(he _ hp t).cd] with _ ht using ht.differentiableAt (by simp)
    filter_upwards [hp, h.sector.valid, h.well, h.central, h.rates, hPe, hd] with _ hp hs hw hc hr hP' hd
    exact ⟨h.valid, hs, by rwa [hP'], hr _ hp, fun t => (hw _ hp).view trivial, hc _ hp, hd⟩
  fine p hp t := by
    obtain ⟨w, hw⟩ := limit (Budget.bound_base.mp (he _ hp t).val)
    exact ⟨w, h.near_eye hp hw, hw⟩
end Loft

lemma Times.cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Hy (X → ℝ → E)}
    (hq : Times U B A q) (hp : Ev (p ∈ U)) (k : ℕ) :
    Ev (∀ t, ContDiffAt ℝ k (q p) t) :=
  ev_forall.mpr fun t => (jet_slice (hq _ hp t) k).cd

lemma domain_class {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Hy (X → Ground E)}
    (hq : JointDomain B U univ A (fun p => (q p).uncurry)) (hp : Ev (p ∈ U)) (k : ℕ) :
    Ev ((q p).Class k univ) := by
  have hj : Ev (∀ x, ContDiffAt ℝ k (q p).uncurry x) :=
    ev_forall.mpr fun x => (jet_slice (hq _ hp x (.of_forall trivial)) k).cd
  filter_upwards [hj] with _ hj using fun _ _ _ => hj _

lemma Scroll.baseSettings (hv : Scroll B U A v) (hp : Ev (p ∈ U)) : Ev ((v p).i.s = 0) := by
  filter_upwards [hp, hv.settings] with _ hp he using he _ hp

namespace Booth

variable (h : Booth U c g)
include h
lemma cast : Cast U c g :=
  h.toLoft.cast fun _ hp t => jet_slice (h.trace hp t) _

variable (hp : Ev (p ∈ U))
include hp

lemma jarBase (x : Hy (V 4)) : AllJetAt .base 1 (g p).i.g x :=
  (jet_slice (h.settings _ hp x (.of_forall trivial))).prodMk (jet_slice (h.stem_j _ hp x (.of_forall trivial)))

/-- Any lens read at tip has finite fine limit. -/
lemma near_lens (t : Hy ℝ) (n : ℕ) : ∃ w, Near (𝓝 w) ((g p).i.lens n t) ∧ w.Fine := by
  obtain ⟨_, hr, _⟩ := h.near_r hp
  obtain ⟨w, hw⟩ := limit <| Budget.bound_base.mp <|
    (lens_jet (jet_slice (h.slots _ hp t) 0) (h.jarBase hp _) (Budget.bound_base.mpr (limited hr)) n).val
  refine ⟨w, hw, h.near_eye hp (t := t) ?_⟩
  apply (hw.map_nhds Lens.viewL.continuous.continuousAt).congr
  exact .of_forall (Input.view_lens _)

lemma dlens (hv : Scroll B U A v) (t : Hy ℝ) (n : ℕ) :
    ‖(g p).i.dlens (v p).i n t‖ ≲[B] A t := by
  refine (dlens_jet ((jet_slice (h.slots _ hp t) 0).mono_budget B.base_le)
    ((h.jarBase hp _).mono_budget B.base_le) (jet_slice (hv.slots _ hp t) 0) ?_
    (hv.rates _ hp t).val n).val
  refine AllJetAt.prodMk ?_ (jet_slice (hv.stem_j _ hp ((g p).i.tip t) (.of_forall trivial)))
  apply AllJetAt.zero.congr
  filter_upwards [hv.baseSettings hp] with _ he
  exact Eventually.of_forall fun x => congrArg (fun f => Ground.uncurry f x) he

variable [Engine]

lemma motion (he : Ev ((g p).i.Law univ)) : Ev ((g p).i.Motion univ) := by
  filter_upwards [domain_class h.stem_j hp (buffer θ), domain_class h.settings hp (buffer θ),
    h.well, hp, he, h.slots.cd hp 2] with _ hu hs hw hp he hq
  exact ⟨⟨(hw _ hp).toFine, ⟨hs, hu⟩⟩, he, fun t _ => hq t⟩

omit h in
lemma dmotion (hv : Scroll B U A v) (he : Ev ((g p).i.DLaw (v p).i univ)) :
    Ev ((g p).i.DMotion (v p).i univ) := by
  filter_upwards [domain_class hv.stem_j hp (buffer θ), hv.baseSettings hp, he, hv.slots.cd hp 2]
    with _ hu hs he hq
  exact ⟨⟨by rw [hs]; exact fun _ _ _ => contDiffAt_const, hu⟩, he, fun t _ => hq t⟩
end Booth

/-! ## Safety and ordinary jets near the tip -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma spJet {f : Hy (V 4 → E)} {y : Hy (V 3)} (hf : AllJetAt B a f (tx t y)) :
    AllJetAt B a (fun z => f (tx t z)) y :=
  (((Step.const t).prod Step.id).map (txCLE 3).toContinuousLinearMap).run hf

lemma spUniform {f : Hy (V 4 → E)} (D : Hy (Set (V 3)))
    (hf : ∀ y : Hy (V 3), Ev (y ∈ D) → AllJetAt B a f (tx t y)) (k : ℕ) :
    ∃ M : Hy ℝ, M ≲[B] a ∧ Ev (∀ y ∈ D,
      ContDiffAt ℝ k (fun z => f (tx t z)) y ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun z => f (tx t z)) y‖ ≤ M) := by
  obtain ⟨C, hC, _, h⟩ := jetAt_uniform B (fun y => y ∈ D) (fun _ => k) (fun _ => a)
    (fun _ z => f (tx t z)) id (fun y hy => spJet (hf y hy) _)
  refine ⟨C * |a|, ?_, ?_⟩
  · simpa using hC.mul (B.of_bound (abs_same a).bound)
  · filter_upwards [h] with _ h y hy
    exact ⟨(h y hy).1, fun _ hj => (iteratedFDeriv_le_jnorm hj).trans (h y hy).2⟩

lemma spLip {f : Hy (V 4 → E)} (hf : ∀ x : Hy (V 4), AllJetAt .base 1 f x) (t : Hy ℝ) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ y z, dist (f (tx t y)) (f (tx t z)) ≤ C * dist y z) := by
  obtain ⟨M, hM, h⟩ := spUniform (t := t) univ (fun _ _ => hf _) 1
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp hM)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  filter_upwards [h, hC] with _ h hC y z
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y => f (tx t y))
    (fun x hx => (h x hx).1.differentiableAt (by simp))
    (fun x hx => by
      rw [← norm_iteratedFDeriv_one]; exact ((h x hx).2 1 le_rfl).trans
        ((le_abs_self _).trans (hC.trans (le_max_left ..)))) trivial trivial
end

namespace Booth

variable (h : Booth U c g) (hp : Ev (p ∈ U))
include h hp

/-- Good even a little outside the sector, by smoothness and Good limit at tip. -/
lemma safeBall (t : Hy ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Hy (V 3), Ev (y ∈ Metric.closedBall (sp ((g p).i.tip t)) δ) →
      SafeValue (stem g p (tx t y)) := by
  obtain ⟨C, hC, hl⟩ := spLip (fun x => h.stem_j.slice hp x (.of_forall trivial)) t
  obtain ⟨z, hz, hg⟩ := h.tip_safe hp t
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Reduced.isOpen_good.mem_nhds hg)
  refine ⟨(r / 2) / C, by positivity, fun y hy => ?_⟩
  have hx : Ev (stem g p (tx t y) ∈ Metric.closedBall z r) := by
    filter_upwards [hy, hl, hz.mem (Metric.closedBall_mem_nhds _ (half_pos hr))]
      with _ hy hl hz
    specialize hl y (sp ((g p).i.tip t))
    simp only [Input.tip, Slot.pt, sp_tx] at hl hy
    refine (dist_triangle _ _ _).trans ((add_le_add (hl.trans ?_) (Metric.mem_closedBall.mp hz)).trans
      (add_halves r).le)
    rw [mul_comm]; exact (le_div_iff₀ hC).mp hy
  obtain ⟨w, hw, hn⟩ := (isCompact_closedBall ..).exists_near hx
  exact ⟨w, hn, hb hw⟩

lemma tip_dist (hx : Near (𝓝 0) (sp x)) {δ : ℝ} (hd : 0 < δ) :
    Ev (dist (sp ((g p).chart x)) (sp ((g p).i.tip (x 0))) ≤ δ) := by
  obtain ⟨s, hs, _⟩ := h.frame _ hp (x 0)
  have hc : ContinuousAt (fun z : Slot θ.a × V 3 => z.1.X z.2) (s, 0) :=
    (Slot.cd_X (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt
  have hn := ((hs.prodMk hx).map_nhds hc).dist ((hs.prodMk (.const 0)).map_nhds hc)
  simp only [Packet.chart, Frame.chart, sp_tx, Input.tip, Slot.pt]
  exact hn.ev (ge_mem_nhds (by simpa))

end Booth

/-- Sector ∪ infinitesimal halo in aligned coordinates. -/
def Zone (S : Hy Sector) (x : Hy (V 4)) : Prop :=
  Ev (x ∈ S.domain) ∨ Near (𝓝 0) (sp x)

lemma Zone.limited {S : Hy Sector} (h : Zone S x) (hs : WValid S) : ‖sp x‖ ≲ 1 := by
  rcases h with h | h
  · refine bound_one_iff.mpr ⟨0.25, ?_⟩
    filter_upwards [h, hs.valid] with _ h hs
    simpa using (hs.norm_lt h.2).le
  · exact Shell.limited h

lemma Scroll.dsJet (hv : Scroll B U A v) (hp : Ev (p ∈ U)) (y : Hy (V 4)) :
    Full B p y (A (y 0)) (fun p => (v p).dstate) :=
  AllJetAt.zero.prodMk (Full.j2 (f := stem v) (hv.stem_j _ hp y (.of_forall trivial)))

namespace Booth

variable (h : Booth U c g)
include h
section
variable (hp : Ev (p ∈ U))
include hp

lemma stateJet (y : Hy (V 4)) :
    Full .base p y 1 (fun p => (g p).state) := by
  refine AllJetAt.prodMk ?_ (Full.j2 (f := stem g) (h.stem_j _ hp _ (.of_forall trivial)))
  refine AllJetAt.prodMk ?_ (.const ?_)
  · exact (Full.j2 (f := fun p => (g p).i.s.uncurry) (h.settings _ hp _ (.of_forall trivial))).fst
  · exact Budget.bound_base.mpr (.const _)

lemma stage_near {y : Hy (V 4)} (hs : SafeValue (stem g p y)) :
    ∃ z, Near (𝓝 z) ((g p).state y) ∧ Reduced.Good z.2.1.1 := by
  obtain ⟨z, hz⟩ := limit (Budget.bound_base.mp (h.stateJet hp y).val)
  obtain ⟨_, hu, hg⟩ := hs
  obtain rfl := hu.unique hz.snd.fst.fst
  exact ⟨z, hz, hg⟩

lemma lcJet {y : Hy (V 4)} (hs : SafeValue (stem g p y)) : AllJetAt .base 1 (g p).i.lc y := by
  obtain ⟨_, hn, hg⟩ := h.stage_near hp hs
  exact (jet_slice (h.stateJet hp y)).comp_left (.of_near (Reduced.lin_cd hg) hn)

lemma dlcJet {y : Hy (V 4)} (hs : SafeValue (stem g p y)) (hv : Scroll B U A v) :
    AllJetAt B (A (y 0)) ((g p).i.dlc (v p).i) y := by
  obtain ⟨_, hn, hg⟩ := h.stage_near hp hs
  have i := ((jet_slice (h.stateJet hp y)).comp_left (.of_near
    ((Reduced.lin_cd hg).fderiv_right (m := ∞) (by decide)) hn)).mono_budget B.base_le
  refine (i.scaled_apply (jet_slice (hv.dsJet hp y))).congr ?_
  filter_upwards [hv.baseSettings hp] with _ he using .of_forall (Packet.dlc_eq _ _ he)

lemma seatSafe (hx : Zone c.S x) : SafeValue (stem g p ((g p).chart x)) := by
  rcases hx with hx | hx
  · exact h.safe _ hp _ (hx.mono fun hn => Or.inl hn)
  · obtain ⟨_, hd, hi⟩ := h.safeBall hp (x 0)
    have hh := hi _ (h.tip_dist hp hx hd)
    simpa [Packet.chart, Frame.chart] using hh
end

variable (r : Ledger X) (hp : Ev (r.p ∈ U)) (hx : Zone c.S r.x)
include hp hx

lemma perch : r.Perch g := by
  refine ⟨hx.limited h.sector, (h.slots _ hp _).fst, h.frame _ hp _, ?_⟩
  filter_upwards [hp, h.openU, h.well] with _ hp hu hw
  filter_upwards [continuousAt_fst (hu.mem_nhds hp)] with z hz t using (hw _ hz).ok _ trivial

/-- Ledger zoom jets at any such point: state satisfies gauge. -/
lemma gauge : r.Gauge g := by
  have hpch := h.perch r hp hx
  have hj := h.stateJet hp (r.seat g)
  exact ⟨hpch, .of_jet ((hpch.pull hj).mono_budget r.B.base_le),
    ⟨Budget.bound_base.mp hj.fst.val, h.seatSafe hp hx, (hj.mono_budget r.B.base_le).val⟩⟩

lemma live (hd : r.d ≺[r.B] 1) : ∃ z, r.Live z g := by
  have hg := h.gauge r hp hx
  obtain ⟨z, hn, hs⟩ := h.stage_near hp (h.seatSafe hp hx)
  exact ⟨z, hg.toPerch, ⟨hg.cost, hn⟩, hs, hd⟩

lemma tilt (hv : Scroll r.B U A v) : r.GaugeD (A (r.x 0)) g v := by
  refine ⟨.of_jet ((h.perch r hp hx).pull (hv.dsJet hp _)), (hv.slots _ hp _).fst, ?_⟩
  filter_upwards [hp, h.openU, hv.settings] with _ hp hu he
  filter_upwards [continuousAt_fst (hu.mem_nhds hp)] with z hz using he _ hz
end Booth

/-- Parameter and band point; Ledger at angular scale (`Tiny` if small for budget). -/
structure Beat (B : Budget) (U : Hy (Set X)) (c : Hy Capsule) where
  p : Hy X
  x : Hy (V 4)
  valid : WValid c.S
  hp : Ev (p ∈ U)
  hx : Ev (x ∈ c.S.band)

namespace Beat

variable (d : Beat B U c)
omit [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev r : Ledger X := band B d.p d.valid d.hx

abbrev Tiny := d.r.d ≺[B] 1
abbrev hour : Hy ℝ := d.x 0
lemma domain : Ev (d.x ∈ c.S.domain) := d.hx.mono fun h => h.1

lemma zone : Zone c.S d.r.x := Or.inl d.domain

end Beat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Hy ℝ}

lemma Beat.band (hv : WValid c.S) {f : Hy (X → V 4 → E)}
    (h : ∀ d : Beat B U c, d.r.Cost (A d.hour) b f) :
    JointBand B U c.S A b f :=
  fun p hp x hx => h ⟨p, x, hv, hp, hx⟩

lemma Beat.cost (d : Beat B U c) {f : Hy (X → V 4 → E)}
    (h : JointPure B U c.S A b f) : d.r.Cost (A d.hour) b f := h.band _ d.hp _ d.hx

lemma scale_tiny {S : Hy Sector} (h : WValid S) {d : Hy ℝ} (hd : d ≺ 1) (i : Fin 3) :
    S.r.scale d i ≺ 1 := by
  cases i using Fin.cases with
  | zero => simpa using hd
  | succ i =>
    obtain ⟨S₀, v⟩ := h.exists_ref
    have hp := (v.valid.α i).1
    have hn : Near (𝓝 (S₀.r.α i)) (S.r.α i) :=
      v.r.map_nhds (contDiffAt_pi.mp (Rates.contDiffAt_α (k := 0) v.valid.κ.ne') i).continuousAt
    have h' := ((near_zero_iff.mpr hd).prodMk hn).map_nhds
      (continuousAt_fst.rpow continuousAt_snd (Or.inr hp))
    apply near_zero_iff.mp
    simpa only [Real.zero_rpow hp.ne', Rates.scale_succ] using h'

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma Beat.near (d : Beat B U c) (hd : d.Tiny) : Near (𝓝 0) (sp d.x) :=
  near_pi.mpr fun i => near_zero_iff.mpr
    ((d.valid.coord d.hx i).trans_strict (scale_tiny d.valid hd.strict i))

/-! ## Add tapes -/

def bass (θ : Turf) : ℝ := 0.9 * θ.S - 100
def treble (θ : Turf) : ℝ := θ.prominence + 50000

/-- The region hypothesis is here for interpolation. -/
structure Program (B : Budget) (U : Hy (Set X)) (c : Hy Capsule) (g : Hy (X → Packet θ)) : Prop
    extends Booth U c g where
  region : ParamRegion B U
  fund : Fund θ B U c 1 0 (fun p => (g p).tape)

/-- Pay `l` weights; can include rate variations if paying at least one. -/
structure Part (B : Budget) (U : Hy (Set X)) (c : Hy Capsule) (A : Hy (ℝ → ℝ)) (l : Hy ℝ)
    (v : Hy (X → Packet θ)) : Prop extends Scroll B U A v where
  fund : Fund θ B U c A l (fun p => (v p).tape)
  loss : Ev (l ∈ Icc (0 : ℝ) θ.B)
  fixed : Fixed U v ∨ Ev (1 ≤ l)

variable {l : Hy ℝ}

lemma LitStage.ev (h : LitStage θ c) : Ev (Bright θ c.S.r) := by
  obtain ⟨r, hr, hb⟩ := h
  exact hr.ev hb.eventually

lemma LitStage.lead (h : LitStage θ c) : Ev (θ.S - 1 < c.lead ∧ c.lead < θ.S) :=
  h.ev.mono (fun e => e.m_bounds)

omit [NormedSpace ℝ X] in
lemma Loft.turf (h : Loft U c g) : Ev (
    θ.S - 1 < c.lead ∧ c.lead < θ.S ∧ bass θ = 0.9 * θ.S - 100 ∧
    treble θ = θ.prominence + 50000 ∧
    boost θ = θ.S + 10 ^ 7 * (θ.B : ℝ) ∧ θ.prominence = θ.S + 10 ^ 6 * θ.B ∧
    c.start θ = c.lead + 0.14 * θ.α ∧ 100000000000 * θ.B < θ.S ∧ 1000 < θ.B ∧
    0 < θ.α ∧ θ.α < 0.001) := by
  filter_upwards [h.bright.lead] with _ hm
  refine ⟨hm.1, hm.2, rfl, rfl, rfl, rfl, rfl, ?_⟩
  upar at h.valid.tower

lemma Part.bound (h : Part B U c A l v) : Ev (0 ≤ l ∧ l ≤ θ.B) := h.loss

variable [Engine]

structure LiveSet (B : Budget) (U : Hy (Set X)) (c : Hy Capsule) (g : Hy (X → Packet θ)) : Prop
    extends Program B U c g where
  law : Ev (∀ p ∈ U, (g p).i.Law univ)

structure LivePart (B : Budget) (U : Hy (Set X)) (c : Hy Capsule) (A : Hy (ℝ → ℝ)) (l : Hy ℝ)
    (g v : Hy (X → Packet θ)) : Prop extends Part B U c A l v where
  law : Ev (∀ p ∈ U, (g p).i.DLaw (v p).i univ)

section
variable (c : Capsule) (g v : X → Packet θ)
/-- Playback, Eulerian variation, aligned variation. -/
abbrev sound (p) := c.cusp (g p)
abbrev echo (p) := c.dcusp (g p) (v p)
abbrev track (p) := c.followCusp (g p) (v p)
end

namespace Program

variable (h : Program B U c g)
include h
omit [Engine] in
lemma air : Air B U c g := ⟨h.cast, h.fund, fun _ hp t => (h.trace hp t).mono_budget B.base_le⟩

variable (hv : Part B U c A l v)
omit [Engine] in
include hv in
lemma wind : Wind B U c g v A l :=
  ⟨hv.fund, fun _ hp t => h.dtrace hp hv.toScroll t, hv.bound.mono (fun h => h.1), hv.fixed⟩

variable [EmitAPI] [FlashAPI] [TransportAPI]

lemma sound_pure : JointPure B U c.S 1 c.lead (along g (sound c g)) := by
  simpa [Channel.bonus] using! h.air.sound .full

lemma sound_bass : JointPure B U c.S 1 (bass θ) (along g (sound c g)) :=
  h.sound_pure.mono_b h.sector (by upar [h.turf])

include hv

/-- Aligned variation inherits stipulated weight. -/
lemma track_pure : JointPure B U c.S A (c.lead - l) (track c g v) := by
  simpa [Channel.bonus] using! h.air.dsound (h.wind hv) .full (by simp)

omit hv in
lemma track_eq (v : Hy (X → Packet θ)) : Ev (∀ p ∈ U,
    track c g v p = along g (echo c g v) p + walk g v (along g (sound c g)) p) := by
  apply ev_forall.mpr
  intro p
  apply ev_imp.mpr
  intro hp
  have hd : Ev (Differentiable ℝ (sound c g p)) := by
    apply ev_forall.mpr
    intro y
    have i := (h.air.global hp y).of_le (j := 1) (by upar [h.turf])
    filter_upwards [i.cd] with _ hi
    exact (hi.differentiableAt (by simp)).comp y (differentiableAt_const _ |>.prodMk differentiableAt_id)
  filter_upwards [hp, h.well, h.slots.cd hp 1, hd] with _ hp hw hq hd
  funext x
  exact congrArg _ ((g p).walk_comp_chart (v p) ((hq _).fst.differentiableAt (by simp))
    (fun t => (hw _ hp).ok t trivial) (hd _)).symm
end Program

omit [Engine] in
lemma Booth.pureWalk (h : Booth U c g) (hv : Scroll B U A v) {f : Hy (X → V 4 → E)}
    (hf : JointPure B U c.S 1 b f) : JointPure B U c.S A (b - 1) (walk g v f) where
  band := Beat.band h.sector fun d =>
    (d.cost hf).walk ((h.perch _ d.hp d.zone).velocity (h.tilt _ d.hp d.zone hv).tilts)
  lower := by
    filter_upwards [hf.lower, h.sector.valid] with _ h hs p hp x hx
    have he := ((h _ hp).eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    simp [walk, Packet.walk, he]

variable [EmitAPI] [FlashAPI] [TransportAPI]
namespace Program

variable (h : Program B U c g) (hv : Part B U c A l v)
include h hv

/-- Eulerian: lose one, for chart velocity. -/
lemma echo_pure : JointPure B U c.S A (c.lead - l - 1) (along g (echo c g v)) := by
  refine (((h.track_pure hv).mono_b h.sector ?_).sub
    ((h.pureWalk hv.toScroll h.sound_pure).mono_b h.sector ?_)).congr h.openU h.sector ?_
  · upar
  · upar [hv.bound]
  · filter_upwards [h.track_eq v] with _ he p hp x hx
    rw [Pi.sub_apply, he _ hp, add_sub_cancel_right]

lemma echo_bass : JointPure B U c.S A (bass θ) (along g (echo c g v)) :=
  (h.echo_pure hv).mono_b h.sector (by upar [h.turf, hv.bound])
end Program

/-! ## Wave cancellation -/

section
omit [Engine] [EmitAPI] [FlashAPI] [TransportAPI]

def Door (S : Sector) (g : Packet θ) : Prop :=
  IsOpen S.lower ∧ (∀ t, (g.i.frame t).OK) ∧ Continuous g.inv

lemma Booth.door (h : Booth U c g) : Ev (∀ p ∈ U, Door c.S (g p)) := by
  apply ev_forall.mpr
  intro p
  apply ev_imp.mpr
  intro hp
  filter_upwards [hp, h.well, h.slots.cd hp 0, h.sector.valid] with _ hp hw hc hs
  have ho := fun t => (hw _ hp).ok t trivial
  exact ⟨hs.isOpen_lower, ho, continuous_iff_continuousAt.mpr
    fun y => (cd_unchart (hc _).fst (ho _)).continuousAt⟩

namespace Door

variable {S : Sector} {g : Packet θ} {x : V 4} (h : Door S g) (hx : x ∈ S.lower)
include h hx

/-- Lower agreement: Eulerian germs equal. -/
lemma through {u v : FF} (he : EqOn (u ∘ g.chart) (v ∘ g.chart) S.lower) :
    u =ᶠ[𝓝 (g.chart x)] v := by
  have he' : g.inv (g.chart x) ∈ S.lower := by
    rw [show g.inv (g.chart x) = x from unchart_chart (h.2.1 _)] ; exact hx
  filter_upwards [h.2.2.continuousAt (h.1.mem_nhds he')] with y hy
  have q : u (g.chart (g.inv y)) = v (g.chart (g.inv y)) := he hy
  rwa [show g.chart (g.inv y) = y from chart_unchart (h.2.1 _)] at q

lemma op_zero {u : FF} (he : EqOn (u ∘ g.chart) 0 S.lower)
    (l : V 4 → LC SymIx ℝ) : applyLC l u (g.chart x) = 0 := by
  rw [applyLC, j2_congr (h.through hx (v := 0) he), Stab.Laser.j2_zero]
  exact (LC.residL _ _ (l _)).map_zero

end Door

variable [Reduced.ReducedAPI]
namespace Booth

/-- Even without laws/plans: brutal bound, two jets lost. -/
lemma pure_eop (h : Booth U c g) {u : Hy (X → FF)}
    (hu : JointPure B U c.S A b (along g u)) : JointPure B U c.S A (b - 2) (eop g u) where
  band := Beat.band h.sector fun d =>
    have i := h.gauge d.r d.hp d.zone
    i.eop_cost i.lc_cost (d.cost hu)
  lower := by
    filter_upwards [hu.lower, h.door] with _ hu hd p hp _ hx
    exact (hd _ hp).op_zero hx (hu _ hp) _

lemma pure_deop (h : Booth U c g) (hv : Scroll B U A v) {u : Hy (X → FF)}
    (hu : JointPure B U c.S 1 b (along g u)) : JointPure B U c.S A (b - 2) (deop g v u) where
  band := Beat.band h.sector fun d =>
    have i := h.gauge d.r d.hp d.zone
    i.deop (i.dlc_cost (h.tilt _ d.hp d.zone hv)) (d.cost hu)
  lower := by
    filter_upwards [hu.lower, h.door] with _ hu hd p hp _ hx
    exact (hd _ hp).op_zero hx (hu _ hp) _
end Booth

end

section
omit [EmitAPI] [FlashAPI] [TransportAPI]

namespace LiveSet

variable (h : LiveSet B U c g) (hp : Ev (p ∈ U))
include h hp

lemma motion : Ev ((g p).i.Motion univ) :=
  h.toBooth.motion hp ((hp.and h.law).mono fun e => e.2 _ e.1)

variable {δ : ℝ}
  (hs : ∀ y : Hy (V 3), Ev (y ∈ Metric.closedBall (sp ((g p).i.tip t)) δ) →
      SafeValue (stem g p (tx t y)))
include hs
/-- Fix p and time: lens in fine compact; spatial LC jets controlled on safe ball. -/
lemma target :
    ∃ (H : Set (Lens θ (focus θ))) (M : Hy ℝ), IsCompact H ∧ (∀ w ∈ H, w.Fine) ∧
      Ev (Target (g p) H t δ M) ∧ M ≲[B] 1 := by
  obtain ⟨w, hw, hf⟩ := h.near_lens hp t (focus θ)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Lens.viewL.continuous.continuousAt.eventually (Cusp.View.Fine.eventually hf))
  obtain ⟨M, hM, hj⟩ := spUniform _ (fun y hy => h.lcJet hp (hs _ hy)) (depth θ)
  refine ⟨Metric.closedBall w r, M, isCompact_closedBall .., fun _ hx => hb hx, ?_, hM.mono B.base_le⟩
  filter_upwards [h.motion hp, hw.mem (Metric.closedBall_mem_nhds _ hr), hj] with _ hm hw hj using ⟨hm, hw, hj⟩

variable (hv : LivePart B U c A l g v)
include hv

omit h hs in
lemma dmotion : Ev ((g p).i.DMotion (v p).i univ) :=
  Booth.dmotion hp hv.toScroll ((hp.and hv.law).mono fun e => e.2 _ e.1)

lemma targetD : ∃ M : Hy ℝ, Ev (TargetD (g p) (v p) t δ M) ∧ M ≲[B] A t := by
  obtain ⟨M, hM, hj⟩ := spUniform _ (a := A t) (fun y hy => h.dlcJet hp (hs _ hy) hv.toScroll) (depth θ)
  refine ⟨M, ?_, hM⟩
  filter_upwards [dmotion hp hv, (jet_slice (h.dtrace hp hv.toScroll t) 2).cd, hj]
    with _ hm hw hj using ⟨hm, hw, hj⟩

end LiveSet
end

variable [Reduced.ReducedAPI] [JointInterpAPI] [PrismAPI]

namespace LiveSet

variable (h : LiveSet B U c g)
include h

/-- L applied to playback. Interpolate brutal all-orders bound with strong `Air.cancel`
(on values); the latter only needed where radius is budget-small, so near tip. -/
lemma cancel : JointPure B U c.S 1 (treble θ) (eop g (sound c g)) := by
  apply (h.pure_eop h.sound_bass).interp h.region h.sector h.time Steady.one (.const _) (.const _) zero_lt_one
  intro p hp x hx hd
  let d : Beat B U c := ⟨p, x, h.sector, hp, hx⟩
  obtain ⟨δ, hδ, hs⟩ := h.safeBall hp (x 0)
  obtain ⟨_, _, hc, hf, ht, hm⟩ := h.target hp hs
  have hi := h.air.cancel hp hx hd.strict hδ
    (h.tip_dist hp (d.near hd) (by positivity)) hc hf ht hm
  simp only [Pi.one_apply, one_mul]
  exact hi.trans (B.of_bound (power_mono (h.sector.rho_bound hx) (h.sector.rho_pos hx)
    (.const _) (.const _) (by upar [h.turf])))

lemma trial (d : Beat B U c) (hd : d.Tiny) : d.r.Trial (bass θ) (treble θ) g (sound c g) :=
  ⟨h.live _ d.hp d.zone hd, by upar [h.turf], by upar [h.turf],
    d.cost h.sound_bass, d.cost h.cancel⟩

variable (hv : LivePart B U c A l g v)
include hv

/-- Variation: variation-of-L contribution included. -/
lemma cancel_d : JointPure B U c.S A (treble θ) (eop g (echo c g v) + deop g v (sound c g)) := by
  apply ((h.pure_eop (h.echo_bass hv.toPart)).add (h.pure_deop hv.toScroll h.sound_bass)).interp
    h.region h.sector h.time hv.steady (.const _) (.const _) zero_lt_one
  intro p hp x hx hd
  let d : Beat B U c := ⟨p, x, h.sector, hp, hx⟩
  obtain ⟨δ, hδ, hs⟩ := h.safeBall hp (x 0)
  obtain ⟨_, _, hc, hf, ht, hm⟩ := h.target hp hs
  obtain ⟨_, ht', hm'⟩ := h.targetD hp hs hv
  have hi := h.air.cancel_d hp hx hd.strict hδ
    (h.tip_dist hp (d.near hd) (by positivity)) hc hf ht hm (h.wind hv.toPart)
    ht' hm' (h.dlens hp hv.toScroll _ _)
  exact hi.trans ((Budget.Bound.refl _).mul (B.of_bound (power_mono (h.sector.rho_bound hx)
    (h.sector.rho_pos hx) ((Bound.const _).sub hv.fund.loss) (.const _) (by upar [h.turf, hv.bound]))))

lemma trialD (d : Beat B U c) (hd : d.Tiny) :
    d.r.TrialD (A d.hour) (bass θ) (treble θ) g v (sound c g) (echo c g v) :=
  ⟨h.trial d hd, h.tilt _ d.hp d.zone hv.toScroll,
    d.cost (h.echo_bass hv.toPart), d.cost (h.cancel_d hv)⟩
end LiveSet
end Stagecraft

/-!
# Joint zoom console

Upgrade from smoothness and slice pattern (`Console`) to a jointly-controlled
leading order comoving approximation (`GoodZoom`), via interpolation and
the one-slice `Cusp.RollAPI` Taylor estimate. Its persistence under `Quiet`
changes; action on jointly pure fields. A near-damped slot pairs this
calculus with an indicial gap.
-/

namespace Stagecraft

open Capsule Capsule.Packet Shell

local notation "FF" => V 4 → Ten ℝ
variable {θ : Turf} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Ledger

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "LL" => LC ι ℝ
local notation "LField" => V 4 → LL
variable {B : Budget} {a : Hy ℝ}

/-! ## Comoving dilation and operator pushforward: rough costs -/

section
variable {p : Hy X} {f : Hy (X → Mat 4 4)}

lemma jetMatrix (hf : ∀ i j, AllJetAt B a (fun z => f z i j) p) :
    AllJetAt B a f p := .pi fun i => .pi fun j => hf i j

lemma jetEntry (hf : AllJetAt B a f p) (i j : Fin 4) : AllJetAt B a (fun z => f z i j) p := by
  change AllJetAt B a (fun z i j => f z i j) p at hf
  exact (hf.apply i).apply j

lemma jetMatMul {g : Hy (X → Mat 4 4)} {b : Hy ℝ}
    (hf : AllJetAt B a f p) (hg : AllJetAt B b g p) :
    AllJetAt B (a * b) (fun z => f z * g z) p :=
  jetMatrix fun i j => by
    simp only [Matrix.mul_apply]
    exact .sum fun k _ => (jetEntry hf i k).mul (jetEntry hg k j)

lemma pushJet {l : Hy (X → LL)} {j : Hy (X → Jet2 (V 4))} {b : Hy ℝ}
    (hl : AllJetAt B a l p)
    (hj : AllJetAt B b (fun z => (j z).1.2) p)
    (hk : AllJetAt B b (fun z => (j z).2) p) (hb : 1 ≲[B] b) :
    AllJetAt B (b * a * b) (fun z => (l z).push (j z)) p := by
  have m (c : Hy ℝ) : c ≲[B] c * b := by simpa using (Budget.Bound.refl c).mul hb
  refine (jetMatMul (jetMatMul (jetMatrix (f := fun z => (j z).1.jac)
    fun i k => (hj.apply k).apply i) hl.fst) (jetMatrix fun i k => (hj.apply i).apply k)).prodMk
    ((AllJetAt.pi fun k => ?_).prodMk (hl.snd.snd.mono ?_))
  · refine AllJetAt.mono ?_ (m _)
    refine (AllJetAt.sum fun i _ => ((hj.apply i).apply k).smul (hl.snd.fst.apply i)).add ?_

    have i := (((hl.fst.map (boxJetL _)).clm_apply hk).apply k).smul
      (AllJetAt.const (c := fun [UIdx] => (1 : Matrix ι ι ℝ)) (B.of_bound (Bound.const _)))
    simpa only [mul_one, mul_comm, boxJetL_apply] using! i
  · exact Budget.Bound.trans (by simpa [mul_comm] using m a) (m _)
end

variable {S : Hy Sector}

/-- Comoving dilation about q, multiplier `D`; x comoving coordinates. -/
structure Reel (S : Hy Sector) (q : Hy ℝ) (x : Hy (V 4)) : Prop where
  valid : WValid S
  price : S.r.d q (x 0) ≲ 1
  range : ‖sp x‖ ≲ 1

variable {p : Hy X} {q : Hy ℝ} {x : Hy (V 4)} {l : Hy (X → V 4 → LC ι ℝ)}

namespace Reel

variable (h : Reel S q x)
local notation "D" => S.r.d q (x 0)
local notation "y" => S.r.roll q x

include h

omit h in
lemma pos (_ : Reel S q x) : Ev (0 < D) := ev_d_pos ..

lemma inv : 1 ≲ D⁻¹ := by simpa using h.price.inv_rev (h.pos.mono fun hx => hx.ne')

lemma scale_eq (i : Fin 3) : Ev (S.r.dil (x 0 - q) i = D ^ S.r.weight i) :=
  h.valid.valid.mono fun hs => congrFun (scale_d hs.weights q (x 0)).symm i

lemma scale (i : Fin 3) : S.r.dil (x 0 - q) i ≲ 1 :=
  (Bound.of_ev_eq (h.scale_eq i)).trans (power_one h.price (h.pos.mono fun hx => hx.le)
    (weight_bound h.valid i) (h.valid.valid.mono fun hs => (hs.weights.weight i).1.le))

lemma scaleInv (i : Fin 3) : (S.r.dil (x 0 - q) i)⁻¹ ≲ D⁻¹ := by
  apply Bound.inv_rev _ (h.pos.mono fun hx => hx.ne')
  have i' := power_mono h.price h.pos (.const 1) (weight_bound h.valid i)
    (h.valid.valid.mono fun hs => (hs.weights.weight i).2)
  simp only [Real.rpow_one] at i'
  exact i'.trans (.of_ev_eq ((h.scale_eq i).mono fun h => h.symm))

lemma spatial (B : Budget) : AllJetAt B 1 (fun z => sp (S.r.roll q z)) x :=
  .pi fun i => (h.valid.jet_roll_sp (X := id) (jet_sp (B.of_bound h.range)) (jet_sub_id.apply 0)
    q i).mono (B.of_bound (h.scale i))

lemma roll (B : Budget) : Step B (S.r.roll q) x := by
  simpa [Rates.roll] using!
    ((Step.id.apply 0).prod (.of_jet (h.spatial B))).map (txCLE 3).toContinuousLinearMap

lemma rolled {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (X → V 4 → E)}
    (hf : Full B p y a f) :
    Full B p x a (fun w => f w ∘ S.r.roll q) :=
  (Step.id.fst.prod (show Step B (fun z => S.r.roll q z.2) (p, x) from jet_const_family p (h.roll B))).run
    (g := fun z => f z.1 z.2) hf

lemma tiny (hd : D ≺ 1) : Near (𝓝 0) (sp y) := by
  obtain ⟨_, hn⟩ := limit h.range
  apply near_pi.mpr; intro i
  have h0 := (near_zero_iff.mpr (scale_tiny h.valid hd i)).mul (hn.apply i)
  simp only [zero_mul] at h0
  refine h0.congr (h.valid.valid.mono fun hs => ?_)
  rw [sp_roll, scale_d hs.weights]; rfl

lemma unroll (B : Budget) :
    AllJetAt B D⁻¹ (fun z => S.r.unroll q z - tx (x 0) 0) y := by
  have j := jet_sp (h.spatial B).val
  apply AllJetAt.pi
  intro i
  cases i using Fin.cases with
  | zero => exact ((jet_sub_id (z := y)).apply 0).mono (B.of_bound h.inv)
  | succ i =>
    have m := (jet_aff_exp_inv (t := fun z => z 0) (jet_sub_id.apply 0)
      q (B.of_bound (h.valid.speed_bound i))).mul (j.apply i)
    simp only [mul_one] at m
    refine (m.mono (B.of_bound (h.scaleInv i))).congr (.of_forall (.of_forall fun z => ?_))
    change sp (S.r.unroll q z) i - 0 = _
    rw [Wedge.sp_unroll, sub_zero]; rfl

lemma priceJet : Full B p x D (fun _ z => S.r.d q (z 0)) :=
  jet_aff_exp (z := (p, x)) (t := fun z => z.2 0) (jet_sub_id.snd.apply 0) q (B.of_bound h.valid.κ.bound)

lemma invJet : Full B p x D⁻¹ (fun _ z => (S.r.d q (z 0))⁻¹) :=
  jet_aff_exp_inv (z := (p, x)) (t := fun z => z.2 0) (jet_sub_id.snd.apply 0) q (B.of_bound h.valid.κ.bound)

/-- After zooming the operator: crude cost `D * (D⁻¹)^2` over the rolled coefficients. -/
lemma zoomJet (hl : Full B p x a (fun w => l w ∘ S.r.roll q)) :
    Full B p x (a * D⁻¹) (fun w => S.r.zLC q (l w)) := by
  let j : Hy (X → V 4 → Jet2 (V 4)) := fun _ => j2 (S.r.unroll q) ∘ S.r.roll q
  have hc := h.rolled (Full.j2 (f := fun _ z => S.r.unroll q z - tx (x 0) 0)
    (jet_const_family p (h.unroll B)))

  have hj₁ : Full B p x D⁻¹ (fun w z => (j w z).1.2) :=
    hc.fst.snd.congr (.of_forall (.of_forall fun z => by funext i; simp [j, j2, j1, grad, pd_sub_const]))
  have hj₂ : Full B p x D⁻¹ (fun w z => (j w z).2) :=
    hc.snd.congr (.of_forall (.of_forall fun z => by
      funext i j'; simp [j, j2, j1, hess]; congr 1; funext w; simp [pd_sub_const]))
  have i := pushJet (p := (p, x)) (l := fun z => l z.1 (S.r.roll q z.2)) (j := fun z => j z.1 z.2)
    hl hj₁ hj₂ (B.of_bound h.inv)

  have k := (h.priceJet (B := B) (p := p)).smul i
  refine k.mono ?_
  apply Budget.Bound.of_ev_eq
  filter_upwards [h.pos] with _ hp
  field_simp

end Reel

/-! ## But smooth operators with aligned pattern zoom much better -/

private lemma region_cone {U : Hy (Set X)} (hu : ParamRegion B U) (hp : Ev (p ∈ U)) :
    InterpCone B (fun z => Ev (z.1 ∈ U) ∧ ‖z.2 - x‖ ≺[B] 1) (p, x) 1 := by
  have hf := hu.cone _ hp
  have hg := InterpCone.halo (b := B) (y := x)
  refine ⟨⟨hf.mem, hg.mem⟩, fun r hr hp => ?_⟩
  obtain ⟨a, ha, u⟩ := hf.sub _ hr hp
  obtain ⟨b, hb, v⟩ := hg.sub _ hr hp
  refine ⟨(a, b), ?_, fun z hz => ⟨u _ ?_, v _ ?_⟩⟩
  · simp only [Prod.norm_def]; exact ha.max hb
  all_goals
    filter_upwards [hz] with _ hz
    rcases hz with h|⟨c, d, hc, hd, he, h⟩
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at h
      exact Or.inl (by first | exact h.1 | exact h.2)
    · exact Or.inr ⟨c, d, hc, hd, he, by rw [← h]; rfl⟩

private lemma Reel.shift (h : Reel S q x) {y : Hy (V 4)} (hy : ‖y - x‖ ≺ 1) :
    Reel S q y ∧ S.r.d q (y 0) ≐ S.r.d q (x 0) ∧ y 0 - x 0 ≲ 1 := by
  have hn : Near (𝓝 (0 : V 4)) (y - x) := near_nhds_iff.mpr (by simpa)
  have ht : Near (𝓝 0) (y 0 - x 0) := hn.apply 0
  have he : S.r.d q (y 0) ≐ S.r.d q (x 0) := by
    obtain ⟨_, hk⟩ := limit (show ‖S.r.κ‖ ≲ 1 from h.valid.κ.bound.abs)
    have hm := (ht.mul hk).map_nhds Real.continuous_exp.continuousAt
    simp only [zero_mul, Real.exp_zero] at hm
    have i := (show _ ≐ 1 from ⟨limited_real hm, unit_of_near hm one_ne_zero⟩).mul
      (SameOrder.refl (S.r.d q (x 0)))
    simp only [one_mul] at i
    refine (SameOrder.of_ev_eq (.of_forall ?_)).trans i
    intro
    rw [Rates.d_eq, Rates.d_eq, ← Real.exp_add]
    congr 1
    ring
  refine ⟨⟨h.valid, he.bound.trans h.price, ?_⟩, he, limited_real ht⟩
  obtain ⟨_, hs⟩ := limit h.range
  have hu := (hn.map_nhds continuous_sp.continuousAt).add hs
  exact limited (hu.congr (.of_forall (by intro; change sp y - sp x + _ = _; simp)))

structure Console (θ : Turf) (S : Hy Sector) (B : Budget) (U : Hy (Set X))
    (A : Hy (ℝ → ℝ)) (l : Hy (X → LField)) : Prop where
  turf : θ.Valid
  valid : WValid S
  rates : Ev (S.r.Valid θ.a)
  steady : Steady A
  pattern : Ev (∀ p ∈ U, ∀ t, Pattern θ.a S.r (l p) t)
  jet (p : Hy X) : Ev (p ∈ U) → ∀ y : Hy (V 4), Zone S y → Full B p y (A (y 0)) l

variable {U : Hy (Set X)} {A : Hy (ℝ → ℝ)}

abbrev leadingError (S : Sector) (q : ℝ) (l : X → LField) (p : X) :=
  S.r.zLC q (l p) - topLC S.r (l p)

lemma jetTop (hs : WValid S)
    (hj : AllJetAt B a (fun z => redLC (l z.1) z.2) (p, x 0)) :
    Full B p x a (fun p => topLC S.r (l p)) :=
  Roll.jet_leading ((Step.id.fst.prod (Step.id.snd.apply 0)).run
    (z := (p, x)) (g := fun z => redLC (l z.1) z.2) hj) (B.of_bound hs.κ.bound)

namespace Console

variable (h : Console θ S B U A l) (hp : Ev (p ∈ U))
include h hp
omit [DecidableEq ι] in
lemma red (t : Hy ℝ) : AllJetAt B (A t) (fun z => redLC (l z.1) z.2) (p, t) :=
  (Step.id.fst.prod ((Step.id.snd.prod (Step.const 0)).map (txCLE 3).toContinuousLinearMap)).run
    (g := fun z => l z.1 z.2) (h.jet p hp (tx t 0) (.inr (by simp; exact Near.const _)))

variable (hx : Reel S q x)
local notation "D" => S.r.d q (x 0)
local notation "P" => A (x 0)
local notation "E" => leadingError S q l

local notation "R" => 0.47 * θ.α
local notation "δ" => 0.44 * θ.α

include hx
lemma crude (hy : Zone S (S.r.roll q x)) :
    Full B p x (P * D⁻¹) E :=
  (hx.zoomJet (hx.rolled (h.jet _ hp _ hy))).sub
    ((jetTop h.valid (h.red hp (x 0))).mono (by simpa using (Budget.Bound.refl P).mul (B.of_bound hx.inv)))

variable [RollAPI]

/-- Taylor at a single slice. -/
lemma value (hd : D ≺ 1) :
    ‖E p x‖ ≲[B] P * D ^ R := by
  obtain ⟨_, hs⟩ := bound_one_iff.mp hx.range
  obtain ⟨_, hk⟩ := bound_one_iff.mp h.valid.κ.bound
  obtain ⟨_, hf⟩ := bound_one_iff.mp hx.price
  rename_i s k r

  obtain ⟨C, _, hc⟩ := RollAPI.zLC_leading ι ℝ θ.a (max k (max s r))
  obtain ⟨M, hM, hj⟩ := spUniform (f := l p) (a := P) (t := x 0)
    (segment ℝ 0 (sp (S.r.roll q x))) (fun y hy => jet_slice
      (h.jet _ hp (tx (x 0) y) (.inr (by simpa using (Near.const _).of_segment (hx.tiny hd) hy)))) (θ.a + 1)
  have i : C * D ^ R * M ≲[B] P * D ^ R := by
    simpa only [one_mul, mul_comm] using (((B.of_bound (Bound.const C)).mul
      (Budget.Bound.refl (D ^ R))).mul hM)
  refine (B.of_bound (Bound.of_le (.of_forall (norm_nonneg _)) ?_)).trans i
  filter_upwards [hp, h.pattern, h.rates, hk, hs, hf, hj] with _ hp he hr hk hs hf hj
  exact hc _ hr (((le_abs_self _).trans hk).trans (le_max_left ..)) _ _ _
    ((((le_abs_self _).trans hs).trans (le_max_left ..)).trans (le_max_right ..))
    ((((le_abs_self _).trans hf).trans (le_max_right ..)).trans (le_max_right ..)) (he _ hp _) _ hj

/-- Leading-order error through joint derivatives: interpolate the
crude jet bound with `value`, spending .03α. -/
lemma error (hu : ParamRegion B U) (hy : Zone S (S.r.roll q x)) :
    Full B p x (P * D ^ δ) E := by
  by_cases hn : 1 ≲ D
  · refine (h.crude hp hx hy).mono ((Budget.Bound.refl P).mul (B.of_bound ?_))
    have hs : D ≐ 1 := ⟨hx.price, hn⟩
    exact (show D⁻¹ ≐ 1 by simpa using hs.inv).bound.trans
      (by simpa using (power_same hs hx.pos (.of_forall zero_lt_one) (.const (δ))).symm.bound)
  let σ := (1 + δ) / (1 + R)
  have hr : 0 < (1 + R) := by upar at h.turf.tower
  have i := (region_cone (x := x) hu hp).all_gain (A := P * D⁻¹) («δ» := D ^ (1 + R)) (σ := σ)
    (f := fun z => E z.1 z.2)

  refine (i ?_ ?_ (hx.pos.mono fun d => Real.rpow_nonneg d.le _)
    (div_nonneg (by upar at h.turf.tower) hr.le)
    ((div_lt_one hr).mpr (by upar at h.turf.tower))).mono ?_
  · rintro z ⟨hz, hc⟩
    obtain ⟨hy, hs, ht⟩ := hx.shift hc.strict
    refine (h.value hz hy (hs.bound.trans_strict hn)).trans (B.of_bound ?_)
    refine ((h.steady.ratio _ _ ht).mul (power_same hs hy.pos hx.pos (.const (R))).bound).trans
      (.of_ev_eq ?_)
    filter_upwards [hx.pos] with _ hd
    rw [Real.rpow_add hd, Real.rpow_one, mul_assoc, inv_mul_cancel_left₀ hd.ne']
  · rintro z ⟨hz, hc⟩
    obtain ⟨hy, hs, ht⟩ := hx.shift hc.strict
    exact (h.crude hz hy (.inr (hy.tiny (hs.bound.trans_strict hn)))).mono
      (B.of_bound ((h.steady.ratio _ _ ht).mul hs.inv.bound))
  · apply Budget.Bound.of_ev_eq
    filter_upwards [hx.pos] with _ hd
    have he : (1 + R) * σ = 1 + δ := mul_div_cancel₀ _ hr.ne'
    rw [← Real.rpow_mul hd.le, he, Real.rpow_add hd, Real.rpow_one, mul_assoc,
        inv_mul_cancel_left₀ hd.ne']
end Console

/-! ## Perturbation by pure changes -/

/-- No effect on zoom. -/
structure Quiet (S : Hy Sector) (B : Budget) (U : Hy (Set X))
    (A : Hy (ℝ → ℝ)) (l : Hy (X → LField)) : Prop
    extends JointPure B U S A 2 l where
  ray : Ev (∀ p ∈ U, ∀ t, redLC (l p) t = 0)

lemma Reel.rho (h : Reel S q x) : S.ρ (sp (S.r.roll q x)) ≲ S.r.d q (x 0) := by
  obtain ⟨_, v⟩ := h.valid.exists_ref
  obtain ⟨_, hn⟩ := limit h.range
  have j := ((v.r.prodMk (hn.map_nhds continuous_sp.continuousAt)).map_nhds
    (v.valid.weights.continuousAt_rho _))
  have k := limited_real j
  have ht : S.ρ (sp x) ≲ 1 := k
  refine Bound.trans (y := S.r.d q (x 0) * S.ρ (sp x)) ?_ ?_
  · exact Bound.of_ev_eq (h.valid.valid.mono fun hs => hs.ρ_roll q x)
  simpa only [mul_one] using (Bound.refl (S.r.d q (x 0))).mul ht

local notation "D" => S.r.d q (x 0)
local notation "P" => A (x 0)
local notation "Y" => S.r.roll q x

omit [DecidableEq ι] in
/-- For a quiet perturbation the rolled coefficients themselves have weight 2,
since either below, or D comparable to angular radius. -/
lemma Quiet.feed (hu : Ev (IsOpen U)) (h : Quiet S B U A l)
    (hs : WValid S) (hp : Ev (p ∈ U)) (hz : ZoomAt S q x) :
    Full B p x (P * D ^ (2 : ℝ)) (fun w => l w ∘ S.r.roll q) := by
  have hx : Reel S q x := ⟨hs, hz.d_bound, hz.sp_bound⟩
  by_cases hn : Ev (Y ∈ S.lower)
  · exact hx.rolled (AllJetAt.zero.congr (h.lower_germ hu hs hp hn))
  · have hy := (domain_cases hz.domain).resolve_left hn
    have he : D ≐ S.ρ (sp Y) := ⟨hz.adapted.resolve_right hn, hx.rho⟩
    have i := (hs.roll_iff_pair (f := l) (p := q) hy he).mpr (h.band p hp _ hy)
    simp only [Rates.unroll_roll, Rates.roll_time] at i
    exact i.mono (B.of_bound ((Bound.refl _).mul (power_same he hx.pos (hs.rho_pos hy) (.const 2)).symm.bound))

local notation "δ" => 0.44 * θ.α

def GoodZoom (θ : Turf) (S : Hy Sector) (B : Budget) (U : Hy (Set X))
    (A : Hy (ℝ → ℝ)) (l : Hy (X → V 4 → LC ι ℝ)) : Prop :=
  (∀ p : Hy X, Ev (p ∈ U) → ∀ t : Hy ℝ,
    AllJetAt B (A t) (fun z => redLC (l z.1) z.2) (p, t)) ∧
  (∀ {p : Hy X} {q : Hy ℝ} {x : Hy (V 4)}, Ev (p ∈ U) → ZoomAt S q x →
    Full B p x (A (x 0) * S.r.d q (x 0) ^ (0.44 * θ.α)) (leadingError S q l))

lemma GoodZoom.out (h : GoodZoom θ S B U A l) (ht : θ.Valid) (hs : WValid S) :
    JointZoom B U S A δ l where
  red p t hp _ := h.1 p hp t
  error hp hz := h.2 hp hz
  slice p hp :=
    have hd : 0 < δ := by upar at ht.tower
    ⟨hs, ⟨.const _, unit_of_near (.const _) hd.ne'⟩, .of_forall hd,
      fun t _ => jet_slice (h.1 _ hp t), fun hz => jet_slice (h.2 hp hz)⟩

lemma Console.good [RollAPI] (h : Console θ S B U A l) (hu : ParamRegion B U) :
    GoodZoom θ S B U A l :=
  ⟨fun _ hp => h.red hp, fun hp hz => h.error hp ⟨h.valid, hz.d_bound, hz.sp_bound⟩ hu (.inl hz.domain)⟩

lemma Quiet.zlc (hu : Ev (IsOpen U)) (h : Quiet S B U A l)
    (hs : WValid S) (ht : θ.Valid) (hp : Ev (p ∈ U)) (hz : ZoomAt S q x) :
    Full B p x (P * D ^ δ) (fun w => S.r.zLC q (l w)) := by
  have hx : Reel S q x := ⟨hs, hz.d_bound, hz.sp_bound⟩
  refine (hx.zoomJet (h.feed hu hs hp hz)).mono (B.of_bound ?_)
  refine (Bound.of_ev_eq ?_).trans ((Bound.refl P).mul
    (power_mono hx.price hx.pos (.const 1) (.const _) (.of_forall (by intro; upar at ht.tower))))
  filter_upwards [hx.pos] with _ hp
  rw [Real.rpow_two, Real.rpow_one]
  field_simp

/-- So can pay even crude zoom costs on the perturbation. -/
lemma GoodZoom.perturb (h : GoodZoom θ S B U A l)
    (ht : θ.Valid) (hs : WValid S) (hu : Ev (IsOpen U))
    {l' : Hy (X → LField)} (hq : Quiet S B U A (l' - l)) :
    GoodZoom θ S B U A l' := by
  constructor
  · intro p hp t
    apply (h.1 _ hp t).congr
    filter_upwards [hp, hu, hq.ray] with _ hp hu he
    filter_upwards [continuousAt_fst (hu.mem_nhds hp)] with z hz using sub_eq_zero.mp (he _ hz _)
  · intro p q x hp hz
    apply ((hq.zlc hu hs ht hp hz).add (h.2 hp hz)).congr
    filter_upwards [hp, hu, hq.ray] with _ hp hu he
    filter_upwards [continuousAt_fst (hu.mem_nhds hp)] with z hz
    have et : redLC (l' z.1) (z.2 0) = redLC (l z.1) (z.2 0) := sub_eq_zero.mp (he _ hz _)

    simp only [leadingError, Pi.sub_apply, topLC, Rates.zLC]
    rw [et, ← add_sub_assoc, ← smul_add, ← LC.add_push, sub_add_cancel]

/-! ## Joint operator action and primer zoom test -/

lemma rollOp (r : Rates) (q : ℝ) (x : V 4) (l : LField) (u : V 4 → ι → ℝ)
    (hu : ContDiffAt ℝ 2 (u ∘ r.roll q) x) :
    applyLC l u (r.roll q x) =
      (r.d q (x 0))⁻¹ • applyLC (r.zLC q l) (u ∘ r.roll q) x := by
  unfold applyLC
  rw [Rates.zLC, LC.smul_resid, inv_smul_smul₀ (r.d_pos q _).ne', LC.resid_push]
  have he := j2_comp (x := r.roll q x) (u := u ∘ r.roll q) (by simpa)
    (r.contDiff_unroll q).contDiffAt
  simp only [Function.comp_def, Rates.unroll_roll, Rates.roll_unroll] at he
  rw [he]; rfl

namespace GoodZoom

variable (h : GoodZoom θ S B U A l) (ht : θ.Valid) (hs : WValid S)
    (hp : Ev (p ∈ U))
include h ht hs hp
lemma total (hz : ZoomAt S q x) :
    Full B p x P (fun w => S.r.zLC q (l w)) := by
  have i := h.2 hp hz
  have j := jetTop hs (x := x) (h.1 p hp _)
  refine ((i.mono ?_).add j).congr (.of_forall (.of_forall fun z => (sub_add_cancel ..).symm))
  apply B.of_bound
  simpa using (Bound.refl P).mul (power_one hz.d_bound ((ev_d_pos ..).mono fun x => x.le)
    (Bound.const (δ)) (.of_forall (by intro; upar at ht.tower)))

variable {u : Hy (X → V 4 → ι → ℝ)}

lemma rolled (hz : ZoomAt S q x) (hu : Full B p x a (fun w => u w ∘ S.r.roll q)) :
    Full B p x (D⁻¹ * (P * a)) (fun w => applyLC (l w) (u w) ∘ S.r.roll q) := by
  have hx : Reel S q x := ⟨hs, hz.d_bound, hz.sp_bound⟩
  refine (hx.invJet.smul (((h.total ht hs hp hz).map (LC.residL ..)).clm_apply hu.j2)).congr ?_
  filter_upwards [hu.cost.local_cd 2] with _ hc
  exact hc.mono fun z hz => rollOp _ _ _ _ _ (by simpa using hz)

omit hp in
/-- Map pure fields: lose just one weight (at each point roll at its scale). -/
lemma op {A' : Hy (ℝ → ℝ)} {b : Hy ℝ} (hu : JointPure B U S A' b u) :
    JointPure B U S (A * A') (b - 1) (fun w => applyLC (l w) (u w)) where
  band p hp y hy := by
    obtain ⟨q, hq⟩ := hs.exists_roll hy
    have he := SameOrder.of_ev_eq hq
    refine (hs.roll_iff_pair hy he (f := fun w => applyLC (l w) (u w))).mp ?_
    refine (h.rolled ht hs hp (hs.zoomAt_unroll hy he)
      ((hs.roll_iff_pair hy he (f := u)).mpr (hu.band _ hp _ hy))).mono ?_
    apply Budget.Bound.of_ev_eq
    filter_upwards [hq, hs.rho_pos hy] with _ he hp
    rw [Rates.unroll_time, he, Real.rpow_sub hp, Real.rpow_one, Pi.mul_apply]
    ring
  lower := by
    filter_upwards [hu.lower, hs.valid] with _ hu hs p hp y hy
    rw [applyLC, j2_congr ((hu _ hp).eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hy)), Stab.Laser.j2_zero]
    exact (LC.residL _ _ (l p y)).map_zero
end GoodZoom

variable {c : Hy Capsule} {g v : Hy (X → Packet θ)} {loss : Hy ℝ}

section
namespace LiveSet

variable [Engine] [LocatorAPI] [AlignAPI] (h : LiveSet B U c g)
include h

lemma slices (hp : Ev (p ∈ U)) : Ev (∀ t, (g p).i.AlignedSlice t) :=
  (h.motion hp).mono (fun hm _ => AlignAPI.aligned h.valid (hm.lamp h.valid) trivial)

lemma unit [TransportAPI] (hp : Ev (p ∈ U)) (t : Hy ℝ) : indC (alc g p) t ≐ 1 := by
  obtain ⟨w, hw, hn⟩ := h.cast.fine _ hp t
  have hi := (Near.const (-2 : ℝ)).mul (hn.map_nhds (TransportAPI.smooth h.valid hw).cd_mixed.continuousAt)
  have hu : Near _ (indC (alc g p) t) := hi.congr ((h.slices hp).mono fun hs =>
    congrArg _ (hs t).mixed.symm)
  exact ⟨limited_real hu, unit_of_near hu (mul_ne_zero (by norm_num)
    (TransportAPI.facts h.valid hw).mixed.ne)⟩

variable [Reduced.ReducedAPI]

/-- Aligned operator at the stem: pattern from slot laws. -/
lemma console : Console θ c.S B U 1 (alc g) := by
  refine ⟨h.valid, h.sector, h.bright.ev.mono (fun e => e.valid), Steady.one, ?_, ?_⟩
  · refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    filter_upwards [h.slices hp, h.rates, hp] with _ hs hr hp t
    rw [← hr _ hp]
    exact (hs _).pattern
  · exact fun p hp z hz => (h.gauge (full B p z) hp hz).alc_cost.jet_full

lemma consoleD (hv : LivePart B U c A loss g v) (hr : Fixed U v) :
    Console θ c.S B U A (dalc g v) := by
  refine ⟨h.valid, h.sector, h.bright.ev.mono (fun e => e.valid), hv.steady, ?_, ?_⟩
  · refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    filter_upwards [h.motion hp, dmotion hp hv, h.rates, hp, hr] with _ hm hd hr hp he t
    rw [← hr _ hp]
    exact (AlignAPI.daligned h.valid (hm.lamp h.valid)
      (hd.dlamp hm.toBase h.valid) trivial).pattern (he _ hp)
  · exact fun p hp z hz => ((h.gauge (full B p z) hp hz).dalc_cost
      (h.tilt _ hp hz hv.toScroll)).jet_full

lemma good [RollAPI] : GoodZoom θ c.S B U 1 (alc g) := h.console.good h.region

lemma goodD [RollAPI] (hv : LivePart B U c A loss g v) (hr : Fixed U v) :
    GoodZoom θ c.S B U A (dalc g v) := (h.consoleD hv hr).good h.region

end LiveSet
end

/-- Indicial transport assumptions. -/
structure Growth (S : Hy Sector) (m : Hy ℝ) (f : Hy LField) : Prop where
  unit (t : Hy ℝ) : indC f t ≐ 1
  rate (s t : Hy ℝ) : Ev (s ≤ t) → ‖Micro.ampAlong (indR S.r f) s t‖ ≲ Real.exp (m * S.r.κ * (t - s))

variable {f : Hy (V 4 → LC ι ℝ)} {m b : Hy ℝ}
lemma Growth.congr (h : Growth S m f) {f' : Hy LField}
    (he : Ev (redLC f' = redLC f)) : Growth S m f' where
  unit t := (SameOrder.of_ev_eq (show Ev (indC f' t = indC f t) from
    he.mono fun e => by simp only [indC, e])).trans (h.unit t)
  rate s t hst := by
    refine (Bound.of_ev_eq ?_).trans (h.rate _ _ hst)
    filter_upwards [he] with _ he
    rw [show indR S.r f' = indR S.r f from funext fun _ => by simp only [indR, he]]

/-- Envelope cost r for looking back; gap at any larger rate than m+r. -/
lemma Growth.gap [ZoomAPI] (h : Growth S m f) (hz : Zoom B S 1 δ f)
    (ht : Ev (S.time = univ)) (ha : Steady A) (hb : b ≲ 1)
    {r : ℝ} (hp : ∀ s t : Hy ℝ, Ev (s ≤ t) → A s ≲ A t * Real.exp (r * S.r.κ * (t - s)))
    {e : ℝ} (he : 0 < e) (hle : Ev (m + r + e ≤ b)) :
    InverseGap B S δ f A b := by
  refine hz.gap (ht.mono fun ht => ht.symm ▸ isLowerSet_univ) hb
    (fun t _ => B.of_bound (h.unit t).symm.bound)
    (ha.cont.mono fun hc => hc.continuousOn) (ha.pos.mono fun h t _ => h t) ?_ ?_

  · exact fun s t _ _ h => B.of_bound (ha.ratio s t (bound_one_iff.mpr ⟨1, h⟩))
  obtain ⟨S₀, v⟩ := hz.valid.exists_ref
  have hk : Near (𝓝 S₀.r.κ) S.r.κ := v.r.fst
  let k := S₀.r.κ / 2
  refine ⟨e * k, mul_pos he (half_pos v.valid.κ), fun s t _ hst => B.of_bound ?_⟩
  refine ((h.rate _ _ hst).mul (hp _ _ hst)).trans (.of_abs_le ?_)
  filter_upwards [hst, hz.valid.valid, hle, hk.ev (le_mem_nhds (half_lt_self v.valid.κ))]
    with _ hst hs hle hk
  rw [mul_comm (A t), ← mul_assoc, ← Real.exp_add, abs_mul, abs_mul,
    Real.abs_exp, Real.abs_exp, ← add_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hst)
  exact le_sub_iff_add_le.mpr (calc
    _ ≤ m * S.r.κ + r * S.r.κ + e * S.r.κ := by gcongr
    _ ≤ b * S.r.κ := by rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right hle hs.κ.le)

variable [Engine]

/-- Slot near a damped template. -/
def Anchored (i : Hy (Input θ)) : Prop :=
  ∃ (j : Input θ), j.Motion univ ∧ (∃ p : ℝ, 0 < p ∧ j.Periodic p ∧ j.Damped p) ∧ Like univ i j

variable [LocatorAPI] [TransportAPI] [LiftAPI]
lemma Anchored.cool {i : Hy (Input θ)} (h : Anchored i)
    (ht : θ.Valid) (hm : Ev (i.Motion univ)) :
    ∃ C : ℝ, Ev (i.Cool C) := by
  obtain ⟨j, hj, ⟨_, hp, hr, hd⟩, hl⟩ := h
  have hc : Continuous j.q := continuous_iff_continuousAt.mpr fun t => (hj.qclass t trivial).continuousAt
  obtain ⟨C, r, hr, h⟩ := TransportAPI.split_near ht (hj.lamp ht) hp hr hd
    (LiftAPI.lift ht Ground.Span.univ hj) hc
  have he : Ev (∀ t, dist (i.lens (focus θ) t) (j.lens (focus θ) t) < r) := by
    apply ev_forall.mpr; intro t
    have hs := (hl t (.of_forall trivial)).strict (.of_forall one_ne_zero)
    simpa [dist_eq_norm] using hs.lt_mul hr
  exact ⟨C, (hm.and he).mono fun ⟨hm, he⟩ => (h _ (hm.lamp ht) (LiftAPI.lift ht Ground.Span.univ hm) he).toCool⟩

namespace LiveSet

variable (h : LiveSet B U c g) (hp : Ev (p ∈ U)) (ha : Anchored (g p).i)
include h hp ha

lemma growth [AlignAPI] : Growth c.S c.lead (alc g p) where
  unit := h.unit hp
  rate s t hst := by
    obtain ⟨C, hc⟩ := ha.cool h.valid (h.motion hp)
    refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
      (show C * _ ≲ _ by simpa only [one_mul] using
        (Bound.const C).mul (Bound.refl (Real.exp (c.lead * c.S.r.κ * (t - s)))))
    filter_upwards [hc, h.rates, hp, h.bright.ev, hst] with _ hc hr hp hb hst
    rw [mul_comm c.lead, hb.valid.κ_mul_m', ← hr _ hp]
    exact hc.redR_bound s t hst

lemma growthCW (hu : ∀ t : Hy ℝ, indC ((g p).i.al (g p).i.cw) t ≐ 1) :
    Growth c.S (-1) ((g p).i.al (g p).i.cw) where
  unit := hu
  rate s t hst := by
    obtain ⟨C, hc⟩ := ha.cool h.valid (h.motion hp)
    refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
      ((show C * _ ≲ _ by simpa only [one_mul] using
        (Bound.const C).mul (Bound.refl (Real.exp (-10 * (t - s))))).trans (.of_le
          (.of_forall (Real.exp_pos _).le) ?_))
    · filter_upwards [hc, h.rates, hp, hst] with _ hc hr hp hst
      rw [← hr _ hp]
      exact hc.cw_bound _ _ hst

    · filter_upwards [h.bright.ev, hst] with _ hb hst
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hst)
      have hi : c.S.r.κ ≤ 1 := by
        rw [← one_le_inv₀ hb.valid.κ_pos]
        upar at h.valid.tower [hb.κ_bounds_inv]
      upar at h.valid.tower [hi]

end LiveSet

end Stagecraft

/-!
# Blending pure signals into the booth

Tinting a booth modifies the wave by a pure signal in aligned coordinates,
at `bass` weight. This costs very little at the LC level (unless one goes
out of bounds away from the red curve), even with tangent. Thus even with
playback and an arbitrary pure tail added to a smooth booth, the operator
zoom is well-controlled. `LiveSet.triangle`: surplus wave residual ≈ LC
applied to the tail (at smooth booth), to treble weight, assuming only a
crude bound away from the tiny band. Likewise variation. Also the simpler
player equation and its linearization, even with independent tint.

We conclude with the capsule forward estimates.
-/

namespace Stagecraft

open Capsule Capsule.Packet Shell

local notation "FF" => V 4 → Ten ℝ
variable {θ : Turf} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Ledger

/-! ## Stability under tint -/

section
variable {g v : Packet θ} {u w : FF} {x : V 4} (hu : u =ᶠ[𝓝 (g.chart x)] g.stem)
include hu

lemma residue_same : g.resid u x = g.F₀ x := by
  change Reduced.form.resid (_, j2 u _) = Reduced.form.resid (_, j2 g.stem _)
  rw [j2_congr hu]

lemma alc_same : (g.inputWith u).alc x = g.i.alc x := by
  unfold Input.alc Input.al Input.lc
  rw [Packet.inputWith_u]
  change (Reduced.form.lin (_, j2 u (g.chart x))).push _ = _
  rw [j2_congr hu]
  rfl

variable (hw : w =ᶠ[𝓝 (g.chart x)] v.stem)
include hw

lemma force_same : g.draw u w (g.chart x) = g.draw g.stem v.stem (g.chart x) := by
  rw [draw, draw, j2_congr hu, j2_congr hw]

lemma dresidue_same : g.dresid v u w x = g.dF₀ v x := by
  have he : g.raw u =ᶠ[𝓝 (g.chart x)] g.raw g.stem := by
    filter_upwards [hu.eventuallyEq_nhds] with z hz
    rw [raw, raw, j2_congr hz]
  rw [dresid, dF₀, dresid, force_same hu hw, he.fderiv_eq]

lemma dalc_same : (g.inputWith u).dalc (v.inputWith w) x = g.i.dalc v.i x := by
  unfold Input.dalc
  apply EventuallyEq.deriv_eq
  have hc : Tendsto (fun t => (g.vary v t).chart x) (𝓝 0) (𝓝 (g.chart x)) := by
    simpa only [vary_zero] using (g.dchart v x).continuousAt.tendsto
  filter_upwards [hc.eventually hu.eventuallyEq_nhds,
    hc.eventually hw.eventuallyEq_nhds] with t hu hw
  let y := (g.vary v t).chart x
  have he : (g.inputWith u + t • v.inputWith w).u.uncurry =ᶠ[𝓝 y] (g.vary v t).stem := by
    change ((g.inputWith u).u.uncurry + t • (v.inputWith w).u.uncurry) =ᶠ[𝓝 y] (g.stem + t • v.stem)
    rw [inputWith_u, inputWith_u]
    exact hu.add (hw.const_smul t)
  change (Reduced.form.lin (_, j2 (g.inputWith u + t • v.inputWith w).u.uncurry y)).push _ = _
  rw [j2_congr he]
  rfl

end

variable {c : Hy Capsule} {B : Budget} {U : Hy (Set X)} {A : Hy (ℝ → ℝ)}
  {g v : Hy (X → Packet θ)} {u w : Hy (X → FF)}

/-- Eulerian signal with excess over the given stem pure (aligned). -/
def Tinted (B : Budget) (U : Hy (Set X)) (c : Hy Capsule)
    (A : Hy (ℝ → ℝ)) (g v : Hy (X → Packet θ)) (w : Hy (X → FF)) : Prop :=
  JointPure B U c.S A (bass θ) (along g (w - stem v))

abbrev Tint (B : Budget) (U : Hy (Set X)) (c : Hy Capsule)
    (g : Hy (X → Packet θ)) (u : Hy (X → FF)) := Tinted B U c 1 g g u

def SafeTint (B : Budget) (U : Hy (Set X)) (c : Hy Capsule)
    (g : Hy (X → Packet θ)) (u : Hy (X → FF)) : Prop :=
  ∀ d : Beat B U c, SafeValue (u d.p (d.r.seat g))

lemma Tinted.cost (h : Tinted B U c A g v w) (d : Beat B U c) :
    d.r.Fare g (A d.hour) (bass θ) (w - stem v) := d.cost h

lemma Booth.tint_mute (h : Booth U c g) (hw : Tinted B U c A g v w) :
    Ev (∀ p ∈ U, ∀ x ∈ c.S.lower, w p =ᶠ[𝓝 ((g p).chart x)] (v p).stem) := by
  filter_upwards [h.door, JointPure.lower hw] with _ hd he p hp x hx
  exact (hd _ hp).through hx (fun _ hx => sub_eq_zero.mp (he _ hp hx))

lemma Ledger.Cost.loose {r : Ledger X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → V 4 → E)} {a : Hy ℝ} {b b' : Hy ℝ}
    (hf : r.Cost a b f) (hn : ¬r.d ≺[r.B] 1) (hb : b ≲ 1) (hb' : b' ≲ 1) :
    r.Cost a b' f := by
  have hd : r.d ≐[r.B] 1 := ⟨.of_le (r.pos.mono fun h => h.le) r.le, not_not.mp hn⟩
  have e {b : Hy ℝ} (hb : b ≲ 1) : r.d ^ b ≐[r.B] 1 := by
    simpa using rpow_same_budget hd r.pos (.of_forall zero_lt_one) hb
  exact AllJetAt.mono hf (.mul .rfl ((e hb).trans (e hb').symm).1)

lemma Ledger.Cost.far {r : Ledger X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → V 4 → E)} {a : Hy ℝ} {b b' : ℝ}
    (hf : r.Cost a b f) (hn : ¬r.d ≺[r.B] 1) :
    r.Cost a b' f := hf.loose hn (.const _) (.const _)

namespace Booth

variable (h : Booth U c g)
include h
section
variable (hu : Tint B U c g u) (d : Beat B U c)
include hu

lemma tint_state : d.r.Cost 1 (bass θ - 2) (state (patch g u) - state g) := by
  simpa only [addTo, add_sub_cancel] using (h.gauge _ d.hp d.zone).inc (hu.cost d)

/-- Limiting state unchanged on tiny beats. -/
lemma tint_live {z : State} (hg : d.r.Live z g) : d.r.Live z (patch g u) := by
  simpa only [addTo, add_sub_cancel] using hg.addTo_live (hu.cost d) (by upar [h.turf])

lemma tint_gauge (hs : SafeValue (u d.p (d.r.seat g))) : d.r.Gauge (patch g u) := by
  have hg := h.gauge d.r d.hp d.zone
  have hc := hg.cost.absorb ((h.tint_state hu d).level (by upar [h.turf]))
  simp only [state, patch_eq] at hc
  exact hg.patchGauge hc ⟨hg.safe.param, hs, hc.val0⟩

end

lemma tint_tilt (hv : Scroll B U A v) (hw : Tinted B U c A g v w)
    (u : Hy (X → FF)) (d : Beat B U c) : d.r.GaugeD (A d.hour) (patch g u) (patch v w) := by
  simpa only [addTo, add_sub_cancel] using! (h.tilt _ d.hp d.zone hv).addTo_gauge
    (h.perch _ d.hp d.zone) (hw.cost d) (by upar [h.turf]) (u - stem g)

variable (hu : Tint B U c g u) (hs : SafeTint B U c g u)
include hu hs
variable [Reduced.ReducedAPI]

/-- Perturbation cost in aligned operator coefficients: tiny scales via `Live`
(no safety assumption needed there), far via `Gauge`. -/
lemma tint_alc :
    JointPure B U c.S 1 (bass θ - 2) (alc (patch g u) - alc g) where
  band := Beat.band h.sector fun d => by
    by_cases hd : d.Tiny
    · obtain ⟨_, hg⟩ := h.live d.r d.hp d.zone hd
      simpa only [addTo, add_sub_cancel] using! hg.alc_inc (hu := hu.cost d) (by upar [h.turf])
    · exact ((h.tint_gauge hu d (hs d)).alc_cost.sub
        (h.gauge _ d.hp d.zone).alc_cost).far hd
  lower := by
    filter_upwards [h.tint_mute hu] with _ hm p hp x hx
    exact sub_eq_zero.mpr (alc_same (hm p hp x hx))

lemma tint_dalc (hv : Scroll B U A v) (hw : Tinted B U c A g v w) :
    JointPure B U c.S A (bass θ - 2 - 1) (dalc (patch g u) (patch v w) - dalc g v) where
  band := Beat.band h.sector fun d => by
    have ht := h.tilt d.r d.hp d.zone hv
    by_cases hd : d.Tiny
    · obtain ⟨_, hg⟩ := h.live d.r d.hp d.zone hd
      simpa only [addTo, add_sub_cancel] using!
        hg.dalc_inc (by upar [h.turf]) (hu.cost d) ht (hw.cost d)
    · exact (((h.tint_gauge hu d (hs d)).dalc_cost (h.tint_tilt hv hw u d)).sub
        ((h.gauge _ d.hp d.zone).dalc_cost ht)).far hd
  lower := by
    filter_upwards [h.tint_mute hu, h.tint_mute hw] with _ hm hn p hp x hx
    exact sub_eq_zero.mpr (dalc_same (hm p hp x hx) (hn p hp x hx))
end Booth

section

lemma noRay {S : Sector} (hs : S.Valid) {x} (hx : x ∈ S.domain) : sp x ≠ 0 := by
  intro he
  have hit := hs.v_lt hx.2
  rw [he] at hit
  simp [Sector.ρ] at hit

variable {l l' : Hy (X → V 4 → LC SymIx ℝ)} {b : Hy ℝ}

/-- Free choice of ray values; keep those of original. -/
lemma rayQuiet (hs : WValid c.S) (hu : Ev (IsOpen U))
    (hi : JointPure B U c.S A b (l' - l)) (hb : Ev (2 ≤ b)) :
    Quiet c.S B U A ((fun p => withRay (l' p) (l p)) - l) := by
  refine ⟨(hi.mono_b hs hb).congr hu hs ?_, ?_⟩
  · filter_upwards [hs.valid] with _ hs p _ x hx
    simp [withRay, noRay hs hx]
  · exact .of_forall (fun p _ t => by simp [redLC, withRay])

lemma opChange {A' : Hy (ℝ → ℝ)} {b' : Hy ℝ} {f : Hy (X → FF)}
    (hs : WValid c.S) (hi : JointPure B U c.S A b (l' - l))
    (hf : JointPure B U c.S A' b' f) :
    JointPure B U c.S (A * A') (b + (b' - 2))
      ((fun p => applyLC (l' p) (f p)) - (fun p => applyLC (l p) (f p))) where
  band := Beat.band hs fun d => by
    refine (((d.cost hi).map (LC.residL ..)).clm_apply (d.cost hf).j2).congr ?_
    exact .of_forall (.of_forall fun z => by simp; rfl)
  lower := by
    filter_upwards [hi.lower] with _ hi p hp x hx
    have : l' p x = l p x := sub_eq_zero.mp (hi _ hp hx)
    simp [applyLC, this]

end

/-! ## Playback and tail as tints -/

variable [Engine] {l : Hy ℝ}
section
variable (c : Capsule) (g v : X → Packet θ) (h k : X → FF)

abbrev pulled := along g (sound c g)

/-- Full fields. k varies the *aligned* tail; `knot` subtracts chart motion. -/
abbrev played := form g (sound c g) h
abbrev dplayed := dform g v (echo c g v) (knot g v h k)

/-- Residual increment and variation following chart. -/
abbrev surplus := delta g (sound c g) h
abbrev drift := tangent g v (sound c g) (echo c g v) h k
end

omit [Engine] in
lemma Booth.pureUndo (h : Booth U c g) {b : Hy ℝ} {f : Hy (X → FF)}
    (hf : JointPure B U c.S A b f) :
    JointPure B U c.S A b (along g (undo g f)) := by
  refine hf.congr h.openU h.sector ?_
  filter_upwards [h.door] with _ hd p hp x _
  exact congrArg _ (unchart_chart ((hd _ hp).2.1 _))

variable [EmitAPI] [FlashAPI] [TransportAPI]

namespace Program

variable (h : Program B U c g) {f k : Hy (X → FF)}
include h

lemma tint (hf : JointPure B U c.S 1 (bass θ) f) :
    Tint B U c g (played c g f) := by
  unfold Tint Tinted played form
  simp only [add_assoc, add_sub_cancel_left]
  exact h.sound_bass.add (h.pureUndo hf)

lemma tintForm (hv : Part B U c A l v)
    (hk : JointPure B U c.S A (bass θ) k) :
    Tinted B U c A g v (dform g v (echo c g v) k) := by
  unfold Tinted dform
  simp only [add_assoc, add_sub_cancel_left]
  exact (h.echo_bass hv).add (h.pureUndo hk)

lemma tintD (hv : Part B U c A l v) (hf : JointPure B U c.S 1 (bass θ + 1) f)
    (hk : JointPure B U c.S A (bass θ) k) :
    Tinted B U c A g v (dplayed c g v f k) :=
  h.tintForm hv (hk.sub (by simpa only [add_sub_cancel_right] using h.pureWalk hv.toScroll hf))

end Program

namespace LiveSet

variable (h : LiveSet B U c g) {f k : Hy (X → FF)} {b : Hy ℝ}

section
omit [EmitAPI] [FlashAPI] [TransportAPI]
variable [Reduced.ReducedAPI] [AlignAPI] [LocatorAPI] [RollAPI]
include h

lemma opPure (hf : JointPure B U c.S A b f) :
    JointPure B U c.S A (b - 1) (op g f) := by
  simpa only [one_mul] using! h.good.op h.valid h.sector hf

lemma dopPure (hv : LivePart B U c A l g v) (hr : Fixed U v)
    (hf : JointPure B U c.S 1 b f) :
    JointPure B U c.S A (b - 1) (dop g v f) := by
  simpa only [mul_one] using! (h.goodD hv hr).op h.valid h.sector hf

end

variable [Reduced.ReducedAPI] [PrismAPI] [JointInterpAPI]
include h

variable [AlignAPI] [LocatorAPI] [RollAPI]

/-- Cancellation in aligned coordinates. -/
lemma player : JointPure B U c.S 1 (treble θ) (op g (pulled c g)) where
  lower := (h.opPure h.sound_bass).lower
  band := Beat.band h.sector fun d => by
    refine (d.cost h.cancel).congr ?_
    have hg := h.perch _ d.hp d.zone
    work_here [hg.cd 2, hg.ok, hg.euler_cd (d.cost h.sound_bass) 2] with z hc ho hs
    exact Packet.align hc (ho _) hs

lemma playerD (hv : LivePart B U c A l g v) (hr : Fixed U v) :
    JointPure B U c.S A (treble θ - 1)
      (op g (track c g v) + dop g v (pulled c g)) := by
  have hi := (h.opPure ((h.track_pure hv.toPart).mono_b h.sector
    (b' := bass θ) (by upar [h.turf, hv.bound]))).add (h.dopPure hv hr h.sound_bass)
  refine ⟨Beat.band h.sector fun d => ?_, hi.lower⟩
  by_cases hd : d.Tiny
  · refine ((h.trialD hv d hd).player).congr ?_
    filter_upwards [h.track_eq v, h.openU, d.hp] with _ he hu hp
    filter_upwards [continuousAt_fst (hu.mem_nhds hp)] with z hz
    simp only [Pi.add_apply, op, he _ hz]
  · exact (d.cost hi).far hd

/-- Cancellation of playback still holds on tinting the operator background independently. -/
lemma player_tint (hu : Tint B U c g u) (hs : SafeTint B U c g u) :
    JointPure B U c.S 1 (treble θ) (op (patch g u) (pulled c g)) := by
  have i := (opChange h.sector (h.tint_alc hu hs) h.sound_bass).mono_b h.sector
    (b' := treble θ) (by upar [h.turf])
  simp only [mul_one] at i
  simpa only [op, pulled, sub_add_cancel] using! i.add h.player

lemma playerD_tint (hv : LivePart B U c A l g v) (hr : Fixed U v)
    (hu : Tint B U c g u) (hs : SafeTint B U c g u) (hw : Tinted B U c A g v w) :
    JointPure B U c.S A (treble θ - 1)
      (op (patch g u) (track c g v) + dop (patch g u) (patch v w) (pulled c g)) := by
  have i := (opChange h.sector (h.tint_alc hu hs) (h.track_pure hv.toPart)).mono_b h.sector
    (b' := treble θ - 1) (by upar [h.turf, hv.bound])
  have j := (opChange h.sector (h.tint_dalc hu hs hv.toScroll hw) h.sound_bass).mono_b h.sector
    (b' := treble θ - 1) (by upar [h.turf])
  simp only [one_mul] at i
  simp only [mul_one] at j
  simpa only [sub_add_sub_comm, op, dop, pulled, sub_add_cancel] using! (i.add j).add (h.playerD hv hr)
end LiveSet

/-! ## Main triangle estimates -/

abbrev source (c : Capsule) (g : X → Packet θ) (f : X → FF) := residual g (played c g f)
abbrev response (c : Capsule) (g v : X → Packet θ) (f k : X → FF) :=
  dresidual g v (played c g f) (dplayed c g v f k)

section
omit [Engine] [EmitAPI] [FlashAPI] [TransportAPI]
/-- Very weak background condition: away from the tiny halo
no loss of smoothness. -/
def Calm (B : Budget) (U : Hy (Set X)) (c : Hy Capsule) (A : Hy (ℝ → ℝ)) (f : Hy (X → FF)) : Prop :=
  ∀ d : Beat B U c, ¬ d.Tiny → d.r.Cost (A d.hour) 0 f

variable [Reduced.ReducedAPI]

namespace Booth

variable (h : Booth U c g)
include h
lemma floor_res (B : Budget) :
    JointDomain B U c.S.domain 1 (residual g (stem g)) :=
  fun p hp x hx => (h.gauge (full B p x) hp (.inl hx)).res_cost.jet_full

lemma floor_dres (hv : Scroll B U A v) :
    JointDomain B U c.S.domain A (dresidual g v (stem g) (stem v)) :=
  fun p hp x hx => ((h.gauge (full B p x) hp (.inl hx)).dres_cost
    (h.tilt _ hp (.inl hx) hv)).jet_full

lemma calm (hu : Tint B U c g u) (hs : SafeTint B U c g u) :
    Calm B U c 1 (residual g u) := by
  intro d _
  have i := (h.tint_gauge hu d (hs d)).res_cost
  simp only [patch_eq] at i
  exact i

lemma calmD (hu : Tint B U c g u) (hs : SafeTint B U c g u)
    (hv : Scroll B U A v) (hw : Tinted B U c A g v w) :
    Calm B U c A (dresidual g v u w) := by
  intro d hd
  have i := (h.tint_gauge hu d (hs d)).dres_cost (h.tint_tilt hv hw u d)
  simp only [patch_eq] at i
  exact i.far hd
end Booth
end

namespace LiveSet

variable [Reduced.ReducedAPI] [AlignAPI] [LocatorAPI] [RollAPI] [PrismAPI] [JointInterpAPI]
variable (h : LiveSet B U c g) {f k : Hy (X → FF)}
include h

/-- Subtract aligned L at stem applied to aligned tail: high weight.
See `Triangle` (`Trial.defect`) for Taylor estimate on tiny scales. -/
lemma triangle (hf : JointPure B U c.S 1 (bass θ) f) (hc : Calm B U c 1 (source c g f)) :
    JointPure B U c.S 1 (treble θ) (surplus c g f - op g f) where
  band := Beat.band h.sector fun d => by
    by_cases hd : d.Tiny
    · exact (h.trial d hd).defect (d.cost hf)
    · exact (((hc _ hd).sub (h.gauge _ d.hp d.zone).res_cost).far hd).sub ((d.cost (h.opPure hf)).far hd)
  lower := by
    filter_upwards [h.tint_mute (h.tint hf), (h.opPure hf).lower] with _ hm he p hp x hx
    exact sub_eq_zero.mpr ((sub_eq_zero.mpr (residue_same (hm _ hp _ hx))).trans (he _ hp hx).symm)

lemma high (hf : JointPure B U c.S 1 (θ.prominence + 4) f)
    (hc : Calm B U c 1 (source c g f)) :
    JointPure B U c.S 1 (θ.prominence + 3) (surplus c g f) := by
  have hi := h.triangle (hf.mono_b h.sector (by upar [h.turf])) hc
  simpa only [sub_add_cancel] using!
    (hi.mono_b h.sector (b' := θ.prominence + 3) (by upar [h.turf])).add
      ((h.opPure hf).mono_b h.sector (by upar))

variable (hv : LivePart B U c A l g v) (hr : Fixed U v)
include hv hr

lemma triangleD (hf : JointPure B U c.S 1 (bass θ + 1) f) (hk : JointPure B U c.S A (bass θ) k)
    (hc : Calm B U c A (response c g v f k)) :
    JointPure B U c.S A (treble θ - 1) (drift c g v f k - (op g k + dop g v f)) := by
  have hf' := hf.mono_b h.sector (b' := bass θ) (by upar)
  have hop := (h.opPure hk).add (h.dopPure hv hr hf')
  refine ⟨Beat.band h.sector (fun d => ?_), ?_⟩
  · by_cases hd : d.Tiny
    · exact (h.trialD hv d hd).triangle (d.cost hf) (d.cost hk)
    · have i := (h.gauge d.r d.hp d.zone).dres_cost (h.tilt _ d.hp d.zone hv.toScroll)
      exact (((hc _ hd).far hd).sub (i.far hd)).sub ((d.cost hop).far hd)
  · filter_upwards [h.tint_mute (h.tint hf'), h.tint_mute (h.tintD hv.toPart hf hk), hop.lower]
      with _ hu hw he p hp x hx
    exact sub_eq_zero.mpr ((sub_eq_zero.mpr (dresidue_same (hu _ hp _ hx)
      (hw _ hp _ hx))).trans (he _ hp hx).symm)

lemma highD (hf : JointPure B U c.S 1 (θ.prominence + 4) f) (hk : JointPure B U c.S A θ.prominence k)
    (hc : Calm B U c A (response c g v f k)) :
    JointPure B U c.S A (θ.prominence - 1) (drift c g v f k) := by
  have hi := h.triangleD hv hr (hf.mono_b h.sector (by upar [h.turf]))
    (hk.mono_b h.sector (by upar [h.turf])) hc
  simpa only [sub_add_cancel] using
    (hi.mono_b h.sector (b' := θ.prominence - 1) (by upar [h.turf])).add
      ((h.opPure hk).add ((h.dopPure hv hr hf).mono_b h.sector (by upar)))

end LiveSet

end Stagecraft

/-! ## Capsule forward estimates -/

namespace Capsule

open Stagecraft Stagecraft.Ledger Shell

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : Turf} [Engine]
  {c : Capsule} {B : Budget} {U : Hy (Set X)} {A : Hy (ℝ → ℝ)} {g v : Hy (X → Packet θ)}

/-- Can assume parameter region nonempty, else vacuous. -/
def On (U : Hy (Set X)) := ∃ p : Hy X, Ev (p ∈ U)

lemma Ready.live (h : c.Ready B U g) (ho : On U) : LiveSet B U c g := by
  obtain ⟨_, hp⟩ := ho
  have he : 0 < c.cut ∧ Bright θ c.S.r := by
    apply ev_const.mp
    filter_upwards [h.well, hp, h.rates] with _ hw hp hr
    rw [← hr _ hp]; exact ⟨(hw _ hp).pos, (hw _ hp).bright⟩
  exact {
    h with
    openU := h.region.open_
    sector := h.sector.wvalid
    period := ⟨_, h.period, .of_forall rfl⟩
    cut := ⟨_, he.1, .of_forall rfl⟩
    time := .of_forall h.time
    bright := ⟨_, .const _, he.2⟩
    stem_j := h.stem
    fund := prepaid h.tapes
    central := h.central.mono fun hc p hp x hx => (hc _ hp _ hx).trans_lt (by norm_num)
    safe := by
      obtain ⟨_, hc, hg, h⟩ := h.safe
      intro p hp x hx
      obtain ⟨z, hz, hn⟩ := hc.exists_near ((hp.and (hx.and h)).mono fun ⟨hp, hx, h⟩ => h _ hp _ hx)
      exact ⟨z, hn, hg _ hz⟩
    frame := by
      obtain ⟨_, hc, hg, h⟩ := h.frames
      intro p hp t
      obtain ⟨z, hz, hn⟩ := hc.exists_near ((hp.and h).mono fun ⟨hp, h⟩ => h _ hp t)
      exact ⟨z, hn, (hg _ hz).1⟩
  }

lemma Ready.part (h : c.Ready B U g) (hv : c.Variation B U A g v) : LivePart B U c A 0 g v :=
  { hv with
    fund := prepaid hv.tapes
    stem_j := hv.stem
    loss := .of_forall ⟨le_rfl, by positivity⟩
    fixed := Or.inl hv.rates
    rates := by
      intro p hp t
      apply AllJetAt.zero.congr
      filter_upwards [Booth.param_germ hp h.region.open_ t, hv.rates] with _ he hr
      exact he.mono fun _ hx => hr _ hx }

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma Safe.tint {f : Hy (X → V 4 → Ten ℝ)} (hs : c.Safe U g f) : SafeTint B U c g (played c g f) := by
  obtain ⟨_, hc, hg, he⟩ := hs
  intro d
  obtain ⟨z, hz, hn⟩ := hc.exists_near ((d.hp.and (d.domain.and he)).mono fun ⟨hp, hx, h⟩ => h _ hp _ hx)
  exact ⟨z, hn, hg _ hz⟩

section
omit [Engine]
lemma pure_off (h : ¬On U) {S : Hy Sector} {b : Hy ℝ} {f : Hy (X → V 4 → Ten ℝ)} :
    JointPure B U S A b f :=
  ⟨fun p hp => (h ⟨p, hp⟩).elim, ev_forall.mpr fun p => ev_imp.mpr fun hp => (h ⟨p, hp⟩).elim⟩

lemma zoom_off (h : ¬On U) {S : Hy Sector} {b : Hy ℝ} {l : Hy (X → V 4 → LC SymIx ℝ)} :
    JointZoom B U S A b l :=
  ⟨fun p hp => (h ⟨p, hp⟩).elim, fun p _ hp => (h ⟨p, hp⟩).elim, fun hp => (h ⟨_, hp⟩).elim⟩

lemma ripple_off (h : ¬On U) {b : ℝ} {f : Hy (X → V 4 → Ten ℝ)} :
    c.Ripple B U A b g f :=
  ⟨fun p hp => (h ⟨p, hp⟩).elim, fun p hp => (h ⟨p, hp⟩).elim, pure_off h⟩

end

variable [EmitAPI] [FlashAPI] [TransportAPI] [AlignAPI] [RollAPI] [LocatorAPI]
    [PrismAPI] [JointInterpAPI] [Reduced.ReducedAPI]

private lemma build (hg : c.Ready B U g) : c.Forward B U g := by
  by_cases ho : On U
  case neg =>
    exact ⟨ripple_off ho, fun p hp => (ho ⟨p, hp⟩).elim, zoom_off ho,
      fun p hp => (ho ⟨p, hp⟩).elim, fun _ _ => zoom_off ho, fun _ _ => pure_off ho⟩
  have h := hg.live ho
  refine ⟨⟨fun _ hp => h.air.global hp, ?_, h.sound_pure⟩, h.floor_res _, h.good.out h.valid h.sector,
    fun _ hp => h.unit hp, ?_, ?_⟩
  · intro p hp y hy hs
    have hc := hy.mono (fun hx => hx.trans_lt (by norm_num : (0.5 : ℝ) < 0.6))
    exact h.air.away hp hc (hs.trans (B.of_bound (h.cast.tip_norm hp hc)))
  · intro f hf hs
    have js := hs.tint (B := B)
    have jf := h.tint (f := f) (hf.mono_b h.sector (by upar [h.turf]))
    have i := h.tint_alc (u := played c g f) jf js
    have iq := rayQuiet (c := c) h.sector h.openU i (by upar [h.turf])
    have iz := (h.good.perturb h.valid h.sector h.openU iq).out h.valid h.sector
    exact iz
  · exact fun hf hs => h.high hf (h.calm (h.tint (hf.mono_b h.sector (by upar [h.turf]))) (hs.tint (B := B)))

private lemma buildD (hg : c.Ready B U g) (hv : c.Variation B U A g v) : c.ForwardD B U A g v := by
  by_cases ho : On U
  case neg =>
    exact ⟨ripple_off ho, pure_off ho, fun p hp => (ho ⟨p, hp⟩).elim, fun p hp => (ho ⟨p, hp⟩).elim,
      zoom_off ho, fun _ _ _ => zoom_off ho, fun _ _ _ => pure_off ho⟩
  have h := hg.live ho
  have t := hg.part hv
  have w := h.wind t.toPart
  have z := h.goodD t hv.rates
  refine ⟨⟨fun _ hp => h.air.global_d hp w hv.steady _ (by upar [h.turf]), ?_, ?_⟩,
    ?_, ?_, h.floor_dres t.toScroll, z.out h.valid h.sector, ?_, ?_⟩
  · intro p hp y hy hs
    have hc := hy.mono (fun hx => hx.trans_lt (by norm_num : (0.5 : ℝ) < 0.6))
    exact h.air.away_d hp w (by upar [h.turf]) hc (hs.trans (B.of_bound (h.cast.tip_norm hp hc)))
  · simpa only [sub_zero] using! h.echo_pure t.toPart
  · simpa only [sub_zero] using! h.track_pure t.toPart
  · intro p hp x hx
    exact (h.perch (full B p x) hp (.inl hx)).vel ((h.tilt _ hp (.inl hx) t.toScroll).tilts)
  all_goals
    intro f k hf hk hs
    have ju := h.tint (hf.mono_b h.sector (by upar [h.turf]))
    have jw := h.tintD t.toPart (hf.mono_b h.sector (by upar [h.turf]))
      (hk.mono_b h.sector (by upar [h.turf]))
  · have i := h.tint_dalc ju hs.tint t.toScroll jw
    have iq := rayQuiet (c := c) h.sector h.openU i (by upar [h.turf])
    have iz := (z.perturb h.valid h.sector h.openU iq).out h.valid h.sector
    exact iz
  · exact h.highD t hv.rates hf hk (h.calmD ju hs.tint t.toScroll jw)

end Capsule

lemma makeForwardAPI [Engine] [EmitAPI] [FlashAPI] [TransportAPI] [AlignAPI] [RollAPI] [LocatorAPI]
    [PrismAPI] [JointInterpAPI] [Reduced.ReducedAPI] : Capsule.ForwardAPI :=
  ⟨fun h => Capsule.build h, fun h v => Capsule.buildD h v⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.makeForwardAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
