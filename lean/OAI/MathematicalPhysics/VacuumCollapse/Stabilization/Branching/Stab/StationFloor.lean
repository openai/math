module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationChart
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabStationWorkbench
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationFloor

open scoped Names

open_stabilization_methods

/-!
# Solvers on open regions

We get the ateliers for genericity and probes.
All from the intermediate solver correctness (see `Workbench`).

## Assembling ateliers

Algebraically the level/release maps are inverse near zero by the raw
solver and clipping estimate. For continuity and cube bounds throughout
some whole open set we uniformize the halo cube estimates at zero.
-/

set_option autoImplicit false
noncomputable section

section
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Filter Set Topology Solver
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

/-! ## From a halo cube estimate to an open region -/

section
open scoped SmoothBranching.FilterAll

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {p : Gauge E} {q : Gauge F} (hp : p.Valid) (hq : q.Valid)
include hp hq

/-- Also for larger budgets on cubes: dilate and shrink back. -/
private theorem inflate {f : E → F} {u : Set E} {C : ℝ}
    (h : ∀ b : Box, b.dim ≤ 6 → ∀ x : Cu E, b.At (x ∈ u) → p.box b x (2 ^ 6) → q.box b (f x) C)
    (hu : ∀ x ∈ u, p x 1) {w} {b : Hy Box} {x : HC E}
    (hd : Ev (b.dim ≤ 6)) (hx : Ev (b.At (x ∈ u))) (hb : x ≲g[w, p.box b] 1) :
    f x ≲g[w, q.box b] 1 := by
  obtain ⟨L, hl, hL⟩ := hb
  let M : Hy ℝ := max 1 L
  have hpow : w.PowClosed b.dim := (.of_le (.const 6) hd)
  have hm : M ≲[w] 1 := w.bound_one.mpr (w.max_ok (w.const 1) (w.bound_one.mp hL))
  refine ⟨M ^ b.dim * C, ?_, by simpa only [mul_one] using (hpow hm).mul (.const C)⟩
  filter_upwards [hl, hd, hx] with i hl hd hx
  have hM : 1 ≤ M := le_max_left ..
  apply hq.box_undilate _ hM
  apply h (b.dilate M) hd _ hx
  exact hp.box_dilate hl (fun _ hs => hu _ (hx hs)) hM
    ((mul_one _).trans_le (pow_le_pow_right₀ (by norm_num) hd))
    ((le_max_right 1 L).trans (le_mul_of_one_le_left (zero_le_one.trans hM) (by norm_num)))

structure Zone (p : Gauge E) (q : Gauge F) (f : E → F) (u : Set E) : Prop where
  unit : ∀ x ∈ u, p x 1
  cube {w} {b : Hy Box} {x : HC E} :
    Ev (b.dim ≤ 6) → Ev (b.At (x ∈ u)) → x ≲g[w, p.box b] 1 → f x ≲g[w, q.box b] 1

private theorem criterion {f : E → F}
    (h : ∀ (b : Hy Box) (x : HC E), Ev (b.dim ≤ 6) →
      (∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → vertex s x ≺₀g[p] 1) →
      x ≲g[p.box b] 1 → f x ≲g[q.box b] 1) :
    ∃ δ > 0, Zone p q f {x | p x δ} := by
  obtain ⟨r, hr⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨C, hC⟩ := exists_near (atTop : Filter ℝ)
  have he : Ev (∀ (b : Box) (x : Cu E), b.dim ≤ 6 → b.At (p x r) →
      p.box b x (2 ^ 6) → q.box b (f x) C) := by
    refine ev_forall.mpr fun b => ev_forall.mpr fun x => ev_imp.mpr fun hd =>
      ev_imp.mpr fun hx => ev_imp.mpr fun hb => ?_
    have hv (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ b.axes)) : vertex s x ≺₀g[p] 1 :=
      ⟨r, filter_all _i => (¡hx).vertex ¡hs,
        Budget.little_base.mpr (near_zero_iff.mp hr.of_within).little⟩
    obtain ⟨A, _, ha⟩ := (hq.evValid.box b).bound_one.mp (h b x hd hv ⟨_, hb, .const _⟩)
    filter_upwards [ha, hC.ev (eventually_ge_atTop A)] with _ ha hc
    exact (hq.box _).mono ha hc
  have hsmall : Ev (r < 1) := hr.of_within.ev (gt_mem_nhds one_pos)
  obtain ⟨i, he, hp', hs⟩ := (he.and (hr.mem_of_within.and hsmall)).exists
  have hu : ∀ x ∈ {x | p x r}, p x 1 := fun _ hx => hp.mono hx hs.le
  exact ⟨_, hp', hu, inflate hp hq (fun b hd x => he b x hd) hu⟩

private theorem Zone.cont {f : E → F} {u} (h : Zone p q f u)
    {x y : Hy E} (hx : Ev (x ∈ u)) (hy : Ev (y ∈ u)) (hd : y - x ≺₀g[p] 1) :
    f y - f x ≺₀g[q] 1 := by
  obtain ⟨r, hr, hrp, hv⟩ := hp.evValid.out hd
  have hm := little_one_iff.mp (Budget.little_base.mp hr)
  have hw : Ev (r ∈ Ioc 0 1) := hrp.and (hm.lt.mono fun hi =>
    (le_abs_self _).trans (by simpa only [abs_one] using hi.le))
  have he : Ev ((ruler r).At (arc x y ∈ u)) := by
    filter_upwards [hx, hy] with _ hx hy _ _
    beta_reduce
    unfold arc
    split <;> assumption
  have hg : arc x y ≲g[p.box (ruler r)] 1 :=
    (axis hp hw).mpr ⟨.of_ball (hx.mono fun hi => h.unit _ hi), .of_ball (by
      simp only [abs_one, mul_one] at hv
      exact hv)⟩
  have hk := h.cube (Ev.of_forall (by intro; exact ruler_dim _)) he hg
  exact ((axis hq hw).mp hk).2.trans_rel hr

end

/-! ## Tape mapping -/

abbrev Slot := Page →L[ℝ] Page

def Paid (L : Slot) (k i : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Page), Weyl.size i (L p) ≤ C * Weyl.size k p

private theorem toll (L : Slot) (i : ℕ) : ∃ k, Paid L k i := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (Weyl.size_withSeminorms ..)
    ((Weyl.size i).comp L.toLinearMap) ((Weyl.size_continuous _).comp L.continuous)
  let k := s.sup id
  have hs : s.sup Weyl.size ≤ (Weyl.size k : Seminorm ℝ Page) :=
    Finset.sup_le (fun _ hi => Weyl.size_mono (Finset.le_sup (f := id) hi))
  exact ⟨k, C, C.2, fun p => (h p).trans (mul_le_mul_of_nonneg_left (hs p) C.2)⟩

variable {θ : Turf} {n : ℕ} {B : Finset Meter}

def Holds (θ : Turf) (K : ℝ) (p : Page) : Prop :=
  ∃ q : Page, Function.support q ⊆ Page.box K ∧ Page.long θ q = p

structure Punched (θ : Turf) (R : ℝ) (L : Slot) : Prop where
  writes (p : Page) : Function.support p ⊆ Page.box R → L p = Page.long θ p
  limit : ∃ K > 0, ∀ p, Holds θ K (L p)

private lemma punch (θ : Turf) (R : ℝ) (hR : 0 < R) : ∃ L, Punched θ R L := by
  obtain ⟨K, hK⟩ := exists_gt R
  have kpos := hR.trans hK
  have inn : Page.box R ⊆ interior (Page.box K) := by
    let r (x : V 3) := ‖fun i : Fin 2 => x i.succ‖
    have ho := (isOpen_Ioo (a := K⁻¹) (b := K)).preimage (show Continuous r from
      (continuous_pi fun _ => continuous_apply _).norm)
    have hu := ho.inter (isOpen_lt (continuous_apply 0).abs (continuous_const (y := K)))
    refine subset_trans ?_ (interior_maximal (fun x hx =>
      ⟨Ioo_subset_Icc_self hx.1, show |x 0| ≤ K from hx.2.le⟩) hu)
    intro x hx
    exact ⟨⟨((inv_lt_inv₀ kpos hR).mpr hK).trans_le hx.1.1, hx.1.2.trans_lt hK⟩,
      hx.2.trans_lt hK⟩
  obtain ⟨f, hf, cf, pf⟩ := (isOpen_interior (s := Page.box K)).exists_contDiff_support_eq
    (n := ⊤)
  obtain ⟨g, hg, cg, pg⟩ := (Page.isClosed_box R).isOpen_compl.exists_contDiff_support_eq
    (n := ⊤)
  have hf' {x} (hx : x ∈ Page.box R) : f x ≠ 0 ∧ g x = 0 :=
    ⟨hf.ge (inn hx), Function.notMem_support.mp (by rw [hg]; exact not_not.mpr hx)⟩
  let φ := f / (f + g)
  have sup : Function.support φ ⊆ Page.box K := by
    intro x hx
    apply interior_subset
    rw [← hf]
    exact fun h => hx (by rw [show φ x = f x / _ from rfl, h, zero_div])
  have hgrow : Function.HasTemperateGrowth φ := by
    refine (HasCompactSupport.of_support_subset_isCompact
      (Page.isCompact_box _) sup).hasTemperateGrowth (cf.div (cf.add cg) (fun x => ?_))
    rw [Pi.add_apply]
    by_cases h : x ∈ Page.box R
    · rw [(hf' h).2, add_zero]
      exact (hf' h).1
    · have ng : g x ≠ 0 := hg.ge h
      exact (add_pos_of_nonneg_of_pos (pf ⟨x, rfl⟩).1 ((pg ⟨x, rfl⟩).1.lt_of_ne ng.symm)).ne'
  let M := SchwartzMap.smulLeftCLM (V 2) φ
  refine ⟨(Page.long θ).comp M, fun p hp => congrArg (Page.long θ) ?_,
    K, kpos, fun p => ⟨M p, ?_, rfl⟩⟩
  · ext x : 1
    refine (SchwartzMap.smulLeftCLM_apply_apply hgrow p x).trans ?_
    by_cases h : p x = 0
    · rw [h, smul_zero]
    · have e := hf' (hp h)
      simp [φ, e.1, e.2]
  · intro x hx
    apply sup
    intro h
    exact hx (by rw [SchwartzMap.smulLeftCLM_apply_apply hgrow, h, zero_smul])

section
variable {k i : ℕ} {L : Slot}

lemma Paid.bound {R : Hy ℝ → Hy ℝ → Prop} {w} [GRel R w] (h : Paid L k i)
    {x : Hy Page} (hx : GBound R (Page.gauge k) x 1) :
    GBound R (Page.gauge i) (L x) 1 := by
  obtain ⟨C, hc, h⟩ := h
  obtain ⟨r, hx, hr⟩ := hx
  refine ⟨C*r, hx.mono (fun hi => (h _).trans (mul_le_mul_of_nonneg_left hi hc)), ?_⟩
  simpa only [mul_one] using GRel.mul_right (.const C) hr

lemma Paid.box {w} {b : Hy Box} (h : Paid L k i)
    {x : HC Page} (hx : x ≲g[w, (Page.gauge k).box b] 1) :
    L x ≲g[w, (Page.gauge i).box b] 1 :=
  hx.box_map (Page.gauge_valid _).evValid L.toLinearMap fun _ => h.bound

end

def bill (k : ℕ) : Gauge (View B) :=
  (Page.gauge k).prod .ofNorm

lemma bill_valid (k : ℕ) : (bill (B := B) k).Valid :=
  (Page.gauge_valid _).prod Gauge.ofNorm_valid

lemma bill_near (k : ℕ) {a : View B} {x : Hy (View B)} (hx : Near (𝓝 a) x) :
    x - a ≺₀g[bill k] 1 := by
  refine .deskPair (Page.gauge_valid _) Gauge.ofNorm_valid ?_ (GBound.deskNear.mpr hx.snd)
  have h := ((Weyl.size_continuous k).tendsto _).comp (hx.fst.tendsto.sub_const a.1)
  rw [sub_self, map_zero] at h
  exact ⟨_, Ev.of_forall le_rfl, Budget.little_base.mpr (near_zero_iff.mp h).little⟩

lemma bill_zero (k : ℕ) {x : Hy (View B)} (hx : Near (𝓝 0) x) :
    x ≺₀g[bill k] 1 := by simpa only [sub_zero] using bill_near k hx

lemma bill_nhds (k : ℕ) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ x : View B in 𝓝 0, bill k x δ :=
  eventually_iff_near.mpr fun _ hx =>
    (bill_valid k).evValid.little_one.mp (bill_zero k hx) _ h

lemma bill_box {w} {b : Hy Box} {x : HC (View B)} (hx : View.Boxed w b x) (k : ℕ) :
    x ≲g[w, (bill k).box b] 1 :=
  .boxPair (Page.gauge_valid _) Gauge.ofNorm_valid (hx.fst _) hx.snd

lemma Holds.ink {p : Page} {K} (h : Holds θ K p) : Page.In K p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact (show Page.In K q from hq.trans inter_subset_left).long θ

/-! ## The shifted solver -/

def shift (d : Desk θ) (p : Page) :=
  d.base.center (d.recipe.shift p)

variable {d : Desk θ}

private lemma tape_eq {p : Page} {t : Shot θ d.n d.B} (hc : t.Cast d.base (shift d p)) :
    t.tape = p + (d.recipe.play t.z t.delta).1 := by
  rw [hc.tape]
  change d.recipe.seed.1 + p + (d.recipe.blade d.B t.z).1 + d.recipe.wind d.n t.delta =
    p + ((d.recipe.seed.1 + _) + _)
  rw [add_comm _ p, add_assoc, add_assoc, add_assoc]

section
variable [Cusp.Engine] [Tracks] [Gear.Climate] (h : d.Ready)
include h

private lemma shift_variant {p : Hy Page} (hp : p ≺₀g[Page.gauge (Page.cost θ)] 1)
    {K} (hK : 0 < K) (hk : Ev (Page.In K p)) :
    d.Variant (shift d p) := by
  apply h.safe.coldStart
  have h₀ := h.safe.legal.faint d.r
  refine ⟨h₀.routed.mono (fun g => ⟨⟨g.seed.valid, g.seed.off⟩, g.rods, g.locked⟩), ?_, ?_,
    h₀.wires, h₀.rods, h₀.bias⟩
  · obtain ⟨R, hR, ht⟩ := h.safe.legal.2
    have g := ht.mono (fun _ hg => hg.mono hR (le_max_left R K))
    exact ⟨max R K, lt_max_of_lt_left hR, hk.mono fun hi =>
      ⟨g.seed.add (hi.mono hK (le_max_right ..)), g.wires, g.rods⟩⟩
  · refine .deskPair (Page.gauge_valid _) (slotGauge_valid.prod dialGauge_valid) ?_ h₀.seed.deskS
    simpa [Recipe.shift] using hp

private lemma nudge (hb : d.recipe.Built d.base d.n)
    (p : Page) (hp : Page.Built θ p) (τ : Hy ℝ) (hτ : τ ≺ 1) :
    ∃ t : Hy (Shot θ d.n d.B),
      d.Flow (shift d (τ • p)) 0 t ∧
      Ev (Page.Built θ t.tape) ∧ Ev (t.tape = τ • p + (d.recipe.play t.z t.delta).1) := by
  obtain ⟨K, hK, hk⟩ := hp.exists_in
  have hz : τ • p ≺₀g[Page.gauge (Page.cost θ)] 1 := by
    have g := Page.gauge_valid (Page.cost θ)
    simpa only [one_mul] using g.evValid.smul_left (Budget.little_base.mpr hτ.little)
      (g.bound_const (x := p) ⟨_, le_rfl⟩)
  have hv := shift_variant h hz hK (Ev.of_forall (by intro; exact hk.smul _))
  have f := (h.run hv (y := 0) (by simp only [norm_zero]; exact .zero)).1
  refine ⟨_, f, ?_, f.cast.mono fun hc => tape_eq hc⟩
  filter_upwards [f.cast] with _ hc
  rw [tape_eq hc]
  exact (hp.smul _).add (hb.play ..)

end

def workshop (d : Desk θ) (L : Slot) : Atelier θ d.n d.B where
  recipe := d.recipe
  insert := L
  raw x := d.deck.raw (shift d (L x.1)) x.2
  solve x := d.deck.solve (shift d (L x.1)) x.2

section

variable [Cusp.Engine]

def frame (a : Atelier θ n B) (x : View B) :=
  ((a.level x).2, (a.release x).2, (a.raw x).pose)

end

def value (θ : Turf) : Gauge (Volts B × Volts B × Shot.Pose θ n B) :=
  Gauge.ofNorm.prod (Gauge.ofNorm.prod (Shot.focus θ))

lemma value_valid : (value (n := n) (B := B) θ).Valid :=
  Gauge.ofNorm_valid.prod (Gauge.ofNorm_valid.prod Shot.focus_valid)

section

variable [Cusp.Engine] [Tracks] [Gear.Climate]
variable {L : Slot} {R : ℝ} {k : ℕ}
    (h : d.Ready) (hp : Punched θ R L) (hk : Paid L k (Page.cost θ))
include h

local notation "thisW" => workshop d L

private lemma zero : (thisW).level 0 = 0 ∧ (thisW).play 0 = ⟨d.base, 0, 0⟩ := by
  have e : (thisW).level 0 = 0 := by
    simp [Atelier.level, workshop, shift, h.solve_zero]
  exact ⟨e, by rw [Atelier.play, e]; simp [workshop, shift, h.raw.center]⟩

include hp hk

private lemma test {x : Hy (View d.B)} (hx : x ≺₀g[bill k] 1) :
    d.Variant ((thisW).feed d.base x.1) := by
  obtain ⟨K, hK, g⟩ := hp.limit
  exact shift_variant h (hk.bound hx.deskF) hK (Ev.of_forall (by intro; exact (g _).ink))

private lemma flow {x : Hy (View d.B)} (hx : Near (𝓝 0) x) :
    d.Flow ((thisW).feed d.base x.1) x.2 ((thisW).play x) ∧
      Ev (((thisW).play x).z = (thisW).solve x) :=
  h.run (test h hp hk (bill_zero k hx)) (near_nil.mp hx.snd)

private lemma region :
    ∃ u ∈ 𝓝 0, Zone (bill k) (value θ) (frame thisW) u := by
  suffices ∃ δ > 0, Zone (bill k) (value θ) (frame thisW) {x | bill k x δ} from
    this.elim fun _ ⟨hh, hz⟩ => ⟨_, bill_nhds _ hh, hz⟩
  apply criterion (bill_valid k) value_valid
  intro b x hd hv hx
  have hy : Desk.Sparks b x.2 := ⟨fun hs => GBound.deskLG.mp (hv _ hs).deskS, hx.boxS⟩
  have hx' := h.safe.center.panel h.safe hd
  have hn : d.Panel b ((thisW).feed d.base x.1) := by
    refine ⟨hd, fun hs => test h hp hk (hv _ hs), hx'.west, hx'.east, hx'.wires, hx'.rods,
      hx'.bias, hx'.two, ?_, hx'.socket⟩
    refine .boxPair (Page.gauge_valid _) (slotGauge_valid.prod dialGauge_valid) ?_ hx'.seed.boxS
    exact ((Page.gauge_valid _).evValid.box b).add hx'.seed.boxF (hk.box hx.boxF)
  have hf : Desk.Flat b ((thisW).feed d.base x.1) := Ev.of_forall (fun _ => rfl)
  obtain ⟨hz, hr⟩ := h.raw.cube hn hy
  exact .boxPair Gauge.ofNorm_valid (Gauge.ofNorm_valid.prod Shot.focus_valid)
    (h.resolve.cube hn hf hy)
    (.boxPair Gauge.ofNorm_valid Shot.focus_valid (hr hf) hz)

end

/-! ## Tape guarantees -/

section

variable {L : Slot} {R : ℝ}

lemma rolls (hp : Punched θ R L) (hb : d.recipe.Built d.base d.n) :
    ∃ K > 0, ∀ p (t : Shot θ d.n d.B), t.Cast d.base (shift d (L p)) → Holds θ K t.tape := by
  obtain ⟨P, hP, hp⟩ := hp.limit
  obtain ⟨Q, hQ, hq⟩ := hb.primitives
  refine ⟨max P Q, lt_max_of_lt_left hP, fun p t ht => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hp p
  obtain ⟨w, hw, hw'⟩ := hq t.z t.delta
  exact ⟨v + w, (Page.supported _).add_mem
      (hv.trans (Page.box_mono hP (le_max_left ..)))
      (hw.trans (Page.box_mono hQ (le_max_right ..))),
    by rw [map_add, hv', hw', tape_eq ht]⟩

lemma tape_box (c : Recipe) (k : ℕ) {w} {b : Hy Box} {a : HC (V n)} {z : HC (Volts B)}
    (ha : a ≲g[w, Gauge.ofNorm.box b] 1) (hz : z ≲g[w, Gauge.ofNorm.box b] 1) :
    (c.play z a).1 ≲g[w, (Page.gauge k).box b] 1 := by
  have hp := Page.gauge_valid k
  have hs (p : Page) : p ≲g[w, Page.gauge k] 1 :=
    (hp.bound_const ⟨_, le_rfl⟩).mono w.base_le
  refine (hp.evValid.box b).add ((hp.evValid.box b).add
    ((hs _).const_box hp.evValid b) ?_) (columns_box hp (fun _ => hs _) ha)
  simp only [Recipe.blade_tape]
  exact columns_box hp (v := fun i : B => (c.rods i).1) (fun _ => hs _) hz

lemma boxed [Cusp.Engine] {w} {b : Hy Box} {x : HC (View d.B)} {t : HC (Shot θ d.n d.B)}
    (hx : View.Boxed w b x)
    (ht : t.pose ≲g[w, (Shot.focus θ).box b] 1)
    (hc : Ev (b.At (t.Cast d.base (shift d (L x.1))))) :
    Shot.Boxed w b t where
  delta := ht.boxF.boxF.boxF
  z := ht.boxF.boxF.boxS
  tape i := by
    obtain ⟨k, hk⟩ := toll L i
    refine (((Page.gauge_valid _).evValid.box b).add (hk.box (hx.fst k))
      (tape_box d.recipe _ ht.boxF.boxF.boxF ht.boxF.boxF.boxS)).box_congr ?_
    exact hc.mono fun h _ hs => (tape_eq (h hs)).symm
  xi := ht.boxF.boxS.boxS.boxF
  knobs := ht.boxF.boxS.boxS.boxS
  u := ht.boxS.boxF.boxF
  v := ht.boxS.boxS
  slots := ht.boxS.boxF.boxS.boxF
  rem := ht.boxS.boxF.boxS.boxS

end

/-! ## The chart -/

variable [Cusp.Engine]

structure Runs (a : Atelier θ n B) (s : Console θ) (x : View B) : Prop where
  left : a.release (a.level x) = x
  right : a.level (a.release x) = x
  z : (a.play x).z = a.solve x
  cast : (a.play x).Cast s (a.feed s x.1)
  raw : (a.raw x).Cast s (a.feed s x.1)
  air : (a.play x).OnAir

section

variable [Tracks] [Gear.Climate]
variable {L : Slot} {R : ℝ} {k : ℕ} (h : d.Ready)
    (hp : Punched θ R L) (hk : Paid L k (Page.cost θ))
include h hp hk

private lemma runs : ∀ᶠ x in 𝓝 0, Runs (workshop d L) d.base x := by
  refine eventually_iff_near.mpr fun x hx => ?_
  obtain ⟨f, e⟩ := flow h hp hk hx
  have hx' := near_nil.mp hx.snd
  filter_upwards [f.read, h.returns f.variant hx', e, f.cast,
    (h.raw.raw f.variant hx').2.2.cast, f.air]
    with i h₁ h₂ hz hc hr ha
  exact ⟨Prod.ext rfl h₁, Prod.ext rfl h₂, hz, hc, hr, ha⟩

private theorem assemble (hb : d.recipe.Built d.base d.n) :
    ∃ U V, (workshop d L).Chart d.base R U V := by
  let a := workshop d L
  obtain ⟨u, hu, hz⟩ := region h hp hk
  obtain ⟨W, hw, ho, hw₀⟩ := mem_nhds_iff.mp (inter_mem hu (runs h hp hk))
  have sub : W ⊆ u := fun _ hx => (hw hx).1
  have run {x} (hx : x ∈ W) : Runs a d.base x := (hw hx).2
  have vt {x} (hx : x ∈ W) {y : Hy (View d.B)} (hy : Near (𝓝 x) y) :=
    hz.cont (bill_valid k) value_valid (Ev.of_forall (sub hx))
      ((hy.open ho hx).mono fun h => sub h)
      (bill_near k hy)
  have lc {x} (hx : x ∈ W) : ContinuousAt a.level x :=
    tendsto_iff_near.mpr fun _ hy =>
      hy.fst.prodMk (GBound.deskNear.mp (vt hx hy).deskF)
  have l : ContinuousOn a.level W := fun _ hx => (lc hx).continuousWithinAt
  have r : ContinuousOn a.release W := by
    intro x hx
    refine ContinuousAt.continuousWithinAt (tendsto_iff_near.mpr fun _ hy => ?_)
    exact hy.fst.prodMk (GBound.deskNear.mp (vt hx hy).deskS.deskF)
  obtain ⟨K, hK, rolls'⟩ := rolls hp hb
  obtain ⟨el, ep⟩ := zero (L := L) h
  exact ⟨W ∩ a.level ⁻¹' W, W ∩ a.release ⁻¹' W, {
    board := rfl
    insert_eq := hp.writes
    seed := h.safe.seed
    open_u := l.isOpen_inter_preimage ho ho
    open_v := r.isOpen_inter_preimage ho ho
    zero := ⟨hw₀, show a.level 0 ∈ W from el.symm ▸ hw₀⟩
    level := fun x hx => ⟨hx.2, show a.release (a.level x) ∈ W by
      rw [(run hx.1).left]; exact hx.1⟩
    release := fun x hx => ⟨hx.2, show a.level (a.release x) ∈ W by
      rw [(run hx.1).right]; exact hx.1⟩
    release_level := fun _ hx => (run hx.1).left
    level_release := fun _ hx => (run hx.1).right
    level_zero := el
    play_zero := ep
    z := fun _ hx => (run hx.1).z
    cast := fun _ hx => (run hx.1).cast
    level_cont := l.mono inter_subset_left
    release_cont := r.mono inter_subset_left
    cold := h.safe.cold
    routed := h.safe.legal.1
    built := hb
    air := fun hx => (run hx.1).air
    primitives := ⟨K, hK, fun _ hx => rolls' _ _ (run hx.1).cast⟩
    close := fun {x y} hx hy => by
      have cx := (run hx.1).cast
      have cy := (hy.open ho hx.1).mono (fun hi => (run hi).cast)
      refine close_cast cx cy (Ev.of_forall rfl) (Ev.of_forall rfl) ?_
        (vt hx.2 (hy.map_nhds (lc hx.1))).deskS.deskS hK (rolls' _ _ cx).ink
        (cy.mono fun c => (rolls' _ _ c).ink)
      change (a.feed d.base x.1).socket - (a.feed d.base x.1).socket ≺₀g[Feed.charge] 1
      simp only [sub_self]
      exact Feed.charge_valid.evValid.zero
    level_box := fun hd hx hb => ⟨hb.fst, (hz.cube hd (hx.mono fun hi _ hs => sub (hi hs).1)
      (bill_box hb k)).boxF⟩
    release_box := fun hd hx hb => ⟨hb.fst, (hz.cube hd (hx.mono fun hi _ hs => sub (hi hs).1)
      (bill_box hb k)).boxS.boxF⟩
    raw_box := fun hd hx hb => boxed hb (hz.cube hd (hx.mono fun hi _ hs => sub (hi hs).1)
      (bill_box hb k)).boxS.boxS (hx.mono fun hi _ hs => (run (hi hs).1).raw)
  }⟩

end

attribute [local instance] Desk.service

public theorem atelier [Tracks] [Gear.Climate] : @DeskAtelierAPI _ Desk.service where
  make {θ d} h hb R hR := by
    obtain ⟨L, hp⟩ := punch θ R hR
    obtain ⟨k, hk⟩ := toll L (Page.cost θ)
    obtain ⟨U, V, hc⟩ := assemble h hp hk hb
    exact ⟨_, U, V, rfl, hc, fun _ => rfl, fun _ hx => (flow h hp hk hx).1⟩
  nudge := nudge

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.StationFloor.atelier

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationFloor
