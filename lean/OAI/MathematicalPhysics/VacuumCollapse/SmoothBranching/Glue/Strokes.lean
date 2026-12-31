module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueBrush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.BrushProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Applying the optical strip construction through null infinity

With matching cuts, optical on an active band in the middle, we have
the outgoing optical function through both middle and far pieces
(and continuous labels between the pieces even far from that band,
up to saturation). At the gate the optical functions really match
as germs by eikonal uniqueness. We also get the preliminary strip
clock by changing clocks near the gate. This gives the hypotheses
for sweeping out the strip from the fold; see `Glue.Brush`.

Organization:
* `Strokes` interface and its use for run components
* joining across closed pieces and transferring optical conditions
* the two labels ("red" middle label and "blue" far label),
  their compatibility along the seam, and hence one label
* changing clocks and obtaining the strip

Compare Iq2 and Am1. No estimates depending on external parameters
are needed here; this step is for each single geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false

noncomputable section

open Set Filter World World.Panel
open scoped ContDiff Topology Matrix

public class Strokes : Prop where
  strip {k : ℕ} {gi ge : Metric} {t : Trim} {c : Canopy} {d : Data} {L : Layout}
      {G : RadGraph} {δ : ℝ}
      (h : L.Ok k gi ge t c d)
      (opt : OptCut G c.m c.Z t c.side c.last δ) :
    ∃ s : Strip L.Y.N, (L.world c t).IsStrip G (L.sky c) s ∧
      (L.world c t).Through 2 L.Y.Ω s ∧
      (∀ p : V 4, p ∈ c.mid.W →
        s.u (L.roof.mid p) = cap s.ε (1 - Real.exp (-c.side p))) ∧
      (∀ p : V 4, p ∈ c.far.W → s.u (L.roof.far p) = cap s.ε (Far.u p))

section

open Middle
variable [Closed.Passage]

@[instance_reducible, expose]
public def makeStrips [Worlds] [Skies] : Strips where
  s n :=
    let w := Worlds.w n
    letI : Nonempty (Strip w.N) :=
      ⟨⟨0, 0, 0, fun _ => sph.toSph 0, fun _ => w.σ 0⟩⟩
    Classical.epsilon (w.IsStrip (Closed.Passage.h n).toRadGraph (Skies.sky n))

variable [Deck] [Mids] [Labels] [Fars] [Trims] [Layouts]

public theorem makeStripCorrect [Run] [Chambers] [Rear] [LayoutsOK] [OptTrims] [Strokes] :
    @StripCorrect _ makeWorlds makeSkies (@makeStrips _ makeWorlds makeSkies) := by
  let := makeWorlds
  let := makeSkies
  let := makeStrips
  constructor
  filter_upwards [LayoutsOK.ok, OptTrims.opt] with n hn ho
  obtain ⟨δ, hδ⟩ := ho
  obtain ⟨s, hs, -⟩ := Strokes.strip hn hδ
  exact Classical.epsilon_spec ⟨s, hs⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Glue.makeStrips SmoothBranching.Glue.makeStripCorrect

namespace Stroke

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Joining across closed pieces -/

variable {M : Mfd 4} {A B : Set M}

/-- Join between two closed sets, respecting germs. Only for use
where both germs agree on the overlap (e.g., around active levels). -/
structure Needle (A B : Set M) where
  side : Set M
  left {x} : x ∈ A → x ∉ B → side ∈ 𝓝 x
  right {x} : x ∈ B → x ∉ A → sideᶜ ∈ 𝓝 x

lemma needle (ha : IsClosed A) (hb : IsClosed B) : Nonempty (Needle A B) := by
  have h : SeparatedNhds (A \ B) (B \ A) :=
    separatedNhds_iff_disjoint.mpr (CompletelyNormalSpace.completely_normal
      (disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (closure_minimal sdiff_subset ha h₁))
      (disjoint_left.mpr fun _ h₁ h₂ => h₁.2 (closure_minimal sdiff_subset hb h₂)))
  obtain ⟨U, V, hU, hV, hA, hB, hD⟩ := h
  refine ⟨⟨U, fun ha hb => hU.mem_nhds (hA ⟨ha, hb⟩), fun hb ha => ?_⟩⟩
  exact mem_of_superset (hV.mem_nhds (hB ⟨hb, ha⟩)) hD.symm.subset_compl_right

namespace Needle
open Classical

variable (n : Needle A B) {x : M} {f g : M → ℝ}

def join (f g : M → ℝ) := n.side.piecewise f g

lemma value_left (hx : x ∈ A) (e : x ∈ B → f x = g x) :
    n.join f g x = f x := by
  by_cases h : x ∈ n.side
  · exact ite_eq_left h
  exact (ite_eq_right h).trans (e (by by_contra h'; exact h (mem_of_mem_nhds (n.left hx h')))).symm

lemma value_right (hx : x ∈ B) (e : x ∈ A → f x = g x) :
    n.join f g x = g x := by
  by_cases h : x ∈ n.side
  · exact (ite_eq_left h).trans (e (by by_contra h'; exact mem_of_mem_nhds (n.right hx h') h))
  exact ite_eq_right h

lemma germ_left (hx : x ∈ A) (e : x ∈ B → f =ᶠ[𝓝 x] g) :
    n.join f g =ᶠ[𝓝 x] f := by
  by_cases h : x ∈ B
  · filter_upwards [e h] with y hy
    exact (Classical.em (y ∈ n.side)).elim (fun hy' => ite_eq_left hy')
      (fun hy' => (ite_eq_right hy').trans hy.symm)
  exact mem_of_superset (n.left hx h) fun _ hy => ite_eq_left hy

lemma germ_right (hx : x ∈ B) (e : x ∈ A → f =ᶠ[𝓝 x] g) :
    n.join f g =ᶠ[𝓝 x] g := by
  by_cases h : x ∈ A
  · exact (n.germ_left h (fun _ => e h)).trans (e h)
  exact mem_of_superset (n.right hx h) fun _ hy => ite_eq_right hy

end Needle

/-! ## Local calculations in patches -/

/-- The label and clock data we work with across the two pieces. -/
def Lit (X : Tab) (u τ : X.N → ℝ) (x : X.N) : Prop :=
  X.h.OpticAt u x ∧ Rises X.N 2 (X.h.optRay u) τ x

section Transfer
variable {X Y : Tab} {u u' τ : X.N → ℝ} {x : X.N}

lemma Lit.congr (h : Lit X u τ x) (e : u' =ᶠ[𝓝 x] u) :
    Lit X u' τ x := by
  refine ⟨h.1.congr rfl e, h.2.1, ?_⟩
  rw [rate, Lor.optRay_congr rfl e]
  exact h.2.2

variable {j : OpenPartialHomeomorph X.N Y.N} {v : Y.N → ℝ} {k : ℕ∞ω}

public lemma optic_pull (hj : X.Copy Y k j) (hx : x ∈ j.source) (hk : 2 ≤ k + 1)
    (h : Y.h.OpticAt v (j x)) :
    X.h.OpticAt (v ∘ j) x :=
  h.pull ((hj.iso.cdAt hx).of_le hk) (hj.iso.det _ hx) (hj.iso.cone _ hx)

lemma optic_push (hj : X.Copy Y k j) (hx : x ∈ j.source) (hk : 2 ≤ k + 1)
    (h : X.h.OpticAt u x) :
    Y.h.OpticAt (u ∘ j.symm) (j x) :=
  optic_pull hj.symm (j.map_source hx) hk (by rwa [j.left_inv hx])

lemma push_ray (hj : X.Copy Y k j) (hx : x ∈ j.source)
    (h : X.h.OpticAt u x) (e : v =ᶠ[𝓝 (j x)] u ∘ j.symm) :
    jac X.N Y.N j x *ᵥ X.h.optRay u x = Y.h.optRay v (j x) := by
  have hv : CdAt Y.N line 1 v (j x) :=
    CdAt.congr_of_eventuallyEq (CdAt.comp _ (by rw [j.left_inv hx]; exact h.cd.of_le (by decide))
      (hj.symm.iso.cdAt_one (j.map_source hx))) e
  have he : u =ᶠ[𝓝 x] v ∘ j := by
    filter_upwards [j.open_source.eventually_mem hx, (j.continuousAt hx).eventually e] with y hy hy'
    exact (hy'.trans (congrArg u (j.left_inv hy))).symm
  rw [Lor.optRay_congr rfl he]
  exact Lor.optRay_pull hv (hj.iso.cdAt_one hx) (hj.iso.det _ hx) (hj.iso.cone _ hx)

lemma push_rate (hj : X.Copy Y k j) (hx : x ∈ j.source)
    (h : X.h.OpticAt u x) (e : v =ᶠ[𝓝 (j x)] u ∘ j.symm)
    {f : Y.N → ℝ} (hf : CdAt Y.N line 1 f (j x)) (he : f ∘ j =ᶠ[𝓝 x] τ) :
    rate Y.N (Y.h.optRay v) f (j x) = rate X.N (X.h.optRay u) τ x := by
  rw [← rate_congr he, rate, rate, jac_comp x hf (hj.iso.cdAt_one hx),
    ← Matrix.mulVec_mulVec, push_ray hj hx h e]

lemma lit_push (hj : X.Copy Y k j) (hx : x ∈ j.source) (hk : 2 ≤ k + 1)
    (h : ∀ᶠ z in 𝓝 x, Lit X u τ z) :
    ∀ᶠ y in 𝓝 (j x), Lit Y (u ∘ j.symm) (τ ∘ j.symm) y := by
  rw [← j.map_nhds_eq hx, eventually_map]
  filter_upwards [j.open_source.eventually_mem hx, h] with z hz hl
  have hc : CdAt Y.N line 2 (τ ∘ j.symm) (j z) :=
    CdAt.comp _ (by rw [j.left_inv hz]; exact hl.2.1)
      ((hj.symm.iso.cdAt (j.map_source hz)).of_le hk)
  refine ⟨optic_push hj hz hk hl.1, hc, ?_⟩
  rw [push_rate hj hz hl.1 (.refl ..) (hc.of_le (by decide)) (τ := τ)]
  · exact hl.2.2
  · exact (j.open_source.eventually_mem hz).mono fun _ ha => congrArg τ (j.left_inv ha)

lemma push_dir (hj : X.Copy Y k j) (hx : x ∈ j.source)
    (hr : Reg Y.N 2) (hk : 2 ≤ k + 1)
    (h : ∀ᶠ z in 𝓝 x, X.h.OpticAt u z) (hd : X.h.DirAt u x)
    (e : v =ᶠ[𝓝 (j x)] u ∘ j.symm) :
    Y.h.DirAt v (j x) := by
  obtain ⟨V, ⟨hX, hc⟩, hv⟩ := hd
  let l (z : X.N) : Tangent X.N := ⟨z, V z⟩
  let W (p : Y.N) := jac X.N Y.N j (j.symm p) *ᵥ V (j.symm p)
  refine ⟨W, ⟨hr, ?_⟩, ?_⟩
  · have h1 : CdAt X.N (Y.N.TM hr) 1 (tangentMap X.N Y.N j ∘ l) x :=
      CdAt.comp _ (CdAt.tangentMap ((hj.iso.cdAt hx).of_le hk) hX hr) hc
    rw [← j.left_inv hx] at h1
    refine (h1.comp _ (hj.symm.iso.cdAt_one (j.map_source hx))).congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.eventually_mem (j.map_source hx)] with p hp
    change (⟨p, W p⟩ : Tangent Y.N) = ⟨j (j.symm p), W p⟩
    rw [j.right_inv hp]
  · rw [← j.map_nhds_eq hx, eventually_map]
    filter_upwards [j.open_source.eventually_mem hx, h, hv,
      (j.continuousAt hx).eventually (eventually_eventually_nhds.mpr e)] with z hz hu hd he
    obtain ⟨c, hc, hd⟩ := hd
    refine ⟨c, hc, ?_⟩
    rw [← push_ray hj hz hu he, hd, Matrix.mulVec_smul]
    simp only [W, j.left_inv hz]

end Transfer

/-! ## Coordinates for the labels and clocks -/

/-- Relabel from far logarithmic time. -/
def re (s : ℝ) := 1 - Real.exp (-s)
lemma re_cd {k : ℕ∞ω} : ContDiff ℝ k re :=
  contDiff_const.sub contDiff_id.neg.exp

lemma re_zero : re 0 = 0 := by simp [re]
lemma re_inc : StrictMono re := Far.SkyChart.strictMono_optical
lemma re_pos {s} (hs : 0 < s) : 0 < re s := re_zero ▸ re_inc hs

lemma re_deriv (s : ℝ) : 0 < deriv re s := by
  have h : HasDerivAt re (Real.exp (-s)) s := by
    simpa using! HasDerivAt.const_sub 1 (hasDerivAt_id' s).neg.exp
  rw [h.deriv]
  exact Real.exp_pos _

lemma re_front {G : RadGraph} {A} {hi} (h : FrontLabel G A hi) :
    FrontLabel G (re ∘ A) (re hi) where
  pos := re_pos h.pos
  radial := by
    let r := h.radial
    refine ⟨le_rfl, (re_cd (k := 0)).continuous.comp r.cont,
      re_inc r.center, ?_, ?_, ?_⟩
    · refine tendsto_atBot_mono ?_ r.tail
      intro x
      exact sub_le_iff_le_add.mpr (by linarith only [Real.add_one_le_exp (-A x)])
    · exact fun hx => re_cd.contDiffAt.comp _ (r.cd (re_inc.le_iff_le.mp hx))
    · intro x hx
      have ha := re_inc.le_iff_le.mp hx
      rw [(((re_cd (k := 1)).differentiable (by decide) (A x)).hasDerivAt.comp_hasFDerivAt x
        ((r.cd ha).differentiableAt (by decide)).hasFDerivAt).fderiv]
      exact mul_neg_of_pos_of_neg (re_deriv _) (r.neg ha)
  zero θ hθ := (congrArg re (h.zero θ hθ)).trans re_zero
  bound := h.bound
  cont := h.cont

lemma re_le (s) : re s ≤ s := by
  rw [re]
  linarith only [Real.add_one_le_exp (-s)]

lemma active {s δ} (h : |re s| < re δ) : |s| < δ :=
  abs_lt.mpr ⟨(neg_le_neg (re_le δ)).trans_lt ((abs_lt.mp h).1.trans_le (re_le s)),
    re_inc.lt_iff_lt.mp (abs_lt.mp h).2⟩

lemma cap_early {s δ} (h : s < -δ) : cap (re δ) (re s) = -re δ :=
  cap_lo ((re_le s).trans (h.le.trans (neg_le_neg (re_le δ))))

variable {c : Canopy} {p : V 4}

def red (c : Canopy) := re ∘ c.side
def blue := re ∘ Far.t
def early (p : V 4) := p 0
def late (c : Canopy) (p : V 4) := (2 + c.G) - p 0

lemma blue_eq (h : sp p ≠ 0) : blue p = Far.u p := by
  rw [blue, Function.comp_apply, re, Far.exp_neg_t h, Far.u]

lemma rate_flat (V : SmoothBranching.V 4 → SmoothBranching.V 4) (f : SmoothBranching.V 4 → ℝ) (p : SmoothBranching.V 4) :
    rate (flat 4) V f p = fderiv ℝ f p (V p) := by
  rw [rate, jac_mulVec]; rfl

lemma d_early (p : V 4) :
    fderiv ℝ early p = ContinuousLinearMap.proj 0 :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).fderiv

lemma cd_early : ContDiff ℝ 2 early := contDiff_apply ..

def out : V 4 := -Pi.single 0 1
lemma out_zero : out 0 = -1 := by simp [out]

public lemma far_optic (h : Far.DN (c.farTab.h.mat p) p) :
    c.farTab.h.OpticAt Far.t p ∧
    ∃ a : ℝ, 0 < a ∧ c.farTab.h.optRay Far.t p = a • (-Pi.single 0 1 : V 4) := by
  let g : Lor (flat 4) := c.farTab.h
  have e : g.optRay Far.t p = -((g.mat p)⁻¹ *ᵥ Far.dt p) :=
    Lor.optRay_flat ..
  let a := (Far.lapse (g.mat p) p)⁻¹
  have ha : 0 < a := inv_pos.mpr h.lapse_pos
  have ea : g.optRay Far.t p = a • out := by
    rw [out, h.single_eq, smul_neg]
    exact e.trans (congrArg Neg.neg (inv_smul_smul₀ h.lapse_pos.ne' _).symm)
  have o : g.OpticAt Far.t p := by
    refine ⟨h.good, (cdAt_iff_contDiffAt (flat 4) line).mpr (Far.contDiffAt_t h.sp_ne),
      ?_, ?_, ?_⟩
    · rw [ea]
      exact Cone.causal.smul h.causal_neg_Y ha.le
    · rw [ea]
      exact smul_ne_zero ha.ne' (fun hz => (neg_ne_zero.mpr one_ne_zero)
        (out_zero.symm.trans (congrFun hz 0)))
    · rw [e, bil_neg_neg]
      exact (h.toLorentz.bil_raise ..).trans h.null_t
  exact ⟨o, a, ha, ea⟩

lemma far_ray (h : Far.DN (c.farTab.h.mat p) p) :
    Lit c.farTab blue (late c) p ∧
      ∃ a : ℝ, 0 < a ∧ c.farTab.h.optRay blue p = a • out := by
  let g : Lor (flat 4) := c.farTab.h
  obtain ⟨o, a, ha, ea⟩ := far_optic h
  change g.OpticAt _ _ at o
  change g.optRay Far.t p = a • out at ea
  let b := deriv re (Far.t p) * a
  have hb : 0 < b := mul_pos (re_deriv _) ha
  have eb : g.optRay blue p = b • out := by
    rw [blue, g.optRay_reparam (o.cd.of_le (by decide)) re_cd.contDiffAt,
      ea, smul_smul]
  refine ⟨⟨o.reparam re_cd.contDiffAt (re_deriv _),
    (cdAt_iff_contDiffAt (flat 4) line).mpr
      (contDiff_const.sub cd_early).contDiffAt, ?_⟩, b, hb, eb⟩
  change 0 < rate (flat 4) (g.optRay blue) (fun p => (2 + c.G) - early p) p
  rw [rate_flat, fderiv_const_sub, d_early, eb]
  change 0 < -(b * out 0)
  simpa only [out_zero, mul_neg_one, neg_neg]

lemma far_dir (h : ∀ᶠ z in 𝓝 p, Far.DN (c.farTab.h.mat z) z) :
    c.farTab.h.DirAt blue p := by
  refine ⟨fun _ => out, ⟨reg_flat, ?_⟩, h.mono fun _ hz => (far_ray hz).2⟩
  refine cdAt_tangent_iff.mpr ⟨(cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr contDiffAt_id,
    fun _ _ => ?_⟩
  change CdAt (flat 4) (flat 4) 1 (fun q => jac (flat 4) (flat 4) id q *ᵥ out) p
  refine CdAt.congr_of_eventuallyEq (show CdAt (flat 4) (flat 4) 1 (fun _ => out) p from cdAt_const)
    (.of_forall fun q => ?_)
  exact (congrArg (· *ᵥ out) (jac_id (x := q))).trans (Matrix.one_mulVec _)

lemma terminal_rate (hG : 0 < c.G) (hc : 0 < c.len)
    (h : Far.DN (c.farTab.h.mat p) p) (hp : p 0 = 0) :
    rate (flat 4) (c.farTab.h.optRay blue) c.farTab.Ω p < 0 := by
  obtain ⟨a, ha, he⟩ := (far_ray h).2
  have ef : c.farTab.Ω =ᶠ[𝓝 p] c.len⁻¹ • Far.y := by
    filter_upwards [Far.tab_face (h := c.h) hG hc hp] with z hz
    exact hz.2.trans (div_eq_inv_mul ..)
  erw [rate_congr ef, rate_flat, fderiv_const_smul_field, he, map_smul]
  change a * (c.len⁻¹ * fderiv ℝ Far.y p out) < 0
  rw [out, map_neg, show fderiv ℝ Far.y p _ = _ from Far.dy_zero h.sp_ne]
  exact mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg (inv_pos.mpr hc)
    (neg_neg_of_pos (Real.exp_pos _)))

/-! ## Compatibility at the gate -/

/-- Fix the ingredients for the argument. -/
structure Board (L : Layout) (c : Canopy) (t : Trim) (G : RadGraph) (δ : ℝ) where
  k : ℕ
  gi : Metric
  ge : Metric
  d : Data
  h : L.Ok k gi ge t c d
  opt : OptCut G c.m c.Z t c.side c.last δ
  n : Needle (L.roof.inner c).W (L.roof.outer c).W

-- Labels and clocks transferred onto ambient patches.

def rm (L : Layout) (c : Canopy) := red c ∘ L.roof.mid.symm
def bm (L : Layout) := blue ∘ L.roof.far.symm
def em (L : Layout) := early ∘ L.roof.mid.symm
def lm (L : Layout) (c : Canopy) := late c ∘ L.roof.far.symm

namespace Board
open SmoothBranching.Extensions
variable {L : Layout} {G : RadGraph} {δ : ℝ} {t : Trim}
variable (b : Board L c t G δ)
include b

lemma pos : 0 < re δ := re_pos b.opt.pos
lemma lt : re δ < re c.last := re_inc b.opt.small

lemma rm_mid (hp : p ∈ c.mid.W) : rm L c (L.roof.mid p) = red c p :=
  congrArg (red c) (L.roof.mid.left_inv (b.h.placed.mid.source hp))

lemma bm_far (hp : p ∈ c.far.W) : bm L (L.roof.far p) = blue p :=
  congrArg blue (L.roof.far.left_inv (b.h.placed.far.source hp))

lemma bridge_mem (hp : p ∈ c.mid.exit) : c.bridge p ∈ c.far.W :=
  b.h.canopy.far_entry (b.h.canopy.maps hp)

lemma seam_value (hp : p ∈ c.mid.exit) :
    cap (re δ) (red c p) = cap (re δ) (bm L (L.roof.mid p)) := by
  rw [b.h.placed.match_eq hp, b.bm_far (b.bridge_mem hp)]
  obtain ⟨z, rfl⟩ : ∃ z, p = tx 1 z := ⟨sp p, by rw [← hp.1, tx_sp]⟩
  rw [(b.h.canopy.joins z hp.2).gate.self_of_nhds]
  change cap _ (re (c.side _)) = cap _ (re (Far.t _))
  rw [Middle.t_eq_L, sp_tx]
  rcases b.opt.gate z hp.2 with e | h
  · rw [e]
  exact (cap_early h.1).trans (cap_early h.2).symm

lemma agree {x} (hm : x ∈ (L.roof.inner c).W) (hf : x ∈ (L.roof.outer c).W) :
    cap (re δ) (rm L c x) = cap (re δ) (bm L x) := by
  obtain ⟨p, hp, rfl⟩ := hm
  rw [b.rm_mid hp]
  exact b.seam_value (b.h.placed.exit hp hf)

lemma high : (2 : ℕ∞ω) ≤ b.k := by
  exact_mod_cast (le_trans (by decide) b.h.high : 2 ≤ _)

lemma ok2 : (2 : ℕ∞ω) ≤ b.k + 1 := b.high.trans le_self_add

lemma red_lit (hp : p ∈ c.mid.W) (ha : |red c p| < re δ) :
    ∀ᶠ z in 𝓝 p, Lit c.midTab (red c) early z := by
  have hs : |c.side p| ≤ δ := (active ha).le
  filter_upwards [b.opt.optical p hp.1 hs, (b.opt.cd p hp.1 hs).eventually (by decide),
    b.h.canopy.vac p hp] with z ho hc hv
  have h := (Lor.opticAt_iff_optical hv.sliced).mpr ⟨hc, ho⟩
  have hu : (Lor.ofSlice c.m).OpticAt (red c) z :=
    h.reparam re_cd.contDiffAt (re_deriv _)
  refine ⟨hu, (cdAt_iff_contDiffAt (flat 4) line).mpr cd_early.contDiffAt, ?_⟩
  change 0 < rate (flat 4) _ early z
  erw [rate_flat, d_early]
  exact hv.sliced.causal_pos hu.causal hu.ne

lemma rm_lit {x} (hm : x ∈ (L.roof.inner c).W) (ha : |rm L c x| < re δ) :
    ∀ᶠ y in 𝓝 x, Lit L.Y (rm L c) (em L) y := by
  obtain ⟨p, hp, rfl⟩ := hm
  rw [b.rm_mid hp] at ha
  let w := b.h.placed.mid
  exact lit_push w.toCopy (w.source hp) b.ok2 (b.red_lit hp ha)

open scoped Matrix.Norms.Elementwise in
lemma solution (hp : p ∈ c.mid.W) {u : L.Y.N → ℝ}
    (hu : ∀ᶠ y in 𝓝 (L.roof.mid p), L.Y.h.OpticAt u y) :
    Eikonal.Solution c.m (u ∘ L.roof.mid) p := by
  let w := b.h.placed.mid
  have hs := w.source hp
  have hv := b.h.canopy.vac p hp
  have h : ∀ᶠ z in 𝓝 p,
      ContDiffAt ℝ 2 (u ∘ L.roof.mid) z ∧ Bichar.Optical c.m (u ∘ L.roof.mid) z := by
    filter_upwards [L.roof.mid.open_source.eventually_mem hs,
      (L.roof.mid.continuousAt hs).eventually hu, hv] with z hz hz' hv
    exact (Lor.opticAt_iff_optical hv.sliced).mp (optic_pull w.toCopy hz b.ok2 hz')
  exact ⟨⟨hv.self_of_nhds.cd.of_le b.high, hv.mono fun _ hz => hz.sliced⟩,
    h.self_of_nhds.1, h.mono fun _ hz => hz.2⟩

lemma dn [Far.FrameAPI] (hp : p ∈ c.far.W) :
    ∀ᶠ z in 𝓝 p, Far.DN (c.farTab.h.mat z) z :=
  b.h.canopy.ready.dn b.h.canopy.len_pos p hp

lemma bm_lit [Far.FrameAPI] {x} (hf : x ∈ (L.roof.outer c).W) :
    ∀ᶠ y in 𝓝 x, Lit L.Y (bm L) (lm L c) y := by
  obtain ⟨p, hp, rfl⟩ := hf
  let w := b.h.placed.far
  exact lit_push w.toCopy (w.source hp) b.ok2 ((b.dn hp).mono fun _ hz => (far_ray hz).1)

lemma seam_germ [Eikonal.API] [Far.FrameAPI] {x}
    (hm : x ∈ (L.roof.inner c).W) (hf : x ∈ (L.roof.outer c).W)
    (ha : |rm L c x| < re δ) :
    rm L c =ᶠ[𝓝 x] bm L := by
  have hr := b.rm_lit hm ha
  have hb := b.bm_lit hf
  obtain ⟨p, hp, rfl⟩ := hm
  have he := b.h.placed.exit hp hf
  obtain ⟨z, rfl⟩ : ∃ z, p = tx 1 z := ⟨sp p, by rw [← he.1, tx_sp]⟩
  rw [← L.roof.mid.map_nhds_eq (b.h.placed.mid.source hp)]
  exact (Eikonal.API.unique
    (b.solution hp (hr.mono fun _ hz => hz.1))
    (b.solution hp (hb.mono fun _ hz => hz.1))
    (by
      rw [b.rm_mid hp] at ha
      have hr' : ContinuousAt (red c ∘ tx 1) z :=
        ((b.red_lit hp ha).self_of_nhds.1.cd.continuousAt).comp
          (continuous_const.tx continuous_id).continuousAt
      filter_upwards [hr'.abs.eventually (gt_mem_nhds ha)] with y hy
      have he : tx 1 y ∈ c.mid.exit :=
        ⟨rfl, (abs_lt.mp (active hy)).2.le.trans b.opt.small.le⟩
      exact (b.rm_mid (c.mid_exit he)).trans (cap_active hy (b.seam_value he))
    ) : rm L c ∘ L.roof.mid =ᶠ[𝓝 (tx 1 z)] bm L ∘ L.roof.mid)

/-! ## One label -/

def label : L.Y.N → ℝ := b.n.join (cap (re δ) ∘ rm L c) (cap (re δ) ∘ bm L)

variable {x : L.Y.N}

lemma label_left (hx : x ∈ (L.roof.inner c).W) :
    b.label x = cap (re δ) (rm L c x) :=
  b.n.value_left hx (b.agree hx)

lemma label_right (hx : x ∈ (L.roof.outer c).W) :
    b.label x = cap (re δ) (bm L x) :=
  b.n.value_right hx fun hm => b.agree hm hx

lemma label_mid (hp : p ∈ c.mid.W) :
    b.label (L.roof.mid p) = cap (re δ) (red c p) := by
  rw [b.label_left ⟨p, hp, rfl⟩, b.rm_mid hp]

lemma label_far (hp : p ∈ c.far.W) :
    b.label (L.roof.far p) = cap (re δ) (blue p) := by
  rw [b.label_right ⟨p, hp, rfl⟩, b.bm_far hp]

lemma active_left (hx : x ∈ (L.roof.inner c).W) (ha : |b.label x| < re δ) :
    |rm L c x| < re δ := by rwa [b.label_left hx, abs_cap_lt_iff] at ha

lemma active_right (hx : x ∈ (L.roof.outer c).W) (ha : |b.label x| < re δ) :
    |bm L x| < re δ := by rwa [b.label_right hx, abs_cap_lt_iff] at ha

lemma cont : ContinuousOn b.label (L.roof.core c) := by
  have r := (re_cd (k := 0)).continuous
  have aux {j : OpenPartialHomeomorph (V 4) L.Y.N} {s} {f : V 4 → ℝ}
      (hs : s ⊆ j.source) (hc : ContinuousOn f s)
      (e : EqOn b.label (cap (re δ) ∘ (f ∘ j.symm)) (j '' s)) :
      ContinuousOn b.label (j '' s) := by
    have ht : j '' s ⊆ j.target := (j.mapsTo.mono_left hs).image_subset
    have h : MapsTo j.symm (j '' s) s := by
      rintro _ ⟨p, hp, rfl⟩
      rwa [j.left_inv (hs hp)]
    exact ((continuous_cap _).comp_continuousOn
      (hc.comp (j.continuousOn_symm.mono ht) h)).congr e
  have hr : ContinuousOn (red c) c.mid.W :=
    r.comp_continuousOn (b.h.canopy.cont.mono fun _ hp => hp.1)
  have hb : ContinuousOn blue c.far.W :=
    r.comp_continuousOn fun _ hp =>
      (Far.contDiffAt_t (k := 0) hp.1).continuousAt.continuousWithinAt
  let m := b.h.placed.mid
  let f := b.h.placed.far
  exact (aux m.source hr (fun _ => b.label_left)).union_of_isClosed
    (aux f.source hb (fun _ => b.label_right)) m.closed f.closed

def band := (L.outline c).paint b.label (re δ / 2)

lemma active_label (hx : x ∈ b.band) : |b.label x| < re δ :=
  hx.2.trans_lt (half_lt_self b.pos)

lemma compact : IsCompact b.band := by
  have hm := b.opt.compact
  have hf := (isCompact_Icc (a := 0) (b := c.G) |>.prod
    (isCompact_rad_le (n := 3) (Real.exp δ))).image (continuous_fst.tx continuous_snd)
  have hmm := (hm.inter_right b.h.canopy.closed_mid).image_of_continuousOn
    (L.roof.mid.continuousOn.mono fun _ hp => b.h.placed.mid.source hp.2)
  have hff := (hf.inter_right c.closed_far).image_of_continuousOn
    (L.roof.far.continuousOn.mono fun _ hp => b.h.placed.far.source hp.2)
  have hcl : IsClosed b.band :=
    b.cont.abs.preimage_isClosed_of_isClosed b.h.placed.closed isClosed_Iic
  refine (hmm.union hff).of_isClosed_subset hcl (fun x hx => ?_)
  have ha := b.active_label hx
  rcases hx.1 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [b.label_mid hp, abs_cap_lt_iff] at ha
    exact Or.inl ⟨p, ⟨⟨hp.1, (active ha).le⟩, hp⟩, rfl⟩
  · rw [b.label_far hp, abs_cap_lt_iff] at ha
    have ht := (abs_lt.mp (active ha)).1
    have hr : rad (sp p) ≤ Real.exp δ := by
      rw [← Far.exp_neg_t hp.1]
      exact Real.exp_le_exp.mpr (neg_le.mp ht.le)
    exact Or.inr ⟨p, ⟨⟨(p 0, sp p), ⟨hp.2.1, hr⟩, tx_sp _⟩, hp⟩, rfl⟩

lemma mem_D (hx : x ∈ L.roof.core c) (ha : b.label x < re δ) :
    x ∈ (L.world c t).D := by
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [b.label_mid hp, cap_rim b.pos] at ha
    exact (b.h.mid_D hp).mpr ⟨hp.1, re_inc.lt_iff_lt.mp (ha.trans b.lt)⟩
  · rw [b.label_far hp, cap_rim b.pos] at ha
    exact (b.h.far_D hp).mpr ⟨hp.1, hp.2.1, re_inc.lt_iff_lt.mp (ha.trans b.lt)⟩

lemma local_mem (hx : x ∈ b.band) :
    ∀ᶠ y in 𝓝 x, y ∈ (L.world c t).D ↔ 0 ≤ L.Y.Ω y :=
  ((b.h.completed.framePatch b.h.canopy.G_pos).local_mem _
    (b.mem_D hx.1 (abs_lt.mp (b.active_label hx)).2)).mono fun _ hy => hy.1

section
variable [Eikonal.API] [Far.FrameAPI]

lemma germ_left (hm : x ∈ (L.roof.inner c).W) (hx : x ∈ b.band) :
    b.label =ᶠ[𝓝 x] rm L c := by
  have ha := b.active_left hm (b.active_label hx)
  refine (b.n.germ_left hm (fun hf =>
    (b.seam_germ hm hf ha).fun_comp (cap (re δ)))).trans ?_
  have hc := (b.rm_lit hm ha).self_of_nhds.1.cd.continuousAt
  exact (hc.abs.eventually (ge_mem_nhds ha)).mono fun _ hy => cap_eq hy

lemma germ_right (hf : x ∈ (L.roof.outer c).W) (hx : x ∈ b.band) :
    b.label =ᶠ[𝓝 x] bm L := by
  refine (b.n.germ_right hf (fun hm =>
    (b.seam_germ hm hf (b.active_left hm (b.active_label hx))).fun_comp (cap (re δ)))).trans ?_
  have ha := b.active_right hf (b.active_label hx)
  have hc := (b.bm_lit hf).self_of_nhds.1.cd.continuousAt
  exact (hc.abs.eventually (ge_mem_nhds ha)).mono fun _ hy => cap_eq hy

lemma lit_left (hm : x ∈ (L.roof.inner c).W) (hx : x ∈ b.band) :
    ∀ᶠ y in 𝓝 x, Lit L.Y b.label (em L) y := by
  filter_upwards [b.rm_lit hm (b.active_left hm (b.active_label hx)),
    eventually_eventually_nhds.mpr (b.germ_left hm hx)] with y h e
  exact h.congr e

lemma lit_right (hf : x ∈ (L.roof.outer c).W) (hx : x ∈ b.band) :
    ∀ᶠ y in 𝓝 x, Lit L.Y b.label (lm L c) y := by
  filter_upwards [b.bm_lit hf,
    eventually_eventually_nhds.mpr (b.germ_right hf hx)] with y h e
  exact h.congr e

lemma optical (hx : x ∈ b.band) :
    ∀ᶠ y in 𝓝 x, L.Y.h.OpticAt b.label y := by
  rcases hx.1 with hm | hf
  · exact (b.lit_left hm hx).mono fun _ h => h.1
  · exact (b.lit_right hf hx).mono fun _ h => h.1

lemma terminal (hx : x ∈ b.band) (hz : L.Y.Ω x = 0) :
    CdAt L.Y.N line 2 L.Y.Ω x ∧
    rate L.Y.N (L.Y.h.optRay b.label) L.Y.Ω x < 0 ∧
    L.Y.h.DirAt b.label x := by
  let q := b.h.completed
  have hm := b.mem_D hx.1 (abs_lt.mp (b.active_label hx)).2
  obtain ⟨p, hp, rfl⟩ := q.face.symm.subset (show x ∈ _ from ⟨hm,
    fun h => (q.region.subset h).2.ne' hz⟩)
  have hp' := Far.face_subset_core b.h.canopy.G_pos hp
  have hs := b.h.placed.far.source hp'
  have j := b.h.placed.far.toCopy
  have e := b.germ_right ⟨p, hp', rfl⟩ hx
  have hd := b.dn hp'
  have ho := hd.mono fun _ h => (far_ray h).1.1
  have hΩ := q.ok.cd (L.roof.far p) (mem_univ _)
  refine ⟨hΩ, ?_, push_dir j hs (q.ok.reg.of_le b.ok2) b.ok2 ho (far_dir hd) e⟩
  refine (push_rate j hs ho.self_of_nhds e (hΩ.of_le (by decide))
    ((L.roof.far.open_source.eventually_mem hs).mono fun _ hw => j.omega _ hw)).trans_lt ?_
  exact terminal_rate b.h.canopy.G_pos b.h.canopy.len_pos hd.self_of_nhds hp.2.1

end

/-! ## Changing clocks in a collar -/

lemma lm_gt (hf : x ∈ (L.roof.outer c).W) : 1 < lm L c x := by
  obtain ⟨p, hp, rfl⟩ := hf
  rw [lm, Function.comp_apply, L.roof.far.left_inv (b.h.placed.far.source hp), late]
  linarith only [hp.2.1.2]

lemma em_mid (hp : p ∈ c.mid.W) : em L (L.roof.mid p) = p 0 :=
  congrArg early (L.roof.mid.left_inv (b.h.placed.mid.source hp))

lemma em_mem (hm : x ∈ (L.roof.inner c).W) :
    em L x ∈ Icc 0 1 := by
  obtain ⟨p, hp, rfl⟩ := hm
  rw [b.em_mid hp]
  exact hp.1

lemma em_zero (hm : x ∈ (L.roof.inner c).W) :
    em L x = 0 ↔ x ∈ (L.roof.inner c).entry := by
  constructor
  · obtain ⟨p, hp, rfl⟩ := hm
    rw [b.em_mid hp]
    exact fun e => ⟨p, ⟨e, hp.2⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (b.em_mid (c.mid_entry hp)).trans hp.1

lemma em_one (hm : x ∈ (L.roof.inner c).W) :
    em L x = 1 ↔ x ∈ (L.roof.outer c).W := by
  obtain ⟨p, hp, rfl⟩ := hm
  rw [b.em_mid hp]
  refine ⟨fun e => ?_, fun hf => (b.h.placed.exit hp hf).1⟩
  have he : p ∈ c.mid.exit := ⟨e, hp.2⟩
  exact ⟨_, b.bridge_mem he, (b.h.placed.match_eq he).symm⟩

variable [Eikonal.API] [Far.FrameAPI]

/-- The late clock works even on the middle side,
in a collar along the overlap. -/
lemma collar : ∃ a ∈ Ioo (0 : ℝ) 1, ∀ x ∈ b.band, x ∈ (L.roof.inner c).W → a ≤ em L x →
    Lit L.Y b.label (lm L c) x ∧ 1 < lm L c x := by
  let S := {x | Lit L.Y b.label (lm L c) x ∧ 1 < lm L c x}
  let K := (b.band ∩ (L.roof.inner c).W) ∩ (interior S)ᶜ
  have hc : IsCompact K := (b.compact.inter_right b.h.placed.mid.closed).inter_right
    isOpen_interior.isClosed_compl
  have hc' : IsClosed (em L '' K) :=
    (hc.image_of_continuousOn fun _ hx =>
      (b.lit_left hx.1.2 hx.1.1).self_of_nhds.2.1.continuousAt.continuousWithinAt).isClosed
  have hn : (1 : ℝ) ∈ (em L '' K)ᶜ := by
    rintro ⟨x, ⟨⟨hx, hm⟩, ho⟩, he⟩
    have hf := (b.em_one hm).mp he
    have h := b.lit_right hf hx
    exact ho (mem_interior_iff_mem_nhds.mpr (h.and
      (h.self_of_nhds.2.1.continuousAt.eventually (lt_mem_nhds (b.lm_gt hf)))))
  obtain ⟨a, ha, hs⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp
    (mem_nhdsWithin_of_mem_nhds
      (inter_mem (Ioi_mem_nhds zero_lt_one) (hc'.isOpen_compl.mem_nhds hn)))
  obtain ⟨a', ha', hlt⟩ := exists_between (show a < _ from ha)
  refine ⟨a', ⟨(hs ⟨ha', hlt.le⟩).1, hlt⟩, fun x hx hm he => ?_⟩
  refine interior_subset (s := S) (by_contra fun hn' => ?_)
  exact (hs ⟨ha'.trans_le he, (b.em_mem hm).2⟩).2 ⟨x, ⟨⟨hx, hm⟩, hn'⟩, rfl⟩

lemma clock : ∃ τ, ∀ x ∈ b.band,
    Rises L.Y.N 2 (L.Y.h.optRay b.label) τ x ∧ 0 ≤ τ x ∧
      (τ x = 0 ↔ x ∈ (L.roof.inner c).entry) := by
  obtain ⟨a, ⟨ha0, ha⟩, hgood⟩ := b.collar
  obtain ⟨a', haa, ha'⟩ := exists_between ha
  let f := blend (em L) (lm L c) (em L) a a'
  let τ := b.n.join f (lm L c)
  refine ⟨τ, fun x hx => ?_⟩
  have he : x ∈ (L.roof.inner c).W → x ∈ (L.roof.outer c).W → f =ᶠ[𝓝 x] lm L c :=
    fun hm hf => blend_right _ _ (b.lit_left hm hx).self_of_nhds.2.1.continuousAt
      (ha'.trans_eq ((b.em_one hm).mpr hf).symm) haa
  rcases hx.1 with hm | hf
  · have e : τ =ᶠ[𝓝 x] f := b.n.germ_left hm (he hm)
    have hel := (b.lit_left hm hx).self_of_nhds.2
    rw [← b.em_zero hm]
    rcases lt_or_ge (em L x) a with h | h
    · have e' := e.trans (blend_left _ _ hel.1.continuousAt h haa)
      rw [e'.eq_of_nhds]
      exact ⟨hel.congr e', (b.em_mem hm).1, Iff.rfl⟩
    · obtain ⟨hl, hg⟩ := hgood x hx hm h
      have hp := ha0.trans_le h
      have ht : 0 < τ x :=
        e.eq_of_nhds.symm ▸ blend_gt hp (zero_lt_one.trans hg)
      exact ⟨(rises_blend (by decide) (by decide) haa
        ((b.em_mem hm).2.trans hg.le) hel hl.2 hel).congr e,
        ht.le, iff_of_false ht.ne' hp.ne'⟩
  · have e : τ =ᶠ[𝓝 x] lm L c := b.n.germ_right hf (fun hm => he hm hf)
    have ht : 0 < τ x := e.eq_of_nhds.symm ▸ zero_lt_one.trans (b.lm_gt hf)
    refine ⟨(b.lit_right hf hx).self_of_nhds.2.congr e, ht.le, iff_of_false ht.ne' ?_⟩
    rw [Roof.entry_eq]
    rintro ⟨z, hz, rfl⟩
    exact b.h.placed.mark_notMem hz hf

lemma brush :
    ∃ τ, (L.outline c).Brush 2 t G b.label τ (re δ) := by
  obtain ⟨τ, hc⟩ := b.clock
  refine ⟨τ, b.pos, b.opt.covers, b.cont, ?_, fun _ => b.mem_D, b.compact, fun _ => b.optical,
    fun x hx => (hc x hx).1.1, fun x hx => (hc x hx).2, fun x hx => (hc x hx).1.2,
    fun _ => b.local_mem, fun _ => b.terminal⟩
  refine ⟨_, _, re_front b.opt.front, fun z hz => ?_⟩
  have hs : z ∈ c.start := b.h.start.symm ▸ hz.1
  change cap _ (b.label (L.base.mark z)) = _
  rw [← b.h.match_eq hs, Roof.mark, Function.comp_apply, b.label_mid (c.start_maps hs),
    cap_cap le_rfl]
  rfl

end Board
end Stroke

open Stroke

public theorem strokes [Eikonal.API] [Far.FrameAPI] [BrushAPI] : Strokes where
  strip {k gi ge t c d L G δ} h opt := by
    obtain ⟨n⟩ := needle h.placed.mid.closed h.placed.far.closed
    let b : Board L c t G δ := ⟨k, gi, ge, d, h, opt, n⟩
    obtain ⟨τ, hb⟩ := b.brush
    obtain ⟨ε, ⟨s, hε, hu, ⟨F, eF, hs⟩, ht⟩, hsmall⟩ :=
      ((hb.launch le_rfl h.flat.outline h.ready.toFrame).and
        (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds b.pos))).exists
    subst ε
    have far (p) (hp : p ∈ c.far.W) :
        s.u (L.roof.far p) = cap s.ε (Far.u p) := by
      rw [hu _ (Or.inr ⟨p, hp, rfl⟩), b.label_far hp, cap_cap hsmall, blue_eq hp.1]
    refine ⟨s, ?_, ht, ?_, far⟩
    · refine { hs with
        transverse := ?_
        top := lt_of_le_of_lt hsmall b.lt
        label_scri := ?_ }
      · intro p hp h1
        have e : (L.sky c).Ω = F.Ω := eF.symm
        rw [e]
        exact hs.transverse p hp h1
      · intro p hp
        obtain ⟨x, hx, he, hj⟩ := Far.sky_label hp
        exact (congrArg s.u hj).trans
          ((far x (Far.face_subset_core h.canopy.G_pos hx)).trans (congrArg (cap s.ε) he))
    · intro p hp
      rw [hu _ (Or.inl ⟨p, hp, rfl⟩), b.label_mid hp, cap_cap hsmall]
      rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.strokes

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
