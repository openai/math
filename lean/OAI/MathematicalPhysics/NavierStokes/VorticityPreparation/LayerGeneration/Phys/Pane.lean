module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.CoarseNormsAndExternalFields
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.PhysicalEstimatesForReading
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Transcript
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.Spires
import OAI.Analysis.NormEstimates.Triangle

/-!
# Longitude correction along a chart

We cut the longitude source and the pre-inversion state using a
common mask, one in the working regions.

Interface: forming plots with `Pane.bind`, updating label longitude
by the transported correction on the chart. Globally invert thanks to
a cutoff and the `Snug` estimates. Obtain `Good.works` (including the
patch equations, to which we'll apply graph theory elsewhere). We
also set up the longitude PDE in slow regime here. The key smallness
premise on velocity / velocity derivative meshes with the unwind
bootstrap; the longitude evolution step doesn't itself need sharp
spectral estimates on the segment. (At the checkpoint b, restarting
does use spectral separation estimates from the *previous* segment.)
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open VortexLayer

/-- One chart of the rigging and a choice of regime.
For the slow regime, we can use a longitude correction rather than
keeping the fixed flat vertical coordinate. -/
structure Pane (d : Rigging) (fast : Bool) where
  flat : Flat
  F : ℝ → R3 → R3
  stop : ℝ

namespace Pane

variable {d : Rigging} {a : Bool} (p : Pane d a)

def q := d.frame (p.flat.chart d.R p.F) a

@[trop_rule] lemma R_eq (t) : p.q.R t = d.R t := rfl

/-- Working region; strictly inside mask = 1. -/
def S := {x | 0.1 ≤ p.flat.hot x}

def I := Icc release p.stop

def fire := d.fire p.flat p.q.toChart

/-- Label cutoff; time-independent. -/
def mask (x : R3) := Real.smoothTransition (100 * p.flat.hot x - 5)

/-- Central continuing chart. -/
def central (d : Rigging) (a : Bool) : Pane d a :=
  ⟨d.n.T, d.T.F, d.f⟩

/-- Umbrella chart; also contains wings. -/
def outer (d : Rigging) (a : Bool) : Pane d a :=
  ⟨d.n.U, d.U.F, d.s⟩

structure Good : Prop extends ok : d.OK where
  deck : d.Deck p.flat p.q.toChart p.I
  stop : p.stop ∈ Icc release d.f

lemma good_central (h : d.OK) : (central d a).Good := ⟨h, h.chartT, h.rf, le_rfl⟩

lemma good_outer (h : d.OK) : (outer d a).Good := ⟨h, h.chartU, h.rs, h.sf⟩

variable {p} {x : R3} {t : ℝ}

lemma shut (hx : p.flat.hot x ≤ 0.05) : p.mask x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hx])

lemma bright (hx : 0.06 ≤ p.flat.hot x) : p.mask x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])

lemma mask_bound (p : Pane d a) (x : R3) : |p.mask x| ≤ 1 := by
  rw [mask, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma mem (hx : x ∈ p.S) : 0.1 ≤ p.flat.hot x := hx

lemma warmup {r} (hx : x ∈ p.S) (lo : r ≤ 0.1 := by norm_num) : r ≤ p.flat.hot x :=
  lo.trans (Pane.mem hx)

namespace Good
variable (h : p.Good)
include h

lemma full : p.I ⊆ Icc release d.f :=
  Icc_subset_Icc_right h.stop.2

lemma dry : LP.Wick.Dry d p.flat p.q.toChart p.I :=
  ⟨h.deck, h.coarse, convex_Icc .., fun _ ht => LP.r_cap h.ok _ (h.full ht)⟩

lemma range (ht : t ∈ p.I) :
    d.p.tierBudget 179000 ≤ d.R t ∧ d.R t ≤ d.p.tierBudget 251000 := by
  refine ⟨?_, h.dry.cap _ ht⟩
  rcases le_total t d.g with e | e
  · payfund [(h.r_fast ⟨ht.1, e⟩).1]
  · payfund [(h.r_slow ⟨e, (h.full ht).2⟩).1]

lemma Rpos (ht : t ∈ p.I) : 0 < p.q.R t := h.deck.clock.pos ht

lemma k0 : 0 < p.q.q0 ∧ 0 < p.q.m0 := by
  change 0 < d.Q⁻¹ ∧ 0 < d.p.a / d.Sc ^ 2
  constructor <;> payfund [h.pitch, h.q]

lemma factors (ht : t ∈ p.I) : let K := d.p.tierBudget 251200
    (K⁻¹ ≤ p.q.k t ∧ p.q.k t ≤ K) ∧ (K⁻¹ ≤ p.q.m t ∧ p.q.m t ≤ K) ∧
      (K⁻¹ ≤ p.q.c t ∧ p.q.c t ≤ K) := by
  have pq : p.q.q0 = d.Q⁻¹ := rfl
  have pm : p.q.m0 = d.p.a / d.Sc ^ 2 := rfl
  simp only [Frame.k, Frame.m, Frame.c, pq, pm]
  split
  · constructor
    · constructor <;> payfund [h.q, h.pitch]
    constructor
    · constructor <;> payfund [h.pitch]
    constructor <;> payfund []
  · simp only [and_self_left]
    constructor <;> constructor <;> payfund [h.range ht]

lemma k_pos (ht : t ∈ p.I) : 0 < p.q.k t := by payfund [(h.factors ht).1]

lemma c_pos (ht : t ∈ p.I) : 0 < p.q.c t := by payfund [(h.factors ht).2.2]

lemma domain (hx : 0 < p.flat.hot x) : x ∈ p.q.dom :=
  h.deck.hot _ hx

lemma inside (hx : x ∈ p.S) : x ∈ p.q.dom :=
  h.domain (lt_of_lt_of_le (by norm_num) (Pane.mem hx))

lemma periodic : ZPer p.q.per p.mask :=
  fun x => by rw [mask, mask, h.deck.hot_per]

variable {n : ℕ}

private lemma radii (ht : t ∈ p.I) :
    1 ≤ p.flat.r ∧ 1 ≤ p.q.R t ∧ p.flat.r ≤ p.q.R t :=
  ⟨h.deck.one, h.deck.clock.one _ ht, h.deck.depth _ ht⟩

/-! Axes estimates and their unit-length versions. -/

lemma axes_mask (ht : t ∈ p.I) (x) :
    JetBoundAt n 2 (d.p.tierBudget 112000 * p.q.R t)⁻¹
      (fun z => p.mask (x + p.q.ax t z)) 0 36 := by
  have j := ((h.deck.axes_jet n t ht x).const_smul (100 : ℝ)).sub (JetBoundAt.const (5 : ℝ))
  apply (jetAt_smoothTransition _).comp' j.smooth
  refine (j.taper ?_ ?_).trans ?_ <;> payfund [h.radii ht]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : R3 → E} {r A : ℝ}

private lemma unaxes (ht : t ∈ p.I)
    (hf : JetBoundAt n 2 (d.p.tierBudget 112000 * p.q.R t)⁻¹
      (fun z => f (x + p.q.ax t z)) 0 A) :
    JetBoundAt n 2 (d.p.tierBudget 112000 * p.q.R t ^ 3)⁻¹ f x A :=
  h.deck.chart.from_axis ht hf (by payfund [h.Rpos ht]) (by payfund [h.Rpos ht])

lemma mask_jet (ht : t ∈ p.I) :
    JetBoundOn n 2 (d.p.tierBudget 112000 * p.q.R t ^ 3)⁻¹ p.mask univ 36 :=
  fun x _ => h.unaxes ht (h.axes_mask ht x)

private lemma crude (w : Weight d.p n) (ht : t ∈ p.I)
    (hf : JetBoundAt n 2 r (fun z => f (x + p.q.ax t z)) 0 A)
    (hr : (d.p.tierBudget 112000 * p.q.R t)⁻¹ ≤ r) (ha : A ≤ d.p.tierBudget 112000) :
    JetBoundAt n 1 1 f x (d.p.tierBudget 252000) := by
  refine (w.unitAt (h.unaxes ht ((hf.shrink hr).weaken ha)) 251100 251200 ?_ ?_).weaken ?_
  all_goals payfund [h.range ht]

lemma high_mask (w : Weight d.p n) :
    JetBoundOn n 1 1 p.mask univ (d.p.tierBudget 252000) :=
  have ht := right_mem_Icc.mpr h.stop.1
  fun x _ => h.crude w ht (h.axes_mask ht x) le_rfl (by payfund [])

lemma high_F (w : Weight d.p n) (ht : t ∈ p.I) :
    JetBoundOn n 1 1 (p.q.F t) p.q.dom (d.p.tierBudget 252000) :=
  fun _ hx => h.crude w ht (h.deck.chart.gev _ ht _ hx n)
    (by payfund [h.range ht]) (by payfund [])

lemma high_L (w : Weight d.p n) (ht : t ∈ p.I) :
    JetBoundOn n 1 1 (p.q.L t) p.q.dom (d.p.tierBudget 252000) ∧
    JetBoundOn n 1 1 (fun x => (p.q.L t x).inverse) p.q.dom (d.p.tierBudget 252000) := by
  refine ⟨fun _ hx => h.crude w ht (h.deck.chart.jet_L ht hx n) ?_ ?_,
    fun _ hx => h.crude w ht (h.deck.chart.jet_inverse_L ht hx n) ?_ ?_⟩
  all_goals payfund [h.range ht]

lemma high_col (w : Weight d.p n) (ht : t ∈ p.I) :
    JetBoundOn n 1 1 (p.q.col t) p.q.dom (d.p.tierBudget 253000) ∧
    JetBoundOn n 1 1 (fun x => (p.q.col t x).inverse) p.q.dom (d.p.tierBudget 253000) := by
  rw [funext (p.q.inverse_col (h.Rpos ht).ne' (h.k_pos ht).ne'),
    funext (p.q.col_eq (h.Rpos ht).ne')]
  obtain ⟨l, i⟩ := h.high_L w ht
  refine ⟨(l.mul (.const (p.q.down t))).weaken ?_,
    ((JetBoundOn.const (p.q.up t)).mul i).weaken ?_⟩
  · unfold Frame.down Frame.aspect
    payfund [norm_vertScale_le (p.q.R t ^ 3 * p.q.k t), h.range ht, (h.factors ht).1]
  · unfold Frame.up Frame.aspect
    payfund [norm_vertScale_le (p.q.R t ^ 3 * p.q.k t)⁻¹, h.range ht, (h.factors ht).1]

lemma mask_smooth : ContDiff ℝ ∞ p.mask :=
  contDiff_infty.mpr fun _ => (h.mask_jet (right_mem_Icc.mpr h.stop.1)).contDiff

lemma grad_mask (ht : t ∈ p.I) (x) :
    ‖fderiv ℝ p.mask x‖ ≤ d.p.tierBudget 112100 * p.q.R t ^ 3 :=
  ((h.mask_jet ht (n := 1) x trivial).fderiv_le (by payfund [h.range ht]) le_rfl).trans
    (by payfund [h.range ht])

lemma hot_jet (ht : t ∈ p.I) :
    JetBoundOn n 2 (d.p.tierBudget 112000 * p.q.R t ^ 3)⁻¹ p.flat.hot univ d.p.geo :=
  fun x _ => h.unaxes ht ((h.deck.axes_jet n _ ht x).shrink (by payfund [h.radii ht]))

lemma hot_cont : Continuous p.flat.hot :=
  (h.hot_jet (n := 0) (right_mem_Icc.mpr h.stop.1)).contDiff.continuous

lemma margin (ht : t ∈ p.I) (hx : x ∈ p.S) {y : R3}
    (hy : ‖y - x‖ ≤ p.q.R t ^ (-3.2 : ℝ)) :
    0.09 ≤ p.flat.hot y := by
  have j := h.hot_jet ht (n := 1)
  have l := j.norm_sub_le (by payfund [h.range ht]) le_rfl convex_univ (mem_univ y) (mem_univ x)
  have : |p.flat.hot y - p.flat.hot x| ≤ 0.01 :=
    l.trans (by payfund [h.range ht, hy])
  linarith only [(abs_le.mp this).1, Pane.mem hx]

lemma cold (hx : p.flat.hot x ≤ 0.04) :
    p.mask =ᶠ[nhds x] 0 :=
  (h.hot_cont.continuousAt.eventually
    (ge_mem_nhds (lt_of_le_of_lt hx (by norm_num : (0.04 : ℝ) < 0.05)))).mono fun _ hz => shut hz

/-! Extending through the mask. -/

lemma masked_periodic (hf : p.q.Descends f) :
    ZPer p.q.per (fun x => p.mask x • f x) := by
  intro x
  have e : p.q.Rel x (x + p.q.per • ez) := ⟨1, by simp⟩
  dsimp only
  rw [h.periodic]
  rcases le_or_gt (p.flat.hot x) 0.05 with hx | hx
  · rw [shut hx, zero_smul, zero_smul]
  · have hx := h.domain (lt_trans (by norm_num) hx)
    rw [hf hx ((e.mem_iff h.deck.chart.dom_periodic).mp hx) e]

open Filter in
lemma masked_reg {g : ℝ → R3 → E} {J : Set ℝ}
    (hg : SpatialContDiffOn 2 g (J ×ˢ p.q.dom)) :
    SpatialContDiffOn 2 (fun t x => p.mask x • g t x) (J ×ˢ univ) := by
  apply cxOn_of_nhds
  rintro ⟨t, x⟩ ⟨ht, _⟩
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  by_cases hx : 0 < p.flat.hot x
  · refine ⟨_, prod_mem_prod self_mem_nhdsWithin (h.deck.chart.dom_open.mem_nhds (h.domain hx)), ?_⟩
    have m := h.mask_smooth.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
    exact (cxOn_space fun _ _ _ => m.contDiffAt).smul hg
  · have c := h.cold ((not_lt.mp hx).trans (by norm_num))
    refine ⟨_, prod_mem_prod self_mem_nhdsWithin c.eventually_nhds, ?_⟩
    exact (cxOn_const (0 : E)).congr fun _ _ hz => hz.2.mono fun _ hw => by simp [hw]

lemma masked_slopes {g : ℝ → R3 → E} (w : Weight d.p n)
    (hg : Slopes n g p.q.dom A) (ha : 0 ≤ A) :
    Slopes n (fun u x => p.mask x • g u x) univ (4 * (d.p.tierBudget 252000 * A)) := by
  suffices point : ∀ x, Slopes n (fun u x => p.mask x • g u x)
    {x} (4 * (d.p.tierBudget 252000 * A)) from
    ⟨fun hu x _ => (point x).slice hu x rfl,
     fun h0 hu x _ => (point x).sec h0 hu x rfl,
     fun h0 huv hv x _ => (point x).pair h0 huv hv x rfl⟩
  intro x
  by_cases hx : 0 < p.flat.hot x
  · exact ((Slopes.fixed (h.high_mask w)).subset (subset_univ _)).smul
      (hg.subset (singleton_subset_iff.mpr (h.domain hx)))
  · refine ((Slopes.const (0 : E)).weaken (by payfund [ha])).congr ?_
    rintro u _ _ rfl
    exact (h.cold (by linarith only [hx])).mono fun _ hy => by simp [hy]

end Good
end Pane

/-!
## Binding physical fields to a longitude

Input: a longitude passive solve, with smallness where required.
Output: algebraic identities and validity in the spectral method.
-/

open Vertical

/-- Candidate longitude correction and its PDE source. -/
structure Meridian where
  ℓ : Fam ℝ
  src : Fam ℝ

namespace Pane

variable {d : Rigging} {a : Bool} (p : Pane d a)

/-- Proposal to move the longitude label; shear inverted in `receive`. -/
def slip (l : Meridian) (u t : ℝ) (x : R3) :=
  p.mask x • l.ℓ u t (p.q.F t x)

/-- Flat spectral state before shift. -/
def film (f : Pool) (l : Meridian) (u t : ℝ) (x : R3) :=
  p.mask x • p.q.readState t (f.m u t) (f.w u t) (l.ℓ u t) x

def receive (l : Meridian) (u t : ℝ) :=
  shear (invShift (p.slip l u t))

/-- Assemble a plot; `Snug` justifies inversion. -/
def bind (f : Pool) (l : Meridian) : Plot :=
  ⟨l.ℓ, l.src, fun u t x => p.film f l u t (p.receive l u t x)⟩

/-- Smallness needed to bind this longitude. -/
structure Snug (l : Meridian) (u t : ℝ) : Prop extends base : p.Good where
  time : t ∈ p.I
  diff : Differentiable ℝ (l.ℓ u t)
  fixed : a = true → l.ℓ u t = 0
  small (x) : 0.04 ≤ p.flat.hot x → ‖l.ℓ u t (p.q.F t x)‖ ≤ d.R t ^ (-3.2 : ℝ)
  grad (x) : 0.04 ≤ p.flat.hot x → ‖fderiv ℝ (l.ℓ u t) (p.q.F t x)‖ ≤ d.R t ^ (-2.2 : ℝ)

variable {p} {l : Meridian} {u t : ℝ}

namespace Snug

variable (h : p.Snug l u t)
include h

lemma bound (x) : ‖p.slip l u t x‖ ≤ d.R t ^ (-3.2 : ℝ) := by
  rw [slip, norm_smul]
  by_cases hx : 0.04 ≤ p.flat.hot x
  · exact (mul_le_of_le_one_left (norm_nonneg _) (p.mask_bound x)).trans (h.small x hx)
  · rw [shut (by linarith only [hx]), norm_zero, zero_mul]
    payfund [h.range h.time]

private lemma lip (x) :
    DifferentiableAt ℝ (p.slip l u t) x ∧ ‖fderiv ℝ (p.slip l u t) x‖ ≤ 1 / 2 := by
  rcases le_or_gt (p.flat.hot x) 0.04 with hx | hx
  · have e : p.slip l u t =ᶠ[nhds x] 0 :=
      (h.cold hx).mono fun _ hy => by rw [slip, hy, Pi.zero_apply, zero_smul]
    rw [e.fderiv_eq, e.differentiableAt_iff]
    exact ⟨differentiableAt_const _, by simp⟩
  have hz := h.domain (lt_trans (by norm_num) hx)
  have hf := h.deck.chart.diff h.time hz
  have df := (h.diff _).hasFDerivAt.comp x hf.hasFDerivAt
  have j := ((h.mask_smooth.differentiable (by simp)) x).hasFDerivAt.mul df
  refine ⟨j.differentiableAt, ?_⟩
  have e := j.fderiv
  change fderiv ℝ (p.slip l u t) x = _ at e
  rw [e]
  rw [Function.comp_apply]
  have b : ‖fderiv ℝ (p.q.F t) x‖ ≤ d.p.tierBudget 112000 * d.R t ^ 2 := by
    rw [h.deck.chart.fderiv_eq h.time]
    exact (comp_bound (h.deck.chart.norm_L h.time hz)
      (h.deck.chart.norm_inverse_ax h.time)).trans (by payfund [h.Rpos h.time])
  refine (norm_add_le ..).trans ?_
  payfund [h.range h.time, h.grad_mask h.time x, h.small x hx.le, comp_bound (h.grad x hx.le) b,
    p.mask_bound x]

lemma vertical : Small (p.slip l u t) univ :=
  ⟨⟨isOpen_univ, convex_univ, fun _ _ => trivial⟩, fun x _ => (h.lip x).1, fun x _ => (h.lip x).2⟩

lemma move (x) : ‖p.receive l u t x - x‖ ≤ d.R t ^ (-3.2 : ℝ) := by
  rw [receive, shear, add_sub_cancel_left, norm_smul, norm_ez, mul_one,
    h.vertical.displacement (mem_univ x), norm_neg]
  exact h.bound _

lemma warm {x} (hx : x ∈ p.S) : 0.09 ≤ p.flat.hot (p.receive l u t x) :=
  h.margin h.time hx (h.move x)

lemma clear {x} (hx : x ∈ p.S) : p.mask (p.receive l u t x) = 1 :=
  bright ((by norm_num : (0.06 : ℝ) ≤ 0.09).trans (h.warm hx))

variable (f : Pool)

lemma back : (p.bind f l).back p.q u t = p.receive l u t := by
  funext x
  let y := p.receive l u t x
  have e : y + p.slip l u t y • ez = x := h.vertical.right (mem_univ x)
  change p.q.flat _ _ (p.mask y • p.q.readState _ _ _ _ y) = y
  unfold Frame.flat
  split
  · next ha =>
      rwa [slip, h.fixed ha, Pi.zero_apply, smul_zero, zero_smul, add_zero, eq_comm] at e
  · simp only [map_smul, Frame.readState, Frame.state, GS.s_pack, smul_eq_mul]
    rw [sub_eq_iff_eq_add]
    refine e.symm.trans ?_
    congr 2
    unfold slip
    rw [smul_eq_mul]
    have := h.k_pos h.time
    have := h.c_pos h.time
    field_simp

omit h in
lemma forward {x} (hx : x ∈ p.S) :
    (p.bind f l).forward p.q u t x = shear (p.slip l u t) x := by
  rw [shear, slip, bright (warmup hx), one_smul]
  rfl

lemma gs {x} (hx : x ∈ p.S) :
    (p.bind f l).gs u t x = p.q.readState t (f.m u t) (f.w u t) (l.ℓ u t)
      (p.receive l u t x) := by
  rw [bind]
  dsimp only
  rw [film, h.clear hx, one_smul]

lemma reads : (p.bind f l).Reads p.q f u t p.S where
  encode x hx := by
    rw [forward f hx]
    change p.film f l u t (shear _ _) = _
    rw [h.vertical.left (mem_univ x), film, bright (warmup hx), one_smul]
    rfl
  pull x hx := by rw [h.back f]; exact h.gs f hx
  left x hx := by rw [forward f hx, h.back f]; exact h.vertical.left (mem_univ x)
  right x hx := by
    rw [h.back f]
    have e : shear (p.slip l u t) (p.receive l u t x) = x := h.vertical.right (mem_univ x)
    rw [shear, slip, h.clear hx, one_smul] at e
    exact e
  small x hx := h.small _ (warmup hx)
  grad x hx := h.grad _ (warmup hx)

lemma zper : ZPer p.q.per ((p.bind f l).gs u t) := by
  have F := h.deck.chart.descends_F h.time
  have s : ZPer p.q.per (p.slip l u t) :=
    h.masked_periodic (F.post (l.ℓ u t))
  have c : p.q.Descends (p.q.col t) :=
    (F.fderiv h.deck.chart.dom_open).post (·.comp _)
  have g : ZPer p.q.per (p.film f l u t) :=
    h.masked_periodic (by
      intro x y hx hy e
      simp only [Frame.readState, Frame.state, Frame.pullM, Frame.pullW, F hx hy e, c hx hy e])
  intro x
  have r (x) : shear (p.slip l u t) (p.receive l u t x) = x := h.vertical.right (mem_univ x)
  have e : p.receive l u t (x + p.q.per • ez) = p.receive l u t x + p.q.per • ez := by
    apply h.vertical.inj (mem_univ _) (mem_univ _)
    rw [r, shear, s, add_right_comm]
    exact congrArg (· + _) (r x).symm
  exact (congrArg (p.film f l u t) e).trans (g _)

end Snug

/-- Sharp size in slow frame. -/
lemma Snug.slow {p : Pane d false} (h : p.Snug l u t)
    {f : Pool} {A : ℝ} (ha : 1 ≤ A)
    (hw : ∀ x, 0.09 ≤ p.flat.hot x →
      ‖f.m u t (p.q.F t x)‖ ≤ A / d.R t ^ 2 ∧ ‖f.w u t (p.q.F t x)‖ ≤ A / d.R t) :
    ∀ x ∈ p.S, ‖(p.bind f l).gs u t x‖ ≤ d.p.tierBudget 112000 * A := by
  intro x hx
  rw [h.gs f hx, Frame.readState]
  have hy := h.warm hx
  have hz := (by norm_num : (0.04 : ℝ) ≤ 0.09).trans hy
  have dom := h.domain (lt_of_lt_of_le (by norm_num) hy)
  refine (Frame.norm_state_graph rfl (h.Rpos h.time).ne' ..).trans ?_
  dsimp only
  rw [norm_grad_real]
  payfund [h.range h.time, h.small _ hz, h.grad _ hz,
    h.deck.chart.norm_L h.time dom, h.deck.chart.norm_inverse_L h.time dom, ha, hw _ hy]

variable (p) in
/-- Single-parameter solution, attachable as a longitude. -/
structure Attaches (l : Meridian) (f : Pool) (u : ℝ) (I : Set ℝ) : Prop where
  snug {t : ℝ} : t ∈ I → p.Snug l u t
  passive : Passive (fun _ => f.ν u) (f.v u) (l.src u) (l.ℓ u) I
  gradient : Impulses (fun _ => f.ν u) (f.v u)
    (fun t => grad (l.src u t)) (fun t => grad (l.ℓ u t)) I
  diff : ∀ t ∈ I, Differentiable ℝ (l.src u t)
  eqn : ∀ t ∈ I, ∀ x ∈ p.S, l.src u t (p.q.F t x) =
    if a then 0 else p.q.lonSrc t (f.ν u) (f.v u t - d.H t) x

variable {f : Pool} {c : Course} {I J : Set ℝ}

/-- Give the longitude estimates, equations, and crudes on the whole
working region. Also gives equations for package + state on every valid
patch, ready for spectral analysis. -/
lemma Good.works (h : p.Good) (hf : f.Flows c d.L J) (hIJ : I ⊆ J)
    (hn : 3 ≤ c.k)
    (hl : ∀ u, c.hits u → p.Attaches l f u I)
    (hr : Rounds c d.L I l.ℓ)
    (hs : ∀ t ∈ I, Shot c (p.bind f l).gs t p.S) :
    (p.bind f l).Works p.q f c d.L d.H I p.S where
  lon := hr
  gs := hs
  periodic _ ht u hu := ((hl u hu).snug ht).zper f
  fixed u hu ha _ ht := ((hl u hu).snug ht).fixed ha
  reads _ ht u hu := ((hl u hu).snug ht).reads f
  eqns u hu V w B incl D sub := by
    have g := hl u hu
    have s (t : ℝ) (ht : t ∈ D) := g.snug (sub ht)
    have into : D ⊆ p.I := fun t ht => (s t ht).time
    have i := sub.trans hIJ
    have hm := (((hf.impulse.reg u hu).mono i).toSpatialContDiffOn.of_le
      (show (2 : ℕ∞ω) ≤ c.k by ordfee))
    have hw := (((hf.vort.reg u hu).mono i).toSpatialContDiffOn.of_le
      (show (2 : ℕ∞ω) ≤ c.k by ordfee))
    have hd := (((hr.reg u hu).mono sub).toSpatialContDiffOn.of_le (show (3 : ℕ∞ω) ≤ c.k by ordfee))
    have C := h.deck.chart.of_subset into
    have hf' : SpatialContDiffOn 2 (p.film f l u) (D ×ˢ univ) :=
      h.masked_reg (Frame.readState_cx C.toIsChart
        (fun _ => ⟨h.k0.1.ne', h.k0.2.ne'⟩) (by decide) hm hw hd)
    have slot : SpatialContDiffOn 2 (p.slip l u) (D ×ˢ univ) :=
      h.masked_reg ((hd.of_le (by decide)).comp (C.smooth.of_le (by decide))
        (fun _ hx => ⟨hx.1, trivial⟩))
    have back : SpatialContDiffOn 2 (p.receive l u) (D ×ˢ univ) :=
      Vertical.cx (show 1 ≤ 2 by decide) ⟨isOpen_univ, convex_univ, fun _ _ => trivial⟩
        slot (fun _ ht => (s _ ht).vertical)
    have dt : ∀ t ∈ p.I, ∀ x ∈ p.q.dom,
        HasDerivWithinAt (fun t => p.q.F t x) (d.H t (p.q.F t x)) p.I t := by
      rw [← h.coarse.velocity]
      exact fun _ ht _ hx => h.dry.dt ht hx
    have H := h.cx_H p.I
    exact {
      motion := fun _ ht _ hx => (dt _ (into ht) _ hx).mono (fun _ hu => into hu.1)
      linearized := fun _ ht _ hx => (h.deck.chart.dt_fderiv h.dry.interval
        (H.toSpatialContDiffOn.of_le (by decide)) dt (into ht) hx).mono (fun _ hu => into hu.1)
      reg_H := fun _ ht x => H.diff (by decide) ⟨into ht, trivial⟩
      reg_v := fun _ ht =>
        ((hf.drift u hu).slice _ (i ht)).smooth.differentiable (by simp; omega)
      div := fun _ ht => hf.div u hu _ (i ht)
      reg_m := hm
      reg_w := hw
      curl_eq := fun _ ht => hf.curl_m u hu _ (i ht)
      imp := (hf.eqn_m u hu).mono i
      vort := (hf.eqn_w u hu).mono i
      fastδ := fun ha _ ht => (s _ ht).fixed ha
      reg_δ := hd
      reg_fδ := fun _ ht => g.diff _ (sub ht)
      lon := fun _ ht _ hx => g.eqn _ (sub ht) _ (incl hx)
      passive := g.passive.mono sub
      gradient := g.gradient.mono sub
      regular := (hf'.comp back (fun _ hx => ⟨hx.1, trivial⟩)).mono (prod_mono .rfl (subset_univ _))
      encode := fun _ ht _ hx => ((s _ ht).reads f).encode _ (incl hx)
      decode := fun _ ht _ hx => ((s _ ht).reads f).right (incl (box_mono (by norm_num) hx))
    }

end Pane

/-!
## Longitude source

Coefficients, real or analytically extended. Where mask = 1,
`stem` and `seed` correspond to gradient and Laplacian of reference longitude.
-/

namespace Pane

variable {d : Rigging} (p : Pane d false)

def block := LonCoeff.field p.q.toChart d.L p.mask

def table (t : ℝ) (x : R3) := (d.R t ^ 2)⁻¹ • p.block t x

def stem (t : ℝ) (x : R3) := transp (p.table t x).1 ez

def seed (t : ℝ) (x : R3) := (p.table t x).2 2

variable {K : Type} [RCLike K]

/-- Comoving longitude defect to cancel, cut off by mask in the pushed
coefficients `stem` and `seed`. -/
def source (ν : K) (v : VF K) (t : ℝ) (x : R3) :=
  ν • (p.seed t x : K) - dot (ofRealVec K (p.stem t x))
    (v t x - ofRealVec K (d.H t x))

lemma real_eq (ν : ℝ) (v : VF ℝ) (t x) :
    p.source ν v t x = LonCoeff.apply (p.block t x) (d.R t) ν ((v t - d.H t) x) := by
  rw [source, stem]
  change ν • p.seed t x - dot (transp (p.table t x).1 (unitVec 2)) ((v t - d.H t) x) = _
  rw [dot_transp, dot_unitVec_left, seed, table, LonCoeff.apply, Prod.smul_snd,
    Prod.smul_fst, smul_apply]
  change ν • ((d.R t ^ 2)⁻¹ • (p.block t x).2 2) - _ = _
  rw [smul_comm ν]
  exact (smul_sub _ _ _).symm

namespace Good

variable {p} (h : p.Good)
include h

lemma geo : LonCoeff.Masked p.q.toChart d.L p.mask p.I (tsupport p.flat.hot) where
  fits := h.deck.fits
  interior := h.deck.interior
  smooth := h.mask_smooth
  descends := h.periodic.descends
  supported _ _ hx := shut ((image_eq_zero_of_notMem_tsupport hx).le.trans (by norm_num))

variable {t : ℝ}

lemma hot (ht : t ∈ p.I) {x} (hx : x ∈ p.S) (ν : ℝ) (v : VF ℝ) :
    p.source ν v t (p.q.F t x) = p.q.lonSrc t ν (v t - d.H t) x := by
  rw [real_eq]
  exact h.geo.eq ht (h.inside hx) (bright (warmup hx)) _ _

lemma block_jet (ht : t ∈ p.I) (n) :
    JetBoundOn n 2 (d.p.tierBudget 113000 * d.R t)⁻¹ (p.block t) univ (d.p.tierBudget 112000) :=
  ((h.geo.jet h.deck.chart ht (by payfund [h.range ht]) (by payfund [h.range ht])
    (by norm_num) (h.axes_mask ht)).shrink (by payfund [h.range ht])).weaken (by payfund [])

variable {n : ℕ}

lemma table_level (w : Weight d.p n) :
    Band true d.L p.I n p.table (d.p.tierBudget 253000) := by
  have c : CxPer n d.L p.table p.I := by
    refine ⟨(cxOn_param ?_).smul (h.geo.reg.toSpatialContDiffOn.of_le (by per_order)), ?_⟩
    · exact ((h.deck.chart.R_cont.comp continuousOn_fst (fun _ hx => hx.1)).pow 2).inv₀ fun _ hx =>
        pow_ne_zero _ (h.Rpos hx.1).ne'
    · exact fun _ ht => (h.geo.reg.per _ ht).comp _
  refine ⟨w.clip h.ok, c.cxRPer h.length_pos isCompact_Icc, fun _ => c, fun {t} ht => ?_⟩
  exact ((w.unit (h.block_jet ht n) 251100 251200 (by payfund [h.range ht])
    (by payfund [h.range ht])).const_smul ((d.R t ^ 2)⁻¹)).weaken (by payfund [h.range ht])

lemma stem_level (w : Weight d.p n) :
    Band true d.L p.I n p.stem (d.p.tierBudget 253000) :=
  let L := (ContinuousLinearMap.apply ℝ R3 ez).comp
    ((transpCLM ℝ).comp (ContinuousLinearMap.fst ℝ (Mat 3 3) R3))
  (h.table_level w).mapOne L (L.opNorm_le_bound zero_le_one fun x => by
    change ‖transp x.1 ez‖ ≤ _
    refine ((transp x.1).le_opNorm ez).trans ?_
    rw [norm_transp, norm_ez, mul_one, one_mul]
    exact norm_fst_le x)

lemma seed_level (K : Type) [RCLike K] (w : Weight d.p n) :
    Band true d.L p.I n (fun t x => (p.seed t x : K)) (d.p.tierBudget 253000) :=
  let L := (RCLike.ofRealCLM (K := K)).comp
    ((EuclideanSpace.proj 2).comp (ContinuousLinearMap.snd ℝ (Mat 3 3) R3))
  (h.table_level w).mapOne L (L.opNorm_le_bound zero_le_one fun x => by
    change ‖(x.2 2 : K)‖ ≤ _
    rw [RCLike.norm_ofReal, one_mul]
    exact (PiLp.norm_apply_le _ _).trans (norm_snd_le x))

lemma source_level {I : Set ℝ} {A} (w : Weight d.p n) (sub : I ⊆ p.I)
    (ν : K) {v : VF K} (hv : Band false d.L I n v A) :
    Band false d.L I n (p.source ν v)
      (‖ν‖ * d.p.tierBudget 253000 + d.p.tierBudget 253000 * (A + d.p.tierBudget 111000)) :=
  have s := (((h.seed_level K w).mono sub).scale ν).rough
  have b := hv.sub ((((w.H h.ok _ isCompact_Icc).mono sub).complex K).rough)
  (s.sub ((((h.stem_level w).mono sub).complex K).rough.dot b)).down n

open LP

lemma source_sharp {s : Segment} {ν σ} {v : VF ℝ} (wind : Wind d s (fun _ => ν) σ v)
    (time : s.I ⊆ Icc d.g d.f)
    (ht : t ∈ s.I) (hm : t ∈ p.I) :
    JetBoundOn 1 2 (d.p.tierBudget 113000 * d.R t)⁻¹ (p.source ν v t) univ
      (d.R t ^ (-3.23 : ℝ)) := by
  have r := h.r_slow (time ht)
  have b : JetBoundOn 1 2 (d.p.tierBudget 113000 * d.R t)⁻¹ (v t - d.H t) univ
      (d.R t ^ (-1.24 : ℝ)) := by
    intro x _
    have c := ((wind.reg.slice t ht).smooth.contDiffAt (x := x)).sub
      (((h.cx_H s.I).smooth ⟨ht, trivial⟩).of_le (by decide))
    refine ⟨by simpa using! c, ?_⟩
    rw [jetNorm_one]
    have amp : ‖(v t - d.H t) x‖ ≤ d.R t ^ (-1.27 : ℝ) := wind.vel _ ht x
    payfund [r, amp, wind.strain _ ht x]
  have hn : ‖ν‖ ≤ 2 / d.p.V ^ 2 := by
    rw [← sub_add_cancel ν (σ ^ 2)]
    payfund [wind.diff.1, wind.diff.2, wind.diffν t ht]
  rw [funext (p.real_eq ν v t)]
  exact (LonCoeff.jet_apply (h.block_jet hm 1) b _).weaken (by payfund [hn, r])

end Good
end Pane

/-! ## Solving for the longitude in a continuing chart -/
open LP

namespace Pane

variable {d : Rigging} (p : Pane d false)

/-- Physical longitude correction. -/
def lon {K : Type} [RCLike K] (b : ℝ) (ν : K) (v : VF K) :=
  passive d.L (fun _ => ν) v (p.source ν v) b 0

def change (b : ℝ) (f : Pool) : Meridian :=
  ⟨fun u => p.lon b (f.ν u) (f.v u), fun u => p.source (f.ν u) (f.v u)⟩

/-- Plot from transported longitude correction. -/
def plot (b : ℝ) (f : Pool) := p.bind f (p.change b f)

lemma start (b : ℝ) (f : Pool) (u) : (p.plot b f).ℓ u b = 0 :=
  passive_initial

/-- Chart covering a slow segment and equipped with the LP estimates. -/
structure Tower (s : Segment) : Prop extends base : p.Good where
  ramp : Runway d s
  begin : d.g ≤ s.a
  end_ : s.b ≤ p.stop
  through {ν σ v} : Wind d s ν σ v → Through d s ν v p.fire

variable {p} {s : Segment}

lemma tower_central (r : Runway d s) (b : d.g ≤ s.a) :
    (central d false).Tower s :=
  ⟨good_central r.ok, r, b, r.last, fun w => Descent.central r.ok w r.good b r.last⟩

lemma tower_outer (r : Runway d s) (b : d.g ≤ s.a) (e : s.b ≤ d.s) :
    (outer d false).Tower s :=
  ⟨good_outer r.ok, r, b, e, fun w => Descent.umbrella r.ok w r.good b e⟩

namespace Tower

variable (h : p.Tower s)
include h

lemma sub : s.I ⊆ p.I := Icc_subset_Icc h.ramp.start h.end_

lemma slow : s.I ⊆ Icc d.g d.f := Icc_subset_Icc h.begin h.ramp.last

/-- Local sharp estimates from velocity control. `Through` is used on
the gradient separately; arbitrary high crudes by themselves wouldn't
give the needed gradient bound from longitude smallness. -/
lemma attaches {f : Pool} {u σ} (w : Wind d s (fun _ => f.ν u) σ (f.v u))
    (hv : CxRPer 2 d.L (f.v u) s.I)
    (hg : Band false d.L s.I 1 (p.source (f.ν u) (f.v u)) (d.p.bond 135000))
    (hl : Band true d.L s.I 3 ((p.change s.a f).ℓ u) (d.p.bond 135000))
    (e : Passive (fun _ => f.ν u) (f.v u) (p.source (f.ν u) (f.v u))
      ((p.change s.a f).ℓ u) s.I) :
    p.Attaches (p.change s.a f) f u s.I := by
  have eg := e.grad h.length_pos (.const _) hv hg.one hl.cont
  refine ⟨?_, e, eg, fun _ ht => ((hg.one.slice _ ht).smooth.differentiable (by decide)), ?_⟩
  case refine_2 =>
    intro t ht x hx
    exact h.hot (h.sub ht) hx _ _
  have source (t) (ht : t ∈ s.I) (x) := h.source_sharp w h.slow ht (h.sub ht) x trivial
  have init : (p.change s.a f).ℓ u s.a = 0 := p.start ..
  have pri := (h.through w).scalar e hl.two init
    (hl.small (by payfund []))
    (fun t ht x _ => (source t ht x).norm_le.trans (by payfund [h.range (h.sub ht)]))
  have gi := (h.through w).impulse eg hl.grad.two
    (by rw [init]; exact grad_op.zero)
    (hl.grad.small (by payfund [h.lengthShort, h.length_lower]))
    (fun t ht x _ => by
      rw [norm_grad_real]
      have r := h.range (h.sub ht)
      exact ((source t ht x).fderiv_le (by payfund [r]) le_rfl).trans (by payfund [r]))
  intro t ht
  have fire x (hx : 0.04 ≤ p.flat.hot x) : 0.04 ≤ p.fire t (p.q.F t x) :=
    hx.trans (h.deck.fire_F (h.sub ht) (h.domain (lt_of_lt_of_le (by norm_num) hx))).ge
  rw [show (-3.20 : ℝ) = -3.2 by norm_num] at pri
  rw [show (-2.20 : ℝ) = -2.2 by norm_num] at gi
  exact ⟨h.base, h.sub ht, (hl.slice ht).smooth.differentiable (by norm_num), by simp,
    fun x hx => pri t ht _ (fire x hx),
    fun x hx => by rw [← norm_grad_real]; exact gi t ht _ (fire x hx)⟩

end Tower
end Pane
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
