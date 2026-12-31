module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Path
public import OAI.MathematicalPhysics.NewtonianGravity.CAt

import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.ChainTo

/-!
# Persistence of genuine crossed passages

`Realizes` denotes a family of genuine smooth crossed passages at fixed center
unit; `Passes` the unparameterized version. We prove:

* `extend`: One can extend the germ to vary all parameters
  locally (masses, energy and spin).
* `lift`: A planar passage at nonzero spin extends to space.
* `reflect`: Spatial passages are equivariant under reflection in the equator
  (a germ statement near planar inputs; we also give the version on a connected patch).
* `of_diff`: Regularity upgrade: differentiability suffices, locally.

Proof: Fix the fees at the base point (time and yaw). In direct coordinates
one has a unique smooth branch of genuine passages with nearby endpoints and
fees, even allowing all parameters. We cross it by an implicit function argument
(`Recross` below); the pivot is already certified just by an arc of the original
crossed family. Such arcs also lift to space. Once we have this universal local
graph, our results follow by uniqueness.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Cross

open Filter Triple
open scoped Topology ContDiff FastNormed Pair PortCache

/-! ## Recrossing a direct relation

The following small IFT argument is useful both here and in the
scaling of collinear holonomy. The output includes the fees.
-/

namespace Recross

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Graph (R : X → Y → Prop) (x : X) (y : Y) (f : X → Y) : Prop where
  smooth : CAt ∞ f x
  value : f x = y
  solves : ∀ᶠ a in 𝓝 x, R a (f a)
  unique : ∀ᶠ p in 𝓝 (x, y), R p.1 p.2 → f p.1 = p.2

/-- The relation is a smooth graph near `(x, y)` and contains that point. -/
def GraphAt (R : X → Y → Prop) (x : X) (y : Y) : Prop :=
  ∃ f, Graph R x y f

theorem graphAt_of_smooth {x : X} {f : X → Y} (hf : CAt ∞ f x) {y : Y} (he : f x = y) :
    GraphAt (fun a b => f a = b) x y :=
  ⟨f, hf, he, .of_forall fun _ => rfl, .of_forall fun _ h => h⟩

theorem Graph.follow {R : X → Y → Prop} {x : X} {y : Y} {f : X → Y}
    (h : Graph R x y f) {I : Type*} {l : Filter I} {a : I → X} {b : I → Y}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (hr : ∀ᶠ i in l, R (a i) (b i)) :
    ∀ᶠ i in l, f (a i) = b i :=
  hr.mp ((ha.prodMk_nhds hb).eventually h.unique)

end

variable {P : Type*} {d : ℕ}

abbrev Answer (d : ℕ) := Port d × Pair

/-- Direct interpretation: input parameters and inlet port point, output outlet port
point and fees. Crossed interpretation: input parameters, inlet center, inlet binding,
outlet binding; output outlet center, inlet momentum, outlet momentum, fees. -/
abbrev Relation (P : Type*) (d : ℕ) := (P × Port d) → Answer d → Prop

/-- Slot of final binding (crossed), of inlet momentum (direct). -/
def binding (z : P × Port d) : ℝ := z.2.2.2

/-- Set final binding (or insert an inlet momentum). -/
def setC (z : P × Port d) (c : ℝ) : P × Port d :=
  (z.1, z.2.1, z.2.2.1, c)

/-- Slot of inlet momentum (crossed), of final binding (direct). -/
def beta (y : Answer d) : ℝ := y.1.2.1

/-- Set inlet momentum (or insert a final binding). -/
def setBeta (y : Answer d) (b : ℝ) : Answer d :=
  ((y.1.1, b, y.1.2.2), y.2)

/-- Crossing: exchange inlet momentum and outlet binding. -/
def exchange (R : Relation P d) : Relation P d :=
  fun z y => R (setC z (beta y)) (setBeta y (binding z))

/-- A regular arc through the solution: vary only the final binding, with a
differentiable response in the inlet momentum. -/
def Arc (R : Relation P d) (z : P × Port d) (y : Answer d) : Prop :=
  ∃ v : ℝ → Answer d, v (binding z) = y ∧ ContinuousAt v (binding z) ∧
    DifferentiableAt ℝ (fun c => beta (v c)) (binding z) ∧
    ∀ᶠ c in 𝓝 (binding z), R (setC z c) (v c)

variable {R : Relation P d} {z : P × Port d} {y : Answer d}

theorem Arc.self (h : Arc R z y) : R z y := by
  obtain ⟨_, rfl, _, _, hv⟩ := h
  exact hv.self_of_nhds

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smooth_setC : ContDiff ℝ ∞ (Function.uncurry (setC (P := P) (d := d))) := by
  have i := contDiff_id (𝕜 := ℝ) (E := (P × Port d) × ℝ) (n := ∞)
  exact i.fst.fst.prodMk (i.fst.snd.fst.prodMk (i.fst.snd.snd.fst.prodMk i.snd))

theorem smooth_setBeta : ContDiff ℝ ∞ (Function.uncurry (setBeta (d := d))) := by
  have i := contDiff_id (𝕜 := ℝ) (E := Answer d × ℝ) (n := ∞)
  exact (i.fst.fst.fst.prodMk (i.snd.prodMk i.fst.fst.snd.snd)).prodMk i.fst.snd

private theorem right_inverse_pivot {c b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ c) (he : φ c = b)
    (hψ : DifferentiableAt ℝ ψ b)
    (hg : ∀ᶠ t in 𝓝 c, ψ (φ t) = t) :
    (fderiv ℝ ψ b).IsInvertible := by
  subst b
  have e := (hψ.hasDerivAt.comp c hφ.hasDerivAt).unique
    ((hasDerivAt_id c).congr_of_eventuallyEq hg)
  exact fderiv_isInvertible_real (left_ne_zero_of_mul (e ▸ one_ne_zero))

private theorem pivot {f : (P × Port d) → Answer d}
    (ha : Arc (exchange R) z y)
    (hf : Graph R (setC z (beta y)) (setBeta y (binding z)) f) :
    (fderiv ℝ (fun b => beta (f (setC z b))) (beta y)).IsInvertible := by
  obtain ⟨v, rfl, cv, dv, hv⟩ := ha
  have cz : ContDiff ℝ ∞ (setC z) := smooth_setC.comp (contDiff_const.prodMk contDiff_id)
  apply right_inverse_pivot dv rfl
  · exact (ContDiffAt.chainTo cz.contDiffAt hf.smooth.contDiffAt).fst.snd.fst.differentiableAt (by decide)
  · have g := ContinuousAt.chainTo dv.continuousAt cz.continuous.continuousAt
    have k := ContinuousAt.chainTo (cv.prodMk continuousAt_id) smooth_setBeta.continuous.continuousAt
    exact (hf.follow g k hv).mono fun _ e => congrArg beta e

/-- If the direct relation is a smooth graph, an arc is enough to infer
the same about the crossed relation. Indeed the arc witnesses nonvanishing
of the pivot, the derivative of final binding in initial momentum. -/
theorem recross [CompleteSpace P] (ha : Arc (exchange R) z y)
    (h : GraphAt R (setC z (beta y)) (setBeta y (binding z))) :
    GraphAt (exchange R) z y := by
  obtain ⟨f, hf⟩ := h
  -- Solve for inlet momentum.
  let eqn (p : (P × Port d) × ℝ) := beta (f (setC p.1 p.2)) - binding p.1
  have sm := (ContDiff.cAt (x := (z, beta y)) smooth_setC).chainTo hf.smooth
  have ee : CAt ∞ eqn (z, beta y) := sm.fst.snd.fst.sub cAt_fst.snd.snd.snd
  have ez : eqn (z, beta y) = 0 := sub_eq_zero.mpr (congrArg beta hf.value)
  obtain ⟨φ, eφ, sφ, gφ, uφ⟩ := ee.exists_implicit (by decide) ez (by
    simp only [eqn, fderiv_sub_const]
    exact pivot ha hf)
  let k p := setC p (φ p)
  have sk : CAt ∞ k z := (CAt.id.prodMk sφ).chainTo (ContDiff.cAt smooth_setC)
  rw [← eφ] at hf
  refine ⟨fun p => setBeta (f (k p)) (φ p), ?_, ?_, ?_, ?_⟩
  · exact ((sk.chainTo hf.smooth).prodMk sφ).chainTo (ContDiff.cAt smooth_setBeta)
  · change setBeta (f (setC z (φ z))) (φ z) = y
    rw [hf.value, eφ]
    rfl
  · filter_upwards [sk.continuousAt.eventually hf.solves, gφ] with p hp gp
    change R (k p) (setBeta (f (k p)) (binding p))
    rw [← sub_eq_zero.mp gp]
    exact hp
  · rw [eφ] at hf
    have i := continuousAt_id (x := (z, y))
    have c : ContinuousAt (fun p => (p.1, beta p.2)) (z, y) :=
      i.fst.prodMk i.snd.fst.snd.fst
    have cx := ContinuousAt.chainTo c smooth_setC.continuous.continuousAt
    have cy := ContinuousAt.chainTo (i.snd.prodMk i.fst.snd.snd.snd)
      smooth_setBeta.continuous.continuousAt
    filter_upwards [c.eventually uφ, (cx.prodMk cy).eventually hf.unique] with p hp hu hR
    have e : f (setC p.1 (beta p.2)) = setBeta p.2 (binding p.1) := hu hR
    have d : φ p.1 = beta p.2 := hp.mp (sub_eq_zero.mpr (congrArg beta e))
    unfold k
    rw [d, e]
    rfl

end Recross

/-! ## Physical application -/

open Recross

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {d : ℕ} {H K : Harbor} {α : ℝ}

/-- The full parameters, in this order. -/
abbrev Parameters := M × ℝ × ℝ

/-- A crossed germ in all parameters. -/
abbrev Full (H K : Harbor) (α : ℝ) (G : Parameters → Cross d)
    (s : Parameters) (z : Port d) : Prop :=
  Realizes H K Prod.fst (fun p => p.2.1) (fun p => p.2.2) α G (𝓝 (s, z))

private def Direct (H K : Harbor) (α : ℝ) : Relation Parameters d :=
  fun z y => PortHop H K z.1.1 z.1.2.1 z.1.2.2 (portScale α z.2) (portScale α y.1) y.2

private abbrev Edge (H K : Harbor) (α : ℝ) : Relation Parameters d :=
  exchange (Direct H K α)

/-- Physical projection and change of units give a direct graph. -/
private theorem direct {z : Parameters × Port d} {y : Answer d} (hα : α ≠ 0)
    (h : Direct H K α z y) : GraphAt (Direct H K α) z y := by
  unfold Direct at h
  have hA := H.family h.left .past
  have hB := K.family h.right .future
  have i := CAt.id (x := z.1) (n := ∞)
  have aim := hB.aim i.fst i.snd.fst i.snd.snd
  obtain ⟨T, vT, sT, gT, uT⟩ := aim.projection h.hop
  -- Call the projection on the incoming section point.
  let vars (w : Parameters × Port d) : Vars (Port d) :=
    (w.1.1, w.1.2.1, w.1.2.2, portScale α w.2)
  let inlet w := (w.1, H.entry d .past (vars w))
  have idz := CAt.id (x := z) (n := ∞)
  have sv : CAt ∞ vars z :=
    idz.fst.fst.prodMk (idz.fst.snd.fst.prodMk
      (idz.fst.snd.snd.prodMk (idz.snd.chainTo (ContDiff.cAt contDiff_portScale))))
  have si : CAt ∞ inlet z := idz.fst.prodMk (sv.chainTo hA.cAt)
  let g w := T (inlet w)
  have sg : CAt ∞ g z := si.chainTo sT
  change g z = _ at vT
  have tg := sg.continuousAt.tendsto
  rw [vT] at tg
  refine ⟨fun w => (portScale α⁻¹ (g w).1, (g w).2),
    (sg.fst.chainTo (ContDiff.cAt contDiff_portScale)).prodMk sg.snd, ?_, ?_, ?_⟩
  · rw [vT]
    exact Prod.ext (portScale_inv hα _) rfl
  · -- Safety and positive time are open conditions.
    have t := idz.fst.continuousAt
    have tr := t.fst.prodMk_nhds (t.snd.fst.prodMk_nhds (t.snd.snd.prodMk_nhds tg.fst_nhds))
    filter_upwards [si.continuousAt.eventually gT,
      sv.continuousAt.eventually ((H.isOpen_safe d).mem_nhds h.left),
      tr.eventually ((K.isOpen_safe d).mem_nhds h.right),
      tg.snd_nhds.fst_nhds.eventually (lt_mem_nhds h.time)] with w hw hl hr ht
    have a := H.slice hl .past
    unfold Direct
    rw [portScale_inv' hα]
    exact ⟨hl, hr, hw a.good a.regJ_eq, ht⟩
  · have j := continuousAt_id (x := (z, y))
    have c := (ContinuousAt.chainTo j.fst si.continuousAt).prodMk
      ((ContinuousAt.chainTo j.snd.fst ((continuous_portScale (α := α)).continuousAt)).prodMk j.snd.snd)
    filter_upwards [c.eventually uT] with w hw hp
    have e : g w.1 = _ := hw (PortHop.hop hp)
    rw [e]
    exact Prod.ext (portScale_inv hα _) rfl

private theorem graph {z : Parameters × Port d} {y : Answer d} (hα : α ≠ 0)
    (a : Arc (Edge H K α) z y) : GraphAt (Edge H K α) z y :=
  recross a (direct hα a.self)

/-- Constructor from pointwise passages; fees need not be proved smooth. -/
theorem Realizes.of_hops {m : P → M} {h j : P → ℝ} {F : P → Cross d}
    {l : Filter (P × Port d)} {δ : P × Port d → Pair}
    (hα : α ≠ 0)
    (hpar : ∀ᶠ z in l,
      ContDiffAt ℝ ∞ m z.1 ∧ ContDiffAt ℝ ∞ h z.1 ∧ ContDiffAt ℝ ∞ j z.1)
    (hs : ∀ᶠ z in l, ContDiffAt ℝ ∞ (fun x => F x.1 x.2) z)
    (hg : ∀ᶠ z in l, ContinuousAt δ z ∧
      PortHop H K (m z.1) (h z.1) (j z.1)
        (portScale α ((F z.1).src z.2)) (portScale α ((F z.1).dst z.2)) (δ z)) :
    Realizes H K m h j α F l := by
  refine ⟨hα, hpar, hs, PortPath.of_fees ?_ hg⟩
  filter_upwards [hpar, hs] with z hp hf
  have i := continuousAt_id (x := z)
  have c := continuous_portScale (d := d) (α := α)
  let G (z : P × Port d) := F z.1
  have left := ContinuousAt.chainTo (continuousAt_src G i.snd hf.continuousAt) c.continuousAt
  have right := ContinuousAt.chainTo (continuousAt_dst G i.snd hf.continuousAt) c.continuousAt
  exact ⟨ContinuousAt.chainTo i.fst hp.1.continuousAt, (ContinuousAt.chainTo i.fst) hp.2.1.continuousAt,
    (ContinuousAt.chainTo i.fst) hp.2.2.continuousAt, left, right⟩

/-! ## Tracing edges on auxiliary parameter sets

`Trace` is a configuration in which extension follows immediately
from local uniqueness. We include fees in the output of the trace;
accordingly, agreement at one point propagates along connected sets.
-/

section

variable {I : Type*} [TopologicalSpace I]

/-- Tracing out a family of genuine edges, with an arc at the base point. -/
private structure Trace (H K : Harbor) (α : ℝ)
    (x : I → Parameters × Port d) (y : I → Answer d) (i : I) : Prop where
  ne : α ≠ 0
  cx : ContinuousAt x i
  cy : ContinuousAt y i
  edges : ∀ᶠ j in 𝓝 i, Edge H K α (x j) (y j)
  arc : Arc (Edge H K α) (x i) (y i)

private theorem Trace.extend {x : I → Parameters × Port d} {y : I → Answer d} {i : I}
    (h : Trace H K α x y i) :
    ∃ G, Full H K α G (x i).1 (x i).2 ∧
      ∀ᶠ j in 𝓝 i, G (x j).1 (x j).2 = (y j).1 := by
  obtain ⟨f, hf⟩ := graph h.ne h.arc
  refine ⟨fun p z => (f (p, z)).1, ?_,
    (hf.follow h.cx h.cy h.edges).mono fun _ e => congrArg Prod.fst e⟩
  refine Realizes.of_hops (δ := fun z => (f z).2) h.ne ?_ hf.smooth.fst.ev ?_
  · exact .of_forall fun _ => ⟨contDiffAt_fst, contDiffAt_snd.fst, contDiffAt_snd.snd⟩
  · exact (hf.smooth.snd.ev.and hf.solves).mono fun _ h => ⟨h.1.continuousAt, h.2⟩

private theorem Direct.incl {z : Parameters × Port 2} {y : Answer 2}
    (h : Direct H K α z y) (hj : z.1.2.2 ≠ 0) :
    Direct H K α (z.1, Port.incl z.2) (Port.incl y.1, y.2) := by
  simp only [Direct, portScale_incl]
  exact PortHop.incl h hj

private theorem Edge.incl {z : Parameters × Port 2} {y : Answer 2}
    (h : Edge H K α z y) (hj : z.1.2.2 ≠ 0) :
    Edge H K α (z.1, Port.incl z.2) (Port.incl y.1, y.2) :=
  Direct.incl h hj

private theorem Trace.incl {x : I → Parameters × Port 2} {y : I → Answer 2} {i : I}
    (h : Trace H K α x y i) (hj : (x i).1.2.2 ≠ 0) :
    Trace H K α (fun j => ((x j).1, Port.incl (x j).2))
      (fun j => (Port.incl (y j).1, (y j).2)) i := by
  have c := Port.incl.continuous
  refine ⟨h.ne, h.cx.fst.prodMk (ContinuousAt.chainTo h.cx.snd c.continuousAt),
    (ContinuousAt.chainTo h.cy.fst c.continuousAt).prodMk h.cy.snd, ?_, ?_⟩
  · exact (h.edges.and (h.cx.fst.snd.snd.eventually_ne hj)).mono fun _ h => h.1.incl h.2
  · obtain ⟨v, e, cv, dv, hv⟩ := h.arc
    exact ⟨fun t => (Port.incl (v t).1, (v t).2), congrArg (fun y => (Port.incl y.1, y.2)) e,
      (ContinuousAt.chainTo cv.fst c.continuousAt).prodMk cv.snd, dv, hv.mono fun _ h => h.incl hj⟩

private theorem Trace.comp {x : I → Parameters × Port d} {y : I → Answer d}
    {i : I} {r : I → I} (h : Trace H K α x y (r i)) (hr : ContinuousAt r i) :
    Trace H K α (x ∘ r) (y ∘ r) i :=
  ⟨h.ne, h.cx.comp hr, h.cy.comp hr, hr.eventually h.edges, h.arc⟩

private theorem Trace.agree {x : I → Parameters × Port d} {y z : I → Answer d}
    {s : Set I} (hs : IsPreconnected s)
    (hy : ∀ i ∈ s, Trace H K α x y i)
    (hz : ∀ i ∈ s, ContinuousAt z i ∧ ∀ᶠ j in 𝓝 i, Edge H K α (x j) (z j))
    (h : ∃ i ∈ s, y i = z i) :
    y =ᶠ[𝓝ˢ s] z := by
  let u := {i | y i = z i}
  have he {i} (hi : i ∈ s) (e : y i = z i) : i ∈ interior u := by
    have t := hy i hi
    obtain ⟨_, hf⟩ := graph t.ne t.arc
    have a := hf.follow t.cx t.cy t.edges
    rw [e] at hf
    have b := hf.follow t.cx (hz i hi).1 (hz i hi).2
    exact mem_interior_iff_mem_nhds.mpr ((a.and b).mono fun _ h => h.1.symm.trans h.2)
  have hc : s ⊆ interior u ∪ interior uᶜ := by
    intro i hi
    by_cases e : y i = z i
    · exact .inl (he hi e)
    · exact .inr (mem_interior_iff_mem_nhds.mpr
        (((hy i hi).cy.prodMk (hz i hi).1) (isClosed_diagonal.isOpen_compl.mem_nhds e)))
  obtain ⟨i, hi, e⟩ := h
  have hu := hs.subset_left_of_subset_union isOpen_interior isOpen_interior
    (disjoint_compl_right.mono interior_subset interior_subset) hc ⟨i, hi, he hi e⟩
  exact mem_nhdsSet_iff_forall.mpr fun _ hj => mem_interior_iff_mem_nhds.mp (hu hj)

end

private theorem Direct.reflect {z : Parameters × Port 3} {y : Answer 3}
    (h : Direct H K α z y) :
    Direct H K α (z.1, Port.equator 3 z.2) (Port.equator 3 y.1, y.2) := by
  have e (w : Port 3) : portScale α (Port.equator 3 w) =
      Port.equator 3 (portScale α w) :=
    Prod.ext (map_smul (Center.equator 3) α w.1).symm rfl
  simp only [Direct, e]
  exact PortHop.reflect h

private theorem Edge.reflect {z : Parameters × Port 3} {y : Answer 3}
    (h : Edge H K α z y) :
    Edge H K α (z.1, Port.equator 3 z.2) (Port.equator 3 y.1, y.2) :=
  Direct.reflect h

/-! ## Families of passages -/

namespace Realizes
variable {m : P → M} {h j : P → ℝ}

private def setup (m : P → M) (h j : P → ℝ) (z : P × Port d) : Parameters × Port d :=
  ((m z.1, h z.1, j z.1), z.2)

private theorem trace_of_diff {F : P → Cross d} {l : Filter (P × Port d)} [OpenFilter l]
    (hα : α ≠ 0)
    (hd : ∀ᶠ z in l, DifferentiableAt ℝ (F z.1) z.2)
    (hp : PortPath H K (fun z => m z.1) (fun z => h z.1) (fun z => j z.1)
      (fun z => portScale α ((F z.1).src z.2)) (fun z => portScale α ((F z.1).dst z.2)) l) :
    ∃ δ : P × Port d → Pair,
      ∀ᶠ z in l, Trace H K α (setup m h j) (fun z => (F z.1 z.2, δ z)) z := by
  obtain ⟨δ, g⟩ := hp.fees
  use δ
  filter_upwards [hp.cont, hd, OpenFilter.eventually_nhds g] with z c dF hz
  obtain ⟨cm, ch, cj, cl, cr⟩ := c
  -- Recover joint continuity by reading off port coordinates.
  have v : ContinuousAt (fun w => F w.1 w.2) z := by
    have a := cr.fst.prodMk (cl.snd.snd.prodMk cr.snd.snd)
    have b := ContinuousAt.chainTo a (continuous_portScale (α := α⁻¹)).continuousAt
    exact b.congr_of_eventuallyEq (.of_forall fun _ => (portScale_inv hα _).symm)
  have cy := v.prodMk hz.self_of_nhds.1
  refine ⟨hα, (cm.prodMk (ch.prodMk cj)).prodMk continuousAt_snd,
    cy, hz.mono (fun _ h => h.2), ?_⟩
  -- Vary just the outlet binding.
  have d : DifferentiableAt ℝ (setC z) (binding z) :=
    (smooth_setC.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) _
  exact ⟨_, rfl, (ContinuousAt.chainTo d.continuousAt) cy, (DifferentiableAt.chainTo d.snd dF).snd.fst,
    (d.continuousAt.eventually hz).mono fun _ h => h.2⟩

private theorem traces {F : P → Cross d} {l : Filter (P × Port d)} [OpenFilter l]
    (a : Realizes H K m h j α F l) :
    ∃ δ : P × Port d → Pair,
      ∀ᶠ z in l, Trace H K α (setup m h j) (fun z => (F z.1 z.2, δ z)) z :=
  trace_of_diff a.ne (a.eventually.mono fun _ h => h.passes.diff) a.path

theorem extend {F : P → Cross d} {z : P × Port d} (a : Realizes H K m h j α F (𝓝 z)) :
    ∃ G, Full H K α G (m z.1, h z.1, j z.1) z.2 ∧
      ∀ᶠ w in 𝓝 z, G (m w.1, h w.1, j w.1) w.2 = F w.1 w.2 := by
  obtain ⟨_, h⟩ := a.traces
  exact h.self_of_nhds.extend

theorem lift {F : P → Cross 2} {z : P × Port 2} (a : Realizes H K m h j α F (𝓝 z))
    (hj : j z.1 ≠ 0) :
    ∃ G, Full H K α G (m z.1, h z.1, j z.1) (Port.incl z.2) ∧
      ∀ᶠ w in 𝓝 z, G (m w.1, h w.1, j w.1) (Port.incl w.2) = Port.incl (F w.1 w.2) := by
  obtain ⟨_, h⟩ := a.traces
  exact (h.self_of_nhds.incl hj).extend

theorem of_diff {F : P → Cross d} {l : Filter (P × Port d)} [OpenFilter l]
    (hα : α ≠ 0)
    (hpar : ∀ᶠ z in l,
      ContDiffAt ℝ ∞ m z.1 ∧ ContDiffAt ℝ ∞ h z.1 ∧ ContDiffAt ℝ ∞ j z.1)
    (hd : ∀ᶠ z in l, DifferentiableAt ℝ (F z.1) z.2)
    (hp : PortPath H K (fun z => m z.1) (fun z => h z.1) (fun z => j z.1)
      (fun z => portScale α ((F z.1).src z.2)) (fun z => portScale α ((F z.1).dst z.2)) l) :
    Realizes H K m h j α F l := by
  obtain ⟨_, ht⟩ := trace_of_diff hα hd hp
  refine ⟨hα, hpar, ?_, hp⟩
  filter_upwards [ht, hpar] with z hz par
  obtain ⟨G, g, he⟩ := hz.extend
  have c := par.1.prodMk (par.2.1.prodMk par.2.2)
  have e : ContDiffAt ℝ ∞ (setup m h j) z :=
    (ContDiffAt.chainTo contDiffAt_fst c).prodMk contDiffAt_snd
  exact (ContDiffAt.chainTo e g.contDiffAt).congr_of_eventuallyEq (he.mono fun _ h => h.symm)

/-- Reflection identity on a patch carrying a continuous lift. -/
theorem reflect_patch {F : P → Cross 3} {s : Set (P × Port 3)}
    (a : Realizes H K m h j α F (𝓝ˢ s)) (hs : IsPreconnected s)
    (href : ∀ z ∈ s, (z.1, Port.equator 3 z.2) ∈ s)
    (hz : ∃ z ∈ s, z.2.1.2 = 0) :
    ∀ᶠ w in 𝓝ˢ s, F w.1 (Port.equator 3 w.2) = Port.equator 3 (F w.1 w.2) := by
  -- The trace including fees agrees with its reflection at the planar point,
  -- hence everywhere by connectedness and local uniqueness.
  let r (w : P × Port 3) := (w.1, Port.equator 3 w.2)
  have c := (Port.equator 3).continuous
  have cr : Continuous r := continuous_fst.prodMk (c.comp continuous_snd)
  obtain ⟨δ, g⟩ := a.traces
  let y (w : P × Port 3) := (F w.1 w.2, δ w)
  let b (w : P × Port 3) := (Port.equator 3 (F w.1 w.2), δ w)
  have t : ∀ i ∈ s, Trace H K α (setup m h j) y i :=
    fun _ hi => (g.filter_mono (nhds_le_nhdsSet hi)).self_of_nhds
  suffices y ∘ r =ᶠ[𝓝ˢ s] b from this.mono fun _ h => congrArg Prod.fst h
  apply Trace.agree hs (fun i hi => (t _ (href i hi)).comp cr.continuousAt)
  · intro i hi
    have e := (t i hi).cy
    exact ⟨(ContinuousAt.chainTo e.fst c.continuousAt).prodMk e.snd,
      (t i hi).edges.mono fun _ h => h.reflect⟩
  · obtain ⟨z, hs, hz⟩ := hz
    have e := (a.mono (nhds_le_nhdsSet hs)).passes.planar_iff.mp hz
    have fix : r z = z := Prod.ext rfl (Port.equator_self hz)
    exact ⟨z, hs, (congrArg y fix).trans (Prod.ext (Port.equator_self e).symm rfl)⟩

theorem reflect {F : P → Cross 3} {z : P × Port 3}
    (a : Realizes H K m h j α F (𝓝 z)) (hz : z.2.1.2 = 0) :
    ∀ᶠ w in 𝓝 z, F w.1 (Port.equator 3 w.2) = Port.equator 3 (F w.1 w.2) := by
  rw [← nhdsSet_singleton] at a ⊢
  refine a.reflect_patch isPreconnected_singleton ?_ ⟨z, rfl, hz⟩
  rintro _ rfl
  exact Prod.ext rfl (Port.equator_self hz)

end Realizes

namespace Passes
variable {m : M} {h j : ℝ}

theorem extend {F : Cross d} {z : Port d} (a : F.Passes H K m h j α (𝓝 z)) :
    ∃ G, Full H K α G (m, h, j) z ∧ G (m, h, j) =ᶠ[𝓝 z] F := by
  obtain ⟨G, g, e⟩ := (a.const (r := 𝓝 ((0 : ℝ), z)) continuousAt_snd).extend
  exact ⟨G, g, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e⟩

theorem lift {F : Cross 2} {z : Port 2} (a : F.Passes H K m h j α (𝓝 z)) (hj : j ≠ 0) :
    ∃ G, Full H K α G (m, h, j) (Port.incl z) ∧
      ∀ᶠ w in 𝓝 z, G (m, h, j) (Port.incl w) = Port.incl (F w) := by
  obtain ⟨G, g, e⟩ := (a.const (r := 𝓝 ((0 : ℝ), z)) continuousAt_snd).lift hj
  exact ⟨G, g, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e⟩

theorem of_diff {F : Cross d} {l : Filter (Port d)} [OpenFilter l]
    (hα : α ≠ 0) (hd : ∀ᶠ z in l, DifferentiableAt ℝ F z)
    (hp : PortPath H K (fun _ => m) (fun _ => h) (fun _ => j)
      (fun z => portScale α (F.src z)) (fun z => portScale α (F.dst z)) l) :
    F.Passes H K m h j α l := by
  have a : Realizes H K (fun _ => m) (fun _ => h) (fun _ => j) α (fun _ => F)
      (𝓝 (0 : ℝ) ×ˢ l) :=
    .of_diff hα (.of_forall fun _ => ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const⟩)
      (tendsto_snd.eventually hd) (hp.comp tendsto_snd (.of_forall fun _ => continuousAt_snd))
  exact a.restrict (tendsto_const_nhds.prodMk tendsto_id)

theorem reflect {F : Cross 3} {z : Port 3} (a : F.Passes H K m h j α (𝓝 z))
    (hz : z.1.2 = 0) :
    ∀ᶠ w in 𝓝 z, F (Port.equator 3 w) = Port.equator 3 (F w) := by
  have e := (a.const (r := 𝓝 ((0 : ℝ), z)) continuousAt_snd).reflect hz
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e

end Passes

/-- Substitute spin variations into the full family. -/
theorem Full.spin {G : Parameters → Cross d} {T : Setup} {u : ℝ} {z : Port d}
    (a : Full H K α G (T.m, T.h, T.spin u) z) :
    Realizes H K (fun _ => T.m) (fun _ => T.h) T.spin α (fun v => G (T.m, T.h, T.spin v))
      (𝓝 (u, z)) := by
  have h : ContDiff ℝ ∞ (fun v => (T.m, T.h, T.spin v)) :=
    contDiff_const.prodMk (contDiff_const.prodMk T.spin_contDiff)
  have ht : ContinuousAt (fun z => ((T.m, T.h, T.spin z.1), z.2)) (u, z) :=
    (h.continuous.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  exact a.comp (g := fun v => (T.m, T.h, T.spin v)) ht (Eventually.of_forall fun _ => h.contDiffAt)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Cross
