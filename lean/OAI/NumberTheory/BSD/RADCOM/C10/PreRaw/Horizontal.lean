module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Live
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped
import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced

/-!
# Continuity and scaling of horizontal pressure on live presentations

Via the two-sided clamp estimate on whole presentations: upper and
lower bounds for restricted pressure are continuous and both converge
pointwise to it.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

open Set Filter Topology

private def Targets {X ι : Type*} (v : X → Prop) (p : Pens ι X) := ∀ i, v (p.tgt i)

private theorem Targets.push {X ι : Type*} {v : X → Prop} {p : Pens ι X} (h : Targets v p)
    {x} (hx : v x) (s) : Targets v (p.push s x) :=
  fun | .inl i => h i | .inr _ => hx

private theorem fiber {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y → Z) (h : Continuous fun p : X × Y => f p.1 p.2) (x : X) :
    Continuous (f x) :=
  h.comp ((continuous_const (y := x)).prodMk continuous_id)

private theorem squeeze {X : Type*} [TopologicalSpace X] {f : X → ℝ} {l r : ℝ → X → ℝ}
    (left : ∀ s, l s ≤ f) (right : ∀ s, f ≤ r s)
    (cl : ∀ s ≥ 0, Continuous (l s)) (cr : ∀ s ≥ 0, Continuous (r s))
    (tl : ∀ x, Tendsto (fun s => l s x) atTop (𝓝 (f x)))
    (tr : ∀ x, Tendsto (fun s => r s x) atTop (𝓝 (f x))) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr (fun x => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · obtain ⟨s,h,p⟩ := (((tl x).eventually (lt_mem_nhds ha)).and (eventually_ge_atTop 0)).exists
    filter_upwards [((cl s p).tendsto x).eventually (lt_mem_nhds h)] with y hy
    exact lt_of_lt_of_le hy (left s y)
  · obtain ⟨s,h,p⟩ := (((tr x).eventually (gt_mem_nhds ha)).and (eventually_ge_atTop 0)).exists
    filter_upwards [((cr s p).tendsto x).eventually (gt_mem_nhds h)] with y hy
    exact lt_of_le_of_lt (right s y) hy

section Principle
variable {G : Sheet} [G.Ab] [G.Length] {s : G.Slice}
variable {v : G.Cut → Prop} (a : v s.lo) (b : v s.hi)
variable {ι : Type} [Fintype ι] {p : Pens ι G.Cut}
    (hp : p.Nonneg)
include a b hp

private theorem cont_P (hv : Targets v (p.map s.pull)) {X : Type*} [TopologicalSpace X] {D d : X → Deg G.Cut ℝ}
    (g : ∀ x, (D x).Good) (h : ∀ x, (D x).Sliced s (d x))
    (cont : ∀ {κ : Type} [Fintype κ] {q : Pens κ G.Cut},
      q.Nonneg → Targets v q → ∀ t, Continuous (fun x => (D x).P q t))
    (l : Continuous (fun x => (D x).deg s.lo))
    (r : Continuous (fun x => (D x).deg s.hi))
    (t) :
    Continuous (fun x => (d x).P p t) := by
  simp_rw [fun x => (h x).P_pull (g x).closedLaw.toFeasible p t]
  refine Continuous.sub ?_ (l.sub continuous_const)
  let q := p.map s.pull
  have n := hp.map s.pull
  let A w x := (D x).clamped q t s.lo s.hi w
  let B u w x := (D x).clamped q t u u w - (D x).pObj q t u
  have cc {w} (hw : 0 ≤ w) {u z} (hu : v u) (hz : v z) :
      Continuous (fun x => (D x).clamped q t u z w) :=
    (cont ((n.push hw u).push hw z) ((hv.push hu _).push hz _) _).sub continuous_const
  have bc {w} (hw : 0 ≤ w) {u} (hu : v u) (k : Continuous (fun x => (D x).deg u)) :
      Continuous (B u w) :=
    (cc hw hu hu).sub (by unfold Deg.pObj; fun_prop)
  have ta x := (g x).tendsto_clamped (h x).lo (h x).hi s.lo_le_hi n t
  have tb x {u} (hu : (D x).Reg u) : Tendsto (fun w => B u w x) atTop (𝓝 0) := by
    simpa [q] using ((g x).relativeLaw.tendsto_clamped_diag hu n t).sub_const ((D x).pObj q t u)
  refine squeeze (l := fun w x => A w x - B s.hi w x - B s.lo w x) (r := A) ?_
    (fun w x => (g x).closedLaw.restrict_le_clamped ⟨_, (h x).lo, le_rfl, s.lo_le_hi⟩ q t w)
    (fun _ hw => ((cc hw a b).sub (bc hw b r)).sub (bc hw a l))
    (fun _ hw => cc hw a b) ?_ ta
  · intro w x
    exact sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr ((g x).closedLaw.clamped_bound n (h x).lo (h x).hi s.lo_le_hi t w))
  · intro x
    simpa using ((ta x).sub (tb x (h x).hi)).sub (tb x (h x).lo)

private theorem scale_slice (hv : Targets v (p.map s.pull))
    {D D' d d' : Deg G.Cut ℝ} {c : ℝ} (hc : 0 < c)
    (g : D.Good) (g' : D'.Good) (h : D.Sliced s d) (h' : D'.Sliced s d')
    (eq : ∀ {κ : Type} [Fintype κ] {q : Pens κ G.Cut},
      q.Nonneg → Targets v q → ∀ t, D'.P (q.scale c) (c*t) = c * D.P q t)
    (l : D'.deg s.lo = c * D.deg s.lo)
    (t) : d'.P (p.scale c) (c*t) = c * d.P p t := by
  let q := p.map s.pull
  have n : q.Nonneg := hp.map _
  have k : (D'.restrict (· ∈ Icc s.lo s.hi)).P (q.scale c) (c*t) =
      c * (D.restrict (· ∈ Icc s.lo s.hi)).P q t := by
    have t₁ := (g.tendsto_clamped h.lo h.hi s.lo_le_hi n t).const_mul c
    have t₂ := (g'.tendsto_clamped h'.lo h'.hi s.lo_le_hi (n.scale hc.le) (c*t)).comp
      (tendsto_id.const_mul_atTop hc)
    refine tendsto_nhds_unique_of_eventuallyEq t₂ t₁ ?_
    filter_upwards [eventually_ge_atTop 0] with w hw
    simp only [Function.comp_apply, Deg.clamped, id_eq, ← Pens.scale_push, ← mul_add]
    rw [eq ((n.push hw _).push hw _) ((hv.push a _).push b _)]
    ring
  rw [h'.P_pull g'.closedLaw.toFeasible, h.P_pull g.closedLaw.toFeasible,
    ← Pens.scale_map, k, Deg.score, Deg.score, l]
  dsimp only [q]
  ring

end Principle

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
variable {E : Engine} {C A : Type} [Fintype C] [Fintype A] [Nonempty C] [Nonempty A]

namespace Live
variable {p : E.P C} {a : A ↪ C} (h : E.Live p a) (g : HMat A)
    {ι : Type} [Fintype ι] {q : Pens ι E.D.G.Cut} (n : q.Nonneg)
    (v : ∀ i, E.Regular p a (q.tgt i))
include h n v

theorem continuous_P (t) :
    Continuous (fun x =>
      (E.D.D (E.obj p (allH (pad a x)) (-g.quad x))).P q t) := by
  let D x := E.D.D (E.whole p.y (allH (pad a x)) (-g.quad x))
  have cg (z : HMat A) : Continuous (fun x => z.quad x) :=
    fiber HMat.quad HMat.continuous_quad z
  have e {u} (hu : (E.S.read a p.y).OK u) : Continuous (fun x => (D x).deg u) := by
    exact ((cg ((E.S.read a p.y).q u)).add ((cg g).neg.mul
      (continuous_const (y := len u)))).congr (fun x => (E.whole_agrees hu (E.atH a x) (-g.quad x)).2.symm)
  refine cont_P (s := p.s) (v := E.S.Vis C p.y) h.lo.visible h.hi.visible n
    (fun i => (v i).vis.2) (D := D) (fun _ => E.whole_good ..)
    (fun x => h.sliced (E.atH a x) _) ?_ (e h.lo) (e h.hi) t
  intro _ _ _ nn hv w
  have cp : Continuous (pad a) :=
    fiber (fun i j => i * j) QMat.continuous_mul (QMat.select a).adj
  have ct := cp.prodMk ((continuous_const (y := w)).add (cg g).neg)
  exact ((E.law.continuous_P nn hv).comp ct).congr
    (fun x => (E.whole_pressure (E.atH a x) nn hv (-g.quad x) w).symm)

theorem scale_P (x) {s : ℝ} (hs : 0 < s) {c} (hc : E.At a c (s • x)) (t) :
    (E.D.D (E.obj p c (-g.quad (s • x)))).P (q.scale (s^2)) (s^2*t) =
      s^2 * (E.D.D (E.obj p (allH (pad a x)) (-g.quad x))).P q t := by
  have hx := E.atH a x
  refine scale_slice (v := E.S.Vis C p.y) h.lo.visible h.hi.visible n
    (fun i => (v i).vis.2) (sq_pos_of_pos hs)
    (E.whole_good ..) (E.whole_good ..)
    (h.sliced hx _) (h.sliced hc _) ?_ ?_ t
  · intro _ _ r rn rv w
    rw [E.whole_pressure hc (rn.scale (sq_nonneg _)) rv, E.whole_pressure hx rn rv,
      HMat.quad_smul, ← mul_neg, ← mul_add]
    change (E.S.h C p.y (_ * (s • x))).P _ _ = _
    rw [QMat.mul_smul]
    exact E.law.scale_P rn rv _ _ s hs
  · rw [(E.whole_agrees h.lo hc _).2, (E.whole_agrees h.lo hx _).2,
        HMat.quad_smul, HMat.quad_smul]
    ring

theorem at_P {x c} (hc : E.At a c x) (t) :
    (E.D.D (E.obj p c (-g.quad x))).P q t =
      (E.D.D (E.obj p (allH (pad a x)) (-g.quad x))).P q t := by
  simpa using h.scale_P g n v x zero_lt_one (c := c) ((one_smul ℝ x).symm ▸ hc) t

end Live
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
