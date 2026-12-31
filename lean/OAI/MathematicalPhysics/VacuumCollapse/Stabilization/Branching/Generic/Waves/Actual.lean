module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# Actual probes with rods fixed

Given two page inputs of polynomial budget, obtain the actual station
cube for the comparison theorem (see Xp), using a chart as in `Station.Chart`.
This version, for genericity probes, keeps the rods fixed, so that
only the wires appear as correction columns.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Generic
open Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

structure PageOK (R : ℝ) (u : Hy Page) : Prop where
  size (j : ℕ) : Weyl.size j u ≲[poly] 1
  support : Ev (Function.support u ⊆ Page.box R)

section
variable {θ : Turf} {n : ℕ} {B : Finset Meter}

def rz (a : Atelier θ n B) (x : View B) (u v : Page) : HC (View B) :=
  a.release (x.1 + (mark 0 • u + mark 1 • v), a.solve x)

structure Letter [Cusp.Engine] (a : Atelier θ n B) (U : Set (View B)) (x : View B)
    (u v : Hy Single) (q : HC (View B)) : Prop where
  root : Ev (vertex ∅ q = x)
  fst : Ev (OnCube two (q.1 = x.1 + pages u v))
  z : Ev (OnCube two ((a.play q).z = a.solve x))
  mem : Ev (OnCube two (q ∈ U))
  near (t : Hy (Finset ℕ)) : Ev (t ⊆ two) → Near (𝓝 x) (vertex t q)
  boxed : View.Boxed poly (box two) q
  played : Shot.Boxed poly (box two) (a.play q)
  cast : Cast (a.play x).toTake u v (fun i : Fin n => a.recipe.wires i)
    (a.play q).toTake ((a.play q).delta - (a.play x).delta)

class ActualAPI [Cusp.Engine] : Prop where
  letter {θ : Turf} {n : ℕ} {B : Finset Meter} {a : Atelier θ n B}
      {s : Console θ} {R : ℝ} {U V : Set (View B)} {x : View B}
      {u v : Hy Single} :
    a.Chart s R U V → x ∈ U → PageOK R u.1 → PageOK R v.1 →
      Letter a U x u v (rz a x u.1 v.1)

end

/-! ## Boxes of tiny page perturbations -/

variable {R : ℝ} {u v : Hy Page}

lemma PageOK.near (hu : PageOK R u) {t : Hy ℝ} (ht : t ≺[poly] 1) :
    Near (𝓝 (0 : Page)) (t • u) := by
  rw [Near, (Weyl.size_withSeminorms _ _).tendsto_nhds]
  intro j ε hε
  suffices Ev (‖t‖ * Weyl.size j u < ε) by
    simpa only [Ev, sub_zero, map_smul_eq_mul] using this
  ugrow [ht, hu.size j, hε]

namespace Probe

lemma box_spike {E : Type*} [AddCommGroup E] [Module ℝ E] {q : Gauge E} (hq : q.Valid)
    {b : Ultra.Box} {i : ℕ} (hi : i ∈ b.axes) {u : E} {r : ℝ} (hu : q u r) :
    q.box b ((if i ∈ bits then b.len i else 0) • u) r := by
  rw [← zero_add r]
  refine hq.box_of_peel hi (Gauge.box_congr (hq.box _).zero ?_) ?_
  · intro j hj
    simp [show i ∉ bits from Finset.notMem_mono hj (Finset.notMem_erase _ _)]
  · rw [mul_comm r, ← abs_of_pos (b.pos i)]
    refine Gauge.box_congr (hq.box_const (hq.smul (b.len i) hu) _) ?_
    intro j hj
    simp [abs_of_pos (b.pos i), cshift, vertex,
      show i ∉ bits from Finset.notMem_mono hj (Finset.notMem_erase _ _)]

/-- Cube of page perturbations with near-base vertices and the polynomial bounds. -/
structure Message (b : Hy Ultra.Box) (p : Page) (q : HC Page) : Prop where
  near (t : Hy (Finset ℕ)) : Near (𝓝 p) (vertex t q)
  boxed (j : ℕ) : q ≲g[poly, (Page.gauge j).box b] 1

variable {b : Hy Ultra.Box} {p p' : Page} {q q' : HC Page}

lemma pg_valid (j) : EvValid (Page.gauge j) := Ev.of_forall (Page.gauge_valid j)

lemma Message.add (h : Message b p q) (h' : Message b p' q') :
    Message b (p+p') (q+q') :=
  ⟨fun t => (h.near t).add (h'.near t),
    fun j => ((pg_valid j).box b).add (h.boxed j) (h'.boxed j)⟩

lemma Message.const (b) (p : Page) : Message b p p :=
  ⟨fun _ => .const p, fun j =>
    GBound.const_box ⟨Weyl.size j p, .of_forall le_rfl, .const _⟩ (pg_valid j) b⟩

lemma Message.spike {t : Hy ℝ} (hu : PageOK R u) (ht : t ≺[poly] 1) (i : ℕ)
    (hb : Ev (i ∈ b.axes ∧ b.len i = t)) :
    Message b 0 ((if i ∈ bits then t else 0) • u) := by
  constructor
  · intro z
    apply hu.near
    have h : Ev (|(if i ∈ z then t else 0)| ≤ |t|) := .of_forall (by intro; split <;> simp)
    ugrow [h, ht]
  · intro j
    refine ⟨Weyl.size j u, hb.mono ?_, hu.size j⟩
    rintro _ ⟨hi, he⟩
    dsimp only
    rw [← he]
    exact box_spike (Page.gauge_valid j) hi le_rfl

lemma Message.pair (hu : PageOK R u) (hv : PageOK R v) :
    Message (box two) 0 (mark 0 • u + mark 1 • v) :=
  (zero_add (0 : Page)) ▸ (spike hu step_tiny 0 (.of_forall ⟨by simp [box, two], rfl⟩)).add
    (spike hv step_tiny 1 (.of_forall ⟨by simp [box, two], rfl⟩))

variable {B : Finset Meter} {z : Volts B} {U V : Set (View B)}

lemma Message.post (h : Message b p q) (z : Volts B) :
    View.Boxed poly b (q,z) :=
  ⟨h.boxed, GBound.const_box (gbound_ofNorm_iff.mpr (.const _))
    (Ev.of_forall Gauge.ofNorm_valid) b⟩

lemma Message.inside (h : Message b p q) (ho : IsOpen U) (hx : (p,z) ∈ U) :
    Ev (b.At ((q,z) ∈ U)) := by
  have he : Ev (∀ t, (vertex t q, z) ∈ U) := ev_forall.mpr fun t =>
    ((h.near t).prodMk (.const z)).open ho hx
  exact he.mono fun ha _ _ => ha bits

/-! ## The cast -/

variable [Cusp.Engine] {θ : Turf} {n : ℕ}
variable {a : Atelier θ n B} {s : Console θ} {x y : View B}

lemma table {t : HC (Shot θ n B)} (h : Shot.Boxed poly b t) :
    t.image ≲g[poly, (Take.brightness θ).box b] 1 := by
  refine (EvValid.box_prod_iff (Ev.of_forall Ground.Iso_valid) (Ev.of_forall
    ((Gauge.ofNorm_valid.cube _ _).prod Ground.Wave_valid))).mpr ⟨h.u, ?_⟩
  exact (EvValid.box_prod_iff (Ev.of_forall (Gauge.ofNorm_valid.cube _ _))
    (Ev.of_forall Ground.Wave_valid)).mpr ⟨h.slots, h.rem⟩

variable (h : a.Chart s R U V)
include h

lemma row (hx : x ∈ U) (hy : y ∈ U) : Row (a.play x).toTake (a.play y).toTake :=
  let cx := h.cast x hx
  let cy := h.cast y hy
  ⟨cy.period.trans cx.period.symm,
    congrArg Ha.Scene.setup (cy.scene.trans cx.scene.symm),
    cy.cut.trans cx.cut.symm, cy.damp.trans cx.damp.symm, cy.rates.trans cx.rates.symm,
    (h.play_cold hy).1, (h.air hy).on⟩

lemma chart_tape (hx : x ∈ U) :
    (a.play x).tape = a.recipe.seed.1 + a.insert x.1 +
      (a.recipe.blade B (a.play x).z).1 + a.recipe.wind n (a.play x).delta :=
  (h.cast x hx).tape

lemma tape (hx : x ∈ U) (hy : y ∈ U) (r : Page) (hr : r ∈ Page.supported (Page.box R))
    (he : y.1 = x.1 + r) :
    (a.play y).tape = (a.play x).tape + Page.long θ r +
      ((a.recipe.blade B ((a.play y).z - (a.play x).z)).1 +
        a.recipe.wind n ((a.play y).delta - (a.play x).delta)) := by
  rw [chart_tape h hx, chart_tape h hy, he, map_add, h.insert_eq r hr, map_sub, map_sub,
    Prod.fst_sub]
  abel

omit h [Cusp.Engine] in
lemma regular {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d : HC E} (hd : d ≲g[poly, Gauge.ofNorm.box (box two)] 1) :
    Regular two d := fun _ ht =>
  gbound_ofNorm_iff.mp (hd.coeff (.of_forall (fun [_] => ht)))

omit h [Cusp.Engine] in
lemma page_pair [UIdx] [CIdx] (l r : Single) : pages l r = mark 0 • l.1 + mark 1 • r.1 := by
  simp [pages, blend]

variable {l r : Hy Single}

/-- Also works when the rods move. -/
lemma cast_cube (hx : x ∈ U) (hl : PageOK R l.1) (hr : PageOK R r.1)
    {w : HC (View B)}
    (hroot : Ev (vertex ∅ w = x)) (hfst : Ev (OnCube two (w.1 = x.1 + pages l r)))
    (hw : Ev (OnCube two (w ∈ U))) (hb : Shot.Boxed poly (box two) (a.play w))
    {m : ℕ} {cols : Fin m → Page} {d : HC (SmoothBranching.V m)}
    (hc : ∀ i, Page.Built θ (cols i)) (hd : Regular two d) (hz : Ev (vertex ∅ d = 0))
    (he : Ev (OnCube two
      ((a.recipe.blade B ((a.play w).z - (a.play x).z)).1 +
        a.recipe.wind n ((a.play w).delta - (a.play x).delta) =
      Pure.wind cols d))) :
    Cast (a.play x).toTake l r cols (a.play w).toTake d := by
  refine ⟨hroot.mono (fun hi => congrArg (fun v => (a.play v).toTake) hi),
    hw.mono (fun hwi _ hm => row h hx (hwi hm)), table hb, hc, ?_, hd, hz⟩
  filter_upwards [hl.support, hr.support, hfst, hw, he] with i hli hri hfi hwi hei
  intro _ hm
  rw [tape h hx (hwi hm) _ _ (hfi hm), hei hm]
  rw [page_pair]
  exact (Page.supported _).add_mem ((Page.supported _).smul_mem _ hli)
    ((Page.supported _).smul_mem _ hri)

theorem letter (hx : x ∈ U) (hl : PageOK R l.1) (hr : PageOK R r.1) :
    Letter a U x l r (rz a x l.1 r.1) := by
  let q : HC Page := x.1 + (mark 0 • l.1 + mark 1 • r.1)
  let y : HC (View B) := (q, a.solve x)
  let w : HC (View B) := a.release y
  have hm : Message (box two) x.1 q := by
    simpa only [add_zero] using (Message.const (box two) x.1).add (Message.pair hl hr)
  have hxv := h.level hx
  have hy : Ev (OnCube two (y ∈ V)) := hm.inside h.open_v hxv
  have hroot : Ev (vertex ∅ w = x) := .of_forall (by
    intro i
    simpa [w, y, q, mark, vertex, Atelier.level] using h.release_level hx)
  have hfst : Ev (OnCube two (w.1 = x.1 + pages l r)) :=
    .of_forall (by intros; intro _ _; rw [page_pair]; rfl)
  have hz : Ev (OnCube two ((a.play w).z = a.solve x)) :=
    hy.mono fun hv _ ht => ((congrArg Shot.z (h.play_release (hv ht))).trans (h.raw_z (hv ht)))
  have hw : Ev (OnCube two (w ∈ U)) :=
    hy.mono fun hv _ ht => h.release (hv ht)
  have hd : Ev ((box two).dim ≤ 6) := .of_forall (by intro; change two.card ≤ 6; decide)
  have hwb : View.Boxed poly (box two) w := h.release_box hd hy (hm.post _)
  have hb := h.play_box hd hw hwb
  change Letter _ _ _ _ _ w
  refine ⟨hroot, hfst, hz, hw, fun t _ => ?_, hwb, hb, ?_⟩
  · rw [← h.release_level hx]
    exact ((hm.near t).prodMk (.const (a.solve x))).map_nhds
      ((h.release_cont _ hxv).continuousAt (h.open_v.mem_nhds hxv))
  · refine cast_cube h hx hl hr hroot hfst hw hb h.built.wires
      ((regular hb.delta).sub (.const _)) ?_ ?_
    · exact hroot.mono fun hi => sub_eq_zero.mpr (congrArg (fun v => (a.play v).delta) hi)
    · filter_upwards [hz] with i hi
      intro _ ht
      rw [hi ht, h.z x hx, sub_self, map_zero, Prod.fst_zero, zero_add, Pure.wind_apply]
      rfl

end Probe

theorem makeActualAPI [Cusp.Engine] : ActualAPI where
  letter h := Probe.letter h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Generic.Waves.makeActualAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
