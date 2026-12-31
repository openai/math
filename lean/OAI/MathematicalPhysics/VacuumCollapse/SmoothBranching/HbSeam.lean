module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Intrinsic data at a bridge; dynamics in a cell

* The bridge condition is independent of cut.
* In a cell, wing coordinates yield a tautological constraint at the seam
  (the leaf is Legendrian, and there is a longitudinal factor or pitch);
  the pitch is related to frequency return.
* Within the open box, a fixed ray (including frequency) is exactly
  the central fixed ray at zero detuning. This gives a bridge.
* The linearization of detuning there measures the variation of ray return.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

open scoped Hb.Snappy

section
namespace Bichar.Cut

/-! ## Descending through projectivization -/

variable {n : ℕ∞ω} {a b : Cut} {e : Phase}

lemma seam_valid_normed : a.Valid (normed e) ↔ a.Valid e := by
  obtain ⟨r, hr, he⟩ := exists_rescale e
  rw [he, valid_rescale hr]

lemma seam_chart_normed (a : Cut) (e : Phase) : a.chart (normed e) = a.chart e := by
  obtain ⟨r, hr, he⟩ := exists_rescale e
  rw [he, chart_rescale _ hr.ne']

/-- A sufficiently regular cut at a point. -/
structure Sheet (n : ℕ∞ω) (a : Cut) (e : Phase) : Prop where
  valid : a.Valid e
  coord : ContDiffAt ℝ (n+1) a.coord e.1
  space : ContDiffAt ℝ (n+1) a.space (a.coord e.1)

lemma Valid.sheet (h : a.Valid e) : Sheet 1 a e :=
  ⟨h, h.here.coord, h.here.space⟩

lemma Sheet.chart (h : Sheet n a e) : ContDiffAt ℝ n a.chart e := by
  have ht := tends_fixed (l := pure ()) (a := (0 : ℝ)) h.coord h.space
  exact (ht.chart h.valid.pos.ne').contDiffAt.comp e
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

lemma Sheet.ofChart (h : Sheet n a e) : ContDiffAt ℝ n a.ofChart (a.chart e) := by
  have ht := tends_fixed (l := pure ()) (a := (0 : ℝ)) h.coord h.space
  rw [show e.1 = a.space (a.chart e).1 from h.valid.here.eq.symm] at ht
  exact (ht.ofChart h.valid.here.there).contDiffAt.comp (a.chart e)
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

lemma Sheet.section_chart (h : Sheet n a e) :
    ∃ k : Hb.Phase → Phase, k (a.chart e) = e ∧
      ContDiffAt ℝ n k (a.chart e) ∧ a.chart ∘ k =ᶠ[𝓝 (a.chart e)] id := by
  refine ⟨rescaleL (a.omega e) ∘ a.ofChart, ?_, (rescaleL _).contDiff.comp_contDiffAt _ h.ofChart, ?_⟩
  · rw [Function.comp_apply, h.valid.ofChart, rescaleL_apply,
      ← rescale_mul, mul_inv_cancel₀ h.valid.pos.ne']
    simp
  · filter_upwards [(continuous_fst.tendsto (a.chart e)).eventually h.valid.here.there.eventually]
      with x hx
    simp only [Function.comp_apply, rescaleL_apply, a.chart_rescale h.valid.pos.ne', hx.chart, id]

lemma Valid.descend (h : a.Valid e) {P : Hb.Phase → Prop} (hp : ∀ᶠ x in 𝓝 e, P (a.chart x)) :
    ∀ᶠ d in 𝓝 (a.chart e), P d := by
  obtain ⟨k, hk, hc, hr⟩ := h.sheet.section_chart
  filter_upwards [hr, hc.continuousAt.eventually (by rwa [hk] : ∀ᶠ x in 𝓝 (k (a.chart e)), P (a.chart x))]
    with x he hx
  exact Eq.mp (congrArg P he) hx

lemma Valid.seam_surj (h : a.Valid e) : Function.Surjective (fderiv ℝ a.chart e) := by
  obtain ⟨k, hk, hc, hr⟩ := h.sheet.section_chart
  have hs := hr.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [hk]; exact h.cd_chart.differentiableAt one_ne_zero)
    (hc.differentiableAt one_ne_zero), hk, fderiv_id] at hs
  exact fun x => ⟨_, DFunLike.congr_fun hs x⟩

/-- Action on cuts of a transformation preserving the tautological form. -/
structure Trace (n : ℕ∞ω) (a b : Cut) (e : Phase) (F : Phase → Phase)
    (H : Hb.Phase → Hb.Phase) : Prop where
  order : n ≠ 0
  left : Sheet n a e
  right : Sheet n b (F e)
  germ : H ∘ a.chart =ᶠ[𝓝 e] b.chart ∘ F
  reg : ContDiffAt ℝ n F e
  taut : ∀ v, taut (F e) (fderiv ℝ F e v) = taut e v

namespace Trace
variable {F H} (t : Trace n a b e F H)

include t

lemma base : H (a.chart e) = b.chart (F e) := t.germ.self_of_nhds

lemma cd : ContDiffAt ℝ n H (a.chart e) := by
  obtain ⟨k, hk, hc, hr⟩ := t.left.section_chart
  have hp := (t.right.chart.comp e t.reg).congr_of_eventuallyEq t.germ
  apply ((show ContDiffAt ℝ n (H ∘ a.chart) (k (a.chart e)) by rwa [hk]).comp _ hc).congr_of_eventuallyEq
  exact hr.mono fun x he => congrArg H he.symm

lemma square (v) :
    fderiv ℝ H (a.chart e) (fderiv ℝ a.chart e v) =
      fderiv ℝ b.chart (F e) (fderiv ℝ F e v) := by
  have h := t.germ.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (t.cd.differentiableAt t.order) (t.left.chart.differentiableAt t.order),
    fderiv_comp _ (t.right.chart.differentiableAt t.order) (t.reg.differentiableAt t.order)] at h
  exact DFunLike.congr_fun h v

lemma pull (v) :
    b.omega (F e) * Hb.pair (H (a.chart e)) (fderiv ℝ H (a.chart e) v) =
      a.omega e * Hb.pair (a.chart e) v := by
  obtain ⟨w, rfl⟩ := t.left.valid.seam_surj v
  rw [t.base, t.square, t.right.valid.contact, t.left.valid.contact, t.taut]

lemma contact : Hb.ContactAt H (a.chart e) := by
  refine ⟨t.cd.differentiableAt t.order, _, div_pos t.left.valid.pos t.right.valid.pos,
    fun v => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff_mul_eq t.right.valid.pos.ne', mul_comm, t.pull]

end Trace

def seaming (a b : Cut) : Hb.Phase → Hb.Phase :=
  b.chart ∘ a.ofChart

lemma Valid.seaming (h : a.Valid e) (b : Cut) :
    a.seaming b (a.chart e) = b.chart e := by
  rw [Cut.seaming, Function.comp_apply, h.ofChart, chart_rescale _ (inv_ne_zero h.pos.ne')]

lemma trace_seaming (hn : n ≠ 0) (ha : Sheet n a e) (hb : Sheet n b e) :
    Trace n a b e id (a.seaming b) :=
  ⟨hn, ha, hb, ha.valid.eventually.mono fun _ he => he.seaming b, contDiffAt_id,
    fun v => by rw [fderiv_id]; rfl⟩

variable {g : Met} {p : ℝ}

lemma Valid.hop (h : a.Valid e) (p : ℝ) (g : Met) :
    Hb.hop a p g (a.chart e) = a.chart (ray g 0 e p) := by
  rw [Hb.hop, h.ofChart, ray_rescale (inv_pos.mpr h.pos), chart_rescale _ (inv_ne_zero h.pos.ne')]

lemma trace_hop (hn : n ≠ 0) (ha : Sheet n a e) (hb : Sheet n a (ray g 0 e p))
    (hl : Lives g 0 e p) (hr : ContDiffAt ℝ n (fun y => ray g 0 y p) e) :
    Trace n a a e (fun y => ray g 0 y p) (Hb.hop a p g) :=
  ⟨hn, ha, hb, ha.valid.eventually.mono fun _ he => he.hop p g, hr, hl.taut_ray⟩

lemma contact_hop {x : Hb.Phase} (ha : a.There x.1)
    (hl : Lives g 0 (a.ofChart x) p) (hb : a.Valid (ray g 0 (a.ofChart x) p)) :
    Hb.ContactAt (Hb.hop a p g) x := by
  have h := (trace_hop one_ne_zero ha.valid.sheet hb.sheet hl (cd_phase hl.cd1)).contact
  rw [ha.chart] at h
  exact h

lemma fixed_hop (ha : Sheet 2 a e) (hl : Lives g 0 e p)
    (he : ray g 0 e p = e) (hr : ContDiffAt ℝ 2 (fun y => ray g 0 y p) e) :
    Hb.UnitFixed (Hb.hop a p g) (a.chart e) ∧ ContDiffAt ℝ 2 (Hb.hop a p g) (a.chart e) := by
  have t := trace_hop (by decide) ha (by rwa [he]) hl hr
  have hf : Hb.hop a p g (a.chart e) = a.chart e := t.base.trans (congrArg _ he)
  refine ⟨⟨hf, fun v => ?_⟩, t.cd⟩
  have h := t.pull v
  rw [hf, he] at h
  exact mul_left_cancel₀ ha.valid.pos.ne' h

end Bichar.Cut
end

namespace Hb

open Bichar hiding Phase

variable {a b : Cut} {e : Bichar.Phase} {g : Met} {p : ℝ}

namespace AtBridge

variable {z : Block × Block} (h : AtBridge p g e z)

include h

lemma at_sheet (hb : b.Sheet 2 e) :
    UnitFixed (hop b p g) (b.chart e) ∧ ContDiffAt ℝ 2 (hop b p g) (b.chart e) ∧
      ∃ l, IsBasis (hop b p g) (b.chart e) l z := by
  obtain ⟨uf, cd⟩ := Cut.fixed_hop hb h.lives h.fixed h.smooth
  refine ⟨uf, cd, ?_⟩
  obtain ⟨a, hv, hc, hs, l, hb₀⟩ := h.basis
  have ha : a.Sheet 2 e := ⟨hv, hc, hs⟩
  obtain ⟨uf₀, cd₀⟩ := Cut.fixed_hop ha h.lives h.fixed h.smooth
  have t := Cut.trace_seaming (by decide) ha hb
  let d := fderiv ℝ (a.seaming b) (a.chart e)
  have hd : Function.Bijective d := by
    have onto : Function.Surjective d := by
      intro v
      obtain ⟨w, rfl⟩ := hb.valid.seam_surj v
      exact ⟨_, by simpa only [fderiv_id] using! t.square w⟩
    exact ⟨(LinearMap.injective_iff_surjective (f := d.toLinearMap)).mpr onto, onto⟩
  have he := hv.seaming b
  rw [←he] at cd ⊢
  obtain ⟨_, L, hL, _⟩ := hb₀.change uf₀ cd₀ t.contact hd t.cd cd (hv.descend (by
    have tend : Tendsto (fun y => ray g 0 y p) (𝓝 e) (𝓝 e) := by
      simpa only [h.fixed] using h.smooth.continuousAt.tendsto
    filter_upwards [hv.eventually, hb.valid.eventually, tend.eventually hv.eventually]
      with x ha hb hc
    rw [Function.comp_apply, Function.comp_apply, ha.seaming, ha.hop, hb.hop, hc.seaming]))
  exact ⟨L, hL⟩

lemma exponent_sheet {z'} (h' : AtBridge p g e z') : Hb.exponent z = Hb.exponent z' := by
  obtain ⟨a, hv, hc, hs, l, hb⟩ := h.basis
  obtain ⟨l', hb'⟩ := (h'.at_sheet ⟨hv, hc, hs⟩).2.2
  exact hb.same_exponent hb'

/-- Smooth return and iterate formula for longer period. -/
lemma many_seams (hp : Function.Periodic g (tx p 0)) (ha : a.Valid e) (k : ℕ) (hk : 0 < k) :
    Lives g 0 e (k*p) ∧ ray g 0 e (k*p) = e ∧
    ContDiffAt ℝ 2 (fun y => ray g 0 y (k*p)) e ∧
    hop a (k*p) g =ᶠ[𝓝 (a.chart e)] (hop a p g)^[k] := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, one_mul, Function.iterate_one]
    exact ⟨h.lives, h.fixed, h.smooth, EventuallyEq.rfl⟩
  | succ k hk ih =>
    obtain ⟨hl, hf, hc, he⟩ := ih
    have hs : shift p g = g := funext hp
    rw [Nat.cast_succ, add_mul, one_mul]
    have hl' : Lives g 0 e (k*p+p) := h.lives.trans (by
      have lv := (lives_shift (g := g) (s := 0) (t := k*p) (e := e) p)
      rw [hs, zero_add] at lv
      rw [h.fixed]; exact lv.mp hl)
    have eq : (fun y => ray g 0 y (k*p+p)) =ᶠ[𝓝 e]
        (fun y => ray g 0 y (k*p)) ∘ (fun y => ray g 0 y p) := by
      filter_upwards [h.lives.eventually_phase, hl'.eventually_phase] with y h₁ h₂
      have hr := ray_shift p g 0 (ray g 0 y p) (k*p)
      rw [hs, zero_add, h₁.comp h₂] at hr
      exact hr.symm
    refine ⟨hl', eq.self_of_nhds.trans (by rw [Function.comp_apply, h.fixed, hf]),
      (ContDiffAt.comp _ (by rwa [h.fixed]) h.smooth).congr_of_eventuallyEq eq,
      ha.descend ?_⟩
    have tend : Tendsto (fun y => ray g 0 y p) (𝓝 e) (𝓝 e) := by
      simpa only [h.fixed] using h.smooth.continuousAt.tendsto
    filter_upwards [ha.eventually, tend.eventually ha.eventually, eq,
      tend.eventually (ha.cd_chart.continuousAt.eventually he)] with y hv hw h₁ h₂
    rw [hv.hop, h₁, Function.comp_apply, Function.iterate_succ_apply, hv.hop, ← h₂, hw.hop]

end AtBridge

lemma IsBasis.congr_seam {f f' : Phase → Phase} {x l z}
    (h : IsBasis f x l z) (he : f' =ᶠ[𝓝 x] f) : IsBasis f' x l z :=
  ⟨h.hyper, fun a p q => by rw [he.fderiv_eq, h.step], h.positive, by
    rw [he.fderiv.fderiv_eq]; exact h.neg⟩

lemma AtBridge.many {z} (h : AtBridge p g e z) (hp : Function.Periodic g (tx p 0))
    (k : ℕ) (hk : 0 < k) : AtBridge (k*p) g e (z.1^k, z.2^k) := by
  obtain ⟨a, hv, hc, hs, l, hb⟩ := h.basis
  obtain ⟨hu, hd⟩ := Cut.fixed_hop ⟨hv, hc, hs⟩ h.lives h.fixed h.smooth
  obtain ⟨hl, hf, hr, he⟩ := h.many_seams hp hv k hk
  exact ⟨mul_pos (by positivity) h.pos, h.unit, hl, hf, hr, a, hv, hc, hs, l,
    (hb.power hu hd hk).2.2.congr_seam he⟩

lemma isOpen_seam_germs {g g' : Met} : IsOpen {z | g =ᶠ[𝓝 z] g'} :=
  isOpen_iff_mem_nhds.mpr fun _ h => eventually_eventually_nhds.mpr h

lemma through_germs {s t : ℝ} {g' : Met} (hu : Through g {z | g =ᶠ[𝓝 z] g'} s e t) :
    Through g' {z | g =ᶠ[𝓝 z] g'} s e t ∧ ray g' s e t = ray g s e t :=
  hu.congr fun _ h => EventuallyEq.symm h

lemma AtBridge.of_germs {z} (h : AtBridge p g e z) {g' : Met}
    (hu : Through g {y | g =ᶠ[𝓝 y] g'} 0 e p) : AtBridge p g' e z := by
  obtain ⟨a, hv, hc, hs, l, hb⟩ := h.basis
  have t : Tendsto (fun x => ((0:ℝ), x, p)) (𝓝 e) (𝓝 ((0:ℝ), e, p)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have he : (fun y => ray g' 0 y p) =ᶠ[𝓝 e] (fun y => ray g 0 y p) :=
    (t.eventually (hu.eventually isOpen_seam_germs)).mono fun _ hx => (through_germs hx).2
  refine ⟨h.pos, h.unit, (through_germs hu).1.lives, he.self_of_nhds.trans h.fixed,
    h.smooth.congr_of_eventuallyEq he, a, hv, hc, hs, l, hb.congr_seam (hv.descend ?_)⟩
  filter_upwards [hv.eventually, he] with y hv he
  rw [hv.hop, hv.hop, he]

/-! ## Directions in a cell -/

namespace Seam

abbrev Face := Fin 3 × Bool

def cut (f : Face) : Cut := Cut.affine (Cut.front f.1 f.2) 0

def pilot (f : Face) (d : Phase) : Bichar.Phase := normed ((cut f).ofChart d)

lemma there (f : Face) (d : Phase) : (cut f).There d.1 :=
  (Cut.affine_global ..).there _

variable {f : Face} {n : ℕ∞ω}

lemma valid : (cut f).Valid e ↔ 0 < (cut f).omega e :=
  ⟨fun h => h.pos, fun h => ⟨(Cut.affine_global ..).here _, h⟩⟩

lemma sheet (h : (cut f).Valid e) : (cut f).Sheet n e :=
  ⟨h, (Cut.affine_coord ..).contDiffAt, (Cut.affine_space ..).contDiffAt⟩

lemma axis_ne (h : (cut f).Valid e) : e.2 f.1 ≠ 0 := by
  intro he
  apply h.pos.ne'
  rw [cut, Cut.omega_affine]
  cases f.2 <;> simp [Cut.front_true, Cut.front_axis, he]

lemma cd_ofChart (f : Face) (d : Phase) : ContDiffAt ℝ n (cut f).ofChart d := by
  have ht := there f d
  exact ht.chart ▸ (sheet ht.valid).ofChart

lemma cd_pilot (f : Face) (d : Phase) : ContDiffAt ℝ n (pilot f) d :=
  (cd_normed (there f d).valid.ne).comp d (cd_ofChart f d)

lemma pilot_valid (f : Face) (d : Phase) : (cut f).Valid (pilot f d) :=
  Cut.seam_valid_normed.mpr (there f d).valid

lemma pilot_unit (f : Face) (d : Phase) : rad (pilot f d).2 = 1 :=
  rad_normed (there f d).valid.ne

lemma pilot_chart (h : (cut f).Valid e) : pilot f ((cut f).chart e) = normed e := by
  rw [pilot, h.ofChart, normed_rescale (inv_pos.mpr h.pos)]

lemma chart_pilot (f : Face) (d : Phase) : (cut f).chart (pilot f d) = d :=
  (Cut.seam_chart_normed ..).trans (there f d).chart

end Seam

namespace Cell

variable {c : Cell} {u : BP}

lemma valid_dir (c : Cell) (u) : c.cut.Valid (c.dir u) :=
  Seam.pilot_valid c.face _

lemma axis_ne (c : Cell) (u) : (c.dir u).2 c.face.1 ≠ 0 :=
  Seam.axis_ne (c.valid_dir u)

lemma unit (c : Cell) (u) : rad (c.dir u).2 = 1 := Seam.pilot_unit _ _

lemma chart_dir (c : Cell) (u) : c.cut.chart (c.dir u) = c.chart.ray u :=
  Seam.chart_pilot _ _

lemma inside_iff :
    c.inside e ↔ c.cut.Valid e ∧ c.cut.chart e ∈ c.win.domain ∧ ‖c.coords e‖ < c.win.r :=
  and_congr_left' Seam.valid.symm

lemma coords_normed (c : Cell) (e) : c.coords (normed e) = c.coords e := by
  rw [coords, Cut.seam_chart_normed]; rfl

lemma inside_normed : c.inside (normed e) ↔ c.inside e := by
  rw [inside_iff, inside_iff, Cut.seam_valid_normed, Cut.seam_chart_normed, coords_normed]

namespace Valid

variable (h : c.Valid p g)
include h

lemma outer (hu : ‖u‖ ≤ c.win.r) : ‖u‖ ≤ c.win.outer :=
  hu.trans h.chart.larger.le

lemma zero_lt : ‖(0 : BP)‖ < c.win.r := by simpa only [norm_zero] using h.chart.pos

lemma coords_dir (hu : ‖u‖ ≤ c.win.outer) : c.coords (c.dir u) = u := by
  rw [coords, c.chart_dir, (h.chart.ray hu).2]

lemma inside_dir (hu : ‖u‖ < c.win.r) : c.inside (c.dir u) := by
  have ho := h.outer hu.le
  rw [inside_iff, c.chart_dir, h.coords_dir ho]
  exact ⟨c.valid_dir _, (h.chart.ray ho).1, hu⟩

lemma dir_coords (he : c.inside e) : c.dir (c.coords e) = normed e := by
  rw [dir, coords, h.chart.left _ he.2.1]
  exact Seam.pilot_chart (inside_iff.mp he).1

lemma cd_dir (hu : ‖u‖ ≤ c.win.outer) : ContDiffAt ℝ 5 c.dir u :=
  (Seam.cd_pilot c.face _).comp u (h.chart.reg.cd_ray _ hu)

lemma cd_coords (he : c.inside e) : ContDiffAt ℝ 5 c.coords e :=
  (h.chart.reg.cd_coords _ he.2.1).comp e (Seam.sheet (inside_iff.mp he).1).chart

lemma isOpen_inside : IsOpen {y | c.inside y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨hv, hd, hn⟩ := inside_iff.mp hy
  filter_upwards [hv.eventually, hv.cd_chart.continuousAt (h.chart.domain.mem_nhds hd),
    (h.cd_coords hy).continuousAt.norm (gt_mem_nhds hn)] with _ hv hd hn
  exact inside_iff.mpr ⟨hv, hd, hn⟩

lemma lives_dir (hu : ‖u‖ ≤ c.win.outer) : Lives g 0 (c.dir u) p :=
  lives_normed.mpr (h.lives _ (h.chart.ray hu).1).1

lemma seam (hu : ‖u‖ ≤ c.win.r) : pRay g 0 (c.dir u) p = c.dir (c.chart.step u) := by
  have hv := Seam.valid.mpr (h.lives _ (h.chart.ray (h.outer hu)).1).2
  rw [dir, pRay_normed, dir, ← (h.chart.step hu).2]
  exact (Seam.pilot_chart hv).symm

lemma coords_seam (he : c.inside e) :
    c.coords (pRay g 0 e p) = c.chart.step (c.coords e) := by
  rw [← pRay_normed, ← h.dir_coords he, h.seam he.2.2.le]
  exact h.coords_dir (h.chart.step he.2.2.le).1.le

/-! ## Comparing tautological forms -/

lemma pull (hu : ‖u‖ ≤ c.win.outer) (v) :
    taut (c.dir u) (fderiv ℝ c.dir u v) =
      c.cut.omega (c.dir u) * pair (c.chart.ray u) (fderiv ℝ c.chart.ray u v) := by
  have hv := c.valid_dir u
  rw [← hv.contact, c.chart_dir, show c.chart.ray = c.cut.chart ∘ c.dir from (funext c.chart_dir).symm,
    fderiv_comp u (hv.cd_chart.differentiableAt one_ne_zero)
      ((h.cd_dir hu).differentiableAt (by decide))]
  rfl

lemma pitch_pos (hu : ‖u‖ ≤ c.win.r) : 0 < c.pitch u := by
  rw [pitch, h.pull (h.outer hu)]
  exact mul_pos (c.valid_dir u).pos (h.chart.dynamics.coorientation hu)

lemma load_pos {s D} (hu : ‖u‖ ≤ c.win.r) (hd : c.win.onClock s D u.1.1) :
    0 < c.load p s D u :=
  div_pos (mul_pos h.pos (h.chart.deriv_clock_pos hd)) (h.pitch_pos hu)

lemma pull_wing {s : End} {x : Wing} (hx : ‖x‖ ≤ c.win.r) (v : Wing) :
    taut (c.dir (s.embed x)) (fderiv ℝ c.dir (s.embed x) (s.embed v)) =
      c.pitch (s.embed x) * v.1 := by
  have hu : ‖s.embed x‖ ≤ c.win.r := (s.norm_embed x).trans_le hx
  have hz : taut (c.dir (s.embed x)) (fderiv ℝ c.dir (s.embed x) (s.embed (0, v.2))) = 0 := by
    rw [h.pull (h.outer hu), s.embed_apply, s.embed_apply, h.chart.wings.legendary hu, mul_zero]
  have hv : s.embed v = v.1 • longitudinal + s.embed (0, v.2) := by
    rw [smul_longitudinal, ← wing_zero s, ← s.embed_apply (v.1, 0), ← map_add]
    simp
  rw [hv, map_add, map_smul, taut_eq, map_add, map_smul, ← taut_eq, ← taut_eq, hz,
    add_zero, smul_eq_mul, mul_comm]
  rfl

lemma pull_step (hu : ‖u‖ < c.win.r) (v : BP) :
    rad (ray g 0 (c.dir u) p).2 * taut (c.dir (c.chart.step u))
      (fderiv ℝ c.dir (c.chart.step u) (fderiv ℝ c.chart.step u v)) =
    taut (c.dir u) (fderiv ℝ c.dir u v) := by
  have ho := h.outer hu.le
  have hl := h.lives_dir ho
  let P y := pRay g 0 y p
  have he : P ∘ c.dir =ᶠ[𝓝 u] c.dir ∘ c.chart.step :=
    (continuous_norm.continuousAt.eventually (eventually_lt_nhds hu)).mono fun _ hx => h.seam hx.le
  have ds := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u ((cd_phase hl.p_cd1).differentiableAt one_ne_zero)
      ((h.cd_dir ho).differentiableAt (by decide)),
    fderiv_comp u ((h.cd_dir (h.chart.step hu.le).1.le).differentiableAt (by decide))
      ((h.chart.reg.cd_step _ hu.le).differentiableAt (by decide))] at ds
  have de : phaseD (pRay g) 0 (c.dir u) p (fderiv ℝ c.dir u v) =
      fderiv ℝ c.dir (c.chart.step u) (fderiv ℝ c.chart.step u v) :=
    DFunLike.congr_fun ds v
  rw [← de, ← h.seam hu.le, hl.taut_pRay, mul_inv_cancel_left₀ hl.rad_pos.ne']

end Valid
end Cell

/-! ## Local wing step -/

def Chart.flap (c : Chart) (s : End) : Wing → Wing :=
  s.project ∘ c.step ∘ s.embed

namespace Valid

variable {w : Window} {G : Datum} {c : Chart} (h : Valid w G c)
    (s : End) {x : Wing}
include h

lemma flap (hx : ‖x‖ ≤ w.r) :
    c.flap s x = (c.f x.1, side s (c.step (s.embed x))) := by
  change s.project _ = _
  exact (congrArg s.project (h.step_wing hx)).trans (s.project_embed _)

lemma flap_fst (hx : ‖x‖ ≤ w.r) : (c.flap s x).1 = c.f x.1 :=
  by rw [h.flap s hx]

lemma step_embed (hx : ‖x‖ ≤ w.r) :
    c.step (s.embed x) = s.embed (c.flap s x) := by
  rw [h.flap s hx]
  exact h.step_wing hx

lemma flap_axis {a} (ha : |a| ≤ w.r) : c.flap s (a, 0) = (c.f a, 0) := by
  have he z : s.embed (z, 0) = axis z := wing_zero s _
  change s.project (c.step (s.embed _)) = _
  rw [he, h.step_axis ha, ← he, s.project_embed]

lemma cd_flap (hx : ‖x‖ ≤ w.r) : ContDiffAt ℝ 5 (c.flap s) x :=
  s.project.contDiff.comp_contDiffAt x
    ((h.reg.cd_step _ ((s.norm_embed x).trans_le hx)).comp x s.embed.contDiff.contDiffAt)

lemma flap_D (hx : ‖x‖ < w.r) (v) :
    fderiv ℝ c.step (s.embed x) (s.embed v) =
      s.embed (fderiv ℝ (c.flap s) x v) := by
  have he : c.step ∘ s.embed =ᶠ[𝓝 x] s.embed ∘ c.flap s :=
    (continuous_norm.continuousAt.eventually (eventually_lt_nhds hx)).mono
      fun _ hy => h.step_embed s hy.le
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hc := h.reg.cd_step _ ((s.norm_embed x).trans_le hx.le)
  rw [fderiv_comp x (hc.differentiableAt (by decide)) s.embed.differentiableAt,
    fderiv_comp x s.embed.differentiableAt ((h.cd_flap s hx.le).differentiableAt (by decide)),
    s.embed.fderiv, s.embed.fderiv] at hd
  exact DFunLike.congr_fun hd v

lemma jac_flap (hx : ‖x‖ < w.r) : Function.Bijective (fderiv ℝ (c.flap s) x) := by
  apply LA.bij_of_ker
  intro v hv
  have he := h.flap_D s hx v
  rw [hv, map_zero] at he
  have hi := (h.dynamics.jac _ ((s.norm_embed x).trans_le hx.le)).1
  have hz : s.embed v = 0 := hi (he.trans (map_zero _).symm)
  rw [← s.project_embed v, hz, map_zero]

lemma flap_D_fst (hx : ‖x‖ < w.r) (v) :
    (fderiv ℝ (c.flap s) x v).1 = v.1 * deriv c.f x.1 := by
  let pr : Wing →L[ℝ] ℝ := ContinuousLinearMap.fst ..
  have he : pr ∘ c.flap s =ᶠ[𝓝 x] c.f ∘ pr :=
    (continuous_norm.continuousAt.eventually (eventually_lt_nhds hx)).mono
      fun _ hy => h.flap_fst s hy.le
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have ha : |pr x| ≤ w.r := (norm_fst_le x).trans hx.le
  rw [fderiv_comp x pr.differentiableAt ((h.cd_flap s hx.le).differentiableAt (by decide)),
    fderiv_comp x ((h.cd_f ha).differentiableAt (by decide)) pr.differentiableAt,
    pr.fderiv, pr.fderiv] at hd
  calc
    _ = fderiv ℝ c.f x.1 v.1 := DFunLike.congr_fun hd v
    _ = _ := by rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

lemma preimage {a} {v : Side} (ha : |a| < w.r) (hv : ‖v‖ < w.r) :
    ∃ v' : Side, ‖v'‖ ≤ ‖v‖ ∧ c.step (bp a 0 v') = bp (c.f a) 0 v := by
  let s := End.unstable
  let K := {x : Wing | ‖x‖ ≤ w.r}
  let U := c.flap s '' K
  have hU : IsClosed U := ((Make.compact_disk w.r).image_of_continuousOn (f := c.flap s)
    fun _ hx => (h.cd_flap s hx).continuousAt.continuousWithinAt).isClosed
  let V := {c.f a} ×ˢ Metric.ball (0:Side) w.r
  have hV : IsPreconnected V := isPreconnected_singleton.prod (convex_ball ..).isPreconnected
  have back {x : Wing} (hx : x ∈ K) {z} (he : c.flap s x = (c.f a, z)) :
      x.1 = a ∧ ‖x.2‖ ≤ ‖z‖ := by
    have hm := h.unstable_bound ((s.norm_embed x).trans_le hx)
    rw [h.step_embed s hx, he] at hm
    refine ⟨h.f_mono.injOn (abs_le.mp ((norm_fst_le x).trans hx)) (abs_le.mp ha.le) ?_, hm⟩
    rw [← h.flap_fst s hx, he]
  have hi : U ∩ V ⊆ interior U := by
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨he, hz⟩⟩
    obtain ⟨he', hm⟩ := back (z := (c.flap s x).2) hx (Prod.ext he rfl)
    have hx' : ‖x‖ < w.r := max_lt (by rw [he']; exact ha)
      (hm.trans_lt (mem_ball_zero_iff.mp hz))
    have hm := ((h.cd_flap s hx).hasStrictFDerivAt (by decide)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (h.jac_flap s hx').2)
    rw [mem_interior_iff_mem_nhds, ←hm]
    exact image_mem_map (continuous_norm.continuousAt (ge_mem_nhds hx'))
  have sub : V ⊆ interior U := by
    apply hV.subset_of_closure_inter_subset isOpen_interior
    · have hz : (c.f a, (0:Side)) ∈ V := ⟨rfl, Metric.mem_ball_self h.pos⟩
      have hk : (a, (0:Side)) ∈ K :=
        max_le ha.le ((norm_zero (E := Side)).trans_le h.pos.le)
      exact ⟨_, hz, hi ⟨⟨_, hk, h.flap_axis s ha.le⟩, hz⟩⟩
    · exact fun _ h => hi ⟨closure_minimal interior_subset hU h.1, h.2⟩
  obtain ⟨x, hx, he⟩ : (c.f a, v) ∈ U :=
    interior_subset (sub ⟨rfl, mem_ball_zero_iff.mpr hv⟩)
  obtain ⟨rfl, hn⟩ := back hx he
  exact ⟨x.2, hn, (h.step_embed s hx).trans (congrArg s.embed he)⟩

open Make.Rail

/-- As it preserves both wing shapes and has standard longitudinal
derivative, the step derivative at the origin is block diagonal. -/
lemma diagonal (a u v) :
    fderiv ℝ c.step 0 (bp a u v) = bp a (c.blocks.1 u) (c.blocks.2 v) := by
  let L := fderiv ℝ c.step 0
  have hx : ‖(0 : Wing)‖ < w.r := by rw [norm_zero]; exact h.pos
  have img (s : End) (t : ℝ) (x : Side) : ∃ y, L (wing s t x) = wing s t y := by
    let D := fderiv ℝ (c.flap s) 0
    refine ⟨(D (t, x)).2, ?_⟩
    have hf : (D (t, x)).1 = t := (h.flap_D_fst s hx (t, x)).trans (by
      change t * deriv c.f 0 = t; rw [h.dynamics.linear, mul_one])
    have hd := h.flap_D s hx (t, x)
    rw [map_zero] at hd
    change _ = s.embed (t, (D (t, x)).2)
    exact hd.trans (congrArg s.embed (Prod.ext hf rfl))
  have ax : L (axis a) = axis a := by
    obtain ⟨_, hp⟩ := img .stable a 0
    obtain ⟨_, hq⟩ := img .unstable a 0
    have he := congrArg Prod.fst hq
    have hd := congrArg Prod.snd hp
    exact Prod.ext he hd
  obtain ⟨p, hp⟩ := img .stable 0 u
  obtain ⟨q, hq⟩ := img .unstable 0 v
  have cast (p q) : bp a p q = axis a + bp 0 p 0 + bp 0 0 q := by simp [axis, bp]
  have hu : ‖(0 : BP)‖ ≤ w.r := by rw [norm_zero]; exact h.pos.le
  rw [chart_blocks _ ((h.reg.cd_step _ hu).differentiableAt (by decide))]
  change L _ = bp a (L (wing .stable 0 u)).1.2 (L (wing .unstable 0 v)).2
  rw [hp, hq, cast u v, map_add, map_add, ax]
  change _ + L (wing .stable 0 u) + L (wing .unstable 0 v) = bp a p q
  rw [hp, hq, cast p q]
  rfl

end Valid

namespace Cell.Valid

variable {c : Cell} (h : c.Valid p g)

include h

lemma freq {s : End} {x : Wing} (hx : ‖x‖ < c.win.r) (hy : ‖c.chart.step (s.embed x)‖ ≤ c.win.r) :
    rad (ray g 0 (c.dir (s.embed x)) p).2 * c.pitch (c.chart.step (s.embed x)) *
      deriv c.chart.f x.1 = c.pitch (s.embed x) := by
  rw [h.chart.step_embed s hx.le, s.norm_embed] at hy
  rw [h.chart.step_embed s hx.le]
  have he := h.pull_step ((s.norm_embed x).trans_lt hx) (s.embed (1, 0))
  rw [h.chart.step_embed s hx.le, h.chart.flap_D s hx,
    h.pull_wing hy, h.pull_wing hx.le, h.chart.flap_D_fst s hx] at he
  simpa only [mul_assoc, mul_one, one_mul] using he

/-! ## Pinning -/

lemma fixed_criterion {u} (hu : ‖u‖ < c.win.r) (hs : c.chart.step u = u) :
    ray g 0 (c.dir u) p = c.dir u ↔ u = 0 := by
  have ax : u = axis u.1.1 := by
    obtain ⟨μ, hm, hv⟩ := h.chart.dynamics.transverse
    have hz {x : Side} (hx : ‖x‖ ≤ μ * ‖x‖) : x = 0 := by
      by_contra hn
      exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hm.2).not_ge hx
    obtain ⟨hp, hq⟩ := hv u hu.le
    rw [hs] at hp hq
    exact Prod.ext (Prod.ext rfl (hz hp)) (hz hq)
  let x : Wing := (u.1.1, 0)
  have hux : End.stable.embed x = u := ax.symm
  have hx : ‖x‖ < c.win.r := by rwa [← End.stable.norm_embed, hux]
  have hd := h.freq (s := .stable) hx (by rw [hux, hs]; exact hu.le)
  rw [hux, hs] at hd
  change _ * deriv c.chart.f u.1.1 = _ at hd
  constructor
  · intro hf
    rw [hf, c.unit, one_mul] at hd
    have he := mul_left_cancel₀ (h.pitch_pos hu.le).ne' (hd.trans (mul_one _).symm)
    have ha : |u.1.1| ≤ c.win.r := (norm_fst_le u.1).trans ((norm_fst_le u).trans hu.le)
    have hz := h.chart.deriv_f_anti.injOn (abs_le.mp ha) h.chart.zero_Icc
      (he.trans h.chart.dynamics.linear.symm)
    exact ax.trans (show axis u.1.1 = 0 from hz ▸ rfl)
  · intro hz
    have he : deriv c.chart.f u.1.1 = 1 := by rw [hz]; exact h.chart.dynamics.linear
    rw [he, mul_one] at hd
    have hr := mul_right_cancel₀ (h.pitch_pos hu.le).ne' (hd.trans (one_mul _).symm)
    exact (normed_eq hr).symm.trans ((h.seam hu.le).trans (congrArg c.dir hs))

lemma pin_step (hz : c.chart.d = 0) : c.chart.step 0 = 0 := by
  rw [h.chart.step_zero, hz]; rfl

lemma fixed (hz : c.chart.d = 0) : ray g 0 (c.dir 0) p = c.dir 0 :=
  (h.fixed_criterion h.zero_lt (h.pin_step hz)).mpr rfl

lemma of_fixed_ray (he : c.inside e) (hf : ray g 0 e p = e) :
    c.chart.d = 0 ∧ normed e = c.dir 0 := by
  have hs := (h.coords_seam he).symm
  rw [pRay, hf, c.coords_normed] at hs
  have hz : c.coords e = 0 := (h.fixed_criterion he.2.2 hs).mp (by
    obtain ⟨_, hr, heq⟩ := exists_rescale e
    rw [h.dir_coords he, heq, ray_rescale hr, hf])
  rw [hz] at hs
  exact ⟨by rw [Chart.d, Chart.f, show axis 0 = 0 by rfl, hs]; rfl,
    by rw [← h.dir_coords he, hz]⟩

lemma jac_ray {u} (hu : ‖u‖ < c.win.outer) :
    Function.Bijective (fderiv ℝ c.chart.ray u) := by
  obtain ⟨hr, he⟩ := h.chart.ray hu.le
  have dr := (h.chart.reg.cd_ray _ hu.le).differentiableAt (by decide)
  have dc := (h.chart.reg.cd_coords _ hr).differentiableAt (by decide)
  have l : c.chart.coords ∘ c.chart.ray =ᶠ[𝓝 u] id :=
    (continuous_norm.continuousAt.eventually (eventually_lt_nhds hu)).mono
      fun _ hv => (h.chart.ray hv.le).2
  have r : c.chart.ray ∘ c.chart.coords =ᶠ[𝓝 (c.chart.ray u)] id :=
    (h.chart.domain.eventually_mem hr).mono fun _ hv => h.chart.left _ hv
  have dl := l.fderiv_eq (𝕜 := ℝ)
  have dd := r.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u dc dr, fderiv_id] at dl
  rw [fderiv_comp _ (by rwa [he]) dc, fderiv_id, he] at dd
  exact ⟨Function.LeftInverse.injective (g := fderiv ℝ c.chart.coords (c.chart.ray u))
    (DFunLike.congr_fun dl), fun x => ⟨_, DFunLike.congr_fun dd x⟩⟩

lemma pin_basis (hz : c.chart.d = 0) :
    ∃ L, IsBasis (hop c.cut p g) (c.chart.ray 0) L c.chart.blocks ∧
      ∀ u, L u = fderiv ℝ c.chart.ray 0 u := by
  have ho := h.zero_lt.trans h.chart.larger
  have hh := Cut.fixed_hop (a := c.cut) (Seam.sheet (c.valid_dir 0)) (h.lives_dir ho.le)
    (h.fixed hz) (h.smooth _ (h.inside_dir h.zero_lt))
  rw [c.chart_dir] at hh
  have dr := (h.chart.reg.cd_ray _ ho.le).of_le (m := 2) (by decide)
  have dp := (h.chart.reg.cd_step _ h.zero_lt.le).of_le (m := 2) (by decide)
  have hp := h.chart.dynamics.coorientation h.zero_lt.le
  refine ⟨LA.equiv _ (h.jac_ray ho), ⟨h.chart.dynamics.hyper, ?_, hp, ?_⟩, fun _ => rfl⟩
  · have he : c.chart.ray ∘ c.chart.step =ᶠ[𝓝 0] (hop c.cut p g) ∘ c.chart.ray :=
      (continuous_norm.continuousAt.eventually (eventually_lt_nhds h.zero_lt)).mono
        fun _ hv => (h.chart.step hv.le).2.symm
    intro a u v
    have hd := LA.linear_semi dp hh.2 dr he (h.pin_step hz) (bp a u v)
    rw [h.chart.diagonal] at hd
    exact hd
  · let P := c.chart.ray ∘ axisL
    have hd : ContDiffAt ℝ 2 P 0 := dr.comp (0:ℝ) axisL.contDiff.contDiffAt
    have ht : deriv P 0 = fderiv ℝ c.chart.ray 0 longitudinal := by
      unfold P
      rw [← fderiv_apply_one_eq_deriv, fderiv_comp (f := axisL) 0 (dr.differentiableAt (by decide))
        axisL.differentiableAt, axisL.fderiv]
      rfl
    have he : P ∘ c.chart.f =ᶠ[𝓝 0] (hop c.cut p g) ∘ P := by
      filter_upwards [axisL.continuous.continuousAt.eventually
        (continuous_norm.continuousAt.eventually (eventually_lt_nhds h.zero_lt))]
          with a ha
      change ‖axis a‖ < _ at ha
      have eq := (h.chart.step ha.le).2
      rw [norm_axis] at ha
      rw [h.chart.step_axis ha.le] at eq
      exact eq.symm
    have hc := (UnitFixed.curve (P := P) (t := 0) hh.1 hh.2
      ((h.chart.cd_f (abs_le.mpr h.chart.zero_Icc)).of_le (by decide))
      hd he hz (by rw [ht]; exact hp.ne')).2.2
    rw [ht, h.chart.dynamics.quadratic] at hc
    exact hc.trans_lt (mul_neg_of_neg_of_pos (by norm_num) hp)

lemma pin_bridge (hz : c.chart.d = 0) :
    AtBridge p g (c.dir 0) c.chart.blocks := by
  have hd := c.valid_dir 0
  have hs := Seam.sheet hd (n := 2)
  obtain ⟨L, hL, _⟩ := h.pin_basis hz
  exact ⟨h.pos, c.unit 0, h.lives_dir (h.outer h.zero_lt.le), h.fixed hz,
    h.smooth _ (h.inside_dir h.zero_lt), c.cut, hd, hs.coord, hs.space, L,
    by rwa [c.chart_dir]⟩

end Cell.Valid

/-! ## Detuning -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma variation_graph {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {S : E × F → H} {u : E → F} {x y}
    (hs : DifferentiableAt ℝ S (x, y)) (hu : DifferentiableAt ℝ u x) (he : u x = y)
    (v : E) :
    fderiv ℝ (fun z => S (z, u z)) x v =
      fderiv ℝ (fun z => S (z, y)) x v +
        fderiv ℝ (fun w => S (x, w)) y (fderiv ℝ u x v) := by
  subst y
  have hd := (hs.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)).fderiv
  exact (DFunLike.congr_fun hd v).trans (prod_split hs v _)

lemma variation_d {C : E → Cell} {G : E → Met} {x}
    (h : ∀ᶠ z in 𝓝 x, (C z).Valid p (G z))
    (hz : (C x).chart.d = 0) (hy : (C x).dir 0 = e)
    (hdir : DifferentiableAt ℝ (fun z => (C z.1).dir z.2) (x, 0))
    (hd : DifferentiableAt ℝ (fun z => (C z).chart.d) x)
    (hr : DifferentiableAt ℝ (fun z => ray (G z.1) 0 z.2 p) (x, e)) (v) :
    (C x).pitch 0 * fderiv ℝ (fun z => (C z).chart.d) x v =
      taut e (fderiv ℝ (fun z => ray (G z) 0 e p) x v) := by
  let u z := (C z).dir 0
  let d z := (C z).chart.d
  let R z := ray (G z) 0 (u z) p
  let L z := (C z).dir ((axisL ∘ d) z)
  have he : L =ᶠ[𝓝 x] normed ∘ R := h.mono fun z hz => by
    have hs := hz.seam hz.zero_lt.le
    rw [hz.chart.step_zero] at hs
    exact hs.symm
  have hb := h.self_of_nhds.pin_bridge hz
  rw [hy] at hb
  have hf : R x = e := by unfold R u; rw [hy, hb.fixed]
  have hu : DifferentiableAt ℝ u x :=
    hdir.comp (f := fun z => (z, (0:BP))) x (differentiableAt_id.prodMk (differentiableAt_const _))
  have hR : DifferentiableAt ℝ R x := by
    rw [← hy] at hr
    exact hr.comp x (differentiableAt_id.prodMk hu)
  have hp : ∀ w, tautB e (fderiv ℝ normed e w) = tautB e w := by
    intro w
    have ht := taut_normed hb.lives.start.2 w
    rw [hb.unit, normed_eq hb.unit, inv_one, one_mul] at ht
    exact ht
  have ht : ∀ w, tautB e (fderiv ℝ (fun y => ray (G x) 0 y p) e w) = tautB e w := by
    intro w
    have ht := hb.lives.taut_ray w
    rw [hb.fixed] at ht
    exact ht
  have hdL : tautB e (fderiv ℝ L x v) = tautB e (fderiv ℝ R x v) := by
    rw [he.fderiv_eq, fderiv_comp _ (by rw [hf]; exact diff_normed hb.lives.start.2) hR, hf]
    exact hp _
  have h0 : (axisL ∘ d) x = 0 := by rw [Function.comp_apply, show d x = _ from hz, map_zero]
  unfold L R at hdL
  rw [variation_graph hr hu hy, variation_graph hdir (axisL.differentiableAt.comp x hd) h0,
    fderiv_comp x axisL.differentiableAt hd, axisL.fderiv, ContinuousLinearMap.comp_apply,
    axisL_apply, ← smul_longitudinal, map_smul, map_add, map_add, map_smul, ht, add_comm] at hdL
  rw [mul_comm, Cell.pitch, hy]
  exact add_right_cancel hdL

theorem bridgeProvider : BridgeAPI where
  transport h := h.change
  iterate h hf hcd _ hk := (h.power hf hcd hk).2
  exponent_eq := IsBasis.same_exponent
  any_cut h _ hv hc hs := h.at_sheet ⟨hv, hc, hs⟩
  exponent h h' := h.exponent_sheet h'
  multiple h hp _ hk := h.many hp _ hk
  congr h _ hu := h.of_germs hu
  bridge := Cell.Valid.pin_bridge
  basis := Cell.Valid.pin_basis
  of_fixed := Cell.Valid.of_fixed_ray
  d_step h := h.chart.diagonal
  detuning := variation_d

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.bridgeProvider

end Hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
