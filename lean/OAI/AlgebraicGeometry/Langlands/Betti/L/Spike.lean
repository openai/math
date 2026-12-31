module

public import OAI.AlgebraicGeometry.Langlands.Betti.L.Layer
public import OAI.AlgebraicGeometry.Langlands.Betti.L.Cut
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Potential on an exceptional line

Analytic model. Think of p : X → Y as the projection from
frames of a line on Y, r ratio, q : Y → Z blowing up a point o.
The line is the ideal line above o; off o there is a frame.
Near o with coordinates z, coordinate functions as sections
pull back to Y and generate. Thus they give a beam on X near o.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open Form Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z] {n : ℕ}

variable (p : X → Y) (r : X → X → ℂ)
variable (q : Y → Z) (o : Z)

/-- Homogeneous coordinates on a preimage. -/
structure Light (n : ℕ) (s : Set Y) extends Beam (p ⁻¹' s) n where
  scale {x y : p ⁻¹' s} : p x = p y → z x = r x y • z y

set_option backward.isDefEq.respectTransparency.types false in
structure Spike (n : ℕ) where
  gauge : Gauge p r
  holo : Holo q
  iso {y} : q y ≠ o → IsoAt q y
  surj {u} : u ≠ o → u ∈ Set.range q
  pos : 0 < n
  s : Set Z
  op : IsOpen s
  center : o ∈ s
  z : Z → V n
  zero : z o = 0
  coord : IsoAt z o
  core : Light p r n (q ⁻¹' s)
  off : Set Y
  away : off = {y | q y ≠ o}
  plain : Light p r 1 off
  σ : off → X
  section_eq : ∀ y, p (σ y) = y
  section_holo : Holo σ
  local_core (y : off) (h) : core.z ⟨σ y, h⟩ = z (q y)
  local_plain (y : off) (h) : plain.z ⟨σ y, h⟩ = 1

namespace Spike

variable {p r q o}
variable [T2Space Z] (t : Spike p r q o n)

def cut : Cut t.s t.z o :=
  Classical.choice (L.cut (t.op.mem_nhds t.center) t.coord t.zero t.pos)

def inner : Layer p r where
  s := q ⁻¹' t.s
  isOpen := t.op.preimage t.holo.continuous
  theta := -t.core.alpha
  potential := t.core.potential (fun _ _ e => t.core.scale e)
  w := t.cut.w ∘ q
  sm := t.cut.smooth.comp t.holo
  zero _ h :=
    (t.cut.zero (fun hx => h (t.cut.sub hx))).comp_tendsto (t.holo.continuous.tendsto _)

def outer : Layer p r where
  s := t.off
  isOpen := t.away.symm ▸ (isOpen_ne_fun t.holo.continuous continuous_const)
  theta := -t.plain.alpha
  potential := t.plain.potential (fun _ _ e => t.plain.scale e)
  w y := 1 - t.inner.w y
  sm := (psmooth_const _).sub t.inner.sm
  zero y h := by
    rw [t.away] at h
    have c := t.holo.continuous.tendsto y
    rw [not_not.mp h] at c
    exact (t.cut.one.comp_tendsto c).mono fun _ e => sub_eq_zero.mpr e.symm

structure Pair (u v : Form X) (ω : Form Y) : Prop where
  ui : t.inner.Eff u
  vo : t.outer.Eff v
  realizes : Realizes p r (u + v) ω

lemma pair : ∃ u v ω, t.Pair u v ω := by
  obtain ⟨u, ui⟩ := t.inner.effect t.gauge
  obtain ⟨v, vo⟩ := t.outer.effect t.gauge
  obtain ⟨ω,h⟩ := Potential.realizes t.gauge
    (t.inner.blend t.outer t.gauge ui vo (fun _ => add_sub_cancel _ _))
  exact ⟨u, v, ω, ui, vo, h⟩

def frame : t.off → p ⁻¹' t.off :=
  fun y => ⟨t.σ y, show p (t.σ y) ∈ t.off from (t.section_eq _).symm ▸ y.property⟩

namespace Pair

variable {t} {u v : Form X} {ω : Form Y}
variable (h : t.Pair u v ω)
variable {U : Type} [TopologicalSpace U] [PlotSpace U]

include h

lemma pull_eq {j : U → X} (hj : Holo j) {f : U → Y} (hf : Holo f)
    (e : p ∘ j = f) (hv : pull hj v = 0) :
    pull hf ω = curl (pull hj u) := by
  rw [← pull_comp' t.gauge.holo hj hf e, h.realizes.pull, pull_curl, map_add, hv, add_zero]

lemma section_zero : pull t.section_holo v = 0 := by
  have hf : Holo t.frame := holo_subtype_iff.mpr t.section_holo
  exact (t.outer.inner h.vo t.gauge hf).trans (by
    have e : pull hf t.outer.theta = 0 := t.plain.pull_zero hf 1 (fun _ => t.local_plain _ _)
    exact mul_eq_zero_of_right _ e)

lemma test {p₀ : V n → Y} {x} (hp : Plot p₀ x)
    {k : V n → U} (hk : Plot k x) {j : U → X} (hj : Holo j)
    (e : p₀ =ᶠ[𝓝 x] (p ∘ j) ∘ k)
    (hv : pull hj v = 0) :
    (ω ^ n).ev p₀ x = ((curl (pull hj u)) ^ n).ev k x := by
  rw [(ω ^ n).ev_congr hp e, ← ev_pull (t.gauge.holo.comp hj) _ hk, map_pow,
    h.pull_eq hj _ rfl hv]

lemma on_inner {j : U → p ⁻¹' (q ⁻¹' t.s)} (hj : Holo j) :
    pull (holo_val.comp hj) u =
      c (t.inner.sm.comp (t.gauge.holo.comp (holo_val.comp hj))) * -(t.core.along hj).alpha := by
  have e : pull hj t.inner.theta = -(t.core.along hj).alpha := by
    change pull hj (-t.core.alpha) = _
    rw [map_neg, t.core.natural hj (t.core.along hj) rfl]
  rw [← e]
  exact t.inner.inner h.ui t.gauge hj

lemma center {p₀ : V n → Y} {x} (hp : Plot p₀ x)
    (hx : q (p₀ x) = o) :
    Blade.top ((ω ^ n).ev p₀ x) = 0 := by
  obtain ⟨f, hf, ef⟩ := t.gauge.split.from_plot hp
  let U := {z : X | p z ∈ q ⁻¹' t.s ∧ t.inner.w (p z) = 1}
  have conv : Tendsto (q ∘ p ∘ f) (𝓝 x) (𝓝 o) := by
    rw [ef.eq_of_nhds] at hx
    rw [← hx]
    exact (t.holo.plot (t.gauge.holo.plot hf)).continuousAt
  obtain ⟨k,hk,ek⟩ := restrict_plot U hf
    ((conv.eventually (t.op.eventually_mem t.center)).and (t.cut.one.comp_tendsto conv))
  have hj : Holo (fun z : U => (⟨z.val,z.property.1⟩ : p ⁻¹' (q ⁻¹' t.s))) :=
    holo_subtype_iff.mpr holo_val
  have hv := t.outer.vanish h.vo t.gauge (holo_val.comp hj)
    (fun z => sub_eq_zero.mpr z.property.2.symm)
  rw [h.test hp hk (holo_val.comp hj) (ef.trans (ek.fun_comp p)) hv,
    h.on_inner hj, c_congr _ (psmooth_const 1) (funext fun z => z.property.2),
    c_const, map_one, one_mul]
  exact Beam.angular_top _ hk

lemma section_test {p₀ : V n → Y} {x} (hp : Plot p₀ x)
    {k : V n → U} (hk : Plot k x) {j : U → t.off} (hj : Holo j)
    (e : p₀ =ᶠ[𝓝 x] Subtype.val ∘ j ∘ k) :
    (ω ^ n).ev p₀ x = ((curl (pull (t.section_holo.comp hj) u)) ^ n).ev k x := by
  apply h.test hp hk
  · exact e.trans (Eventually.of_forall fun _ => (t.section_eq _).symm)
  · rw [pull_comp t.section_holo hj, h.section_zero, map_zero]

lemma outside {p₀ : V n → Y} {x} (hp : Plot p₀ x) (hx : p₀ x ∈ t.off)
    (he : q (p₀ x) ∉ t.cut.region) :
    Blade.top ((ω ^ n).ev p₀ x) = 0 := by
  let U := {y | y ∈ t.off ∧ t.cut.w (q y) = 0}
  obtain ⟨k,hk,e⟩ := restrict_plot U hp
    ((hp.continuousAt.eventually (t.outer.isOpen.eventually_mem hx)).and
      ((t.cut.zero he).comp_tendsto (t.holo.plot hp).continuousAt))
  have hj : Holo (fun y : U => (⟨y.val,y.property.1⟩ : t.off)) :=
    holo_subtype_iff.mpr holo_val
  have hu := t.inner.vanish h.ui t.gauge (t.section_holo.comp hj)
    (fun y => (congrArg t.inner.w (t.section_eq _)).trans y.property.2)
  rw [h.section_test hp hk hj e, hu, curl, map_zero, smul_zero, zero_pow t.pos.ne', ev_zero,
    map_zero]

open scoped ComplexOrder

open scoped ContDiff in
omit h in
private lemma radial_derivative (b : Beam U n) {w : U → ℂ} (hw : PSmooth w)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ y, w y = f (size (b.z y)))
    {k : V n → U} {x} (hk : Plot k x) :
    (d (c hw)).ev k x =
      (↑(deriv f (size (b.z (k x))) : ℝ) : ℂ) • (d b.T).ev k x := by
  have ha := (((b.holo_z.psmoothV.post size_smooth).plot hk).differentiableAt
    (by simp)).hasFDerivAt
  rw [ev_d_c _ hk, Beam.T, ev_d_c _ hk, ← map_smul]
  congr 1
  have d1 := Complex.ofRealCLM.hasFDerivAt.comp x ha
  have d2 := Complex.ofRealCLM.hasFDerivAt.comp x
    (((hf.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x ha)
  change fderiv ℝ (w ∘ k) x = _ • fderiv ℝ (Complex.ofRealCLM ∘ ((size ∘ b.z) ∘ k)) x
  rw [d1.fderiv]
  have ee : w ∘ k = Complex.ofRealCLM ∘ f ∘ ((size ∘ b.z) ∘ k) :=
    funext fun _ => he _
  rw [ee,d2.fderiv]
  ext y
  simp

def radius (t : Spike p r q o n) (y : Y) := size (t.z (q y))

lemma shell {p₀ : V n → Y} {x} (hi : IsoAt p₀ x)
    (hx : q (p₀ x) ≠ o) (hs : q (p₀ x) ∈ t.cut.region) :
    ∃ a : ℂ, 0 < a ∧
      Blade.top ((ω ^ n).ev p₀ x) =
        (t.cut.f (radius t (p₀ x)) : ℂ) ^ (n - 1) *
        ↑(deriv t.cut.f (radius t (p₀ x)) : ℝ) * a := by
  have hp := plot_iff.mpr hi.holoAt
  let U := t.off ∩ q ⁻¹' t.cut.region
  let j : U → t.off := fun y => ⟨y.val,y.property.1⟩
  have hj : Holo j := holo_subtype_iff.mpr holo_val
  let i (y : U) : p ⁻¹' (q ⁻¹' t.s) :=
    ⟨t.σ (j y), show q (p _) ∈ t.s from
      (congrArg q (t.section_eq (j y))).symm ▸ t.cut.sub y.property.2⟩
  have ki : Holo i := holo_subtype_iff.mpr (t.section_holo.comp hj)
  let b := t.core.along ki
  have bz (y : U) : b.z y = t.z (q y) := t.local_core (j y) (i y).property
  have ux : p₀ x ∈ U := ⟨t.away.symm ▸ hx, hs⟩
  have uo : IsOpen U := t.outer.isOpen.inter (t.cut.isOpen.preimage t.holo.continuous)
  obtain ⟨k,hk,e⟩ := restrict_plot U hp (hp.continuousAt (uo.mem_nhds ux))
  have germ : t.z ∘ q ∘ p₀ =ᶠ[𝓝 x] b.z ∘ k := by
    filter_upwards [e] with v hv
    exact (congrArg (t.z ∘ q) hv).trans (bz _).symm
  have iso := (((t.cut.iso hs).comp (f := q ∘ p₀) ((t.iso hx).comp hi)).congr germ)
  let R := b.tang k x
  refine ⟨_, mul_pos R.pos (R.std_positive iso.bijective.injective), ?_⟩
  have hw := t.inner.sm.comp (t.gauge.holo.comp (holo_val.comp ki))
  have we (y : U) :
      (t.inner.w ∘ p ∘ Subtype.val ∘ i) y = t.cut.f (size (b.z y)) := by
    change t.cut.w (q (p (t.σ (j y)))) = _
    rw [bz, t.section_eq]
    exact t.cut.eq y.property.2
  have ku : pull (t.section_holo.comp hj) u = c hw * -b.alpha := h.on_inner ki
  rw [h.section_test hp hk hj e, ku,
    b.blend_top hw hk (radial_derivative b hw t.cut.cd we hk), we]
  have vr : radius t (p₀ x) = size (b.z (k x)) := congrArg size germ.eq_of_nhds
  rw [vr, mul_assoc, mul_assoc, mul_assoc]

lemma nonpos (e : Patch Y n) (x) (hx : x ∈ e.source) :
    Blade.top ((ω ^ n).ev e x) ≤ 0 := by
  by_cases ho : q (e x) = o
  · exact (h.center (e.plot hx) ho).le
  by_cases hs : q (e x) ∈ t.cut.region
  · obtain ⟨a,ha,eq⟩ := h.shell (e.isoAt hx) ho hs
    rw [eq]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (Complex.zero_le_real.mpr (t.cut.nonneg _)) _)
      (by exact_mod_cast t.cut.antitone.deriv_nonpos)) ha.le
  exact (h.outside (e.plot hx) (t.away.symm ▸ ho) hs).le

lemma strict [PureDim Y n] :
    ∃ e : Patch Y n, ∃ x ∈ e.source, Blade.top ((ω ^ n).ev e x) < 0 := by
  obtain ⟨a,hs,ho,hf,hd⟩ := t.cut.point
  obtain ⟨y,rfl⟩ := t.surj ho
  obtain ⟨e,x,hx,rfl⟩ := PureDim.param n y
  obtain ⟨a,ha,eq⟩ := h.shell (e.isoAt hx) ho hs
  refine ⟨e,x,hx,?_⟩
  rw [eq,radius]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos (Complex.zero_lt_real.mpr hf) _) (by exact_mod_cast hd)) ha

end Pair
end Spike
end OAI.AlgebraicGeometry.Langlands.Betti.L
