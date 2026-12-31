module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactHigh
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ctx
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBase
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Localize
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Low
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelNorm
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.SlabWeight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.StrataLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spin.WeylPull

/-!
# Compact curvature estimates: API

Predicates and contracts for use in the rest of the Kerr stability argument.
`HighAPI` and `ConversionAPI` are assembled.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter
open C

open SmoothBranching

/-! ## Physical frame of a sheet -/

def C.Phy.mkFrame {z : Zone} (u : Jet z Raw)
    (h : ∀ [UIdx] (y : z.Loc), Phy.Reg (u y)) :
    FrameFields z where
  θ := u.post Phy.theta fun y => Phy.theta_cd (h y)
  e := u.post Phy.frame fun y => Phy.frame_cd (h y)
  Γ := u.post Phy.gamma fun y => Phy.gamma_cd (h y)
  dens := u.post Phy.dens fun y => Phy.dens_cd (h y)

namespace Sheet

variable {d : Drum} (s : Sheet d)

lemma phyReg [UIdx] (y : d.zone.Loc) : Phy.Reg (s.u y) := by
  refine ⟨s.det y, ?_⟩
  rw [s.I, Model.I_Ω]
  exact (d.good.x_pos y.property).ne'

lemma phyReg_model [UIdx] (y : d.zone.Loc) : Phy.Reg (s.model y) :=
  ⟨s.det_model y, (d.good.x_pos y.property).ne'⟩

/-- Physical frame. -/
def frame : FrameFields d.zone :=
  Phy.mkFrame s.u s.phyReg

/-- Instantaneous Kerr-frame quantities (not necessarily torsion-free). -/
def kframe : FrameFields d.zone :=
  Phy.mkFrame s.model s.phyReg_model

variable [UIdx] (y : d.zone.Loc)

lemma frame_inv : s.frame.θ y * s.frame.e y = 1 := (s.phyReg y).inv

lemma frame_θ : s.frame.θ y = Phy.theta (s.u y) := rfl
lemma frame_Γ : s.frame.Γ y = Phy.gamma (s.u y) := rfl
lemma kframe_θ : s.kframe.θ y = Phy.theta (s.model y) := rfl
lemma kframe_Γ : s.kframe.Γ y = Phy.gamma (s.model y) := rfl

end Sheet

/-!
## Curvature towers of a sheet

* `J`: actual physical curvature tower of the solution;
* `Kj`: tower of the stationary solution at parameter `p`, evaluated at
  the moving parameter `p(t)`. All differentiations building the tower
  are taken at **fixed** parameter.
* `errJ`: difference of these towers; likewise we compare errors of a pair.
* `F`: the four-way difference after normalization by the context scale
  and multiplication by the level weight.
-/

def C.encode : Two LorAlg →L[ℝ] C.Tensor 0 := Spin.ofTwoL
def C.decode : C.Tensor 0 →L[ℝ] Two LorAlg := Spin.toTwoL

/-! #### Tower on the stationary family -/

namespace C.Frozen

abbrev Space := V 4 × V 4

def raw : Space → Raw := Function.uncurry Model.raw

def step {j : ℕ} (t : Space → Tensor j) (q : Space) : Tensor (j+1) :=
  pushJet j (Phy.frame (raw q))
    ((fun i => fderiv ℝ t q (0, e4 i)) + connJet j (Phy.gamma (raw q)) (t q))

def tower : ∀ j, Space → Tensor j :=
  Nat.rec (fun q => encode (pweyl (raw q))) fun _ => step

lemma tower_zero (q : Space) :
    tower 0 q = encode (pweyl (raw q)) := rfl

lemma tower_succ (j : ℕ) (q : Space) :
    tower (j+1) q = step (tower j) q := rfl

structure Reg (q : Space) : Prop where
  cd : ContDiffAt ℝ ∞ raw q
  phy : Phy.Reg (raw q)

lemma tower_cd (j : ℕ) {q : Space} (h : Reg q) :
    ContDiffAt ℝ ∞ (tower j) q := by
  induction j with
  | zero =>
      exact encode.contDiff.contDiffAt.fun_comp q ((Phy.pweyl_cd h.phy).fun_comp q h.cd)
  | succ j ih =>
      have hd : ContDiffAt ℝ ∞ (fun q i => fderiv ℝ (tower j) q (0, e4 i)) q :=
        contDiffAt_pi.mpr fun _ => ih.fderiv_right_succ.clm_apply contDiffAt_const
      exact ((pushJet j).contDiff.contDiffAt.fun_comp q
        ((Phy.frame_cd h.phy).fun_comp q h.cd)).clm_apply
          (hd.add (((connJet j).contDiff.contDiffAt.fun_comp q
            ((Phy.gamma_cd h.phy).fun_comp q h.cd)).clm_apply ih))

end C.Frozen

namespace Sheet

variable {d : Drum} (s : Sheet d)

/-- Tower of physical curvature Jets. -/
def J : ∀ j, Jet d.zone (Tensor j) :=
  Nat.rec
    (s.u.post (fun r => encode (pweyl r)) fun y =>
      encode.contDiff.contDiffAt.fun_comp _ (Phy.pweyl_cd (s.phyReg y)))
    fun _ => s.frame.covJet

def phase : Jet d.zone Frozen.Space :=
  s.p.pair (Jet.coord _)

lemma phase_reg [UIdx] (y : d.zone.Loc) : Frozen.Reg (s.phase y) :=
  ⟨s.valid.regular y.property, s.phyReg_model y⟩

/-- Tower of frozen Kerr jets evaluated at the moving parameter. -/
def Kj (j : ℕ) : Jet d.zone (Tensor j) :=
  s.phase.post (Frozen.tower j) fun y => Frozen.tower_cd j (s.phase_reg y)

def errJ (j : ℕ) : Jet d.zone (Tensor j) :=
  s.J j - s.Kj j

variable [UIdx] (y : d.zone.Loc)

lemma J_zero : s.J 0 y = encode (pweyl (s.u y)) := rfl

lemma Kj_zero : s.Kj 0 y = encode (pweyl (s.model y)) := rfl

lemma Kj_apply (j : ℕ) : s.Kj j y = Frozen.tower j (s.phase y) := rfl

end Sheet

namespace Ctx
open scoped SmoothBranching.PolyFamily

variable (c : Ctx)

/-- Four-way difference of curvature towers. -/
def errJ (j : ℕ) : Jet c.d.zone (Tensor j) :=
  c.s.errJ j - c.s'.errJ j

/-- Weight divided by the bootstrap scale. -/
def factor (l : Level) : Jet c.d.zone ℝ :=
  c.d.weight l * Jet.const _ (c.ε⁻¹)

def F (l : Level) (j : ℕ) : Jet c.d.zone (Tensor j) :=
  c.factor l • c.errJ j

def rate (l : Level) : Jet c.d.zone ℝ :=
  c.d.jt.post (fun t => l.expo / 2 / (1+t)) fun y =>
    contDiffAt_const.div (contDiffAt_const.add contDiffAt_id)
      (add_pos_of_pos_of_nonneg one_pos y.property.1.1).ne'

/-- Logarithmic derivative of the level weight (frame components). -/
def wt (l : Level) : Jet c.d.zone (V 4) :=
  c.rate l • c.s.frame.e.post (fun e => e 0) fun _ => by poly_fam

variable (l : Level) [UIdx]

lemma factor_apply (y : c.d.zone.Loc) :
    c.factor l y = l.weight (y.val 0) / c.ε :=
  (div_eq_mul_inv _ _).symm

lemma F_apply (j : ℕ) (y : c.d.zone.Loc) :
    c.F l j y = (l.weight (y.val 0) / c.ε) • c.errJ j y := by
  rw [← factor_apply]
  rfl

lemma wt_apply (y : c.d.zone.Loc) :
    c.wt l y = (l.expo / 2 / (1+y.val 0)) • c.s.frame.e y 0 := rfl

end Ctx

/-!
## Building the energy scene

The trapping vector fields are needed only in the limiting exterior.
To make them globally smooth on the drum, we use localization by exhaustion:
formulas are guaranteed at points lying in the finite part of the exterior.
-/

/-- Evaluate a stationary family at the parameters and spatial coordinates,
with localization to the smooth locus. -/
def Sheet.composeLocal {d : Drum} (s : Sheet d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : V 4 → V 4 → E) :
    Jet d.zone E :=
  (s.p.pair (Jet.base _)).localize (Function.uncurry g)

namespace Ctx

variable (c : Ctx) (l : Level)

def trunc (m : ℕ) (h : 999 ≤ m) : Scene where
  d := c.d
  wallTiny := little_one_iff.mp c.wall
  m := m
  large := h
  F := c.F l
  fr := c.s.frame
  wt := c.wt l
  X := c.s.composeLocal Geo.Xi
  Y := c.s.composeLocal Geo.Yi
  L := c.s.composeLocal Geo.Li
  A := c.s.composeLocal Geo.Ai
  B := c.s.composeLocal Geo.Bi
  α := c.s.composeLocal Geo.α
  κinv := c.s.composeLocal (fun p z => (Geo.κ p z)⁻¹)
  f := c.s.composeLocal Geo.f
  b := c.s.composeLocal Geo.b

def scene : Scene :=
  c.trunc l (l.order c.N - 1) (by have := c.large; have := l.order_ge c.N; omega)

lemma scene_m : (c.scene l).m = l.order c.N - 1 := rfl

lemma scene_n : (c.scene l).n = l.order c.N := by
  rw [Scene.n, scene_m, Nat.sub_add_cancel]
  have := l.order_ge c.N
  have := c.large
  omega

end Ctx

/-!
## Inputs for pointwise compact conversion estimates

"Tame" through an order a bit above half, with extra derivatives on
the second solution. We allow simultaneously a probe/L² price `r`
and the unit/Sobolev price. Positive parameter derivatives have prices
through every order; hypotheses concerning these and the second solution
are available independently of the top compact bootstrap on the difference.
-/

/-- Low derivative cost at point z, scale u. -/
structure Err.SoftCost {d : Drum} (e : Err d) (z : ∀ [UIdx], d.zone.Loc)
    (k : ℕ) (u : Hy ℝ) : Prop where
  a : Jet.PCap z k true e.a u
  w : Jet.PCap z k true e.w u
  pos : ∀ i j, Jet.PCap z j true (e.p.P i) u

structure Ctx.Tame (c : Ctx) (z : ∀ [UIdx], c.d.zone.Loc)
    (r : Hy ℝ) : Prop where
  far : 1 ≲ x z.val
  p' : ‖c.s'.p z‖ ≺₀ 1
  delta : ‖c.err.p z‖ ≺₀ c.ε
  unit' : c.s'.err.SoftCost z (c.N + 5) 1
  cost' : c.s'.err.SoftCost z (c.N + 5) r
  unit : c.err.SoftCost z (c.N - 25) c.ε
  cost : c.err.SoftCost z (c.N - 25) (c.ε * r)

lemma Err.SoftCost.mono {d : Drum} {e : Err d} {z : ∀ [UIdx], d.zone.Loc}
    {k : ℕ} {u v : Hy ℝ} (h : e.SoftCost z k u) (hu : u ≲ v) :
    e.SoftCost z k v where
  a := fun w hw => (h.a w hw).trans hu
  w := fun w hw => (h.w w hw).trans hu
  pos := fun i j w hw => (h.pos i j w hw).trans hu

namespace Ctx.Tame

variable {c : Ctx} {z : ∀ [UIdx], c.d.zone.Loc} {r s : Hy ℝ}

lemma mono (h : c.Tame z r) (hr : r ≲ s) : c.Tame z s :=
  { h with cost' := h.cost'.mono hr, cost := h.cost.mono (Bound.rfl.mul hr) }

lemma one (h : c.Tame z r) : c.Tame z 1 :=
  { h with cost' := h.unit', cost := by simpa only [mul_one] using h.unit }

end Ctx.Tame

/-! ## Compact low inputs, organized for high estimates -/

namespace Ctx

/-- Pointwise low costs summed over slabs. -/
abbrev Soft (c : Ctx) (t : c.d.Time) : Prop :=
  Often fun k A =>
    ∀ z : ∀ [UIdx], c.d.zone.Loc, Ev (z.val 0 ∈ slab t.val k) →
      1 ≲ x z.val → c.Tame z (A / (3 : Level).weight (z.val 0))

namespace Soft

variable {c : Ctx} {t s : c.d.Time}

lemma mono (h : c.Soft t) (hst : s ≤ t) : c.Soft s :=
  Major.mono h fun _ _ g z hz =>
    g z ((hz.and hst).mono fun h => slab_mono h.2 h.1)

lemma tame (h : c.Soft t) (z : ∀ [UIdx], c.d.zone.Loc) (hz : Ev (z.val 0 ≤ t.val))
    (hc : 1 ≲ x z.val) : c.Tame z 1 := by
  let k : Hy ℕ := Kerr.Gauge.current (z.val 0)
  exact Tame.one (often_one h k z (hz.mono fun hz => mem_slab_current ⟨z.property.1.1, hz⟩) hc)

end Soft
end Ctx

/-!
## Bulk and slice consequences of the compact low inputs

In particular, tame dynamic errors are paid even in a squared top-jet cost
with no full bulk estimate. Pick an internal slab envelope for both the low
inputs and the inverse weight. Then their product loses two factors of the
envelope, and in L² the envelope times a level-weighted top field is paid by
the slice estimates.
-/

section

open Kerr.Gauge

lemma Drum.Time.mul_envelope {d : Drum} (t : d.Time)
    {f : ∀ [UIdx], d.zone.Loc → ℝ} (hf : ∀ [UIdx], Continuous f)
    {b : Hy (ℕ → ℝ)} (hb : Often fun k B => b k ≲ B)
    (h : ∀ s : d.Time, s ≤ t → ∀ᶠ p in s.slice.probes, 1 ≲ x p.x.val → f p.x ≲ p.A) :
    ∀ᶠ p in t.bulk.probes, 1 ≲ x p.x.val → b (current (p.x.val 0)) * f p.x ≲ p.A := by
  rw [t.bulk.compact_iff_forall]
  intro r hr
  suffices ∀ᶠ p in t.bulk.probes, Ev (r ≤ x p.x.val) →
      b (current (p.x.val 0)) * f p.x ≲{false} 1 * p.A by simpa only [one_mul]
  refine t.envelope_bulkOn b hb {z | r ≤ x z}
    (.of_forall (measurableSet_le measurable_const continuous_x.measurable)) f hf ?_
  intro s hs
  simp only [one_mul]
  exact (s.slice.compact_iff_forall).mp (h s hs) r hr

namespace Ctx.Soft

variable {c : Ctx} {t : c.d.Time}

lemma scale (z : ∀ [UIdx], c.d.zone.Loc) (l : Level) {b A : Hy ℝ}
    (h : c.Tame z (b / (3 : Level).weight (z.val 0))) (hle : b ≲ A) :
    c.Tame z (A / l.weight (z.val 0)) := by
  apply h.mono
  simp only [div_eq_mul_inv]
  refine hle.mul (.of_le (.of_forall (inv_nonneg.mpr
    ((3 : Level).weight_pos z.property.1.1).le)) ?_)
  exact .of_forall (inv_anti₀ (l.weight_pos z.property.1.1) (l.weight_le z.property.1.1))

theorem slice (h : c.Soft t) (l : Level) :
    ∀ᶠ p in t.slice.probes, 1 ≲ x p.x.val → c.Tame p.x (p.A / l.weight (p.x.val 0)) := by
  filter_upwards [t.slice_unit, t.slice_mem] with p hA hmem hc
  have hz : Ev (p.x.val 0 ∈ slab t.val (current (p.x.val 0))) :=
    hmem.mono fun hm => mem_slab_current ⟨p.x.property.1.1, hm.1.le⟩
  exact scale p.x l (often_one h _ p.x hz hc) hA

theorem bulk (h : c.Soft t) (l : Level) :
    ∀ᶠ p in t.bulk.probes, 1 ≲ x p.x.val → c.Tame p.x (p.A / l.weight (p.x.val 0)) := by
  obtain ⟨b, hsq, hh⟩ := often_envelope h
  have hb := t.mul_envelope (f := fun _ => 1) continuous_const (often_of_sq hsq)
    (fun s _ => s.slice_unit.mono fun p h _ => h)
  simp only [mul_one] at hb
  filter_upwards [hb, t.bulk_mem] with p hb hmem hc
  have hz : Ev (p.x.val 0 ∈ slab t.val (current (p.x.val 0))) :=
    hmem.mono fun hm => mem_slab_current hm.1
  exact scale p.x l ((hh _).2 p.x hz hc) (hb hc)

theorem loss (h : c.Soft t) {f : ∀ [UIdx], c.d.zone.Loc → ℝ}
    (hf : ∀ [UIdx], Continuous f)
    (hs : ∀ s : c.d.Time, s ≤ t → ∀ᶠ p in s.slice.probes, 1 ≲ x p.x.val → f p.x ≲ p.A) :
    ∀ᶠ p in t.bulk.probes, 1 ≲ x p.x.val →
      ∃ r : Hy ℝ, c.Tame p.x r ∧ r * f p.x ^ 2 ≲ p.A ^ 2 := by
  obtain ⟨b, hsq, hh⟩ := often_envelope (Major.and h ((3 : Level).often (by norm_num)))
  filter_upwards [t.mul_envelope hf (often_of_sq hsq) hs, t.bulk_mem] with p hb hmem hc
  have hz : Ev (p.x.val 0 ∈ slab t.val (current (p.x.val 0))) :=
    hmem.mono fun hm => mem_slab_current hm.1
  refine ⟨_, (hh _).2.1 p.x hz hc, ?_⟩
  have sq := (hb hc).pow 2
  simp only [mul_pow] at sq
  refine .trans (.mul ?_ .rfl) sq
  simp only [div_eq_mul_inv, pow_two]
  exact .mul .rfl ((hh _).2.2 _ (hz.mono fun hz => hz.1))

end Ctx.Soft
end

/-! ## Arranging the low inputs for the compact high estimates -/

private theorem cost {d : Drum} {t : d.Time} {e : Err d} {ε : Hy ℝ} {n m : ℕ}
    (h : e.Low n ε true t) (g : e.Param ε true t) (hm : m ≤ n - 25) :
    Often fun k A =>
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val k) → 1 ≲ x z.val →
        e.SoftCost z m (ε * (A / (3 : Level).weight (z.val 0))) ∧
        e.SoftCost z m ε := by
  have main : Often fun k A =>
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val k) → 1 ≲ x z.val →
        e.SoftCost z m (ε * (A / (3 : Level).weight (z.val 0))) := by
    majorize [h, g.slabs] with k A hl hp
    intro z hz hx
    simp only [← mul_div_assoc]
    have low := hl z hz hx
    exact ⟨fun _ hw => low.a _ (hw.trans hm), fun _ hw => low.w _ (hw.trans hm),
      fun i j => hp z hz j i⟩
  refine Major.mono main fun k _ hh z hz hx => ⟨hh z hz hx, ?_⟩
  refine (often_one main k z hz hx).mono ?_
  have hle : 1 / (3 : Level).weight (z.val 0) ≲ 1 := by
    apply Bound.of_le (.of_forall (div_nonneg zero_le_one
      ((3 : Level).weight_pos z.property.1.1).le))
    exact .of_forall ((div_le_one ((3 : Level).weight_pos z.property.1.1)).mpr
      ((3 : Level).one_le_weight z.property.1.1))
  simpa only [mul_one] using (show ε ≲ ε from .rfl).mul hle

theorem Ctx.soft_of_low {c : Ctx} {t : c.d.Time}
    (low : c.err.Low c.N c.ε true t) (param : c.err.Param c.ε true t)
    (low' : c.s'.err.Low (c.N + 60) 1 true t) (param' : c.s'.err.Param 1 true t) :
    c.Soft t := by
  have hn : c.N + 5 ≤ (c.N + 60) - 25 := by omega
  majorize [cost low param le_rfl, cost low' param' hn] with k A h g
  intro z hz hx
  specialize h z hz hx
  specialize g z hz hx
  simp only [one_mul] at g
  have hzt : Ev (z.val 0 ≤ t.val) := hz.mono fun h => (slab_subset h).2
  refine ⟨hx, ?_, param.val z hzt, g.2, g.1, h.2, h.1⟩
  exact Rel.norm_evEq (.of_forall (sub_add_cancel (c.s'.p z) c.s'.ref).symm)
    (Rel.norm_add (param'.val z hzt) c.refTiny')

/-!
## Compact-region jet conversion

At a point where the tame hypotheses hold:

* Low estimates on connection and Weyl errors transfer to covariant jets,
  including for the second solution to higher order.
* Given a higher estimate on connection error through order `m-1`, through
  order `m` the Weyl-error estimate is equivalent to the covariant-jet
  estimate. We state this on normalized fields `F`.
-/

section

open Jet

namespace C

class ConversionAPI : Prop where
  errJ'_cap {c : Ctx} {z : ∀ [UIdx], c.d.zone.Loc} {r : Hy ℝ}
    (h : c.Tame z r) (j k : ℕ) (hjk : j + k ≤ c.N + 5) :
    PCap z k true (c.s'.errJ j) r

  errJ_cap {c : Ctx} {z : ∀ [UIdx], c.d.zone.Loc} {r : Hy ℝ}
    (h : c.Tame z r) (j k : ℕ) (hjk : j + k ≤ c.N - 25) :
    PCap z k true (c.errJ j) (c.ε*r)

  convertF {c : Ctx} {z : ∀ [UIdx], c.d.zone.Loc} {A : Hy ℝ}
    (l : Level) (h : c.Tame z (A / l.weight (z.val 0)))
    {m : ℕ} {b : Bool} (hm : m ≤ c.N + 5)
    (ha : PCap z (m-1) b c.err.a (c.ε*A / l.weight (z.val 0))) :
    PCap z m b c.err.w (c.ε*A / l.weight (z.val 0)) ↔ ∀ j ≤ m, ‖c.F l j z‖ ≲{b} A

end C

namespace Ctx.Tame

export C.ConversionAPI (errJ'_cap errJ_cap convertF)

end Ctx.Tame
end

/-!
## Inputs to the compact high estimates
-/

namespace Err

variable {d : Drum}

lemma Seed.slice {e : Err d} {N : ℕ} {ε : Hy ℝ} (h : e.Seed N ε)
    (l : Level) (t : d.Time) (ht : t ≤ 0) :
    ∀ᶠ p in t.slice.probes, 1 ≲ x p.x.val →
      e.PCap p.x N true (ε*p.A/l.weight (p.x.val 0)) := by
  filter_upwards [t.slice_mem, t.slice_unit] with p hp hA hx
  have hz : Ev (p.x.val 0 = 0) :=
    (hp.and (Drum.Time.le_iff.mp ht)).mono fun h' => h'.1.1.trans (h'.2.antisymm t.mem.1)
  have hε : ε ≲ ε*p.A := by
    simpa only [mul_one] using (show ε ≲ ε from .rfl).mul hA
  exact (h _ hz hx).trans (hε.trans (.of_ev_eq (hz.mono fun hz => by
    rw [hz, Level.weight_zero, div_one])))

/-- Used to control incoming radiation at large but fixed radii. -/
def Remote (e : Err d) (N : ℕ) (ε : Hy ℝ) (t : d.Time) (l : Level) : Prop :=
  ∀ᶠ p in t.bulk.probes, Ev (x p.x.val ≤ 1/8) → ∀ w : Word, w.length ≤ l.order N →
    x p.x.val ^ 11 * l.weight (p.x.val 0) * ‖e.w.Zs w p.x‖ ≲ ε * p.A

lemma Remote.restrict {e : Err d} {N : ℕ} {ε : Hy ℝ} {t s : d.Time} {l : Level}
    (h : e.Remote N ε t l) (hst : s ≤ t) :
    e.Remote N ε s l :=
  Drum.Time.bulk_mono hst h

end Err

/-!
## Compact curvature-jet stage of the energy bootstrap

Work at one level. Assume the low estimates (organized in `Ctx.Soft`),
and that all previous levels have been closed in the compact region.
Use also weak far estimates (`Err.Remote`). Improve the extra compact
detector `Scene.High`, as well as the compact budget, interleaving
energy estimates (deriving slab control `Ctx.Slabs`) and gauge estimates
(interface `Ctx.Recover`) in a second induction, on order.
-/

namespace Ctx

variable (c : Ctx) (l : Level) (t : c.d.Time)

/-- Compact estimates at order m (whole compact region if below top). -/
structure Recovered (m : ℕ) : Prop where
  bulk : ∀ᶠ p in t.bulk.probes, 1 ≲ x p.x.val →
    (m < l.order c.N ∨ Ev (x p.x.val ≤ 0.27)) →
    c.err.PCap p.x m true (c.ε*p.A/l.weight (p.x.val 0))
  slice (u : c.d.Time) : u ≤ t → ∀ᶠ p in u.slice.probes, 1 ≲ x p.x.val →
    (m < l.order c.N ∨ Ev (x p.x.val ≤ 0.27)) →
    c.err.PCap p.x m true (c.ε*p.A/l.weight (p.x.val 0))

/-- Slab curvature estimates through order m. -/
abbrev Slabs (m : ℕ) : Prop :=
  C.Slabs (c.F l) t m (l.order c.N)

/-- Interface to compact gauge recovery at this level.

Turns slab estimates on intrinsic curvature jets into coordinate
connection and Weyl budgets.
-/
def Recover : Prop :=
  ∀ m ≤ l.order c.N, c.Slabs l t m → c.Recovered l t m

end Ctx

namespace C

class HighAPI : Prop where
  start (c : Ctx) (l : Level) :
    c.err.Seed c.N c.ε →
    c.Soft 0 →
    (c.scene l).High 1 true 0
  improve (c : Ctx) (t : c.d.Time) (l : Level) :
    c.err.Seed c.N c.ε →
    c.Soft t →
    (∀ k : Level, k < l → c.err.Compact c.N c.ε true t k) →
    c.err.Compact c.N c.ε false t l →
    c.err.Remote c.N c.ε t l →
    (c.scene l).High 1 false t →
    c.Recover l t →
    (c.scene l).High 1 true t ∧ c.err.Compact c.N c.ε true t l

end C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
