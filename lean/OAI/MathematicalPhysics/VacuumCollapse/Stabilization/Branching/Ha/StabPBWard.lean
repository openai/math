module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Ward identities and overlap (Ha2, Ha4, Ha5)

Ward conventions: the physical stress-density operator is `weft`, the
local correction and delayed stresses are combined in `B`, the allocator
stress is subtracted. Vanishing of both wave residual F and constraint C
is used for linearization. The auxiliary operators `Scene.aux` are
wave-normalized; the corresponding normalizers multiply these wave
residuals to give physical quantities.

* `WardAPI`: pointwise identities. In particular we do not identify
  linearizations by differentiating whole families with feedback, or need
  decay estimates here; these are jet identities plus exact matching of
  the readouts.
* `LapAPI`: overlap transformations, on the closed overlap, including
  compatibility of linearizations.

`Scene.Tint` also covers scale feedback, prescribed cosmological constant,
etc., for the nonlinear identities only.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Set Filter SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology ENat
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

/-! ## Elementary lemmas -/

section

variable {u : Ground G} {x : V 4}

lemma Aux.normal_det (a : Aux) {g : G} (hg : Reduced.Good g) :
    (a.normal g).det ≠ 0 := by
  cases a
  · exact hg.normC_det
  · exact hg.normX_det

lemma NE_invNE (hg : Reduced.Good (u.uncurry x)) (f : Ground G) :
    (NE u (invNE u f)).uncurry x = f.uncurry x :=
  mv_inv hg.normE_det _

lemma invNE_NE (hg : Reduced.Good (u.uncurry x)) (f : Ground G) :
    (invNE u (NE u f)).uncurry x = f.uncurry x :=
  inv_mv hg.normE_det _

lemma NE_eq (hg : Reduced.Good (u.uncurry x)) {f g : Ground G} :
    (NE u f).uncurry x = (NE u g).uncurry x ↔ f.uncurry x = g.uncurry x :=
  (mv_inj hg.normE_det).eq_iff

@[simp] lemma NE_zero (u : Ground G) : NE u 0 = 0 :=
  funext fun _ => funext fun _ => Matrix.mulVec_zero _

lemma NE_eq_zero (hg : Reduced.Good (u.uncurry x)) {f : Ground G} :
    (NE u f).uncurry x = 0 ↔ f.uncurry x = 0 := by
  simpa only [NE_zero] using! NE_eq (f := f) (g := 0) hg

lemma Aux.N_invN (a : Aux) (hg : Reduced.Good (u.uncurry x)) (f : Ground X) :
    (a.N u (a.invN u f)).uncurry x = f.uncurry x :=
  mv_inv (a.normal_det hg) _

lemma Aux.invN_N (a : Aux) (hg : Reduced.Good (u.uncurry x)) (f : Ground X) :
    (a.invN u (a.N u f)).uncurry x = f.uncurry x :=
  inv_mv (a.normal_det hg) _

lemma Aux.N_eq (a : Aux) (hg : Reduced.Good (u.uncurry x)) {f g : Ground X} :
    (a.N u f).uncurry x = (a.N u g).uncurry x ↔ f.uncurry x = g.uncurry x :=
  (mv_inj (a.normal_det hg)).eq_iff

@[simp] lemma Aux.N_zero (a : Aux) (u : Ground G) : a.N u 0 = 0 :=
  funext fun _ => funext fun _ => Matrix.mulVec_zero _

lemma Aux.N_eq_zero (a : Aux) (hg : Reduced.Good (u.uncurry x)) {f : Ground X} :
    (a.N u f).uncurry x = 0 ↔ f.uncurry x = 0 := by
  simpa only [Aux.N_zero] using! a.N_eq (f := f) (g := 0) hg

@[simp] lemma Scene.alloc_zero (s : Scene) : s.alloc 0 = 0 := by
  funext
  simp [Scene.alloc, push]

lemma Scene.alloc_eq_zero {s : Scene} (hn : s.setup.na = 0) (y) : s.alloc y = 0 := by
  funext
  simp [Scene.alloc, push, hn]

end

/-! ## Ward contract -/

/-- Local hypotheses for the nonlinear identities. `σ` is twice the
log-scale. Its prescribed derivatives have to match the environment
*after* actuation. -/
structure Scene.Tint (s : Scene) (σ : V 4 → ℝ) (Λ : ℝ) (u : Ground G)
    (x : V 4) : Prop where
  shape : Shape 4 s
  cd : ContDiffAt ℝ 3 u.uncurry x
  good : Reduced.Good (u.uncurry x)
  smooth : ContDiffAt ℝ 3 σ x
  scale : ∀ᶠ y in 𝓝 x, ((s.env u).uncurry y).2.1 = j1 (grad σ) y
  potential : ∀ᶠ y in 𝓝 x, ((s.env u).uncurry y).2.2.2 = Λ * Real.exp (σ y)

/-- Local hypotheses in one of the chambers (no scale actuation,
Λ = 0). -/
structure Scene.Desk (s : Scene) (c : Cyl.Ch) (u : Ground G) (x : V 4) : Prop where
  shape : Shape 4 s
  paint : s.paint = Paint.basic c.sgn
  cd : ContDiffAt ℝ 3 u.uncurry x
  good : Reduced.Good (u.uncurry x)

class WardAPI : Prop where
  ward {s : Scene} {σ Λ u x} (h : s.Tint σ Λ u x) :
    (NE u (s.F u)).uncurry x =
      ein Λ (j2 (fun y => Reduced.phys (σ y) (u.uncurry y)) x) +
      (s.B u (s.C u)).uncurry x - (s.alloc (s.output u)).uncurry x

  /-- The constraint wave residual is forced by the divergence of
  the normalized-back residual NE(F) (plus allocator output). -/
  Cward {s : Scene} {σ Λ u x} (h : s.Tint σ Λ u x) :
    (NC u (s.aux .c u (s.C u))).uncurry x =
      (s.D u (NE u (s.F u) + s.alloc (s.output u))).uncurry x

  tint {s : Scene} {c u x} (h : s.Desk c u x) :
    s.Tint (seam c) 0 u x

  D_eq {s : Scene} {c u x} (h : s.Desk c u x) (f) :
    (s.D u f).uncurry x = rip c u f x

  J_eq {s : Scene} {c u x} (h : s.Desk c u x) (w) :
    (s.J u w).uncurry x = drape c u w x

  dC_eq {s : Scene} {c u x} (h : s.Desk c u x) (v) :
    (s.dC u v).uncurry x =
      fderiv ℝ Reduced.C ((s.auxState u).uncurry x) (0, v.j1.uncurry x) +
      (push s.setup.span s.setup.nx s.setup.sendX (s.setup.readX v)).uncurry x

  /-- Linearized identity on a background with constraint and equation
  satisfied locally as specified (also C zero on sensors). The dC on the right is written without
  slot variation. -/
  dward {s : Scene} {c u x} (h : s.Desk c u x)
      {v : Ground G} (hv : ContDiffAt ℝ 2 v.uncurry x) (dξ)
      (hc : (s.C u).j1.uncurry x = 0) (hf : (s.F u).uncurry x = 0)
      (hz : ∀ z ∈ s.setup.sensors, (s.C u).uncurry z = 0) :
    (NE u (s.dFξ u v dξ)).uncurry x =
      dWeft c u v x + (s.B u (s.dC u v)).uncurry x -
      (s.alloc (s.setup.readA v + dξ)).uncurry x

  aux_c {s : Scene} {c u x} (h : s.Desk c u x)
      {w : Ground X} (hw : ContDiffAt ℝ 2 w.uncurry x) :
    (NC u (s.aux .c u w)).uncurry x = rip c u (s.B u w) x

  aux_x {s : Scene} {c u x} (h : s.Desk c u x)
      {w : Ground X} (hw : ContDiffAt ℝ 2 w.uncurry x)
      (hc : (s.C u).j1.uncurry x = 0) :
    (NX u (s.aux .x u w)).uncurry x = (s.dC u (s.J u w)).uncurry x

  aux_x' {s : Scene} {c u x} (h : s.Desk c u x)
      {w : Ground X} (hw : ContDiffAt ℝ 2 w.uncurry x)
      (hc : (s.C u).j1.uncurry x = 0)
      (hs : ∀ y ∈ s.setup.sensors, s.Desk c u y) :
    (NX u (s.aux .x u w)).uncurry x =
      (s.dC u (Ground.curry (drape c u w))).uncurry x

namespace Scene.Tint

export WardAPI (ward Cward)

variable [WardAPI] {s : Scene} {σ : V 4 → ℝ} {Λ : ℝ} {u : Ground G} {x : V 4}

lemma ward_zero (h : s.Tint σ Λ u x) (hn : s.setup.na = 0) :
    (NE u (s.F u)).uncurry x =
      ein Λ (j2 (fun y => Reduced.phys (σ y) (u.uncurry y)) x) +
      (s.B u (s.C u)).uncurry x := by
  rw [h.ward, alloc_eq_zero hn]
  exact sub_zero _

lemma Cward_zero (h : s.Tint σ Λ u x) (hn : s.setup.na = 0) :
    (NC u (s.aux .c u (s.C u))).uncurry x =
      (s.D u (NE u (s.F u))).uncurry x := by
  rw [h.Cward, alloc_eq_zero hn, add_zero]

end Scene.Tint

namespace Scene.Desk

export WardAPI (tint D_eq J_eq dC_eq dward aux_c aux_x aux_x')

variable [WardAPI] {s : Scene} {c : Cyl.Ch} {u : Ground G} {x : V 4}

lemma ward (h : s.Desk c u x) :
    (NE u (s.F u)).uncurry x = weft c u x +
      (s.B u (s.C u)).uncurry x - (s.alloc (s.output u)).uncurry x := by
  unfold weft
  exact h.tint.ward

lemma Cward (h : s.Desk c u x) :
    (NC u (s.aux .c u (s.C u))).uncurry x =
      rip c u (NE u (s.F u) + s.alloc (s.output u)) x := by
  rw [h.tint.Cward, h.D_eq]

end Scene.Desk

/-! ## Overlap contract -/

open SmoothBranching.World

/-- Compatibility as a covector across the overlap. -/
def HemOne (a b : Ground X) : Prop :=
  ∀ z ∈ overlap, b.uncurry z = (jacmat switchF z)ᵀ *ᵥ a.uncurry (switchF z)

/-- Covariance of constraint, constraint variation,
correction, and stress-normalized residual. -/
structure LapLaws (i e : Setup) (ξ : Slots ℝ) (u v : Ground G) : Prop where
  lap_C : HemOne (i.shrink.C u) ((e.expand ξ).C v)
  lap_dC {du dv : Ground G}
      (hdu : ∀ z ∈ westOverlap, ContDiffAt ℝ 3 du.uncurry z)
      (hdv : ∀ z ∈ overlap, ContDiffAt ℝ 3 dv.uncurry z)
      (hd : DCuff u v du dv) :
    HemOne (i.shrink.dC u du) ((e.expand ξ).dC v dv)
  lap_B {a b : Ground X}
      (ha : ∀ z ∈ westOverlap, ContDiffAt ℝ 2 a.uncurry z)
      (hb : ∀ z ∈ overlap, ContDiffAt ℝ 2 b.uncurry z)
      (hb' : HemOne a b) :
    Seamless (i.shrink.B u a) ((e.expand ξ).B v b)
  lap_F : Seamless (NE u (i.shrink.F u)) (NE v ((e.expand ξ).F v))

/-- Transfer of the local equations. -/
structure LapEffect (i e : Setup) (u : Ground G) : Prop where
  lap_local (t x) (hx : radF x ∈ Icc 0.123 0.133) :
    Reduced.form.resid ((e.expand 0).envBase t x, (across u).j2 t x) = 0
  lap_dlocal {du : Ground G}
      (hdu : ∀ z ∈ westOverlap, ContDiffAt ℝ 3 du.uncurry z)
      (hd : ∀ t x, rad x ∈ Icc 0.123 0.133 →
        (Reduced.form.lin (i.shrink.envBase t x, u.j2 t x)).resid (du.j2 t x) = 0)
      (t x) (hx : radF x ∈ Icc 0.123 0.133) :
    (Reduced.form.lin ((e.expand 0).envBase t x, (across u).j2 t x)).resid
      ((dAcross u du).j2 t x) = 0

class LapAPI : Prop where
  laps {i e k P} (hc : Cipher i e k P) (hk : 4 ≤ k)
      (ξ) {u v : Ground G} (hl : Cuff u v)
      (hu : ∀ z ∈ westOverlap, ContDiffAt ℝ 3 u.uncurry z)
      (hv : ∀ z ∈ overlap, ContDiffAt ℝ 3 v.uncurry z)
      (hgu : ∀ z ∈ westOverlap, Reduced.Good (u.uncurry z))
      (hgv : ∀ z ∈ overlap, Reduced.Good (v.uncurry z)) :
    LapLaws i e ξ u v

  pass_local {i e} (hc : Compatible i e)
      (hi : ∀ z ∈ westOverlap, ContDiffAt ℝ 2 i.localS.uncurry z)
      {u : Ground G}
      (hu : ∀ z ∈ westOverlap, ContDiffAt ℝ 3 u.uncurry z)
      (hg : ∀ z ∈ westOverlap, Reduced.Good (u.uncurry z))
      (ht : Tunnel u)
      (hf : ∀ t x, rad x ∈ Icc 0.123 0.133 →
        Reduced.form.resid (i.shrink.envBase t x, u.j2 t x) = 0) :
    LapEffect i e u

namespace Cipher

export LapAPI (laps)
end Cipher

namespace Compatible

export LapAPI (pass_local)
end Compatible

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
