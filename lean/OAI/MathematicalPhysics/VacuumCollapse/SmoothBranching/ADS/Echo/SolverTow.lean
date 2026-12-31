module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverDrift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.TractorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.GaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Covariance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Inhomogeneous divergence constraint

For the Bianchi condition at empty space, we solve even with an
inhomogeneous right hand side. This lets us correct source data to
compatibility.

First we achieve the desired trace on the wall, after which the right
hand side is a multiple of z. Then use an ordinary primitive via the
tractor construction. The whole method acts pointwise in the phase.

The same method makes the secular source we will need. We also
introduce here some bookkeeping for secular fields, and utilities for
switching between the density and covariant formulations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open Matrix Hyp

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R] {F : Family X} {p : ℝ}

/-! ## Ambient coefficients -/

namespace Family
namespace Bulk

variable {m n r : Type} [Fintype m] [Fintype n] [Fintype r]

theorem row {u : X → TField (Matrix m n K)}
    (h : F.Bulk p u) (i) : F.Bulk p (fun a θ x => u a θ x i) :=
  pi (fun j => h.entry i j)

theorem col {u : X → TField (Matrix m n K)}
    (h : F.Bulk p u) (j) : F.Bulk p (fun a θ x => (u a θ x).col j) :=
  pi (fun i => h.entry i j)

theorem cons {n : ℕ} {u : X → TField K} {v : X → TField (Fin n → K)}
    (h : F.Bulk p u) (j : F.Bulk p v) :
    F.Bulk p (fun a θ x => Fin.cons (α := fun _ => K) (u a θ x) (v a θ x)) := by
  refine pi fun i => ?_
  cases i using Fin.cases
  · exact h
  · simp only [Fin.cons_succ]; exact j.apply _

theorem snoc {n : ℕ} {u : X → TField (Fin n → K)} {v : X → TField K}
    (h : F.Bulk p u) (j : F.Bulk p v) :
    F.Bulk p (fun a θ x => Fin.snoc (α := fun _ => K) (u a θ x) (v a θ x)) := by
  refine pi fun i => ?_
  cases i using Fin.lastCases
  · simp only [Fin.snoc_last]; exact j
  · simp only [Fin.snoc_castSucc]; exact h.apply _

variable [PhasePaletteTheory]

theorem ldot {u v : X → TField (n → K)}
    (h : F.Bulk 0 u) (j : F.Bulk p v) (d : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x ⬝ᵥ v a θ x) :=
  sum fun i _ => (h.apply i).lmul (j.apply i) d

theorem lmat {u : X → TField (Matrix m n K)} {v : X → TField (Matrix n r K)}
    (h : F.Bulk 0 u) (j : F.Bulk p v) (d : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x * v a θ x) :=
  matrix fun i k => (h.row i).ldot (j.col k) d

theorem louter {u : X → TField (m → K)} {v : X → TField (n → K)}
    (h : F.Bulk 0 u) (j : F.Bulk p v) (d : F.Valid) :
    F.Bulk p (fun a θ x => vecMulVec (u a θ x) (v a θ x)) :=
  matrix fun i k => (h.apply i).lmul (j.apply k) d

theorem rdot {u v : X → TField (n → K)}
    (h : F.Bulk p u) (j : F.Bulk 0 v) (d : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x ⬝ᵥ v a θ x) :=
  sum fun i _ => (h.apply i).rmul (j.apply i) d

theorem rmat {u : X → TField (Matrix m n K)} {v : X → TField (Matrix n r K)}
    (h : F.Bulk p u) (j : F.Bulk 0 v) (d : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x * v a θ x) :=
  matrix fun i k => (h.row i).rdot (j.col k) d

theorem router {u : X → TField (m → K)} {v : X → TField (n → K)}
    (h : F.Bulk p u) (j : F.Bulk 0 v) (d : F.Valid) :
    F.Bulk p (fun a θ x => vecMulVec (u a θ x) (v a θ x)) :=
  matrix fun i k => (h.apply i).rmul (j.apply k) d

theorem rmv {u : X → TField (Matrix m n K)} {v : X → TField (n → K)}
    (h : F.Bulk p u) (j : F.Bulk 0 v) (d : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x *ᵥ v a θ x) :=
  pi fun i => (h.row i).rdot j d

theorem diagonal [DecidableEq n] {u : X → TField (n → K)} (h : F.Bulk p u) :
    F.Bulk p (fun a θ x => Matrix.diagonal (u a θ x)) := by
  refine matrix fun i j => ?_
  simp only [diagonal_apply]
  split
  · exact h.apply i
  · exact zero

theorem scale {u : X → TField K} (h : F.Bulk p u)
    (d : F.Valid) {c : K} (hc : Price 0 (c⁻¹)) :
    F.Bulk p (fun a θ x => u a θ x / c) := by
  simp only [div_eq_mul_inv]; exact h.rmul (const d hc) d

end Bulk

omit [Request] [Design] [Block] [Loom] in
theorem small_ratio [Zoom] {b : K} (h : 1 ≤ b) : Price 0 (b⁻¹) :=
  Price.one.of_le (inv_nonneg_of_nonneg (zero_le_one.trans h)) (inv_le_one_of_one_le₀ h)

namespace Valid
variable (d : F.Valid)
include d

section
variable [PhasePaletteTheory]

theorem halves : F.Bulk 0 (fun _ _ _ => (2 : K)⁻¹) :=
  Bulk.const d (small_ratio (by norm_num))

theorem eta : F.Bulk 0 (fun _ _ _ => (Hyp.eta : M5 K)) :=
  ((Bulk.one d).neg.cons ((Bulk.one d).neg.cons
    (Bulk.pi fun _ => Bulk.one d))).diagonal

theorem eta6 : F.Bulk 0 (fun _ _ _ => (η6 : M6 K)) :=
  (((Bulk.one d).neg.cons ((Bulk.one d).neg.cons
    (Bulk.pi fun _ => Bulk.one d))).snoc (Bulk.one d)).diagonal

end

variable [PaletteTheory]

theorem tail : F.Bulk 0 (fun _ _ x => Collar.tail x) := Fixture.spatial.bulk d

theorem cos [ElemTheory] : F.Bulk 0 (fun _ _ x => K.cos (x 0)) := by
  refine d.unit_scale ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ j hj => ?_⟩
    (regularZ_cos.comp (RegularZ.id'.apply _) (fun _ _ => trivial) ?_)
    (fun _ _ => Price.cos _)
  · rw [mul_comm _ j]; exact K.cos_add_int_mul_two_pi _ hj
  · intro x _ y h
    obtain ⟨_, l, h⟩ := h
    exact ⟨_, l, h _⟩

theorem sin [ElemTheory] : F.Bulk 0 (fun _ _ x => K.sin (x 0)) := by
  refine d.unit_scale ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ j hj => ?_⟩
    (regularZ_sin.comp (RegularZ.id'.apply _) (fun _ _ => trivial) ?_)
    (fun _ _ => Price.sin _)
  · rw [mul_comm _ j]; exact K.sin_add_int_mul_two_pi _ hj
  · intro x _ y h
    obtain ⟨_, l, h⟩ := h
    exact ⟨_, l, h _⟩

variable [KmanTheory]

theorem z : F.Bulk 0 (fun _ _ => kZ) := Fixture.depth.bulk d

theorem base : F.Bulk 0 (fun _ _ => FG.base K) := Fixture.back.bulk d

variable [PhasePaletteTheory]

theorem base_inv : F.Bulk 0 (fun _ _ x => (FG.base K x)⁻¹) :=
  ((Fixture.back.bulk d).volume d zero_lt_one (by
    intro _ _ _ _ _; rw [sub_self]; exact Price.zero)).1

theorem factor : F.Bulk 0 (fun _ _ x => Collar.factor (Collar.tail x)) := by
  change F.Bulk 0 (fun _ _ x => KSph.factor (space x))
  simpa only [kZ, sub_add_cancel] using d.z.add (Bulk.one d)

theorem v : F.Bulk 0 (fun _ _ => Hyp.v) :=
  Bulk.zero.cons ((d.factor.pow_zero_price d 2).neg.lsmul d.tail d)

omit [KmanTheory] in
theorem vsharp : F.Bulk 0 (fun _ _ => Hyp.vsharp) :=
  Bulk.zero.cons d.tail.neg

variable [ElemTheory]

theorem n : F.Bulk 0 (fun _ _ => Hyp.n) :=
  d.cos.cons (d.sin.cons (d.factor.lsmul d.tail d))

theorem dn : F.Bulk 0 (fun _ _ => Hyp.dn) := by
  refine Bulk.matrix fun a i => ?_
  let e : KV 4 := Pi.single i 1
  have p : Price 0 e := by
    intro j
    simp only [e, Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  exact ((d.sin.neg.rmul (Bulk.const d (p 0)) d).cons <|
    (d.cos.rmul (Bulk.const d (p 0)) d).cons <|
    (d.factor.lsmul (Bulk.const d (show Price 0 (Collar.tail e) from
      fun _ => p _)) d).add ((d.v.apply i).lsmul d.tail d)).apply a

end Valid

/-! ## Tractor recovery -/

open Tractor

variable [PaletteTheory] [PhasePaletteTheory] [KmanTheory] [ElemTheory]

namespace Valid
variable (d : F.Valid)
include d

theorem cone : F.Bulk 0 (fun _ _ => Tractor.n K) :=
  d.n.snoc d.z

omit [KmanTheory] in
theorem dual : F.Bulk 0 (fun _ _ => Tractor.m K) :=
  (d.cos.neg.cons (d.sin.neg.cons Bulk.zero)).snoc Bulk.zero

set_option backward.isDefEq.respectTransparency.types false in
theorem e (i) : F.Bulk 0 (fun _ _ x => Tractor.e K x i) := by
  refine Bulk.pi fun a => ?_
  simp only [Tractor.e, Function.comp_apply, col_apply, Algebra.algebraMap_self, e6, of_apply,
    Hyp.last, RingHom.id_apply]
  cases a using Fin.lastCases
  · simp only [Fin.snoc_last]; exact d.v.apply _
  · simp only [Fin.snoc_castSucc]; exact d.dn.entry _ _

theorem r (i) : F.Bulk 0 (fun _ _ x => Tractor.r K x i) :=
  Bulk.sum fun _ _ => (d.base_inv.entry _ _).lsmul (d.e _) d

end Valid

namespace Bulk

omit [PaletteTheory] [KmanTheory] [ElemTheory] in
theorem wedge {u v : X → TField (V6 K)} (h : F.Bulk 0 u) (j : F.Bulk 0 v) (d : F.Valid) :
    F.Bulk 0 (fun a θ x => Tractor.wedge (u a θ x) (v a θ x)) :=
  let hu := d.eta6.mulVec h d
  let hv := d.eta6.mulVec j d
  (hu.louter hv d).sub (hv.louter hu d)

theorem tractorSource {v : X → TField (KV 4)} (h : F.Bulk p v) (d : F.Valid) :
    F.Bulk p (fun a θ x => Tractor.source x (v a θ x)) :=
  sum fun i _ => (h.apply i).rsmul (d.cone.wedge (d.e i) d) d

variable {u : X → TField (Current K)}

theorem first (h : F.Bulk p u) (d : F.Valid) (i j) :
    F.Bulk p (fun a θ x => Tractor.first x (u a θ x) i j) := by
  have b i j := d.cone.ldot ((h.apply i).rmv (d.r j) d) d
  have y i j : F.Bulk p (fun a θ x => Tractor.u x (u a θ x) i j) :=
    ((b i j).sub ((d.base_inv.entry i j).lmul ((sum fun i _ => sum fun j _ =>
      (d.base.entry i j).lmul (b i j) d).scale d (small_ratio (by norm_num))) d)).scale d
        (small_ratio (by norm_num))
  have f i j := sum (s := Finset.univ) fun k _ =>
    (y i k).rsmul ((d.r j).wedge (d.e k) d) d
  exact (f i j).sub (f j i)

theorem second (h : F.Bulk p u) (d : F.Valid) (i j) :
    F.Bulk p (fun a θ x => Tractor.second x (u a θ x) i j) := by
  have y i j k := (d.r j).ldot ((h.apply i).rmv (d.r k) d) d
  exact sum fun k _ => ((((y k i j).sub (y i j k)).sub (y j k i)).scale d
    (small_ratio (by norm_num))).rsmul (d.cone.wedge (d.e k) d) d

omit [KmanTheory] [ElemTheory] in
theorem stage (h : F.Bulk p u) (d : F.Valid) {Q}
    (j : ∀ i k, F.Bulk p (fun a θ x => Q x (u a θ x) i k)) :
    F.Bulk (p - 2 * F.k) (fun a θ => Tractor.stage Q (u a θ)) := by
  refine pi fun i => ((h.apply i).mono (by linarith only [echo_cost d.lower])).add ?_
  exact sum fun k _ => matrix fun r s => ((j i k).entry r s).kDderiv d k

theorem recover (h : F.Bulk p u) (d : F.Valid) :
    F.Bulk (p - 4 * F.k) (fun a θ => Tractor.recover (u a θ)) := by
  have s : F.Bulk p (fun a θ x => sk (u a θ x)) :=
    pi fun i => d.halves.lsmul ((h.apply i).sub (h.apply i).transp) d
  have r := s.stage d (Q := Tractor.first) (s.first d)
  have t := r.stage d (Q := Tractor.second) (r.second d)
  rw [show p - 4 * F.k = p - 2 * F.k - 2 * F.k by ring]
  exact matrix fun i j => d.dual.ldot ((t.apply i).rmv (d.r j) d) d

end Bulk
end Family

open Cal Filter

section

omit [Request] [Design] [Block] [Loom]
variable [Zoom] [KmanTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Continuation from the closed tube, even locally. -/
theorem tube_eq {u j : KV 4 → A} {x} (hx : x ∈ kTube)
    (h : HolAt u x) (i : HolAt j x) (e : ∀ᶠ y in hood x, y ∈ kTube → u y = j y) :
    u =ᶠ[hood x] j := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,i⟩ := i
  obtain ⟨r,e⟩ := e
  exact ⟨_, ((throughSet_tube (le_max_left 0 (max (max p q) r))).through x hx).unique
    (h.mono (disc_anti (by simp))) (i.mono (disc_anti (by simp)))
    (fun _ hy => e (disc_anti (by simp) hy.1) hy.2)⟩

end

theorem Family.Bulk.hol {A T : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    {u : X → TField A} (h : F.Bulk p u) {a x} (ha : a ∈ F.dom) (θ) (hx : x ∈ kTube) :
    HolAt (u a θ) x :=
  hol_of_smoothT (h.bulk a ha).smoothT θ hx

/-! ## Towing

We first solve the case of a multiple of z.
-/

abbrev Diverge := WAction.divB kZ kBg

theorem co_plain (x) : co 0 x = 1 := by
  change Collar.tilt 0 0 (space x) = 1
  have h : Collar.spin 0 (space x) = 0 := by funext; simp [Collar.spin]
  rw [Collar.tilt, h, neg_zero, add_zero]
  exact Collar.border_one

theorem bg_plain (θ) : bgT 0 θ = kBg := by
  funext x
  change (co 0 x)ᵀ * kBg x * co 0 x = _
  rw [co_plain, transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem divB_plain (f : LabTen) (θ) : divB 0 (bgT 0) f θ = Diverge (f θ) := by
  simp [divB, stamped₂, bg_plain, Diverge]

theorem Family.Bulk.diverge [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]
    {u : X → LabTen} (h : F.Bulk p u) (d : F.Valid) :
    F.Bulk (p - 2 * F.k) (fun a θ => Diverge (u a θ)) := by
  simp only [← divB_plain]
  exact h.divB d Item.zero (by simp only [bg_plain, sub_self]; exact Bulk.zero) zero_lt_one

namespace Tow

open Tractor

def spool [GaugeTheory] (s : Strip) (v : KV 4 → KV 4) (x : KV 4) : Current K :=
  fun i => of fun j k => gauge₄ s (fun y => Tractor.source y (v y) j k) x i

def reel [GaugeTheory] (s : Strip) (v : KV 4 → KV 4) : FG.Disk K K :=
  recover (spool s v)

/-- Divergence and symmetry conditions. -/
def Yanks (v : KV 4 → KV 4) (A : FG.Disk K K) : Prop :=
  ∀ x ∈ kTube, (A x).IsSymm ∧ Diverge A x = v x

theorem reel_works [PaletteTheory] [PhasePaletteTheory] [KmanTheory] [ElemTheory]
    [GaugeTheory] [ZoomTheory] [Hyp.ZoomAPI] [TractorTheory]
    {v : X → TField (KV 4)} (d : F.Valid) (h : F.Bulk p v) :
    F.Bulk (p - 1004 * F.k) (fun a θ => reel (F.strip a) (v a θ)) ∧
    ∀ a ∈ F.dom, ∀ θ, Yanks (fun x => kZ x • v a θ x) (reel (F.strip a) (v a θ)) := by
  have b := h.tractorSource d
  have e j k := gauge₄_works d (b.entry j k)
  have hb : F.Bulk (p - 1000 * F.k) (fun a θ => spool (F.strip a) (v a θ)) :=
    .pi fun i => .matrix fun j k => (e j k).1.apply i
  constructor
  · rw [show p - 1004 * F.k = p - 1000 * F.k - 4 * F.k by ring]
    exact hb.recover d
  intro a ha θ x hx
  exact TractorTheory.works (v a θ) (spool (F.strip a) (v a θ)) x
    (fun i => niceM_zoom.mpr ((hb.apply i).hol ha θ hx))
    (tube_eq hx
      (niceM_zoom.mp (fun j k => by
        simp only [divergence, Matrix.sum_apply, of_apply]
        exact nice_sum fun l => (nice_zoom.mpr (((hb.apply l).entry j k).hol ha θ hx)).diff l))
      (b.hol ha θ hx)
      (Eventually.of_forall fun y hy => by
        ext j k
        rw [divergence, Matrix.sum_apply]
        exact (e j k).2 a ha θ y hy))

open Collar

section
omit [Loom]
variable [ZoomTheory] [Hyp.ZoomAPI] [Hyp.API]

/-- Admissible target vector (at the wall). -/
def Allowed (u : KV 4 → KV 4) : Prop :=
  ∀ x, kZ x = 0 → (vsharp x ⬝ᵥ u x) • vsharp x = u x

theorem at_wall {x} (hx : kZ x = 0) (f : FG.Disk K K) :
    Diverge f x = Ext.EE.pair (kBg x) (f x) • vsharp x := by
  have e : WAction.dz K kZ x = Hyp.v x := funext fun i => Hyp.D_z _ _
  have up : (kBg x)⁻¹ *ᵥ Hyp.v x = vsharp x := Hyp.v_sharp _
  rw [Diverge, WAction.divB, hx, zero_smul, zero_add, e, up]

theorem allowed (f : FG.Disk K K) : Allowed (Diverge f) := by
  intro x hx
  have unit : vsharp x ⬝ᵥ vsharp x = 1 := by
    rw [vsharp, dot_put]
    simpa using FG.z_eq_zero.mp hx
  rw [at_wall hx, dotProduct_smul, unit, smul_eq_mul, mul_one]

def trace (u : KV 4 → KV 4) (x : KV 4) : M4 K :=
  Matrix.single 0 0 (-(vsharp x ⬝ᵥ u x))

theorem top {u} (h : Allowed u) {x} (hx : kZ x = 0) :
    Diverge (trace u) x = u x := by
  rw [at_wall hx]
  simp [trace, Ext.EE.pair, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, kBg]
  exact h x hx

end

def retry (u : KV 4 → KV 4) : KV 4 → KV 4 :=
  FG.stripV 1 (fun x => u x - Diverge (trace u) x)

def tow [GaugeTheory] (s : Strip) (u : KV 4 → KV 4) : FG.Disk K K :=
  trace u + reel s (retry u)

variable [ZoomTheory] [Hyp.ZoomAPI] [Hyp.API]

omit [Loom] in
theorem retry_eq {u} (h : Allowed u) (x) :
    Diverge (trace u) x + kZ x • retry u x = u x := by
  by_cases hz : Collar.z x = 0
  · rw [top h hz, show kZ x = 0 from hz, zero_smul, add_zero]
  rw [retry, FG.stripV_of_ne hz, pow_one]
  change _ + z x • (z x)⁻¹ • _ = _
  rw [smul_inv_smul₀ hz, add_sub_cancel]

open Family

variable [PaletteTheory] [PhasePaletteTheory] [KmanTheory] [ElemTheory] [ArcTheory]
    [GaugeTheory] [TractorTheory]

theorem works {u : X → TField (KV 4)} (d : F.Valid) (h : F.Bulk p u)
    (j : ∀ a ∈ F.dom, ∀ θ, Allowed (u a θ)) :
    F.Bulk (p - 1008 * F.k) (fun a θ => tow (F.strip a) (u a θ)) ∧
    ∀ a ∈ F.dom, ∀ θ, Yanks (u a θ) (tow (F.strip a) (u a θ)) := by
  have t : F.Bulk p (fun a θ => trace (u a θ)) := by
    refine Bulk.matrix fun i k => ?_
    simp only [trace, single_apply]
    split
    · exact (d.vsharp.ldot h d).neg
    · exact Bulk.zero
  have m := echo_cost d.lower
  have r : F.Bulk (p - 2 * F.k - 2*(1:ℕ) * F.k) (fun a θ => retry (u a θ)) := by
    have b := (h.mono (by linarith only [m])).sub (t.diverge d)
    refine Bulk.pi fun i => (b.apply i).strip d ?_
    intro a ha θ l w n hn
    rw [show n = 0 by omega, FG.rayCoef_zero, top (j a ha θ) (FG.z_put w.2), sub_self]
    rfl
  obtain ⟨q, e⟩ := reel_works d r
  push_cast at q
  refine ⟨(t.mono (by linarith only [m])).add (q.mono (by linarith only)), ?_⟩
  intro a ha θ x hx
  obtain ⟨s,y⟩ := e a ha θ x hx
  have s' : (trace (u a θ) x).IsSymm := by simp [Matrix.IsSymm, trace]
  refine ⟨s'.add s, (divB_add (niceM_zoom.mpr (t.hol ha θ hx))
    (niceM_zoom.mpr (q.hol ha θ hx))).trans ?_⟩
  exact (congrArg (_ + ·) y).trans (retry_eq (j a ha θ) x)

end Tow

/-!
The same construction lets us make a compatible secular source lifting
a periodic one. We set up bookkeeping for these fields: intercept plus
time times slope, with both pieces periodic.
-/

/-! ## Secular fields -/

def intercept {A : Type} [Sub A] [SMul K A] (u v : KV 4 → A) (x) :=
  u x - x 0 • v x

def growth {A : Type} [Add A] [SMul K A] (w v : KV 4 → A) (x) :=
  w x + x 0 • v x

namespace Family

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- `u` is secular with slope `v`. -/
structure Secular (F : Family X) (p : ℝ) (u v : X → TField A) : Prop where
  slope : F.Bulk p v
  start : F.Bulk p (fun a θ => intercept (u a θ) (v a θ))

variable {u v g h : X → TField A} {s t : X → TField B}

theorem Bulk.growth (i : F.Bulk p u) (j : F.Bulk p v) :
    F.Secular p (fun a θ => Echo.growth (u a θ) (v a θ)) v :=
  ⟨j, by unfold intercept Echo.growth; simpa only [add_sub_cancel_right]⟩

namespace Secular

theorem mono (i : F.Secular p u v) {q} (m : q ≤ p) : F.Secular q u v :=
  ⟨i.slope.mono m, i.start.mono m⟩

theorem pair (i : F.Secular p u v) (j : F.Secular p s t) :
    F.Secular p (fun a θ x => (u a θ x, s a θ x)) (fun a θ x => (v a θ x, t a θ x)) :=
  ⟨i.slope.pair j.slope, i.start.pair j.start⟩

theorem fst {u v : X → TField (A × B)} (i : F.Secular p u v) :
    F.Secular p (fun a θ x => (u a θ x).1) (fun a θ x => (v a θ x).1) :=
  ⟨i.slope.fst, i.start.fst⟩

theorem snd {u v : X → TField (A × B)} (i : F.Secular p u v) :
    F.Secular p (fun a θ x => (u a θ x).2) (fun a θ x => (v a θ x).2) :=
  ⟨i.slope.snd, i.start.snd⟩

variable {m n : Type} [Finite m] [Finite n]

theorem apply {u v : X → TField (m → A)} (h : F.Secular p u v) (i) :
    F.Secular p (fun a θ x => u a θ x i) (fun a θ x => v a θ x i) :=
  ⟨h.slope.apply i, h.start.apply i⟩

theorem pi {u v : X → TField (m → A)}
    (h : ∀ i, F.Secular p (fun a θ x => u a θ x i) (fun a θ x => v a θ x i)) :
    F.Secular p u v :=
  ⟨.pi (fun i => (h i).slope), .pi (fun i => (h i).start)⟩

theorem entry {u v : X → TField (Matrix m n A)} (h : F.Secular p u v) (i j) :
    F.Secular p (fun a θ x => u a θ x i j) (fun a θ x => v a θ x i j) :=
  ⟨h.slope.entry i j, h.start.entry i j⟩

theorem matrix {u v : X → TField (Matrix m n A)}
    (h : ∀ i j, F.Secular p (fun a θ x => u a θ x i j) (fun a θ x => v a θ x i j)) :
    F.Secular p u v :=
  ⟨.matrix (fun i j => (h i j).slope), .matrix (fun i j => (h i j).start)⟩

theorem transp {u v : X → TField (Matrix m n A)} (h : F.Secular p u v) :
    F.Secular p (fun a θ x => (u a θ x)ᵀ) (fun a θ x => (v a θ x)ᵀ) :=
  matrix fun i j => h.entry j i

section
variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
include T

theorem regularZ (i : F.Secular p u v) {a} (ha : a ∈ F.dom) :
    RegularZ (2 * F.k) (Function.uncurry (u a)) (Set.univ ×ˢ kTube) := by
  simpa only [Function.uncurry, intercept, sub_add_cancel] using!
    (i.start.bulk a ha).regularZ.add
      ((RegularZ.id'.snd.apply 0).smul (i.slope.bulk a ha).regularZ)

theorem fixed (i : F.Secular p u v) {a} (ha : a ∈ F.dom) (θ) :
    RegularZ (2 * F.k) (u a θ) kTube := by
  refine (i.regularZ ha).comp ((RegularZ.const θ).pair RegularZ.id')
    (fun _ h => ⟨trivial, h⟩) (fun x _ y h => ?_)
  rw [kBall_prod]; exact ⟨mem_kBall, h⟩

theorem hol (i : F.Secular p u v) {a x} (ha : a ∈ F.dom) (θ) (hx : x ∈ kTube) :
    HolAt (u a θ) x := ⟨_, (i.fixed ha θ).hol x hx⟩

end

theorem turn (i : F.Secular p u v) {a x} (ha : a ∈ F.dom) (θ) (hx : x ∈ kTube)
    {k} (hk : IntK k) :
    u a θ (ktx (x 0 + 2 * K.pi * k) (space x)) = u a θ x + (2 * K.pi*k) • v a θ x := by
  have e : ktx (x 0) (space x) = x := Collar.put_tail _
  have b := (i.start.bulk a ha).perT.time θ (x 0) (space x) (by rwa [e]) k hk
  have m := (i.slope.bulk a ha).perT.time θ (x 0) (space x) (by rwa [e]) k hk
  unfold intercept at b
  rw [m, e] at b
  rw [sub_eq_iff_eq_add.mp b, show ktx (_ + 2 * K.pi * k) (space x) 0 =
    x 0 + 2 * K.pi*k from rfl, add_smul, ← add_assoc, sub_add_cancel]

theorem step (i : F.Secular p u v) {a x} (ha : a ∈ F.dom) (θ) (hx : x ∈ kTube) :
    u a θ (ktx (x 0 + 2 * K.pi) (space x)) = u a θ x + (2 * K.pi) • v a θ x := by
  simpa only [mul_one] using i.turn ha θ hx IntK.one

variable [PhasePaletteTheory]

theorem zero : F.Secular p (fun _ _ _ => (0 : A)) (fun _ _ _ => 0) :=
  ⟨.zero, by unfold intercept; simp only [smul_zero, sub_zero]; exact Bulk.zero⟩

theorem neg (i : F.Secular p u v) :
    F.Secular p (fun a θ x => -u a θ x) (fun a θ x => -v a θ x) := by
  refine ⟨i.slope.neg, ?_⟩
  unfold intercept
  simp only [smul_neg, show ∀ a b : A, -a - -b = -(a - b) from fun _ _ => by abel]
  exact i.start.neg

theorem add (i : F.Secular p u v) (j : F.Secular p g h) :
    F.Secular p (fun a θ x => u a θ x + g a θ x) (fun a θ x => v a θ x + h a θ x) := by
  refine ⟨i.slope.add j.slope, ?_⟩
  unfold intercept
  simp only [smul_add, add_sub_add_comm]
  exact i.start.add j.start

theorem sub (i : F.Secular p u v) (j : F.Secular p g h) :
    F.Secular p (fun a θ x => u a θ x - g a θ x) (fun a θ x => v a θ x - h a θ x) := by
  simp only [sub_eq_add_neg]
  exact i.add j.neg

theorem sum {ι : Type*} {s : Finset ι} {u v : ι → X → TField A}
    (h : ∀ i ∈ s, F.Secular p (u i) (v i)) :
    F.Secular p (fun a θ x => ∑ i ∈ s, u i a θ x) (fun a θ x => ∑ i ∈ s, v i a θ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun _ hx => h _ (Finset.mem_insert_of_mem hx)))

omit [PhasePaletteTheory] in
theorem fixed_slope (i : F.Secular p u v) {a} (ha : a ∈ F.dom) (θ x) (hx : x ∈ kTube)
    (he : ∀ y ∈ kTube, u a θ y = 0) : v a θ x = 0 := by
  have b := i.step ha θ hx
  rw [he _ hx, zero_add, he] at b
  · exact (smul_eq_zero.mp b.symm).resolve_left (mul_ne_zero (by norm_num) K.pi_pos.ne')
  · rw [kTube_iff] at hx ⊢
    change 0 ≤ Collar.factor (Collar.tail (Collar.put _ _)) - 1
    rw [Collar.tail_put]; exact hx

theorem D [PaletteTheory] [ArcTheory]
    {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    (i : F.Secular p u v) (d : F.Valid) (j) :
    F.Secular (p - 2 * F.k) (fun a θ => kDderiv j (u a θ)) (fun a θ => kDderiv j (v a θ)) := by
  let c := (Pi.single j 1 : KV 4) 0
  have hc : Price 0 c := by
    simp only [c, Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  refine ⟨i.slope.kDderiv d j,
    ((i.start.kDderiv d j).add ((i.slope.const_smul hc).mono (by
      linarith only [echo_cost d.lower]))).congr d ?_⟩
  intro a ha θ x hx
  have hu : HolAt (u a θ) x := ⟨_, (i.fixed ha θ).thick.hol x hx⟩
  have hv : HolAt (v a θ) x := by
    have r := (i.slope.bulk a ha).regularZ.comp ((RegularZ.const θ).pair
      (RegularZ.id' (s := kTube))) (fun _ h => ⟨trivial,h⟩)
      (fun _ _ _ h => by rw [kBall_prod]; exact ⟨mem_kBall,h⟩)
    exact ⟨_, r.thick.hol x hx⟩
  have e : HolAt (fun y : KV 4 => y 0) x := HolAt.id.apply 0
  unfold intercept kDderiv
  rw [hu.difZ_sub (e.smul hv), e.difZ_smul hv]
  rw [HolAt.id.difZ_apply 0, difZ_id]
  dsimp only [c]; abel

end Secular

variable [PhasePaletteTheory]

theorem Bulk.stationary (i : F.Bulk p u) : F.Secular p u (fun _ _ _ => 0) :=
  ⟨.zero, by unfold intercept; simpa only [smul_zero, sub_zero]⟩

variable {E : Type} [Ring E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {e f : X → TField E}

section

variable [Module E A] [IsScalarTower K E A] [SMulCommClass K E A] [PriceSMul E A]

theorem Bulk.ls (i : F.Bulk 0 e) (j : F.Secular p u v) (d : F.Valid) :
    F.Secular p (fun a θ x => e a θ x • u a θ x) (fun a θ x => e a θ x • v a θ x) := by
  rw [← zero_add p]
  refine ⟨i.smul' j.slope d, ?_⟩
  unfold intercept
  simp only [smul_comm _ (e ..), ← smul_sub]
  exact i.smul' j.start d

theorem Secular.rs (i : F.Secular p e f) (j : F.Bulk 0 u) (d : F.Valid) :
    F.Secular p (fun a θ x => e a θ x • u a θ x) (fun a θ x => f a θ x • u a θ x) := by
  rw [← add_zero p]
  refine ⟨i.slope.smul' j d, ?_⟩
  unfold intercept
  simp only [← smul_assoc, ← sub_smul]
  exact i.start.smul' j d

end

variable [IsScalarTower K E E] [SMulCommClass K E E] [PriceMul E]
    {b : X → TField E}

theorem Bulk.lm (j : F.Bulk 0 b) (i : F.Secular p e f) (d : F.Valid) :
    F.Secular p (fun a θ x => b a θ x * e a θ x) (fun a θ x => b a θ x * f a θ x) :=
  j.ls i d

theorem Secular.rm (i : F.Secular p e f) (j : F.Bulk 0 b) (d : F.Valid) :
    F.Secular p (fun a θ x => e a θ x * b a θ x) (fun a θ x => f a θ x * b a θ x) :=
  i.rs j d

end Family

/-- Compatible tensor density at empty space. -/
def Licensed (f : FG.Disk K K) : Prop :=
  ∀ x ∈ kTube, (f x).IsSymm ∧ Diverge f x = 0

namespace Tow

/-- A compatible secular source with prescribed slope. -/
def unwinding [GaugeTheory] (s : Strip) (f : FG.Disk K K) : FG.Disk K K :=
  growth (reel s (fun x => -(f x 0))) f

theorem unwinding_works [PaletteTheory] [PhasePaletteTheory] [KmanTheory] [ElemTheory]
    [GaugeTheory] [ZoomTheory] [Hyp.ZoomAPI] [TractorTheory]
    {f : X → LabTen} (d : F.Valid) (h : F.Bulk p f)
    (j : ∀ a ∈ F.dom, ∀ θ, Licensed (f a θ)) :
    F.Secular (p - 1004 * F.k) (fun a θ => unwinding (F.strip a) (f a θ)) f ∧
    ∀ a ∈ F.dom, ∀ θ, Licensed (unwinding (F.strip a) (f a θ)) := by
  obtain ⟨b,e⟩ := reel_works d (h.row 0).neg
  refine ⟨b.growth (h.mono (by linarith only [echo_cost d.lower])), ?_⟩
  intro a ha θ x hx
  obtain ⟨s,q⟩ := j a ha θ x hx
  obtain ⟨r,k⟩ := e a ha θ x hx
  have n := niceM_zoom.mpr (h.hol ha θ hx)
  refine ⟨r.add (s.smul _), (divB_add (niceM_zoom.mpr (b.hol ha θ hx))
    (n.smul (nice_proj 0))).trans ?_⟩
  unfold Diverge at k q
  rw [k, divB_smul (nice_proj _) n, q]
  funext i
  simp [D_proj, vecMul, dotProduct]

end Tow

/-! ## Switching from tensor density to covariant tensor

For the Cartan construction we lower the source (taking care of the
volume factor, and a 2). We relate the equation to the compact linearized
Einstein operator with indices down; we also relate the divergence conditions.
-/

open FG Ext

def asTensor (f : Disk K K) : Disk K K :=
  fun x => ((2 : K)⁻¹ * (baseVol K x)⁻¹) • EE.raise (kBg x) (f x)

/-- Linear operator at empty space (density version). -/
def lin : Disk K K → Disk K K :=
  WAction.dS kZ (baseVol K) kBg

theorem Family.Secular.asTensor [PaletteTheory] [PhasePaletteTheory] [KmanTheory]
    {f g : X → LabTen} (h : F.Secular p f g) (d : F.Valid) :
    F.Secular p (fun a θ => Echo.asTensor (f a θ)) (fun a θ => Echo.asTensor (g a θ)) :=
  (d.halves.rmul d.bulk_mass_inv d).ls ((d.base.lm h d).rm d.base d) d

section
omit [Loom]

theorem asTensor_zero : asTensor 0 = 0 := by
  funext x
  rw [asTensor, Pi.zero_apply, EE.raise_zero, smul_zero]

variable [ZoomTheory] [Collar.Theory] {f h : Disk K K} {x : KV 4}

theorem metric_bg (x) : EE.Spot.IsMetricAt kBg x := FG.metric_base (E := K)

theorem asTensor_back (f) (x) :
    (2 * baseVol K x) • EE.raise (kBg x)⁻¹ (asTensor f x) = f x := by
  rw [asTensor, EE.raise_smul, (metric_bg x).isMetric.raise_lower,
    ← mul_inv, smul_inv_smul₀ (mul_ne_zero (by norm_num) (baseVol_ne x))]

variable [FG.Theory] [Hyp.ZoomAPI]

omit [Collar.Theory] in
theorem N_bg (x) : WAction.N kZ kBg x = 0 :=
  FG.Theory.N_base (E := K) x

theorem lin_of_dB (s : (h x).IsSymm) :
    lin h x = (2 * baseVol K x) • EE.raise (kBg x)⁻¹ (WAction.dB kZ kBg h x) := by
  have c := WAction.convert_dT (z := kZ) (μ := baseVol K) (hd := Fintype.card_fin _)
    (hg := (metric_bg x).isMetric) (hh := s) (h0 := N_bg x)
  rw [← WAction.dT_ein _ (baseVol K), lin, WAction.dS, c, c]
  rfl

theorem lin_forcing (s : (h x).IsSymm)
    (e : WAction.dB kZ kBg h x = (kZ x) ^ 4 • asTensor f x) :
    lin h x = (kZ x) ^ 4 • f x := by
  rw [lin_of_dB s, e, EE.raise_smul, smul_comm, asTensor_back]

theorem lin_zero_iff (s : (h x).IsSymm) :
    lin h x = 0 ↔ WAction.dN kZ kBg h x = 0 := by
  rw [lin, WAction.dS, WAction.convert_dT _ _ _ (Fintype.card_fin _)
    (metric_bg x).isMetric s (N_bg x)]
  have m := WAction.sound_data kZ (baseVol K) (metric_bg x).isMetric
  nth_rw 1 [← WAction.Raw.convertOut_zero .den (WAction.data kZ (baseVol K) kBg x)]
  exact (m.injective_convertOut (Fintype.card_fin _) (fun _ => (baseVol_ne x).isUnit)).eq_iff

variable [WAction.Theory] [KmanTheory]
omit [Hyp.ZoomAPI]

theorem Licensed.asTensor (i : Licensed f) (hx : x ∈ kTube) (n : niceM f x) :
    (Echo.asTensor f x).IsSymm ∧ WAction.divC kZ kBg (Echo.asTensor f) x = 0 := by
  have g := metric_bg x
  have vol := FG.Theory.volume_base (E := K) x
  have b y hy := EE.raise_isSymm (metric_bg y).isMetric.isSymm (i y hy).1
  have s y hy : (Echo.asTensor f y).IsSymm := (b y hy).smul _
  have j : niceM (Echo.asTensor f) x :=
    ((g.nice.mul n).mul g.nice).smul
      ((nice_const _).mul (vol.nice.inv (baseVol_ne x)))
  have e := (WAction.Theory.regular (Fintype.card_fin _)
    (show nice kZ x from Collar.nice_z x) g).divB_raise vol
    ⟨j, tube_eq hx (niceM_zoom.mp j.transpose) (niceM_zoom.mp j)
      (Eventually.of_forall fun y hy => (s y hy).eq)⟩
  have w : (fun y => baseVol K y • EE.raise (kBg y)⁻¹ (Echo.asTensor f y)) =
      fun y => (2 : K)⁻¹ • f y := by
    funext y
    nth_rw 1 [← asTensor_back f y]
    rw [mul_smul, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
  rw [w, divB_const_smul _ n, show WAction.divB kZ kBg f x = 0 from (i x hx).2, smul_zero] at e
  have q := (smul_eq_zero.mp e.symm).resolve_left (baseVol_ne x)
  refine ⟨s x hx, ?_⟩
  simpa only [mulVec_mulVec, g.isMetric.mul_inv, one_mulVec, mulVec_zero] using
    congrArg ((kBg x) *ᵥ ·) q

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
