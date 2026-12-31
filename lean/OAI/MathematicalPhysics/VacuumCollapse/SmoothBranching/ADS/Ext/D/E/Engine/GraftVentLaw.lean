module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.After
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Fourier

/-!
# Certification and symmetry laws for axial solvers

Over the design and grammar API of `Engine.Graft.Vent`, for the axial
reduction of ADS. The solver is specified by a `Rig`; its readiness and
grammatical tests suffice to certify it for use (including the inflation
requirements). It respects symmetries — with grammar-sensitive symmetry
tests for the vacuum operators if desired. It gives steps with receipts
for the layering framework of `Score`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false

public section

open ZoomCalc Rotate

class VentTheory : Prop where
  /-- Certification after solving for the metric oscillation. -/
  warm [Zoom] {i : Type} [Finite i] {r : Rig i} {l A P}
    (h : r.Warm) (S : r.Room l A P) (t : Ret) :
    (r.hearth A P).Warm (r.furnace t) l

  /-- Certification for the whole solve. -/
  lit [Zoom] {i : Type} [Finite i] {r : Rig i} {l A P t}
    (h : r.Sound) (S : r.Place l A P t) :
    (r.hearth A P).Lit (r.furnace t) l

  finish_match [Zoom] {i : Type} [Finite i] {r : Rig i} {l A A' P P' t}
    {a a' φ U Y c h}
    (R : r.Warm) (S : r.Room l A P) (S' : r.Room l A' P')
    (e : r.Servo l a a' φ U Y c)
    {g g' y y'}
    (d : (r.hearth A P).Done (r.furnace t) l g y)
    (d' : (r.hearth A' P').Done (r.furnace t) l g' y')
    (mg : FieldMatch φ U (g a) (g' a'))
    (my : ProfileMatch φ U (Shift h) (y a) (y' a')) :
    (r.finish l g y).Match (r.finish l g' y') a a' φ U Y c h

  solve_match [Zoom] {i : Type} [Finite i] {r : Rig i} {l A A' P P' t}
    {a a' φ U Y c h}
    (R : r.Sound) (S : r.Place l A P t) (S' : r.Place l A' P' t)
    (e : r.Servo l a a' φ U Y c) (ops : r.OpsCheck P P' t a a' φ U h) {k k'}
    (d : (r.hearth A P).Paid (r.furnace t) l k)
    (d' : (r.hearth A' P').Paid (r.furnace t) l k')
    (mg : FieldMatch φ U (k.1 a) (k'.1 a'))
    (seed : ProfileMatch φ U (Shift h) (k.2 a) (k'.2 a')) :
    (r.solve t l k).Match (r.solve t l k') a a' φ U Y c h

  play_shift [Zoom] {i : Type} [Finite i] {m : Axis.Plan i} {φ U h f f'}
    {u : Axis.Kernel i}
    (lin : ∀ k, CartInt k → IsLinearMap KC (u k))
    (bas : ∀ {f}, m.Basic f → m.Basic (u.play f))
    (mode : ∀ {f}, m.Basic f → ∀ {k}, CartInt k →
      Clock.mode (u.play f) k = u k (Clock.mode f k))
    (hu : KernelMatch φ U false m m u u)
    (hf : m.Basic f) (hf' : m.Basic f') (g : ProfileMatch φ U (Shift h) f f') :
    ProfileMatch φ U (Shift h) (u.play f) (u.play f')

  opsLink [Zoom] {i : Type} [Finite i] {r : Rig i} {φ U h t} (hs : r.dock.Safe)
    (hC : KernelMatch φ U false r.dock.plan r.dock.plan r.dock.horn.C r.dock.horn.C)
    (hT : KernelMatch φ U false r.dock.plan r.dock.plan r.dock.horn.T r.dock.horn.T)
    (hB : KernelMatch φ U false r.dock.plan r.dock.plan (r.dock.buzz t) (r.dock.buzz t)) :
    r.OpsLink t φ U h

  finish_realizes [Zoom] {i : Type} [Finite i] {r : Rig i} {l A P t u W p s}
    (R : r.Warm) (S : r.Room l A P)
    (covers : r.Covers W) (th : r.Threshold l W p s) {g y}
    (d : (r.hearth A P).Done (r.furnace u) l g y)
    (price : Price p y)
    {a seed} {filter : MP i → Prop}
    (sy : r.dock.plan.zone.saneY (y a)) (mean : Clock.mean (y a) = 0)
    (fine : r.dock.plan.FineM (Clock.osc ((r.finish l g y).F a)))
    (fp : y a = seed + (r.dock.ops t).C (y a) -
      (r.dock.ops t).T (Clock.osc ((r.finish l g y).F a)))
    (hf : filter (Clock.osc ((r.finish l g y).F a))) :
    (r.finish l g y).Realizes a W (r.receipt t seed filter) (g a)

  solve_realizes [Zoom] {i : Type} [Finite i] {r : Rig i} {l A P t W p s}
    (R : r.Sound) (S : r.Place l A P t)
    (covers : r.Covers W) (th : r.Threshold l W p s) {k}
    (d : (r.hearth A P).Paid (r.furnace t) l k)
    (price : Price (p + r.oracle.w) k.2)
    {a} {filter : MP i → Prop}
    (hf : filter (Clock.osc ((r.solve t l k).F a))) :
    (r.solve t l k).Realizes a W (r.receipt t (k.2 a) filter) (k.1 a)

namespace Rig

namespace Warm
export VentTheory (warm finish_match finish_realizes)
end Warm

namespace Sound
export VentTheory (lit solve_match solve_realizes)
end Sound

/-! ## Pure clock shifts -/

variable [Zoom] {i : Type} [Finite i] {r : Rig i}

theorem ident_univ {f f'} (h : FieldMatch .ident Set.univ f f') : f' = f :=
  funext fun x => by simpa using h (Set.mem_univ x)

theorem Warm.servo_ident (h : r.Warm) {l a} :
    r.Servo l a a .ident Set.univ r.oracle.Ω 1 where
  phase := ⟨one_ne_zero, fun _ hz => ⟨_, h.valid.wide _ hz⟩, .rfl, fun _ hz => by simpa⟩
  view _ _ := trivial
  oracle _ _ _ _ m := by rw [ident_univ m]; simp [FieldMatch, PhaseMatch]
  link := ⟨fun _ _ => by simp, by rintro _ _ _ rfl _ _ _; simp⟩

theorem Sound.opsLink_ident [VentTheory] (hr : r.Sound) {t h} :
    r.OpsLink t .ident Set.univ h := by
  apply VentTheory.opsLink hr.safe
  all_goals
    intro k _ y y' _ _ m x _ _
    simp [ident_univ m, Map.freq]

end Rig

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
