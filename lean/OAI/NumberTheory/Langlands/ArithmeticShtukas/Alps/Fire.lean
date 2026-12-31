module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rig
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Login
import OAI.NumberTheory.Langlands.LatticeModifications.TillLink
public import OAI.NumberTheory.Langlands.LatticeModifications.Saddle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Latch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hearth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Canopy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.Closing

noncomputable section

/-!
# Synchronizing abaci through the clutches

Compare `../../LatticeModifications/PIT/Login`. Here we only synchronize at literally identical
packet arrows on a common machine, and assume both sides allowed.
The clutches give the allowances on any live stretches.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory LatticeModifications PIT Cart
open scoped Ac

variable {I D E ι κ : Type} [AddCommGroup D] [AddCommGroup E]
variable {M : Machine I} {B : Playbill M D ι} {C : Playbill M E κ}

abbrev valued (B : Playbill M D ι) := Valuable (M := M) B.edict.st B.edict.head

structure Duet (B : Playbill M D ι) (C : Playbill M E κ) (φ : D →+ E) where
  src : Allow M D
  tgt : Allow M E
  left : Clutch B src
  right : Clutch C tgt
  old : 0 ≤ B.edict.st.pad
  new : 0 ≤ C.edict.st.pad
  live : ∀ w d, B.edict.head.live w d → C.edict.head.live w (φ d)
  af : AF B.reader.heart.C C.reader.heart.C
  scales : af.Scales 1
  iso {p} : valued B p → valued C (p.relabel φ) →
    IsoA (C.reader.obj (p.relabel φ)) (af (B.reader.obj p))
  natural {p q} (hp : valued B p) (kp : valued C (p.relabel φ))
      (hq : valued B q) (kq : valued C (q.relabel φ)) {f} :
    src p q f → tgt (p.relabel φ) (q.relabel φ) f →
    C.reader.map (p.relabel φ) (q.relabel φ) f ≫ₐ (iso hq kq).hom =
      (iso hp kp).hom ≫ₐ af.map (B.reader.map p q f)

namespace Duet

variable {φ : D →+ E} (w : Duet B C φ)

private def slide {p p'} (hp : valued B p) (kp : valued C p') (e : p.relabel φ = p') :
    IsoA (C.reader.obj p') (w.af (B.reader.obj p)) := by
  subst p'; exact w.iso hp kp

private theorem sync
    {p p'} (hp : valued B p) (kp : valued C p') (ep : p.relabel φ = p')
    {q q'} (hq : valued B q) (kq : valued C q') (eq : q.relabel φ = q') {f f'}
    (ef : HEq f f') (l : w.src p q f) (r : w.tgt p' q' f') :
    C.reader.map p' q' f' ≫ₐ (w.slide hq kq eq).hom =
      (w.slide hp kp ep).hom ≫ₐ w.af.map (B.reader.map p q f) := by
  subst p' q'
  cases ef
  exact w.natural hp kp hq kq l r

open Probe

variable {σ : Type} [Finite σ] {k : σ → ℕ} {s : Lab.Stencil σ ι} {t : Lab.Stencil σ κ}
variable {a : Abacus M D (Line ℚ k)} {b : Abacus M E (Line ℚ k)}
variable {u : B.seeds.Map C.seeds}

variable (sb : B.Setup) (sc : C.Setup) (hb : B.edict.Basic) (hc : C.edict.Basic)

include w sb sc hb hc

theorem faired
    (ha : a.Valid B s 1 (.id _)) (hy : b.Valid C t 1 u)
    (plate : ∀ x i, (a.plate B x i).relabel φ = b.plate C (u.obj x) i)
    (nav : ∀ x {i j} (f : i ⟶ j), HEq (a.nav B x f) (b.nav C (u.obj x) f))
    (stroke : ∀ {x y} (e : B.seeds.edge x y) i, HEq (a.stroke B e i) (b.stroke C (u.map e) i)) :
    Roll.Faired B.reader.heart C.reader.heart (a.roll B) ((b.roll C).pre u) 1 1 1 := by
  have safe := w.left _ _ _ ha
  have safe' := w.right _ _ _ hy
  have live {x i} (v : (a.roll B).live x i) : (b.roll C).live (u.obj x) i := by
    change C.edict.head.Live (b.plate C _ i).tag
    rw [← plate]; exact w.live _ _ v
  have src {x i} (v : (a.roll B).live x i) := ((ha.loaded sb).lit (x := x) v).valuable w.old hb.heading
  have tgt {x i} (v : (a.roll B).live x i) := ((hy.loaded sc).lit (live v)).valuable w.new hc.heading
  let m : ((b.roll C).pre u).Match ((a.roll B).post w.af.inRoll) :=
    { live := live
      iso x i v := Welcome.toIso (w.slide (src v) (tgt v) (plate x i))
      test x _ _ f h k :=
        w.sync _ _ _ _ _ _ (nav x f) (safe.nav x f h k) (safe'.nav x f (live h) (live k))
      edge e i h k :=
        w.sync _ _ _ _ _ _ (stroke e i) (safe.stroke e i h k) (safe'.stroke e i (live h) (live k)) }
  simpa using Roll.Faired.along (x := 1) (y := 1) w.scales one_pos m

end Duet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

/-!
# Pairing a common wheel on a common hedge
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications DG PIT Supply Teller Lab

variable {I D E ι κ : Type} [AddCommGroup D] [AddCommGroup E]
variable {M : Machine I} {B : Playbill M D ι} {C : Playbill M E κ}
variable (B C)

/-- Copy over grove and stamp. -/
@[instance_reducible]
def overlay : Playbill M E κ :=
  { C with grove := B.grove, stamp := B.stamp }

variable (e : ∀ x : D, B.edict.head.eff x → C.edict.head.eff 0)

abbrev entry : B.seeds.Map (overlay B C).seeds :=
  (Graph.Map.id _).box (relief.reindex 0 e)

variable {B C} [Forge.DialLaw] {σ : Type} [Fintype σ]
variable {p : σ → Forge M} {k : ℕ}

-- Defeq at abacus and overlay
set_option backward.isDefEq.lazyProjDelta false

theorem Duet.link (d : Duet B (overlay B C) 0)
    (bare : B.Stocked k) (paid : (overlay B C).Stocked k)
    (w : σ → Qty) (u : Forge.Wheel p)
    (ua : u.Ok B.edict (fun i => (w i).path))
    (ub : u.Ok C.edict (fun i => (w i).path))
    {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} {r : Route ι κ}
    (cover : (north B.edict.head w).Covers L)
    (enters : (north B.edict.head w).route.Enters (orthant σ) B.test.cone)
    (route : ∀ x, (north C.edict.head w).route x = r ((north B.edict.head w).route x)) :
    Nonempty (TillLink B (overlay B C) (entry B C e) L r 1) := by
  let a := u.saddle (D := D) B.stamp w
  let b := u.saddle (D := E) B.stamp w
  have va : a.Valid B (north B.edict.head w) 1 (.id _) :=
    Abacus.permanent_valid bare.toSetup (Forge.DialLaw.calibrated ua bare.basic)
  have vb : b.Valid (overlay B C) (north C.edict.head w) 1 (entry B C e) :=
    Abacus.permanent_valid paid.toSetup (Forge.DialLaw.calibrated ub paid.basic)
  refine ⟨{
    σ := σ
    d := _
    s := _
    t := _
    route := route
    covers := cover
    a := a
    b := b
    x := 1
    y := 1
    src := va
    tgt := vb
    high := va.high bare enters
    faired := d.faired bare.toSetup paid.toSetup bare.basic paid.basic va vb ?_
      (fun _ _ _ _ => .refl _) (by intro _ _ g _; cases g <;> exact .refl _) }⟩
  intro x t
  have tag : Entry.relabel 0 (a.ruler.tag t) = b.ruler.tag t := by
    let := Fintype.ofFinite σ
    change Entry.relabel (0 : D →+ E) ((0 : Entry I D) + ∑ i, (w i).path (t.level i)) =
      (0 : Entry I E) + ∑ i, (w i).path (t.level i)
    rw [map_add,map_zero,map_sum]
    rfl
  apply Sheet.ext
  · rfl
  · change Entry.relabel 0 (a.plate B x t).tag = _
    rw [a.plate_tag,b.plate_tag]
    change Entry.relabel 0 (_ + a.ruler.tag t) = _
    rw [map_add,tag]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

/-!
# Activation of the paired booth
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Finance

open LatticeModifications Place Supply PIT Teller Wall
open scoped Ac

-- Platform/bill defeqs
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} [QLinear B.N] {g : Foundry B S}
variable {s : g.Shop} {Flt : Fleet B.rates p}
variable {c : t.DayRights s l y Flt} {μ : Mist l y t}
variable {I : Type} {U : UFrame I} {f : Face}
variable {z : Island l y} {Z : Finset ℕ} {α : Type} {L : Legend l y Z α}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f} {M : Maze t c.mood z L Q}

variable (pay : M.Finance c.amber.valid)
variable (k : Maze.Floor z U) {r : k.x.Forms t} (h : k.Tower μ f r)

local notation "A" => (h.stay.bare c k.H)
local notation "E" => (pay.paid k h)

def duet (latch : Latch c μ) (ρ : k.x.Reads) (w : pay.Canopy k h ρ) :
    Duet ((A).platform ρ).full ((E).platform ρ).full 0 where
  src := _
  tgt := _
  left := latch.clutch (.wide M pay k h) ρ
  right := latch.clutch (.paid M pay k h) ρ
  old := le_rfl
  new := le_rfl
  live w _ hw := by
    change f.White w at hw
    apply pay.healthy.live_hor hw.supports hw.nonneg
    rintro rfl
    obtain ⟨e,eq⟩ := h.unary
    obtain ⟨_,p⟩ := hw.positive e (by simp [eq])
    exact lt_irrefl _ p
  af := w.af
  scales := w.scales
  iso := w.iso
  natural _ _ _ _ _ ha he := w.natural _ _ _ _ ha.1 he.1 he.2

local notation "a" => (Arena.edict A (Arena.beta A))
local notation "e" => (Arena.edict E (Arena.beta E))
local notation "ab" => (fun i => Qty.path (f.rays i))

private lemma paid_wheel {P : f → Forge (A).engine}
    (bright : ∀ i, (P i).Bright (f.rays i).path e)
    {u : Forge.Wheel P} (ready : u.Ok a ab) : u.Ok e ab := by
  refine ⟨fun i => ?_,ready.disj⟩
  have t := (ready.deploy i).toReady
  exact ⟨t,(bright i).axis,(bright i).license _
    { t.usage with roles := .of_forall fun _ _ _ => trivial } _ t.grows⟩

open Lab

public theorem fire [Forge.DialLaw]
    (bare : (A).Closing (A).beta f.cone)
    (paid : (E).Closing (E).beta Q.footing.cone)
    (bond : Q.FullBond e Q.bill)
    (latch : Latch c μ)
    (P : f → Forge (A).engine)
    (factory : Forge.Factory P a ab)
    (bright : ∀ i, (P i).Bright (f.rays i).path e)
    (ρ : k.x.Reads) (w : pay.Canopy k h ρ) :
    (M.hutch k r (h.rawD s c.mood.charter) c.amber.valid ρ).Valid (f.light (dims S)) := by
  have bp := bare.polished ρ
  have pp := paid.polished ρ
  refine ⟨bp,⟨bond.toBond,pp⟩,bond,?_⟩
  obtain ⟨u,ua⟩ := factory.wheel bp.basic
  have ue := paid_wheel (c := c) pay k h bright ua
  have cover : (north f.plainHead f.rays).Covers f.cone := by
    rw [north_plain]; exact f.window_covers
  have enters : (north f.plainHead f.rays).route.Enters (orthant f) f.cone := by
    rw [north_plain,f.window_route,f.route_self]
    exact .of_maps (fun _ hx => hx)
  exact Duet.link (B := ((A).platform ρ).full) (C := ((E).platform ρ).full)
    (fun _ _ => Q.costs.E.zero_mem)
    (duet pay k h latch ρ w) bp.toStocked pp.toStocked f.rays u ua ue
    cover enters (north_route Q f.rays)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Finance
