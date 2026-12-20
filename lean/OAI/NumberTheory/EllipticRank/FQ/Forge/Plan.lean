module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Motor
public import OAI.NumberTheory.EllipticRank.Engine.Roll

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Forge
open scoped OAI.NumberTheory.EllipticRank.FQ
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

abbrev Lab.model (L : Lab z) := L.motor.model

/-- Common engine tickets. -/
abbrev Plan (a : z.sig.Wire) := Card (stock z) (socket a)

namespace Plan

def nil (a : z.sig.Wire) : Plan a :=
  ⟨⊥,0,(stock z).ok_bot,(stock z).good_zero⟩

def map (E : Plan a) (f : z.sig.Arr a b) : Plan b :=
  (Lab.cold z).motor.image E f

def ker (E : Plan a) (f : z.sig.Arr a b) : Plan a :=
  (Lab.cold z).motor.cutBy E f

def pair (E : Plan a) (F : Plan b) : Plan (prod a b) :=
  (Lab.cold z).motor.product E F

def either (E F : Plan a) := (E.pair F).map (add a)
def both (E F : Plan a) := ((E.pair F).ker (sub a)).map (fst a a)

def run (E : Plan a) (d : Tick z.G) : Plan a := E.move d.mod

def lost (E : Plan a) (d : Tick z.G) : Plan a :=
  (Lab.cold z).motor.kernel E d

def pre (E : Plan a) (d : Tick z.G) (F : Plan a) :=
  let H : Plan a := F.move d.neg_mod
  E.both (H.either ((E.either H).lost d))

end Plan

namespace Lab

variable (L : Lab z)

def zone (L : Lab z) {a : z.sig.Wire} (E : Plan a) : L.model.Zone a := L.motor.zone E

@[legal] theorem legal_zone : Legal (@zone z L) := L.motor.legal_zone

theorem present {I : Obj} [Testable I] {a : I → z.sig.Wire}
    {U : ∀ i, L.model.Zone (a i)} (h : Legal U) :
    ∃ E : ∀ i, Plan (a i), Legal E ∧ U = fun i => L.zone (E i) :=
  L.motor.present_zone h

theorem rep (U : L.model.Zone a) : ∃ E, U = L.zone E :=
  L.motor.rep_zone U

variable (E : Plan a)

theorem length_eq :
    (L.zone E).dim = L.cost (E.full (seeAll a)) - L.cost E.g := rfl

@[simp] theorem zone_map (f : z.sig.Arr a b) :
    L.zone (E.map f) = (L.zone E).image f :=
  (L.motor.image_zone E f).symm

@[simp] theorem zone_ker (f : z.sig.Arr a b) :
    L.zone (E.ker f) = (L.zone E).ker f :=
  (L.motor.ker_zone E f).symm

@[simp] theorem zone_pair (F : Plan b) :
    L.zone (E.pair F) = (L.zone E).prod (L.zone F) :=
  (L.motor.prod_zone E F).symm

@[simp] theorem zone_either (F : Plan a) :
    L.zone (E.either F) = L.zone E ⊔ L.zone F := by
  rw [Plan.either,zone_map,zone_pair]; rfl

@[simp] theorem zone_both (F : Plan a) :
    L.zone (E.both F) = L.zone E ⊓ L.zone F := by
  rw [Plan.both,zone_map,zone_ker,zone_pair]; rfl

variable (d : Tick z.G)

@[simp] theorem zone_run :
    L.zone (E.run d) = (L.zone E).roll (z.G.res d.val) := by
  rw [Motor.roll_eq_push]; exact (d.push_zone (H:=L.motor) E).symm

@[simp] theorem zone_lost :
    L.zone (E.lost d) = d.ker (L.zone E) :=
  (d.ker_zone (H:=L.motor) E).symm

@[simp] theorem zone_pre (F : Plan a) :
    L.zone (E.pre d F) = (L.zone E).rollPre (z.G.res d.val) (L.zone F) := by
  rw [Motor.pre_eq_pull]
  let H : Plan a := F.move d.neg_mod
  have e : d.push (L.zone H) = L.zone F := d.push_back (H:=L.motor) F
  rw [← e,d.pull_push]
  simp [Plan.pre,H]

@[simp] theorem zone_nil : L.zone (Plan.nil a) = ⊥ := by
  apply bot_unique
  intro o x h
  obtain ⟨i,_,_,rfl⟩ := L.motor.mem_zone (E := Plan.nil a) |>.mp h
  simp [Plan.nil]

end Lab

section
variable {I : Obj.{0}} [z.G.Small I] {w : I → z.sig.Wire}

def planPi (E : ∀ i, Plan (w i)) (hw : Legal w) (he : Legal E) : Plan (pi w) :=
  (Lab.cold z).motor.stack E hw he

@[simp] theorem Lab.zone_planPi (L : Lab z) (E : ∀ i, Plan (w i)) (hw he) :
    L.zone (planPi E hw he) = L.model.piZone (fun i => L.zone (E i)) :=
  (L.motor.pi_zone E hw he).symm

end

@[legal] theorem legal_planPi : Legal (@planPi z) := (Lab.cold z).motor.legal_stack

namespace Plan

@[legal] theorem legal_nil : Legal (@nil z) := by unfold nil; legal
@[legal] theorem legal_map : Legal (@map z) := by unfold map; legal
@[legal] theorem legal_ker : Legal (@ker z) := by unfold ker; legal
@[legal] theorem legal_pair : Legal (@pair z) := by unfold pair; legal
@[legal] theorem legal_either : Legal (@either z) := by unfold either; legal
@[legal] theorem legal_both : Legal (@both z) := by unfold both; legal
@[legal] theorem legal_run : Legal (@run z) := by unfold run; legal
@[legal] theorem legal_lost : Legal (@lost z) := by unfold lost; legal
@[legal] theorem legal_pre : Legal (@pre z) := by unfold pre; legal
