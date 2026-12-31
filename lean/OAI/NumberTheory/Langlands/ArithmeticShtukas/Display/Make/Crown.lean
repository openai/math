module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Listen
import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-!
Making the rig.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter
open scoped Topology
variable [Serre.Available.{0}] [Brew]
variable {B : Cloud} [B.Central] {D : DiskChart} {P : Pod B D} {a : Band D}
variable {J : Type} {V : UFrame J} {S : Slots B D V} (l : S.Valid P)

variable {I : Type} {U : UFrame I}

variable {K : I → (V.brew fun _ => B).N} (s t : Shot S a U K)
variable {X Y : (U.brew fun _ => B).N} {d : ℝ}

variable [ExtensionKit.{0,0}] [Blend] [U.CI]

namespace Hall
variable (M : Hall P a U)

@[instance_reducible]
def rig : Rig S a U where
  screen := M.stage.screen
  central := inferInstanceAs M.stage.Central
  sta := M.staticOver
  realized := M.over
  epData z := M.endpoint z
  slotData s := M.slot l s

lemma scripts (f : Script B D U X Y) (h : ∀ i, P.Poly (f i)) :
    ∃ x, (M.rig l).Acts f x := by
  let m : Riff P U X Y := fun i => ⟨_, h i⟩
  obtain ⟨x,u⟩ := M.riff m
  exact ⟨x, u,
    fun z d => M.riff_rel (Choir.ends M.law z) m u d,
    fun s d => M.riff_rel (hear l s) m u d⟩

lemma respect_cut (hc : s.Cross t d) : (M.rig l).Respect d s t (s.cut t) := by
  intro X p
  refine M.slot_cross l s t
    (fun i => S.cut a.c (.fixed (t.z i)) (s.t i) (t.t i)) ?_ p
  intro i
  exact Or.inr ⟨rfl, hc i⟩

lemma respect_ins (hz : s.z = t.z) (ht : ∀ i, s.t i < t.t i) :
    (M.rig l).Respect d s t (s.ins t) := by
  intro X p
  refine M.slot_cross l s t
    (fun i => S.ins a.c (.fixed (s.z i)) (s.t i) (t.t i)) ?_ p
  intro i
  exact Or.inl ⟨rfl, congrFun hz i, ht i⟩

theorem holds : (M.rig l).Holds P where
  complete := M.complete
  static_central := M.steady_central
  ambient_central := M.lift_central
  static_move := M.steady_move
  ambient_move m := M.lift_move _
  ambient_static f := M.steady_mat f
  ep_scale _ := rfl
  ep_scalar := M.endpoint_scalar
  ep_move := M.endpoint_move
  ep_whisk := M.endpoint_whisk
  ep_static z := M.endpoint_static z
  slot_scale _ := rfl
  slot_scalar s := M.slot_scalar l s
  slot_move s := M.slot_move l s
  slot_whisk s := M.slot_whisk l s
  slot_static s := M.slot_static l s
  respect_cut _ _ s t := M.respect_cut l s t
  respect_ins _ _ s t := M.respect_ins l s t
  acts f h := M.scripts l f h
  generator _ _ p := by
    obtain ⟨x,u,v⟩ := M.generator p
    exact ⟨x, u, fun z => v (Choir.ends M.law z)⟩

end Hall

variable (P S a) in
structure Aerie where
  valid : S.Valid P
  hall {I : Type} (U : UFrame I) [U.CI] : Hall P a U

namespace Aerie
variable (N : Aerie P a S)
variable {I' : Type} {W : UFrame I'} [W.CI] (r : W.Reindex U)
local notation "M" => N.hall U
local notation "R" => N.slide.rig U

@[instance_reducible]
def slide : Slide S a where
  rig U := (N.hall U).rig N.valid
  idx {_ _ U W} _ _ r := (N.hall U).bridge (N.hall W) r

/-- A flat presentation of a cut. -/
structure Plate (p : Sb ((R).actor.W.eval d X)) (f : Panel P U X d) : Prop where
  level : f.Level a
  fog : f.fog a = (M).room.extn.sub p

lemma plate (p : Sb ((R).actor.W.eval d X)) : ∃ f, N.Plate p f := by
  obtain ⟨f,l,h⟩ := (M).has_level p
  exact ⟨f,l,h⟩

namespace Plate
variable {N}

lemma idx {p : Sb ((R).actor.W.eval d X)} {f : Panel P U X d} (h : N.Plate p f) :
    N.Plate ((N.slide.incl r).sub p) (f.idx r) where
  level := h.level.idx r
  fog := by
    rw [← Panel.idx_fog, h.fog]
    exact ((M).bridge_sub (N.hall W) r p).symm

lemma ambient {p : Sb ((R).actor.W.eval d X)} {f : Panel P U X d} (h : N.Plate p f) :
    (R).ambient.sub p = f.fog a :=
  ((M).lift_sub p).trans h.fog.symm

lemma ep {p : Sb ((R).actor.W.eval d X)} {f : Panel P U X d} (h : N.Plate p f) (z) :
    ((R).ep z).sp p = (Choir.ends N.valid.law z).value f :=
  (M).specializes _ h.level h.fog

lemma slot {p : Sb ((R).actor.W.eval d X)} {f : Panel P U X d} (h : N.Plate p f) :
    ((R).slot s).sp p = (hear N.valid s).value f :=
  (M).specializes _ h.level h.fog

end Plate

theorem reindex : N.slide.ReindexOk r where
  ambient p := by
    obtain ⟨f,h⟩ := N.plate p
    rw [(h.idx r).ambient, h.ambient]
    exact (Panel.idx_fog r f).symm
  ep z := by
    intro d X p
    obtain ⟨f,h⟩ := N.plate p
    rw [(h.idx r).ep, h.ep]
    symm
    unfold Choir.value
    exact r.brook_bsub ..
  slot s := by
    intro d X p
    obtain ⟨f,h⟩ := N.plate p
    rw [(h.idx r).slot, h.slot]
    symm
    unfold Choir.value
    exact r.brook_bsub ..

end Aerie
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
