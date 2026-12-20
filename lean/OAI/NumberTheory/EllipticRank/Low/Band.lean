module
public import OAI.NumberTheory.RankCircuits.HX.Prod

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj

variable {G : Scale} {K : Sig G} {C : HX G K} {A B : K.Wire}

structure Band (C : HX G K) (A : K.Wire) where
  n : C.Zone A
  d : C.Zone A
  le : d ≤ n

namespace Band

abbrev obj (X : Band C A) : C.Obj := ⟨A,X.n,X.d,X.le⟩

-- Legal via endpoints
instance : Law (Band C A) (C.zoneSpace.prod C.zoneSpace) :=
  Law.pull (fun X => (X.n,X.d))

instance : AllLegal (Band C A) := ⟨fun X => (show Legal (X.n,X.d) from by legal)⟩

@[legal] theorem legal_mk : Legal (@mk G K C) := by
  legal_intro I a ha n hn d hd e he
  exact ⟨hn,hd⟩

@[legal] theorem legal_n : Legal (@n G K C) := by
  legal_intro I a ha X hX
  exact hX.1

@[legal] theorem legal_d : Legal (@d G K C) := by
  legal_intro I a ha X hX
  exact hX.2

@[legal] theorem legal_obj : Legal (@obj G K C) := by unfold obj; legal

variable {X : Band C A} {U : C.Zone A}

def Has (X : Band C A) (U : C.Zone A) := X.d ≤ U ∧ U ≤ X.n

abbrev box (h : X.Has U) : X.obj.Sub := ⟨U,h.1,h.2⟩

theorem zone_hull (h : X.Has U) : (X.obj.hull U).zone = U := by
  change (U ⊓ X.n) ⊔ X.d = U
  rw [inf_eq_left.mpr h.2,sup_eq_left.mpr h.1]

theorem prod_mono {Z : C.Zone A} {V W : C.Zone B} (k : U ≤ Z) (w : V ≤ W) :
    U.prod V ≤ Z.prod W := by
  intro s p h; obtain ⟨a,b⟩ := Zone.mem_prod.mp h; exact Zone.mem_prod.mpr ⟨k a,w b⟩

abbrev product (X : Band C A) (Y : Band C B) : Band C (Knobs.prod A B) :=
  ⟨X.n.prod Y.n,X.d.prod Y.d,prod_mono X.le Y.le⟩

abbrev sub (X : Band C A) (U : X.obj.Sub) : Band C A := ⟨U.zone,X.d,U.lo⟩
abbrev quo (X : Band C A) (U : X.obj.Sub) : Band C A := ⟨X.n,U.zone,U.hi⟩

@[legal] theorem legal_sub : Legal (@sub G K C) := by unfold sub; legal
@[legal] theorem legal_quo : Legal (@quo G K C) := by unfold quo; legal

end Band
