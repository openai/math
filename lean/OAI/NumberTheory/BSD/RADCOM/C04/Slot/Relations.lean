module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Raw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Paths

/-!
# Quiver relations of restriction families

We express `Table.RFLaws` as path equalities, so that preservation arguments
(e.g. for limits) can handle all relations at once.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

local notation "rEdge" => @Net.Path.edge radialNet
local notation "sEdge" => @Net.Path.edge rfNet

/-- Relations for radials. -/
inductive RadialRel (P : GoodSet) : radialNet.Rel → Prop
  | zero {p u v} (h : ¬ (p ∈ P ∧ u ≤ v)) :
    RadialRel P (.mk (rEdge ⟨p,u,v⟩) (.zero _ _))
  | self {p} (hp : p ∈ P) (u : ℝ) :
    RadialRel P (.mk (rEdge ⟨p,u,u⟩) (.id _))
  | comp (p : Nat.Primes) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    RadialRel P (.mk (.comp (rEdge ⟨p,v,w⟩) (rEdge ⟨p,u,v⟩)) (rEdge ⟨p,u,w⟩))
  | comm (p q : Nat.Primes) {u v v' w : ℝ} (h : v - u = w - v') :
    RadialRel P (.mk (.comp (rEdge ⟨q,v,w⟩) (rEdge ⟨p,u,v⟩))
      (.comp (rEdge ⟨p,v',w⟩) (rEdge ⟨q,u,v'⟩)))

def tapeSubst : radialNet.Subst rfNet where
  vertex := .tape
  edge e := sEdge (.tape e)

def slotSubst (B : Box) : radialNet.Subst rfNet where
  vertex := .slot B
  edge e := sEdge (.slot B e)

/-- Relations for restriction diagrams. -/
inductive RFRel (P : GoodSet) : rfNet.Rel → Prop
  | tape {r} (h : RadialRel P r) : RFRel P (tapeSubst.rel r)
  | slot (B : Box) {r} (h : RadialRel P r) : RFRel P ((slotSubst B).rel r)
  | eval (B : Box) (e : RadialE) :
    RFRel P (.mk (.comp (sEdge (.eval B e.tgt)) (sEdge (.tape e)))
      (.comp (sEdge (.slot B e)) (sEdge (.eval B e.src))))
  | res (B A : Box) (e : RadialE) :
    RFRel P (.mk (.comp (sEdge (.res B A e.tgt)) (sEdge (.slot B e)))
      (.comp (sEdge (.slot A e)) (sEdge (.res B A e.src))))
  | zero {B A : Box} (h : ¬ A ≤ B) (w : ℝ) :
    RFRel P (.mk (sEdge (.res B A w)) (.zero _ _))
  | self (B : Box) (w : ℝ) :
    RFRel P (.mk (sEdge (.res B B w)) (.id _))
  | comp {B A D : Box} (ha : A ≤ B) (hd : D ≤ A) (w : ℝ) :
    RFRel P (.mk (.comp (sEdge (.res A D w)) (sEdge (.res B A w)))
      (sEdge (.res B D w)))
  | res_eval {B A : Box} (ha : A ≤ B) (w : ℝ) :
    RFRel P (.mk (.comp (sEdge (.res B A w)) (sEdge (.eval B w))) (sEdge (.eval A w)))

namespace Sheet.Table

variable {C : Sheet} {X : C.Radial} {F : C.RF} {P : GoodSet}

theorem RadialLaws.models (hx : X.RadialLaws P) {r} (hr : RadialRel P r) : X.Models r := by
  cases hr with
  | zero h => exact hx.rad_zero h
  | self hp u => exact hx.rad_self hp u
  | comp p hu hv => exact hx.rad_comp p hu hv
  | comm p q h => exact hx.rad_comm p q h

theorem RadialLaws.of_models (hx : X.Valid)
    (law : ∀ ⦃r⦄, RadialRel P r → X.Models r) : X.RadialLaws P where
  valid := hx
  rad_zero h := law (.zero h)
  rad_self hp u := law (.self hp u)
  rad_comp p _ _ _ hu hv := law (.comp p hu hv)
  rad_comm p q _ _ _ _ h := law (.comm p q h)

theorem tapeModels (F : C.RF) (r) : F.Models (tapeSubst.rel r) ↔ F.tape.Models r :=
  F.models_subst tapeSubst r

theorem slotModels (F : C.RF) (B : Box) (r) :
    F.Models ((slotSubst B).rel r) ↔ (F.slot B).Models r :=
  F.models_subst (slotSubst B) r

theorem RFLaws.models (h : F.RFLaws P) {r} (hr : RFRel P r) : F.Models r := by
  cases hr with
  | tape hr => exact (F.tapeModels _).mpr (h.tape_laws.models hr)
  | slot B hr => exact (F.slotModels B _).mpr ((h.slot_laws B).models hr)
  | eval B e => exact (h.eval_hom B).comm e
  | res B A e => exact (h.res_hom B A).comm e
  | zero ha w => exact h.res_zero ha w
  | self B w => exact h.res_self B w
  | comp ha hd w => exact h.res_comp ha hd w
  | res_eval ha w => exact h.res_eval ha w

theorem RFLaws.of_models (h : F.Valid)
    (law : ∀ ⦃r⦄, RFRel P r → F.Models r) : F.RFLaws P where
  tape_laws := .of_models h.tape (fun _ hr ↦ (F.tapeModels _).mp (law (.tape hr)))
  slot_laws B := .of_models (h.slot B) (fun _ hr ↦ (F.slotModels B _).mp (law (.slot B hr)))
  eval_hom B := ⟨h.eval B, fun e ↦ law (.eval B e)⟩
  res_hom B A := ⟨h.res B A, fun e ↦ law (.res B A e)⟩
  res_zero ha w := law (.zero ha w)
  res_self B w := law (.self B w)
  res_comp ha hd w := law (.comp ha hd w)
  res_eval ha w := law (.res_eval ha w)

section
variable {U V : C.Radial}

theorem RadialLaws.of_mono (hv : V.RadialLaws P) (hu : U.Valid) {m}
    (hm : U.IsHom V m) (mono : ∀ i, (m i).Mono) : U.RadialLaws P :=
  .of_models hu (fun _ h ↦ hm.models_of_mono hu (hv.models h) (mono _))

theorem RadialLaws.of_epi (hu : U.RadialLaws P) (hv : V.Valid) {m}
    (hm : U.IsHom V m) (epi : ∀ i, (m i).Epi) : V.RadialLaws P :=
  .of_models hv (fun _ h ↦ hm.models_of_epi hv (hu.models h) (epi _))
end

section
variable {U V : C.RF}

theorem RFLaws.of_mono (hv : V.RFLaws P) (hu : U.Valid) {m}
    (hm : U.IsHom V m) (mono : ∀ i, (m i).Mono) : U.RFLaws P :=
  .of_models hu (fun _ h ↦ hm.models_of_mono hu (hv.models h) (mono _))

theorem RFLaws.of_epi (hu : U.RFLaws P) (hv : V.Valid) {m}
    (hm : U.IsHom V m) (epi : ∀ i, (m i).Epi) : V.RFLaws P :=
  .of_models hv (fun _ h ↦ hm.models_of_epi hv (hu.models h) (epi _))
end

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
