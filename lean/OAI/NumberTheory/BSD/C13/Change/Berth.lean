module

public import OAI.NumberTheory.BSD.C13.Change.Motion
public import OAI.NumberTheory.BSD.C13.Change.Route
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth

/-!
# Booking slot data for a voyage

Interaction of one vertical joint slot with the voyage.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual

namespace OAI.NumberTheory.BSD.C13

variable {X : Case} {d : ℕ} {A : AC} [A.Tensor]

abbrev Passage (r : Route X d) (A : AC) [A.Tensor] :=
  r.Trip (dance X.E _ A)

theorem Route.passage [Motion] (r : Route X d) (A : AC) [A.Tensor] :
    Nonempty (Passage r A) :=
  r.trip (Motion.ready ..)

structure Berth (r : Route X d) (F : BLex (widthChart X.E (vScope X d)) A)
    (B : A.Bundle) (ν : ℝ) where
  e : F.eval r.U ≅ᵦ B
  ℓ : Width →ₗ[ℝ] ℝ
  w : Weighed (vSplit X d) F ℓ
  rate : ℓ (lam X).sq ≤ ν
  nonneg : 0 ≤ ν

namespace Berth

variable {r : Route X d} {F G : BLex (widthChart X.E (vScope X d)) A}
variable {B C : A.Bundle} {ν ν' : ℝ}
variable (b : Berth r F B ν) (c : Berth r G C ν') (p : Passage r A)

def ticket : B.fiber ≅ₒ (F.eval r.V).fiber :=
  (p.home b.w.i b.e).gen.symm

def deliver (x : F.RCut) : B.DCut :=
  p.payload b.w.i b.e (toDual (x.eval r.V))

def wave (n : ℕ) : PWave B B :=
  p.round b.w.i b.e n

theorem paid : B.Paid (F.eval r.V) (b.ticket p).hom (B.rank * (r.ε * ν)) :=
  p.return_paid b.w.i b.e b.nonneg (r.charge b.rate)

theorem ticket_dmap (x : F.RCut) :
    (b.ticket p).hom.dmap (toDual (x.eval r.V)) = b.deliver p x :=
  ((p.home b.w.i b.e).gen.dcomap_eq _).symm

theorem good (x : F.RCut) : B.DGood (b.deliver p x) :=
  p.payload_good b.w.i b.e b.nonneg (r.charge b.rate) (x.rational_eval _)

theorem fee (x : F.RCut) :
    B.fee (b.deliver p x) ≤
      (F.eval r.V).fee (toDual (x.eval r.V)) + B.rank * (r.ε * ν) :=
  p.payload_fee b.w.i b.e b.nonneg (r.charge b.rate) _

theorem follows (x : F.RCut) {y : B.DCut} (h : b.e.fiber.hom.dmap y = toDual (x.eval r.U)) :
    Follows (fun n => (b.wave p n).gen) (ofDual y) (ofDual (b.deliver p x)) :=
  p.payload_follow b.w.i b.e ⟨x.toCut, rfl⟩ ((congrArg b.e.fiber.hom.dcomap h.symm).trans
    (b.e.fiber.dcomap_dmap y))

theorem gen_sq (g : F.gen.Hom G.gen) {f : B.fiber ⟶ₒ C.fiber}
    (h : Sq b.e.fiber.hom c.e.fiber.hom (g.eval r.U) f) (n : ℕ) :
    Sq (b.wave p n).gen.hom (c.wave p n).gen.hom f f :=
  p.round_sq b.w.i b.e c.w.i c.e (P := A.genPoint) (f := g.eval)
    (fun _ _ _ _ s => ⟨g.naturality_act _ _ s⟩) h n

variable {P : A.Point}

theorem red_sq [LexRedAPI]
    (g : (F.red P).Hom (G.red P)) {f : P.obj B ⟶ₒ P.obj C}
    (h : Sq
      (F.compareEval P _ ∘ₒ (P.mapIso b.e).symm.hom)
      (G.compareEval P _ ∘ₒ (P.mapIso c.e).symm.hom)
      f (g.eval r.U)) (n : ℕ) :
    Sq ((b.wave p n).map P).hom ((c.wave p n).map P).hom f f := by
  have pull (W : Width) :
      ∃ a : P.obj (F.eval W) ⟶ₒ P.obj (G.eval W), (vSplit X d).pos W →
        Sq (F.compareEval P W) (G.compareEval P W) a (g.eval W) := by
    by_cases h : (vSplit X d).pos W
    · let e := G.compareIso P (c.w.good h)
      refine ⟨e.symm.hom ∘ₒ g.eval W ∘ₒ F.compareEval P W, fun _ => ⟨?_⟩⟩
      change e.hom ∘ₒ _ = _
      rw [← Hom.assoc, e.hom_symm_comp, Hom.id_comp]
    · exact ⟨0, fun k => (h k).elim⟩
  choose a ha using pull
  have inj {W} (hw : (vSplit X d).pos W) :=
    (G.compareEval_bijective P (c.w.good hw)).injective
  have flow : Flows (vSplit X d) P F G a := by
    intro U V hu hv s
    apply Sq.of_bot _
      (show Sq _ _ _ ((G.red P).act U V s) from ⟨G.compare_map P _ _ _⟩)
      (inj hv)
    rw [(ha U hu).w, (ha V hv).w]
    exact Sq.vert
      (show Sq _ _ _ ((F.red P).act U V s) from ⟨F.compare_map P _ _ _⟩)
      ⟨g.naturality_act _ _ s⟩
  have k := h.of_bot (ha _ r.U_pos) (inj r.U_pos)
  exact p.round_sq b.w.i b.e c.w.i c.e flow (by simpa only [Iso.symm_symm] using k.vinv) n

end Berth

end OAI.NumberTheory.BSD.C13
