module

public import OAI.NumberTheory.BSD.C14.Tape.Tensor
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C04.RF.Strong
import OAI.NumberTheory.BSD.C14.Dual.Tensor

/-!
# Carrying cuts along tensor extensions

Generic part: loom hypotheses, transport and fixed cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom


variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}
variable {N : A.Bundle}


theorem OK.tensor [A.Ntensor] (ok : X.OK) (hN : N.Neutral) (hn : 0 < N.rank) :
    (X.tensor N).OK :=
  ⟨ok.toFull.rten hN, ok.ne, by rw [rho_tensor]; exact mul_pos ok.pos hn⟩

/-- Box under right amplification. -/
theorem dmap_amplify {G H K : A.G.Obj} (f : G ⟶ₒ H) (U : H.DCut) (Y : K.DCut) :
    (f ⊗ₕ K.id).dmap (U ⊗ᵈ Y) = f.dmap U ⊗ᵈ Y := by
  have e : _ = f.dmap U ⊗ᵈ K.id.dmap Y :=
    congrArg toDual (f.comap_cross K.id (ofDual U) (ofDual Y))
  exact e.trans (by rw [Hom.id_dmap])

section
variable (X)

theorem srad_tensor (q : pr) {x y : ℝ} (h : x ≤ y) (U : (X.slot B y).DCut) (Y : N.DCut) :
    ((X.tensor N).srad B q h).fiber.dmap (U ⊗ᵈ Y) =
      (X.srad B q h).fiber.dmap U ⊗ᵈ Y :=
  dmap_amplify (X.srad B q h).fiber U Y

theorem incl_tensor (e : C ≤ B) (U : X.Core C) (Y : N.DCut) :
    (X.tensor N).incl e (U ⊗ᵈ Y) = X.incl e U ⊗ᵈ Y :=
  dmap_amplify (X.res e 0).fiber U Y

theorem part_tensor (N : A.Bundle) (e : C ≤ B) :
    (X.tensor N).part e = X.part e ⊗ᵈ ⊤ := by
  have h := X.incl_tensor e ⊤ (⊤ : N.DCut)
  rw [DCut.top_tens_top] at h
  exact h

theorem trad_tensor (q : pr) {x y : ℝ} (h : x ≤ y) (U : (X.tape y).DCut) (Y : N.DCut) :
    ((X.tensor N).trad q h).fiber.dmap (U ⊗ᵈ Y) =
      (X.trad q h).fiber.dmap U ⊗ᵈ Y :=
  dmap_amplify (X.trad q h).fiber U Y

theorem eval_tensor {w : ℝ} (U : (X.slot B w).DCut) (Y : N.DCut) :
    ((X.tensor N).eval B w).fiber.dmap (U ⊗ᵈ Y) =
      (X.eval B w).fiber.dmap U ⊗ᵈ Y :=
  dmap_amplify (X.eval B w).fiber U Y

end

variable (ok : X.OK)
include ok

namespace OK

theorem rest_tensor [SlotAPI] (e : C ≤ B) (U : X.Core B) (Y : N.DCut) :
    (X.tensor N).rest e (U ⊗ᵈ Y) = X.rest e U ⊗ᵈ Y := by
  have h := Hom.dcomap_tens_epi (ok.res_fiber_surjective e 0)
    (Iso.refl N.fiber).surjective U Y
  exact h.trans (congrArg (fun Z => X.rest e U ⊗ᵈ Z) (Hom.id_dcomap Y))

theorem walk_tensor (N : A.Bundle) (B : Box) (x y : ℝ) :
    (X.tensor N).walk B x y = X.walk B x y ⊗ₕ N.fiber.id := by
  rcases le_or_gt y x with h | h
  · rw [walk_eq _ _ h, walk_eq _ _ h]
    rfl
  · let a := Iso.mk _ (ok.srad_bijective B r h.le)
    have hb : Function.Bijective ((X.tensor N).srad B r h.le).fiber :=
      (a.tens (Iso.refl N.fiber)).bijective
    rw [ok.walk_eq_symm B h, walk, dite_eq_right h.not_ge, dite_eq_left hb]
    change (a.tens (Iso.refl N.fiber)).symm.hom = _
    rw [Iso.tens_symm, Iso.symm_refl]
    rfl

theorem read_tensor (w : ℝ) (U : X.Core B) (Y : N.DCut) :
    (X.tensor N).read B w (U ⊗ᵈ Y) = X.read B w U ⊗ᵈ Y := by
  rw [read, ok.walk_tensor]
  exact dmap_amplify (X.walk B 0 w) U Y

end OK

variable {U : X.Core B}

theorem Invariant.tensor (h : X.Invariant U) (Y : N.DCut) :
    (X.tensor N).Invariant (B := B) (U ⊗ᵈ Y) where
  transport _ := by rw [ok.read_tensor, srad_tensor, h.transport, ok.read_tensor]

theorem Fixed.tensor (h : X.Fixed U) (Y : N.DCut) :
    (X.tensor N).Fixed (B := B) (U ⊗ᵈ Y) where
  toInvariant := h.toInvariant.tensor ok Y
  divide d := by
    rw [part_tensor, part_tensor, ← DCut.inf_tens_inf, ← DCut.inf_tens_inf, inf_top_eq]
    exact ((grid (X.slot B 0) N).box_sup_left ..).symm.trans
      (congrArg (· ⊗ᵈ Y) (h.divide d))

end OAI.NumberTheory.BSD.C14.Loom
