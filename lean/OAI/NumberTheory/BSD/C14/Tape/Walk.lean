module

public import OAI.NumberTheory.BSD.C14.Tape.Divide
public import OAI.NumberTheory.BSD.C14.Tape.DMap
public import OAI.NumberTheory.BSD.C04.RF.Defs
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C03.Sat

/-!
# Looms and generic transport

We assume `X.OK` (full restriction family, two distinct designated primes,
positive multiplier). This file gives the basic generic-slot API at the
`Invariant` and `Stable` levels; no cost or specialization yet.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

open Function
variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}
variable {x y z : ℝ}

/-- Hypotheses on a loom. -/
structure OK (X : Loom V p r) : Prop extends X.Full V where
  ne : p ≠ r
  pos : 0 < X.rho

theorem walk_eq (X : Loom V p r) (B : Box) (h : y ≤ x) :
    X.walk B x y = (X.srad B r h).fiber :=
  dite_eq_left h

namespace OK

variable (ok : X.OK)
include ok

theorem srad_bijective (B : Box) (q : pr) (h : x ≤ y) :
    Bijective (X.srad B q h).fiber :=
  (ok.sharp B q h).bijective

theorem srad_dbijective (B : Box) (q : pr) (h : x ≤ y) :
    Bijective (X.srad B q h).fiber.dapply :=
  Hom.bijective_dapply.mpr (ok.srad_bijective B q h)

theorem srad_id (B : Box) (q : pr) (x : ℝ) :
    X.srad B q (le_refl x) = (X.slot B x).id :=
  (ok.slot_law B).rad_id q x

theorem srad_comp (B : Box) (q : pr) (h : x ≤ y) (k : y ≤ z) :
    X.srad B q k ∘ᵦ X.srad B q h = X.srad B q (h.trans k) :=
  (ok.slot_law B).rad_comp q h k

theorem srad_comm (B : Box) (q q' : pr) {a b c d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (hac : a ≤ c) (hcd : c ≤ d) (he : b - a = d - c) :
    X.srad B q' hbd ∘ᵦ X.srad B q hab = X.srad B q hcd ∘ᵦ X.srad B q' hac :=
  (ok.slot_law B).rad_comm q q' hab hbd hac hcd he

theorem walk_self (B : Box) (x : ℝ) :
    X.walk B x x = (X.slot B x).fiber.id := by
  rw [walk_eq _ _ le_rfl, ok.srad_id]
  rfl

theorem walk_eq_symm (B : Box) (h : x < y) :
    X.walk B x y = (Iso.mk _ (ok.srad_bijective B r h.le)).symm.hom := by
  unfold walk
  rw [dite_eq_right h.not_ge, dite_eq_left (ok.srad_bijective B r h.le)]

theorem walk_bijective (B : Box) (x y : ℝ) : Bijective (X.walk B x y) := by
  rcases le_or_gt y x with h|h
  · rw [walk_eq _ _ h]
    exact ok.srad_bijective _ _ _
  · rw [ok.walk_eq_symm _ h]
    exact Iso.bijective _

theorem walk_dbijective (B : Box) (x y : ℝ) :
    Bijective (X.walk B x y).dapply :=
  Hom.bijective_dapply.mpr (ok.walk_bijective B x y)

theorem srad_walk (B : Box) (hx : x ≤ z) (hy : y ≤ z) :
    (X.srad B r hx).fiber ∘ₒ X.walk B x y = (X.srad B r hy).fiber := by
  rcases le_or_gt y x with h|h
  · rw [walk_eq _ _ h, ← AC.Bundle.Hom.comp_fiber, ok.srad_comp]
  · let e := Iso.mk _ (ok.srad_bijective B r h.le)
    rw [ok.walk_eq_symm _ h, ← ok.srad_comp B r h.le hy, AC.Bundle.Hom.comp_fiber,
      Hom.assoc]
    change _ ∘ₒ e.hom ∘ₒ e.symm.hom = _
    rw [e.hom_symm_comp, Hom.comp_id]

theorem walk_comp (B : Box) (x y z : ℝ) :
    X.walk B x y ∘ₒ X.walk B y z = X.walk B x z := by
  let w := max x (max y z)
  have hx : x ≤ w := le_max_left _ _
  have hy : y ≤ w := le_max_of_le_right (le_max_left _ _)
  have hz : z ≤ w := le_max_of_le_right (le_max_right _ _)
  apply (Hom.cancel_left (ok.srad_bijective B r hx).1).mp
  rw [← Hom.assoc, ok.srad_walk B hx hy, ok.srad_walk B hy hz, ok.srad_walk B hx hz]

variable {Y : Loom V p r}

/-- Compatibility with any family commuting with the r-radix. -/
theorem walk_natural (oy : Y.OK)
    (f : ∀ w, (X.slot B w).fiber ⟶ₒ (Y.slot C w).fiber)
    (hf : ∀ {a b : ℝ} (h : a ≤ b),
      f b ∘ₒ (X.srad B r h).fiber = (Y.srad C r h).fiber ∘ₒ f a)
    (x y : ℝ) :
    f x ∘ₒ X.walk B x y = Y.walk C x y ∘ₒ f y := by
  have hx := le_max_left x y
  have hy := le_max_right x y
  apply (Hom.cancel_left (oy.srad_bijective C r hx).1).mp
  rw [← Hom.assoc, ← hf, Hom.assoc, ok.srad_walk B hx hy, hf,
    ← Hom.assoc, oy.srad_walk C hx hy]

/-- Compatibility with all radices. -/
theorem walk_srad (B : Box) (q : pr) {x x' y y' : ℝ}
    (hx : x ≤ x') (hy : y ≤ y') (he : x' - x = y' - y) :
    (X.srad B q hx).fiber ∘ₒ X.walk B x y =
    X.walk B x' y' ∘ₒ (X.srad B q hy).fiber := by
  let z := max x y
  let z' := z + (x' - x)
  have hz : z ≤ z' := by unfold z'; linarith
  have a : x ≤ z := le_max_left _ _
  have b : y ≤ z := le_max_right _ _
  have a' : x' ≤ z' := by unfold z'; linarith
  have b' : y' ≤ z' := by unfold z'; linarith
  apply (Hom.cancel_left (ok.srad_bijective B r a').1).mp
  rw [← Hom.assoc, ← AC.Bundle.Hom.comp_fiber,
    ok.srad_comm B q r hx a' a hz (by unfold z'; ring),
    AC.Bundle.Hom.comp_fiber, Hom.assoc, ok.srad_walk B a b]
  rw [← Hom.assoc, ok.srad_walk B a' b', ← AC.Bundle.Hom.comp_fiber,
    ← AC.Bundle.Hom.comp_fiber, ← ok.srad_comm B q r hy b' b hz (by unfold z'; linarith)]

theorem read_zero (U : X.Core B) : X.read B 0 U = U := by
  rw [read, ok.walk_self]
  exact Hom.id_dmap U

theorem walk_read (U : X.Core B) (x y : ℝ) :
    (X.walk B x y).dmap (X.read B x U) = X.read B y U := by
  rw [read, ← Hom.comp_dmap, ok.walk_comp, read]

theorem srad_read (U : X.Core B) (h : x ≤ y) :
    (X.srad B r h).fiber.dmap (X.read B y U) = X.read B x U := by
  rw [← X.walk_eq B h]
  exact ok.walk_read U y x

/-- Characterization of read families. -/
theorem read_unique (U : X.Core B) (Z : ∀ w, (X.slot B w).DCut)
    (h0 : U = Z 0)
    (h : ∀ {a b : ℝ} (hab : a ≤ b), (X.srad B r hab).fiber.dmap (Z b) = Z a)
    (w : ℝ) : X.read B w U = Z w := by
  rcases le_total w 0 with hw | hw
  · rw [read, X.walk_eq B hw, h0, h]
  · apply Hom.injective_dmap (ok.srad_dbijective B r hw).1
    rw [ok.srad_read, ok.read_zero, h, h0]

/-- Read as order isomorphism. -/
def readIso (B : Box) (w : ℝ) : X.Core B ≃o (X.slot B w).DCut :=
  (Iso.mk _ (ok.walk_bijective B 0 w)).dmapIso

theorem readIso_apply (w : ℝ) (U : X.Core B) :
    ok.readIso B w U = X.read B w U := rfl

theorem len_read (w : ℝ) (U : X.Core B) : len (X.read B w U) = len U :=
  Hom.len_dmap_of_injective (ok.walk_dbijective B 0 w).1 U

theorem read_le_read_iff (w : ℝ) {U W : X.Core B} :
    X.read B w U ≤ X.read B w W ↔ U ≤ W :=
  (ok.readIso B w).le_iff_le

theorem read_top (B : Box) (w : ℝ) :
    X.read B w ⊤ = ⊤ :=
  (ok.readIso B w).map_top

theorem read_inf (w : ℝ) (U W : X.Core B) :
    X.read B w (U ⊓ W) = X.read B w U ⊓ X.read B w W :=
  (ok.readIso B w).map_inf _ _

theorem read_iInf {ι : Sort*} (w : ℝ) (U : ι → X.Core B) :
    X.read B w (⨅ i, U i) = ⨅ i, X.read B w (U i) :=
  (ok.readIso B w).map_iInf U

theorem len_top_slot (B : Box) (w : ℝ) :
    len (⊤ : (X.slot B w).DCut) = X.rho * B.m :=
  DCut.len_top.trans (ok.slot_rank B w)

theorem total_core (B : Box) : total (X.Core B) = X.rho * B.m :=
  ok.len_top_slot B 0

section

variable (oy : Y.OK) (f : X.slotRad B ⟶ᴰ Y.slotRad C)
include oy

theorem walk_hom (x y : ℝ) :
    (f.app x).fiber ∘ₒ X.walk B x y = Y.walk C x y ∘ₒ (f.app y).fiber :=
  ok.walk_natural oy (fun w => (f.app w).fiber)
    (fun h => congrArg AC.Bundle.Hom.fiber (f.natural_rad r h)) x y

theorem read_hom_dmap (U : Y.Core C) (w : ℝ) :
    X.read B w ((f.app 0).fiber.dmap U) = (f.app w).fiber.dmap (Y.read C w U) := by
  rw [read, ← Hom.comp_dmap, ok.walk_hom oy f, Hom.comp_dmap, read]

theorem read_hom_dcomap (U : X.Core B) (w : ℝ) :
    Y.read C w ((f.app 0).fiber.dcomap U) = (f.app w).fiber.dcomap (X.read B w U) :=
  Hom.dmap_dcomap_eq_horiz (ok.walk_hom oy f 0 w).symm
    (oy.walk_dbijective C _ _).2 (ok.walk_dbijective B _ _).1 U

end

end OK

section

variable (X)

theorem read_bot (B : Box) (w : ℝ) :
    X.read B w ⊥ = ⊥ :=
  Hom.dmap_bot _

theorem read_sup (w : ℝ) (U W : X.Core B) :
    X.read B w (U ⊔ W) = X.read B w U ⊔ X.read B w W :=
  Hom.dmap_sup _ _ _

theorem read_iSup {ι : Sort*} (w : ℝ) (U : ι → X.Core B) :
    X.read B w (⨆ i, U i) = ⨆ i, X.read B w (U i) :=
  Hom.dmap_iSup _ U

theorem read_finset_sup {ι : Type*} (w : ℝ) (s : Finset ι) (U : ι → X.Core B) :
    X.read B w (s.sup U) = s.sup (fun i => X.read B w (U i)) :=
  Hom.dmap_finset_sup _ s U

/-- Include from a subbox. -/
def incl (h : C ≤ B) : X.Core C → X.Core B := (X.res h 0).fiber.dmap

variable (h : C ≤ B)

theorem incl_le_iff {U : X.Core C} {W : X.Core B} :
    X.incl h U ≤ W ↔ U ≤ X.rest h W :=
  Hom.dmap_le_iff_le_dcomap

theorem incl_mono : Monotone (X.incl h) :=
  Hom.dmap_mono _

theorem rest_mono : Monotone (X.rest h) :=
  Hom.dcomap_mono _

theorem incl_top : X.incl h ⊤ = X.part h := rfl

theorem incl_rest (U : X.Core B) :
    X.incl h (X.rest h U) = U ⊓ X.part h :=
  (Hom.dmap_dcomap _ U).trans (inf_comm _ _)

end

namespace OK

variable (ok : X.OK)
include ok

theorem incl_self (U : X.Core B) : X.incl (le_refl B) U = U := by
  rw [incl, ok.res_id]
  exact Hom.id_dmap U

theorem part_self (B : Box) : X.part (le_refl B) = ⊤ :=
  ok.incl_self _

theorem rest_self (U : X.Core B) : X.rest (le_refl B) U = U := by
  rw [rest, ok.res_id]
  exact Hom.id_dcomap U

section
variable (h : C ≤ B) (k : D ≤ C)

theorem incl_incl (U : X.Core D) :
    X.incl h (X.incl k U) = X.incl (k.trans h) U := by
  rw [incl, incl, ← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber, ok.res_comp, incl]

theorem rest_rest (U : X.Core B) :
    X.rest k (X.rest h U) = X.rest (k.trans h) U := by
  rw [rest, rest, ← Hom.comp_dcomap, ← AC.Bundle.Hom.comp_fiber, ok.res_comp, rest]

theorem incl_part : X.incl h (X.part k) = X.part (k.trans h) :=
  ok.incl_incl h k _

theorem part_mono : X.part (k.trans h) ≤ X.part h := by
  rw [← ok.incl_part h k, ← X.incl_top h]
  exact X.incl_mono h le_top

theorem read_rest (U : X.Core B) (w : ℝ) :
    X.read C w (X.rest h U) = (X.res h w).fiber.dcomap (X.read B w U) :=
  ok.read_hom_dcomap ok (ok.resHom h) U w

theorem read_incl (U : X.Core C) (w : ℝ) :
    X.read B w (X.incl h U) = (X.res h w).fiber.dmap (X.read C w U) :=
  ok.read_hom_dmap ok (ok.resHom h) U w

theorem read_part (w : ℝ) :
    X.read B w (X.part h) = (X.res h w).fiber.drange := by
  rw [← X.incl_top, ok.read_incl, ok.read_top, Hom.dmap_top]

end

end OK

theorem invariant_bot (X : Loom V p r) (B : Box) :
    X.Invariant (⊥ : X.Core B) where
  transport _ := by rw [read_bot, read_bot, Hom.dmap_bot]

theorem OK.invariant_top (ok : X.OK) (B : Box) :
    X.Invariant (⊤ : X.Core B) where
  transport h := by
    rw [ok.read_top, ok.read_top, Hom.dmap_top]
    exact Hom.drange_eq_top.mpr (ok.srad_dbijective B p h).2

namespace Invariant

variable {ι : Sort*} {U W : X.Core B}

theorem sup (hU : X.Invariant U) (hW : X.Invariant W) : X.Invariant (U ⊔ W) where
  transport _ := by rw [read_sup, Hom.dmap_sup, hU.transport, hW.transport, read_sup]

theorem inf (ok : X.OK) (hU : X.Invariant U) (hW : X.Invariant W) :
    X.Invariant (U ⊓ W) where
  transport h := by
    rw [ok.read_inf, Hom.dmap_inf_of_injective (ok.srad_dbijective B p h).1,
      hU.transport, hW.transport, ok.read_inf]

theorem iSup {u : ι → X.Core B} (h : ∀ i, X.Invariant (u i)) :
    X.Invariant (⨆ i, u i) where
  transport hab := by
    rw [read_iSup, Hom.dmap_iSup, read_iSup]
    exact iSup_congr fun i => (h i).transport hab

theorem iInf (ok : X.OK) {u : ι → X.Core B} (h : ∀ i, X.Invariant (u i)) :
    X.Invariant (⨅ i, u i) where
  transport hab := by
    let e := (Iso.mk _ (ok.srad_bijective B p hab)).dmapIso
    rw [ok.read_iInf, ok.read_iInf]
    exact (e.map_iInf _).trans (iInf_congr fun i => (h i).transport hab)

section

variable {Y : Loom V p r} (ok : X.OK) (oy : Y.OK)
  (f : X.slotRad B ⟶ᴰ Y.slotRad C)
include ok oy

theorem dmap {Z : Y.Core C} (h : Y.Invariant Z) :
    X.Invariant ((f.app 0).fiber.dmap Z) where
  transport hab := by
    rw [ok.read_hom_dmap oy f, ok.read_hom_dmap oy f, ← Hom.comp_dmap,
      ← AC.Bundle.Hom.comp_fiber, f.natural_rad p hab, AC.Bundle.Hom.comp_fiber,
      Hom.comp_dmap, h.transport]

theorem dcomap (h : X.Invariant U) :
    Y.Invariant ((f.app 0).fiber.dcomap U) where
  transport hab := by
    have sq := congrArg AC.Bundle.Hom.fiber (f.natural_rad p hab)
    rw [AC.Bundle.Hom.comp_fiber, AC.Bundle.Hom.comp_fiber] at sq
    rw [ok.read_hom_dcomap oy f, ok.read_hom_dcomap oy f,
      Hom.dmap_dcomap_eq_horiz sq.symm (oy.srad_dbijective C p hab).2
        (ok.srad_dbijective B p hab).1, h.transport]

end

theorem rest (ok : X.OK) (h : X.Invariant U) (e : C ≤ B) : X.Invariant (X.rest e U) :=
  h.dcomap ok ok (ok.resHom e)

theorem incl (ok : X.OK) (h : X.Invariant U) (e : B ≤ C) : X.Invariant (X.incl e U) :=
  h.dmap ok ok (ok.resHom e)

end Invariant

theorem OK.invariant_part (ok : X.OK) (h : C ≤ B) : X.Invariant (X.part h) :=
  (ok.invariant_top C).incl ok h

/-! ### Stable cuts -/

theorem OK.dgood_read_iff (ok : X.OK) (U : X.Core B) (w : ℝ) :
    (X.slot B w).DGood (X.read B w U) ↔ (X.slot B 0).DGood U := by
  have e {a b} (h : a ≤ b) :
      (X.slot B a).DGood (X.read B a U) ↔ (X.slot B b).DGood (X.read B b U) := by
    rw [← ok.srad_read U h]
    exact (X.srad B r h).good_comap_iff (ok.srad_bijective B r h).2
  conv_rhs => rw [← ok.read_zero U]
  exact (le_total w 0).elim e fun h => (e h).symm

theorem stable_bot (X : Loom V p r) (B : Box) :
    X.Stable (⊥ : X.Core B) :=
  ⟨X.invariant_bot B, (X.slot B 0).good_top⟩

theorem OK.stable_top (ok : X.OK) (B : Box) :
    X.Stable (⊤ : X.Core B) :=
  ⟨ok.invariant_top B, (X.slot B 0).good_bot⟩

namespace Stable

variable {U W : X.Core B}

theorem read (ok : X.OK) (h : X.Stable U) (w : ℝ) :
    (X.slot B w).DGood (X.read B w U) :=
  (ok.dgood_read_iff U w).mpr h.dgood

theorem sup (h : X.Stable U) (k : X.Stable W) : X.Stable (U ⊔ W) :=
  ⟨h.toInvariant.sup k.toInvariant, h.dgood.good.inf k.dgood.good⟩

theorem inf (ok : X.OK) (h : X.Stable U) (k : X.Stable W) : X.Stable (U ⊓ W) :=
  ⟨h.toInvariant.inf ok k.toInvariant, h.dgood.good.sup k.dgood.good⟩

theorem finset_sup {ι : Type*} {u : ι → X.Core B} (s : Finset ι)
    (h : ∀ i ∈ s, X.Stable (u i)) :
    X.Stable (s.sup u) :=
  Finset.sup_induction (X.stable_bot B) (fun _ hx _ hy => hx.sup hy) h

section
variable {Y : Loom V p r} (ok : X.OK) (oy : Y.OK)
  (f : X.slotRad B ⟶ᴰ Y.slotRad C)
include ok oy

theorem dmap {Z : Y.Core C} (h : Y.Stable Z) :
    X.Stable ((f.app 0).fiber.dmap Z) :=
  ⟨h.toInvariant.dmap ok oy f, h.dgood.good.comap (f.app 0)⟩

theorem dcomap (h : X.Stable U) :
    Y.Stable ((f.app 0).fiber.dcomap U) :=
  ⟨h.toInvariant.dcomap ok oy f, h.dgood.good.map (f.app 0)⟩

end

theorem rest (ok : X.OK) (h : X.Stable U) (e : C ≤ B) : X.Stable (X.rest e U) :=
  h.dcomap ok ok (ok.resHom e)

theorem incl (ok : X.OK) (h : X.Stable U) (e : B ≤ C) : X.Stable (X.incl e U) :=
  h.dmap ok ok (ok.resHom e)

end Stable

theorem OK.stable_part (ok : X.OK) (h : C ≤ B) : X.Stable (X.part h) :=
  (ok.stable_top C).incl ok h

end OAI.NumberTheory.BSD.C14.Loom
