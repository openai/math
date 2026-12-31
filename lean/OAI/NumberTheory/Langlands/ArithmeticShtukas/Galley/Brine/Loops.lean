module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Salt
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Calculus of looping annual arrows

Endpoint adapters to spool arrows. To make equality checks by expansion
easy (mainly when arrows/wires are totalized outside short cases).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Brine
open Filter LatticeModifications
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U}

abbrev Bundle (x : Brine K S U) := ∀ i, (x.B i).N

abbrev Thin (a b : x.Bundle) := ∀ i, Mor (a i) (b i)
abbrev Thick (a b : x.Bundle) := ∀ i, (x.B i).Arr (a i) (b i)

variable {a b c : x.Bundle} {X Y Z : x.Spool}

open Classical in
def coil (X Y : x.Spool) (f : Thin a b) : Mor X Y :=
  if ha : a = X.1 then if hb : b = Y.1 then
    ⟨show Thin X.1 Y.1 from ha ▸ hb ▸ f⟩ else 0 else 0

open Classical in
def loop (X Y : x.Spool) (f : Thick a b) : x.Ws.arr X Y :=
  if ha : a = X.1 then if hb : b = Y.1 then
    x.cast X Y (show Thick X.1 Y.1 from ha ▸ hb ▸ f) else 0 else 0

def Shows (f : x.Ws.arr X Y) (g : Thick a b) : Prop :=
  X.1 = a ∧ Y.1 = b ∧ loop X Y g = f

set_option backward.isDefEq.respectTransparency.types false in
theorem shows_iff (f : x.Ws.arr X Y) (g : Thick X.1 Y.1) :
    Shows f g ↔ x.cast X Y g = f := by simp [Shows, loop]

theorem shows_loop (ha : X.1 = a) (hb : Y.1 = b) (g : Thick a b) :
    Shows (loop X Y g) g := ⟨ha, hb, rfl⟩

theorem shows_wire (f : Mor X Y) :
    Shows (x.Ws.F.map f) (Bench.Thread.wire f) :=
  (shows_iff ..).mpr (x.cast_wire X Y f)

set_option backward.isDefEq.respectTransparency.types false in
theorem shows_coil (ha : X.1 = a) (hb : Y.1 = b) (g : Thin a b) :
    Shows (x.Ws.F.map (coil X Y g)) (fun i => (x.B i).F.map (g i)) := by
  subst a b
  simp only [coil]
  exact shows_wire ⟨g⟩

namespace Shows
variable {f : x.Ws.arr X Y} {g : Thick a b}

theorem congr (h : Shows f g) {g' : Thick a b} (e : ∀ᶠ i in U.f, g i = g' i) :
    Shows f g' := by
  obtain rfl := h.1
  obtain rfl := h.2.1
  rw [shows_iff] at h ⊢
  exact (ULPlan.map_congr_ae x.deck _ _ e).symm.trans h

theorem eq (h : Shows f g) {f' : x.Ws.arr X Y} {g' : Thick a b} (h' : Shows f' g')
    (e : ∀ᶠ i in U.f, g i = g' i) :
    f = f' := (h.congr e).2.2.symm.trans h'.2.2

theorem seq (h : Shows f g) {f' : x.Ws.arr Y Z} {g' : Thick b c} (h' : Shows f' g') :
    Shows (f ≫ₐ f') (fun i => g i ≫ₐ g' i) := by
  obtain rfl := h.1
  obtain rfl := h.2.1
  obtain rfl := h'.2.1
  rw [shows_iff] at h h' ⊢
  rw [←h, ←h', ← x.cast_seq]

theorem move (h : Shows f g) (m : I → S.Move) :
    Shows (x.Ws.stored.move (U.cls m) f) (fun i => (x.B i).s.move (m i) (g i)) := by
  obtain rfl := h.1
  obtain rfl := h.2.1
  rw [shows_iff] at h ⊢
  rw [←h, x.cast_move]

theorem supports (h : Shows f g) (t : I → S.Region)
    (e : ∀ᶠ i in U.f, (x.B i).s.Supports (t i) (g i)) :
    x.Ws.stored.Supports (U.cls t) f := by
  obtain rfl := h.1
  obtain rfl := h.2.1
  rw [← (shows_iff ..).mp h]
  exact x.supports_cast _ _ _ _ e

theorem wl (h : Shows f g) (e : Z.1 = c) :
    Shows (x.Ws.A.wl Z f) (fun i => (x.B i).A.wl (c i) (g i)) := by
  obtain rfl := h.1
  obtain rfl := h.2.1
  subst c
  rw [shows_iff] at h ⊢
  rw [←h, x.cast_wl]

theorem wr (h : Shows f g) (e : Z.1 = c) :
    Shows (x.Ws.A.wr f Z) (fun i => (x.B i).A.wr (g i) (c i)) := by
  obtain rfl := h.1
  obtain rfl := h.2.1
  subst c
  rw [shows_iff] at h ⊢
  rw [←h, x.cast_wr]

end Shows

theorem shows_assoc (e : X.1 = a) (e' : Y.1 = b) (e'' : Z.1 = c) :
    Shows (x.Ws.F.map (tAssoc X Y Z).hom)
      (fun i => (x.B i).F.map (tAssoc (a i) (b i) (c i)).hom) := by
  subst a b c
  exact shows_wire (tAssoc X Y Z).hom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Brine
