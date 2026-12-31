module

public import OAI.NumberTheory.Langlands.Fock.Slots.SlotCoat
public import OAI.NumberTheory.Langlands.SlotNet

/-! Strand to lobby, through the wardrobe. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory DG Probe

set_option backward.isDefEq.lazyProjDelta false

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]

section

theorem enhances_af (f : Enh A B) : Enhances f.af.trio :=
  ⟨f, ⟨Iso.refl _⟩⟩

variable (g : Bia A B C)

theorem trio_left (X) : g.biaf.trio.obj X = (g.left X).h := by
  rw [BiAF.trio_obj, Bia.biaf_left]
  rfl

theorem enhances_left (X) : Enhances (g.biaf.trio.obj X) := by
  rw [BiAF.trio_obj, Bia.biaf_left]
  exact enhances_af _

theorem enhances_right (Y) : Enhances (g.biaf.trio.flip.obj Y) := by
  rw [BiAF.trio_flip_obj, Bia.biaf_right]
  exact enhances_af _

theorem product_biaf {P : Price A.triCat} {Q : Price B.triCat} {R : Price C.triCat}
    (h : P.Product Q R g.tri) : P.Product Q R g.biaf.trio where
  left Y := by
    rw [BiAF.trio_flip_obj, Bia.biaf_right]
    exact h.left Y
  right X := by
    rw [BiAF.trio_obj, Bia.biaf_left]
    exact h.right X
  charge := h.charge
  ge := h.ge
  low := h.low

end

variable {Λ : Type} [PricingAPI]

namespace Slots

variable (δ : Dial) {P : Val A} {Q : Val B}

theorem tensor (g : Bia A B B) (h : P.1.Product Q.1 Q.1 g.tri) :
    (net δ A).Tensor (net δ B) (net δ B) P Q Q
      (Wardrobe.binary (coil (axis δ) g)) where
  left e := enhances_right (spin _ g e)
  right e := enhances_left (spin _ g e)
  left_square p q a b Y x X :=
    ⟨eqToIso (tap_left (axis δ) g p q a b (corner δ.d x) X Y)⟩
  right_square p q a b X x Y :=
    ⟨eqToIso (tap_right (axis δ) g p q a b (corner δ.d x) X Y)⟩
  base := by
    change P.1.Product Q.1 Q.1 (origin (coil (axis δ) g)).trio
    rw [coil_base]
    exact product_biaf g h

theorem projector [FrontAPI] {π : Enh B (axis δ ⤇ A)}
    (f : Λ → Strand π) (h : Q.1.Display (after δ A P) π.af.trio) (i) :
    (net δ B).Projector (net δ A) Q P i ((coat f).projection i) where
  enhances a := enhances_af (castAt π a)
  square a c d b x X := ⟨eqToIso (tap_cast π a b c d (corner δ.d x) X)⟩
  base := by
    change Q.1.Display (((net δ A).edge (fresh i)).run P Complex.I).1
      (castAt π (fresh i)).af.trio
    rw [net_fresh, cast_fresh]
    exact h

end Slots

open Slots

namespace Strand

variable (δ : Dial) {π : Enh B (axis δ ⤇ A)}
    (P : Val A) (Q : Val B) (f : Λ → Strand π) (L : Labels Λ)

/-- Priced strands, using a scaled probe price. -/
structure Fitted : Prop where
  sturdy : Sturdy f L
  passive : P.1.Passive
  project : Q.1.Display (after δ A P) π.af.trio
  prod (l) : P.1.Product P.1 P.1 (f l).prod.tri
  act (l) : P.1.Product Q.1 Q.1 (f l).act.tri

abbrev baseOps (l : Λ) := (f l).act.biaf

variable {δ P Q f L} [FrontAPI] (h : Fitted δ P Q f L)

include h

theorem Fitted.ready : (coat f).Ready L (net δ A) (net δ B) P Q where
  passive := h.passive
  project := projector δ f h.project
  prod l := tensor δ _ (h.prod l)
  act l := tensor δ _ (h.act l)
  good := coat_good f L h.sturdy

theorem Fitted.pair [WardrobeLaw] :
    ∀ r : Roll P.1 Q.1 Q.1 (baseOps δ f L.pair), (lobby (baseOps δ f) L.pair r).Pairable := by
  have e : (coat f).base = baseOps δ f := coat_base f
  rw [← e]
  exact WardrobeLaw.pair h.ready

end Strand
end OAI.NumberTheory.Langlands.Fock
