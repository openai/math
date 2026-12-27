module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Triple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Loss


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat Filter

namespace RectModel.HasLawBelow

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
variable {w : RectModel L} {D E : Pole × Pole} {r : ℝ}
variable {P Q : Rx} {p q : Profile}

theorem vanish_sup (h : w.HasLawBelow r D)
    (hp : Continuous p) (hq : Continuous q) :
    w.vanish D (p ⊔ q) = w.vanish D p ⊓ w.vanish D q := by
  exact (fun _ : Continuous p => h.vanish_sup_right hq) hp

theorem kernel_absorb (h : w.HasLawBelow r D) (hn : 0 ≤ P.pins)
    (hp : P.Pinned) :
    w.kernel D P = w.vanish (D - P.pins) P.seam := by
  exact h.kernel_absorb_proof hn hp

theorem vanish_le_testOn (h : w.HasLawBelow r D) {X Y : Pole}
    (hp : Continuous p) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : p.Covers X Y) :
    w.vanish D p ≤ w.testOn D X Y := by
  exact h.vanish_le_testOn_proof hp hx hy hc

theorem vanish_upper (h : w.HasLawBelow r D)
    (hp0 : 0 ≤ p) (hp : p.Smooth) :
    size (w.vanish D p) ≤ r * ((D.1.width - p.mu)⁺ * (D.2.width - p.nu)⁺) := by
  exact h.vanish_upper_proof hp0 hp


/-- Loss on triples minus loss on the first coordinate, for an
anchor-only descent with pullback. Slots of the other two coordinates
are tested against the maximum. -/
theorem loss (h : w.HasLawBelow r E) (rise : AnchorRise D E)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Density)
    (hq0 : 0 ≤ Q) (hqp : Q.Pinned) (hq : Q.seam.Density)
    (hw : (P ⊔ Q).Wide D)
    {A B C : L} (ha : A ≤ w E) (hb : B ≤ w E) (hc : C ≤ w E)
    (hB : ∀ F, D ≤ F → F ≤ E → B ⊓ w F ≤ w.kernel F P)
    (hC : ∀ F, D ≤ F → F ≤ E → C ⊓ w F ≤ w.kernel F Q) :
    tripleSize A B C - size A - r * (P ⊔ Q).B E ≤
    tripleSize (A ⊓ w D) (B ⊓ w D) (C ⊓ w D) - size (A ⊓ w D) - r * (P ⊔ Q).B D := by
  exact h.loss_proof rise hp0 hpp hp hq0 hqp hq hw ha hb hc hB hC

theorem single_gain (h : w.HasLawBelow r E) (rise : AnchorRise D E)
    {A : L} (ha : A ≤ w E) (hp0 : 0 ≤ p) (hp : p.Density)
    (hpass : ∀ F, D ≤ F → F ≤ E → A ⊓ w F ≤ w.vanish F p)
    (hw : (Rx.ofSeam p).Wide D) :
    size A - r * (Rx.ofSeam p).B E ≤
    size (A ⊓ w D) - r * (Rx.ofSeam p).B D := by
  exact h.single_gain_proof rise ha hp0 hp hpass hw


theorem triple_gain (h : w.HasLawBelow r E) (rise : AnchorRise D E)
    {V : Pole} {l : Profile}
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Density)
    (hq0 : 0 ≤ Q) (hqp : Q.Pinned) (hq : Q.seam.Density)
    (hv : 0 ≤ V) (hvp : V.IsPin) (hd : P ⊓ Q = 0)
    (hl0 : 0 ≤ l) (hl : l.Density) (hql : Q.seam ⊓ l = 0)
    (hw : (P + Q + Rx.ofY V + Rx.ofSeam l).Wide D)
    {B C : L} (hb : B ≤ w E) (hc : C ≤ w E)
    (hB : ∀ F, D ≤ F → F ≤ E → B ⊓ w F ≤ w.kernel F (P + Rx.ofSeam l))
    (hC : ∀ F, D ≤ F → F ≤ E → C ⊓ w F ≤ w.kernel F Q) :
    tripleSize (w (E - (0,V))) B C - r * P.tripleB Q V (Rx.ofSeam l) E ≤
    tripleSize (w (D - (0,V))) (B ⊓ w D) (C ⊓ w D) - r * P.tripleB Q V (Rx.ofSeam l) D := by
  exact h.triple_gain_proof rise hp0 hpp hp hq0 hqp hq hv hvp hd hl0 hl hql hw hb hc hB hC

end RectModel.HasLawBelow


namespace PairSheet.HasLengths

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable {W : PairSheet C} {r : ℝ}
attribute [local instance 2000] Preorder.smallCategory
variable {p q : Profile} {P Q : Rx}

theorem vanish_sup (h : W.HasLengths r) (D) (hp : Continuous p) (hq : Continuous q) :
    W.vanish D (p ⊔ q) = W.vanish D p ⊓ W.vanish D q :=
  (h.law D).vanish_sup hp hq

theorem kernel_sup (h : W.HasLengths r) (D)
    (hp : Continuous P.seam) (hq : Continuous Q.seam) :
    W.kernel D (P ⊔ Q) = W.kernel D P ⊓ W.kernel D Q := by
  simp only [kernel_eq, Rx.seam_sup, Rx.pins_sup, lower_sup, h.vanish_sup D hp hq]
  ac_rfl

theorem kernel_add (h : W.HasLengths r) (D)
    (hp : Continuous P.seam) (hq : Continuous Q.seam) (hd : P ⊓ Q = 0) :
    W.kernel D (P + Q) = W.kernel D P ⊓ W.kernel D Q := by
  rw [← inf_add_sup, hd, zero_add, h.kernel_sup D hp hq]


theorem kernel_absorb (h : W.HasLengths r) (D)
    (hn : 0 ≤ P.pins) (hp : P.Pinned) :
    W.kernel D P =
      (W.vanish (D - P.pins) P.seam).push (W.incl (sub_le_self _ hn)) := by
  rw [W.vanish_push]
  exact (h.law D).kernel_absorb hn hp

theorem size_kernel_absorb (h : W.HasLengths r) (D)
    (hn : 0 ≤ P.pins) (hp : P.Pinned) :
    size (W.kernel D P) = size (W.vanish (D - P.pins) P.seam) := by
  rw [h.kernel_absorb D hn hp, W.vanish_push, W.size_model_vanish (sub_le_self _ hn)]

theorem vanish_le_testOn (h : W.HasLengths r) (D) {X Y : Pole}
    (hp : Continuous p) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : p.Covers X Y) :
    W.vanish D p ≤ W.testOn D X Y :=
  (h.law D).vanish_le_testOn hp hx hy hc

theorem vanish_upper (h : W.HasLengths r) (D)
    (hp0 : 0 ≤ p) (hp : p.Smooth) :
    size (W.vanish D p) ≤ r * ((D.1.width - p.mu)⁺ * (D.2.width - p.nu)⁺) :=
  (h.law D).vanish_upper hp0 hp


end PairSheet.HasLengths
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
