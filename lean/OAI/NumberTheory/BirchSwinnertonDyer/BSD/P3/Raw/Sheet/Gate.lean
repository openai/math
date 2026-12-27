module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Drawing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Twirl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinGlass

/-!
# Gate: portal comparison

Constructed separately in each cabin. The arch formula (glass)
identifies all versions, and proves the transport and coefficient
identities.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
open _root_.CategoryTheory CategoryTheory Opposite P4 Pin P2

variable {C : Context} {b : Cabin C}

variable (D : Sheet C)

private theorem seat_exists {a : Spokes} (h : Valid C a) :
    ∃ b : Cabin C, b.Covers D a :=
  (Cabin.eventually_covers D h).exists

open Classical in
noncomputable def gate (a : Spokes) (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) :
    D.wide a (A.obj.floe p n) ⟶ D.deck a A c p n :=
  if h : Valid C a then
    ((seat_exists D h).choose_spec.gantry A c p n).hom
  else 0

lemma gate_glass (a : Wheel C (.laur arch)) (A c p n) :
    (torch C arch).map (D.gate a.val A c p n) ≫ (D.drawing a A c p n).hom =
      D.aurora a A.obj p n := by
  rw [gate,dite_eq_left a.valid,glass]

variable {a : Spokes}

lemma gate_gantry (h : b.Covers D a) (A c p n) :
    D.gate a A c p n = (h.gantry A c p n).hom := by
  apply (torch C arch).map_injective
  rw [← cancel_mono (D.drawing ⟨a,h.valid.ok arch⟩ A c p n).hom,
    gate_glass (a := ⟨a,h.valid.ok arch⟩),glass ⟨a,h.valid.ok arch⟩]

lemma gate_fits (h : Valid C a) (A c p n) : (D.gate a A c p n).Fits 1 := by
  obtain ⟨_, k⟩ := seat_exists D h
  rw [gate_gantry D k]
  exact k.gantry_fits A c p n

lemma isIso_gate (h : Valid C a) (A c p n) : IsIso (D.gate a A c p n) := by
  obtain ⟨_, k⟩ := seat_exists D h
  rw [gate_gantry D k]
  infer_instance

lemma gate_inv_fits (h : Valid C a) (A c p n) :
    letI := D.isIso_gate h A c p n
    (inv (D.gate a A c p n)).Fits (Wide.Fee.shift (Cabin.debit A c p n)) := by
  let := D.isIso_gate h A c p n
  obtain ⟨_, k⟩ := seat_exists D h
  have e : inv (D.gate a A c p n) = (k.gantry A c p n).inv := by
    rw [← cancel_epi (D.gate a A c p n),IsIso.hom_inv_id,gate_gantry D k,Iso.hom_inv_id]
  rw [e]
  exact k.gantry_inv_fits A c p n

lemma gate_melt (h : Valid C a) (A : Primary) (c p)
    {n m : ℕ} (u : op n ⟶ op m) :
    D.gate a A c p n ≫ D.deckMelt a A c p u =
      D.coeff a (A.obj.thaw p u) ≫ D.gate a A c p m := by
  let x : Wheel C (.laur arch) := ⟨a,h.ok arch⟩
  apply (torch C arch).map_injective
  rw [Functor.map_comp,Functor.map_comp,← cancel_mono (D.drawing x A c p m).hom,
    Category.assoc,Category.assoc,drawing_melt D x,
    ← Category.assoc,gate_glass D x,gate_glass D x,aurora_thaw]
  rfl

lemma gate_map (h : Valid C a) {A B : Primary}
    (f : A.obj ⟶ B.obj) (c p n) :
    D.gate a A c p n ≫ D.deckMap (A := A) (B := B) a f c p n =
      D.coeff a (f.floe p n) ≫ D.gate a B c p n := by
  let x : Wheel C (.laur arch) := ⟨a,h.ok arch⟩
  apply (torch C arch).map_injective
  rw [Functor.map_comp,Functor.map_comp,← cancel_mono (D.drawing x B c p n).hom,
    Category.assoc,Category.assoc,drawing_floe D x,
    ← Category.assoc,gate_glass D x,gate_glass D x,aurora_floe]
  rfl

variable {D} {E : Sheet C} {s : Spokes} {c d : ℝ}

lemma gate_clear
    (h : Pass D E a s) (w : a.CanSwitch s c d)
    (A : Primary) (p n) (g : GQ)
    (e : MonoRise A.obj p n a s g) :
    D.gate a A c p n ≫ D.deckRes E a s A c d p n =
      D.shift E a s (A.obj.floe p n) ≫ E.coeff s ((A.obj.ice p n).spin g) ≫
      E.gate s A d p n := by
  let x : Wheel C (.laur arch) := ⟨a,h.src.ok arch⟩
  let y : Wheel C (.laur arch) := ⟨s,h.trg.ok arch⟩
  apply (torch C arch).map_injective
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,← cancel_mono (E.drawing y A d p n).hom,
    Category.assoc,Category.assoc,Category.assoc,
    drawing_res (a := x) (b := y) h A p n w e,← Category.assoc,gate_glass D x,gate_glass E y,
    aurora_move _ _ _ _ _ (a := x) (b := y) e,move_app]
  rfl

lemma gate_res
    (h : Pass D E a s) (r : a.root = s.root) (w : c ≤ d) (A p n) :
    D.gate a A c p n ≫ D.deckRes E a s A c d p n =
      D.shift E a s (A.obj.floe p n) ≫ E.gate s A d p n := by
  rw [gate_clear h ⟨fun _ => w, fun f => (f r).elim⟩ A p n 1,FRep.spin_one,coeff_id,
    Category.id_comp]
  intro z _
  rw [r,mul_inv_cancel]
  exact ⟨rfl,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
