module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Release
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.StorageLiberate
import OAI.Probability.Langlands.Amal.Tuple.Filtered
import OAI.NumberTheory.Langlands.AF.ScalesBasic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Passive shells and padding

Shells represent passive tuples on an active unit. We conjugate
only *as tuples*; passive-coefficient word tests still transfer.
-/

open Probability.Langlands.Amal
open scoped Ac
variable {A B : Ac.{0}} [Tensor A] [Tensor B]
  {Ω T : Store.{0}} {W : Stock A Ω} {V : Stock B T} {Λ : Type}


/-- `f` represents the tuple `x`. -/
def Shell (f : Λ → Shelf W) (x : Tuple Λ A) : Prop :=
  (wrap f).Same (x.map W.F)

namespace Shell
variable {x : Tuple Λ A} {f : Λ → Shelf W}

theorem of_releases [Finite Λ] (h : Releases W) (f : Λ → Shelf W) :
    ∃ x, Shell f x := by
  let := Fintype.ofFinite Λ
  obtain ⟨L,e,k,p⟩ := h f
  exact ⟨⟨_,k⟩,e _,p⟩

theorem send (h : Shell f x) (g : Gate W V) :
    Shell (g.send ∘ f) (x.map g.j.toAF) := by
  obtain ⟨e,p⟩ := h
  refine ⟨(V.F.iso g.j.unit).trans (g.iso (X := tUnit A) (Y := x.obj) e),fun l => ?_⟩
  have E : f l ≫ₐ e.hom = e.hom ≫ₐ W.F.map (x.op l) := p l
  let a : W.arr (tUnit A) x.obj := e.hom
  change f l ≫ₐ a = a ≫ₐ _ at E
  change g.send (f l) ≫ₐ V.F.map g.j.unit.hom ≫ₐ g.map a =
    (_ ≫ₐ g.map a) ≫ₐ V.F.map (g.j.map (x.op l))
  rw [raₐ% g.send_unit, ← g.map_seq,E,g.map_seq,g.passive,Mor.seq_assoc]
  rfl

variable [Abel A] [Measured A] [W.Sound]

omit [Abel A] [Measured A] in
private theorem unit_len : len _ (W.F (tUnit A)) = 1 := W.len_eq _ |>.trans W.port.rank_unit

private theorem unit_iso (w : W.F.Scales 1) (Z : A) (h : len _ Z = 1) :
    Nonempty (IsoA (W.F (tUnit A)) (W.F Z)) :=
  Stock.Sound.rich (by rw [unit_len,w.len_eq,h])

theorem one (h : Shell f x) (w : W.F.Scales 1) : len _ x.obj = 1 :=
  (w.len_eq _).symm.trans ((Tuple.Same.len_eq h).symm.trans unit_len)

theorem pad (w : W.F.Scales 1) (x : Tuple Λ A) (hx : len _ x.obj = 1)
    (d : Ω.Region) (hd : Ω.Bank d) :
    ∃ f : Λ → Shelf W, Shell f x ∧ ∀ l, W.stored.Supports d (f l) := by
  obtain ⟨e,h⟩ := W.stored.exists_iso hd (unit_iso w _ hx).some
  refine ⟨fun l => e.hom ≫ₐ W.F.map (x.op l) ≫ₐ e.inv, ⟨e,fun l => ?_⟩,
    fun _ => h.seq ((W.stored.supports_passive d _).seq h.inv)⟩
  change (e.hom ≫ₐ W.F.map _ ≫ₐ e.inv) ≫ₐ e.hom = e.hom ≫ₐ W.F.map _
  rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]

theorem right (h : Shell f x) (w : W.F.Scales 1) (S : A) (hS : len _ S = 1) :
    Shell f (x.right S) := by
  obtain ⟨e⟩ := unit_iso w S hS
  refine Tuple.Same.trans h ⟨W.A.addIso e x.obj,fun l => ?_⟩
  change W.F.map (x.op l) ≫ₐ (W.A.addIso e _).hom = _ ≫ₐ W.F.map (x.op l ▷ₐ S)
  rw [← W.A.openR_passive e,Active.openR,IsoA.hom_inv_seq]

end Shell
namespace Shell
variable (g : Gate W V)
  {x : Tuple Λ B} {f : Λ → Shelf V}
  (e : IsoA (V.F (tUnit B)) (V.F x.obj))
  (p : ∀ l, f l ≫ₐ e.hom = e.hom ≫ₐ V.F.map (x.op l))

private def chair (X : B) : IsoA (V.F X) (V.F (x.obj ⊗ₒ X)) :=
  (V.F.iso (tLUnit X)).symm.trans (V.A.wrIso e X)

include p in
private theorem letter (X : B) (l : Λ) :
    action V (f l) X ≫ₐ (chair e X).hom =
      (chair e X).hom ≫ₐ V.F.map (x.op l ▷ₐ X) := by
  apply (V.F.map_isIso (tLUnit X).hom_isIso).cancel_left.mp
  have a : V.F.map (tLUnit X).hom ≫ₐ (chair e X).hom = V.A.wr e.hom X :=
    (V.F.iso (tLUnit X)).hom_inv_seq _
  rw [raₐ% into_action,a,raₐ% a, ← Active.wr_seq,p,Active.wr_seq,Active.wr_passive]

include p in
private theorem letters (X : B) (w : List Λ) :
    line V f X w ≫ₐ (chair e X).hom =
      (chair e X).hom ≫ₐ V.F.map (x.word w ▷ₐ X) := by
  induction w with
  | nil =>
    rw [line_nil,Tuple.word,tMap_aid,AF.map_aid,Mor.seq_aid,Mor.aid_seq]
  | cons _ _ ih =>
    rw [line_cons,Mor.seq_assoc,ih,raₐ% letter e p,Tuple.word,wr_seq,AF.map_seq]

private theorem leg {X Y : B} (k : Mor X Y) :
    V.F.map k ≫ₐ (chair e Y).hom =
      (chair e X).hom ≫ₐ V.F.map (x.obj ◁ₐ k) := by
  apply (V.F.map_isIso (tLUnit X).hom_isIso).cancel_left.mp
  have a (X) : V.F.map (tLUnit X).hom ≫ₐ (chair e X).hom = V.A.wr e.hom X :=
    (V.F.iso (tLUnit X)).hom_inv_seq _
  rw [← raₐ% AF.map_seq, ← tLUnit_nat,AF.map_seq,Mor.seq_assoc,a,raₐ% a,Active.wr_natural]

theorem test [Abel B] [Measured B] (v : V.F.Scales 1)
    (h : Shell f x) {I : Type} [Fintype I] (w : I → List Λ)
    {X Y : A} (k : I → Mor X Y) :
    (len V.C).rk (g.run f w (fun i => W.F.map (k i))) = (len B).rk (x.test g.j w k) := by
  obtain ⟨e,p⟩ := h
  let e' : IsoA (V.F (tUnit B)) (V.F x.obj) := e
  rw [← v.rk_eq]
  apply rk_square _ _ (chair e' (g.j X)) (chair e' (g.j Y))
  rw [Gate.run,Tuple.test,AF.map_sum,Mor.sum_seq,Mor.seq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.passive,Mor.seq_assoc,leg,
    raₐ% letters (f := f) e' (fun l => p l), ← AF.map_seq, wr_seq_wl]

theorem test_base [Abel A] [Measured A] [Abel B] [Measured B] [W.Sound] [V.Sound]
    (u : W.F.Scales 1) (v : V.F.Scales 1)
    {y : Tuple Λ A} {a : Λ → Shelf W} (ha : Shell a y)
    (h : Shell f (y.map g.j.toAF)) {I : Type} [Fintype I] (w : I → List Λ)
    {X Y : A} (k : I → Mor X Y) :
    (len V.C).rk (g.run f w (fun i => W.F.map (k i))) =
      (len A).rk (y.test (.id A) w k) := by
  let i := Gate.ofFuse (Stock.Fuse.id W)
  rw [h.test g v, ← (ha.send g).test g v]
  change (len _).rk ((i.seq g).run (fun l => g.send (a l)) w (fun j => W.F.map (k j))) = _
  rw [← i.map_run,g.map_rank]
  exact ha.test i u w k

end Shell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
