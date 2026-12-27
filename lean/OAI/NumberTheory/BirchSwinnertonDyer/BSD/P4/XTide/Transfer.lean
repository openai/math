module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Step readings via interpolation
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open BSD.Depth BSD.P3.Vol

variable [CostCat C]

variable {I : Type} {h : V → ℝ} {u : I → ℝ} {c : ℝ}

variable {X : I → XTide v C} {L : I → DSeq C}
    (D : Divisible h u c X) {q r : I → ℝ}

include D

/-- On any realized Betti tail, interpolation returns the step
reading with values in an actual section object at the origin.
Its class is the desired layer reading. The weight estimate here
does not require any norms fixed on the layer. -/
theorem lift_read (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    {A : ∀ i, (X i).toTide.Atlas}
    (H : FlexStep (tameSys C) h u A)
    {a} (ma : SmallPole h u a) (hq : High X q a) (hr : High X r a)
    {d : I → ℤ} (eq : ∀ i, -(a i v) = d i)
    (t : ∀ i, Table (.tail (r i) (-(a i v))) (X i) (L i))
    (rich : Read.Rich (weightSys C) u (fun i => (t i).book h)) :
    ∃ g : ∀ i, (L i).prop ⟶ (DSeq.single (d i) (((X i).X (r i)).E (a i))).prop,
      PWt u (fun i => label c (r i)) 0 (fun i => (g i).mat) ∧
      ∀ i p, Read.Pairing ((t i).col p) ((g i).mat ())
        (((X i).normalized (D.regular i) ((A i).step (hqr i)) (hq i) (hr i)).atE
          _ p.high) := by
  have rate := budget_rate mr (ma.eval (fun _ => v)).neg c
  let F i := (X i).normalized (D.regular i) ((A i).step (hqr i)) (hq i) (hr i)
  have G : Read.Gradated (weightSys C) u (fun i => -(a i v)) (fun i => budget c (r i))
      (fun i => (t i).book h) (fun i _ p => (F i).atE _ p.high) := by
    refine Table.gradated t _ D.tame ?_ ?_
    · intro J w e me n m mn mm nm p q mp mq l
      simp only [Accord,Page.move, Category.assoc]
      simp
      exact ScaledWeight.zero
    · intro J w e me n mn p mp l
      obtain ⟨fp,bp⟩ := Page.ht_poly.mp mp
      apply ((D.reindex e me).norm_cost (me.trans (mq.comp _)) (me.trans (mr.comp _))
        (fun _ => hqr _) ((ma.comp _).mono me) bp (fun _ => hq _) (fun _ => hr _)
        (fun j => neg_le_neg_iff.mp (p j).starts) ((H.reindex e).mono me)
        fp (fun j => (p j).t.property) (fun j => (p j).high)).of_le
      intro j
      refine le_trans ?_ (Read.decay_anti (budget_pos ..).le (l j))
      rw [Read.decay_of_ge (p j).starts]
      apply le_of_eq; ring
  obtain ⟨f,mf,read⟩ := rich.interpolate (B := fun i => (t i).book h)
    (F := fun i p => (F i).atE _ p.high) rate
    (fun e me n mn => G e me n mn n mn (fun _ => le_rfl))
  have m := pwt_row (d := d) (r := f) rich.format (regular mr c)
    (by simp only [label,Label.s_single,neg_zero,Real.exp_zero, one_mul,← eq]; exact mf)
  exact ⟨fun i => ⟨_,_,(),m.pbound i⟩, m, read⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
