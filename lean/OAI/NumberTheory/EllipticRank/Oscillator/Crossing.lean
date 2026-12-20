module
public import OAI.NumberTheory.EllipticRank.Oscillator.Pliable
public import OAI.NumberTheory.EllipticRank.Oscillator.Medoid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly.Rig
open NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx ky kz : Sig G} {C : HX G kx} {D : HX G ky} {E : HX G kz}
  {X : C.Obj} {Y : D.Obj} {Z : E.Obj} {n : ℕˢ}

/-- Cut maps matching both masks and permutations. -/
structure Crossing (r : Rig n X) (s : Rig n Y) (f : CutMap X Z) (g : CutMap Y Z) : Prop where
  left : f.Gentle
  right : g.Gentle
  mask i : ∃ q, f.Sync (r.mask i) q ∧ g.Sync (s.mask i) q
  lane x : ∃ q : Z.End, (∀ U, f ((r.xorLane x).image U) = q.image (f U)) ∧
    (∀ V, g ((s.xorLane x).image V) = q.image (g V))

namespace Crossing

variable {r : Rig n X} {s : Rig n Y} {f : CutMap X Z} {g : CutMap Y Z}
    (c : Crossing r s f g)
include c

theorem swap : Crossing s r g f :=
  ⟨c.right,c.left,fun i => (c.mask i).imp fun _ => And.symm,
    fun i => (c.lane i).imp fun _ => And.symm⟩

variable [Testable (Dice n)] {A : Swatch (Dice n) X} {B : Swatch (Dice n) Y} {U V}
    (h : r.Impression A U) (k : s.Impression B V)
include h k

theorem leak_le :
    (f U).leak (g V) ≤ (f.forward A).loss (g.forward B) := by
  obtain ⟨a,wa,rfl,la⟩ := h.path
  obtain ⟨b,wb,rfl,lb⟩ := k.path

  have : Legal a := wa.nice
  have : Legal b := wb.nice
  calc
    _ = (f.forward (r.fixup (a n))).loss (g.forward (s.fixup (b n))) := by
        rw [(c.left.like la).loss (c.right.like lb)]
        exact (flat_loss (I:=Dice n) (f U) (g V)).symm
    _ ≤ (f.forward (a n)).loss (g.forward (b n)) := by
        simp only [loss,CutMap.forward,fixup_val]
        refine lift_avg_le fun i => ?_
        obtain ⟨_,t,u⟩ := c.lane i
        rw [t,u]
        exact Hom.leak_image_le ..
    _ ≤ _ := Legal.descend (f:=fun i => (f.forward (a i)).loss (g.forward (b i)))
      (by legal) r.short fun i w => by
        obtain ⟨_,p,q⟩ := c.mask i
        rw [wa.step i w,wb.step i w]
        have inv : Function.Involutive (switch i : Dice n ⟶ᵢ Dice n) := turn_inv _
        rw [(p.flap c.left (wa.shaded h.shade w.le i) inv).loss
            (q.flap c.right (wb.shaded k.shade w.le i) inv)]
        exact flap_loss_le _ _ p.hot inv.bijective

/-- Agreement of inputs in the target gives agreement of impressions there. -/
theorem agree (e : ∀ i, f (A.val i) = g (B.val i)) : f U = g V := by
  have l : f.forward A = g.forward B := Swatch.ext e
  have a := c.leak_le h k
  have b := c.swap.leak_le k h
  rw [l,loss_self] at a b
  exact le_antisymm (Sub.leak_eq_zero.mp (le_antisymm a (Sub.leak_nonneg ..)))
    (Sub.leak_eq_zero.mp (le_antisymm b (Sub.leak_nonneg ..)))

end Crossing
end OAI.NumberTheory.RankCircuits.Butterfly.Rig
