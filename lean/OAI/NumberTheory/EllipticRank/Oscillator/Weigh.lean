module
public import OAI.NumberTheory.EllipticRank.Oscillator.Medoid

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Butterfly.Rig
open NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj} {n : ℕˢ}

/-- Cost compatible with joins, splitting and permutations. -/
structure Tariff (r : Rig n X) (c : X.Sub → G.R) : Prop where
  legal : Legal c
  lip : ∃ d, ∀ u v, c u ≤ c v + d * (u.leak v + v.leak u)
  sup u v : c (u ⊔ v) ≤ c u + c v
  split i u : c ((r.mask i).image u) + c ((r.mask i).dusk u) ≤ c u
  perm x u : c ((r.xorLane x).image u) ≤ c u

namespace Tariff

variable [Testable (Dice n)] {r : Rig n X} {c}
    (t : Tariff r c)
include t

theorem flap (A : Swatch (Dice n) X) (i) :
    ravg (fun x => c ((A.flap (r.mask i) (switch i)).val x)) ≤
      ravg (fun x => c (A.val x)) := by
  let f x := c ((r.mask i).image (A.val x))
  let g x := c ((r.mask i).dusk (A.val x))
  have : Legal c := t.legal
  have : Legal f := by unfold f; legal
  have : Legal g := by unfold g; legal
  calc
    _ ≤ ravg (fun x => f x + g (switch i x)) := lift_avg_le fun _ => t.sup ..
    _ = ravg (fun x => f x + g x) := spin (turn_inv _).bijective ..
    _ ≤ _ := lift_avg_le fun _ => t.split ..

/-- Cost of impression at most average cost. -/
theorem bound {A : Swatch (Dice n) X} {U}
    (h : r.Impression A U) : c U ≤ ravg (fun x => c (A.val x)) := by
  obtain ⟨a,w,rfl,g⟩ := h.path
  have : Legal c := t.legal
  have : Legal a := w.nice
  let B := r.fixup (a n)
  obtain ⟨d,j⟩ := t.lip
  calc
    _ ≤ ravg (fun x => c (B.val x)) + d * ((flat _ U).loss B + B.loss (flat _ U)) := by
        simp only [loss,flat_val]
        rw [← ravg_add (I:=Dice n),← ravg_mul, ← ravg_add (I:=Dice n),
          ← ravg_const (I:=Dice n) (c U)] <;> try legal
        exact lift_avg_le (fun _ => j ..)
    _ = ravg (fun x => c (B.val x)) := by rw [g.1,g.2,add_zero,mul_zero,add_zero]
    _ ≤ ravg (fun x => c ((a n).val x)) := lift_avg_le fun x => t.perm x _
    _ ≤ _ := Legal.descend (f:=fun i => ravg (fun x => c ((a i).val x)))
      (by legal) r.short fun i l => by rw [w.step i l]; exact t.flap ..

end Tariff
end OAI.NumberTheory.RankCircuits.Butterfly.Rig
