module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sailing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PilotSplit

/-!
# Matching transport to scalar windows

A pilot on a walkable crossing agrees with the walk, in every window,
in every spy. The row form is the error term of `Crew.Match`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Surf Patch _root_.CategoryTheory CategoryTheory Limits LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (SBase p I))} {rs : List (Cut (STw p I))}
variable {x y i : I} {E D : Cut Seam}

variable {S} {r : Crossing I} {bg : Option (Wrd I)} {d : Cut (SBase p I)}
variable {l : I → Leg} {s t u v : SBase p I}


variable {f : S.Crew r bg E d} (w : r.Paid E d)

include w
open WZone in
lemma Pilots.matching (hf : Pilots f) : f.Match := by
  obtain ⟨F,hF⟩ := r.color_level p S.n
  induction h : (edgeColors F E).ncard using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hs : (edgeColors F E).Subsingleton
    · by_cases he : ∃ z, 0 < E.val z
      · obtain ⟨z,hz⟩ := he
        have hh : r.Solid E (r.color p S.n z.g) :=
          fun u hu => hF (hs ⟨u,hu,rfl⟩ ⟨z,hz,rfl⟩)
        exact hf.match_solid w hh
      · have hh : r.Solid E (r.color p S.n 1) := fun z hz => False.elim (he ⟨z,hz⟩)
        exact hf.match_solid w hh
    · obtain ⟨a,b,e,hap,ha,hb⟩ := splitEdge hs
      rw [h] at ha hb
      have ae : a ≤ E := le_self_add.trans e.le
      have be : b ≤ E := le_add_self.trans e.le
      exact f.match_pair w e hap (ih _ ha (w.restrict ae) (hf.restrict ae) rfl)
        (ih _ hb (w.restrict be) (hf.restrict be) rfl)

variable (c : S.Channel r.x r.y E ps) (ψ : S.Spy r.both (bg.getD 1) l)

/-- Reading a transported row against a spy. -/
lemma Pilots.row (hf : Pilots f) (i)
    (su : s + d.val ≤ u) (ut : u + ψ.cost ≤ t)
    (sv : s + ψ.cost ≤ v) (vt : v + d.val ≤ t) :
    f.move c l su ≫ ((c.whiteY bg).π i).app _ ≫ ψ.watch c.harbor ut =
      ∑ k, ((c.whiteX bg).π k).app (atLeg l s) ≫ ψ.watch c.harbor sv ≫
        (S.route r E ps d i k).app _ _ vt := by
  have h := hf.matching w c ψ i ((add_assoc ..).ge.trans ((add_le_add_left su _).trans ut))
  rw [Crew.sound_eq _ _ _ _ su ut sv vt, sub_eq_zero] at h
  exact h

lemma Pilots.entry (hf : Pilots f) (i j)
    (su : s + d.val ≤ u) (ut : u + ψ.cost ≤ t)
    (sv : s + ψ.cost ≤ v) (vt : v + d.val ≤ t) :
    ((c.whiteX bg).ι j).app _ ≫
      f.move c l su ≫ ((c.whiteY bg).π i).app _ ≫ ψ.watch c.harbor ut =
    ψ.watch c.harbor sv ≫ (S.route r E ps d i j).app _ _ vt := by
  rw [hf.row w c ψ i su ut sv vt, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc, ← NatTrans.comp_app, Parts.ι_π]
    simp
  · intro k _ hk
    rw [← Category.assoc, ← NatTrans.comp_app, Parts.ι_π_ne _ (Ne.symm hk)]
    simp
  · simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
