module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Accounting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# Cost of tail comparisons in a slice

DecayLemmas gives that for tails with `Decay`, in comparison at
any fixed twist, the total amount of the cone goes to zero.
The criterion `Decay` is extension stable, and so we need
only verify it for the coefficient layers. In fact it suffices
to check it for the scalar tests (in raw entropy) certified
by `priced_mat`, with no translate (all twists).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal

namespace BSD.P4.Sense
open P2 SharedCat P3 Patch Selvage
open scoped SharedCat.Cut
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Fintype I] [LinearOrder I]
variable {κ : Type*} {l : Filter κ}

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C] {L : Len C ℝ≥0∞} {c : κ → Cut T}

private lemma decay_stable :
    ExtStable (fun X : Sh I T C => Decay L (RΓ X) c l) := by
  constructor
  · intro X h d
    refine tendsto_const_nhds.congr (fun t => (amount_zero L ?_).symm)
    exact fun n => (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr
      ((extStable_slot ..).zero h)
  · intro X Y Z f g s hx hz d
    have lim := (hx d).add (hz d)
    rw [zero_add] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => zero_le) (fun t => ?_)
    let F := slotFormal [c t]
    exact amount_les₂ L (((s.mapRΓ.map
      ((Functor.whiskeringLeft ..).obj (F.shifts.obj (d + (c t).val)))).map
        F.cell.totalFunctor).les)


private lemma decay_translate {X : Sh I T C} (h : Decay L (RΓ X) c l) (e : T) :
    Decay L (RΓ (Sat.translate e ⋙ X)) c l := by
  intro d
  refine (h (d+e)).congr (fun t => ?_)
  rw [amount_iso L (slot_translate X _ _ e).some, add_right_comm d e]

end

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p I)
variable {c : κ → Cut (SBase p I)}

private lemma pull_decay {X : Sh I (SBase p I) (Obj S.P)}
    (h : Decay (LengthInf.std _) (RΓ ((Sh.push S.apply).obj X)) c l) :
    Decay S.len (RΓ X) c l := by
  intro d
  have hu := ENNReal.ofReal_pos.mpr (Realization.eyeUnit_pos p S.n)
  have lim := ENNReal.Tendsto.div_const (h d) (.inr hu.ne')
  rw [ENNReal.zero_div] at lim
  refine lim.congr (fun t => ?_)
  unfold amount
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun n => congrArg (· * _) ((LengthInf.std _).len_iso
    (slot_push S.apply X _ _ n).some)

public lemma decay_of_priced (x : Wrd I) (u : I → Leg)
    (test : ∀ (E : Lens S.P) (b : ℝ), Priced (E.view S.mat) (LocalLen.weigh S.apply) b →
      Decay (LengthInf.std _) (RΓ ((Sh.push S.apply).obj (E.view S.mat))) c l) :
    Decay S.len (RΓ (S.slice x u)) c l := by
  refine S.till_induction (LocalLen.weigh S.apply)
    (fun E => Decay S.len (RΓ (E.view (S.slice x u))) c l)
    (fun E he ok => S.lens_extension x u he _ decay_stable (fun _ _ =>
      decay_translate (S.pull_decay (test E _ (S.priced_mat _ E ok))) _))
    (fun s => decay_stable.step (Lens.viewNatSES s (S.flat_slice x u))) (Lens.clear _) ?_
  show elen (S.apply.obj ((reps _).obj (vunit S.P))) ≠ ∞
  intro h
  have z := S.len_unit
  rw [len_eq, h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at z
  split at z <;> simp at z

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
