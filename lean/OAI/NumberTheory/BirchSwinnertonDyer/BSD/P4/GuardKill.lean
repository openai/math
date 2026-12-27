module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCalc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Entails
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reveal.Reveal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Spot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Anchoring window coordinates by shorter kills

Transport across the mod-p filtration first: if a slot is killed on the scalar,
a **multiple** kills on the modified. Then invoke simultaneous revelation to
get a literal guard zero in stable situations.
"Anchor" here refers generally to pinning down via a unary kill;
it need not be a cut on the time axis.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD P2 P3 Patch SharedCat
open scoped BSD.SharedCat.Cut

namespace BSD.P4

section

open QSlot
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {ps : List (Cut T)}

/-- A right-exact argument; doesn't require slot regularity. -/
private lemma combine {X Y Z : T ⥤ C} {i : X ⟶ Y} {p : Y ⟶ Z} {a b : Cut T}
    (h : IsSES i p) (hx : Killed (QSlot X ps) a) (hz : Killed (QSlot Z ps) b) :
    Killed (QSlot Y ps) (a+b) := by
  intro t
  let f := (π Y ps).app (t-a) ≫ inc (QSlot Y ps) a t
  have hf : i.app (t-a) ≫ f = 0 := by
    rw [← Category.assoc, ← π_map_app, Category.assoc, ← (map ps i).naturality,
      ← inc, hx, zero_comp, comp_zero]
  let g := (h.app (t-a)).desc f hf
  have he : p.app (t-a) ≫ g = f := (h.app _).g_desc _ _
  have hg : Kills Z ps g := by
    intro q hq
    have := (h.app (t-a-q)).epi
    rw [← cancel_epi (p.app (t-a-q)), ← p.naturality_assoc, he]
    rw [← Category.assoc, ← inc, π_kills Y ps _ q hq, zero_comp, comp_zero]
  have ht : t - (a+b : Cut T).val + b.val ≤ t-a := by
    change t - (a.val + b) + _ ≤ _; rw [← sub_sub, sub_add_cancel]
  let j := homOfLE ((le_add_of_nonneg_right b.2).trans ht)
  rw [show inc _ (a+b) t = _ from (QSlot Y ps).map_comp j (homOfLE (sub_le_self _ a.2)),
    ← cancel_epi ((π Y ps).app _), ← (π Y ps).naturality_assoc]
  change Y.map j ≫ f = _
  rw [← he, p.naturality_assoc, ← π_desc Z ps g hg, (π Z ps).naturality_assoc,
    hz.eq_zero j ht, zero_comp, comp_zero, comp_zero, comp_zero]

private lemma stable (g : Cut T) : Sense.ExtStable (fun X : T ⥤ C =>
    ∃ n : ℕ, Killed (QSlot X ps) (n • g)) where
  zero {X} h := by
    refine ⟨0, (show Killed X _ from fun t =>
      (((evaluation T C).obj t).map_isZero h).eq_of_tgt _ _).of_epi (π X ps)⟩
  step h := by
    rintro ⟨m,x⟩ ⟨n,z⟩
    exact ⟨m+n, by rw [add_nsmul]; exact combine h x z⟩

end

public section

namespace Sense

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
@[expose] noncomputable def winPole (p : Nat.Primes) (x : NNReal := 1) : Cut (RefinedPole p) :=
  ⟨RefinedPole.exponent p x, (map_zero (RefinedPole.exponent p)).symm.le.trans
    ((RefinedPole.exponent p).monotone' x.coe_nonneg)⟩

variable {ps : List (Cut (SBase p I))} {g : Cut (SBase p I)}
variable (x : Wrd I) (l : I → Leg)

/-- A multiple kills, by filtration. -/
theorem power_kill (hg : QSlot.Killed (QSlot S.mat ps) g) :
    ∃ n : ℕ, QSlot.Killed (QSlot (S.slice x l) ps) (n • g) := by
  refine S.entails x l _ (stable g) fun E r _ => ⟨1, ?_⟩
  rw [one_nsmul]
  let i := TMap.translate (Twist.rectangle (S := Seam) r)
  refine QSlot.Killed.of_iso ?_ (QSlot.reindex (E.view S.mat) ps i).symm
  rw [show ps.map i.cut = ps from List.map_id _]
  apply QSlot.Killed.reindex
  exact (hg.map _).of_iso (asIso (QSlot.comparison S.mat ps
    ((Functor.whiskeringRight _ _ _).obj E.pre))).symm

theorem separate (r : Cut (RefinedPole p)) :
    ∃ a b : Cut (RefinedPole p), a + b = r ∧ a.val.away = 0 ∧ b.val.here = 0 := by
  refine ⟨⟨RefinedPole.ofDuration r.val.here, le_rfl, r.2.2⟩,
    ⟨⟨r.val.away,0,r.val.away_vanishes⟩, r.2.1, le_rfl⟩,
    Subtype.ext (RefinedPole.ext (zero_add _) (add_zero _)), rfl, rfl⟩

private theorem stable_slice (hp : QSlot.Regular S.mat ps) {i : I} {r}
    (hr : QSlot.Killed (QSlot (S.slice x l) ps) (unaryCut i r)) :
    Reveal.Stable (QSlot (S.slice x l) ps) (S.unet.c i) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := separate r
  have hd : apart (winPole p).val b.val :=
    (b.val.apart_ofDuration_left (Duration.exponent p (1:NNReal))).mpr (by simp [hb])
  obtain ⟨n,hn⟩ := S.durationPin_bounded i ⟨a.val.here,a.2.2⟩
  refine .inr ⟨_, n, hr.mono ?_, ((S.slice_regular x l hp).crt
    (S.sheaf_slice x l) (S.slice_cr x l i hd)).1.symm⟩
  rw [add_comm (unaryCut ..)]
  apply le_trans _ (add_le_add_left hn _)
  change Twist.unary i (a.val + b.val) ≤ Twist.unary i (RefinedPole.ofDuration a.val.here) +
    Twist.unary i b.val
  rw [Twist.unary_add,
    show RefinedPole.ofDuration a.val.here = a.val from RefinedPole.ext ha.symm rfl]


/-- All scalar guards survive on all slices. -/
@[expose] def Transfers (ps : List (Cut (SBase p I))) : Prop :=
  ∀ x l, ∀ {g}, QSlot.Killed (QSlot S.mat ps) g →
    QSlot.Killed (QSlot (S.slice x l) ps) g

theorem transfers_regular (h : ∀ x l i,
    QSlot.Reg (QSlot (S.slice x l) ps) (S.unet.c i)) :
    S.Transfers ps :=
  fun x l => Reveal.transfer (S.spot x l) (fun i => .inl (h x l i))

private lemma power_anchor {i : I}
    (h : ∃ r, QSlot.Killed (QSlot S.mat ps) (unaryCut i r)) :
    ∃ r, QSlot.Killed (QSlot (S.slice x l) ps) (unaryCut i r) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨n,hn⟩ := S.power_kill x l hr
  have e : n • unaryCut (S := Seam) i r = unaryCut i (n • r) :=
    Subtype.ext (map_nsmul (Twist.unaryHom (S := Seam) i) n r.val).symm
  exact ⟨n • r, e ▸ hn⟩

theorem transfers_window (hp : QSlot.Regular S.mat ps)
    (h : ∀ i, QSlot.Reg (QSlot S.mat ps) (S.unet.c i) ∨
      ∃ r, QSlot.Killed (QSlot S.mat ps) (unaryCut i r)) :
    S.Transfers ps := by
  intro x l _
  refine Reveal.transfer (S.spot x l) ?_
  intro i
  rcases h i with hr | a
  · exact .inl (S.slice_reg x l hp hr)
  · obtain ⟨_,hr⟩ := S.power_anchor x l a
    exact S.stable_slice x l hp hr

/-- Enough anchored axes. Use power guards on the modified slot,
then inertia there to give regularity on spectators. -/
theorem transfers_full (hp : QSlot.Regular S.mat ps)
    (A : Set I) (ha : ps.length ≤ A.ncard)
    (hb : ∀ i ∈ A, ∃ r, QSlot.Killed (QSlot S.mat ps) (unaryCut i r)) :
    S.Transfers ps := by
  intro x l _
  refine Reveal.transfer (S.spot x l) ?_
  have a i hi := S.power_anchor x l (hb i hi)
  intro i
  by_cases hi : i ∈ A
  · obtain ⟨_,hr⟩ := a i hi
    exact S.stable_slice x l hp hr
  · exact .inl ((S.slice_cr x l).reg_of_guards (S.sheaf_slice x l)
      (S.slice_inertia x l).eventual (S.slice_regular x l hp) A ha a hi (winPole p))

theorem transfers_pair {a b : Cut (SBase p I)} (hp : QSlot.Regular S.mat [a,b])
    {i j : I} (hij : i ≠ j) {r s}
    (hi : QSlot.Killed (QSlot S.mat [a,b]) (unaryCut i r))
    (hj : QSlot.Killed (QSlot S.mat [a,b]) (unaryCut j s)) :
    S.Transfers [a,b] := by
  refine S.transfers_full hp {i,j} (by simp [Set.ncard_pair hij]) ?_
  rintro k (rfl | he)
  · exact ⟨_,hi⟩
  · obtain rfl : k = j := he
    exact ⟨_,hj⟩

end Sense

end

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
