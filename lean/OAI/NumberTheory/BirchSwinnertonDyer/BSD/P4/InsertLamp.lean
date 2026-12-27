module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WCuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic

/-!
# Clearance data for sensor equations

Temporary poles for ordinary-coordinate tests: coefficient prime
pins and legs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat

variable {p : Nat.Primes} {I : Type}

namespace STw

open LegTwist

/-- Allowed temporary payment. -/
inductive Fog : Cut (STw p I) → Prop
  | zero : Fog 0
  | pin (i : I) (s : Cut ℝ) :
      Fog (ordPin p i (WKey.duration (.finite (ratPlace p)) s))
  | leg (i : I) (s : Cut Leg) : Fog ((TMap.ofHom (oneLeg i)).cut s)
  | add {a b} : Fog a → Fog b → Fog (a + b)
  | smaller {a b} : Fog a → b ≤ a → Fog b

def fog (p : Nat.Primes) (I : Type) : AddSubmonoid (Cut (STw p I)) where
  carrier := {a | Fog a}
  add_mem' := Fog.add
  zero_mem' := Fog.zero

lemma mem_fog (a : Cut (STw p I)) : a ∈ fog p I ↔ Fog a := Iff.rfl

lemma Fog.sum {α : Type*} (s : Finset α) {f : α → Cut (STw p I)}
    (h : ∀ i ∈ s, Fog (f i)) : Fog (∑ i ∈ s, f i) :=
  (fog p I).sum_mem h

lemma Fog.legs [Finite I] (l : Cut (I → Leg)) :
    Fog (p := p) ((TMap.ofHom LegTwist.legs).cut l) := by
  classical
  let := Fintype.ofFinite I
  let f (i : I) : Cut (I → Leg) :=
    ⟨fun j => if j = i then l.val i else 0,
      by intro j; dsimp; split; exact l.2 _; exact le_rfl⟩
  have hl : l = ∑ i, f i := by
    let g : Cut (I → Leg) →+ (I → Leg) := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    refine Subtype.ext (show l.val = g _ from ?_)
    rw [map_sum]
    funext j
    simp [Finset.sum_apply, g, f]
  rw [hl, map_sum]
  exact Fog.sum _ fun i _ => Fog.leg i ⟨_,l.2 i⟩

private lemma leg_bound (x : Leg) : ∃ y : Leg, 0 ≤ y ∧ x ≤ y := by
  induction x using Leg.induction with
  | zero => exact ⟨0,le_rfl,le_rfl⟩
  | add a b x h =>
    obtain ⟨y,hy,hxy⟩ := h
    rcases le_total a b with h|h
    · exact ⟨_, add_nonneg (Leg.band_nonneg.mpr h) hy, add_le_add le_rfl hxy⟩
    · exact ⟨y, hy, by simpa using add_le_add (Leg.band_nonpos.mpr h) hxy⟩

/-- Costs at which a display is meaningful, including when displaying zero. -/
def Lit (a : STw p I) : Prop :=
  ∃ b : Cut (STw p I), Fog b ∧ 0 ≤ a + b.val

namespace Lit

variable {a a' : STw p I}

lemma of_nonneg (ha : 0 ≤ a) : Lit a := ⟨0,.zero,by simpa⟩

lemma of_twist [Finite I] (ha : 0 ≤ a.twist) : Lit a := by
  choose l hl h using fun i => leg_bound (-a.leg i)
  refine ⟨_,Fog.legs ⟨l,hl⟩,?_⟩
  change 0 ≤ a + legs l
  refine ⟨by simpa, ?_⟩
  exact fun i => neg_le_iff_add_nonneg'.mp (h i)

lemma mono (h : Lit a) (he : a ≤ a') : Lit a' := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,h.trans (add_le_add he le_rfl)⟩

lemma add (h : Lit a) (h' : Lit a') : Lit (a+a') := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨b',hb',h'⟩ := h'
  refine ⟨_,hb.add hb',?_⟩
  change 0 ≤ a + a' + (b.val + b'.val)
  rw [add_add_add_comm]
  exact add_nonneg h h'

lemma of_neg_fog {b : Cut (STw p I)} (h : Fog b) : Lit (-b.val) :=
  ⟨b,h,(neg_add_cancel _).ge⟩

end Lit
end STw

namespace Sense

variable {R : Realization} [R.World] [Finite I] [LinearOrder I]

/-- Étale clearing arrows for a word. -/
structure Lamp (S : Sense R p I) (x : Wrd I) where
  d : Cut (STw p I)
  fog : STw.Fog d
  out : x.ι → Sat (S.X x) (S.X 1) d.val
  back : x.ι → Sat (S.X 1) (S.X x) d.val
  back_out (i j) :
    (back i).comp (out j) =
      if i = j then (Sat.id _).relax (add_nonneg d.2 d.2) else 0
  out_back :
    ∑ i, (out i).comp (back i) = (Sat.id _).relax (add_nonneg d.2 d.2)

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
