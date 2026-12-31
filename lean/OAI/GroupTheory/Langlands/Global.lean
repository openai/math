module

public import OAI.GroupTheory.Langlands.GC.Local
public import OAI.GroupTheory.Langlands.GC.GMod.Pair.CompactCup
public import OAI.GroupTheory.Langlands.GS.GSMod
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Global finite-module duality: interface
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands

open NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

/-- The places of S. -/
abbrev GS.locs (S : Finset (Place K)) : GC.Loc (GS S) where
  I := S
  J v := AbsGal v.val.Comp
  r v := GS.loc S v

namespace GC

variable (p : ℕ) (N : OpenNormalSubgroup (AbsGal K)) {S : Finset (Place K)}

/-- Triviality mod p on a given open normal subgroup. -/
def SplitModP (A : GMod (GS S)) : Prop :=
  ∀ g ∈ N, ∀ x, ∃ y, p • y = A.ρ (GS.pi S g) x - x

variable {p} (d : GS.Descends S (roots K p))

/-- Identify localized roots with local roots. -/
def rootLocMap (v : Place K) :
    GMod.Hom (d.down.res (GS.loc S v)) (roots v.Comp p) :=
  (rootsMap p v.loc).comp (d.back.res v.loc.galMap)

theorem rootLocMap_val (v : Place K) (x) :
    Mu.val ((rootLocMap d v).f x) = v.loc.bar (Mu.val x) :=
  rootsMap_val _ _ _

theorem rootLocMap_bijective [NeZero p] (v : Place K) :
    Function.Bijective (rootLocMap d v).f :=
  rootsMap_bijective _ _

/-- Localize a pairing. -/
def pairLoc {A B} (e : GMod.Pair A B d.down) (v : Place K) :
    GMod.Pair (A.res (GS.loc S v)) (B.res (GS.loc S v)) (roots v.Comp p) :=
  (e.res _).post (rootLocMap d v)

theorem nondegenerate_pairLoc [NeZero p] {A B} (e : GMod.Pair A B d.down) (v : Place K)
    (he : Nondegenerate e.mul) :
    Nondegenerate (pairLoc d e v).mul :=
  he.post (rootLocMap_bijective d v).injective

theorem pairLoc_cup {A B} (e : GMod.Pair A B d.down) (v : Place K)
    {i j k} (h : i+j=k) (x y) :
    (pairLoc d e v).cup h x y =
      (rootLocMap d v).H k ((e.res (GS.loc S v)).cup h x y) := by
  rw [GMod.Pair.map_cup _ (pairLoc d e v) (GMod.Hom.id _) (GMod.Hom.id _) _
        (fun _ _ ↦ rfl), GMod.Hom.id_H, GMod.Hom.id_H]

variable (p S)

/-- Low-degree duality for an adequately large S (relative to N).
Archimedean places use ordinary cohomology throughout. -/
structure GlobalTheory where
  nonempty : S.Nonempty
  d : GS.Descends S (roots K p)
  localTheory (v : S) : LocalTheory p v.val.Comp
  trace : (GS.locs S).Hc d.down 3 →+ QZ
  trace_bd (x) :
    trace ((GS.locs S).bd d.down 2 x) =
      ∑ v : S, (localTheory v).inv ((rootLocMap d v.val).H 2 (x v))
  finite {A : GMod (GS S)} :
    A.FiniteP p → SplitModP p N A → A.cx.FiniteLow
  finite_compact {A : GMod (GS S)} :
    A.FiniteP p → SplitModP p N A → ((GS.locs S).compact A).FiniteLow
  dual_two {A B} (e : GMod.Pair A B d.down) :
    A.FiniteP p → B.FiniteP p → Nondegenerate e.mul → SplitModP p N A →
      SeparatesLeft (post trace (e.cupCpt (GS.locs S) (show 2+1=3 from rfl)))
  dual_compact_two {A B} (e : GMod.Pair A B d.down) :
    A.FiniteP p → B.FiniteP p → Nondegenerate e.mul → SplitModP p N A →
      SeparatesRight (post trace (e.cupCpt (GS.locs S) (show 1+2=3 from rfl)))
  euler {A B} (e : GMod.Pair A B d.down) :
    A.FiniteP p → B.FiniteP p → Nondegenerate e.mul → SplitModP p N A →
      Nat.card (A.H 1) = Nat.card (A.H 0) * Nat.card ((GS.locs S).Hc B 1)

/-- Interface to be proved. -/
class GlobalPT : Prop extends LocalPT where
  eventually_theory (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
      (N : OpenNormalSubgroup (AbsGal K)) :
    ∀ᶠ S in Filter.atTop, Nonempty (GlobalTheory p N S)

namespace GlobalTheory

variable {p N S} (t : GlobalTheory p N S) {i j : ℕ}

theorem pairing_bd {A B} (e : GMod.Pair A B t.d.down)
    (h : i+j=2) (x y) :
    t.trace (e.cupCpt (GS.locs S) (show i+(j+1)=3 by omega) x ((GS.locs S).bd B j y)) =
      sign i (∑ v : S, (t.localTheory v).inv ((pairLoc t.d e v.val).cup h
        (A.resH (GS.loc S v.val) i x) (y v))) := by
  rw [e.cupCpt_bd _ h,map_sign,t.trace_bd]
  refine congrArg _ (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [pairLoc_cup]

theorem reciprocity {A B} (e : GMod.Pair A B t.d.down)
    (h : i+j=2) (x y) :
    ∑ v : S, (t.localTheory v).inv ((pairLoc t.d e v.val).cup h
      (A.resH (GS.loc S v.val) i x) (B.resH (GS.loc S v.val) j y)) = 0 := by
  have h0 := t.trace_bd ((GS.locs S).locH _ 2 (e.cup h x y))
  rw [((GS.locs S).exact_bd _ 2).apply_apply_eq_zero,map_zero] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [pairLoc_cup,Loc.locH_val,e.resH_cup]

end GlobalTheory

end GC
end OAI.GroupTheory.Langlands
