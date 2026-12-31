module

public import OAI.GroupTheory.Langlands.GC.Criterion
public import OAI.GroupTheory.Langlands.GC.Induced
public import OAI.GroupTheory.Langlands.Global
import OAI.GroupTheory.Langlands.GC.Mu.MuDual

/-!
# Global assembly frame
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K] {S : Finset (Place K)}
  {Δ : Type} [Group Δ] {p : ℕ} {N N' : OpenNormalSubgroup (AbsGal K)}

def Align (N : OpenNormalSubgroup (AbsGal K)) (c : Cover (GS S) Δ) :=
  ∀ g, c.q (GS.pi S g) = 1 ↔ g ∈ N

variable {c : Cover (GS S) Δ}

theorem Align.residual (a : Align N' c) (n : N' ≤ N)
    {A : GMod (GS S)} (h : SplitModP p N A) : c.Residual p A := by
  intro g hg
  obtain ⟨g,rfl⟩ := GS.surjective S g
  exact h g (n ((a _).mp hg))

theorem Test.Quality.sep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {D : GMod G} {L : Loc G} {X : DM p D} {tr}
    (h : (compact L p tr).Quality X) :
    SeparatesLeft (post tr (X.e.cupCpt L (show 2+1=3 by rfl))) ∧
    SeparatesRight (post tr (X.e.cupCpt L (show 1+2=3 by rfl))) :=
  ⟨h.first,h.second⟩

structure Frame (S : Finset (Place K)) (p : ℕ) where
  nonempty : S.Nonempty
  d : GS.Descends S (roots K p)
  t (v : S) : LocalTheory p v.val.Comp
  tr : (GS.locs S).Hc d.down 3 →+ QZ
  bd (x) : tr ((GS.locs S).bd d.down 2 x) =
    ∑ v : S, (t v).inv ((rootLocMap d v.val).H 2 (x v))

namespace Frame

variable (F : Frame S p)

abbrev D := F.d.down

abbrev T := Test.compact (GS.locs S) p F.tr

abbrev μ := F.D.tor p

include F in
theorem finite {A : GMod (GS S)} (h : A.FiniteP p) (v : S) :
    (A.res (GS.loc S v.val)).cx.FiniteLow :=
  (F.t v).finite (h.res _)

variable [Fact p.Prime]

theorem dual : Dualizing p F.D :=
  ⟨show DiscreteTopology (Mu K p) from inferInstance, Mu.divisible p, fun h ↦ Mu.good p h⟩

theorem theory (a : Align N' c) (n : N' ≤ N)
    (q : F.T.Core c) (e : F.T.Euler c 0) :
    Nonempty (GlobalTheory p N S) := by
  have : Nonempty (GS.locs S).I := F.nonempty.to_subtype
  refine ⟨⟨F.nonempty,F.d,F.t,F.tr,F.bd,
    fun h s ↦ q.finiteLow F.dual h (a.residual n s),
    fun h s ↦ Loc.finiteLow _ _ (q.finiteLow F.dual h (a.residual n s)) (F.finite h),
    fun z h k d s ↦ (q.quality ⟨_,_,z,h,k,d,F.dual⟩ (a.residual n s)).sep.1,
    fun z h k d s ↦ (q.quality ⟨_,_,z,h,k,d,F.dual⟩ (a.residual n s)).sep.2,
    fun z h k d s ↦ (q.quality ⟨_,_,z,h,k,d,F.dual⟩ (a.residual n s)).compact_card
      (q.zero e _ (a.residual n s))⟩⟩

variable {J : Type} [Group J] [TopologicalSpace J]

abbrev base (j : Incl J (GS S)) := j.co (F.μ.res j.r)

theorem core [Finite Δ] {P : Sylow p Δ} {j : Incl J (GS S)}
    (o : Incl.Over c P j) (s : c.Split F.μ)
    (d : Detected (GS.locs S) (F.base j))
    (b : Nat.card ((GS.locs S).P (F.base j) 1) ≤ Nat.card ((F.base j).H 1) ^ 2) :
    F.T.Core c := by
  rw [sq] at b
  refine Test.core_induced o F.dual s F.T (fun l ↦ ?_)
  let X := induced F.dual j l
  refine Test.quality_compact (L := GS.locs S)
    (fun v : S ↦ (F.t v).inv.comp ((rootLocMap F.d v.val).H 2))
    _ F.bd X d d (F.finite X.hA) (F.finite X.hB) ?_ ?_ b
  · intro v x hx
    apply (F.t v).dual_two (pairLoc F.d X.e v.val) (X.hA.res _) (X.hB.res _)
      (nondegenerate_pairLoc _ _ _ X.dual)
    intro y
    rw [post_apply,pairLoc_cup]
    exact hx y
  · intro v x hx
    apply ((F.t v).dual_one (pairLoc F.d X.e v.val) (X.hA.res _) (X.hB.res _)
      (nondegenerate_pairLoc _ _ _ X.dual)).left
    intro y
    rw [post_apply,pairLoc_cup]
    exact hx y

end Frame

end OAI.GroupTheory.Langlands.GC
