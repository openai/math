module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.PathBook
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Paper

/-!
# Complete the signed thread diagram from the chain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {R : Rates K} [Fine K] [HaveEdgeGeometry] [Mirror R]

variable {P : Packets K} {t : Weight} {a : Stalk P}
  {w : ℕ → Box (Pole K) → L}

theorem PathBook.pages (h : PathBook R a t w) (f : P.Feasible R) :
    ∃ v, Paper P R t v ∧ ∀ n, v (a.s n) = w n := by
  let k u n := flood (w n) (a.s n - u)
  have stable u (m : Plain P u) n (l : u ≤ a.s n) (i) (le : n ≤ i) :
      k u n = k u i := by
    induction i, le using Nat.le_induction with
    | base => rfl
    | succ i le ih =>
      rw [ih]
      unfold k
      rw [a.step,add_sub_assoc,(h.price (i+1)).flood_step f (a.r i) (a.pm i) (a.pn i)
        ((a.plain i).sub m) (sub_nonneg.mpr (l.trans (a.mono le))), ← h.step]
  choose idx le using a.cofinal
  let v u := k u (idx u)
  have eq {u} (m : Plain P u) n (l : u ≤ a.s n) : v u = flood (w n) (a.s n - u) :=
    (stable u m _ (le u) _ (le_max_left _ n)).trans
      (stable u m n l _ (le_max_right _ _)).symm
  refine ⟨v, ⟨?_,?_⟩, ?_⟩
  · intro u m
    obtain ⟨n,l⟩ := a.cofinal u
    have g := (h.price n).flooded f ((a.plain n).sub m) (sub_nonneg.mpr l)
    rw [Weight.atThread,t.lift_lift,map_sub,neg_sub,add_sub_cancel] at g
    rw [eq m n l]
    exact g
  · intro u m r p pm pn
    obtain ⟨n,l⟩ := a.cofinal u
    have l' : u - Finsupp.single r p ≤ a.s n :=
      (sub_le_self u (Finsupp.single_nonneg.mpr pn)).trans l
    rw [eq m n l,eq (m.sub (.single r pm)) n l',
      show a.s n - (u - Finsupp.single r p) = a.s n - u + Finsupp.single r p by abel]
    exact (h.price n).flood_after f ((a.plain n).sub m) (sub_nonneg.mpr l) r pm pn
  · intro n
    rw [eq (a.plain n) n le_rfl,sub_self,(h.price n).toRect.flood_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
