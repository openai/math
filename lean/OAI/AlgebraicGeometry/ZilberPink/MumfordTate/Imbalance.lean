module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.BandPartition
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ClassClosure

/-!
# A balance test
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band

variable [M : World] [Arith M] [BandRules M]
variable {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
variable {k : ★ℝ} {b : ValuedLattice (sLog k)} {J K L : Band} {r : ★ℕ}

open Filter
variable {P : Type} {U : SynchronizedLattices (sLog k) P}

/-- A packet-indexed family of dyadic columns; the crack and boiler tests
will use columns in this family. -/
def Imbalanced (k : ★ℝ) (r : ★ℕ) (x : P → Matrix I Unit (★ℤ_[2])) :=
  (∃ B, LargeTemperature k B ∧ ∀ i : I, ∃ j, B * pin _ i = x j) ∧
    ∃ p q, TemperatureBound r (x p - x q)

lemma crisis [JetComparison M] (hk : Huge k) {N} (s : BandPartition k r N)
    {R : ObjectFamily U.board (s.J.line I)} {T : ObjectFamily U.board (s.J.line Unit)}
    (sync : U.Sync R) (marker : U.Sync T)
    (hot : ∀ c (K : Band), K ≤ s.J → 0 ≤ K.lo → restrict K (T c) = ⊤)
    (small : ∀ c, size (R c) ≤ room k I s.J)
    {x} (roar : Imbalanced k r x)
    (touch : ∀ (c : U.Spot) (K : Band), K ≤ s.J → K.len ≤ 2*r →
      Arr (K.pMap (x c.2)) (restrict K (T c)) (restrict K (R c))) : False := by
  obtain ⟨⟨B,boils,h⟩,p,q,splin⟩ := roar
  have move j K (l : K ≤ s.J) (len : K.len ≤ 2*r) : ∀ᶠ t in U.wind,
      Arr (K.pMap (x j)) (restrict K (T (t,p))) (restrict K (R (t,p))) := by
    filter_upwards [U.arr (marker.restrict l) (sync.restrict l) (K.pMap (x j))] with t e
    exact (e p j).mpr (touch (t,j) _ l len)
  have boiled : ∀ᶠ t in U.wind, restrict s.B (R (t,p)) = ⊤ := by
    obtain ⟨n,a,e⟩ := s.reach
    refine chain U.wind (fun t => R (t,p)) ?_ a s.zero.ge s.split.right e
    intro L pos l len
    refine Eventually.mono (eventually_all.mpr ?_) (fun t => boil hk boils)
    intro i
    obtain ⟨j,v⟩ := h i
    filter_upwards [move j L l (by rw [len,two_mul]; exact le_add_of_nonneg_right zero_le)] with t g
    rwa [v,←hot (t,p) _ l pos]
  have le : s.center ≤ s.J := Band.le_iff.mpr <|
    by rw [s.cores.1,←s.cores.2.2,s.split.1,←s.split.2.2]; exact ⟨lo_anti s.neg,hi_mono s.pos⟩
  have len : s.center.len ≤ 2*r := by rw [s.cores.len,s.lenK,s.lenL,two_mul]
  obtain ⟨t,b,g,f⟩ := (boiled.and ((move p _ le len).and (move q _ le len))).exists
  refine crack s.cores s.lenK s.lenL s.big
    ((restrict_trans le s.cores.left _).trans (s.cold (small _) b))
    ((restrict_trans le s.cores.right _).trans (hot (t,p) _
      (s.pos.trans s.split.right) (s.zero.ge.trans (lo_anti s.pos)))) splin ?_
  rw [sub_eq_add_neg,pMap_add,pMap_neg]
  exact g.add f.neg

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
