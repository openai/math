module

public import OAI.NumberTheory.Langlands.Fock.Screen
public import OAI.NumberTheory.Langlands.Fock.Rack
import OAI.NumberTheory.Langlands.Fock.Floor.Stage.Show
import OAI.NumberTheory.Langlands.BiATBasic

/-!
Finite computation of pulses.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Floor

variable {E D : Ac.{0}} [Abel E] [Abel D] {σ : Type} {U : Duo E D σ}
  {V : Ac.{0}} [Abel V] [QLinear V]
  {P : Grade → Ac.{0}} {M : Grade → ℕ → Ac.{0}}
  [∀ u, Abel (P u)] [∀ u b, Abel (M u b)]


section

variable {R : Rack P M U} {S : Scalars V} {w : Grade} [Tensor (Loft w V P)]
  (d : Stage R S w) (v : R.Valid)

include v

private lemma beam {I : Type} [Fintype I] (e : I ↪ Grade) (s : I → Spot)
    (F : ∀ i, AF D (spotted M (s i)))
    (a : ∀ i, openM w (s i)) (p : ∀ i, (s i).u = e i)
    (x : ∀ i, (F i).Exact)
    (r : ∀ i X, R.rm _ _ (F i X) = U.rankT X)
    (c : ∀ i, U.belt.Scales (R.belt _ _) (F i) 1)
    (b : ∀ i, ∀ {f k}, U.Good f k → ∀ X, R.read _ _ f (F i X) = f (U.mark X)) :
    d.showData.Beam U e (pile (fun i => (F i).seq (dock w M (s i)))) := by
  let G i := (F i).seq (dock w M (s i))
  have hv := bill_valid v w
  have on {u t X} (h : U.belt.on u t X) : (bill R w).on u t (pile G X) :=
    (hv.closed u t).pile (fun i => on_dock v ((c i).on h))
  refine ⟨pile_exact (fun i => (x i).seq (dock_exact ..)), ?_, ?_, ?_,
    fun h => on (u := .hi) h, fun h => on (u := .lo) h, ?_⟩
  · intro X
    change (bill R w).rank (pile G X) = _
    rw [hv.span.tally.pile, ← sum_spike]
    refine Finset.sum_congr rfl (fun i _ => (rank_dock R (a i) (F i X)).trans ?_)
    rw [r, p]
  · intro X
    change (bill R w).deg (pile G X) = _
    rw [hv.adds.tally.pile, ← sum_spike]
    refine Finset.sum_congr rfl (fun i _ => (deg_dock v (a i) (F i X)).trans ?_)
    rw [(c i).deg, one_mul, p]
  · intro X
    change (bill R w).mass (pile G X) ≤ _
    rw [hv.tally.pile, ← sum_spike]
    refine Finset.sum_le_sum (fun i _ => (mass_dock v (a i) (F i X)).trans_le ?_)
    rw [← p]
    exact spike_mono _ ((c i).mass_le X |>.trans_eq (one_mul _))
  · intro f k h X
    change note R w f (pile G X) = _
    rw [(note_counts v h w).tally.pile, ← sum_spike]
    refine Finset.sum_congr rfl (fun i _ => (note_dock v h (a i) (F i X)).trans ?_)
    rw [b i h, p]

end

private abbrev starR (j : ℕ) : Spot := ⟨_,_,Lane.right_mem j⟩
private abbrev starB (i j : ℕ) : Spot := ⟨_,_,Lane.both_mem i j⟩

section

variable {R : Rack P M U} {S : Scalars V} {w : Grade} [Tensor (Loft w V P)]
  (d : Stage R S w) (v : R.Valid)
include d v

private lemma screen (n : ℕ) (a : ∀ i : Fin n, seat w (Lane.left i))
    (b : ∀ j : Fin n, openM w (starR j)) :
    Nonempty (Screen (Loft w V P) (Deck w M) U n) := by
  let L (i : Fin n) := (R.left i).seq (post w V P _)
  let G (j : Fin n) := (R.right j).seq (dock w M (starR j))
  let H (p : Fin n × Fin n) := (R.pair p.1 p.2).seq (dock w M (starB p.1 p.2))
  have q : Nonempty (BiAI (d.W.act.pre (pile L) (pile G)) (U.op.post (pile H))) := by
    refine distribute d.W.act L G (fun p => U.op.post (H p)) (fun i j => ?_)
    exact ((d.dress.fit (s := starR j) (Lane.pcut i j)).pre _ _).trans
      ((R.iso i j).post (dock w M (starB i j)))
  obtain ⟨q⟩ := q
  refine ⟨⟨d.showData, d.valid v, pile L, pile G, pile H, q,
    pile_exact (fun i => (v.left_exact i).seq (post_exact ..)), ?_, ?_, ?_⟩⟩
  · intro X
    change purse R S w (pile L X) = _
    rw [(purse_span R S w).tally.pile, ← sum_spike]
    refine Finset.sum_congr rfl (fun i _ => (purse_post R S (a i) (R.left i X)).trans ?_)
    exact congrArg (spike _) (v.left_rank _ _)
  · exact beam d v (rayR n) (fun j => starR j) (fun j => R.right j)
      b (fun _ => rfl) (fun _ => v.right_exact _) (fun _ => v.right_rank _)
      (fun _ => v.right_scales _) (fun _ => v.read_right _)
  · exact beam d v (rayB n) (fun p => starB p.1 p.2) (fun p => R.pair p.1 p.2)
      (fun p => (a p.1).spot (b p.2) (Lane.pcut ..)) (fun _ => rfl)
      (fun _ => v.pair_exact ..) (fun _ => v.pair_rank _ _)
      (fun _ => v.pair_scales ..) (fun _ => v.read_pair _ _)

end

public lemma screenable {R : Rack P M U} (v : R.Valid) : U.Screenable := by
  let := v.linP
  let := v.linM
  obtain ⟨V,av,qv,⟨S⟩⟩ := Scalars.available
  intro n
  let w := Finset.disjSum (Finset.range n) (Finset.range n)
  obtain ⟨t,e,⟨d⟩⟩ := staging R S w v
  refine ⟨_,_,_,_,t,e, inferInstance, inferInstance, screen d v n ?_ ?_⟩
  · intro i
    refine ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr ?_⟩
    simp [w]
  · intro j
    apply Finset.singleton_subset_iff.mpr
    simp [w]

end OAI.NumberTheory.Langlands.Fock.Floor
