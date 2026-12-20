module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Window

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open scoped BigOperators Classical

namespace Near

variable (n : s.Near x) (r : Ray B)

/-- Draw smoothing backgrounds at hot places. -/
abbrev Dice := ∀ v, (n.window r (some v)).Spin

/-- Their warm-up blocks. -/
def ws (t : n.Dice r) : Warm P :=
  fun v => s.heat ((n.window r (some v)).back (t v))

/-- Heated quote: use a window at each hot place independently. -/
def hot : P.Table := 𝔼 t, s.pre x (n.ws r t)

theorem hot_pre : s.Pre x (n.hot r) :=
  expect_mem (s := {p | s.Pre x p}) pre_convex (fun t => n.pre (fun v =>
    n.heat (((n.window r (some v)).back_bound (t v)).trans (by pay))))

/-- For Small blocks presenting atom bags, get the smoothing marginal (hot place). -/
theorem hot_marg {v} (hv : v ≠ none)
    (b : Multiset (B.Gen v)) {A : P.Question v}
    (h : Book.pile b = A.pile) (g : B.Small A.slots) :
    (n.hot r).cost v A = (n.window r v).marg b := by
  obtain _|v := v; · contradiction
  simp only [Db.cost,hot,Finset.expect_apply,Window.marg]
  refine Eq.trans ?_ (expect_coord (X := fun u => (n.window r (some u)).Spin) v (fun _ => _))
  refine Finset.expect_congr rfl (fun t _ => (s.pre_cost x (n.ws r t) _ A g).trans ?_)
  exact congrArg (· - _) (s.fare_add x ((n.window r (some v)).back (t v)) h).symm

theorem hot_gen {v} (hv : v ≠ none) (i : B.Gen v) :
    (n.hot r).cost v i.val = (n.window r v).marg {i} :=
  n.hot_marg r hv _ (Book.pile_singleton i) (B.atom i.property).toSmall

theorem hot_total {v} (hv : v ≠ none) (l : SlotList (B.Gen v)) :
    l.total (fun i => (n.hot r).cost v i.val) =
      (l.bag.map fun i => (n.window r v).marg {i}).sum :=
  (SlotList.total_congr (g := fun i => (n.window r v).marg {i})
    (fun _ => n.hot_gen r hv _)).trans (l.total_bag _)

/-- Hot near-additivity on short lists with small juxtaposition. -/
theorem hot_add {v} (hv : v ≠ none) (l : SlotList (B.Gen v))
    (size : l.size ≤ 2 * P.s.T)
    (sm : B.Small (Block.pi fun i => (l.slot i).val).slots) :
    |(n.hot r).cost v (Block.pi fun i => (l.slot i).val) -
      l.total (fun i => (n.hot r).cost v i.val)| ≤ (P.s.M : ℝ)⁻¹ := by
  rw [n.hot_marg r hv _ (Book.pile_bag l) sm,n.hot_total r hv]
  exact ((n.window r v).additive (l.card_bag.trans_le size)).trans (by pay)

/-- Heated pre-quote gives a quote: even hot joints hold by smoothing. -/
theorem hot_quote : B.Quoted E (n.hot r) :=
  (n.hot_pre r).quote n (fun j h hv => n.hot_add r hv
    (.ofFamily fun i => ⟨j.list.slot i,B.joint_atom h i⟩)
    (j.size.trans (by pay))
    (B.small h))

end Near

/-- Cold batch price via any aligned table, even off the ray. -/
theorem Aligned.fare {p} (e : s.Aligned x p) (n : s.Near x)
    (b : Multiset (B.Gen none)) (size : b.card ≤ P.s.T ^ 150) :
    |s.fare x b - (b.map fun i => p.cost none i.val).sum| ≤ 1 / (P.s.T : ℝ)^400 := by
  obtain ⟨l,rfl⟩ := SlotList.bag_onto b
  rw [s.fare_eq x (Book.pile_bag l), ← l.total_bag, SlotList.total_congr
    (g := fun i => x.value s.mask i.val)
    (f := fun i => p.cost none i.val)
    (fun j => e _ (B.atom (l.slot j).property).toSmall)]
  exact n.atoms (fun j => (l.slot j).property) (l.card_bag.symm.trans_le size)

namespace Near
variable (n : s.Near x) (r : Ray B)

/-- For any mode, the heated quote's individual atom prices predict raw price
of the full ray batch. (Batch need not be small, so we do *not* price the
juxtaposition by the quote itself.) -/
theorem hot_batch (v) :
    |r.k * (r.row v).total (fun i => (n.hot r).cost v i.val) -
      s.fare x (r.k • (r.row v).bag)| ≤ r.k / (P.s.T : ℝ)^2 := by
  by_cases hv : v = none
  · subst v
    have h := (n.hot_pre r).aligned.fare n (r.k • (r.row none).bag)
      (by rw [Multiset.card_nsmul,SlotList.card_bag]
          pay (products := 2) [r.size none,r.hi])
    rw [Multiset.map_nsmul,Multiset.sum_nsmul,← SlotList.total_bag,nsmul_eq_mul] at h
    rw [abs_sub_comm]
    exact h.trans (by pay [r.lo])
  · rw [n.hot_total r hv]
    exact (n.window r v).batch

end Near
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
