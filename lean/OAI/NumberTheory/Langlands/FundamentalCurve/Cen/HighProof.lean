module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.SpotAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High.Exit
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Singleton
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Tight
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High.Fits
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# High-frequency query

Compare capacities on the section space at a small price and on
the spectator space at query price, via SpotAPI. For an atom, the
two capacities (normalized; also allowing payload erosion) have
the same limit. Rectangle gives a containment, making the equality
propagate to all finite intersections by supermodularity.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High

open Filter Topology
open ArithmeticIntersections Arith TimeGroup Ctx
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {p : PrimePlaces R} {s : Sample p G} {T : Room R}

open scoped RankMetric

def thin (r : Atom s T) (n : ℕ) : Atom s T :=
  match r with
  | .off L => .off L
  | .ask e => .ask {e with P := tighten e.P n}

variable [KernelAPI] {r : Atom s T}

lemma le_thin (n : ℕ) (z : TimeGroup G) : r.opp z ≤ (thin r n).opp z := by
  cases r with
  | off => exact le_rfl
  | ask => exact sup_le_sup (cyl_mono _ (Slot.kernel_anti _
      (fun _ => tighten_le _ _ _))) le_rfl

lemma thin_limit (x : Slot s) :
    Tendsto (fun n => (thin r n).cut x) atTop (𝓝 (r.cut x)) := by
  cases r with
  | off => exact tendsto_const_nhds
  | ask e =>
    let D (P) := bond (rear T x) (e.tip.map (.inl ..)) P
    change Tendsto (fun n => D (tighten e.P n) ⊔ cyl (.inl ..) e.side) atTop
      (𝓝 (D e.P ⊔ cyl (.inl ..) e.side))
    unfold D
    exact Tendsto.sup_nhds
      (tendsto_bond _ _ (tighten_mono e.P) (tighten_le e.P) (tendsto_mass_tighten e.P))
      tendsto_const_nhds

lemma contains (x : Slot s) {F : LProfile G} {n : ℕ}
    (h : ∀ P : LProfile G, P.Rect (tighten P n) F) (z : TimeGroup G) :
    r.cut x ≤ ((thin r n).opp z).boxPlus (x.kernel (F.right z)) := by
  rw [box_cyl (U := x.room)]
  cases r with
  | off => exact le_sup_left
  | ask e =>
    unfold thin Atom.cut
    simp only [Atom.eval, Atom.opp, cyl_sup, cyl_cyl]
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    exact (bond_le _ _ ((Emb.disjoint_inl_inr _ _).trans_left _)
      ((h _).right z)).trans (sup_le_sup le_sup_left le_rfl)

omit [KernelAPI] in
lemma cap_super {G' : Type} (z : TimeGroup G') (A : R.Bundle) (w : ℝ) :
    Super (fun X => cap z A X w) where
  mono _ _ h := cap_mono _ _ h _
  super _ _ := (cap_supermod ..).trans_eq (add_comm ..)

variable [SpotAPI] [ChargeTensorAPI]

theorem query (hn : T.Neutral) (W : Wing s T) (x : Slot s) :
    Tendsto (fun z => cap z T.space (W.opp z) x.w) (high G)
      (𝓝 (rk (W.cut x) / x.mu)) := by
  let A := T.space
  let B := (T.pair x.room).space
  by_cases hw : x.w ≤ 0
  · have ker (X : B.Cut) : rk X = 0 := by
      have hr : rk X ≤ (A.tensor x.space).rank := (rk_mono le_top).trans_eq (Sb.rk_top B.gen)
      rw [rank_tensor, x.rank, Slot.paid, max_eq_right hw, mul_zero, mul_zero] at hr
      exact le_antisymm hr (rk_nonneg _)
    rw [ker, zero_div]
    simp_rw [fun z => cap_zero z hn.space _ hw]
    exact tendsto_const_nhds
  have hw' := lt_of_not_ge hw
  choose U hU c hc hr using rect_tighten G
  choose F hF hp spot using fun n => spot x hw' (hU n) (hc n)
    (show 0 < 1 / ((n:ℝ)+1) by positivity)

  let I := ℕ × TimeGroup G
  let l : Filter I := atTop.curry (high G)
  let small (i : I) (Y : A.Cut) := cap i.2 A Y x.w
  let m n := (F n).mass
  let big (i : I) (X : B.Cut) := cap i.2 B X (m i.1) / (x.mu * m i.1)
  let box (i : I) (Y : A.Cut) : B.Cut :=
    Y.boxPlus (x.kernel ((F i.1).right i.2))

  have price (Y : I → A.Cut) : Fits l (fun i => big i (box i (Y i))) (fun i => small i (Y i)) := by
    have he : Tendsto (fun i : I => (1 / ((i.1:ℝ)+1)) * A.rank) l (𝓝 0) := by
      simpa using (stages (f := fun i : I => 1 / ((i.1:ℝ)+1)) (k := high G)
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => tendsto_const_nhds)).mul_const A.rank
    exact Fits.bound he (fun i => spot _ _ A hn.space _)

  have fixed (X : B.Cut) (hx : B.Rational X) :
      Tendsto (fun i => big i X) l (𝓝 (rk X / x.mu)) := by
    refine stages tendsto_const_nhds (fun n => ?_)
    have hm : 0 < m n := hp n
    have hb : B.Neutral := (hn.pair x.neutral).space
    have hz := (tendsto_cap (G := G) hb hx (m n)).div_const (x.mu * m n)
    rw [max_eq_left hm.le, mul_comm (m n), mul_div_mul_right _ _ hm.ne'] at hz
    exact hz

  -- For each atom, even after erosion, capacity tends to the
  -- normalized rank by the singleton law.
  let thinOpp (r : Atom s T) (i : I) : A.Cut := (thin r i.1).opp i.2
  have one (r : Atom s T) : Tendsto (fun i => small i (thinOpp r i)) l
      (𝓝 (rk (r.cut x) / x.mu)) :=
    stages (((continuous_rk.tendsto _).comp (thin_limit x)).div_const x.mu)
      (fun n => (thin r n).query hn x hw'.le)

  let Y (i : I) := W.atoms.inf (fun r => thinOpp r i)
  -- Tightness of two comparisons with this common erosion.
  have left : Snug l small (fun i => W.opp i.2) Y := by
    unfold Wing.opp Y
    refine snug_finset_inf (φ := small) (x := fun r i => Atom.opp r i.2) (y := thinOpp)
      (fun _ => cap_super ..) (fun r => ⟨?_, Fits.of (one r) ?_⟩) W.atoms
    · intro i
      unfold thinOpp
      exact le_thin i.1 i.2
    exact stages tendsto_const_nhds (fun _ => r.query hn x hw'.le)
  have right : Snug l big (fun _ => W.cut x) (fun i => box i (Y i)) := by
    unfold box Y
    simp_rw [W.cut_eq, Sb.finset_inf_boxPlus]
    refine snug_finset_inf (φ := big) (x := fun r _ => Atom.cut r x)
      (y := fun r i => box i (thinOpp r i))
      (fun i => (cap_super ..).smul (mul_nonneg x.mu_pos.le (hp i.1).le))
      (fun r => ⟨?_, ?_⟩) W.atoms
    · intro i
      unfold box thinOpp
      exact contains x (hr _ _ (hF i.1)) i.2
    exact (price (thinOpp r)).trans (Fits.of (one r) (fixed _ (r.cut_rat _)))

  exact lower (left.tight.symm.tends ((price Y).symm.tends
    (right.tight.tends (fixed _ (W.cut_rat _)))))

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith

public theorem highProof [KernelAPI] [ChargeTensorAPI] [SpotAPI] : HighAPI where
  laws _ := {
    query := High.query
    leave _ g u P F V C hc N _ hu hlt := High.leave g u P F V C hc N hu hlt
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
