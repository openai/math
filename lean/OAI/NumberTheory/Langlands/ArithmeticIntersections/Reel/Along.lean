module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Lifting the literal markings

Companion of `Across` for relays through arithmetic passages.
Lattice windows suffice for lifting generators through samples,
and are themselves compatible with the arrow transport used for
producing new archives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith Filter BLine

variable {p : ℕ} [Fact p.Prime]

namespace ReelCase

section

variable {R : Arith} {v : R.Place} (d : ReelCase p v)

/-- View an imprint on a fixed window. -/
def chip {X} (a : PosReal) (F : Twist p X X) (c : ℝ) :
    Sb (v.reduce (-(a*c)) (a*c) (d.bundle a X).obj) :=
  (v.proj _ _ _).push ((d.imprint a F c).part _)

theorem grow_chip {X} (a : PosReal) (F : Twist p X X) {c : ℝ} (hc : 0 ≤ c) :
    v.grow _ _ (d.bundle a X) (d.chip a F c) = d.imprint a F c := by
  have hl : -(a*c) ≤ a*c := neg_le_self (mul_nonneg a.prop.le hc)
  have m := imprint_mem (d := d) a F hc
  rw [chip, v.grow_push_part _ _ _ _ m.2, min_eq_left hl]
  exact sup_of_le_left m.1

end

variable [LMS.RevalueAPI.{0}] [PaintAPI]
  {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {d : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}

/-- A bridge intertwines all (controlled) chips on a block. -/
def Spools (br : PlaceBridge d v w) (f : ∀ i, ReelCase p (v i)) (g : ReelCase p w)
    (a : PosReal) (X : Block) (q : Bridge d (fun i => (f i).bundle a X) (g.bundle a X)) :
    Prop :=
  ∀ (F : Twist p X X) (c : ℝ), F.Good → 0 ≤ c → F.Bound c →
    br.win q _ _ (fun i => (f i).chip a F c) = g.chip a F c

/-- Existence of the bridges. -/
def Along (br : PlaceBridge d v w) (f : ∀ i, ReelCase p (v i)) (g : ReelCase p w) :
    Prop :=
  ∀ a X, ∃ q, Spools br f g a X q

variable [∀ i, (R i).Complete] [S.Complete]
  {br : PlaceBridge d v w} {f : ∀ i, ReelCase p (v i)} {g : ReelCase p w}
  (hf : ∀ i, (f i).Valid) (hg : g.Valid)
  {e : w.Eval} (s : br.Sample e)
  {L : StudyOf p} {V : Region p}

include hf hg in
/-- Each trace passes through every sample. -/
theorem Spools.reaches {r : Request p} (h : r.Good L V)
    {q} (k : Spools br f g r.a r.block q) {z} (hz : BLine.pt z ∈ V) :
    s.Reaches (A := fun i => (f i).row r ((hf i).rank_pos h)) (B := g.row r (hg.rank_pos h))
      q (fun j => (f j.1).trace r _ j.2 z) (g.trace r _ e z) := by
  intro ε hε
  obtain ⟨δ, hδ, u⟩ := h.uniform _ (half_pos hε)
  have vz := h.info.valid hz
  obtain ⟨y, hy, hyz⟩ := h.info.dense vz _ hδ
  rw [h.info.symm] at hyz
  have c := h.info.toClean
  have r₀ := Request.cost_nonneg c
  refine ⟨_, _, fun i => (f i).chip r.a (r.frame y) r.cost,
    neg_le_self (r.fee_nonneg c), .of_forall fun j => ?_, ?_⟩
  · have hh := hf j.1
    have ne := (u hh).paint vz (c.subset hy) hyz
    rw [(hh.paintFacts h).paint_eq hy] at ne
    erw [grow_chip _ _ _ r₀]
    exact (ne.eval _ _).trans_lt (half_lt_self hε)
  · have ne := (u hg).paint vz (c.subset hy) hyz
    rw [(hg.paintFacts h).paint_eq hy] at ne
    erw [k _ _ (Request.good_frame c hy) r₀ (Request.bound_frame c hy), grow_chip _ _ _ r₀]
    exact (ne.eval _ _).trans_lt (half_lt_self hε)

include hg in
theorem Valid.trace_harm {r : Request p} (h : r.Good L V)
    (pos : 0 < (g.base r).rank) (e : w.Eval) (hV : IsOpen V) :
    HarmOn V (fun z => rk (g.trace r pos e z)) := by
  apply (harmOn_const r.mean).congr
  intro x hx
  filter_upwards [(tendsto_pt_cn x).eventually (hV.eventually_mem hx)] with z hz
  exact (hg.trace_rank h pos e hz).symm

include hf in
theorem trace_stable {J : Type} (F : Filter J) (σ : J → I) (σe : ∀ j, (v (σ j)).Eval)
    {r : Request p} (h : r.Good L V) (hV : IsOpen V)
    (pos : ∀ i, 0 < ((f i).base r).rank) :
    Jensen.StableAlong F V (fun j => (f (σ j)).trace r (pos _) (σe j)) where
  equi z hz := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_snd.eventually (h.equicontinuous hV hz _ (half_pos hε))]
      with ⟨j, y⟩ hy
    let x := (f (σ j)).trace r (pos _) (σe j)
    change dist (rdist (x z) (x y)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rdist_nonneg ..), rdist_comm]
    refine (BTMetric.rdist_le_dist ..).trans_lt ?_
    rw [LMS.mass, Real.sqrt_one, one_mul]
    exact ((hy (hf (σ j))).eval _ _).trans_lt (half_lt_self hε)
  bound x hx := by
    refine ⟨r.fee + r.fee, ?_⟩
    filter_upwards [tendsto_snd.eventually ((tendsto_pt_cn x).eventually (hV.eventually_mem hx))]
      with ⟨j, y⟩ hy
    have m := (hf (σ j)).trace_bound h (pos _) (σe j) hy
    apply (add_le_add (gap_mono_left m.2 0) (gap_anti_right m.1 0)).trans
    rw [gap_shift_self, gap_self_shift, LMS.mass, neg_neg, max_eq_left (r.fee_nonneg h.info.toClean),
      one_mul]

include hf hg in
theorem Along.lifts (k : Along br f g) (hV : IsOpen V) :
    s.flue.Lifts V (fun j => (f j.1).generators j.2 L V) (g.generators e L V) := by
  rintro B _ ⟨_, h, rfl⟩
  cases h with
  | @of_request r h pos =>
    obtain ⟨q, hq⟩ := k r.a r.block
    let pos' := fun i => (hf i).rank_pos h
    refine ⟨hg.trace_tame h pos e hV, hg.trace_harm h pos e hV, fun i => (f i).row r (pos' i),
      q, fun j => (f j.1).trace r (pos' _) j.2, .of_forall fun j => ?_, fun z hz =>
        hq.reaches hf hg s h hz,
      trace_stable hf s.V.f Sigma.fst Sigma.snd h hV pos'⟩
    exact ⟨_, .of_request h (pos' _), rfl⟩

end ReelCase

namespace Archive

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}

/-- Along a relay. -/
def Along (r : Base.Relay U A B) (a : ∀ i, Archive (A i)) (b : Archive B) : Prop :=
  ∀ p, ReelCase.Along (r.prime p) (fun i => a i p) (b p)

theorem Along.lifts [LMS.RevalueAPI.{0}] [PaintAPI] [∀ i, (A i).R.Complete] [B.R.Complete]
    {r : Base.Relay U A B} {a : ∀ i, Archive (A i)} {b : Archive B}
    (h : Along r a b) (ha : ∀ i, (a i).Valid) (hb : b.Valid) :
    Marking.Lifts r (fun i => (a i).marking) b.marking :=
  fun p _ s _ _ v => (h p).lifts (fun i => ha i p) (hb p) s v.isOpen

end Archive
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
