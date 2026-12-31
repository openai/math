module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Along
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LatPair
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Exact pairing of paint continuations

While transfer of literal markings needs only the samples, we record here that
the continuing *lattices themselves* pair across the same bridges. In particular
they transport on fixed windows (use `br.grow` and `LatPair.unique`).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace ReelCase

open Arith Filter BLine

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {d : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {br : PlaceBridge d v w}

private lemma bound_pair {A : ∀ i, (R i).Bundle} {B : S.Bundle} {q : Bridge d A B}
    {x y} {x' y'} (h : br.LatPair q x y) (h' : br.LatPair q x' y') {a b c : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (shift 0 a) (shift 0 b))
    (hx' : ∀ i, x' i ∈ Set.Icc (shift 0 a) (shift 0 b))
    (hc : ∀ i, rdist (x i) (x' i) ≤ c) :
    rdist y y' ≤ c := by
  obtain ⟨z, hz⟩ := br.exists_latPair q (fun i => x i ⊓ x' i) (a := a) (b := b)
    (.of_forall fun i => le_inf (hx i).1 (hx' i).1)
    (.of_forall fun i => inf_le_left.trans (hx i).2)
  have l := rk_mono (le_inf (hz.mono h (.of_forall fun _ => inf_le_left))
    (hz.mono h' (.of_forall fun _ => inf_le_right)))
  unfold rdist gap
  rw [inf_comm y' y]
  refine (add_le_add (sub_le_sub_left l _) (sub_le_sub_left l _)).trans ?_
  apply le_of_tendsto' ((h.tendsto_rk.sub hz.tendsto_rk).add (h'.tendsto_rk.sub hz.tendsto_rk))
  intro i
  simpa only [rdist, gap, inf_comm (x' i) (x i)] using hc i

variable {p : ℕ} [Fact p.Prime]
  {f : ∀ i, ReelCase p (v i)} {g : ReelCase p w}

theorem Spools.imprinted [GoodModelAPI] {a : PosReal} {X : Block} {q}
    (k : Spools br f g a X q) {F : Twist p X X} {c : ℝ}
    (h : F.Good) (hc : 0 ≤ c) (b : F.Bound c) :
    br.LatPair q (fun i => (f i).imprint a F c) (g.imprint a F c) := by
  simpa only [k F c h hc b, grow_chip _ _ _ hc] using br.grow q _ _
    (fun i => (f i).chip a F c)

variable [LMS.RevalueAPI.{0}] [PaintAPI]
  {L : StudyOf p} {V : Region p}

omit [PaintAPI] in
private lemma near_rdist [S.Complete] (hg : g.Valid) {r : Request p} {ε : ℝ} {x y}
    (m : g.Near r ε x y) :
    rdist x y ≤ √r.block.rank * ε := by
  apply (BTMetric.rdist_le_dist ..).trans
  have eq : (g.base r).rank = r.block.rank := hg.law.rank_eq _ _
  rw [Place.Lat.mass, eq]
  exact mul_le_mul_of_nonneg_left m.le (Real.sqrt_nonneg _)

/-- The continuing shear lattices pair through the bridge, hence also on windows. -/
theorem Spools.fills [GoodModelAPI] [∀ i, (R i).Complete] [S.Complete]
    (hf : ∀ i, (f i).Valid) (hg : g.Valid) {r : Request p} (h : r.Good L V)
    {q} (k : Spools br f g r.a r.block q) {z} (hz : BLine.pt z ∈ V) :
    br.LatPair q (fun i => (f i).stroke r z) (g.stroke r z) := by
  have sf i := (hf i).stroke_bound h hz
  obtain ⟨x, hx⟩ := br.exists_latPair q (fun i => (f i).stroke r z) (a := -r.fee) (b := r.fee)
    (.of_forall fun i => (sf i).1) (.of_forall fun i => (sf i).2)
  suffices g.stroke r z = x by rwa [this]
  apply rdist_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (rdist_nonneg ..)
  have hr := Real.sqrt_pos.mpr h.rank_pos
  obtain ⟨δ, hδ, u⟩ := h.uniform (ε / 2 / √r.block.rank) (div_pos (half_pos hε) hr)
  have vz := h.info.valid hz
  obtain ⟨y, hy, hyz⟩ := h.info.dense vz _ hδ
  rw [h.info.symm] at hyz
  have c := h.info.toClean
  have r₀ := Request.cost_nonneg c
  have pair := k.imprinted (Request.good_frame c hy) r₀ (Request.bound_frame c hy)
  rw [zero_add, ← add_halves ε]
  rw [← mul_div_cancel₀ (ε / 2) hr.ne']
  refine (rdist_triangle _ (g.imprint r.a (r.frame y) r.cost) _).trans (add_le_add ?_ ?_)
  · have ne := (u hg).paint vz (c.subset hy) hyz
    rw [(hg.paintFacts h).paint_eq hy] at ne
    exact near_rdist hg ne
  · apply bound_pair pair hx _ sf
    · intro i
      have ne := (u (hf i)).paint vz (c.subset hy) hyz
      rw [((hf i).paintFacts h).paint_eq hy] at ne
      rw [rdist_comm]
      exact near_rdist (hf i) ne
    · intro i
      exact imprint_mem _ _ r₀

end ReelCase

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
