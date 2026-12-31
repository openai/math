module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Outfit
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Tickets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.HighTrip
public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Escorting high passengers
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.Valid] [B.R.NeutralTensor]

variable [B.R.wires.Complete] {k : ℕ} {X : B.R.N}

omit [B.R.wires.Complete] in
lemma pair_eq [B.R.wires.Independent] (X Y : B.R.N) :
    B.R.wires.pair X Y = team (B.R.ofN X) (B.R.ofN Y) := by
  apply IndepPair.ext <;> apply DFunLike.ext <;> intro x
  · exact B.R.wires_cyl x Y
  · exact B.R.wires_lcyl X x

namespace Rig
variable [B.D.sub.sys.Attained] (B) (f : Stair (B.R.wires.pred X) k)
  {t : ℝ} (ht : 0 ≤ t)

def chart : Manifest (B.R.ofN X) where
  ι := Fin k
  x i := f.rung (i.val + 1)
  win := B.D.sub.incl ((proj B.D.sub.incl f.score).ge t)
  t := t
  tn := ht

omit [B.Valid] in
lemma profit (z : B.R.wires.pred X) :
    (chart B f ht).profit z = f.score.pair (.ind z) - t * rk z := by
  rw [Stair.pair_ind,Finset.sum_range]
  rfl

variable [TierKit]

omit [B.Valid] in
lemma lift (Y : B.R.N) :
    (chart B f ht).lift (B.R.ofN Y) = chart B (f.map (B.R.wires.rankCyl Y)) ht := by
  simp only [chart, Manifest.lift, Stair.score_map]
  rw [TierKit.cyl _ _ f.bounded.l2, RankHom.ge_mapScore]
  simp only [Stair.map,WireSys.rankCyl_apply,WireSys.Emb.app_cyl,Arith.wires_cyl]
  rfl

variable {B} (r : Rig B)

lemma maximizes :
    r.S.Has (chart B f ht).win ∧ ∀ z, r.S.Has z →
      (chart B f ht).profit z ≤ (chart B f ht).profit (chart B f ht).win := by
  let w := (proj B.D.sub.incl f.score).ge t
  refine ⟨(r.store _).mp w.property,fun z hz => ?_⟩
  let x : B.D.sub.sys.pred X := ⟨z,(r.store _).mpr hz⟩
  change (chart B f ht).profit (B.D.sub.incl x) ≤
    (chart B f ht).profit (B.D.sub.incl w)
  rw [profit,profit,WireSys.Emb.rk_app,WireSys.Emb.rk_app]
  exact TierKit.opt _ f.bounded.l2.l1 _ _

lemma licensed : (chart B f ht).Permit r.S := by
  intro T ht'
  have h := lift B f ht ht'.inN
  change (chart B f ht).lift T = _ at h
  rw [h]
  exact maximizes _ ht r

lemma wise : (chart B f ht).Wise r.S := by
  intro T ht'
  have h := lift B f ht ht'.inN
  change (chart B f ht).lift T = _ at h
  rw [h]
  apply licensed

variable {tr : Trip}
include r

include ht in
/-- Fixed-trip packing as a strike bound; no low-side embedding needed. -/
lemma packing (c : Compass tr (1/50)) {y : ℕ → (B.R.ofN X).Cut}
    (hy : Cheap tr.u.f y) {s : ℝ} (hs : Tendsto (fun i => rk (y i)) tr.u.f (𝓝 s)) :
    let z := (proj B.D.sub.incl f.score).ge t
    ∑ i ∈ Finset.range k, tr.spot B.P (fun _ => f.rung (i+1)) y ≤
      t * s + (f.score.pair (.ind (B.D.sub.incl z)) - t * rk z) := by
  intro z
  rw [Finset.sum_range, ← B.D.sub.incl.rk_app z, ← profit B f ht]
  exact r.ships tr c (B.R.neutral_ofN X) (wise f ht r) hy hs

omit r [TierKit] in
private lemma mixRank {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [MetricSpace L] [RankMetric L] {F : Score L} {b s : ℝ} (hb : 0 ≤ b)
    (h : F.InRange 0 b) (hs : 0 ≤ s) (hs' : s ≤ rk (⊤ : L)) :
    ∃ t ≥ 0, ∃ p ∈ Set.Icc (0 : ℝ) 1,
      p * rk (F.ge t) + (1 - p) * rk (F.gt t) = s := by
  let S := {t | t ≤ b ∧ s ≤ rk (F.ge t)}
  have z : 0 ∈ S := ⟨hb, by rwa [h.ge_eq_top le_rfl]⟩
  have bd : BddAbove S := ⟨b, fun _ hx => hx.1⟩
  let t := sSup S
  have high : s ≤ rk (F.ge t) := by
    apply ge_of_tendsto ((continuous_rk.tendsto _).comp (F.tendsto_ge_left t))
    filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨v, hv, lt⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨0, z⟩) hu
    exact hv.2.trans (rk_mono (F.ge_antitone lt.le))
  have low : rk (F.gt t) ≤ s := by
    apply le_of_tendsto ((continuous_rk.tendsto _).comp (F.tendsto_ge_right t))
    filter_upwards [self_mem_nhdsWithin] with u hu
    change t < u at hu
    change rk (F.ge u) ≤ s
    rcases le_or_gt u b with h' | h'
    · exact le_of_not_ge fun hx => hu.not_ge (le_csSup bd ⟨h', hx⟩)
    · rwa [h.ge_eq_bot h', rk_bot]
  refine ⟨t, le_csSup bd z, ?_⟩
  exact intermediate_value_Icc (f := fun p => p * rk (F.ge t) + (1 - p) * rk (F.gt t))
    zero_le_one (by fun_prop) (by simpa using And.intro low high)

open scoped RankMetric in
/-- Fixed-trip packing: charge to tests at the corresponding rank quantile of
the scalar projection (mix of inclusive and strict tiers). -/
lemma packing_mix (c : Compass tr (1/50)) {y : ℕ → (B.R.ofN X).Cut}
    (hy : Cheap tr.u.f y) {s : ℝ} (hs : Tendsto (fun i => rk (y i)) tr.u.f (𝓝 s)) :
    let F := proj B.D.sub.incl f.score
    let bill := fun z => f.score.pair (.ind (B.D.sub.incl z))
    ∃ t, ∃ p ∈ Set.Icc (0 : ℝ) 1, p * rk (F.ge t) + (1 - p) * rk (F.gt t) = s ∧
      ∑ i ∈ Finset.range k, tr.spot B.P (fun _ => f.rung (i + 1)) y ≤
        p * bill (F.ge t) + (1 - p) * bill (F.gt t) := by
  intro F bill
  have sn := ge_of_tendsto' hs (fun i => rk_nn (y i))
  have sh : s ≤ rk (⊤ : B.D.sub.sys.pred X) :=
    le_of_tendsto' hs fun i => rk_mono (le_top : y i ≤ ⊤)
  obtain ⟨t', pos, p, hp, rank⟩ := mixRank (F := F) (by positivity)
    (TierKit.inRange _ f.range) sn sh
  refine ⟨t', p, hp, rank, ?_⟩
  set a := ∑ i ∈ Finset.range k, tr.spot B.P (fun _ => f.rung (i + 1)) y
  have cont : Continuous bill := by
    simp_rw [bill, Stair.pair_ind]
    apply continuous_finsetSum
    intro i _
    refine continuous_rk.comp (continuous_const.inf ?_)
    exact (B.D.sub.incl.rankHom X).continuous
  have l : a ≤ t' * s + (bill (F.ge t') - t' * rk (F.ge t')) :=
    packing f pos r c hy hs
  have g : a ≤ t' * s + (bill (F.gt t') - t' * rk (F.gt t')) := by
    have z : Tendsto id (𝓝[>] t') (𝓝 t') := tendsto_id.mono_left nhdsWithin_le_nhds
    have w := F.tendsto_ge_right t'
    apply ge_of_tendsto ((z.mul_const s).add (((cont.tendsto _).comp w).sub
      (z.mul ((continuous_rk.tendsto _).comp w))))
    filter_upwards [self_mem_nhdsWithin] with u (hu : t' < u)
    exact packing f (pos.trans hu.le) r c hy hs
  have hp₀ := hp.1
  have hp₁ := sub_nonneg.mpr hp.2
  linear_combination p * l + (1 - p) * g - t' * rank

variable {f}

lemma fair (h : Ticket B.D.sub.incl f) : ∀ tr, Compass tr (1/50) →
    Fair (V := B.R.ofN X) tr B.P f := by
  intro tr c y hy
  obtain ⟨s,hs⟩ := tr.limit_size y
  apply Falling.lim tr.pos tr.mass ((tendsto_finsetSum (Finset.range k)
      (fun j _ => tr.tendsto_read r.valid (fun _ => f.rung (j+1)) y)).sub
        ((tr.mass.mul_const _).mul hs))
  rw [sub_nonpos, mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ tr.pos.le
  have billed (z) : f.score.pair (.ind (B.D.sub.incl z)) ≤ k / 2 * rk z := by
    apply sub_nonpos.mp
    simpa [Stair.test_eq] using h z
  obtain ⟨u, p, hp, rank, pack⟩ := packing_mix f r c hy hs
  rw [← rank, mul_add, mul_left_comm ((k : ℝ) / 2) p, mul_left_comm ((k : ℝ) / 2) (1 - p)]
  exact pack.trans (add_le_add (mul_le_mul_of_nonneg_left (billed _) hp.1)
    (mul_le_mul_of_nonneg_left (billed _) (sub_nonneg.mpr hp.2)))

end Rig

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
