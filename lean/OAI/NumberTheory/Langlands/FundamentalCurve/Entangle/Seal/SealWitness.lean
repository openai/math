module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.WitnessPost
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal.SealClamp
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-! # Interval recovery survives sealing -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal

open Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I} [U.CI]
    {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
    {M : Type*} [CompleteLattice M] [Ranked M]
    {s : I → ℝ} {q : RankLimit U L s M}
    {ι : Type} [Fintype ι]
    {c d : ∀ i, Chart (L i) ι} {e : Chart M ι}
    {f : Filter ℕ} [f.NeBot]
    (h : ∀ i, Seal f (c i) (d i))
    (w : WitnessPost q c e)

include h w

private lemma upper_new X (hx : X ∈ tests ι) (a) (ha : e.reg (q a))
    (b) (hb : e.d X (q a) < b) :
    ∀ᶠ i in U.f, (d i).reg (a i) → s i * (d i).d X (a i) < b := by
  obtain ⟨n,t⟩ := UFrame.CI.exists_tendsto U
  let δ i := 1 / ((n i:ℝ) + 1)
  have t0 : Tendsto δ U.f (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp t
  have aux i : ∃ x, s i * rdist x (a i) ≤ δ i ∧
      ((d i).reg (a i) → (c i).reg x ∧
        s i * (d i).d X (a i) < s i * (c i).d X x + δ i) := by
    have pos : 0 < δ i := by unfold δ; positivity
    by_cases g : (d i).reg (a i)
    · obtain ⟨v,hv,r,t⟩ := (h i).get _ g
      obtain ⟨k,hk,ge⟩ := (((r.const_mul (s i)).eventually
        (gt_mem_nhds (a := δ i) (by simpa))).and
        ((((t X).const_mul (s i)).add_const (δ i)).eventually
          (lt_mem_nhds (lt_add_of_pos_right _ pos)))).exists
      exact ⟨v k, hk.le, fun _ => ⟨hv k,ge⟩⟩
    · exact ⟨_,show s i * rdist (a i) (a i) ≤ _ by simpa using pos.le,
        fun e => (g e).elim⟩
  choose x r g using aux
  have eq := q.eq_iff.mpr (squeeze_zero'
    (q.nonneg.mono fun _ hi => mul_nonneg hi (rdist_nonneg ..)) (.of_forall r) t0)
  obtain ⟨b',le,lt⟩ := exists_between hb
  rw [← eq] at ha le
  filter_upwards [w.upper X hx x ha b' le,
    t0.eventually (gt_mem_nhds (sub_pos.mpr lt))] with i hi v k
  linarith [hi (g i k).1,(g i k).2]

private lemma got_new a (ga : Got q c e a) : Got q d e a where
  regular := ga.regular.mono fun i => (h i).reg
  reg := ga.reg
  tendsto X := by
    have t Y (hy : Y ∈ tests ι) :
        Tendsto (fun i => s i * (d i).d Y (a i)) U.f (𝓝 (e.d Y (q a))) := by
      refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
      · filter_upwards [(ga.tendsto Y).eventually (lt_mem_nhds hb),ga.regular,q.nonneg]
          with i b g p
        exact lt_of_lt_of_le b (mul_le_mul_of_nonneg_left ((h i).le hy g) p)
      · filter_upwards [upper_new h w Y hy a ga.reg b hb,ga.regular] with i b g
        exact b ((h i).reg g)
    obtain ⟨Y,hy,Z,hz,rfl⟩ := (tests_cone ι).exists_sub X
    simpa [Chart.d,mul_sub] using (t Y hy).sub (t Z hz)

public lemma witness [∀ i, CutOK (L i)] : WitnessPost q d e where
  upper := upper_new h w
  intervalRec hx hy le := by
    obtain ⟨a,b,xa,yb,ga,gb,v,t⟩ := w.intervalRec hx hy le
    have da := got_new h w a ga
    have db := got_new h w b gb
    refine ⟨a,b,xa,yb,da,db,v,fun X hx t0 => ?_⟩
    have l := (t _ hx t0).add ((ga.tendsto X).sub (da.tendsto X))
    have r := (t _ hx t0).add ((db.tendsto X).sub (gb.tendsto X))
    rw [sub_self,add_zero] at l r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l r ?_ ?_ <;>
      filter_upwards [ga.regular,gb.regular,q.nonneg] with i u j p
    · linarith [mul_le_mul_of_nonneg_left ((h i).cell_bounds (v i) u j hx t0).1 p]
    · linarith [mul_le_mul_of_nonneg_left ((h i).cell_bounds (v i) u j hx t0).2 p]

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
