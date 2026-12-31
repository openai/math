module

public import OAI.NumberTheory.Langlands.WindowMedian
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedSp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.WireSys.Sample.CommonSpectator

/-!
Assuming common spectators, window descent reduces to exact descent.
Use the arithmetic metric completeness on subobjects.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open MeasureTheory

variable {R : Arith}

namespace Place

variable (v : R.Place) {a b : ℝ} {X : R.B}

private lemma avg_red (p : (v.redPP a b).pred X) :
    ∫ e, e.redLen a b p ∂v.law = v.redLen a b p :=
  v.integral_len (v.isLocal_red_obj p)

private lemma red_cyl (Y : R.B) (p : (v.redPP a b).pred X) :
    v.redLen a b ((v.redTensor a b).cyl Y p) = v.redLen a b p * R.rank (R.gen Y) := by
  rw [← avg_red, ← avg_red]
  simp_rw [Eval.redLen_cyl]
  rw [integral_mul_const]

private def lenW : (v.redPP a b).toRawPP.Length where
  val p := v.redLen a b p / width a b
  bot := by intro; rw [RawPP.Length.bot, zero_div]
  add f p := by rw [(v.redLen a b).add f p, add_div]

variable (h : 0 < width a b)

include h in
private lemma lenW_top (X : R.B) :
    v.lenW (⊤ : (v.redPP a b).pred X) = R.rank (R.gen X) := by
  change v.redLen a b _ / _ = _
  rw [redLen_top, mul_div_cancel_left₀ _ h.ne']

private def sys : WireSys R.B where
  toPP := v.redPP a b
  len := v.lenW
  strict := fun _ _ _ lt => div_lt_div_of_pos_right (v.redLen_strict a b lt) h
  ten := v.redTensor a b
  len_unit := (lenW_top v h _).trans R.rank_unit
  len_cyl Y _ p := by
    erw [lenW_top v h Y]
    change v.redLen a b _ / _ = v.redLen a b p / _ * _
    rw [red_cyl]; ring

private lemma mass (X : R.B) : (sys v h).mass X = R.rank (R.gen X) := lenW_top v h X

private lemma dist_sys (p q : (sys v h).pred X) :
    dist p q = (v.redLen a b).dist p q / width a b := by
  rw [RankPP.dist_eq]
  exact (sub_div ..).symm

private lemma rescale_complete {S T : Type} [MetricSpace S] [MetricSpace T] [CompleteSpace S]
    (f : S → T) (hf : Function.Surjective f) {c : ℝ} (hc : 0 < c)
    (he : ∀ x y, dist (f x) (f y) = dist x y / c) : CompleteSpace T := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose g hg using fun n => hf (u n)
  have h : CauchySeq g := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hu ⊢
    simp_rw [← hg, he] at hu
    simpa only [div_mul_cancel₀ _ hc.ne', zero_mul] using hu.mul_const c
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨f x, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  simp_rw [← hg, he]; simpa using hx.div_const c

private lemma complete [R.Complete] (X : R.B) : CompleteSpace ((sys v h).pred X) := by
  let : IsTorsion (v.red a b X) := (v.isLocal_red a b X).isTorsion
  let f : Sb (v.red a b X) → (sys v h).pred X := fun x => x
  refine rescale_complete f (fun _ => ⟨_,rfl⟩) (mul_pos v.weight_pos h) fun x y => ?_
  rw [dist_sys, ← div_div, dist_eq_rdist, rdist_eq]
  exact congrArg (· / _) (sub_div ..).symm

private def sample (s : v.Stamp a b X) : (sys v h).Sample X :=
  ⟨s.Y, by rw [mass]; exact s.pos, s.p⟩

private lemma sample_D (s t : v.Stamp a b X) :
    (sample v h s).D (sample v h t) = s.replica t (v.redLen a b) / width a b := by
  rw [WireSys.Sample.D, WireSys.replicaDist, dist_sys, mass, mass, div_right_comm]
  rfl

private lemma sample_err (s : v.Stamp a b X) (x : (sys v h).pred X) :
    s.err x (v.redLen a b) = (sample v h s).err x * width a b := by
  rw [WireSys.Sample.err, dist_sys, mass, div_right_comm, div_mul_cancel₀ _ h.ne']
  rfl

end Place

public theorem realizesStamps [R.Complete] (hc : CommonSpectators R)
    (he : WindowExact R) : RealizesStamps R := by
  intro v a b hab X s hs
  obtain ⟨Y, hy, hp, hf⟩ := hc (fun n => (s n).Y) (fun n => (s n).neutral) (fun n => (s n).pos)
  have h : 0 < width a b := by simp [width, hab]
  have hc' : WireSys.Sample.IsCauchy (fun n => v.sample h (s n)) := by
    refine ⟨?_⟩
    simp_rw [Place.sample_D]
    simpa only [zero_div] using hs.div_const (width a b)
  let := v.complete h (X ⊗ₒ Y)
  obtain ⟨x, hx⟩ := hc'.realize (Y := Y) (by rw [Place.mass]; exact hp)
    (fun n => let ⟨_,_,hZ⟩ := hf n; ⟨_,hZ⟩)
    (he v a b hab X Y hy hp)
  refine ⟨x, ?_⟩
  simp_rw [fun s => v.sample_err h s x]
  simpa only [zero_mul] using hx.tendsto.mul_const (width a b)

public theorem descendsWindows [R.Complete] [RankQuotients.{0}] [R.NeutralTensor]
    (hc : CommonSpectators R) (he : WindowExact R) : DescendsWindows R :=
  (realizesStamps hc he).descendsWindows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
