module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Ballad
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-! Integrating the pairing estimates. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} {k : Keys t ι}
  {E U : B.R.Bundle}

namespace Trio
variable (r : Trio k E U)

variable {r} {I : Box L} {V : (r.t'.S I 0).Cut}
  {y : (t.S I 0).Cut} {K : ι → U.Cut} {pct : ℝ}

variable [Fintype ι] {x : (t.S I 0).Cut} {c d : ℝ}
open _root_.MeasureTheory

variable (r)

omit [Fintype ι] in
lemma worth (k : Keys t ι) (i) : 0 ≤ k.weight i := by
  have h : 0 < (t.S t.home 0).rank :=
    (t.law.rank _ le_rfl).symm ▸ mul_pos t.law.c_pos (t.mass_pos _)
  refine nonneg_of_mul_nonneg_right ?_ h
  rw [← k.rules.share]
  exact rk_nonneg _

omit [Fintype ι] in
lemma bonus_bounded (i x) : (r.bonus i x).Bounded :=
  (r.range.spread i).bounded.add ((Score.bounded_ind _).scale _)

omit [Fintype ι] in
lemma int_noise (i) : Integrable (r.noise i) :=
  ((Score.integrable_rdist_ge (r.bonus_bounded i r.mark).l2.l1
    (r.bonus_bounded i (r.alt i)).l2.l1).comp_sub_right r.b).comp_add_right r.pen

omit [Fintype ι] in
lemma full_noise (i) :
    (∫ a, r.noise i a) = (r.bonus i r.mark).d1 (r.bonus i (r.alt i)) := by
  unfold noise tip
  rw [integral_add_right_eq_self (fun a => rdist
    ((r.bonus i r.mark).ge (a-r.b)) ((r.bonus i (r.alt i)).ge (a-r.b))),
    integral_sub_right_eq_self (fun a => rdist
      ((r.bonus i r.mark).ge a) ((r.bonus i (r.alt i)).ge a)), Score.d1_eq_integral]

lemma int_noiseRate : Integrable r.noiseRate :=
  (integrable_finsetSum _ (fun i _ => (r.int_noise i).const_mul (k.weight i))).const_mul _

variable {r} {W : ℝ}

lemma fee_volume (j : r.Fitting) (w : 0 ≤ W) :
    (∫ a in (0:ℝ)..W, r.noiseRate a) ≤ r.t'.c * r.fee := by
  have p (a) : 0 ≤ r.noiseRate a := mul_nonneg t.law.c_pos.le
    (Finset.sum_nonneg fun i _ => mul_nonneg (worth _ _) (rdist_nonneg ..))
  rw [intervalIntegral.integral_of_le w]
  refine le_trans (setIntegral_le_integral r.int_noiseRate (Filter.Eventually.of_forall p)) ?_
  unfold noiseRate
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (r.int_noise i).const_mul (k.weight i))]
  simp only [integral_const_mul,r.full_noise]
  have e : (∑ i, k.weight i * ((E.tensor U).rank * r.fee)) = (E.tensor U).rank * r.fee := by
    rw [← Finset.sum_mul,k.sum,one_mul]
  change _ ≤ t.c * (E.tensor U).rank * r.fee
  rw [mul_assoc,←e]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (j.price i) (worth _ _)) t.law.c_pos.le

variable (r)

lemma shoulders (w : r.z ≤ W) :
    (∫ a in (0:ℝ)..W, rate (play r.heavy) a) =
      (∫ a in (0:ℝ)..W, level r.light a) + r.t'.c*r.jump := by
  have h := (r.high.cyl r.live).wider le_rfl (sub_le_sub_right w r.b)
  have l := (r.low.cyl r.live).wider le_rfl (sub_le_sub_right w r.b)
  have jump (i) : ((r.hi i).cyl U.gen).mean =
      ((r.lo i).cyl U.gen).mean + (E.tensor U).rank*r.jump := by
    rw [show (E.tensor U).rank = rk (⊤ : (E.tensor U).Cut) from
      (Sb.rk_top (E.tensor U).gen).symm,mul_comm,
      ←(l.spread i).bounded.move_mean]
    congr 1
    ext a : 2
    rw [r.span i,Score.ge_addConst,Score.ge_cyl,Score.ge_addConst,Score.ge_cyl]
  rw [h.song.law.integral h.pos, h.song.exact_size le_rfl,h.total,l.total]
  simp only [jump,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,k.sum]
  rw [show r.t'.c = t.c * (E.tensor U).rank from rfl]
  ring

section
variable {r}

private def Area (f : ℝ → ℝ) (x : ℝ) (W) :=
  IntervalIntegrable f volume 0 W ∧ (∫ a in 0..W, f a) = x

private lemma Area.add {f g x y} (h : Area f x W) (l : Area g y W) :
    Area (fun a => f a + g a) (x+y) W :=
  ⟨h.1.add l.1,by rw [intervalIntegral.integral_add h.1 l.1,h.2,l.2]⟩
private lemma Area.mul {f x} (h : Area f x W) (s : ℝ) :
    Area (fun a => s * f a) (s*x) W :=
  ⟨h.1.const_mul s, by rw [intervalIntegral.integral_const_mul,h.2]⟩

private lemma margin_int (r : Trio k E U) (w : r.z ≤ W) (m n) :
    Area (r.margin m n)
      (m*(∫ a in (0:ℝ)..W,r.noiseRate a)+(n-m*r.frac)*(r.t'.c*r.jump)) W := by
  have p := r.range.pos.trans w
  have d := r.range.wider le_rfl (sub_le_sub_right w r.b)
  have a : Area (fun a => rate (play r.main) a - level r.main a) 0 W :=
    let e := (falling (play r.main)).integrable le_rfl p
    let f := r.range.song.fall.integrable le_rfl p
    ⟨e.sub f, by rw [intervalIntegral.integral_sub e f,d.song.law.integral p,
      d.song.exact_size le_rfl,sub_self]⟩
  have b : Area (fun a => rate (play r.heavy) a - level r.light a) (r.t'.c*r.jump) W :=
    let e := (falling (play r.heavy)).integrable le_rfl p
    let f := (r.low.cyl r.live).song.fall.integrable le_rfl p
    ⟨e.sub f, by rw [intervalIntegral.integral_sub e f,r.shoulders w,add_sub_cancel_left]⟩
  have j : Area r.noiseRate (∫ a in (0:ℝ)..W,r.noiseRate a) W :=
    ⟨r.int_noiseRate.intervalIntegrable,rfl⟩
  simpa only [mul_zero,zero_add] using! ((((a.mul r.frac).add j).mul m).add (b.mul (n-m*r.frac)))

lemma Done.money {p} (h : r.Done I V p) (j : r.Fitting) (w : r.z ≤ W) :
    (∫ a in (0:ℝ)..W, rk (V ⊓ r.loud I a)) - (∫ a in (0:ℝ)..W, rk (V ⊓ r.dry I a)) ≤
    t.mass I * r.t'.c * (r.fee+(p-r.frac)*r.jump) +
      W * (rk V-t.mass I*r.t'.c*p) := by
  have z := r.range.pos.trans w
  have a : Antitone (fun a => rk (V ⊓ r.loud I a)) :=
    fun _ _ t => rk_mono (inf_le_inf le_rfl (slot_anti _ _ t))
  have b : Antitone (fun a => rk (V ⊓ r.dry I a)) :=
    fun _ _ t => rk_mono (inf_le_inf le_rfl (r.acc.dry_anti r.range.song _ _ le_rfl t))
  let l := r.margin_int w (t.mass I) (t.mass I*p)
  rw [← intervalIntegral.integral_sub a.intervalIntegrable b.intervalIntegrable]
  refine (intervalIntegral.integral_mono_on z
    (a.intervalIntegrable.sub b.intervalIntegrable)
    (l.1.add intervalIntegrable_const)
    (fun a _ => h.flow a)).trans ?_
  rw [intervalIntegral.integral_add l.1 intervalIntegrable_const,l.2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linear_combination mul_le_mul_of_nonneg_left (fee_volume j z) (t.mass_pos I).le

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio
