module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Harmonize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Pickup
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert.Ovation
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Levy
import OAI.NumberTheory.Langlands.Score.ThresholdSum

/-! Combining the two estimates. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} [Fintype ι] {k : Keys t ι}
  {E U : B.R.Bundle}

namespace Trio
variable (r : Trio k E U)

variable {κ : Type} [Fintype κ]
open Audit

def error (t : Cable B L) (K : Box L) (W m d : ℝ) :=
  K.upperDepth t.q W - K.lowerDepth t.q W +
    K.band.lower * (m+d+K.age*logPrime t.p)

structure Strong (K : Box L) (V : (r.t'.S K 0).Cut)
    (W m d budget : ℝ) : Prop where
  ok : ∃ p η err : ℝ,
    r.Done K V p ∧ r.frac ≤ p ∧
    rk V ≤ t.mass K * r.t'.c * (p+η) ∧
    0 ≤ err ∧ error t K W m d ≤ err ∧
    K.band.lower * (r.fee+(p-r.frac)*r.jump+W*η)+err ≤ budget

structure Gig (κ : Type) [Fintype κ] (d T : ℝ) (I : Box L) (capital budget : ℝ) where
  fitting : r.Fitting
  chords : r.t'.Chords
  width : 0 < d
  time : 0 < T
  n : ℕ
  last : r.z + t.mass I < n*d
  K : κ → Box L
  sub (i) : K i ≤ I
  mass : t.mass I = ∑ i, t.mass (K i)
  safe (i) : T ≤ (K i).lowerDepth t.p r.pen
  plumb {w} : 0 ≤ w → Plumb (fun i => r.t'.resG I (K i) w)
  split (s : Span B) {w} : s.r ∈ t.split → s.a ≤ s.b → 0 ≤ w →
    Plumb (fun i => s.red.map (r.t'.res I (K i) w))
  V : ∀ i, (r.t'.S (K i) 0).Cut
  bill : Comp.Bill (r.t'.S I 0) (mix (fun i => r.t'.resG I (K i) 0) V)
    (t.mass I*r.t'.c*capital)
  strong i : r.Strong (K i) (V i) (n*d) (t.mass I) d budget

omit [Fintype ι] in
lemma pen_base (I w) : r.main r.pen I w = ⊤ := by
  have x (i) : (r.u i).ge (r.pen-r.b) = ⊤ := by
    have h := r.floor i (-r.b)
    rw [(r.low.spread i).ge_eq_top le_rfl,map_top] at h
    rw [sub_eq_add_neg,add_comm]
    exact top_unique h
  simp only [main, Keys.music, Keys.finger,x]
  exact Etch.top ..

namespace Gig
variable {r} {d T : ℝ} {I : Box L} {C D : ℝ}
  (g : r.Gig κ d T I C D)

@[instance_reducible]
def concert : Concert r.main κ :=
  ⟨_, r.range.song, _, g.fitting.accent, T, g.time, _, r.ppen,
   fun I w _ => r.pen_base I w,
   I,g.K,g.sub,g.mass,g.safe,g.chords,g.plumb,g.split,g.V,g.bill.rat,
   d,g.width,g.n,g.last⟩

lemma size :
    t.mass I*r.frac*r.t'.c ≤ rk g.concert.all := by
  rw [g.concert.all_size,g.mass, Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨p,η,_,h,l,_⟩ := (g.strong i).ok
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l (t.mass_pos _).le) r.t'.law.c_pos.le).trans h.size

lemma cost (i) :
    g.concert.ν i * (g.concert.loudPay i - g.concert.softPay i)
      + g.concert.error i * rk (g.V i) ≤ t.mass (g.K i)*r.t'.c*D := by
  obtain ⟨p,η,e,h,-,u,ez,he,f⟩ := (g.strong i).ok
  let m := t.mass (g.K i) * r.t'.c
  have mz : 0 ≤ m := mul_nonneg (t.mass_pos _).le r.t'.law.c_pos.le
  have z : g.concert.error i * rk (g.V i) ≤ e*m :=
    mul_le_mul he (by
      dsimp [m]
      conv_rhs => rw [mul_comm]
      exact le_trans (rk_mono le_top) ((Sb.rk_top (r.t'.S (g.K i) 0).gen).trans (r.t'.law.rank _ le_rfl)).le)
      (rk_nonneg _) ez
  have lt : g.concert.loudPay i - g.concert.softPay i ≤
      m*(r.fee+(p-r.frac)*r.jump)+g.concert.W*(rk (g.V i)-m*p) :=
    h.money g.fitting (W:=g.n*d) (by linarith [g.last,t.mass_pos I])
  have j : g.concert.loudPay i - g.concert.softPay i ≤
      m*(r.fee+(p-r.frac)*r.jump+g.concert.W*η) := by
    change rk (g.V i) ≤ m * _ at u
    linear_combination lt + mul_le_mul_of_nonneg_left u g.concert.pw
  change g.concert.ν i * (r.fee+(p-r.frac)*r.jump+g.concert.W*η)+e ≤ D at f
  change _ ≤ m*D
  have n : 0 ≤ g.concert.ν i := (g.K i).band.lower_pos.le
  linear_combination z + mul_le_mul_of_nonneg_left j n + mul_le_mul_of_nonneg_left f mz

lemma budget :
    g.concert.prize ≤ t.mass I*r.t'.c*(C+D) := by
  unfold Concert.prize
  rw [mul_add]
  refine add_le_add g.bill.bound ?_
  rw [g.mass,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => g.cost i

lemma tax_bound {F : Score g.concert.hall.Cut}
    (eq : ∀ a, F.ge a = (k.out d (E.tensor U) r.u).ge (t.mass I*a)) :
    Toric.tax (B.prime t.p) T g.concert.hall (F + Score.ind (r.acc.tape d)) ≤
      2*(C+D)/T + d/(t.mass I) := by
  let G := F + Score.ind (r.acc.tape d)
  let m := t.mass I
  have pm : 0 < m := t.mass_pos I
  have eg (a) : G.ge a = tapeNote r.main d (m*a+r.b) ⊔
      tapeNote r.main d (m*(a-1)+r.b) ⊓ r.acc.tape d := by
    unfold G
    rw [← Score.scale_one (F:=Score.ind (r.acc.tape d)),
      Score.ge_add_scale_ind _ _ zero_le_one, eq, eq, r.range.level_out g.width.le,
      r.range.level_out g.width.le]
  have trans : ((G.scale m).addConst r.b).ge = g.concert.wish := by
    funext a
    rw [Score.ge_addConst, Score.ge_scale _ pm, eg, mul_div_cancel₀ _ pm.ne',
      sub_add_cancel,mul_sub,mul_div_cancel₀ _ pm.ne',mul_one,sub_right_comm a,sub_add_cancel]
    rfl
  have h := g.concert.applause _ trans
  rw [Toric.Period.levy_addConst, g.concert.period.levy_scale g.concert.ok _ pm.le] at h
  have rkHall : g.concert.hall.rank = r.t'.c*d := r.t'.rkT g.width.le
  rw [Toric.tax,rkHall,div_le_iff₀ (mul_pos g.time (mul_pos r.t'.law.c_pos g.width))]
  apply le_of_mul_le_mul_left _ pm
  apply le_trans h
  change d * (2*g.concert.prize + T*(r.t'.c*t.mass I*r.frac- rk g.concert.all + r.t'.c*d))
    ≤ m*((2*(C+D)/T+d/m)*(T*(r.t'.c*d)))
  calc
    _ ≤ d*(2*(t.mass I*r.t'.c*(C+D))+T*(r.t'.c*d)) := by
      apply mul_le_mul_of_nonneg_left _ g.width.le
      linear_combination 2*g.budget + mul_le_mul_of_nonneg_left g.size g.time.le
    _ = _ := by
      field_simp [pm.ne',g.time.ne']
      dsimp [m]
      ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Gig
