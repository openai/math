module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Towing

/-! Confluence of cargoes in a triple window. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith FundamentalCurve.Toric
open scoped Ac

variable {B : Base} [Venue B] {X Y Z : B.R.Bundle}
variable {H : Axes B.R} {D : BrPkt H} {w : ℝ}


lemma share {A : Type*} [CompleteLattice A] [Ranked A] (x y u k : A) :
    rk (x ⊓ u) + rk (y ⊓ u) + gap u k ≤ 2*rk u + gap (x ⊓ y) k := by
  have p := rk_mono (show _ ≤ u from sup_le (inf_le_right (a:=x)) (inf_le_right (a:=y)))
  have i := rk_sup_add_rk_inf (x ⊓ u) (y ⊓ u)
  rw [inf_inf_inf_comm,inf_idem] at i
  rw [gap]
  linarith only [p,i,drift_rk (inf_le_right (a:=x ⊓ y) (b:=u)) inf_le_left k]

def spray : ℝ := 72*τ * 10^41 * 10^41

lemma funnel (s : Span B) (n : 0 < s.time) (p : 0 < X.rank)
    {x} (rx : X.Rational x) (px : rk x ≤ stamp*X.rank)
    {y} (ry : Y.Rational y) (py : 0 < rk y)
    {z} (rz : Z.Rational z) (pz : 0 < rk z)
    {u v}
    (l : ton*(s.time*X.rank)*rk y ≤ rk (u ⊓ s.sp _ (x.tensor y)))
    (m : towTon*(s.time*X.rank)*rk z ≤ rk (v ⊓ s.sp _ (x.tensor z)))
    {k}
    (bridge : gap (s.one X Y Z u ⊓ s.two X Y Z v)
        (s.sp (X.tensor (Y.tensor Z)) (.tensor ⊤ k)) ≤ spray*(s.time*X.rank)*(rk y*rk z)) :
    gap (s.sp (Y.tensor Z) (y.tensor z)) (s.sp _ k) ≤ 0.02*(s.time*rk (y.tensor z)) := by
  by_contra! high
  rw [Sb.rk_tensor] at high
  have h := share (s.one X Y Z u) (s.two X Y Z v)
    (s.sp (X.tensor (Y.tensor Z)) (x.tensor (y.tensor z))) (s.sp (X.tensor (Y.tensor Z)) (.tensor ⊤ k))
  rw [s.rk_one _ _ _ _ _ _ rz,s.rk_two _ _ _ _ _ _ ry,s.size,Sb.rk_tensor,Sb.rk_tensor] at h
  have e : gap (s.sp (X.tensor (Y.tensor Z)) (x.tensor (y.tensor z))) (s.sp (X.tensor (Y.tensor Z)) (.tensor ⊤ k)) =
      rk x * gap (s.sp (Y.tensor Z) (y.tensor z)) (s.sp _ k) := by
    rw [s.spR,s.rect,inf_comm,s.gapR _ _ rx]
  rw [e] at h
  refine (show 1.98*stamp+spray < ton+towTon by
    norm_num [stamp,spray,ton,towTon,τ]).not_ge ?_
  have wt := mul_pos py pz
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos n p) wt)
  linear_combination
    h+bridge + mul_le_mul_of_nonneg_left l pz.le + mul_le_mul_of_nonneg_left m py.le +
    mul_le_mul_of_nonneg_left high.le (rk_nonneg x) +
    1.98 * mul_le_mul_of_nonneg_right px (mul_pos n wt).le

variable {q : Nat.Primes} {ρ z : ℝ}
variable {a : Canal X} {a' : Canal Y} {t : Till X} {t' : Till Y}

local notation "s" => bay B q ρ

lemma Cargo.pos {y} (h : Cargo H w a q t y) (p : 0 < w) : 0 < rk y := by
  linarith [h.thick]

lemma confluent (g : BrLaw (B:=B) H D)
    (r : Route H w a q) (r' : Route H z a' q)
    {y y'} (h : Cargo H w a q t y) (h' : Cargo H z a' q t' y')
    (v : Tow s a a' t t') (n : NoLeak s t)
    (p : 0 < ρ) (l : ρ < 0.0001) (hz : z = q.val*w) :
    CloseTo (B.prime q) (ρ*Real.log q.val) ((H w).E.tensor (H z).E)
      (y.tensor y') (D w z q.val (0.03*w)) 0.02 := by
  have tm : 0 < ρ*Real.log q.val := mul_pos p (Real.log_pos (by exact_mod_cast q.prop.one_lt))
  have st : 0 < (s).time := by rw [sounding_time _ tm.le]; exact tm
  rw [close_gap]
  apply funnel s st r.xpos h.clean.rat h.small h.rat (h.pos r.pos) h'.rat (h'.pos r'.pos)
    (h.arrive tm.le)
    (v.gain r'.right h'.rat (h'.arrive tm.le) n)
  apply ((r.good _ tm.le).choose_spec.bridge g r.wide p.le l hz r'.right).trans
  have rank : ((H w).E.tensor (H z).E).rank = w*z :=
    (B.R.rank_tensor ..).trans (congrArg₂ _ r.rank r'.rank)
  rw [rank,spray]
  have fee := mul_le_mul h.thick h'.thick r'.pos.le (r.pos.le.trans h.thick)
  have pos := mul_nonneg (show 0 ≤ 72*τ by norm_num [τ]) (mul_pos st r.xpos).le
  linear_combination mul_le_mul_of_nonneg_left fee pos

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
