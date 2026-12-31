module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Post
import OAI.NumberTheory.Langlands.BlochKato.SW.Gain

/-!
# The square probe

Fee, share, and voice-square identities. A square probe can
make a non-scalar band posting.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open Post
open scoped RealInnerProductSpace

namespace Square

variable {n : ℕ} {F : Box n}

/-- Off-diagonal kick. -/
def cross (s p : ℝ) (F : Box n) := (s*p) • ((1 : Box n)+F)

def eye (s p : ℝ) (F : Box n) := (s*p) • crowd F

lemma eye_herm (s p : ℝ) (F : Box n) : (eye s p F).IsHermitian := by
  simp [eye,crowd,IsHermitian]

lemma tr_crowd : tr (crowd F) = ‖(1 : Box n) + F‖^2 :=
  tr_left_adj _

variable {s p u v D a c d : ℝ}

private lemma cross_cost (ps : 0 < s) (pu : 0 < u) (pv : 0 < v)
    {r} (tune : u * r = s*p) (cap : p*r ≤ D*a*v) :
    ‖cross s p F‖^2 / (u*v) ≤ s * (D*a*tr (crowd F)) := by
  rw [div_le_iff₀ (mul_pos pu pv),tr_crowd,cross,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  linear_combination (s * u * ‖(1 : Box n) + F‖^2) * cap -
    (s*p*‖(1 : Box n) + F‖^2) * tune

private lemma eye_cost (rot : Spin F) (ps : 0 < s) (pv : 0 < v)
    {k} (cap : 8 * (s*p^2) ≤ k * v^2) :
    ‖eye s p F‖^2 / v^2 ≤ 2 * s * k * block n := by
  rw [div_le_iff₀ (pow_pos pv _),eye,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    block_eq_card]
  linear_combination
    (2 * s * (Fintype.card (Sq n) : ℝ)) * cap + (s*p)^2 * rot.crowd_sq

lemma fee (rot : Spin F) (ps : 0 < s) (pu : 0 < u) (pv : 0 < v)
    {r} (tune : u * r = s*p) (cap : p*r ≤ D*a*v)
    (over : 8 * (s*p^2) ≤ D * (c-a*d) * v^2) :
    D * ticketFee c d a (crowd F) ≤
      -(probeFee (cross s p F) (eye s p F) u v / 2 / s) := by
  rw [le_neg, div_le_iff₀ ps,ticketFee,probeFee]
  linear_combination
    cross_cost (F:=F) ps pu pv tune cap + eye_cost rot ps pv over / 2

lemma pays {M : Box n} (h : M.PosSemidef) (nd : 0 ≤ d) (sp : 0 ≤ s*p)
    (cap : D*c ≤ s*p*d) :
    D * tr (share d c (crowd F) * M) ≤ (s*p) * tr (crowd F * M) := by
  have nn : 0 ≤ tr (crowd F * M) := tr_nonneg_gram h _
  unfold share
  split
  · rename_i z
    rw [z,mul_zero] at cap
    rw [smul_mul_assoc,one_mul,tr_smul,← mul_assoc]
    exact (mul_nonpos_of_nonpos_of_nonneg cap (tr_nonneg h)).trans (mul_nonneg sp nn)
  · rename_i z
    rw [smul_mul_assoc,tr_smul,← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (lt_of_le_of_ne nd (Ne.symm z))).mpr cap) nn

variable {m : Type} [Fintype m]
  {x y z δ w : Vox n m} {M : Box n}

private lemma tap_eq (ps : 0 < s) (e : δ = ((1 : Box n) + F) * y - x) :
    tapPrice s (cross s p F) (eye s p F) u v s M x y =
      (s*p) * tr (crowd F * M) + spend s (s*p) x - spend s (s*p) δ -
        probeFee (cross s p F) (eye s p F) u v / 2 / s := by
  rw [tapPrice, cross,eye,smul_mul_assoc,tr_smul,smul_mul,smul_mul,
    real_inner_smul_right,real_inner_smul_right,e,spend,spend,
    norm_sub_sq_real, real_inner_comm _ x, crowd, ← pow_gram]
  field_simp; ring

lemma costs {f : Fork} (rot : Spin F)
    {base extra} (pay : base ≤ (f.s*p) * tr (crowd F * M))
    (cost : extra ≤ -(probeFee (cross f.s p F) (eye f.s p F) u v / 2 / f.s))
    (e : δ = ((1 : Box n) + F) * y - x)
    (stop : w = F*z) :
    spend f.s (f.s*p) x + spend f.y (-(f.s*p)) z + (base + extra) ≤
      bounce f (-(f.s*p)) w δ + tapPrice f.s (cross f.s p F) (eye f.s p F) u v f.s M x y := by
  rw [bounce,stop,rot.echo,tap_eq f.spos e]
  unfold spend
  linear_combination pay + cost

end Square

end OAI.NumberTheory.Langlands.BlochKato.SW
