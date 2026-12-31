module

public import OAI.NumberTheory.Langlands.BlochKato.Phi.Formula
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Contact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg
import OAI.NumberTheory.Langlands.Prism.LossMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Burden

/-!
# Collecting prime losses

Billing by folds gives a lower bound; for scalar slots it is exact
when there are no contacts between folds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}


variable {κ : Type}

/-- Separation into trays by pitch mod log p. -/
def Split.Separates (L : Split F) (p : Nat.Primes) (k : L.I → κ) : Prop :=
  ∀ i j z z', L.a i z ≠ 0 → L.a j z' ≠ 0 → ∀ n : ℤ,
    z'.1.toAdd = z.1.toAdd + n * logPrime p → k i = k j

variable [DecidableEq κ] [Fintype κ]

section
variable {ι : Type} [Fintype ι] (k : ι → κ) {a : ι → Profile F.G}

lemma fitsFiber {w : ℝ} (ha : FitsTuple w a) (c : κ) :
    FitsTuple w (fun i : {i // k i = c} => a i) where
  pair ne := ha.pair (fun e => ne (Subtype.ext e))
  mass := by
    refine le_trans ?_ ha.mass
    rw [← Fintype.sum_fiberwise k]
    exact Finset.single_le_sum (f := fun d => ∑ i : {i // k i = d}, (a i).mass)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Profile.mass_nonneg _)
      (Finset.mem_univ c)

lemma cross_fiber (v : FinPlace F) (h : ∀ i j, k i ≠ k j → overlap v (a i) (a j) = 0) :
    crossSum v a = ∑ c, crossSum v (fun i : {i // k i = c} => a i) := by
  simp_rw [crossSum, overlap_sum_left, overlap_sum_right]
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    Fintype.sum_fiberwise k (fun i => overlap v (a i) (a i))]
  congr 2
  rw [← Fintype.sum_fiberwise k]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Fintype.sum_fiberwise k, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  intro d _ ne
  exact Finset.sum_eq_zero fun j _ => h _ _ (by rw [i.property, j.property]; exact ne.symm)

end

lemma Split.Separates.ink_eq {L : Split F} {p : Nat.Primes} {k : L.I → κ}
    (hk : L.Separates p k) (u : F.G → ℝ) :
    ink p (L.parts u) = ∑ c, ink p (fun i : {i // k i = c} => L.parts u i) := by
  unfold ink
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [cross_fiber k, Finset.mul_sum]
  intro i j ne
  refine overlap_zero ?_
  rintro z z' hz hz' ⟨n,hn,-⟩
  rw [v.property] at hn
  exact (ne (hk i j z z' (of_part_ne hz) (of_part_ne hz') n hn)).elim

namespace Wheel
variable {B : Base} [B.R.Full] (W : Wheel B F)

def tray (p : Nat.Primes) (L : Split F) (k : L.I → κ) (c : κ) (T : F.G → Ticket W.Y) : ℝ :=
  (B.prime p).canSpec.loss W.Z (fun i : {i // k i = c} => W.legs L T i)

namespace Good
variable {W} (hw : W.Good) [Kit] [B.Regular] [B.R.Excess]

include hw

lemma loss_left {ι : Type} [Fintype ι] {a : ι → Profile F.G}
    (pos : 0 < W.w) (ha : FitsTuple W.w a) (p : Nat.Primes) :
    (B.prime p).canSpec.loss W.Z (fun i => (Sb.pair W.X.gen W.Y.gen).left (W.S (a i))) =
      ink p a := by
  have hr := Arith.Specialization.CanRead.pair ((B.prime p).canSpec.can_read .total)
    hw.hs.neutral hw.hy
    (by rw [hw.hs.rank, one_mul]; exact pos) (by rw [hw.hr]; exact one_pos)
  rw [← Arith.Specialization.lossAt_len, hr.loss_left, hw.hr, one_mul,
    Arith.Specialization.lossAt_len, (hw.hs.lossSlots p).loss ha]
  simp_rw [one_mul]
  exact integral_crossSum p _ B

variable {L : Split F} {f : F.G → Profile F.G} {C : ℝ}
  (hf : Shape f W.w C) (hl : L.Good f)
include hf hl

lemma loss_base {p : Nat.Primes} {k : L.I → κ} (hk : L.Separates p k)
    {u} (hu : Bounds C u) {T : F.G → Ticket W.Y} (h : ∀ g t, (T g).b t = u g) :
    W.loss p L T = ∑ c, W.tray p L k c T := by
  have he : W.legs L T =
      fun i => (Sb.pair W.X.gen W.Y.gen).left (W.S (L.parts u i)) := by
    funext i
    simp [legs, leg, h, Split.parts]
  have fits := hl.fits hf hu
  rw [loss, he, hw.loss_left hf.pos fits, hk.ink_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tray, he]
  exact (hw.loss_left hf.pos (fitsFiber k fits c) p).symm

lemma loss_bound [B.R.Ambient] (p : Nat.Primes) (k : L.I → κ)
    {T : F.G → Ticket W.Y} (hT : Tickets C T) :
    ∑ c, W.tray p L k c T ≤ W.loss p L T := by
  obtain ⟨_,_,_,_,_,_,P,h⟩ := (B.prime p).canSpec.has_prismatic .total W.Z
  have hx : P.Proper (W.legs L T) :=
    ⟨hw.legs_indep hf hl hT, h.finite_rational (hw.leg_rational hf hl hT)⟩
  unfold loss tray
  simp_rw [← Arith.Specialization.lossAt_len, h.loss]
  rw [hx.loss_collect k]
  exact le_add_of_nonneg_left (hx.collectProper k).finiteLoss.loss_nonneg

end Good
end Wheel
end OAI.NumberTheory.Langlands.BlochKato.Phi
