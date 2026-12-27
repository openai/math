module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Speed.Speed

/-!
# Stocking low points at one scale

The scalar inequalities of Speed and sticker price bounds of Tag
permit sharp costs at low and high points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

open Showcase

variable {p : Problem ι}

structure Stock (A : Agenda p) (N : ℕ) where
  large : (1:ℝ) < N
  ε : ℝ
  εpos : 0 < ε
  εle : ε ≤ 1
  absorb : 16 * ε ≤ rel N (save ι A.k)
  τ : ℝ
  τpos : 0 < τ
  τle : τ ≤ 1
  τsq : 1 / √N = τ ^ 2
  near : exp (2/N) ≤ 1 + ε
  dark : exp (-(Showcase.range ι N / 2)) * (8*p.W) ≤ tiny ι N
  star : 1 / log N ≤ (A.L.degree : ℝ)⁻¹
  slope (i) : 1 / √N ≤ p.a i

  /-- common bound on sticker stamp degrees -/
  M : ℕ
  pos : 0 < M
  sharp (X) (deg : ∀ i, ((p.P i).stamp (X i)).degree ≤ M) :
    (p.W + ∑ i, A.rate τ X i) + (A.tag X).price A.k / √N ≤ (1+ε)*total p X
  high (i) : (p.P i).HighSupply M
  low (i : ι) : Finset (p.P i).Point
  qty_lo (i) : qty ι N ≤ (low i).card
  qty_hi (i) : (low i).card ≤ 2 * qty ι N
  degree (i x) (hx : x ∈ low i) : ((p.P i).stamp x).degree ≤ M
  swing (i x) (hx : x ∈ low i) (g : GQ) (hg : A.L.res g = 1) :
    (p.P i).swing g x ∈ low i
  small (X : Tuple p) (hx : ∀ i, X i ∈ low i) : total p X ≤ (1+ε)*p.W

namespace Stock
variable {A : Agenda p} {N : ℕ} (s : Stock A N)

include s
lemma Npos : (0:ℝ) < N := zero_lt_one.trans s.large

lemma unit_pos : (0:ℝ) < 1 / (N:ℝ)^4 := by have := s.Npos; positivity


lemma triple : (1+s.ε)^3 ≤ 1 + rel N (save ι A.k) := by
  have sq := pow_le_of_le_one s.εpos.le s.εle (show 2 ≠ 0 by decide)
  have cu := pow_le_of_le_one s.εpos.le s.εle (show 3 ≠ 0 by decide)
  linarith only [sq,cu,s.absorb,s.εpos]

end Stock

private lemma high_mono {P : Pencil} {d e} (h : P.HighSupply d) (le : d ≤ e) :
    P.HighSupply e := by
  intro L S hs U u ε pos H
  obtain ⟨y,t,m,more⟩ := h L S hs U u ε pos H
  exact ⟨y,t,m.trans le,more⟩

open Speed in
lemma Agenda.stocked [∀ i, (p.P i).IsArith] (A : Agenda p) :
    ∀ᶠ N in atTop, Nonempty (Stock A N) := by
  choose D hi using fun i ↦ (A.full i).high_supply
  choose B lo using fun i ↦ (A.full i).low_supply (A.table i)
  let K := 1 + univ.sup D + univ.sup B
  have kp : 0 < K := by unfold K; omega
  have dk (i) : D i ≤ K := (le_sup (f := D) (mem_univ i)).trans (by unfold K; omega)
  have bk (i) : B i ≤ K := (le_sup (f := B) (mem_univ i)).trans (by unfold K; omega)
  let d := priceExp ι A.k
  obtain ⟨R,_,rate⟩ := A.rate_bound
  obtain ⟨C,c,price⟩ := A.price_bound
  filter_upwards [eventually_gt_atTop 1, night_exp d, dark (ι := ι) p.W_pos,
    Speed.star _ (inv_pos.mpr (Nat.cast_pos.mpr A.L.degree_pos)),
    eventually_all.mpr (fun i ↦ slopes (aper p i)), rates d R, prices d K c,
    Speed.enough (ι := ι) d K, low_weights (ι := ι) d (∑ i, (p.a i : ℝ)) p.W_pos]
    with N large near dark star slope save₁ save₂ enough cost
  have np : 0 < N := by omega
  have rp := roots_pos d np
  obtain ⟨tp,tl,ts⟩ := tau_spec np
  have lowM (i) := Nat.mul_le_mul_right (roots d N) (bk i)
  have kp' := Nat.le_mul_of_pos_right K rp
  choose T qty₁ qty₂ low using fun i ↦ lo i _ _ rp ((lowM i).trans enough)
  refine ⟨⟨by exact_mod_cast large,micro d N,micro_pos d np,micro_le d np,?_,
    tau N,tp,tl,ts,near,dark,star,slope,
    K * roots d N,kp.trans_le kp',?_,fun i ↦ high_mono (hi i) ((dk i).trans kp'),
    T,qty₁,qty₂,
    fun i x hx ↦ (low i x hx).1.trans (lowM i), fun i x hx ↦ (low i x hx).2.2,?_⟩⟩
  · exact le_of_eq (show 16 * micro d N = rel N (Speed.δ d) by unfold micro; ring)
  · intro X deg
    refine le_trans (add_le_add (rate _ tp.le X)
      (div_le_div_of_nonneg_right (price X _ (kp.trans_le kp') deg) (sqrt_nonneg _))) ?_
    rw [mul_div_right_comm, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (total_pos p X).le
    linarith only [save₁,save₂]
  · intro X hx
    rw [total,add_mul,one_mul]
    apply add_le_add le_rfl
    refine le_trans ?_ cost
    rw [sum_mul]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (low i _ (hx i)).2.1 (aper p i).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
