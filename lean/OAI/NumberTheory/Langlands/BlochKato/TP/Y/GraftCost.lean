module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.River
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Backdrop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.GraftDeal
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Price the graft by moving up to the full phase modulus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

namespace Fare

theorem bill_radius (p : Fare) {n : ℝ} (hn : 1 ≤ n) :
    100*p.H*(100*p.H*p.bill n) ≤ (p.H*n)^320*p.T/2 := by
  have h₀ := p.Hpos.le
  have n₀ := zero_le_one.trans hn
  have h₁ : 1 ≤ p.H := by linarith [p.big]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), mul_pow]
  have cmp : 100*100*20*2 ≤ p.H^286 :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) p.big 20).trans
      (pow_le_pow_right₀ h₁ (by decide)))
  calc
    _ = (100*100*20*2*p.H^34)*n*p.T := by unfold bill; ring
    _ ≤ _ := by
      rw [show 320=286+34 by rfl, pow_add]
      have t₀ := p.Tpos.le
      gcongr
      exact le_self_pow₀ hn (by decide)

end Fare

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {m n : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

variable {D : ℕ →₀ Pole K} {T H : ℝ}

section
omit [Code.Phases] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
omit [Quartic] [Package] in
theorem twig_lift (e : m ∣ n) {x : twig W (bench D) m}
    (hx : W.B.Bounded (bench D) T x.val) :
    ∃ y : twig W (bench D) n, W.B.Bounded (bench D) T y.val ∧ drip W e y.val = x.val := by
  obtain ⟨t,meas,tiny,eq⟩ := hx
  exact ⟨⟨_,integer_slot W.E W.excellent.radial.closed meas⟩,
    ⟨t,meas,tiny,rfl⟩,(drip_intOf e t).trans eq⟩

theorem spill_gauge [NeZero m] [NeZero n] (cur : Current W) (e : m ∣ n) (high : 1 ≤ T/2)
    {y} (ym : y ∈ leaf W (bench D) n) (hy : W.B.Gauge (bench D) (T/2) y) :
    W.B.Gauge (bench D) T (spill W e y) := by
  obtain ⟨x,rfl⟩ := splash_surj W D ym
  have fee := (cur D).fee e high (x := x) hy
  rw [mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0)] at fee
  exact fee

end

variable [RadAPI] [ActorLaws] [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]
variable {r : ℕ} [NeZero m] [NeZero n] [NeZero r]

theorem Scene.graft_cost (h : Scene R W) (cur : Current W) (over : Overtone W)
    (fresh : Dew w (bench D) z) {q} (hit : Paint χ.weight r q) (e : m ∣ n*r)
    (hH : 2 ≤ H) (hT : 1 ≤ T) (x : twins W (bench D) m)
    (hx : W.B.Bounded (bench D) T x.1.val) (hy : W.B.Bounded (bench D) T x.2.val) :
    W.E.Force (320*Studio.boxVol w.b D / H) fun a =>
      W.B.Gauge (bench D) ((H*n)^320*T)
        (a • (graft W (bench D) z q e x).val) := by
  let p : Fare := ⟨r,T,H,hit.large,hT,hH⟩
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have high : 1 ≤ (H*n)^320*T/2 := by
    rw [mul_comm _ T]
    simpa only [mul_one] using fee_large hT (u := 1) le_rfl
      (hH.trans (le_mul_of_one_le_right (by linarith only [hH]) hn)) (k := 320) (by decide)
  obtain ⟨u,hu,s⟩ := twig_lift e hx
  obtain ⟨v,hv,t⟩ := twig_lift e hy
  let y : twins W (bench D) (n*r) := (u,v)
  have cost := h.yard.graft_deal p rfl fresh hit h.rendered
    (h.assembly.market _).ward (x := y) hu hv

  rw [Chart.vol_bench w rfl] at cost
  refine cost.imp fun a pay => ?_
  have same := h.yard.graft_red fresh hit over hit
    (by rw [Nat.div_self (NeZero.pos r), one_smul])
    (dvd_refl r) e (dvd_refl _) e (x := x) (x' := y) s t
  rw [← same, ← W.E.equivar_linearMap]
  exact spill_gauge cur e high
    ((leaf W _ _).smul_mem (W.E.of a) (graft W _ _ _ _ y).property)
    (pay.mono W.excellent.radial.closed (p.bill_radius hn))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
