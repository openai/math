module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SparkKick
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PulseRestore

/-!
# Igniting the first pulse
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {u : Basis} {d : DialWeight u.single}
variable {l : Look T u.U p} {t : PosReal}

open Card
variable [VerticalSystem] [CatalystAPI] [PacketAPI] [Pricing] [Digit.RowAPI]

open Real

omit [CatalystAPI] [Digit.RowAPI] in
lemma like_warm (k : Spark p A) (l : Look T u.U p)
    (h : log (k.w.b/k.w.a) = log (Nat.card A)) :
    Like l.f (Card.warm p A k.w.h) (flash k) := by
  left
  unfold Curved
  filter_upwards with j
  unfold flash Card.warm
  rw [← k.beam.zero j.ear.r]
  have hM : 0 ≤ (j.m:ℝ) := by positivity
  have hz := add_nonneg hM k.w.nonneg
  have h1 : k.beam.weight * k.beam.t.moment 1 = log (Nat.card A) := by
    change 1 * log (k.w.b/k.w.a) = _
    rwa [one_mul]
  have h2 : k.beam.weight * k.beam.t.moment 2 = log (Nat.card A) := h1
  constructor
  · convert k.beam.law j.ear.r hz le_rfl hM k.w.nonneg using 1
    rw [h1,h2,warmth]; ring
  · convert k.beam.law j.ear.r hM k.w.nonneg hz le_rfl using 1
    rw [h1,h2,warmth]; ring

omit [VerticalSystem] [CatalystAPI] [PacketAPI] [Pricing] [Digit.RowAPI] in
private theorem unit {t : ℝ} (ht : 0 < t) (x : unitBall (Cp p))
    (hx : IsUnit (depthMk p t x)) : ‖(x : Cp p)‖ = 1 := by
  obtain ⟨y,hy⟩ := depthMk_surjective p t ↑(hx.unit⁻¹)
  have h : depthMk p t (1 - x*y) = 0 := by
    rw [map_sub,map_one,map_mul,hy,IsUnit.mul_val_inv,sub_self]
  have z := (depthMk_eq_zero p).mp h

  apply le_antisymm x.2
  by_contra! v
  have hy' : ‖(y : Cp p)‖ ≤ 1 := y.2
  have i : ‖(x : Cp p)*y‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy').trans_lt v
  have j : ‖1-(x : Cp p)*y‖ < 1 := z.trans_lt (exp_lt_one_iff.mpr (by linarith))
  have := (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt j i)
  simp at this

omit [VerticalSystem] [CatalystAPI] [PacketAPI] [Pricing] [Digit.RowAPI] in
private theorem firefly (z : A → ZMod p) (hz : Function.Injective z)
    {t : ℝ} (ht : 0 < t) (hl : t ≤ logP p) :
    ∃ (y : A → unitBall (Cp p)) (d : ZMod p →+ DepthRing p t),
      Ignites y (Nat.card A) ∧ (∀ i, d (z i) = depthMk p t (y i)) ∧ (∃ i, IsUnit (d i)) := by
  have hp := depth_pow_zero p 1 (t := t) (by simpa)
  rw [pow_one] at hp
  let d := ZMod.castHom (ringChar.dvd hp) (DepthRing p t)
  choose y hy using fun i => depthMk_surjective p t (d (z i))
  refine ⟨y,d.toAddMonoidHom,
    ⟨Unit,A,inferInstance,inferInstance,(Equiv.punitProd A).symm,rfl,?_⟩,
    fun i => (hy i).symm,1,(isUnit_one.map d)⟩
  intro i j _ ne
  apply unit ht (y i - y j)
  rw [map_sub,hy,hy,← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hz.ne ne))).map _


lemma kick_act (l : Look T u.U p) (z : A → ZMod p) (x h q : ℝ)
    (hA : 2 ≤ Nat.card A) (hz : Function.Injective z) (hh : 0 < h) (hq : h ≤ q) :
    Kick u l.f (primeLab p) (pulse p x (rate A) h) z (Card.warm p A h) q := by
  let P := logP p
  have hP : 0 < P := logP_pos _
  obtain ⟨j,hj⟩ := exists_nat_gt ((-log (P/h)-x)/P)
  let b := exp (-(x+j*P))
  have hb : 0 < b := exp_pos (-(x+j*P))
  have hl : b*h ≤ P := by
    rw [← le_div_iff₀ hh]
    exact (le_log_iff_exp_le (div_pos hP hh)).mp (by linarith [(div_lt_iff₀ hP).mp hj])
  let M := (Nat.card A : ℝ)
  have hM : 1 < M := by unfold M; exact_mod_cast hA
  have h0 : 0 < M := by linarith
  have hMp : M ≤ p := by
    have n := Nat.card_le_card_of_injective z hz
    rw [Nat.card_eq_fintype_card (α := ZMod (p:ℕ)), ZMod.card] at n
    unfold M
    exact_mod_cast n
  let a := b / M
  have ha : 0 < a := div_pos hb h0
  have ha' : a < b := div_lt_self hb hM
  have he : b ≤ M*a := (mul_div_cancel₀ _ h0.ne').ge
  let w : Sweep p := ⟨a,b,h,ha,ha',he.trans (mul_le_mul_of_nonneg_right hMp ha.le),hh.le⟩

  obtain ⟨y,d,hi,hd,hu⟩ := firefly z hz (mul_pos hb hh) hl
  let k : Spark p A := ⟨w,M,he,y,hi⟩
  have e : log (b/a) = rate A := by
    have : b/a = M := by dsimp only [a]; field_simp [hb.ne']
    rw [this]; rfl
  exact spark k l (primeLab p) d
    (pulse_valid (log_nonneg hM.le) (log_le_log h0 hMp))
    (by
      have g := pulse_cat w.band d hu
      have r : pulse p (-log w.b) (log (w.b/w.a)) w.h = pulse p x (rate A) h := by
        change pulse p (-log b) (log (b/a)) h = _
        rw [e, show -log b = x + (j:ℤ) • logP p by simp [b,P], pulse_cycle]
      rw [r] at g
      exact g)
    z hd (like_warm k l e) hq

theorem kicks (l : Look T u.U p) : Kicks u l where
  cat := kick_cat l
  act _ := kick_act l

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
