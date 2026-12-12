module

import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index
public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.Criterion
public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration

/-!
Calibration conclusion.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration

open Grid OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel Circuit
open Filter Real
open scoped _root_.Topology Alphabet

open FourierGates Nonstandard GridEstimates Protocol
section
variable [M : World] [Arith M] [RegisterKit M] {S : Scale} {P : Protocol S}
  {n : Ix} {R : ★ Region}
abbrev recenter (q : P.GridSite) (x : (stereo n R).Register q.thermalData.arena) :=
  x.shift (-P.t.lo)

def LocalCalibration (W : P.Lineup) (q : P.GridSite) (η : ★ ℝ) (x : (stereo n R).Register q.thermalData.arena)
    (w : horn n R) (θ : ★ Spin) : Prop :=
  ∃ (D e : ★ ℝ) (N : ★ ℕ), Limited D ∧ Tiny (e/η) ∧ Standard N ∧
    ☆(Test ⬡(W q.thermalData) D e N x (w θ) ∧
      Caps (⬡(P.t)).l (⬡(P.t)).u x)

end

private theorem marker :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good → ∀ {P : Protocol S} {W : P.Lineup},
      Timed W → ∀ (n : Ix), Finite n.E → ∀ (R : ★ Region) (s : GridParameters S)
      (J : ★ ℝ), Limited J → Tiny (☆(bank ⟨n,R⟩ ⬡(W s) J) / sSqrt S.ρ) := by
  eventually M =>
  intro _ S g P W h n fin R s J j
  have := ‡IndexWorld.event
  have sr : Standard ☆(TensorBand.rank ⟨n,R⟩) := by
    convert n.standard.mul (standard_ofNat 2)
    transfer; simp [TensorBand.rank, AllReal, Nat.card_eq_fintype_card]

  have m := h.marker s n R n.standard
  have ww := (((Limited.ofNat 2).mul (j.add P.good.limited)).mul
    (sr.limited.mul (limited_log (x := 2) (by simp))).sqrt).div_huge g.k.log.sqrt
  convert m.add ww using 1
  transfer +merge
  rw [bank,add_div,Nat.cast_ofNat]

private theorem num [M : Nonstandard.World] [Arith M]
    {p η e k ε r b : ★ ℝ}
    (lp : Limited p) (hy : Tiny η) (hp : 0 < η)
    (ht : Tiny (e/η)) (hk : Huge k) (high : Huge (η*sLog k))
    (hε : 0 < st ε) (hr : Tiny r) (hb : Tiny (b/sSqrt (sLog k))) :
    ∃ d δ, e ≤ δ*η ∧ 0 < d ∧ d ≤ 1 ∧ η ≤ δ ∧
      δ*p^20 ≤ d^3 ∧ 1 ≤ (δ*η)*sLog k ∧ b ≤ d*sSqrt (sLog k) ∧
      5*d ≤ ε ∧ r ≤ δ := by
  let d := min (ε/5) 1
  have dp : 0 < st d := by
    rcases min_choice (ε/5) 1 with h|h <;> rw [show d = _ from h]
    · rw [(limited_of_st_ne_zero hε.ne').st_div (not_tiny_of_st_ne_zero (by simp))]
      simp [hε]
    · simp
  let δ := max (max (e/η) η) (max r (1/(η*sLog k)))
  have low : Tiny δ := (ht.max hy).max (hr.max (Limited.one.div_huge high))

  have ld := limited_of_st_ne_zero dp.ne'
  have t := low.mul_limited (lp.pow 20)
  have a : δ*p^20 ≤ d^3 := (t.limited.lt_of_st_lt (ld.pow 3) (by
    rw [t.st_zero,ld.st_pow]; positivity)).le
  have b' := (hb.limited.lt_of_st_lt ld (by rw [hb.st_zero]; exact dp)).le
  refine ⟨d,δ,(div_le_iff₀ hp).mp (le_max_of_le_left (le_max_left ..)),
    pos_of_st_pos dp,min_le_right .., le_max_of_le_left (le_max_right ..),a,?_,
    (div_le_iff₀ hk.log.sqrt.pos).mp b',
    (le_div_iff₀' (by norm_num)).mp (min_le_left ..),
    le_max_of_le_right (le_max_left ..)⟩
  rw [mul_assoc,← div_le_iff₀ high.pos]
  exact le_max_of_le_right (le_max_right ..)

theorem whisper :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good → ∀ {P : Protocol S} {W : P.Lineup},
      Timed W → ∀ {R : ★ Region}, Fit S R →
      ∀ {n : Ix}, Finite n.E → ∀ {q : P.GridSite} {η : ★ ℝ}, Tiny η → 0 < η →
      Huge (η*S.ρ) →
      ∀ {x} {w : horn n R} {θ},
      LocalCalibration W q η x w θ → RadialMatching q w (recenter q x) θ η := by
  obtain ⟨C,hc⟩ := check
  eventually M =>
  rintro _ S g P W h R f n fin q η hy hp high x w θ ⟨D,e,N,l,ht,hn,a⟩
  constructor
  intro J ε r j lj hε hr

  let wx := (stereo n R).cost / S.ρ
  have ww : Limited wx := Wire.narrow_iff.mp (f.small n fin).narrow
  let p := max (max (max D 1) J) (max (max wx P.t.width)
    (max (N : ★ ℝ) (☆C : ★ ℕ)))
  have hc' : Standard ☆C := ‡(standard_fixed C)
  have lp : Limited p := ((l.max .one).max lj).max
    ((ww.max P.good.limited).max (hn.limited.max hc'.limited))
  have pp : ((D ≤ p ∧ 1 ≤ p) ∧ J ≤ p) ∧
      ((wx ≤ p ∧ P.t.width ≤ p) ∧ ((N : ★ ℝ) ≤ p ∧ (☆C : ★ ℕ) ≤ p)) := by
    simp only [← max_le_iff]; exact le_rfl
  obtain ⟨⟨⟨pd,p1⟩,pj⟩,⟨pw,pt⟩,pn,pc⟩ := pp
  have bound := (div_le_iff₀ g.k.log.pos).mp pw
  have m := ‡marker g h n fin R q.thermalData J lj
  obtain ⟨d,δ,u⟩ := num lp hy hp ht g.k high hε hr m
  transfer +merge [a,u,pd,p1,pj,pt,pn,pc,bound,j,hp]
  obtain ⟨v,d₀,done,s,lo,hi,bank,target,base⟩ := u
  exact hc (a.1.mono pd v le_rfl) a.2 p1 le_rfl pt pn pc bound j pj
    d₀ done hp s lo hi bank target base

end OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration
