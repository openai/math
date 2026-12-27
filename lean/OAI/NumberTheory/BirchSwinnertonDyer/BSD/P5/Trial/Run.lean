module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Desk.Cross

/-!
# Putting the pointwise algorithm together

`Motor.Drive`: what we need numerically for the schedule.
`Kit.Equipped`: radius for all primitive operations besides pulse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

namespace Motor

variable (P : Motor)

/-- Depth in cutoff units to pay for the shortening costs. -/
def depth : ℝ := P.β + 4 * P.H 0

theorem two_le_depth : 2 ≤ P.depth := by
  unfold depth
  linarith only [P.one_le_β, P.one_le_H 0]

/-- Output of the outer scheduling, for starting cutoff `a`. -/
structure Outer (J : Desk.Bounds) (u R a : ℝ) (wt : ℕ) where
  r : Route
  n : ℕ
  start : r.a 0 = a
  fits : r.Fits P (1000 * u / 4) J.B n
  lo : J.lo ≤ r.a n
  hi : a ≤ J.hi
  count : n + 1 ≤ J.L
  shift : r.totalH P n ≤ 4 * P.H 0 * a
  divides : J.m * r.weightH P n ∣ wt
  error :
    3 * R * r.a n + (n + 1) * (3 * exp (-(1000 * u))) + n * (2 * J.η) ≤
      exp (-(2 * u))

/-- Schedule spec. `u` is the input size (also allow smaller);
we use size `1000 * u` for primitive operations. `R` rank parameter. -/
structure Drive (J : Desk.Bounds) (u B R : ℝ) (wt : ℕ) : Prop where
  size : 1 ≤ u
  width : B ≤ J.B
  quota : J.L ≤ u
  inner : ∀ a, 0 < a → J.lo ≤ a → a ≤ J.hi →
    Nonempty (Desk.Plan P J (1000 * u) R a)
  inner_wt : J.m ≤ exp (J.L * (1000 * u))
  positive : 0 < wt
  bound : wt ≤ exp ((4 * J.L) * (1000 * u))
  outer : ∀ a, 0 < a → a ≤ exp u → a⁻¹ ≤ exp u →
    Nonempty (P.Outer J u R a wt)

end Motor

variable {C : Type*} [Category* C] [Preadditive C] [Price C] {K : Kit C}

namespace Kit

/-- A radius `Rc` which will suffice for the primitives besides pulse;
together with a pulse radius `Rp` this tells how much cash is needed. -/
structure Equipped (K : Kit C) (P : Accelerator K) (Rc : Radius .lin) : Prop where
  laws : K.Laws
  available (D : Desk K) {r} {Rp : Radius r} {B : ℝ} :
    K.testSize D.N ≤ exp D.v →
    (∀ t, Rc.fee D.v t ≤ D.cash t) →
    (∀ t, Rp.fee D.v t ≤ D.cash t) →
    K.PulseAt Rp D.v B →
    D.Primitives P B

-- To avoid needing radius-add yet: provide constructor with arbitrary Rc
-- dominating three quoted radii.

private theorem basics {Rc : Radius .lin}
    (price : ∀ {v : ℝ}, 1 ≤ v → ∀ x {p t q u},
      |p| ≤ exp v → |t| ≤ exp v → |q| ≤ exp v → |u| ≤ exp v →
      Rc.For v (K.crop x p t q u))
    (D : Desk K) {r} {Rp : Radius r} {B : ℝ}
    (hn : K.testSize D.N ≤ exp D.v)
    (hc : ∀ t, Rc.fee D.v t ≤ D.cash t)
    (hp : ∀ t, Rp.fee D.v t ≤ D.cash t)
    (pulse : K.PulseAt Rp D.v B) :
    D.Basics B where
  crop hp' ht hq hu :=
    .of_price (D.laws.supp_crop D.pair ..)
      (fun _ => price_mono (price D.large D.x hp' ht hq hu _) (hc _) le_rfl)
  pulse s := by
    obtain ⟨f,hs,hf,he,herr⟩ := pulse D.pair hn s.toFits s.pos s.lo s.hi s.long
    exact ⟨f, .of_price hs (fun _ => price_mono (hf _) (hp _) le_rfl), he, herr⟩

theorem equip_three (laws : K.Laws) (crop : K.CheapCrop)
    {P : Accelerator K} (acc : P.Laws) :
    ∃ Rc Rm Rb : Radius .lin, ∀ R : Radius .lin,
      Rc.fee ≤ R.fee → Rm.fee ≤ R.fee → Rb.fee ≤ R.fee → K.Equipped P R := by
  obtain ⟨Rc,hc⟩ := crop
  obtain ⟨Rm,hm⟩ := acc.cheap
  obtain ⟨Rb,hb⟩ := acc.bridges
  refine ⟨Rc,Rm,Rb,fun R hRc hRm hRb => ⟨laws,?_⟩⟩
  intro D _ Rp B hn hR hp pulse
  have c (t) := (hRc D.v t).trans (hR t)
  refine
    { outer := basics hc D.broad hn c hp pulse
      inner :=
        { toBasics := basics hc D.swap hn c hp pulse
          acc := acc
          ticket := ?_ }
      bridges := ⟨Rb, fun _ => (hRb _ _).trans (hR _), hb⟩ }
  intro s p z fits hpz h₁ h₂
  exact .of_price (acc.supp D.swap.pair fits.pos hpz)
    (fun _ => price_mono (hm D.swap.large D.swap.x fits hpz h₁ h₂ _)
      ((hRm _ _).trans (hR _)) le_rfl)

namespace Equipped

/-- Run trial pointwise. Cash can be any common upper bound;
output price uses work at most 100 times quota, and a shift in precision. -/
theorem run
    {P : Accelerator K} {Rc : Radius .lin} (h : K.Equipped P Rc)
    {J : Desk.Bounds} {u B : ℝ} {wt : ℕ}
    (drive : P.Drive J u B K.r wt)
    {rp} {Rp : Radius rp} (pulse : K.PulseAt Rp (1000 * u) J.B)
    (cash : ℝ → ℝ)
    (size : ∀ t, 1000 * u ≤ cash t)
    (cover : Rc.fee (1000 * u) ≤ cash)
    (cover' : Rp.fee (1000 * u) ≤ cash)
    {fee : ℝ → ℝ} {v : ℝ} (hv : v ≤ u)
    (out : ∀ t, 100 * J.L * cash (t + 2000 * u) ≤ fee t) :
    K.TrialAt fee v P.depth B wt := by
  intro x y pair N hn b a p z fits ha hlo hhi hz
  have hu := drive.size
  let D : Desk K :=
    { laws := h.laws, x := x, y := y, pair := pair, N := N
      v := 1000 * u, large := by linarith
      cash := cash, cash_ge := size
      overhead := 0, nonneg := le_rfl }
  have ops : D.Primitives P J.B :=
    h.available D (hn.trans (exp_le_exp.mpr
        (show v ≤ 1000 * u by linarith))) cover cover' pulse
  have stock : D.broad.Stock P.toMotor J := ops.stock drive.inner drive.inner_wt

  replace fits := fits.mono hv
  obtain ⟨o⟩ := drive.outer a ha fits.cutoff fits.inv
  have va : 1 * a ≤ P.depth * a := by
    gcongr
    exact (by norm_num : (1:ℝ) ≤ 2).trans P.two_le_depth
  have zone : K.Zone (D.broad.v / 4) J.B b a p z :=
    { toFits := fits.mono (show u ≤ 1000 * u / 4 by linarith)
      pos := ha
      lo := (mul_le_mul_of_nonneg_right P.two_le_depth ha.le).trans hlo
      hi := hhi.trans (mul_le_mul_of_nonneg_right drive.width ha.le)
      long := by linarith only [va,hz] }
  have reserves : D.broad.Reserves P.toMotor J o.r o.n b p (K.mass b + P.depth * a) z
      (o.r.a 0) p := by
    refine
      { fits := o.fits
        lo := o.lo
        hi := o.start.le.trans o.hi
        count := o.count
        zone := by rw [o.start]; exact zone
        enough := ?_
        tz := hz
        start := le_rfl
        cutoff := le_rfl
        left := ?_
        start_ok := zone.left }
    · rw [o.start, Motor.depth]
      linarith only [o.shift]
    · rw [o.start]
      unfold Motor.depth at hlo
      linarith only [hlo, o.shift, le_mul_of_one_le_left ha.le P.one_le_β]
  have trial := stock.trial reserves wt drive.positive o.divides drive.bound
    (exp (-(2 * v))) (o.error.trans (exp_le_exp.mpr (by linarith)))
  rw [o.start] at trial
  obtain ⟨f, fee, flag, kill, contains, repro⟩ := trial
  refine ⟨f, fee.supp, fun t => price_mono (fee.export_bound ?_) (out t) le_rfl,
    flag, kill, contains, repro⟩
  change 100 * J.L + (0 + 1000 * u) ≤ 2000 * u
  linarith only [hu,drive.quota]

end Equipped
end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
