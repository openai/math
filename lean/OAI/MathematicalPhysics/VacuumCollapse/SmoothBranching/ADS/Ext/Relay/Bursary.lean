module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Verifying width allowances for relay pens

See `Stagecast.Cash`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bursary

set_option autoImplicit false

noncomputable section

open ZoomCalc Stage Desk Silo

section
variable [Zoom] [ArcTheory]

private theorem cauchy {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f g : A → B} {b p : ℝ}
    (hf : ∀ x, Hol f (disc b x)) (hg : ∀ x, Hol g (disc b x))
    (hp : ∀ x, Price p (f x - g x))
    (n : ℕ) (x : A) {v : Fin n → A} (hv : ∀ i, Price 0 (v i)) :
    Price (p - n*b) (iterZ n f x v - iterZ n g x v) := by
  induction n generalizing f g p with
  | zero =>
    rw [iterZ_zero, iterZ_zero, Nat.cast_zero, zero_mul, sub_zero]
    exact hp _
  | succ n ih =>
    rw [iterZ_succ', iterZ_succ', Nat.cast_succ, add_comm (n : ℝ), add_mul, one_mul,
      ← sub_sub]
    refine ih
      (fun y => (hf y).hol_difZ_const (.disc ..) _)
      (fun y => (hg y).hol_difZ_const (.disc ..) _) ?_ (fun i => hv _)
    intro y
    have fAt : HolAt f y := ⟨_, hf y⟩
    have gAt : HolAt g y := ⟨_, hg y⟩
    rw [← fAt.difZ_sub gAt]
    simpa only [add_zero] using
      ((hf y).sub (hg y)).price_difZ_disc (fun z _ => hp z) mem_disc_self (hv (Fin.last n))

end

section
open scoped XPay
variable [Request] [Design] [Forecast] [Zoom]

/-! ## Annual price inequalities

Using only the menu comparisons and those for an adjacent pair.
-/

variable {y z : Slip}

private theorem triangle (h : y.Cut) :
    10^100 * (y.year.η * c 60) < y.dialPrices.Δ ∧
    10^100 * y.dialPrices.Δ < y.year.uCap ∧
    10^100 * y.year.uCap < y.x / y.page.v 243 ∧
    10^100 * y.year.uCap < y.year.charge ∧
    0 < y.year.η ∧ y.year.η ≤ y.year.uCap := by
  simp only [Year.η, Year.uCap, Year.charge, Slip.dialPrices, D.Dial.fees]
  xpay y.pos [h.page]

private theorem width (h : y.Cut) :
    10^100 * y.dialPrices.Δ < y.dialPrices.W ∧
    y.dialPrices.W < rimFee .lite y ∧
    y.dialPrices.W < rimFee .full y := by
  simp only [rimFee, Slip.dialPrices, D.Dial.fees]
  split <;> xpay h.old_pos [h.rate]

private theorem nextYear (a : y.Cut) (b : z.Cut) (h : y.SendsTo z) :
    10^100 * y.dialPrices.Δ < z.dialPrices.Δ ∧
    10^100 * z.dialPrices.Δ < y.year.uCap ∧
    y.year.uCap ≤ z.year.uCap ∧
    y.year.charge ≤ z.year.charge ∧ y.year.η ≤ z.year.η := by
  simp only [Year.η, Year.uCap, Year.charge, Slip.dialPrices, D.Dial.fees,
    h.x, Slip.f]
  xpay y.pos [a.page, h.page, b.page]

variable [Block] [Desk] [Calendar]

private theorem capital (h : y.Tailored) (k : y.Patterns Calendar.dw) : Capital y where
  tailored := h
  patterns := k
  leaflet := by
    refine ⟨rfl, ?_, ?_⟩
    · change 0 < y.X
      rw [h.X]
      exact mon_pos _
    · change ExactPrice _ y.X
      rw [h.X]
      exact .mon _
  pitch a := by eprice [y.year.pos, y.year.width_bounds (Year.penPage a) 20000]
  stitch a := by
    eprice [y.year.width_gap (Year.penPage a) 20000 45000,
      y.year.width_pos (Year.penPage a) 20000]
  ratio a := by
    eprice [y.year.width_pos (Year.penPage a) 45000,
      y.year.width_gap (Year.penPage a) 45000 120000,
      y.year.width_gap (Year.penPage a) 120000 400000]
  moveFee_pitch a := by
    unfold moveFee
    eprice [y.year.pos, y.year.width_bounds (Year.penPage a) 20000]
  η := by
    eprice [k.x_base, Calendar.dw_nonneg]
  Δ := (triangle h.toCut).1
  cap := (triangle h.toCut).2.1
  charge := (triangle h.toCut).2.2.2.1
  W := (width h.toCut).1

variable {w : ℝ} {r : Year.Rank} {k : Crop} {t : Toll}

/-- Edge bandwidth. -/
private theorem wide (p : Capital y)
    (win : 10^100 * (Calendar.dw * s 650 + w + y.fee.finer + y.dialPrices.Δ) < t.charge)
    (budget : t.fee ≤ y.year.η) (hw : 0 ≤ w) :
    t.wide ≤ t.charge := by
  -- Avoid mixing fine block slots with fine menu slots in LP.
  have slack : 0 ≤ Calendar.dw * s 650 + w + y.fee.finer := by
    eprice [hw, Calendar.dw_nonneg, p.tailored.finer_pos]
  generalize Calendar.dw * (s 650 : ℝ) + w + y.fee.finer = x at slack win
  eprice [p.Δ, win, budget, slack, y.pos]

private theorem early (p : Capital y) (startup : y.age = 0) (hw : w ≤ s 650) :
    10^100 * (Calendar.dw * s 650 + w + y.fee.finer + y.dialPrices.Δ) < soft y ∧
    10^100 * y.dialPrices.W < soft y := by
  have hd : Calendar.dw = 1 := p.patterns.d_cases.elim (fun h => by omega) (·.1)
  constructor
  · have small : Calendar.dw * s 650 + w + y.fee.finer ≤ Calendar.dw * s 790 := by
      eprice [p.patterns.finer_mild (by omega), hw, hd]
    have x := small.trans_lt p.patterns.x_base
    have diag : 10^100 * (y.x / y.page.v 245 + y.dialPrices.Δ) < soft y := by
      simp only [Slip.dialPrices, D.Dial.fees, soft]
      xpay y.pos [p.tailored.page]

    exact (mul_lt_mul_of_pos_left (by gcongr) (by norm_num)).trans diag
  · simp only [Slip.dialPrices, D.Dial.fees, soft, startup, beq_self_eq_true, ↓reduceIte]
    xpay y.pos [p.tailored.page]

/-! ## Rates in arbitrary calls -/

variable [AlmanacTables] [Bell] {i : ℤ}

/-- When using rates of an earlier or current year. -/
private theorem budget (p : Capital y) (hw : 0 ≤ w) (room : Roomy t i y w k r)
    (scope : ∀ o, (o = 0 ∨ o = i) → Capital (Calendar.slip o) ∧
      ((Calendar.slip o) = y ∨ (Calendar.slip o).SendsTo y)) :
    Means y w k r t ∧
    10^100 * t.cap < t.charge ∧ (t.cap = 0 ∨ 10^100 * y.dialPrices.Δ < t.cap) := by
  rcases room.rate with ⟨o, ho, hi, h⟩
  obtain ⟨q, hz⟩ := scope o ho
  generalize Calendar.slip o = z at *
  have ⟨gap, gain, tab, rate⟩ :
      10^100 * y.dialPrices.Δ < z.year.uCap ∧
      z.year.uCap ≤ y.year.uCap ∧
      z.year.charge ≤ y.year.charge ∧ z.year.η ≤ y.year.η :=
    hz.elim (fun e => e ▸ ⟨q.cap, le_rfl, le_rfl, le_rfl⟩)
      (fun hy => (nextYear q.tailored.toCut p.tailored.toCut hy).2)
  have c := (triangle p.tailored.toCut).2.2.1

  have v : 0 ≤ Calendar.dw * s 650 + w + y.fee.finer := by
    eprice [hw, Calendar.dw_nonneg, p.tailored.finer_pos]
  have ⟨charge, max⟩ :
      10^100 * (Calendar.dw * s 650 + w + y.fee.finer + y.dialPrices.Δ) < t.charge ∧
      10^100 * y.year.uCap < t.charge := by
    have h := room.charge
    generalize Calendar.dw * (s 650 : ℝ) + w + y.fee.finer = f at v h ⊢
    eprice [v, c, p.cap, y.pos, h]
  have pos : 0 ≤ z.year.uCap :=
    let chain := (triangle q.tailored.toCut).2.2.2.2
    chain.1.le.trans chain.2
  have ⟨e, f, cp, either⟩ :
      t.η = z.year.η ∧ (t.fee = t.η ∨ (6 ≤ r ∧ t.fee = 0)) ∧
      t.fee ≤ t.cap ∧ (t.cap = 0 ∨ t.cap = z.year.uCap) := by
    rcases h with e | ⟨g, e⟩
    · rw [← e]
      exact ⟨rfl, .inl rfl, (triangle q.tailored.toCut).2.2.2.2.2, .inr rfl⟩
    · rw [← e]
      exact ⟨rfl, .inr ⟨g, rfl⟩, le_refl _, .inl rfl⟩
  have cy : t.cap ≤ y.year.uCap :=
    (either.elim (fun x => x.le.trans pos) (·.le)).trans gain
  exact ⟨{
    charge := charge
    upper := hi.trans tab
    W := by
      intro hr hk
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by
        cases k
        case full => exact (width p.tailored.toCut).2.2
        case lite => exact (width p.tailored.toCut).2.1
        case lower => exact False.elim (hk rfl)) (by norm_num)) (room.rim hr)
    pole := room.pole
    η := q.η.trans_eq e.symm
    η_bound := e.le.trans rate
    fee := f
    cap_fee := cp
    cap := cy
    cap_charge := by eprice [cy, max, y.pos]
    wide := wide p charge (f.elim
      (fun x => (x.trans e).le.trans rate)
      (fun x => x.2.le.trans (triangle p.tailored.toCut).2.2.2.2.1.le)) hw
  }, by eprice [cy, max], either.imp_right (fun x => gap.trans_eq x.symm)⟩

private theorem budget_soft (p : Capital y) (hw : 0 ≤ w)
    (fees : Fees t i y w k r) :
    Roomy t i y w k r ∨ Means y w k r t := by
  refine Or.imp_right ?_ fees
  rintro ⟨-, hr, startup, hw', eq, -, cp, max, f, low, hi, cap⟩
  have ⟨paid, wg⟩ := early p startup hw'
  exact {
    charge := paid.trans_le low
    upper := hi
    W := fun _ _ => wg.trans_le low
    pole := by
      rintro rfl
      exact False.elim ((by decide : ¬ (9 : Year.Rank) ≤ 8) hr)
    η := p.η.trans_eq eq.symm
    η_bound := eq.le
    fee := f
    cap_fee := cp
    cap := cap
    cap_charge := max
    wide := wide p (paid.trans_le low) (f.elim
      (fun x => (x.trans eq).le)
      (fun x => x.2.le.trans (triangle p.tailored.toCut).2.2.2.2.1.le)) hw
  }

private theorem schedule (p : Capital y) (hw : w ≤ y.x * c 95) (useYear : y = Calendar.slip i)
    (scheme : t = Toll.base y.year ∨ (6 ≤ r ∧ t = Toll.zero y.year)) :
    Roomy t i y w k r := by
  have tab : t.charge = y.year.charge := by
    rcases scheme with rfl | ⟨-, rfl⟩ <;> rfl
  refine {
    charge := ?_
    rim := ?_
    pole := ?_
    rate := ?_
  }
  · rw [tab]
    have e := p.η
    generalize Calendar.dw * (s 650 : ℝ) = v at e ⊢
    eprice [hw, e, y.pos, p.tailored.finer_old, p.tailored.old_mul]
  · rw [tab]
    intro _
    cases k <;> unfold rimFee <;> simp only <;> eprice [y.pos, p.tailored.old_mul]
  · rw [tab]
    intro _
    eprice [y.pos, p.tailored.old_mul, p.tailored.pole_upper]
  · refine ⟨i, .inr rfl, ?_⟩
    rw [← useYear]
    refine ⟨tab.le, ?_⟩
    rcases scheme with rfl | ⟨g, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨g, rfl⟩

variable [Forecast.Ready] [Aperture] [Vista] [Rider]
variable {p : Province}

private theorem audit {u : Stagebill} (hp : p.OK) (hu : u.OK p) : Audit u := by
  have := hp.compact

  have all (j : ℤ) (r : Calendar.Run j) : Capital (Calendar.slip j) :=
    capital (Calendar.tailored hp.main r) (Calendar.patterns hp.main r)
  have here : Calendar.Run u.i := Calendar.today.mono (by have := hu.index; omega)
  have cap : Capital u.b.slip := by rw [hu.edition.slip]; exact all _ here
  have scope (o) (ho : o = 0 ∨ o = u.i) :
      Capital (Calendar.slip o) ∧
        ((Calendar.slip o) = u.b.slip ∨ (Calendar.slip o).SendsTo u.b.slip) := by
    rw [hu.edition.slip]
    rcases ho with rfl | rfl
    · refine ⟨all _ Calendar.today, ?_⟩
      rcases hu.index with e | e <;> rw [e]
      · exact .inl rfl
      · exact .inr (Calendar.sendsTo Calendar.today)
    · exact ⟨all _ here, .inl rfl⟩
  have dial : Reads u.b.slip.dial u.b.print.year.dial ∧
      Reads u.b.slip.nextDial u.b.print.year.nextDial := by
    rw [hu.edition.slip]
    have link := Calendar.link u.i
    exact ⟨
      ((Calendar.slip _).reads_dial link.age link.oldPage
        (Calendar.year_X _) (Calendar.year_oldX _)).congr
        (hu.edition.year.mono fun e => congrArg _ e.symm),
      ((Calendar.slip _).reads_nextDial link.page (Calendar.year_X _)).congr
        (hu.edition.year.mono fun e => congrArg _ e.symm)⟩
  exact {
    capital := cap
    means := fun h => (budget_soft cap hu.nonneg h).elim
      (fun room => (budget cap hu.nonneg room scope).1) id
    margin := fun h => (budget cap hu.nonneg h scope).2
    base := fun _ _ => schedule cap hu.width hu.edition.slip (.inl rfl)
    zero := fun _ _ h => schedule cap hu.width hu.edition.slip (.inr ⟨h, rfl⟩)
    dial := dial.1
    nextDial := dial.2
  }

/-! ## Movement -/

variable [ArcTheory]

private theorem move {g : Ensemble} (hp : p.OK) (hg : g.OK p) (pair : g.pair) :
    Move g.y.b g.z.b := by
  have := hp.compact
  obtain ⟨iy, iz, change⟩ := hg.pair pair
  have sync : g.y.b.slip.Interlace g.z.b.slip := by
    rw [hg.y.edition.slip, hg.z.edition.slip, iy, iz]
    exact Calendar.interlace hp.main Calendar.today
  have cutY := (audit hp hg.y).capital.tailored.toCut
  have cutZ := (audit hp hg.z).capital.tailored.toCut
  have freq := g.y.b.slip.pos
  have wide : g.y.w ≤ g.y.b.slip.x * c 99 := by eprice [hg.y.width, freq]
  have joint {n} (hn : n ≤ 8) (vx hs) (hs0 : ∀ i, Price 0 (hs i)) :
      Price (moveFee g.y.b.slip)
        (iterZ n (Function.uncurry g.y.b.nom) vx hs -
          iterZ n (Function.uncurry g.z.b.nom) vx hs) :=
    (cauchy
      (fun vx => (hg.y.taut.width.hol vx).mono (disc_anti wide))
      change.width.hol
      (fun vx => change.price vx.1 vx.2) n vx (v := hs) hs0).mono (q := moveFee g.y.b.slip) (by
        unfold moveFee
        refine le_trans (b := _ - 8 * _) ?_ (sub_le_sub le_rfl
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by eprice [freq])))
        eprice [freq])
  have jet {n} (hn : n ≤ 8) (v x hs) (hs0 : ∀ i, Price 0 (hs i)) :
      Price (moveFee g.y.b.slip)
        (iterZ n (g.y.b.nom v) x hs - iterZ n (g.z.b.nom v) x hs) := by
    have eq (b : Brochure) :
        iterZ n (b.nom v) x hs =
          iterZ n (Function.uncurry b.nom) (v,x) (fun i => (0, hs i)) :=
      iterZ_change (P := Prod.mk v) (by intros; simp) (Function.uncurry b.nom) x
    rw [eq, eq]
    exact joint hn _ _ fun i => Price.zero.pair (hs0 i)
  exact {
    interlace := sync
    Δ := (nextYear cutY cutZ sync.toSendsTo).1
    joint := fun v x d hd => by
      simpa only [iterZ_succ, iterZ_zero] using
        joint (n := 1) (by decide) (v,x) (fun _ => d) (fun _ => hd)
    dif := fun v x d hd => by
      simpa only [iterZ_succ, iterZ_zero] using
        jet (n := 1) (by decide) v x (fun _ => d) (fun _ => hd)
    price := fun v x => (change.price v x).mono
      (q := moveFee g.y.b.slip) (by unfold moveFee; eprice [freq])
    jet := jet
  }

end

/-- Verifying the allowances contract. -/
public theorem cash [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
    [Rider] [Forecast.Ready] [ArcTheory] : Cash where
  audit := audit
  move := move

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Bursary.cash
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bursary
