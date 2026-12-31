module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Canonical
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Entry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Stress
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Telescope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Kick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Field
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Fill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Track

/-!
# Strict error after paralinearization

[V] D10 conclusion. `err`: vacuum residual minus main operator applied to
variation including canonical lift. The strict estimate (`Duet.err_bound`)
uses:
* the statistical residual split (`Canonical`),
* cap calculation (`Stress`),
* paralinearization (`Telescope`),
* gas tail estimate (here: for the discrepancy of feeding just the low
  metric correction to the statistical script),
* lift bounds and mapping properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped StableAttractors.Price

attribute [local instance] Run.curr

open Red

/-! ## Gas tail -/

section

variable [Cut] [Trial] {u : X 4} {x : State}

/-- Omitted high metric tail; controls unchanged. -/
private def missing (v : Met) : Cell := (v - DSS.low U v, 0)

private theorem reg_missing {v : Met} (hv : Gear.Has per 30 v) :
    Gear.Has per 30 (missing v) :=
  (hv.sub (has_low (hv.lower priced) U_ge _)).prod Gear.has_zero

private theorem endpoint (h : GasLaw u) (hx : Ticket (varCell u x)) :
    gasErr u x = dG (wheel u) (missing x.2) := by
  have hr : Gear.Has per 30 x.2 := hx.metric.2
  unfold gasErr
  have e : dG (wheel u) (feed u x).cell =
      dG (wheel u) (varCell u x - missing x.2) := by
    apply dG_congr rfl rfl
    · have hf : (feed u x).sum = DSS.low U x.2 :=
        DSS.sum_dy ok0_30 hr.2 _
      change (feed u x).sum = x.2 - (x.2 - DSS.low U x.2)
      rw [hf, sub_sub_cancel]
    · exact (sub_zero _).symm
  rw [e, h.sub hx.has (reg_missing hr), sub_sub_cancel]

private theorem gas_err_probe (h : GasLaw u) (d : ℝ) (i : Probe)
    {x : Bool → State} (hx : ∀ k, Ticket (varCell u (x k))) :
    run d i (fun k => gasErr u (x k)) =
      dG (wheel u) (missing (run d i x).2) := by
  simp only [fun k => endpoint h (hx k)]
  have hr (k) : Gear.Has per 30 (x k).2 := (hx k).metric.2
  have hv k := reg_missing (hr k)
  rw [run_lin (f := fun k => missing (x k).2) d i (dG (wheel u)) (h.linear (hv _) (hv _))]
  unfold missing DSS.low
  rw [run_prod, run_sub, run_zero, run_op (DSS.low_temp _ U_ge)
    ok0_30 (fun k => (hr k).2), run_snd]

end

section
open scoped Dominance EvRW

variable [Cut] [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}

private theorem gas_at (h : Tune η s u j x)
    {t : ℝ} (ht : 0.505 ≤ t) (htj : t ≤ j) :
    H t (dG (wheel u) (missing x.2)) (strict η * powN (t-0.505)) := by
  have hb := h.X_norm.metric.middle (u := t+1) (by price) (by price)
  have hv := h.has_h
  have hr : Ev (Gear.Has per 10 x.2) :=
    hv.mono fun h' => h'.2.lower (by price only [h.level.huge])
  have ht' : ⌈t-0.01⌉₊ ≤ ⌊j⌋₊ := Nat.ceil_le.mpr (by rw [h.level.cast_floor]; price)
  have hh := hb.high hr (.all U_ge) (show t-0.01+1 ≤ t+1 by price)
  have ha : Ev (Gear.Has per (j+1) (missing x.2)) := by
    evt [hv, hr]
    exact (hv.2.sub (has_low hr U_ge _)).prod Gear.has_zero
  have hz := h.here.gas_bound (c := missing x.2) (t := t-0.01)
    (by price) (.all (.inl rfl))
    (ha.mono fun g => g.lower (by price only [h.level.huge]))
    (ha.mono fun g => g.lower (by price only [ht', h.level.cast_floor]))
    hh H.zero
  rw [sub_add_cancel] at hz
  exact hz.mono (by dominance only [N_facts, U_facts, h.tiny, beta_info])

private theorem Duet.gas_err (h : Duet η s u j d z) (i : Probe) :
    F j 0 (run d i (fun k => gasErr u (z k))) (strict η) := by
  have e : Ev (run d i (fun k => gasErr u (z k)) =
      dG (wheel u) (missing (run d i z).2)) := by
    evt [h.here.gasLaw, Ev.forall_finite.mpr fun k => (h.tune k).ticket] with hg hx
    exact gas_err_probe hg d i hx
  evrw [e]
  constructor <;> rw [add_zero]
  · simpa only [powN, sub_self, Real.rpow_zero, mul_one] using
      gas_at (h.probe i) le_rfl h.level.half
  · exact gas_at (h.probe i) h.level.half le_rfl

end

/-! ## The main error identity -/

section
variable [Cut] [Trial] {u : X 4} {s : Book} {x : State}

private theorem gauge_undo
    (h : Seat u) (hx : Ticket (varCell u x))
    (hb : Solve.Has per 30 (bump s u x)) :
    T (refAt u) (actual s u x) =
      E (bg u + bump s u x) - cap (refAt u) (actual s u x) -
      dE (bg u) (bump s u x) + L u (bump s u x) -
      Z (bg u) (cmd u x).a := by
  have hc : C (actual s u x).g - (actual s u x).a =
      C (bump s u x) - (cmd u x).a := by
    change C (bg u + bump s u x) - ((wheel u).a + (cmd u x).a) = _
    rw [C_add h.ticket.metric.2 hb.2, h.gauge, add_sub_add_left_eq_sub]
  have ha : Gear.Has per 30 (cmd u x).a := hx.has.snd.snd.fst
  unfold T
  rw [(bright_vac (c := actual s u x) rfl).2, hc, Z_sub _ (C_regular hb.2) ha, h.L_eq hb]
  change E (bg u + bump s u x) - 0 - _ +
    (Z (bg u) _ - Z (bg u) _) = _
  abel

private theorem var_split (h : Seat u) (hx : Ticket (varCell u x)) :
    D u (varCell u x) = L u x.2 +
      (-dG (wheel u) (varCell u x) - dcap (refAt u) (wheel u) (varCell u x)
        - Z (bg u) (cmd u x).a) := by
  rw [← sub_eq_iff_eq_add']
  exact h.split hx

private theorem unlifted (h : Seat u) (hx : Ticket (varCell u x))
    (hw : Solve.Has per 30 (wave s u x)) :
    T (refAt u) (actual s u x) - (D u (varCell u x) + kick s u x x.2) =
      flaw s u x + capErr s u x + gasErr u x + paraErr s u x := by
  have hb : Solve.Has per 30 (bump s u x) := ⟨hw.1.add hx.metric.1, hw.2.add hx.metric.2⟩
  have rwv : Reg (wave s u x) := hw.2.lower priced
  have e : L u (bump s u x) = L u (wave s u x) + L u x.2 :=
    rwv.L_add (hx.metric.2.lower priced) _ _
  rw [gauge_undo h hx hb, var_split h hx, e]
  unfold paraErr
  dsimp only
  rw [h.ein]
  dsimp only [flaw, defect, waveLin, L, bg, capErr, gasErr, refAt]
  abel

private theorem split_state_aux (x : State) (b : Met) :
    (x.2+b, cmd u x) = varCell u x + ((b, 0) : Cell) := by
  change _ = (x.2+b, cmd u x + 0)
  rw [add_zero]

end

variable [Cut] [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}

private theorem Tune.wave_has (h : Tune η s u j x) :
    Ev (Solve.Has per 30 (wave s u x)) :=
  (h.data.sym.mono fun h => h.2.2).and (h.wave_full.has 30)

private theorem Tune.lift_reg (h : Tune η s u j x) :
    Ev (Solve.Has per 30 (lift s u x)) :=
  h.lift_symm.and
    (((h.duet.lift_bound .atLeft).metric.hi.lower roomy).has)

/-- Residual identity separating out the canonical, cap, gas and paralinearization errors. -/
theorem Tune.err_eq (h : Tune η s u j x) :
    Ev (err s u x =
      flaw s u x - L u (lift s u x)
        - lower u (lift s u x, 0) - kick s u x (lift s u x)
        + capErr s u x + gasErr u x + paraErr s u x) := by
  have ka := h.kick_add (h.reg_h.mono fun h => h.2) (h.lift_reg.mono fun h => h.2)
  evt [h.here.seat, h.ticket, h.wave_has, h.lift_reg, ka] with hs hx hw hl ka
  have he := unlifted hs hx hw
  unfold err mainOp
  change _ - (_ + kick s u x (x.2 + lift s u x)) = _
  rw [ka, split_state_aux, hs.D_add hx (.pure hl), sub_eq_iff_eq_add.mp he]
  change _ = _ - (D u (lift s u x, 0) - L u (lift s u x)) - _ + _ + _ + _
  abel

theorem Tune.err_symm (h : Tune η s u j x) :
    Ev ((err s u x).Symm) := by
  have ht : Ev (Ticket (x.2 + lift s u x, cmd u x)) := by
    evt [h.ticket, h.lift_reg] with hx hl
    rw [split_state_aux]
    exact hx.add (.pure hl)
  have hk := h.kick_symm (ht.mono fun h => h.metric.1)
  evt [h.here.seat, h.entry, ht, hk] with hs he ht hk
  exact he.T_symm.sub ((hs.sym ht).add hk)

private theorem Duet.lift_f (h : Duet η s u j d z) (i : Probe) :
    F (j+1) 1 (run d i (fun k => lift s u (z k))) (strict η) :=
  (h.lift_bound i).metric.lower (by price only [h.level.huge])
    (by price only [h.level.le])

private theorem Duet.lift_lower (h : Duet η s u j d z) (i : Probe) :
    F j 0 (run d i (fun k => lower u (lift s u (z k), 0))) (strict η) := by
  let f : ℋ (Bool → Met) := fun k => lift s u (z k)
  have hv : F j 1 (run d i f) (strict η) :=
    (h.lift_f i).lower h.level.half priced
  have hr : Ev (∀ k, Solve.Has per 30 (f k)) :=
    Ev.forall_finite.mpr fun k => (h.tune k).lift_reg
  have hs : Ev ((run d i f).Symm) := by
    evt [hr]
    cases i
    · exact (hr false).1
    · exact (hr true).1
    · exact ((hr true).1.sub (hr false).1).smul _
  have ht : Ev (Ticket (run d i f, 0)) :=
    (hs.and (hv.hi.lower (by price only [h.level.huge])).has).mono fun hb => Ticket.pure hb
  refine (h.here.lower_F h.level ht hv (fun _ => .zero)).congr ?_
  evt [h.here.seat, hr] with hs hr
  symm
  change run d i (fun k => lower u (f k, 0)) = _
  rw [hs.lower_run (fun k => Ticket.pure (hr k)), run_prod, run_zero]

/-- Main error bound on probes. -/
theorem Duet.err_bound (h : Duet η s u j d z) (i : Probe) :
    F j 0 (run d i (fun k => err s u (z k))) (strict η) := by
  have h₀ := ((h.lift_error i).lower h.level.half h.level.le).sub (h.lift_lower i)
  have h₁ := h₀.sub (h.kick_F h.level.huge h.lift_f i)
  refine (((h₁.add (h.cap_err i)).add (h.gas_err i)).add (h.para_err i)).congr ?_
  evt [Ev.forall_finite.mpr fun k => (h.tune k).err_eq] with he
  simp only [he, run_sub, run_add]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
