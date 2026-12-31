module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Localization and slow matching

Reflecting proof, ADS freezing.

Compare near primary with a reference layout agreeing on the buffer;
compare in an interior with the frozen scalar solution. Then, in an
interior, the actual solution is slow, by the Wick bootstrap.

The results here are independent of the Script motif: the match datum
(port and route parameter) can be any liftable array, with local slowness
and port constancy in the interior being studied.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc Vapor WGeo
open Mem (Port road pond Palette PaletteOK)

variable [Request] [Design] [Block] [Loom]

abbrev windowPrice : ℝ := 0.22 * Jj

/-- Interior halo for the matching argument. -/
structure Halo (u : ℝ) (i : Site) (p : Site → Port) (t : Site → K) : Prop where
  lower : 0.30 * Jj ≤ u
  upper : u ≤ 0.5 * Jj
  far : mon (-u) ≤ i.steps 0
  port {j} : Site.Touch u i j → p j = p i
  range : t i ∈ Set.Icc 0 1
  plays : PlaysAt u i t
  price {j} : Site.Touch u i j → Price (saving + localWidth) (t j - t i)

variable {i j : Site} {u : ℝ} {p : Site → Port} {x y t : Site → K}

namespace Halo

theorem inner (h : Halo u i p t) : Site.Inner u i := Site.inner_of_le h.far

theorem width (h : Halo u i p t) : windowPrice + saving < u := by price [h.lower]

theorem window_lt (h : Halo u i p t) : windowPrice < u := by price [h.lower]

theorem pos (h : Halo u i p t) : 0 < u := by price [h.lower]

end Halo

variable [Vapor] {a : ℝ} {g : Goal} {h : Site → K}

/-! ## Gas estimates -/

section

variable [VaporLaw]

theorem inside_constOrd {σ} (hy : Weights (constOrd σ))
    (hi : Site.Inner u i) (hu : windowPrice < u) :
    Price saving (gap (constOrd σ) 0 i - σ) ∧
      Price saving (pot (constOrd σ) 0 i - Vapor.flat σ) := by
  have hr : High (-u) radius := (Price.mon _).high (neg_lt_neg hu)
  exact VaporLaw.interior hy ((le_abs_self _).trans_lt (hi.lt hr)) fun _ le =>
    ite_eq_right (hi.touch (touch_window le hu)).ne

variable [GenericTheory]

theorem price_gas_sub (hx : Weights x) (hy : Weights y) (ha : Price a (x-y)) :
    Price a (gap x 0 i - gap y 0 i) ∧ Price a (pot x 0 i - pot y 0 i) := by
  obtain ⟨dg,dp⟩ := pot_lipschitz hx hy (abs_le_size (hx.lifts.sub hy.lifts)) i
  have b := padding_exact.price.mul (price_size ha)
  rw [zero_add] at b
  exact ⟨b.of_abs_le (dg.trans (le_abs_self _)), b.of_abs_le (dp.trans (le_abs_self _))⟩

theorem coal (hx : Tank x) (hy : Tank y)
    (here : ∀ k ∈ window windowPrice i, Price saving (x k - y k)) :
    Price saving (gap x 0 i - gap y 0 i) ∧ Price saving (pot x 0 i - pot y 0 i) := by
  classical
  let z k := if k ∈ window windowPrice i then x k else y k
  have hz : Tank z := tank_splices hx hy
    ((lifts_window ..).if_then_else hx.lifts hy.lifts)
    (fun k => by dsimp [z]; split <;> simp only [true_or, or_true])
  have f := VaporLaw.locality (i := i) hx.weights hz.weights (hx.price.sub hz.price)
    (fun _ hk => Eq.symm (ite_eq_left (show _ ∈ window windowPrice i from hk)))
  rw [zero_add] at f
  have l : Price saving (z - y) := by
    intro k
    rw [Pi.sub_apply]
    dsimp [z]
    split
    · exact here _ ‹_›
    · rw [sub_self]; exact .zero
  obtain ⟨gg,gp⟩ := price_gas_sub (i := i) hz.weights hy.weights l
  exact ⟨f.1.sub_trans gg, f.2.sub_trans gp⟩

end

/-! ## Range of the step -/

variable [Palette]

section

variable [VaporLaw]

private theorem step_forgets_at {W : Set Site} (wi : window windowPrice i ⊆ W)
    (w0 : match g with
      | .fixed _ => True
      | .primary _ => window windowPrice 0 ⊆ W) :
    Forgets (step g id p t h) tank i W saving := by
  intro x y hx hy a ha e
  change Tank _ at hx hy
  have gas (j) (hj : window windowPrice j ⊆ W) :=
    (VaporLaw.locality (i := j) hx.weights hy.weights ha (fun _ l => e (hj l))).2
  have hd : Price (a+saving) (g.target h x - g.target h y) := by
    cases g with
    | fixed => rw [Goal.target, Goal.target, sub_self]; exact .zero
    | primary =>
      rw [Goal.target, Goal.target, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      exact gas 0 w0
  by_cases hi : i = 0
  · rw [hi, step_zero, step_zero, sub_self]; exact .zero
  rw [step_ne hi, step_ne hi, id_eq]
  exact update_price hd (gas i wi) (by rw [e (wi (window_self ..)), sub_self]; exact .zero)
    (by rw [sub_self]; exact .zero)

theorem fixed_goal_forgets {d : K} :
    Forgets (step (.fixed d) id p t h) tank i (window windowPrice i) saving :=
  step_forgets_at (fun _ w => w) trivial

theorem near_primary_forgets (wi : i ∈ window windowPrice 0) :
    Forgets (step g id p t h) tank j (window (0.23*Jj) j ∪ window (0.23*Jj) i) saving := by
  have w : windowPrice < 0.23*Jj := by price []
  refine step_forgets_at (fun k hk => Or.inl (window_of_touch (touch_window hk w))) ?_
  cases g with
  | fixed => trivial
  | primary =>
    exact fun _ hk => Or.inr
      (window_of_touch ((touch_window wi w).symm.trans (touch_window hk w)))

end

/-- Target at the solved array. -/
def aim (g : Goal) (p : Site → Port) (t h : Site → K) : K :=
  g.target h (solve g id p t h)

variable [Through] [Book] [Prime] [PaletteOK] [VaporLaw] [GenericTheory] [TorusTheory]

namespace Rig

theorem aim_good (R : Rig g id p t h) : (Goal.fixed (aim g p t h)).Good :=
  Goal.target_bound R.good R.holds (R.bound 0)

theorem price_aim (R : Rig g id p t h) : Price 0 (aim g p t h) := by
  have w : |aim g p t h - slope| ≤ 3 * padding := R.aim_good
  have k := (show Price 0 (3 * padding) by zprice [padding_exact]).of_abs_le
    (w.trans (le_abs_self _))
  simpa only [sub_add_cancel] using k.add slope_exact.price

theorem fixAim (R : Rig g id p t h) : Rig (.fixed (aim g p t h)) id p t h :=
  { R with good := R.aim_good }

theorem decouple (R : Rig g id p t h) :
    solve g id p t h = solve (.fixed (aim g p t h)) id p t h :=
  R.fixAim.unique R.holds R.fixed

/-- Comparison on sharing a primary buffer. -/
theorem price_aim_sub {p' t'} (R : Rig g id p t h) (S : Rig g id p' t' h)
    (same : ∀ j, Site.Touch (0.5*Jj) 0 j → p j = p' j ∧ t j = t' j) :
    Price saving (aim g p t h - aim g p' t' h) := by
  have gas : Price saving
      (pot (solve g id p t h) 0 0 - pot (solve g id p' t' h) 0 0) := by
    refine (coal R.holds S.holds (fun i wi => ?_)).2
    rw [← zero_add saving]
    refine R.damps.barrier (p := 0.5*Jj) tank_splices R.holds R.fixed S.holds
      (R.holds.price.sub S.holds.price) ?_ (fun _ _ => near_primary_forgets wi) ?_
    · price []
    intro j tj
    obtain ⟨ep, et⟩ := same j ((touch_window wi (by price [])).trans tj)
    have e : step g id p t h (solve g id p' t' h) j = solve g id p' t' h j :=
      Eq.trans (by simp only [step, id_eq, ep, et]) (congrFun S.fixed j)
    rw [e, sub_self]; exact .zero
  unfold aim
  cases g with
  | fixed => rw [Goal.target, Goal.target, sub_self]; exact .zero
  | primary =>
    rw [Goal.target, Goal.target, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact gas

end Rig

/-! ## Freezing -/

variable [ArcTheory] [ElemTheory]

section

variable {σ d : K}

/- Residual of a constant ordinary mass in an interior for fixed target. -/

omit [GenericTheory] [TorusTheory] in
theorem freeze_residual (R : Rig (.fixed d) id p t h) (ph : Price saving h)
    (H : Halo u i p t) (hs : |σ - 1| ≤ light / 2)
    (e : Price saving (d - (Vapor.flat σ + level (p i) (t i) σ)))
    (tj : Site.Touch u i j) :
    Price saving (step (.fixed d) id p t h (constOrd σ) j - constOrd σ j) := by
  have hj := H.inner.touch tj
  rw [step_ne hj.ne, id_eq, constOrd, ite_eq_right hj.ne, H.port tj]
  have hx := tank_constOrd hs
  have v := inside_constOrd hx.weights hj H.window_lt
  have m : σ ∈ pond := pond_mem (hs.trans (by karith [light_pos]))
  have b := price_off_t (R.admits i) (R.road j) (R.road i) m (by price []) (H.price tj)
  have g := update_price e v.2 b (show Price saving (h j - 0) by rw [sub_zero]; exact ph j)
  rw [(update_fixed_iff (b := 0)).mpr (by rw [add_zero])] at g
  exact g

/-- Match to one frozen mass over a whole interior halo. -/
theorem Rig.frozen (R : Rig g id p t h) (ph : Price saving h)
    (H : Halo u i p t) (hs : |σ - 1| ≤ light / 2)
    (e : Price saving (aim g p t h - (Vapor.flat σ + level (p i) (t i) σ))) :
    (∀ j, Site.Touch u i j → Price saving (solve g id p t h j - σ)) ∧
    Price saving (gap (solve g id p t h) 0 i - σ) := by
  rw [R.decouple]
  have F := R.fixAim
  have hy := tank_constOrd hs
  have hclose j (tj : Site.Touch u i j) :=
    F.damps.barrier (i := j) tank_splices F.holds F.fixed hy
      (F.holds.price.sub hy.price) H.width
      (fun _ _ => fixed_goal_forgets.enlarge Set.subset_union_left)
      (fun _ tk => (freeze_residual F ph H hs e (tj.trans tk)).mono (by rw [zero_add]))
  simp only [zero_add] at hclose
  refine ⟨fun j tj => ?_, ?_⟩
  · simpa only [constOrd, ite_eq_right (H.inner.touch tj).ne] using hclose j tj
  · exact (coal F.holds hy (fun _ w => hclose _ (touch_window w H.window_lt))).1.sub_trans
      (inside_constOrd hy.weights H.inner H.window_lt).1

/-- Freezing for slowness needn't use a preselected target. -/
theorem Rig.freeze_some (R : Rig g id p t h) (ph : Price saving h) (H : Halo u i p t) :
    ∃ σ, |σ - 1| ≤ light / 2 ∧ ∀ j, Site.Touch u i j → Price saving (solve g id p t h j - σ) := by
  let σ := cube (aim g p t h) (p i) (t i) center
  have hs : |σ - 1| ≤ light / 2 :=
    ((rigIce R.aim_good (R.admits i) (R.road i)).ordinary center_ne).trans (by karith [light_pos])
  have e : aim g p t h = Vapor.flat σ + level (p i) (t i) σ :=
    cube_balance R.aim_good (R.admits i) (R.road i)
  exact ⟨_, hs, (R.frozen ph H hs (by rw [← e, sub_self]; exact .zero)).1⟩

end

/-! ## Slowness -/

namespace Rig

omit [GenericTheory] [TorusTheory] [ArcTheory] in
theorem plays_step [PlayLaw] {σ}
    (R : Rig g id p t h) (H : Halo u i p t) (hs : |σ - 1| ≤ light / 2)
    (ph : PlaysAt u i h) (hy : Tank y) (py : PlaysAt u i y)
    (cy : ∀ j, Site.Touch u i j → Price localWidth (y j - σ)) :
    PlaysAt u i (step g id p t h y) := by
  -- Interpolate the scalar offset. Price from samples keeps
  -- the interpolants of both arguments in the admissible range.
  let b := playArc u (fun n => t (i.offset n))
  let c := playArc u (fun n => y (i.offset n))
  have pb z (hz : z ∈ delta) : Price localWidth (b z - t i) :=
    H.plays.price_center H.pos
      (fun _ hn hh => (H.price (H.inner.touch_offset hn hh)).mono (by price [])) hz
  have pc z (hz : z ∈ delta) : Price localWidth (c z - σ) :=
    py.price_center H.pos (fun _ hn hh => cy _ (H.inner.touch_offset hn hh)) hz
  have hb z (hz : z ∈ delta) : b z ∈ Mem.road := by
    have w : |b z - t i| ≤ 0.001 := by zprice +sign [pb z hz]
    obtain ⟨l,r⟩ := abs_le.mp w
    exact ⟨by karith [l, H.range.1], by karith [r, H.range.2]⟩
  have hc z (hz : z ∈ delta) : c z ∈ pond := by
    have w : |c z - σ| ≤ light / 2 := by zprice +sign [pc z hz]
    exact pond_mem ((abs_sub_le _ σ _).trans (by karith [w, hs]))
  have pe : PlaysAt u i (fun j => off (p i) (t j) (y j)) :=
    H.plays.map₂ py (off (p i))
      (arc_off (R.admits i) hb hc H.plays.arc py.arc
        (fun z hz => (pb z hz).sub_trans (pb 0 zero_mem_delta).sub_symm)
        (fun z hz => (pc z hz).sub_trans (pc 0 zero_mem_delta).sub_symm))
  have v := (VaporLaw.plays hy.weights.input (by price [H.lower]) H.upper H.far py
    (Plays.const 0)).2
  have z : PlaysAt u i (fun j =>
      update (g.target h y) (pot y 0 j) (off (p i) (t j) (y j)) (h j)) :=
    ((((Plays.const _).sub v).sub pe).sub ph).mul (Plays.const _)
  refine z.congr_touch H.inner (fun j tj => ?_)
  rw [step_ne (H.inner.touch tj).ne, id_eq, H.port tj]

omit [ArcTheory] in
theorem wick_arc (R : Rig g id p t h) (hy : Tank y)
    (py : Price localWidth (solve g id p t h - y)) :
    Arc (fun z => step g id p t h (fun j => y j + mon localWidth * z)) := by
  let w z j := y j + mon localWidth * z
  have pw z (hz : z ∈ delta) : Price localWidth (w z - y) := by
    intro j
    rw [Pi.sub_apply]
    dsimp only [w]
    rw [add_sub_cancel_left]
    simpa only [add_zero] using (Price.mon localWidth).mul (mem_delta.mp hz).price
  exact arc_step (x := w) (fun _ _ => R)
    (fun z hz => tank_high R.close (hy.lifts.add (.const _))
      (((pw z hz).sub_trans py.sub_symm).high (by price [])))
    (.const _) (.const _) (fun j => (Arc.const _).add ((Arc.const _).mul .id))
    (fun _ _ => by rw [sub_self]; exact .zero)
    (fun z hz => (pw z hz).sub_trans (pw 0 zero_mem_delta).sub_symm)

variable [PlayLaw]

private theorem plays_fixed {d} (R : Rig (.fixed d) id p t h) (ph : Price saving h)
    (H : Halo u i p t) (sp : PlaysAt u i h) :
    PlaysAt u i (solve (.fixed d) id p t h) := by
  obtain ⟨σ, hs, cf⟩ := R.freeze_some ph H
  have l : 0 < localWidth := by price []
  have ls : localWidth ≤ saving := by price []
  have W : Wick (step (.fixed d) id p t h) tank (1/2) (solve (.fixed d) id p t h)
      i u windowPrice localWidth localWidth := {
    ppos := H.pos
    interior := H.inner
    gain := l
    width := by karith [ls, H.width]
    splices := tank_splices
    damps := R.damps
    mem := R.holds
    fix := R.fixed
    ball := fun _ hy py => tank_high R.close hy (py.sub_symm.high l)
    forget := fun _ _ => fixed_goal_forgets.mono Set.Subset.rfl ls
    step := fun _ hy py s => R.plays_step H hs sp hy s
      (fun j tj => (py.sub_symm j).sub_trans ((cf j tj).mono ls))
    arc := fun _ => R.wick_arc
  }
  exact W.playsAt (.const σ) (Plays.const σ) (fun j tj => (cf j tj).high (by price []))

theorem plays (R : Rig g id p t h) (ph : Price saving h)
    (H : Halo u i p t) (sp : PlaysAt u i h) :
    PlaysAt u i (solve g id p t h) := by
  rw [R.decouple]
  exact R.fixAim.plays_fixed ph H sp

end Rig

end

open ZoomCalc Vapor WGeo Engine Filter
open Mem (Port Palette PaletteOK)

variable [Request] [Design] [Block] [Loom]

/-! ## Linear inversion -/

/-- Liftable perturbations. -/
def purse : Wallet (Site → K) where
  val a x := Lifts x ∧ Price a x
  law := {
    zero := ⟨.const 0, .zero⟩
    add := fun h g => ⟨h.1.add g.1, h.2.add g.2⟩
    smul := fun {_ _ _ c} h g => ⟨.smul (.const c) g.1, h.smul g.2⟩
    mono := fun h g => ⟨h.1, h.2.mono g⟩
    close := fun h => ⟨(h _ (sub_lt_self _ zero_lt_one)).1, .close (fun q hq => (h q hq).2)⟩
    bound := And.right
    limit := fun hc h => ⟨.limit (fun q =>
      let ⟨_, hn, he⟩ := (h.and (hc q)).exists
      ⟨_, hn.1, fun i _ => he i⟩), hc.price (h.mono (fun _ => And.right))⟩
  }

variable {b : ℝ} {ζ : Site → K}

theorem checking (hζ : purse b ζ) : ∀ᶠ (z : K) in nhdsZ 0, purse saving (0 + z • ζ) := by
  filter_upwards [eventually_high_nhdsZ (saving-b)] with z hz
  rw [sub_zero] at hz
  simpa only [zero_add, sub_add_cancel] using hζ.smul hz.price

variable {p : Site → Port} {t h : Site → K} {g : Goal}

omit [Block] [Loom] in
theorem saving_pos : 0 < saving := by price []

namespace Rig

theorem perturb (R : Rig g id p t 0) (hh : purse saving h) :
    Rig g id p t h :=
  { R with
    lh := hh.1
    bound := fun i => ((hh.2 i).high saving_pos).abs_lt padding_exact.low |>.le.trans
      (le_of_eq (abs_of_pos padding_pos))
  }

end Rig

variable [Vapor] [VaporLaw] [GenericTheory]

theorem pot_ball {x : Site → K} (hx : Tank x) (hc : ∀ i, |x i - constOrd 1 i| ≤ light / 10) :
    OnBall purse (Wallet.cash _) saving saving (fun y => pot y 0) x := by
  have hw {y} (hy : y ∈ purse.ball saving x) : Weights y :=
    let q := Wallet.mem_ball.mp hy
    have ly : Lifts y := by simpa only [Pi.sub_apply, sub_add_cancel] using q.1.add hx.lifts
    (tank_high hc ly (q.2.high saving_pos)).weights
  exact ⟨fun _ a m => arc_pot (fun _ hz => hw (m hz)) a,
    fun _ hy _ => (price_gas_sub (hw hy) hx.weights (Wallet.mem_ball.mp hy).2).2⟩

variable [Through] [Book] [Prime] [Palette] [PaletteOK] [ArcTheory] [ElemTheory] [TorusTheory]

namespace Rig

theorem ball (R : Rig g id p t 0) :
    OnBall purse purse saving saving (solve g id p t) 0 := by
  have rip {h} (hh : h ∈ purse.ball saving 0) : Rig g id p t h :=
    R.perturb (by rwa [Wallet.mem_ball, sub_zero] at hh)
  exact {
    hol := fun _ a m => arc_solve (fun _ hz => rip (m hz)) (.const _) a
      (fun _ _ => by rw [sub_self]; exact .zero)
      (fun _ hz => (Wallet.diff_mem (m hz) (m zero_mem_delta)).2.mono (by price []))
    bound := fun _ hh =>
      ⟨(rip hh).holds.lifts.sub R.holds.lifts, (rip hh).price_solve R saving_pos.le
        (by rw [sub_self]; exact .zero) (Wallet.mem_ball.mp hh).2⟩
  }

/-- Linear response, including its slowness.
Differentiating the solve on a wallet ball gives this with no price loss. -/
theorem respond [PlayLaw] {d} (R : Rig (.primary d) id p t 0) (lζ : Lifts ζ) (pζ : Price b ζ) :
    let x := solve (.primary d) id p t 0
    ∃ (w : Site → K) (dD : K), Lifts w ∧ Price b w ∧ Price b dD ∧ w 0 = 0 ∧
      (∀ u i, Halo u i p t → PlaysAt u i ζ → PlaysAt u i w) ∧
      ∀ i, dpot x w i + ζ i + difZ (level (p i) (t i)) (x i) 1 * w i = dD := by
  intro x
  let f := solve (.primary d) id p t
  have hζ : purse b ζ := ⟨lζ, pζ⟩
  let w := difZ f 0 ζ
  have u : OnBall purse purse saving saving f 0 := R.ball
  have hw := u.derivative (x := 0) Wallet.ball_self hζ
  rw [add_sub_cancel] at hw
  have df : HasDifZ f 0 ζ w := u.hasDifZ Wallet.ball_self hζ.has
  have v := pot_ball R.holds R.close
  have pv : Price b (dpot x w) := by
    have k := v.derivative Wallet.ball_self hw
    rw [add_sub_cancel] at k
    exact k
  have dp : HasDifZ (fun h => pot (f h) 0) 0 ζ (dpot x w) :=
    ((v.comp u).hasDifZ Wallet.ball_self hζ.has).congr_value
      (v.difZ_comp u.hol u.mapsTo Wallet.ball_self hζ.has)
  have w0 : w 0 = 0 :=
    (df.apply 0).uniq ((HasDifZ.const (x := (0 : Site → K)) (v := ζ) light).congr_line
      ((checking hζ).mono fun _ h => (R.perturb h).zero.symm))
  refine ⟨w, dpot x w 0 + ζ 0, hw.1, hw.2, (pv 0).add (pζ 0), w0, ?_, ?_⟩
  · intro r i H sp
    apply Plays.of_approx H.pos
    intro a
    obtain ⟨z, hz, e⟩ := (((checking hζ).filter_mono puncturedZ_le).and (df.limZ a)).exists
    refine ⟨fun n => (z⁻¹ • (f (0 + z • ζ) - f 0)) (i.offset n), ?_,
      fun n _ _ => e.sub_symm (i.offset n)⟩
    exact (Plays.const z⁻¹).smul (((R.perturb hz).plays hz.2 H
      ((Plays.const 0).add ((Plays.const z).smul sp))).sub
      (R.plays .zero H (Plays.const 0)))
  · intro i
    by_cases hi : i = 0
    · rw [hi, w0, mul_zero, add_zero]
    have lf : HolAt (level (p i) (t i)) (f 0 i) :=
      holAt_level (R.admits _) (R.road _) ((R.ordinary hi).trans (by karith [light_pos]))
    have dl := (df.apply i).comp lf
    rw [lf.difZ_eq_smul, smul_eq_mul, mul_comm] at dl
    have dc := (HasDifZ.id (x := (0 : Site → K)) (v := ζ))
    have dr := ((dp.apply i).add dl).add (dc.apply i)
    have dd := (((dp.apply 0).add (.const d)).add (dc.apply 0))
    rw [add_zero] at dd
    rw [add_right_comm]
    exact dr.uniq (dd.congr_line ((checking hζ).mono fun _ h => (R.perturb h).balance hi rfl))

end Rig

omit [ArcTheory] [ElemTheory] in
theorem Rig.palindrome (R : Rig g id p t 0) (e : ∀ i : Site, p i.flip = p i ∧ t i.flip = t i)
    (i) : solve g id p t 0 i.flip = solve g id p t 0 i := by
  let x := solve g id p t 0
  suffices s : x ∘ Site.flip = x from congrFun s i
  have hy : Tank (x ∘ Site.flip) := {
    lifts := R.holds.lifts.comp Site.lifts_flip (Set.mapsTo_univ _ _)
    bound j := by
      simpa only [Function.comp_apply, constOrd, Site.flip_eq_zero] using R.holds.bound j.flip
  }
  refine R.unique hy ?_
  have pot' (j) : pot (x ∘ Site.flip) 0 j = pot x 0 j.flip :=
    (VaporLaw.flip R.holds.weights j).1
  have target : g.target 0 (x ∘ Site.flip) = g.target 0 x := by
    cases g with
    | fixed => rfl
    | primary => rw [Goal.target, Goal.target, pot', Site.flip_zero]
  funext j
  rw [Function.comp_apply]
  have h : step g id p t 0 x j.flip = x j.flip := congrFun R.fixed j.flip
  simpa only [step, id_eq, Site.flip_eq_zero, target, pot', (e j).1, (e j).2, Pi.zero_apply,
    Function.comp_apply] using h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock
