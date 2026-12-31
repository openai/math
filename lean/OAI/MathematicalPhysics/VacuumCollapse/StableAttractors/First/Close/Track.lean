module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Access
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Body
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Deterministic input properties and secants after selection

First verify the agenda of `Access`, in particular polynomial dependence
of the moderate defect and cap quadratic on the inlet and waves (of
adequate field regularity). The state norm has been designed so the compact
family of inlets is admissible. After selection (`Ready`), we use
polynomiality on a state segment to extract secants at either Picard level.

`recover` is key; main results for secants at end
of file. Also establishes chart continuity and symmetry of the defect `flaw`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

noncomputable section

attribute [local instance] Run.curr

open Set Stat
open Poly renaming Map → Deg
open Red

variable [Cut]

/-! ## Polynomiality of the defect -/

public section
variable [Trial] {u : X 4} {a b : Met}

theorem Seat.dD_left (h : Seat u) (ha : COn 1 a {0}ᶜ) (hb : COn 1 b {0}ᶜ)
    (c d : ℝ) (q : Met) :
    dD (bg u) (c • a + d • b) q = c • dD (bg u) a q + d • dD (bg u) b q :=
  funext fun x => dD_lin _ _ (h.metricAt (n := 1) (by decide)) (ha x) (hb x)

theorem dD_right (u : X 4) (a q q' : Met) (c d : ℝ) :
    dD (bg u) a (c • q + d • q') = c • dD (bg u) a q + d • dD (bg u) a q' := by
  ext
  simp only [Pi.add_apply, Pi.smul_apply, dD_eq, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp [mul_left_comm]

theorem Seat.B_lin (h : Seat u) {v w : Vec}
    (hv : Gear.Has per 6 v) (hw : Gear.Has per 6 w) (c d : ℝ) :
    (anchor u).B (c • v + d • w) = c • (anchor u).B v + d • (anchor u).B w :=
  h.entry.dock.choose_spec.B_lin hv hw _ _

end

section
variable [Trial] {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}

variable {u : X 4} {a : Y → Met}
  (ha : Deg n a) (hr : ∀ x, Gear.Has per 30 (a x))

include ha hr

theorem deg_dD {k : ℕ} {b : Y → Met} (s : Seat u) (hb : Deg k b) :
    Deg (n+k) (fun x => dD (bg u) (a x) (b x)) := by
  let A : Submodule ℝ Met := vectors 30
  have hc (v : A) : COn 1 v.val {0}ᶜ := (show Gear.Has per 30 v.val from v.2).2.cOn
    (n := 1) priced
  refine (ha.subtype A hr).bilinear hb
    (LinearMap.mk₂ ℝ (fun v b => dD (bg u) v.val b) ?_ ?_ ?_ ?_)
  · intro v w b
    simpa using s.dD_left (hc v) (hc w) 1 1 b
  · intro c v b
    simpa using s.dD_left (hc v) (hc v) c 0 b
  · intro v b b'
    simpa using dD_right u v b b' 1 1
  · intro c v b
    simpa using dD_right u v b b c 0

omit ha hr in
theorem Desk.shot_regular (D : Desk) (hu : u ∈ cube) {v : Met}
    (hv : Gear.Has per 30 v) :
    Gear.Has per 6 (dD (bg u) v (wheel u).S) :=
  (D.metric.ddiv priced (D.data.fst.lower roomy)
    (Band.const (hv.lower priced))
    (D.data.snd.snd.snd.lower roomy)).has _ hu

theorem deg_B (D : Desk) (hu : u ∈ cube) :
    Deg n (fun x => (anchor u).B (dD (bg u) (a x) (wheel u).S)) := by
  have s := D.seat _ hu
  refine deg_map (deg_dD ha hr s (k := 0) (.const _))
    (fun x => D.shot_regular hu (hr x)) (anchor u).B ?_ ?_
  · intro v w hv hw
    simpa using s.B_lin hv hw 1 1
  · intro v hv c
    simpa using s.B_lin hv hv c 0

theorem deg_cap (D : Desk) (hu : u ∈ cube) :
    Deg (2*n) (fun x => capQuad u (a x)) := by
  have s := D.seat _ hu
  rw [two_mul]
  have hb : Deg n (fun x => dD (bg u) (a x) (wheel u).S) :=
    deg_dD ha hr s (k := 0) (.const _)
  have k := deg_dD ha hr s (deg_B ha hr D hu)
  unfold capQuad
  refine Deg.sub (Deg.pi (fun y => Deg.neg ?_)) k
  refine Deg.pi (fun i => Deg.sum _ fun j _ => Deg.mul ?_ ((hb.eval _).eval _))
  exact Deg.sum _ (fun r _ => (((ha.eval _).eval _).eval _).const_smul _)

theorem deg_waveLin (D : Desk) (hu : u ∈ cube) :
    Deg n (fun x => waveLin u (a x)) := by
  refine Deg.add ?_ (deg_B ha hr D hu)
  exact deg_map ha (fun x => (hr x).lower (priced : 10 ≤ (30:ℝ))) (L u)
    (fun _ _ hv hw => Reg.L_add hv hw _ _) (fun _ hv c => Reg.L_smul hv c _ _)

omit [Cut] in
theorem deg_atx (y : X 4) : Deg n (fun x => Tay.atx (a x) y) :=
  deg_map ha (fun x => (hr x).lower (priced : 10 ≤ (30:ℝ))) (fun v => Tay.atx v y)
    (fun _ _ hv hw => Tay.atx_add (Reg.cat hv) (Reg.cat hw))
    (fun _ hv c => Tay.atx_smul (Reg.cat hv) c)

omit [Cut] in
theorem deg_q (g : Met) : Deg (n+n) (fun x => Tay.Q g (a x) (a x)) := by
  refine Deg.pi fun y => ?_
  have b := deg_atx ha hr y
  unfold Tay.Q Tay.quad
  exact Deg.sum _ fun i _ => Deg.sum _ fun j _ =>
    ((b.eval i).mul (b.eval j)).smul_const _

omit [Cut] in
theorem deg_t (g : Met) : Deg (n+n+n) (fun x => Tay.T g (a x) (a x) (a x)) := by
  refine Deg.pi fun y => ?_
  have b := deg_atx ha hr y
  unfold Tay.T Tay.cub
  exact Deg.sum _ fun i _ => Deg.sum _ fun j _ => Deg.sum _ fun k _ =>
    (((b.eval i).mul (b.eval j)).mul (b.eval k)).smul_const _

omit ha hr in
theorem deg_cell {p : Y → Inlet} (hp : Deg n p) : Deg n (fun x => (p x).cell) := by
  have hs : Deg n (fun x => (p x).sum) := Deg.sum _ (fun i _ => hp.fst.eval i)
  exact hs.prod (hp.snd.prod (.const (0, 0)))

theorem deg_defect {p : Y → Inlet} (hp : Deg n p)
    (hpr : ∀ x, Gear.Has per 30 (p x).cell) (D : Desk) (hu : u ∈ cube) (G : GasLaw u) :
    Deg (3*n) (fun x => defect u (p x) (a x)) := by
  have hc := deg_cell hp
  have hs := hc.fst
  have hg := deg_map hc hpr (Red.dG (wheel u)) (fun _ _ => G.add) (fun _ => G.smul)
  have hw := deg_waveLin ha hr D hu
  have hz (x) : Gear.Has per 30 (a x + (p x).sum) := (hr x).add (hpr x).fst
  have hq := deg_q (ha.add hs) hz (bg u)
  have ht := deg_t (ha.add hs) hz (bg u)
  exact ((((Deg.const _).add hg).add hw).mono (by omega) |>.add
    (hq.mono (by omega))).add (ht.mono (by omega))

end

section
variable [Run]

public theorem access_impl : Ev Access := by
  have hg : Ev (∀ u ∈ cube, GasLaw u) :=
    Ev.forall_imp.mpr fun _ hu => Here.gasLaw hu
  evt [desk, hg] with D hg
  exact
    { compact := D.broad_small.compact
      metrizable := D.broad_small.metrizable
      feed_cont := D.feed_cont
      cell_reg := fun h => (D.cell_band.has _ h).lower roomy
      deg_defect := fun hu hp ha hpr hr => deg_defect ha hr hp hpr D hu (hg _ hu)
      deg_cap := fun hu ha hr => deg_cap ha hr D hu
      defect_chart := D.defect_chart
      cap_chart := D.cap_chart
      open_wave := D.open_wave
      open_cap := open_cap }

end

/-! ## Tensor symmetry -/

section
variable [Trial]

public theorem symmetrize_L (u : X 4) {v : Met} (hv : Gear.Has per 30 v) :
    L u (fun x => Tay.sym (v x)) = fun x => Tay.sym (L u v x) := by
  have hc : COn 2 v {0}ᶜ := hv.2.cOn (n := 2) priced
  funext x
  unfold L Tay.L
  rw [Tay.atx_sym (hc x), Tay.lin_symj]

theorem Desk.defect_symm (D : Desk) {u : X 4} (hu : u ∈ cube)
    (p : Inlet) {a : Met} (ha : a.Symm) (hr : Gear.Has per 30 a) :
    (defect u p a).Symm := by
  have hL : (L u a).Symm := by
    have e : (fun x => Tay.sym (a x)) = a := funext fun x => Tay.sym_eq (ha x)
    have r := symmetrize_L u hr
    rw [e] at r
    exact fun x => (Tay.sym_eq_iff _).mp (congrFun r x).symm
  have hb := (D.dock _ hu).B_spec le_rfl priced (D.shot_regular hu hr)
  exact ((((mom_symm.add (dmom_symm.add mom_symm)).add (hL.add hb.2.1)).add
    (fun _ => (Tay.sym_eq_iff _).mp (Tay.sym_quad ..))).add
    (fun _ => (Tay.sym_eq_iff _).mp (Tay.sym_cub ..)))

end

section
open scoped Dominance
variable [Run] {η : ℝ} {s : ℋ Book} {u : ℋ (X 4)} {x : ℋ State}

theorem Song.wave_size (h : Song η s u x) :
    Full freq (wave s u x) (powN (-1)) := by
  have v := h.size.add (h.tail.mono (by dominance only [N_facts]))
  simpa only [add_sub_cancel] using v

public theorem Ready.wave_chart (hs : Ready η s) (t : ℝ) :
    Ev (Chart t (fun v => wave s v.1 v.2) Broad) := by
  have hf : Ev (1 ≤ freq) := by dominance only [N_facts]
  have hb : Ev (Box t (fun v => wave s v.1 v.2) Broad) :=
    box_of_H (r := powN (-1) * powN (max 0 t)) fun _ hv =>
      ((hs.song (hv.mono fun h => h.1) (hv.mono fun h => h.2)).wave_size.high hf
        (le_max_left _ _)).lower (le_max_right ..)
  evt [hs.cont, hb] with hc hb
  exact ⟨hc.snd.snd, hb⟩

public theorem Ready.flaw_chart (hs : Ready η s) :
    Ev (Chart (m+2) (fun v => flaw s v.1 v.2) Broad) := by
  evt [desk, hs.wave_chart (m+20)] with D hw
  have := D.broad_small.firstCountable
  exact D.defect_chart (v := id) (mapsTo_id _) continuousOn_id hw

public theorem Ready.flaw_symm (hs : Ready η s) (hu : Here u) (hx : Ev (x ∈ broad u)) :
    Ev ((flaw s u x).Symm) := by
  have h := hs.song hu hx
  evt [desk, hu, h.sym, h.wave_size.has 30] with D hu h hr
  exact D.defect_symm hu _ h.2.2 hr

end

/-! ## Secant interpolation -/

/-- Line of states corresponding to played probes. Values at `0,d` are
the original states; unit segment remains in `broad`. -/
def track (d : ℝ) (z : Bool → State) (t : ℝ) :=
  z false + t • run d .slope z

section
variable [Trial]

theorem feed_degree (u : X 4) (d : ℝ) (z : Bool → State)
    (hl : Gear.Has per 10 (z false).2)
    (hs : Gear.Has per 10 (run d .slope z).2) :
    Deg 1 (fun t => feed u (track d z t)) := by
  have hd : Deg 1 (track d z) :=
    (Deg.const _).add (Deg.id.smul_const _)
  have hr (t) : Gear.Has per 10 (track d z t).2 := hl.add (hs.smul _)
  exact (Deg.pi (fun k => deg_map hd.snd hr (DSS.dy k)
    (fun _ _ h₁ h₂ => Reg.dy_add h₁ h₂ k)
    (fun _ _ c => DSS.op_smul_right _ c _))).prod
    (((hd.fst.linear (Solve.music u).M).snd).fst)

omit [Cut] in
theorem deg_reg {Y : Type} [AddCommGroup Y] [Module ℝ Y] [Gear Y] [Gear.Lawful Y]
    {p : ℝ → Y} {n : ℕ} (hp : Deg n p)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, Gear.Has per 30 (p t)) :
    ∀ t, Gear.Has per 30 (p t) :=
  hp.mem (vectors 30) hr

end

variable [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {d : ℋ ℝ} {z : ℋ (Bool → State)}

namespace Duet
variable (h : Duet η s u j d z)
include h

theorem track_mem : Ev (∀ t ∈ Icc (0:ℝ) 1, track d z t ∈ broad u) := by
  evt [h.ball .atLeft, h.ball .slope] with h₁ h₂
  intro t ht
  have c := cone_ball (u := u) h.level
  refine (c.mono (c.add h₁ (c.smul t h₂)) ?_).lower Level.low h.level.ge
  rw [abs_of_nonneg ht.1]
  have r : 0 ≤ R := (powN_pos _).le
  nlinarith only [ht.2, r]

theorem degree :
    ∃ n : ℕ, Ev (
      Deg n (fun t => hard s u (track d z t)) ∧
      Deg n (fun t => wave s u (track d z t)) ∧
      Deg n (fun t => flaw s u (track d z t)) ∧
      Deg n (fun t => capQuad u (hard s u (track d z t)))) := by
  obtain ⟨n, hn⟩ := h.deg
  have hr : Ev (∀ x ∈ broad u,
      Gear.Has per 30 (hard s u x) ∧ Gear.Has per 30 (wave s u x)) :=
    Ev.forall_imp.mpr fun _ hx =>
      let w := h.song h.here hx
      (w.size.has 30).and (w.wave_size.has 30)
  use 3*(n+1)
  evt [h.here, (h.probe .atLeft).reg_h, (h.probe .slope).reg_h, h.track_mem,
    hr, hn, access_impl] with hu hl hs hm hr hn A
  have hf := feed_degree u d z (hl.2.lower priced) (hs.2.lower priced)
  have hd := ((hn u hu).comp_one hf).mono (Nat.le_succ n)
  refine ⟨hd.snd.fst.mono (by omega), hd.snd.snd.mono (by omega), ?_, ?_⟩
  · exact A.deg_defect hu (hf.mono (by omega)) hd.snd.snd
      (deg_reg (deg_cell hf) (fun t ht =>
        (A.cell_reg ⟨hu, hm t ht⟩).lower roomy))
      (deg_reg hd.snd.snd (fun t ht => (hr _ (hm t ht)).2))
  · exact (A.deg_cap hu hd.snd.fst
      (deg_reg hd.snd.fst (fun t ht => (hr _ (hm t ht)).1))).mono (by omega)

end Duet

section
open scoped EvRW
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

omit [Cut] in
theorem combine_budget {p : ℋ (Y → ℝ → Prop)} {r : ℋ ℝ} (hp : Ev (Cone p)) :
    Combine (fun x => OnBudget p x r) where
  congr hx he := by
    evrw [← he]
    exact hx
  add := OnBudget.add hp
  smul hx hs := (OnBudget.smul hp hx _).mono (cost_mul hs _)
  zero := ⟨0, .zero, hp.mono fun h => h.zero⟩

omit [Cut] in
theorem combine_full {r : ℋ ℝ} :
    Combine (fun x : ℋ Met => Full freq x r) where
  congr hx he := hx.congr he
  add hx hy := hx.add hy
  zero := Full.zero
  smul {_ s} hx hs := by
    refine ⟨hx.echo.mono (fun h => h.post (s • ·) (smul_zero _)), fun y hy => ?_⟩
    simpa only [Real.rpow_zero, one_mul] using! (Gauge.Sym.const hs.dom).smul (hx.jet y hy)

/-- Recover secant by ordinary polynomial interpolation. `d` can be arbitrarily
small internally: difference-quotient weights are bounded since we interpolate the
polynomial out to unit distance. The nodes see `Song`, so get the same estimates for
the secant (`P` abstracts one estimate at a time). -/
theorem recover {P : (ℋ Y) → Prop} {f : ℋ (State → Y)}
    (h : Duet η s u j d z) (hp : Combine P)
    (hs : ∀ x : ℋ State, Song η s u x → P (f x))
    {n : ℕ} (hd : Ev (Deg n (fun t => f (track d z t)))) (i : Probe) :
    P (run d i (fun k => f (z k))) := by
  cases i
  · exact hs _ (h.tune false).data
  · exact hs _ (h.tune true).data
  let l := Poly.node n
  refine hp.congr (hp.merge (K := Icc 0 1) (x := d) (f := fun i => f (track d z (l i)))
    isCompact_Icc (h.gap.mono fun hg => ⟨hg.1.le, hg.2⟩)
    (Poly.slopeWeight l) (Poly.slopeWeight_continuous l)
    (fun i => hs _ (h.song h.here (h.track_mem.mono fun hm => hm _ (Poly.node_mem n i))))) ?_
  evt [hd, h.gap] with hd hg
  rw [← hd.slope hg.1.ne']
  simp [track, run, smul_smul, hg.1.ne']

end

/-! ## Statistical secant bounds -/

public section

theorem Duet.hard_cost (h : Duet η s u j d z) (i : Probe) :
    Full freq (run d i (fun k => hard s u (z k))) (powN (-1)) := by
  obtain ⟨n, hn⟩ := h.degree
  exact recover h combine_full (fun _ hv => hv.size) (hn.mono fun h => h.1) i

theorem Duet.tail_cost (h : Duet η s u j d z) (i : Probe) :
    Full freq (run d i (fun k => wave s u (z k) - hard s u (z k)))
      (powN (-1.55)) := by
  obtain ⟨n, hn⟩ := h.degree
  exact recover (f := fun x => wave s u x - hard s u x) h combine_full
    (fun _ hv => hv.tail) (hn.mono fun h => h.2.1.sub h.1) i

theorem Duet.wave_cost (h : Duet η s u j d z) (i : Probe) :
    Full freq (run d i (fun k => wave s u (z k))) (powN (-1)) := by
  obtain ⟨n, hn⟩ := h.degree
  exact recover h combine_full (fun _ hv => hv.wave_size) (hn.mono fun h => h.2.1) i

theorem Duet.clears (h : Duet η s u j d z) (i : Probe) :
    OnBudget (Clears (bg u)) (run d i (fun k => flaw s u (z k))) (strict η) := by
  obtain ⟨n, hn⟩ := h.degree
  exact recover h (combine_budget (.all cone_Clears))
    (fun _ hv => ⟨_, .refl, hv.clears⟩) (hn.mono fun h => h.2.2.1) i

theorem Duet.cap_quad (h : Duet η s u j d z) (i : Probe) :
    F m (-1) (run d i (fun k => capQuad u (hard s u (z k)))) (strict η) := by
  obtain ⟨n, hn⟩ := h.degree
  apply F.of_budget
  exact recover (f := fun x => capQuad u (hard s u x)) h (combine_budget (.all cone_FBall))
    (fun _ hv => ⟨_, .refl, hv.cap⟩) (hn.mono fun h => h.2.2.2) i

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
