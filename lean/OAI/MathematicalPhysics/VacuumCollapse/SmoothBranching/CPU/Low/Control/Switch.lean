module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Snapshot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Running the servo

We simply blend between narrow snapshots. This gives the field used
by the solver and ensures smooth switching. The construction uses
only force responses in the zone; the key path property follows
from linearity and jet control there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

noncomputable section

section
open scoped Ultra.UPar

open Ultra Param Cal Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff

/-! ## Splicing lemma -/

section
open scoped RealArith

def ramp (t : ℝ) : ℝ := Real.smoothTransition (2*t - 1/2)

def step (F : ℝ → Fld) (s : ℝ) : Fld :=
  fun x => F s x + ramp (x 0 - s) • (F (s+1) x - F s x)

def splice (F : ℝ → Fld) : Fld :=
  fun x => step F ⌊x 0⌋ x

lemma splice_step (F : ℝ → Fld) (x : V 4) :
    splice F =ᶠ[𝓝 x] step F ⌊x 0⌋ := by
  have a := Int.floor_le (x 0)
  have b := Int.lt_floor_add_one (x 0)
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt
    (Ioo_mem_nhds (show (⌊x 0⌋:ℝ)-1/4 < x 0 by rarith [a]) b)]
    with y ⟨l, r⟩
  rw [splice]
  rcases le_or_gt (⌊x 0⌋:ℝ) (y 0) with e|e
  · rw [Int.floor_eq_iff.mpr ⟨e, r⟩]
  · have g : ⌊y 0⌋ = ⌊x 0⌋ - 1 := Int.floor_eq_iff.mpr (by
      push_cast; exact ⟨by rarith [l], by rarith [e]⟩)
    rw [g, Int.cast_sub, Int.cast_one, step, step, ramp, ramp,
      Real.smoothTransition.one_of_one_le (by rarith [l]),
      Real.smoothTransition.zero_of_nonpos (by rarith [e]),
      sub_add_cancel, one_smul, add_sub_cancel, zero_smul, add_zero]

variable [Scale] [Fact Scale.Ok] {x : Hy (V 4)}

lemma ramp_typed {s : Hy ℝ} (h : Lim (x 0-s)) :
    Typed 0 0 (fun y => ramp (y 0-s)) x := by
  have a : Typed 0 0 (fun y : V 4 => y 0-s) x := by
    have g := Cost.of_real_one (Budget.Bound.mono h level_le_sub)
    refine (((Typed.id_sub (x := x)).apply 0).add (Typed.const g.bound)).congr ?_
    exact .of_forall (Eventually.of_forall fun y => (sub_add_sub_cancel _ (x 0) _).symm)
  have w : Warm (fun _ => True) (x 0-s) :=
    .of_lim (by simpa only [Real.norm_eq_abs] using Budget.Bound.abs h)
  have cd : ContDiff ℝ ∞ ramp :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (w.typed (.const ramp) (.of_forall fun _ _ => cd.contDiffAt)).comp
    (f := fun y : V 4 => y 0-s) a

lemma splice_jet_sub {F : Hy (ℝ → Fld)} {v : Hy Fld} {k : Hy ℕ} {a : Hy ℝ}
    (sk : Std YY k)
    (h : ∀ s : Hy ℝ, Lim (x 0-s) → Jet k 0 a (F s - v) x) :
    Jet k 0 a (splice F - v) x := by
  let s : Hy ℝ := ⌊x 0⌋
  have l : Lim (x 0 - s) :=
    sandwich (Std.const 0).level_bound .rfl (.of_forall
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le⟩)
  have m : Lim (x 0 - (s+1)) :=
    Budget.Bound.trans (.of_ev_eq (by upar)) (Budget.Bound.sub l (.rfl))
  refine ((h s l).add (((ramp_typed l).jet sk).smul
    ((h _ m).sub (h _ l)) sk |>.congr_cost (.of_forall (zero_add _)))).congr ?_
  refine .of_forall ?_
  intro
  filter_upwards [splice_step F x] with y e
  simp only [Pi.sub_apply]
  rw [e, step, sub_sub_sub_cancel_right]
  dsimp [s]
  abel

end

/-! ## Switched output -/

variable [Device] [Playback] [Tables] [Program] [Gram.Solver]

def switched : Hy (Fld →ₗ[ℝ] Fld) where
  toFun R := splice fun s => (snapshot false s R).1
  map_add' R T := by
    funext x
    simp only [splice, step, map_add, Prod.fst_add, Pi.add_apply]
    rw [add_sub_add_comm, smul_add, add_add_add_comm]
  map_smul' r R := by
    funext x
    simp only [splice, step, map_smul, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
    rw [smul_add, ← smul_sub, smul_comm _ r]

@[instance_reducible] public def makeServo : Servo where
  sw := switched

attribute [local instance] makeServo

variable [DeviceOK] [RatesOk] [FuelOk] [Meter] [TablesOk] [Tuned] [Gram.SolverOk] [WakeOk]

section
variable [Scale] {c a : Hy ℝ} {R : Hy Fld} {x : Hy (V 4)}

lemma sw_agree (hc : Alive c) (hr : Force A R) :
    WindowJet c healthLo 0 (100*A) (sw R - (snapshot true c R).1) := by
  have := hc.ok.fact
  intro x hx n
  exact splice_jet_sub (F := fun s => (snapshot false s R).1) (by upar)
    (fun s d => (Crossing.compare ⟨hc, n, d⟩ hr) x hx (.of_forall rfl))

lemma sw_cost (h : Supplied false c a R) (hx : InCh x) (z : Zone c (x 0)) :
    Jet health 0 (a-100) (sw R) x := by
  have := h.alive.ok.fact
  suffices Jet health 0 (a-100) (sw R - 0) x by simpa only [sub_zero] using this
  refine splice_jet_sub (F := fun s => (snapshot false s R).1) (by upar) (fun s d => ?_)
  have g : Lim (s - x 0) :=
    Budget.Bound.trans (.of_ev_eq (.of_forall (neg_sub _ _).symm)) (Budget.Bound.neg d)
  have n := NearTime.of_lim hx.ok d
  have p := h.inherit (n.symm.alive hx.alive) (fun _ => z.trans (.of_lim hx.ok g))
  simpa only [sub_zero] using (p.snap n).fld x hx (.of_forall rfl)

end

public theorem makeAnchorOk : AnchorOk where
  nominal hi := by
    have := hi.ok.fact
    exact (Tuned.nominal hi).mono (by upar)
  anchor hc hr := ⟨_, _, wide_anchor hr hc (sw_agree hc hr)⟩

public theorem makeServoOk : ServoOk where
  disk hr := Scaled.mk fun x hx =>
    sw_cost (.full hx.alive hr false) hx (.refl hx.ok _)
  path {_ c z} hc field hz := by
    have := hc.ok.fact
    intro x hx zone
    refine hz.detect (fun t d => (field t d).1) (by upar) (by upar) (by upar)
      ((LinearMap.proj x).comp switched)
      (b := -((↑(S+1000 : ℕ) : ℝ)*b)-100) (by upar) ?_
    intro d sd f hf typed
    have g : Supplied false c (d - ↑(S+1000 : ℕ)*b) f := by
      refine ⟨hc, hf.cd, ?_, sd.map₂ (by upar) (· - ·)⟩
      intro t ht y hy e
      have lim : Lim (y 0 - t) :=
        Budget.Bound.trans (.of_ev_eq (e.mono fun h => sub_eq_zero.mpr h))
          (Std.const 0).level_bound
      apply ((typed y hy ((ht rfl).trans (.of_lim hc.ok lim))).jet (by upar)).mono_each
      refine ev_forall.mpr fun i => ev_imp.mpr fun h => ?_
      upar [h]
    exact ((sw_cost g hx zone).mono_cost (by upar)).val

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Low.Control.makeServo
  SmoothBranching.CPU.Low.Control.makeServoOk SmoothBranching.CPU.Low.Control.makeAnchorOk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control
