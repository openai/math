module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.SafeJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.EarDevice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSPoseEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipPoisson

/-!
# Pose step: fixing gauge with given far field

Start with a perturbation h. Suppose a vector field (a seed)
solves the gauge-fixing problem approximately, modulo an error
decaying fast at infinity. Correct it by a decayer, enforcing
zero boundary value at the same time. Read a defect in four modes.
Show that on the seed space given by rigid motions alone, this defect
map is injective without loss (compare with Schwarzschild and the dial
of the columns).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

open Matrix Filter

variable {P : Pilot} {w q d : ℝ} {h : Ten} {X : Vec}

/-! ## Raising and lowering -/

def lowerV (P : Pilot) (X : Vec) : Vec := fun x => P.g x *ᵥ X x

section
variable [AFTheory]

theorem cost_mv [ArcTheory] {b} (r : RegAF w h) (s : RegAF w X)
    (i : BoundAF w 2 0 b h) (j : BoundAF w 2 d q X) :
    BoundAF w 2 d (b+q) (fun x => h x *ᵥ X x) := by
  intro x hx p e n hn v hv
  have f : SafeJet 2 p (b+0*p) h x := ⟨r.holAt hx, i.jet hx e⟩
  have g : SafeJet 2 p (q+d*p) X x := ⟨s.holAt hx, j.jet hx e⟩
  simpa only [zero_mul, add_zero, add_mul, add_assoc] using (f.mulVec g).bound n hn v hv

variable [ToolsTheory]

omit [AFTheory] in
theorem lower_reg (hp : Okay P w) (r : RegAF w X) : RegAF w (lowerV P X) :=
  reg_mv hp.facts.reg r

theorem lift_lower (hp : Okay P w) : Set.EqOn (liftV P (lowerV P X)) X (extAF w) :=
  fun _ hx => by rw [liftV, lowerV, mulVec_mulVec, (metric_ok hp hx).inv_mul, one_mulVec]

theorem lower_cost [ArcTheory] (hp : Okay P w) (r : RegAF w X) (b : BoundAF w 2 d q X) :
    BoundAF w 2 d q (lowerV P X) :=
  zero_add q ▸ cost_mv hp.facts.reg r hp.facts.g b

theorem lift_cost [ArcTheory] (hp : Okay P w) (r : RegAF w X) (b : BoundAF w 2 d q X) :
    BoundAF w 2 d q (liftV P X) :=
  zero_add q ▸ cost_mv hp.facts.inv_reg r hp.facts.inv b

variable [AxK.Theory]

theorem lower_ok (hp : Okay P w) (r : VecOK w X) : VecOK w (lowerV P X) where
  toRegAF := lower_reg hp r.toRegAF
  sta x hx t := by rw [lowerV, lowerV, r.sta x hx t, (bg_ok hp).sta x hx t]
  even x hx := by
    rw [lowerV, lowerV, r.even x hx, (bg_ok hp).even x hx]
    simp only [← parityM_mulVec, mulVec_mulVec, mul_assoc, parityM_mul_self, Matrix.mul_one]

theorem lift_ok (hp : Okay P w) (r : VecOK w X) : VecOK w (liftV P X) where
  toRegAF := lift_reg hp r.toRegAF
  sta x hx t := by rw [liftV, liftV, r.sta x hx t, (bg_ok hp).sta x hx t]
  even x hx := by
    rw [liftV, liftV, r.even x hx, up_even hp hx]
    simp only [← parityM_mulVec, mulVec_mulVec, mul_assoc, parityM_mul_self, Matrix.mul_one]

omit [ToolsTheory] in
theorem lift_turn (hp : Okay P w) (X : Vec) (z) :
    Set.EqOn (liftV P (turnVec z X)) (turnVec z (liftV P X)) (extAF w) := by
  intro x hx
  have e : (rotM z)ᵀ * rotM z = 1 := Kin.Rock.moveM_orth false z
  rw [turnVec, liftV, turnVec, liftV, (hp.good.toric _ (extAF_mono hp.width hx)).axial z,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_left_inv e]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul]

end

/-! ## Correction by Dirichlet problem -/

variable {seed : Vec}

def dressed (P : Pilot) (h : Ten) (seed : Vec) : Ten := h + L P seed

def pull (P : Pilot) (h : Ten) (seed : Vec) : Vec := B P (dressed P h seed)

def hem (P : Pilot) (seed : Vec) (n : KS2) := lowerV P seed (ring 3 n)

def mend (P : Pilot) (w : ℝ) (h : Ten) (seed : Vec) : Vec :=
  solveVector P w (pull P h seed) (hem P seed)

def dance (P : Pilot) (w : ℝ) (h : Ten) (seed : Vec) : Vec :=
  seed - liftV P (mend P w h seed)

def beat (P : Pilot) (w : ℝ) (h : Ten) (seed : Vec) : KV 4 :=
  dial (dressed P h (dance P w h seed))

/-- A seed which saves one more order of gauge error at infinity. -/
structure Cue (P : Pilot) (w q : ℝ) (h : Ten) (seed : Vec) : Prop where
  ten : TenOK w h
  ok : VecOK w seed
  cost : BoundAF w 2 (-1) q seed
  cloth : BoundAF w 1 1 q (dressed P h seed)
  gauge : BoundAF w 0 2.8 q (pull P h seed)

/-- X achieves gauge fixing for h; moreover X agrees with the seed
modulo decayers. Keep track also of the four readings v. -/
structure Slide (P : Pilot) (w : ℝ) (h : Ten) (seed X : Vec) (v : KV 4) : Prop where
  ten : TenOK w h
  sketch : RegAF w seed
  ok : VecOK w X
  trace : ∀ n, X (ring 3 n) = 0
  decay : ∃ q, BoundAF w 2 0.8 q (X - seed)
  gauge : Set.EqOn (B P (dressed P h X)) 0 (extAF w)
  mark : dial (dressed P h X) = v

theorem dressed_ok [AxK.Theory] [AFTheory] [ToolsTheory] (hp : Okay P w)
    (i : TenOK w h) (j : VecOK w X) : TenOK w (dressed P h X) :=
  Good.add (k := .m) i (hp.facts.L_ok j)

namespace Cue

variable [AxK.Theory] [ToolsTheory] [KinToolsTheory] [AFTheory]

theorem forcing (hp : Okay P w) (g : Cue P w q h seed) :
    Forcing w (pull P h seed) (hem P seed) := by
  have r := lower_ok hp g.ok
  exact ⟨hp.facts.B_ok (dressed_ok hp g.ten g.ok), ⟨_, g.gauge⟩,
    face_reg r.toRegAF hp.facts.width 0,
    fun n => by rw [hem, hem, ring_parity, r.even _ (ring_mem n)]⟩

omit [AxK.Theory] in
theorem hem_cost [ArcTheory] (hp : Okay P w) (g : Cue P w q h seed) :
    BoundS 2 q (hem P seed) :=
  face_bound (lower_reg hp g.ok.toRegAF) (lower_cost hp g.ok.toRegAF g.cost) 0

variable [DirichletTheory]

theorem solution (hp : Okay P w) (g : Cue P w q h seed) :
    Dirichlet P w (pull P h seed) (hem P seed) (mend P w h seed) :=
  (DirichletTheory.works hp).dirichlet (g.forcing hp)

theorem dance_ok (hp : Okay P w) (g : Cue P w q h seed) :
    VecOK w (dance P w h seed) :=
  Good.sub (k := .v) g.ok (lift_ok hp (g.solution hp).toVecOK)

theorem dressed_eq [LinearTheory] (hp : Okay P w) (g : Cue P w q h seed) :
    Set.EqOn (dressed P h (dance P w h seed))
      (dressed P h seed - L P (liftV P (mend P w h seed))) (extAF w) := by
  intro x hx
  simp only [dressed, dance, Pi.add_apply, Pi.sub_apply, hp.linear.L.sub g.ok.toRegAF
    (lift_reg hp (g.solution hp).toRegAF) hx, add_sub_assoc]

variable [ArcTheory]

theorem mend_cost (hp : Okay P w) (g : Cue P w q h seed) :
    BoundAF w 2 0.8 q (liftV P (mend P w h seed)) :=
  lift_cost hp (g.solution hp).toRegAF
    ((DirichletTheory.works hp).estimate (g.solution hp) g.gauge (g.hem_cost hp))

theorem dance_cost (hp : Okay P w) (g : Cue P w q h seed) :
    BoundAF w 2 (-1) q (dance P w h seed) :=
  g.cost.sub ((g.mend_cost hp).decay hp.facts.width (by norm_num)) g.ok.toRegAF
    (lift_reg hp (g.solution hp).toRegAF)

variable [LinearTheory]

theorem dressed_cost (hp : Okay P w) (g : Cue P w q h seed) :
    BoundAF w 1 1 q (dressed P h (dance P w h seed)) := by
  have r := (dressed_ok hp g.ten g.ok).toRegAF
  have s := lift_reg hp (g.solution hp).toRegAF
  have t := hp.facts.L_reg s
  have b := hp.facts.L_bound (k := 1) s (g.mend_cost hp) le_rfl
  exact (g.cloth.sub (b.decay hp.facts.width (by norm_num)) r t).congr
    (r.sub t) hp.facts.width (g.dressed_eq hp).symm

theorem slide [EE.Theory] [Cal.ZoomTheory] (hp : Okay P w) (g : Cue P w q h seed) :
    Slide P w h seed (dance P w h seed) (beat P w h seed) where
  ten := g.ten
  sketch := g.ok.toRegAF
  ok := g.dance_ok hp
  trace n := by
    rw [dance, Pi.sub_apply, liftV, (g.solution hp).eq_trace n, hem]
    exact sub_eq_zero.mpr (lift_lower hp (ring_mem n)).symm
  decay := by
    rw [dance, sub_right_comm, sub_self, zero_sub]
    exact ⟨_, (g.mend_cost hp).neg (lift_reg hp (g.solution hp).toRegAF)⟩
  gauge x hx := by
    have j := g.solution hp
    rw [hp.linear.B.congr (g.dressed_eq hp) hx,
      hp.linear.B.sub (dressed_ok hp g.ten g.ok).toRegAF
        (hp.facts.L_reg (lift_reg hp j.toRegAF)) hx,
      Pi.sub_apply, lift_rough hp j.toRegAF hx, j.eq_bulk hx, pull, sub_self]
    rfl
  mark := rfl

variable [KGeom] [GenericTheory] [KAreaRender]

theorem beat_cost (hp : Okay P w) (g : Cue P w q h seed) :
    Price q (beat P w h seed) :=
  have r := (dressed_ok hp g.ten (g.dance_ok hp)).toRegAF
  dial_price r.lifts ((face_bound r (g.dressed_cost hp) 0).val)

theorem dance_lifts (hp : Okay P w)
    {I R : Type} [Reps I R] {s : Set I} {f : I → Ten} {u : I → Vec}
    (g : ∀ i ∈ s, Cue P w q (f i) (u i))
    (lf : LiftsOn (Function.uncurry f) (s ×ˢ extAF w))
    (lu : LiftsOn (Function.uncurry u) (s ×ˢ extAF w)) :
    LiftsOn (fun a => dance P w (f a.1) (u a.1) a.2) (s ×ˢ extAF w) ∧
      LiftsOn (fun i => beat P w (f i) (u i)) s := by
  have n := hp.linear.B.lifts (h := fun i => dressed P (f i) (u i))
    (fun i hi => (dressed_ok hp (g i hi).ten (g i hi).ok).toRegAF)
    (lf.add (hp.linear.L.lifts (fun i hi => (g i hi).ok.toRegAF) lu))
  have m : LiftsOn (fun a => mend P w (f a.1) (u a.1) a.2) (s ×ˢ extAF w) :=
    (DirichletTheory.works hp).lifts
      (f := fun i => pull P (f i) (u i)) (a := fun i => hem P (u i))
      (fun i hi => ⟨(g i hi).forcing hp, (g i hi).gauge, (g i hi).hem_cost hp⟩) n
      (face_in_family (g := fun i => lowerV P (u i))
        ((hp.facts.reg.lifts.comp (.snd .id) (fun _ j => j.2)).mulVec lu))
  have d : LiftsOn (fun a => dance P w (f a.1) (u a.1) a.2) (s ×ˢ extAF w) :=
    lu.sub ((hp.facts.inv_reg.lifts.comp (.snd .id) (fun _ j => j.2)).mulVec m)
  exact ⟨d, dial_lifts (h := fun i => dressed P (f i) (dance P w (f i) (u i)))
    (lf.add (hp.linear.L.lifts (h := fun i => dance P w (f i) (u i))
      (fun i hi => ((g i hi).dance_ok hp).toRegAF) d))⟩

end Cue

/-! ## Seeds and linearity -/

namespace Slide

variable {v v' : KV 4} {h' : Ten} {X' seed' : Vec}

variable [AxK.Theory] [AFTheory] [ToolsTheory] [LinearTheory]

theorem add (hp : Okay P w) (s : Slide P w h seed X v) (t : Slide P w h' seed' X' v') :
    Slide P w (h+h') (seed+seed') (X+X') (v+v') := by
  have e : Set.EqOn (dressed P (h+h') (X+X')) (dressed P h X + dressed P h' X') (extAF w) :=
    fun _ hx => by
      simp only [dressed, Pi.add_apply, hp.linear.L.add s.ok.toRegAF t.ok.toRegAF hx]
      exact add_add_add_comm ..
  refine ⟨Good.add (k := .m) s.ten t.ten, s.sketch.add t.sketch,
    Good.add (k := .v) s.ok t.ok, fun n => by rw [Pi.add_apply, s.trace, t.trace, add_zero], ?_, ?_, ?_⟩
  · rw [add_sub_add_comm]
    obtain ⟨a, p⟩ := s.decay
    obtain ⟨b, q⟩ := t.decay
    exact ⟨_, (p.mono (min_le_left a b)).add (q.mono (min_le_right ..))
      (s.ok.toRegAF.sub s.sketch) (t.ok.toRegAF.sub t.sketch)⟩
  · intro x hx
    rw [hp.linear.B.congr e hx, hp.linear.B.add (dressed_ok hp s.ten s.ok).toRegAF
      (dressed_ok hp t.ten t.ok).toRegAF hx, Pi.add_apply, s.gauge hx, t.gauge hx,
      Pi.zero_apply, add_zero]
  · rw [dial_congr e, dial_linear.map_add, s.mark, t.mark]

theorem smul (hp : Okay P w) (s : Slide P w h seed X v) (a : K) :
    Slide P w (a • h) (a • seed) (a • X) (a • v) := by
  have e : Set.EqOn (dressed P (a • h) (a • X)) (a • dressed P h X) (extAF w) :=
    fun _ hx => by simp only [dressed, Pi.add_apply, Pi.smul_apply,
      hp.linear.L.smul s.ok.toRegAF a hx, smul_add]
  refine ⟨Good.smul (k := .m) s.ten _, s.sketch.const_smul _, Good.smul (k := .v) s.ok _,
    fun n => by rw [Pi.smul_apply, s.trace, smul_zero], ?_, ?_, ?_⟩
  · rw [← smul_sub]
    obtain ⟨_, d⟩ := s.decay
    obtain ⟨_, p⟩ := exists_price a
    exact ⟨_, d.const_smul p (s.ok.toRegAF.sub s.sketch)⟩
  · intro x hx
    rw [hp.linear.B.congr e hx, hp.linear.B.smul (dressed_ok hp s.ten s.ok).toRegAF a hx,
      Pi.smul_apply, s.gauge hx, Pi.zero_apply, smul_zero]
  · rw [dial_congr e, dial_linear.map_smul, s.mark]

theorem change (hp : Okay P w) (s : Slide P w h seed X v)
    (f : Set.EqOn h h' (extAF w)) (u : Set.EqOn seed seed' (extAF w)) :
    Slide P w h' seed' X v := by
  have hw := hp.facts.width
  have e : Set.EqOn (dressed P h' X) (dressed P h X) (extAF w) :=
    fun _ hx => by simp only [dressed, Pi.add_apply, f hx]
  obtain ⟨_, d⟩ := s.decay
  exact ⟨Good.congr (k := .m) s.ten hw f, s.sketch.congr hw u, s.ok, s.trace,
    ⟨_, d.congr (s.ok.toRegAF.sub s.sketch) hw (same_sub (fun _ _ => rfl) u)⟩,
    (hp.linear.B.congr e).trans s.gauge, (dial_congr e).trans s.mark⟩

theorem turn [KAreaSym] [KGeom] (hp : Okay P w) (s : Slide P w h seed X v) (z) :
    Slide P w (turnTen z h) (turnVec z seed) (turnVec z X) ((rotM z)ᵀ *ᵥ v) := by
  have hw := hp.facts.width
  have e : Set.EqOn (dressed P (turnTen z h) (turnVec z X))
      (turnTen z (dressed P h X)) (extAF w) :=
    fun _ hx => by
      rw [dressed, Pi.add_apply, hp.linear.turn_L s.ok.toRegAF z hx]
      simp only [turnTen, dressed, Pi.add_apply, mul_add, add_mul]
  have r := (dressed_ok hp s.ten s.ok).toRegAF
  refine ⟨turnTen_ok hw s.ten z, (turnVec_linear hw z).reg s.sketch,
    turnVec_ok hw s.ok z, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [turnVec, ← ring_turn, s.trace, mulVec_zero]
  · have l : turnVec z (X - seed) = turnVec z X - turnVec z seed :=
      funext fun _ => mulVec_sub ..
    obtain ⟨_, d⟩ := s.decay
    rw [← l]
    exact ⟨_, turnVec_bound hw (s.ok.toRegAF.sub s.sketch) d _⟩
  · intro x hx
    rw [hp.linear.B.congr e hx, hp.linear.turn_B r z hx, turnVec, s.gauge (rot_mem hx z)]
    simp
  · rw [dial_congr e, dial_turn r.lifts, s.mark]

variable [DirichletTheory] [Cal.ZoomTheory] [EE.Theory] [ArcTheory]

theorem null (hp : Okay P w) (s : Slide P w 0 0 X v) :
    Set.EqOn X 0 (extAF w) ∧ v = 0 := by
  have g : Dirichlet P w 0 0 (lowerV P X) := by
    have r := lower_reg hp s.ok.toRegAF
    obtain ⟨_, d⟩ := s.decay
    rw [sub_zero] at d
    refine ⟨lower_ok hp s.ok, ⟨_, (lower_cost hp s.ok.toRegAF d).order (by decide)⟩, ?_,
      fun n => by rw [lowerV, s.trace, mulVec_zero]; rfl⟩
    have l := hp.linear.B.congr (hp.linear.L.congr (lift_lower hp (X := X)))
    exact ((lift_rough hp r).symm.trans l).trans (by simpa [dressed] using s.gauge)
  have z : Dirichlet P w 0 0 0 := by simpa using vector_smul hp g 0
  have n : Set.EqOn X 0 (extAF w) := fun _ hx => by
    rw [← lift_lower hp (X := X) hx, liftV, (DirichletTheory.works hp).unique g z hx, Pi.zero_apply, mulVec_zero]
  refine ⟨n, ?_⟩
  rw [← s.mark, dressed, zero_add, dial_congr ((hp.linear.L.congr n).trans hp.linear.L.zero),
    dial_linear.map_zero]

theorem unique (hp : Okay P w) (s : Slide P w h seed X v) (t : Slide P w h seed X' v') :
    Set.EqOn X X' (extAF w) ∧ v = v' := by
  have d := s.add hp (t.smul hp (-1))
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_self] at d
  exact ⟨fun _ hx => sub_eq_zero.mp ((d.null hp).1 hx), sub_eq_zero.mp (d.null hp).2⟩
end Slide

/-! ## Rigidity -/

local notation "S" => schwarzPilot

structure Rigid (P : Pilot) (w η : ℝ) : Prop extends Close P w η where
  ok (c : KV 4) : VecOK w (kill c)
  growth {c : KV 4} {b : ℝ} :
    Price b c → BoundAF w 2 (-1) b (kill c)
  fee {c : KV 4} {b : ℝ} :
    Price b c → BoundAF w 1 2 (b+η) (L P (kill c))

namespace Rigid

variable {η b : ℝ} {c : KV 4}
variable [ToolsTheory] [AFTheory]

theorem gauge (z : Rigid P w η) (k : Price b c) :
    BoundAF w 0 2.8 (b+η) (pull P 0 (kill c)) := by
  rw [pull, dressed, zero_add]
  exact (z.hp.facts.B_bound (k := 0) (z.hp.facts.L_reg (z.ok c).toRegAF)
    (z.fee k) (by decide)).decay z.hp.facts.width (by norm_num)

theorem cue [AxK.Theory] (z : Rigid P w η) (k : Price b c) :
    Cue P w b 0 (kill c) := by
  have le : b ≤ b+η := le_add_of_nonneg_right z.pos.le
  refine ⟨Good.zero (k := .m), z.ok c, z.growth k, ?_, (z.gauge k).mono le⟩
  rw [dressed, zero_add]
  exact ((z.fee k).mono le).decay z.hp.facts.width (by norm_num)

variable [ArcTheory]

theorem hem_fee [KinToolsTheory] (z : Rigid P w η) (k : Price b c) :
    BoundS 2 (b+η) (hem P (kill c) - post c) := by
  have r := z.hp.facts.reg.sub (schwarz_okay z.hp.facts.width).facts.reg
  have s := (z.ok c).toRegAF
  have e : hem P (kill c) - post c =
      fun n => (P.g - schwarzPilot.g) (Kin.face 0 n) *ᵥ kill c (Kin.face 0 n) :=
    funext fun _ => by rw [Pi.sub_apply, Pi.sub_apply, sub_mulVec]; rfl
  rw [e, add_comm]
  exact face_bound (reg_mv r s) (cost_mv r s z.metric (z.growth k)) 0

variable [LinearTheory]

theorem lift_fee (z : Close P w η) {u v : Vec} (ru : RegAF w u) (rv : RegAF w v)
    (bv : BoundAF w 2 d b v) (bu : BoundAF w 2 d (b+η) (u-v)) :
    BoundAF w 2 d (b+η) (liftV P u - liftV S v) := by
  have hs := schwarz_okay z.hp.facts.width
  have r := z.hp.facts.inv_reg.sub hs.facts.inv_reg
  have e : liftV P u - liftV S v = liftV P (u-v) + fun x =>
      ((P.g x)⁻¹ - (schwarzPilot.g x)⁻¹) *ᵥ v x :=
    funext fun _ => by simp [liftV, sub_mulVec, mulVec_sub]
  rw [e]
  have k := cost_mv r rv (z.hp.compare_extra hs z.metric).inv_diff bv
  rw [add_comm η b] at k
  exact (lift_cost z.hp (ru.sub rv) bu).add k (lift_reg z.hp (ru.sub rv)) (reg_mv r rv)

variable [KinToolsTheory] [GenericTheory] [KGeom] [KAreaRender]

omit [ArcTheory] in
theorem dial_fee (z : Close P w η) {u v : Vec} (ru : RegAF w u) (rv : RegAF w v)
    (bv : BoundAF w 2 d b v) (bu : BoundAF w 2 d (b+η) (u-v)) :
    Price (b+η) (dial (L P u) - dial (L S v)) := by
  have hs := schwarz_okay z.hp.facts.width
  have i := z.hp.facts.L_reg (ru.sub rv)
  have j := (z.hp.facts.L_reg rv).sub (hs.facts.L_reg rv)
  refine Price.sub_trans (b := dial (L P v)) ?_ ?_
  · rw [← dial_linear.map_sub, ← dial_congr (z.hp.linear.L.sub ru rv)]
    exact dial_price i.lifts ((face_bound i (z.hp.facts.L_bound
      (ru.sub rv) bu le_rfl) 0).val)
  · rw [← dial_linear.map_sub]
    exact dial_price j.lifts ((face_bound j
      ((z.hp.compare hs z.metric).L_diff rv bv le_rfl) 0).val)

variable [DirichletTheory] [AxK.Theory] [EE.Theory] [Cal.ZoomTheory]

theorem leading {H v} (z : Rigid P w η) (r : Reed w H c v) (k : Price b c) :
    Price (b+η) (beat P w 0 (kill c) + echoDial v) := by
  have hw := z.hp.facts.width
  have hs := schwarz_okay hw
  have g := z.cue k
  have j := g.solution z.hp
  have t := z.toClose.contrast r k j le_rfl (z.gauge k) (z.hem_fee k)
  have s := r.bound hw k
  have e := lift_fee z.toClose j.toRegAF r.sol.toRegAF s t
  have d := dial_fee z.toClose (lift_reg z.hp j.toRegAF) (lift_reg hs r.sol.toRegAF)
    (lift_cost hs r.sol.toRegAF s) e
  rw [dial_congr (lift_lie hs r.sol.toRegAF), ← echo_eq] at d
  rw [beat, dial_congr (g.dressed_eq z.hp), dial_linear.map_sub, dressed, zero_add,
    sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
  have l := z.hp.facts.L_reg (z.ok c).toRegAF
  exact (dial_price l.lifts ((face_bound l (z.fee k) 0).val)).sub d

theorem detects [AxisTheory] (z : Rigid P w η) (k : Price q (beat P w 0 (kill c))) :
    Price q c := by
  obtain ⟨_, h⟩ := AxisTheory.card z.hp.facts.width
  obtain ⟨_, r⟩ := reed z.hp.facts.width h c
  obtain ⟨_, seed⟩ := exists_price c
  refine boost (H := (Price · c)) z.pos seed Price.mono (fun p _ _ => r.recover h ?_)
  simpa using ((z.leading r p).mono (min_le_right q _)).sub (k.mono (min_le_left ..))

end Rigid

/-! ## Balancing with the rigid columns -/

def key (P : Pilot) (w : ℝ) (c : KV 4) := beat P w 0 (kill c)

/-- Prescribe an extra rigid motion to cancel a given reading. -/
def counter (P : Pilot) (w : ℝ) (v : KV 4) :=
  Classical.epsilon fun c => key P w c = -v

def weight (P : Pilot) (w : ℝ) (h : Ten) (seed : Vec) :=
  counter P w (beat P w h seed)

def balance (P : Pilot) (w : ℝ) (h : Ten) (seed : Vec) :=
  dance P w h (seed + kill (weight P w h seed))

def Pluck (P : Pilot) (w q : ℝ) (h : Ten) (seed : Vec) : Prop :=
  ∀ c, Price q c → Cue P w q h (seed + kill c)

theorem Pluck.cue (g : Pluck P w q h seed) : Cue P w q h seed := by
  simpa only [kill_linear.map_zero, add_zero] using g 0 .zero

/-- Gauge fixed with zero dial; seeds may vary by a rigid motion. -/
def Level (P : Pilot) (w : ℝ) (h : Ten) (seed X : Vec) : Prop :=
  ∃ c, Slide P w h (seed + kill c) X 0

section
variable {h' : Ten} {seed' X' : Vec}

variable [AxK.Theory] [AFTheory] [ToolsTheory] [LinearTheory]

theorem Level.add (hp : Okay P w) (s : Level P w h seed X) (t : Level P w h' seed' X') :
    Level P w (h+h') (seed+seed') (X+X') := by
  obtain ⟨a, r⟩ := s
  obtain ⟨b, u⟩ := t
  refine ⟨a+b, ?_⟩
  rw [kill_linear.map_add, add_add_add_comm]
  simpa using r.add hp u

theorem Level.smul (hp : Okay P w) (s : Level P w h seed X) (a : K) :
    Level P w (a • h) (a • seed) (a • X) := by
  obtain ⟨b, r⟩ := s
  refine ⟨a • b, ?_⟩
  rw [kill_linear.map_smul, ← smul_add]
  simpa using r.smul hp a

theorem Level.change (hp : Okay P w) (s : Level P w h seed X)
    (f : Set.EqOn h h' (extAF w)) (u : Set.EqOn seed seed' (extAF w)) :
    Level P w h' seed' X :=
  let ⟨a, r⟩ := s
  ⟨a, r.change hp f (fun _ hx => by rw [Pi.add_apply, Pi.add_apply, u hx])⟩

theorem Level.turn [KAreaSym] [KGeom] (hp : Okay P w) (s : Level P w h seed X) (z) :
    Level P w (turnTen z h) (turnVec z seed) (turnVec z X) := by
  obtain ⟨a, r⟩ := s
  have d := r.turn hp z
  have e : turnVec z (seed + kill a) = turnVec z seed + turnVec z (kill a) :=
    funext fun _ => mulVec_add ..
  rw [e, turn_kill, mulVec_zero] at d
  exact ⟨_, d⟩

variable [ArcTheory] [KinToolsTheory] [DirichletTheory] [EE.Theory] [Cal.ZoomTheory]
  {η : ℝ}

namespace Rigid
variable (z : Rigid P w η)
include z

theorem column (c : KV 4) : Slide P w 0 (kill c) (dance P w 0 (kill c)) (key P w c) :=
  let ⟨_, p⟩ := exists_price c
  (z.cue p).slide z.hp

theorem keyboard : IsLinearMap K (key P w) where
  map_add a b := by
    have d := (z.column a).add z.hp (z.column b)
    rw [← kill_linear.map_add, add_zero] at d
    exact ((z.column (a+b)).unique z.hp d).2
  map_smul b a := by
    have d := (z.column a).smul z.hp b
    rw [← kill_linear.map_smul, smul_zero] at d
    exact ((z.column (b • a)).unique z.hp d).2

variable [AxisTheory] [KGeom] [GenericTheory] [KAreaRender]

theorem inject : Function.Injective (key P w) := by
  intro a b e
  apply eq_of_price
  intro p
  apply z.detects
  change Price p (key P w (a-b))
  rw [z.keyboard.map_sub, e, sub_self]
  exact .zero

theorem counter_key (v) : key P w (counter P w v) = -v :=
  Classical.epsilon_spec ((z.keyboard.mk' _).surjective_of_injective z.inject (-v))

theorem counter_linear : IsLinearMap K (counter P w) where
  map_add a b := z.inject (by
    rw [z.counter_key, z.keyboard.map_add, z.counter_key, z.counter_key, neg_add])
  map_smul a b := z.inject (by
    rw [z.counter_key, z.keyboard.map_smul, z.counter_key, smul_neg])

theorem unique (s : Level P w h seed X) (t : Level P w h seed X') :
    Set.EqOn X X' (extAF w) := by
  have d := s.add z.hp (t.smul z.hp (-1))
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_self] at d
  obtain ⟨c, l⟩ := d
  rw [zero_add] at l
  have e : c = 0 := z.inject (((z.column c).unique z.hp l).2.trans z.keyboard.map_zero.symm)
  rw [e, kill_linear.map_zero] at l
  exact fun _ hx => sub_eq_zero.mp ((l.null z.hp).1 hx)

theorem price_weight (g : Pluck P w q h seed) : Price q (weight P w h seed) :=
  z.detects (by
    change Price _ (key P w (counter P w _))
    rw [z.counter_key]
    exact (g.cue.beat_cost z.hp).neg)

theorem selected (g : Pluck P w q h seed) :
    Cue P w q h (seed + kill (weight P w h seed)) :=
  g _ (z.price_weight g)

theorem slide (g : Pluck P w q h seed) :
    Slide P w h (seed + kill (weight P w h seed)) (balance P w h seed) 0 := by
  have a := (g.cue.slide z.hp).add z.hp (z.column (weight P w h seed))
  have k : key P w (weight P w h seed) = _ := z.counter_key _
  rw [add_zero, k, add_neg_cancel] at a
  have j := (z.selected g).slide z.hp
  exact (j.unique z.hp a).2 ▸ j

theorem level (g : Pluck P w q h seed) : Level P w h seed (balance P w h seed) :=
  ⟨_, z.slide g⟩

theorem lifts {I R : Type} [Reps I R] {s : Set I} {f : I → Ten} {u : I → Vec}
    (g : ∀ i ∈ s, Pluck P w q (f i) (u i))
    (lf : LiftsOn (Function.uncurry f) (s ×ˢ extAF w))
    (lu : LiftsOn (Function.uncurry u) (s ×ˢ extAF w)) :
    LiftsOn (fun a => balance P w (f a.1) (u a.1) a.2) (s ×ˢ extAF w) := by
  have l := (Cue.dance_lifts z.hp (fun i h => (g i h).cue) lf lu).2
  have t : LiftsOn (fun i => weight P w (f i) (u i)) s :=
    l.linear (z.counter_linear.mk' _)
  exact (Cue.dance_lifts z.hp (u := fun i => u i + kill (weight P w (f i) (u i)))
    (fun i h => z.selected (g i h)) lf
    (lu.add (((t.comp (.fst .id) (fun _ e => e.1)).pair (.snd .id)).post kill_lifts))).1

end Rigid
end

/-! ## Square estimate after gauge fixing -/

theorem Slide.face {v} (s : Slide P w h seed X v) (t n) : X (Kin.face t n) = 0 := by
  have e : Kin.face t n = shiftT t (ring 3 n) := by simp [Kin.face, shiftT, ring]
  rw [e, s.ok.sta _ (ring_mem n) t, s.trace]

open Kin

theorem Slide.estimate [Kin.CovTheory] [AxK.Theory] [ToolsTheory] [AFTheory] [LinearTheory]
    [RowsTheory] [KinToolsTheory] [SquareTheory] (hp : Okay P w)
    (s : Slide P w h seed X 0) {b} (d : BoundAF w 1 1 b (dressed P h X))
    {a} (r : KnobOK w a) (bulk : BoundAF w 0 2.8 q (A P h))
    (kin : BoundS 2 q (clin P h a 0)) (work : BoundK 1 q (reply P h a 0)) :
    BoundAF w 2 0.8 q (dressed P h X) ∧ BoundK 2 q a := by
  have l := hp.facts.L_reg s.ok.toRegAF
  have i : Set.EqOn (A P h) (App P (dressed P h X)) (extAF w) := fun _ hx => by
    rw [App, Pi.add_apply, hp.linear.Bstar.congr s.gauge hx, hp.linear.Bstar.zero hx,
      dressed, hp.linear.A.add s.ten.toRegAF l hx, Pi.add_apply,
      hp.linear.A_L_zero s.ok.toRegAF hx, Pi.zero_apply, add_zero, add_zero]
  obtain ⟨-, c, e⟩ := (atPilot hp.good.toShape).lie_zero
    (regularity.regular_site s.ok.toRegAF 0).smoothZ s.face
  obtain ⟨j, k⟩ := hp.kin_add (a := a) (b := 0) s.ten.toRegAF r.reg l (.const _) 0
  rw [add_zero, show clin P (L P X) 0 0 = 0 from funext c, add_zero] at j
  rw [add_zero, show reply P (L P X) 0 0 = 0 from e, add_zero] at k
  let u : Shot := ⟨dressed P h X, a, 0⟩
  have ok : u.OK w := ⟨dressed_ok hp s.ten s.ok,
    ⟨_, (d.decay hp.facts.width (show (0.8:ℝ) ≤ 1 by norm_num)).order (by decide)⟩, r⟩
  have z : (write P u).gauge = 0 := by
    funext n
    change B P (dressed P h X) _ - post 0 n = 0
    rw [s.gauge (ring_mem n), post_linear.map_zero, Pi.zero_apply, Pi.zero_apply, sub_self]
  rw [← j] at kin
  rw [← k] at work
  have bd : (write P u).Bound w q :=
    ⟨congr0 bulk i, kin, work,
      z ▸ sphere_zero,
      (show (write P u).test = 0 from s.mark) ▸ Price.zero⟩
  have g := (SquareTheory.square hp).estimate (solves_write hp ok) bd
  exact ⟨g.h, g.b⟩

end

/-!
# Estimates on rigid motions and choice of seed

Using indicial calculus, show two-order decay of the Lie derivatives
of the rigid motions and their cutoffs. Construct the seed by solving
one indicial equation. Assemble the instances.
-/

section

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

open Matrix

variable {P : Pilot} {w η q : ℝ}

/-! ## Sharp upgrade to full ear decay -/

section
variable {E R : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
    [Tip.EarTheory] [AFTheory] {k : ℤ} {f : KV 4 → E} {d : ℝ}

omit [Zoom] [Tip.EarTheory] [AFTheory] in
private theorem margin (d : ℝ) {a b : ℝ} (h : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → a ≤ b + d*t := by
  by_cases g : 0 ≤ d
  · exact ⟨1, by norm_num, fun _ ht _ => h.le.trans
      (le_add_of_nonneg_right (mul_nonneg g ht))⟩
  have pos : 0 < -d := by linarith
  exact ⟨(b-a) / -d, div_pos (by linarith) pos,
    fun _ _ i => by rw [le_div_iff₀ pos] at i; linarith⟩

omit [Tip.EarTheory] [AFTheory] in
private theorem pow_cost {x : K} (e : ExactPrice q x) (n : ℤ) :
    Price (n*q) (x ^ n) := by
  cases n with
  | ofNat a => simpa using (e.pow a).price
  | negSucc a =>
    change Price ((↑(-((a+1 : ℕ) : ℤ)) : ℝ)*q) _
    rw [Int.cast_neg, Int.cast_natCast, neg_mul]
    simpa using (e.pow (a+1)).inv.price

theorem sharp (hw : 0 ≤ w) (e : Ear w w 1 k f) (h : BoundAF w 0 d q f) :
    BoundAF w 0 (-k) q f := by
  apply e.sentinel ⟨hw, le_rfl, le_rfl⟩
  intro a ha
  obtain ⟨_, δ, g⟩ := margin (d+k) ha
  refine ⟨_, δ, ?_⟩
  intro x hx j
  rw [div_one] at j
  obtain ⟨p, r, t⟩ := exists_cost hw hx
  exact ((pow_cost t (-k)).smul (h.val hx t)).mono
    ((g p r (neg_le_neg_iff.mp (j.le t.low))).trans (by push_cast; linarith))

variable [ArcTheory]

theorem ear_dif (hw : 0 ≤ w) (e : Ear w w 1 k f) (v : KV 4) :
    Ear w w 1 (k-1) (fun x => difZ f x v) := by
  suffices ∀ h : Fin 4 → K, Ear w w 1 (k-1)
      (fun x => difZ f x (∑ i, h i • Pi.single i 1)) by
    convert this v
    ext
    simp [Pi.single_apply]
  intro h
  have t : Tuned w w 1 := ⟨hw, le_rfl, le_rfl⟩
  refine (Ear.sum (s := Finset.univ) (fun i _ => (e.D t i).const_smul (h i))).congr t ?_
  intro x hx
  have r := e.reg.holAt hx
  simp only [r.difZ_dir_sum, r.difZ_dir_smul]
  rfl

theorem sharp_one (hw : 0 ≤ w) (e : Ear w w 1 k f) (h : BoundAF w 1 d q f) :
    BoundAF w 1 (-k) q f := by
  intro x hx p t n hn v hv
  interval_cases n
  · simpa using (sharp hw e (h.order (Nat.zero_le _))).val hx t
  · simpa [iterZ_one, sub_eq_add_neg, add_comm] using
      (sharp hw (ear_dif hw e _) (h.dif e.reg (hv.apply 0))).val hx t

end

/-! ## Rigid motions -/

open EarDevice

theorem tuned (hw : 0 ≤ w) : Tuned w w 1 := ⟨hw, le_rfl, le_rfl⟩

section
variable [Tip.EarTheory]

theorem kill_ok (hw : 0 ≤ w) (c) : VecOK w (kill c) :=
  have e := kill_ear (tuned hw) c
  ⟨e.reg, e.sta, fun x _ => kill_parity c x⟩

variable [ToolsTheory] [AFTheory] [AxK.Theory] [ArcTheory] [Neck.NeckTheory]

theorem rigid (hp : Okay P w) : ∃ η, Rigid P w η := by
  obtain ⟨_, pos, d⟩ := edge hp
  have hw := hp.facts.width
  have hs := schwarz_okay hw
  refine ⟨_, ⟨hp, pos, d⟩, kill_ok hw, fun k => kill_bound hw k 2, ?_⟩
  intro c q k
  have r := (kill_ok hw c).toRegAF
  have b := (hp.compare hs d).L_diff r (kill_bound hw k 2) le_rfl
  have j := b.congr ((hp.facts.L_reg r).sub (hs.facts.L_reg r)) hw
    (g := L P (kill c)) (fun _ hx => by
      rw [Pi.sub_apply, schwarz_kill hw c hx, Pi.zero_apply, sub_zero])
  simpa using sharp_one hw (lie_kill_ear hp (tuned hw) c) j

variable [ElemTheory] {c : KV 4}

omit [ToolsTheory] [Neck.NeckTheory] in
theorem y_ok (hw : 0 ≤ w) (c) : VecOK w (Y c) := by
  have e := (cut_ear (tuned hw)).smul (kill_ear (tuned hw) c)
  refine ⟨e.reg, e.sta, fun _ _ => ?_⟩
  rw [Y, Y, yCut, yCut, srad_parity, kill_parity, ← parityM_mulVec,
    ← mulVec_smul, parityM_mulVec]

omit [ToolsTheory] [Neck.NeckTheory] in
theorem y_cost (hw : 0 ≤ w) (k : Price q c) :
    BoundAF w 1 (-1) q (Y c) := by
  simpa using! (cut_bound hw 1).smul (kill_bound hw k 1)
    (cut_ear (tuned hw)).reg (kill_ok hw c).toRegAF

theorem lie_cost (hp : Okay P w) (k : Price q c) :
    BoundAF w 0 2 q (L P (Y c)) := by
  have hw := hp.facts.width
  simpa using sharp hw (lie_y_ear hp (tuned hw) c)
    (hp.facts.L_bound (y_ok hw c).toRegAF (y_cost hw k) (by decide))

variable [Cal.ZoomTheory] [LinearTheory]

theorem strings (hp : Okay P w) : Strings P w where
  hp := hp
  motion := y_ok hp.facts.width
  lie c :=
    let ⟨_, k⟩ := exists_price c
    ⟨_, lie_cost hp k⟩
  quiet := quiet hp

theorem tone (hp : Okay P w) : ∃ η, Tone P w η := by
  obtain ⟨_, pos, d⟩ := edge hp
  have hw := hp.facts.width
  have hs := schwarz_okay hw
  refine ⟨_, ⟨hp, pos, d⟩, strings hp, strings hs, kill_ok hw, schwarz_kill hw, lie_cost hp, ?_⟩
  intro c k
  have b := (hp.compare hs d).L_diff (y_ok hw c).toRegAF (y_cost hw k) (by decide)
  have t := tuned hw
  simpa using! sharp hw ((lie_y_ear hp t c).sub (lie_y_ear hs t c)) b

end

section
variable [AFTheory] [ToolsTheory] [AxK.Theory] [ArcTheory] [LinearTheory]
  [ElemTheory] [Tip.EarTheory] [Neck.NeckTheory]
  [Cal.ZoomTheory] [EE.Theory] [KAnnulus]
  [KGeom] [GenericTheory] [KAreaRender] [IntegrationTheory] [KAreaSym]

omit [Zoom]

theorem markTheory : MarkTheory :=
  ⟨fun hp => (strings hp).works (strings hp).last⟩

theorem squareTheory [KinToolsTheory] [Kin.CovTheory] [RowsTheory] [KerrK.Theory]
    [AxisTheory] [DirichletTheory] : SquareTheory :=
  ⟨fun hp =>
    let ⟨_, t⟩ := tone hp
    square_of_base hp (Song.base hp.facts.width) t.obstruction⟩
end

/-! ## Taking a primitive of the leading term -/

def spring (f : Vec) : Vec := Tip.poisson 0 (Ear.top 1 (-2) f)

theorem action_rot [AxK.Theory] (z : K) :
    ∃ Q : KMat 3 3, Qᵀ * Q = 1 ∧ Tip.action Q = rot z := by
  have a (i : Fin 3) : rotM z 0 i.succ = 0 := by fin_cases i <;> rfl
  have b (i : Fin 3) : rotM z i.succ 0 = 0 := by fin_cases i <;> rfl
  have e : (rotM z)ᵀ * rotM z = 1 := Kin.Rock.moveM_orth false z
  refine ⟨(rotM z).submatrix Fin.succ Fin.succ, ?_, ?_⟩
  · ext i j
    simpa only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, submatrix_apply, a,
      zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] using
      Matrix.ext_iff.mpr e i.succ j.succ
  · funext x i
    cases i using Fin.cases
    · rfl
    · rw [← rotM_mulVec]
      simp only [Tip.action, mulVec, dotProduct, Fin.sum_univ_succ, b, zero_mul, zero_add]
      rfl

section
variable [Tip.EarTheory] [Tip.PoissonTheory] {f g : Vec}

theorem spring_sol (hw : 0 ≤ w) (e : Ear w w 1 (-2) f) :
    Tip.Solves w 0 (Ear.top 1 (-2) f) (spring f) :=
  Note.solves (e.note_top (tuned hw)) hw

theorem spring_ear (hw : 0 ≤ w) (e : Ear w w 1 (-2) f) :
    Ear w w 1 0 (spring f) :=
  (spring_sol hw e).note.ear (tuned hw)

theorem spring_congr (hw : 0 ≤ w) (e : Ear w w 1 (-2) f)
    (h : Set.EqOn f g (extAF w)) : spring f = spring g :=
  Tip.poisson_congr (e.top_congr (tuned hw) h)

theorem spring_add (hw : 0 ≤ w) (e : Ear w w 1 (-2) f) (d : Ear w w 1 (-2) g) :
    spring (f+g) = spring f + spring g :=
  (Tip.poisson_congr (e.top_add d (tuned hw))).trans
    (Note.poisson_add (e.note_top (tuned hw)) (d.note_top (tuned hw)) hw)

theorem spring_linear (hw : 0 ≤ w) (e : Ear w w 1 (-2) f) (l : KV 4 →ₗ[K] KV 4) :
    spring (fun x => l (f x)) = fun x => l (spring f x) :=
  (Tip.poisson_congr (e.top_linear (tuned hw) l)).trans
    (funext (Note.poisson_linear (e.note_top (tuned hw)) hw l))

theorem spring_smul (hw : 0 ≤ w) (e : Ear w w 1 (-2) f) (a : K) :
    spring (a • f) = a • spring f := by
  have t (g : Vec) : a • g = fun x => (a • (LinearMap.id : KV 4 →ₗ[K] KV 4)) (g x) := rfl
  rw [t f, t (spring f)]
  exact spring_linear hw e _

theorem spring_action (hw : 0 ≤ w) (e : Ear w w 1 (-2) f)
    {Q : KMat 3 3} (k : Qᵀ * Q = 1) :
    spring (fun x => f (Tip.action Q x)) = fun x => spring f (Tip.action Q x) :=
  have t := tuned hw
  have h := (e.comp_action t k).top_eq t ((e.note_top t).comp_action hw k)
    ((e.remainder t).comp_action t k)
  (Tip.poisson_congr h).trans (funext (Note.poisson_action (e.note_top t) hw k))

theorem spring_turn [AxK.Theory] (hw : 0 ≤ w) (e : Ear w w 1 (-2) f) (z) :
    spring (turnVec z f) = turnVec z (spring f) := by
  obtain ⟨Q, k, a⟩ := action_rot z
  have h := spring_linear hw (e.comp_action (tuned hw) k) (mulVecLin (rotM z)ᵀ)
  rw [spring_action hw e k, a] at h
  exact h

theorem spring_ok [AxK.Theory] (hw : 0 ≤ w) (e : Ear w w 1 (-2) f)
    (r : VecOK w f) : VecOK w (spring f) := by
  have d := spring_ear hw e
  refine ⟨d.reg, d.sta, ?_⟩
  have a : Tip.action (-1) = parity := funext fun _ => by simp [Tip.action, parity, neg_mulVec]
  have k : (-1 : KMat 3 3)ᵀ * (-1) = 1 := by simp
  have h := spring_congr hw (g := fun x => parityM *ᵥ f x)
    (e.comp_action (tuned hw) k) (fun _ hx => by simp only [a, r.even _ hx, parityM_mulVec])
  rw [spring_action hw e k, a] at h
  exact fun x _ =>
    (congrFun (h.trans (spring_linear hw e (mulVecLin _))) x).trans (parityM_mulVec _)

end

/-! ## The seed -/

def seed (P : Pilot) (h : Ten) : Vec := - liftV P (spring (B P h))

variable {h g : Ten} {c : KV 4}

def Ticket (w q : ℝ) (h : Ten) : Prop := BoundAF w 0 1 (q+3*w) h

theorem ticket (d : Decays w h) : ∃ q, Ticket w q h := by
  obtain ⟨r, b⟩ := d.ear.bounded
  refine ⟨r-3*w, ?_⟩
  simpa [Ticket] using b

section
variable [AFTheory]

theorem discount (hw : 0 ≤ w) (b : BoundAF w 0 1 q h) :
    Ticket w (q-5*w) h := b.mono (by linarith)

theorem token (hw : 0 ≤ w) (d : Decays w h) (t : Ticket w q h) :
    BoundAF w 1 1 (q+2*w) h :=
  (BoundAF.more t d.toRegAF hw 1).mono (by push_cast; linarith)

end

section
variable [AFTheory] [ToolsTheory] [ArcTheory] [AxK.Theory]
  [Neck.NeckTheory] [Tip.EarTheory]
  (hp : Okay P w)
include hp

theorem body (d : Decays w h) : Ear w w 1 (-2) (B P h) :=
  have t := tuned hp.facts.width
  (pair hp t).run t Grades.graded_B d.ear

theorem lift_ear {k} {v : Vec} (e : Ear w w 1 k v) : Ear w w 1 k (liftV P v) := by
  have r := (pair hp (tuned hp.facts.width)).inv
  rw [← zero_add k]
  exact .pi fun i => .sum (s := Finset.univ) fun j _ => (r.entry i j).mul (e.apply j)

theorem L_ear {k} {v : Vec} (e : Ear w w 1 k v) : Ear w w 1 (k-1) (L P v) :=
  have t := tuned hp.facts.width
  (pair hp t).run t Grades.graded_L e

theorem spring_rate (d : Decays w h) (t : Ticket w q h) :
    InTune (-2) (q+2*w) (Ear.top 1 (-2) (B P h)) := by
  apply (body hp d).price_top (tuned hp.facts.width)
  rw [show -((-2:ℤ):ℝ) = 1+1 by norm_num]
  exact hp.facts.B_bound d.toRegAF (token hp.facts.width d t) (by decide)

variable [Tip.PoissonTheory]

theorem spring_base (d : Decays w h) : Ear w w 1 0 (spring (B P h)) :=
  spring_ear hp.facts.width (body hp d)

theorem seed_ear (d : Decays w h) : Ear w w 1 0 (seed P h) :=
  (lift_ear hp (spring_base hp d)).neg

theorem seed_ok (d : Decays w h) : VecOK w (seed P h) := by
  have s := lift_ok hp (spring_ok hp.facts.width (body hp d) (hp.facts.B_ok d.toTenOK))
  simpa [seed] using! Good.smul (k := .v) s (-1)

theorem seed_bound (d : Decays w h) (t : Ticket w q h) :
    BoundAF w 2 0 q (seed P h) := by
  have hw := hp.facts.width
  have b := Note.price_poisson (k := 0) ((body hp d).note_top (tuned hw)) hw
    (spring_rate hp d t)
  have r := (spring_base hp d).reg
  have g : BoundAF w 2 0 q (spring (B P h)) := by
    simpa using! (b.bound hw).more r hw 2
  exact (lift_cost hp r g).neg (lift_reg hp r)

variable [LinearTheory]

theorem seed_lifts {I R : Type} [Reps I R] {s : Set I} {f : I → Ten}
    (g : ∀ i ∈ s, Decays w (f i) ∧ Ticket w q (f i))
    (l : LiftsOn (Function.uncurry f) (s ×ˢ extAF w)) :
    LiftsOn (fun a => seed P (f a.1) a.2) (s ×ˢ extAF w) := by
  have hw := hp.facts.width
  have r i hi := body hp (g i hi).1
  have b := Ear.lifts_top (tuned hw) r
    (hp.linear.B.lifts (fun i hi => (g i hi).1.toRegAF) l)
  have a := Tip.lifts_poisson (k := 0) hw (fun i h => (r i h).note_top (tuned hw))
    (fun i h => spring_rate hp (g i h).1 (g i h).2) b
  exact ((hp.facts.inv_reg.lifts.comp (.snd .id) (fun _ j => j.2)).mulVec
    (a.mono (fun _ j => ⟨j.1, srad_pos hw j.2⟩))).neg

theorem seed_congr (d : Decays w h) (e : Set.EqOn h g (extAF w)) :
    seed P h = seed P g := by
  unfold seed
  rw [spring_congr hp.facts.width (body hp d) (hp.linear.B.congr e)]

theorem seed_add (d : Decays w h) (r : Decays w g) :
    seed P (h+g) = seed P h + seed P g := by
  unfold seed
  have hw := hp.facts.width
  rw [← spring_congr (f := B P h + B P g) hw ((body hp d).add (body hp r))
    (hp.linear.B.add d.toRegAF r.toRegAF).symm,
    spring_add hw (body hp d) (body hp r)]
  funext x
  simp only [liftV, Pi.add_apply, Pi.neg_apply, mulVec_add, neg_add]

theorem seed_smul (d : Decays w h) (a : K) :
    seed P (a • h) = a • seed P h := by
  unfold seed
  have e := body hp d
  have hw := hp.facts.width
  have k : spring (B P (a • h)) = a • spring (B P h) :=
    (spring_congr (f := a • B P h) hw (e.const_smul a) (hp.linear.B.smul d.toRegAF a).symm).symm.trans
      (spring_smul hw e a)
  rw [k]
  funext x
  simp [liftV, mulVec_smul]

end

theorem spins [Tip.EarTheory] [AxK.Theory] [LinearTheory]
    (hw : 0 ≤ w) (d : Decays w h) (z) : Decays w (turnTen z h) := by
  obtain ⟨Q, k, e⟩ := action_rot z
  have a := d.ear.comp_action (tuned hw) k
  rw [e] at a
  exact ⟨turnTen_ok hw d.toTenOK z, a.linear (LinearMap.mulLeftRight K ((rotM z)ᵀ, rotM z))⟩

section
variable [AFTheory] [ToolsTheory] [ArcTheory] [AxK.Theory] [LinearTheory]
  [Neck.NeckTheory] [Tip.EarTheory] [Tip.PoissonTheory]
  (hp : Okay P w)
include hp

theorem seed_turn (d : Decays w h) (z) :
    Set.EqOn (seed P (turnTen z h)) (turnVec z (seed P h)) (extAF w) := by
  have hw := hp.facts.width
  intro x hx
  rw [seed, spring_congr hw (body hp (spins hw d z)) (hp.linear.turn_B d.toRegAF z),
    spring_turn hw (body hp d), Pi.neg_apply, lift_turn hp _ z hx]
  simp [seed, turnVec, mulVec_neg]

/-! ## Improved gauge error -/

variable [EarExtraTheory]

omit [LinearTheory] in
theorem cancel (d : Decays w h) :
    Ear w w 1 (-3) (B P h - rough P (spring (B P h))) := by
  have hw := hp.facts.width
  have t := tuned hw
  have e := body hp d
  have j := (hp.rough_ear hw le_rfl le_rfl (spring_base hp d)).2
  refine ((e.remainder t).sub j).congr t ?_
  intro x hx
  simp only [Pi.sub_apply, (spring_sol hw e).lap_eq (srad_pos hw hx)]
  abel

variable [EE.Theory] [Cal.ZoomTheory]

theorem pull_seed (d : Decays w h) :
    Ear w w 1 (-3) (pull P h (seed P h)) := by
  have r := (spring_base hp d).reg
  have s := lift_reg hp r
  apply (cancel hp d).congr (tuned hp.facts.width)
  intro x hx
  rw [pull, dressed, seed, hp.linear.B.add d.toRegAF (hp.facts.L_reg s.neg) hx, Pi.add_apply,
    hp.linear.B.congr (hp.linear.L.neg s) hx, hp.linear.B.neg (hp.facts.L_reg s) hx,
    Pi.neg_apply, lift_rough hp r hx, ← sub_eq_add_neg]
  rfl

theorem pull_ear (d : Decays w h) (c) :
    Ear w w 1 (-3) (pull P h (seed P h + kill c)) := by
  have hw := hp.facts.width
  have t := tuned hw
  have l := lie_kill_ear hp t c
  have r := seed_ok hp d
  have i : Set.EqOn (dressed P h (seed P h + kill c))
      (dressed P h (seed P h) + L P (kill c)) (extAF w) :=
    fun _ hx => by
      simp only [dressed, Pi.add_apply,
        hp.linear.L.add r.toRegAF (kill_ok hw c).toRegAF hx, add_assoc]
  refine ((pull_seed hp d).add ((pair hp t).run t Grades.graded_B l)).congr t ?_
  exact ((hp.linear.B.congr i).trans (hp.linear.B.add
    (dressed_ok hp d.toTenOK r).toRegAF l.reg)).symm

end

namespace Rigid
variable [AFTheory] [ToolsTheory] [ArcTheory] [AxK.Theory] [LinearTheory]
  [Neck.NeckTheory] [Tip.EarTheory] [Tip.PoissonTheory]
  (z : Rigid P w η)
include z

variable [EarExtraTheory] [EE.Theory] [Cal.ZoomTheory]

theorem pluck (d : Decays w h) (t : Ticket w q h) : Pluck P w q h (seed P h) := by
  have hw := z.hp.facts.width
  have s := (seed_ok z.hp d)
  have b := seed_bound z.hp d t
  have g := z.hp.facts.L_reg s.toRegAF
  intro c k
  have r : VecOK w (seed P h + kill c) := Good.add (k := .v) s (z.ok c)
  have j := z.hp.facts.L_reg (z.ok c).toRegAF
  have l : BoundAF w 1 1 q (L P (seed P h + kill c)) := by
    have u := z.hp.facts.L_bound s.toRegAF b le_rfl
    rw [zero_add] at u
    have v := ((z.fee k).mono (le_add_of_nonneg_right z.pos.le)).decay hw
      (show (1:ℝ) ≤ 2 by norm_num)
    exact (u.add v g j).congr (g.add j) hw (z.hp.linear.L.add s.toRegAF (z.ok c).toRegAF).symm
  have m : BoundAF w 1 1 q (dressed P h (seed P h + kill c)) :=
    ((token hw d t).mono (by linarith)).add l d.toRegAF (z.hp.facts.L_reg r.toRegAF)
  exact ⟨d.toTenOK, r,
    (b.decay hw (by norm_num)).add (z.growth k) s.toRegAF (z.ok c).toRegAF, m,
    (sharp hw (pull_ear z.hp d c) (z.hp.facts.B_bound
      (dressed_ok z.hp d.toTenOK r).toRegAF m (by decide))).decay hw (by norm_num)⟩

end Rigid

/-! ## Assembly -/

@[instance_reducible] def poseOp : PoseOp where
  pose P w h := balance P w h (seed P h)

attribute [local instance] poseOp

theorem decays_add [AxK.Theory] [AFTheory] [Tip.EarTheory]
    (d : Decays w h) (e : Decays w g) : Decays w (h+g) :=
  ⟨Good.add (k := .m) d.toTenOK e.toTenOK, d.ear.add e.ear⟩

theorem decays_smul [AxK.Theory] [AFTheory] [Tip.EarTheory]
    (d : Decays w h) (a : K) : Decays w (a • h) :=
  ⟨Good.smul (k := .m) d.toTenOK a, d.ear.const_smul a⟩

variable [AFTheory] [ToolsTheory] [ArcTheory] [AxK.Theory] [LinearTheory]
  [Neck.NeckTheory] [Tip.EarTheory] [Tip.PoissonTheory] [EarExtraTheory]
  [Cal.ZoomTheory] [EE.Theory] [DirichletTheory] [KinToolsTheory]
  [AxisTheory] [KGeom] [GenericTheory] [KAreaRender]

namespace Rigid
variable (z : Rigid P w η)
include z

theorem posted (d : Decays w h) : Level P w h (seed P h) (pose P w h) :=
  let ⟨_, t⟩ := ticket d
  z.level (z.pluck d t)

theorem works [KAreaSym] [Kin.CovTheory] [RowsTheory] [SquareTheory] : PoseWorks P w where
  valid d :=
    let ⟨_, s⟩ := z.posted d
    s.ok
  trace d :=
    let ⟨_, s⟩ := z.posted d
    s.face
  bound d _ b :=
    ((z.selected (z.pluck d (discount z.hp.facts.width b))).dance_cost z.hp).order
      (by decide)
  estimate d _ r _ bulk kin work :=
    let ⟨_, t⟩ := ticket d
    have g := z.pluck d t
    (z.slide g).estimate z.hp ((z.selected g).dressed_cost z.hp) r bulk kin work
  congr d e j :=
    z.unique ((z.posted d).change z.hp j (fun _ _ => congrFun (seed_congr z.hp d j) _))
      (z.posted e)
  add d e := by
    apply z.unique (z.posted (decays_add d e))
    rw [seed_add z.hp d e]
    exact (z.posted d).add z.hp (z.posted e)
  smul d a := by
    apply z.unique (z.posted (decays_smul d a))
    rw [seed_smul z.hp d a]
    exact (z.posted d).smul z.hp a
  turn d a :=
    z.unique (z.posted (spins z.hp.facts.width d a))
      (((z.posted d).turn z.hp a).change z.hp (fun _ _ => rfl) (seed_turn z.hp d a).symm)
  lifts {I R _ s h q} g l :=
    have r : ∀ i ∈ s, Decays w (h i) ∧ Ticket w (q-5*w) (h i) :=
      fun i hi => ⟨(g i hi).1, discount z.hp.facts.width (g i hi).2⟩
    z.lifts (fun i hi => z.pluck (r i hi).1 (r i hi).2) l (seed_lifts z.hp r l)

variable [ExpansionTheory]

theorem ear (d : Decays w h) : Ear w w 1 1 (pose P w h) := by
  have hw := z.hp.facts.width
  have g := tuned hw
  obtain ⟨_, t⟩ := ticket d
  have j := (z.selected (z.pluck d t)).solution z.hp
  obtain ⟨_, b⟩ := j.decay
  have m := (ExpansionTheory.expansion z.hp hw le_rfl le_rfl).vec
    j.toVecOK b j.eq_bulk (pull_ear z.hp d _)
  have s := (seed_ear z.hp d).up g (show (0:ℤ) ≤ 1 by decide)
  exact (s.add (kill_ear g _)).sub ((lift_ear z.hp m).up g (by decide))

theorem ear_L (d : Decays w h) : Ear w w 1 (-1) (L P (pose P w h)) := by
  have g := tuned z.hp.facts.width
  obtain ⟨_, t⟩ := ticket d
  have e : Ear w w 1 0 (dressed P h (pose P w h)) :=
    (d.ear.up g (by decide)).add (L_ear z.hp (z.ear d))
  have b := (z.selected (z.pluck d t)).dressed_cost z.hp
  have a : Ear w w 1 (-1) (dressed P h (pose P w h)) :=
    e.improve g (b := -1) (by rw [neg_neg]; exact b.order (by decide)) (by norm_num)
  refine (a.sub d.ear).congr g ?_
  intro x hx
  exact add_sub_cancel_left _ _

end Rigid

omit [Zoom]
theorem poseTheory [KAreaSym] [Kin.CovTheory] [RowsTheory] [SquareTheory] :
    PoseTheory where
  works hp := let ⟨_, z⟩ := rigid hp; z.works

theorem poseEarTheory [ExpansionTheory] : PoseEarTheory where
  ear hp := let ⟨_, z⟩ := rigid hp; z.ear
  L_ear hp := let ⟨_, z⟩ := rigid hp; z.ear_L

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.SS.Booth.poseOp
  SmoothBranching.ADS.Screen.SS.Booth.squareTheory
  SmoothBranching.ADS.Screen.SS.Booth.markTheory
  SmoothBranching.ADS.Screen.SS.Booth.poseTheory
  SmoothBranching.ADS.Screen.SS.Booth.poseEarTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth
