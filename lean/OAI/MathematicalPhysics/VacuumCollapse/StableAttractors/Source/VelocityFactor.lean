module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FJ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Factorization of total derivatives

Infrastructure for showing the slot kernel closes on finite jets.
A scene expression factors at order n when it's smooth in Rates, Slots,
and two jet tapes at the moving event (no absolute time). We require
smoothness of this model only at genuine medium jets. This can be
upgraded at the end via polynomial retraction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Filter Topology Cyl ER VelJet
namespace Kernel
open scoped EO Est

variable {c : Config} {k l : ℕ∞} {n m : ℕ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Ok (k : ℕ∞) (r : Scene c) : Prop where
  good : Good c r.v
  valid : r.z.Valid
  temp : Temporal (tensor r.g r.base)
  reg : CAt k r.g r.base
  data : CAt k r.data r.base

variable {r : Scene c}

lemma Ok.lower (h : Ok k r) (hl : l ≤ k) : Ok l r :=
  ⟨h.good, h.valid, h.temp, h.reg.lower hl, h.data.lower hl⟩

lemma Ok.temporal (h : Ok k r) : TemporalAt k (tensor r.g) r.base :=
  ⟨RootCalc.un h.reg, h.reg.continuousAt.eventually (temporal_eventually h.temp)⟩

abbrev State (c : Config) := ℝ × Slots c

def state (r : Scene c) (w : Voices c) : State c := (r.t, r.z, w)

def move (r : Scene c) (p : State c) : Scene c := {r with t := p.1, z := p.2.1}

def point (p : State c) := p.2.1.1.event p.1

lemma point_reg (p : State c) (hp : p.2.Valid) : CAt ⊤ point p :=
  FJ.event contDiffAt_snd.fst.fst hp contDiffAt_fst

lemma Ok.ev (h : Ok k r) (hk : k ≠ ⊤) (w : Voices c) :
    ∀ᶠ p in 𝓝 (state r w), Ok k (move r p) := by
  have t : Tendsto point (𝓝 (state r w)) (𝓝 r.base) :=
    (point_reg _ h.valid).continuousAt
  have p : Tendsto (fun p => p.2.1.1) (𝓝 (state r w)) (𝓝 r.z.1) :=
    continuousAt_snd.fst.fst
  filter_upwards [p.eventually h.valid.eventually, t.eventually (h.reg.ev hk),
    t.eventually (h.data.ev hk), t.eventually h.temporal.eventually_temporal] with p hp h1 h2 h3
  exact ⟨h.good, hp, h3, h1, h2⟩

lemma truncate_reg (hn : n ≤ m) (b : Bundle c m) : CAt ⊤ (truncate hn) b := by
  unfold truncate Tape.trunc; est

def load (n : ℕ) (r : Scene c) (w : Voices c) : Bundle c n :=
  (tape n r.data r.base, tape n r.g r.base, r.v, r.z, w)

abbrev Expr (c : Config) (E : Type) := Scene c → Voices c → E

def hereAt (f : Expr c E) (r : Scene c) (p : State c) := f (move r p) p.2.2

/-- Expression is a smooth function on bundles, evaluated by load, under scene hypotheses. -/
def Factors (n : ℕ) (f : Expr c E) : Prop :=
  ∃ M : Bundle c n → E, ∀ ⦃r⦄, Ok n r → ∀ w,
    CAt ⊤ M (load n r w) ∧ M (load n r w) = f r w

namespace Factors
variable {f : Expr c E}

lemma eq (hf : Factors n f) {g : Expr c E} (he : ∀ r, Ok n r → ∀ w, f r w = g r w) :
    Factors n g := by
  obtain ⟨M, h⟩ := hf
  exact ⟨M, fun r hr w => ⟨(h hr w).1, (h hr w).2.trans (he r hr w)⟩⟩

lemma post (hf : Factors n f) (A : E → F)
    (ha : ∀ r, Ok n r → ∀ w, CAt ⊤ A (f r w)) : Factors n (fun r w => A (f r w)) := by
  obtain ⟨M, h⟩ := hf
  refine ⟨A ∘ M, fun r hr w => ⟨(h hr w).1.thenPost ?_, congrArg _ (h hr w).2⟩⟩
  rw [(h hr w).2]; exact ha r hr w

lemma pair (hf : Factors n f) {g : Expr c F} (hg : Factors n g) :
    Factors n (fun r w => (f r w, g r w)) := by
  obtain ⟨M, h⟩ := hf; obtain ⟨N, i⟩ := hg
  exact ⟨fun p => (M p, N p), fun _ hr w =>
    ⟨(h hr w).1.prodMk (i hr w).1, Prod.ext (h hr w).2 (i hr w).2⟩⟩

lemma pi {ι : Type} [Fintype ι] {f : Expr c (ι → E)}
    (hf : ∀ i, Factors n (fun r w => f r w i)) : Factors n f := by
  choose M hm using hf
  exact ⟨fun p i => M i p, fun _ hr w =>
    ⟨contDiffAt_pi.mpr (fun i => (hm i hr w).1), funext fun i => (hm i hr w).2⟩⟩

lemma const (x : E) : Factors n (c := c) (fun _ _ => x) :=
  ⟨fun _ => x, fun _ _ _ => ⟨contDiffAt_const, rfl⟩⟩

lemma base : Factors n (c := c) (load n) := ⟨id, fun _ _ _ => ⟨contDiffAt_id, rfl⟩⟩

lemma raise (hf : Factors n f) (hn : n ≤ m) : Factors m f := by
  obtain ⟨M, H⟩ := hf
  refine ⟨M ∘ truncate hn, fun r hr w => ?_⟩
  have a := H (hr.lower (Nat.cast_le.mpr hn)) w
  exact ⟨(truncate_reg hn _).thenPost a.1, a.2⟩

lemma g : Factors n (c := c) (fun r _ => r.g r.base) :=
  base.post (fun p => p.2.1.value) (by unfold Tape.value; intros; est)

lemma data : Factors n (c := c) (fun r _ => r.data r.base) :=
  base.post (fun p => p.1.value) (by unfold Tape.value; intros; est)

lemma v : Factors n (c := c) (fun r _ => r.v) := base.post (fun p => p.2.2.1) (by intros; est)

lemma z : Factors n (c := c) (fun r _ => r.z) := base.post (fun p => p.2.2.2.1) (by intros; est)

lemma voices : Factors n (c := c) (fun _ w => w) := base.post (fun p => p.2.2.2.2) (by intros; est)

end Factors

/-! ### Regularity and the direction lift -/

lemma here_load (h : Ok (k+n) r) (w : Voices c) :
    CAt k (hereAt (load n) r) (state r w) := by
  have hp := (point_reg (state r w) h.valid).lower (l := k) le_top
  exact (hp.thenPost (h.data.tape n le_rfl)).prodMk ((hp.thenPost (h.reg.tape n le_rfl)).prodMk
    (contDiffAt_const.prodMk contDiffAt_snd))

lemma Factors.reg {f : Expr c E} (hf : Factors n f) (h : Ok (k+n) r) (w : Voices c) :
    CAt k (hereAt f r) (state r w) := by
  obtain ⟨M, H⟩ := hf
  have hn : Ok n r := h.lower (by enat_omega)
  refine ((here_load h w).thenPost ((H hn w).1.lower le_top)).congr_of_eventuallyEq ?_
  filter_upwards [hn.ev (by simp) w] with p hp using (H hp _).2.symm

lemma tapeSlope_eq {f : X 4 → E} {x : X 4} (hf : CAt (↑(n+1)) f x) (dx : X 4) :
    fderiv ℝ (tape n f) x dx = tapeSlope (tape (n+1) f x) dx := by
  rw [fderiv_eq_sum]
  simp_rw [pd_tape hf]
  rfl

@[local est] lemma tapeSlope_reg {b : F → Tape (Fin 4) E (n+1)} {dx : F → X 4} {p : F}
    (hb : CAt k b p) (hd : CAt k dx p) : CAt k (fun q => tapeSlope (b q) (dx q)) p := by
  unfold tapeSlope Tape.slice; est

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run.tape {t : ℝ} {f : ℝ → X 4} {x dx : X 4}
    (h : Run t f x dx) {A : X 4 → E} (ha : CAt (↑(n+1)) A x) :
    Run t (fun u => tape n A (f u)) (tape n A x) (tapeSlope (tape (n+1) A x) dx) := by
  rw [← tapeSlope_eq ha]
  exact h.map (ha.tape n (by enat_omega)).diff1

lemma center_reg {p : Pose c} (hp : p.Valid) : CAt ⊤ Pose.center p :=
  FJ.center (z := id) contDiffAt_id hp

lemma point_run {p : State c} (hp : p.2.Valid) (u : State c) :
    Run 0 (fun a => point (p + a • u)) (point p) (jump p.2.1 u) :=
  (Run.line p.1 u.1).cons ((Run.line _ _).map ((center_reg hp).diff le_top))

lemma displacement_reg (b : Bundle c (n+1)) (hb : b.2.2.2.Valid) (d : Dir c n) :
    CAt ⊤ (Function.uncurry displacement) (b, d) := by
  have hj := (center_reg hb).fderiv_c (l := ⊤) le_top
  unfold Function.uncurry displacement jump
  dsimp only
  est

lemma load_run (h : Ok (↑(n+1)) r) (w : Voices c) (u : State c) :
    Run 0 (fun a => hereAt (load n) r (state r w + a • u)) (load n r w)
      (displacement (load (n+1) r w) (0, 0, 0, u)) := by
  have hp := point_run (p := state r w) h.valid u
  simp only [displacement, add_zero]
  exact (hp.tape h.data).pair ((hp.tape h.reg).pair ((Run.const r.v).pair (Run.line _ u.2)))

/-- Chain rule: the derivative along a given state direction factors, paying
for the direction itself and one extra jet on the original expression. -/
lemma Factors.dir {f : Expr c E} {u : Expr c (State c)} (hf : Factors n f)
    (hu : Factors (n+1) u) :
    Factors (n+1) (fun r w => deriv
      (fun a : ℝ => hereAt f r (state r w + a • u r w)) 0) := by
  have hi : Factors (n+1) (fun r w => ((0, 0, 0, u r w) : Dir c n)) :=
    (const 0).pair ((const 0).pair ((const 0).pair hu))
  have hp := (Factors.base.pair hi).post (Function.uncurry displacement)
    (fun _ hr _ => displacement_reg _ hr.valid _)
  obtain ⟨M, H⟩ := hf
  have hb := (Factors.base.raise (Nat.le_succ n)).pair hp
  refine (hb.post (fun p => fderiv ℝ M p.1 p.2) ?_).eq ?_
  · intro r hr w
    have hd := (H (hr.lower (by enat_omega)) w).1.fderiv_c (l := ⊤) le_top
    est
  · intro r hr w
    have hn : Ok n r := hr.lower (by enat_omega)
    have hp := (load_run hr w (u r w)).map ((H hn w).1.diff le_top)
    have ht := (Run.line (state r w) (u r w)).tend
    refine ((hp.cong ?_).der.deriv).symm
    filter_upwards [ht.eventually (hn.ev (by simp) w)] with a ha using (H ha _).2

/-! ### Frame ODE and total derivatives -/

lemma Factors.tensorTape :
    Factors n (c := c) (fun r _ => tape n (tensor r.g) r.base) := by
  have h (b : Ten ℝ) : CAt ⊤ unpack b := RootCalc.un (a := id) contDiffAt_id
  refine (Factors.base.post (fun p => Tape.post unpack p.2.1) ?_).eq ?_
  · intro r hr w
    exact CAt.thenPost contDiffAt_snd.fst (Tape.cAt_post ((h _).lower le_top))
  · intro r hr w
    exact (tape_comp ((h _).lower le_top) hr.reg).symm

lemma Factors.z1 :
    Factors (c.N+1) (fun (r : Scene c) _ => r.z1) := by
  have h := tensorTape (c := c) (n := c.N+1)
  refine ((h.pair (Factors.v.pair Factors.z)).post (fun p => frameVelTape p.1 p.2.1 p.2.2)
    (fun _ hr _ => smooth_frameVelTape hr.valid (by exact hr.temp) _)).eq ?_
  intro r hr w
  exact (frameVel_eq hr.valid (by simpa using! hr.temporal) r.v).symm

def trend (r : Scene c) (y : Voices c) : State c := (1, r.z1, y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma step_eq (f : Expr c E) (r : Scene c) (w y : Voices c) (a : ℝ) :
    f (r.step a) (w + a • y) = hereAt f r (state r w + a • trend r y) := by
  simp [Scene.step, hereAt, move, state, trend]

lemma Factors.dt {f : Expr c E} {y : Expr c (Voices c)} (hf : Factors n f)
    (hy : Factors (n+1) y) (hn : c.N ≤ n) :
    Factors (n+1) (fun r w => r.dt w (y r w) f) := by
  have hut : Factors (n+1) (fun r w => trend r (y r w)) :=
    (const 1).pair ((z1.raise (Nat.succ_le_succ hn)).pair hy)
  refine (hf.dir hut).eq ?_
  intro r hr w; rw [Scene.dt]; simp_rw [step_eq]

lemma Factors.z2 : Factors (c.N+2) (fun (r : Scene c) _ => r.z2) :=
  z1.dt (const 0) (Nat.le_succ _)

/-- Formal time differentiation computes actual path derivatives on
any tangent with this slope. -/
lemma Factors.dtAlong {f : Expr c E} (hf : Factors n f) (h : Ok (n+1) r)
    {t : ℝ} {w y : Voices c} {u : ℝ → State c}
    (hu : Run t u (state r w) (trend r y)) :
    HasDerivAt (fun a => hereAt f r (u a)) (r.dt w y f) t := by
  have df := (hf.reg (h.lower (by enat_omega)) w).diff1
  unfold Scene.dt
  simp_rw [step_eq]
  rw [((Run.line ..).map df).der.deriv]
  exact (hu.map df).der

lemma Factors.step_deriv {f : Expr c E} (hf : Factors n f) (h : Ok (↑(n+1)) r)
    (w y : Voices c) :
    HasDerivAt (fun a => f (r.step a) (w + a • y)) (r.dt w y f) 0 := by
  simp_rw [step_eq]
  exact hf.dtAlong (h.lower (by simp)) (Run.line ..)

/-! ### Smooth models even on formal bundles

`Factors` only asks for smoothness at loads of actual scene inputs satisfying
`Ok`. It's simpler when building up the model that we needn't check
nondegeneracy hypotheses etc. at hypothetical inputs.

In `Factors.upgrade`, finish with a version smooth even on formal bundle
inputs (valid lower-order data, no compatibility needed for the tapes).
Make a real scene by installing the tapes as polynomials around its event;
then load back a bundle and feed this into the original model; i.e.,
symmetrize both tapes. -/

lemma Factors.upgrade {f : Expr c E} (hf : Factors n f) :
    ∃ M : Bundle c n → E,
      (∀ ⦃r⦄, Ok n r → ∀ w, M (load n r w) = f r w) ∧
      (∀ b, Good c b.2.2.1 → Temporal (unpack b.2.1.value) → b.2.2.2.Valid → CAt ⊤ M b) := by
  obtain ⟨M, H⟩ := hf
  let x (b : Bundle c n) := b.2.2.2.1.1.event 0
  let r (b : Bundle c n) : Scene c :=
    ⟨b.1.evalAt (x b), b.2.1.evalAt (x b), b.2.2.1, 0, b.2.2.2.1⟩
  let R b := load n (r b) b.2.2.2.2
  refine ⟨M ∘ R, ?_, ?_⟩
  · intro s hs w
    rw [Function.comp_apply, show R (load n s w) = load n s w from Prod.ext
      (Tape.tape_evalAt (tape_symm hs.data) _) (Prod.ext (Tape.tape_evalAt (tape_symm hs.reg) _) rfl)]
    exact (H hs w).2
  · intro b hv ht hs
    have hx : CAt ⊤ x b := FJ.event contDiffAt_snd.snd.snd.fst.fst hs contDiffAt_const
    have hd := Tape.cAt_evalAt_family contDiffAt_fst hx (x b)
    have hg := Tape.cAt_evalAt_family contDiffAt_snd.fst hx (x b)
    have ok : Ok n (r b) :=
      ⟨hv, hs, by change Temporal (unpack (b.2.1.evalAt (x b) (x b))); rwa [Tape.evalAt_self],
       hg.right.lower le_top, hd.right.lower le_top⟩
    have hb := contDiffAt_id.prodMk hx
    have hr : CAt ⊤ R b := (CAt.thenPost hb (hd.tape_joint n le_top)).prodMk
      ((CAt.thenPost hb (hg.tape_joint n le_top)).prodMk contDiffAt_snd.snd)
    exact hr.thenPost (H ok _).1

end Kernel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
