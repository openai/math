module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Perform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Spot

/-!
# Ownership of the settings

After playback and trim, the tentative solutions are
`u = rep.eval K + wing`; the settings become actual sampled settings.
Use `Sample` on sensor loci, where the wing has dropped out and the phase
is nonstationary whenever needed. The result is an input (`Bandcheck`)
for the final step of the error analysis: a Roll, trims, and a Press
with the *profile* settings, plus the certification that passing to
actual settings means only a negligible change everywhere
(in fact zero near the chip). Based on `Primed` we give `Valid`
conditional on a residual implication `Reread`.

This file also records control to first order in the small knob size
of the change from root settings; again it only costs an expansion
on the ordinary smooth region because of locality.

The second half below proves `Reread` and assembles `Finale.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

section

open Ultra Filter Set Wedge Next EAlg
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped Weyl.Fast

sb_fix_matrix

namespace Board

variable {θ : Turf} (B : Board θ)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Reread goal -/

structure Shift (z : Hy ℂ) (U : Set X) (m n : Hy (X → EnvFn)) : Prop where
  locked : Ev (∀ x ∈ B.chip, ∀ᶠ y in 𝓝 x, ∀ p ∈ U, n p y = m p y)
  tiny : ∃ A : Hy ℝ, A ≺[B.ω.poly] 1 ∧ B.All .base A z U (n - m)

structure Bandcheck (φ : Scalar) (U : Set X) (r : Hy (X → Parade θ))
    (m n : Hy (X → EnvFn)) : Prop where
  roll : B.Roll φ U (fun p => (r p).toScroll)
  trim : B.Trim U r
  hidden : B.Hidden U (fun p => (r p).l) (fun p => (r p).plus)
  press : B.Press U (fun p => (r p).toScroll) m
  shift : B.Shift 1 U m n
  echo : Ev (∀ p ∈ U, Function.Periodic (n p) (tx B.P 0))

structure BandcheckPair (z : Hy ℂ) (U : Set X) (r : Hy (X → Parade θ))
    (d : Hy (X → Duo (Parade θ))) (m : Hy (X → EnvFn))
    (dm dn : Hy (X → Duo EnvFn)) (q : Hy (X → Duo TenField)) : Prop where
  roll : B.RollPair z U (fun p => (r p).toScroll) (fun p i => (d p i).toScroll)
  trim : B.TrimPair z U r d
  hidden (i) : B.Hidden U (fun p => (r p).l) (fun p => (d p i).plus)
  press : B.PressPair z U (fun p => (r p).toScroll) (fun p i => (d p i).toScroll)
    m dm q
  shift (i) : B.Shift z U (fun p => dm p i) (fun p => dn p i)
  echo : Ev (∀ p ∈ U, Repeats z (tx B.P 0) univ (dn p))
  rhs (i) : B.All .base 1 z U (fun p => q p i)

structure Reread (φ : Scalar) (U : Set X) : Prop where
  path {r m n} (h : B.Bandcheck φ U r m n) :
    B.Press U (fun p => (r p).toScroll) n ∧ B.Accurate U r n
  pair {r m n z d dm dn q} (h : B.Bandcheck φ U r m n)
      (k : B.BandcheckPair z U r d m dm dn q) :
    B.PressPair z U (fun p => (r p).toScroll) (fun p i => (d p i).toScroll) n dn q ∧
      B.AccuratePair z U r d n dn q

/-! ## Empty profiles for exact actual echoes -/

def dryRep (g : TenField) : Rep := (g, 0, 0)

namespace Showtime

lemma dryRep_quiet {s : Ha.Scene} {g} : Sample.Quiet s (dryRep g) :=
  fun _ _ => Eventually.of_forall fun _ _ => rfl

variable {B} {r : Parade θ} {K : ℝ}
variable (h : B.Showtime r) (a : B.Axle)
include h a

lemma sensor_echo : Sample.Echo B.τ.scene B.P (dryRep (r.u K)) :=
  fun _ hx => (a.near_sensor h.scroll.lilt.fit hx).mono fun _ hy =>
    ⟨repeats_one_diag.mp h.echo_u _ hy, rfl, fun _ => rfl⟩

variable (v : ∀ x ∈ B.τ.scene.setup.sensors, Reduced.Good (r.u K x))
include v

lemma sensor_proper : Sample.Proper B.τ.scene 0 (dryRep (r.u K)) where
  g := fun _ hx => (h.cd_u (a.sensor_now h.scroll.lilt.fit hx)).of_le (by decide)
  φ _ _ := contDiffAt_const
  amp _ _ _ := contDiffAt_const
  good x hx t := by rw [zero_smul, add_zero]; exact v x hx

variable (k : Sample.Exact B.τ.scene B.P)
include k

lemma actual_echo : Function.Periodic (Sample.actual B.τ.scene (r.u K)) (tx B.P 0) := by
  erw [← k.quiet (p := 0) (r := dryRep (r.u K)) dryRep_quiet]
  exact k.echo (h.sensor_proper a v) (h.sensor_echo a)

lemma actual_decho {z : ℂ} {d : Duo (Parade θ)} (b : B.ShowtimePair r.l z d) :
    Repeats z (tx B.P 0) univ (fun i => Sample.dactual B.τ.scene (r.u K) (r.du (d i) K)) := by
  have e (i) := k.dquiet (p := 0) (r := dryRep (r.u K)) (dr := dryRep (r.du (d i) K))
    dryRep_quiet dryRep_quiet
  erw [← funext e]
  intro x _
  refine k.decho (dr := fun i => dryRep (r.du (d i) K)) (h.sensor_proper a v)
    (h.sensor_echo a) (fun i => ⟨?_, fun _ _ => contDiffAt_const, fun _ _ _ => contDiffAt_const⟩)
    (fun _ hx => (a.near_sensor h.scroll.lilt.fit hx).mono fun _ hy =>
      ⟨h.echo_du b a _ hy, .zero, fun _ => .zero⟩) _
  exact fun _ hx => (h.cd_du b (a.sensor_now h.scroll.lilt.fit hx) i).of_le (by decide)

end Showtime

/-! ## Nonstationarity at sensors -/

variable {B} {U : Set X}

lemma Roll.sensor_φ {r : Hy (X → Scroll θ)} {j : Beam} (h : B.Roll j.φ U r)
    (a : B.Axle) (s : B.Silver j)
    {p : Hy X} {x : Hy Sp} (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.τ.scene.setup.sensors))
    (m : Ev (x ∈ B.rays 10)) : 1 ≲ ‖grad (r p).w.φ x‖ := by
  have f := hx.mono (fun g => a.sensor_flat g)
  have d : AllJetAt B.ω.sub B.ω.a ((r p).w.φ - j.φ) x := by
    have k := jet_slice (h.phase.flat p hp x f)
    simp only [fee, fare_one, mul_one] at k
    refine (k.mono_budget B.ω.slim_le).congr ?_
    filter_upwards [h.proper, hp, hx] with _ k hp hx
    filter_upwards [a.closed.isOpen_compl.mem_nhds (a.sensor_off hx)] with y hy
    exact congrArg (fun v => _ - j.φ y) (a.Y_off (k _ hp).lilt.fit hy).symm
  have d' : AllJetAt B.ω.sub B.ω.a (grad ((r p).w.φ - j.φ)) x :=
    AllJetAt.pi fun i => d.pd i
  have e : Ev (grad (r p).w.φ x - grad j.φ x = grad ((r p).w.φ - j.φ) x) := by
    filter_upwards [h.proper, hp, hx, (s.phase.1 x f 1).cd] with _ k hp hx cd
    have g := (k _ hp).flash.φ _ (a.sensor_now (k _ hp).lilt.fit hx)
    exact funext fun _ => (pd_sub (g.differentiableAt (by decide))
      (cd.differentiableAt (by decide))).symm
  have l : Ev (‖grad j.φ x‖ ≤ ‖grad (r p).w.φ x - grad j.φ x‖ + ‖grad (r p).w.φ x‖) :=
    filter_all _ => sub_le_iff_le_add.mp ((norm_sub_norm_le ..).trans_eq (norm_sub_rev ..))
  ugrow [e.mono (fun e => congrArg norm e), d'.val, B.ω.a_sub, s.visible x (f.and m), l]

lemma Roll.sensor_nonstat {r : Hy (X → Scroll θ)} {j : Beam} (h : B.Roll j.φ U r)
    (a : B.Axle) (s : B.Silver j)
    {p : Hy X} {x : Hy Sp} (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.τ.scene.setup.sensors))
    {d : Hy (Scroll θ)} (w : Ev (B.Shine 2 (r p).l d.w)) :
    Ev (Sample.QuietAt d.rep x) ∨ 1 ≲ ‖grad (r p).rep.φ x‖ := by
  by_cases m : Ev (x ∈ B.rays 10)
  · exact .inr (h.sensor_φ a s hp hx m)
  left
  filter_upwards [h.proper, hp, hx, w, ev_not.mpr m] with _ g hp hx hw m
  have f := (g _ hp).lilt.fit
  have quiet := a.amp_off f hw (a.sensor_flat hx).1 m (by norm_num) (by norm_num)
  rwa [a.Y_off f (a.sensor_off hx)] at quiet

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma Hidden.sensor {l : Hy (X → Lilt θ)} {c : Hy (X → Plus)}
    (h : B.Hidden U l c) (a : B.Axle) (f : Ev (∀ p ∈ U, B.Fitted (l p))) :
    Ev (∀ p ∈ U, ∀ x ∈ B.τ.scene.setup.sensors, (c p).wing =ᶠ[𝓝 x] 0) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have g := h (Lens.flat x) (hx.mono fun hx => .inl ⟨_, a.sensor_flat hx, rfl⟩) .rfl
  filter_upwards [f, hp, hx, g] with _ f hp hx g
  filter_upwards [g, a.closed.isOpen_compl.mem_nhds (a.sensor_off hx)] with y e hy
  exact (congrArg _ (a.Y_off (f _ hp) hy).symm).trans (e _ hp)

/-! ## Restoring the sample -/

lemma Roll.toSpark {φ : Scalar} {r : Hy (X → Scroll θ)} (h : B.Roll φ U r)
    (s : B.Bright φ) : B.Spark U (fun p => (r p).l) (fun p => (r p).w) where
  flash := h.proper.mono fun g _ hp => (g _ hp).flash
  echo := h.proper.mono fun g _ hp => (g _ hp).wave_echo
  shine := h.shine (by norm_num)
  phase := h.hiΦ s
  amp := h.hiAmp

lemma RollPair.toSparkPair {z : Hy ℂ} {r : Hy (X → Scroll θ)} {d : Hy (X → Duo (Scroll θ))}
    (h : B.RollPair z U r d) :
    B.SparkPair z U (fun p => (r p).l) (fun p i => (d p i).l)
      (fun p => (r p).w) (fun p i => (d p i).w) where
  flash := h.proper.mono fun g _ hp => (g _ hp).flash
  echo := h.proper.mono fun g _ hp => (g _ hp).wave_echo
  shine := h.shine (by norm_num)
  phase := h.hiΦ
  amp := h.hiAmp

variable [Cusp.Engine] (B)
local notation "scene" => B.τ.scene
local notation "K" => B.ω.K

structure ShiftTest (j : Beam) (U : Set X) (r : Hy (X → Parade θ)) : Prop where
  axle : B.Axle
  ok : Sample.OK scene B.P
  silver : B.Silver j
  roll : B.Roll j.φ U (fun p => (r p).toScroll)
  med : B.Medium U (fun p => (r p).l)
  patch : B.Patch U r

structure ShiftTestPair (z : Hy ℂ) (U : Set X) (r : Hy (X → Parade θ))
    (d : Hy (X → Duo (Parade θ))) : Prop where
  twist : ‖z‖ ≐ 1
  roll : B.RollPair z U (fun p => (r p).toScroll) (fun p i => (d p i).toScroll)
  med : B.MediumPair z U (fun p => (r p).l) (fun p i => (d p i).l)
  patch : B.PatchPair z U r d

def current (r : Hy (X → Parade θ)) : Hy (X → EnvFn) :=
  fun p => Sample.actual scene ((r p).u K)

def virtual (r : Hy (X → Parade θ)) : Hy (X → EnvFn) :=
  fun p => env scene K⁻¹ (r p).rep

def currentD (r : Hy (X → Parade θ)) (d : Hy (X → Duo (Parade θ))) (act : Hy (Duo EnvFn)) :
    Hy (X → Duo EnvFn) :=
  fun p i => Sample.dactual scene ((r p).u K) ((r p).du (d p i) K) + act i

def virtualD (r : Hy (X → Parade θ)) (d : Hy (X → Duo (Parade θ))) (act : Hy (Duo EnvFn)) :
    Hy (X → Duo EnvFn) :=
  fun p i => denv scene K⁻¹ (r p).rep (d p i).rep + act i

namespace ShiftTest

variable {B} {j : Beam} {r : Hy (X → Parade θ)}
variable (h : B.ShiftTest j U r)
include h

lemma fit : Ev (∀ p ∈ U, B.Fitted (r p).l) :=
  h.med.proper.mono fun g _ hp => (g _ hp).fit

lemma shot : Sample.Shot scene B.ω U (fun p => (r p).rep) (fun p => (r p).u K) where
  toPack := by
    have s := h.roll.toSpark h.silver.phase
    have k : K⁻¹ ≺ 1 := by ugrow [B.ω.K_sub]
    exact h.axle.pack h.med s (h.axle.beat h.med s fun _ _ => k)
      fun _ _ => .const (by ugrow [k])
  rounds := h.roll.proper.mono fun g _ hp =>
    h.axle.sensor_rounds (g _ hp).lilt.fit (g _ hp).flash
  nonstat _ hp _ hx := h.roll.sensor_nonstat h.axle h.silver hp hx
    (((h.roll.shine (s := 2) (by norm_num)).and hp).mono fun g => g.1 _ g.2)
  eval := by
    filter_upwards [h.patch.hidden.sensor h.axle h.fit] with _ g p hp x hx
    exact ((g p hp x hx).mono fun _ he => (add_eq_left.mpr he))

lemma good : Ev (∀ p ∈ U, ∀ x ∈ (scene).setup.sensors, Reduced.Good ((r p).u K x)) := by
  obtain ⟨_, _, g, m⟩ := h.shot.good
  filter_upwards [m, h.shot.eval] with _ m e p hp x hx
  rw [(e p hp x hx).self_of_nhds]
  exact g _ (m p hp x hx _)

variable {z : Hy ℂ} {d : Hy (X → Duo (Parade θ))}
variable (k : B.ShiftTestPair z U r d)
include k

lemma dshot (i) : Sample.DShot scene B.P B.ω U (fun p => (r p).rep) .base 1 z
    (fun p => (d p i).rep) (fun p => (r p).du (d p i) K) where
  toDPack := h.axle.dpack h.med k.med k.roll.toSparkPair k.twist i
  rounds := (k.roll.proper.and h.fit).mono fun g _ hp =>
    h.axle.sensor_rounds (g.2 _ hp) ((g.1 _ hp).flash i)
  nonstat _ hp _ hx := h.roll.sensor_nonstat h.axle h.silver hp hx
    (((k.roll.shine (s := 2) (by norm_num)).and hp).mono fun g => g.1 _ g.2 i)
  eval := by
    filter_upwards [(k.patch.hidden i).sensor h.axle h.fit] with _ g p hp x hx
    filter_upwards [g p hp x hx] with y hy
    simp only [Pi.zero_apply] at hy
    rw [Parade.du, Pi.add_apply, hy, add_zero, Pi.add_apply, Wave.dfast, WJ.angle, inv_inv]
    rfl

omit k
variable [Sample.API] (disk : ∃ c, U = Metric.ball 0 c)
include disk

lemma wins : Sample.Wins scene B.P B.ω U (fun p => (r p).rep) (fun p => (r p).u K) := by
  obtain ⟨c, rfl⟩ := disk
  exact Sample.API.wins h.ok h.shot

lemma shift : B.Shift 1 U (B.virtual r) (B.current r) where
  locked := filter_all _ => fun _ hx =>
    (h.axle.bare h.ok.shrink hx).mono fun _ g _ _ => (g.env _).trans (g.profile _ _).symm
  tiny := by
    obtain ⟨η, sm, b⟩ := (h.wins disk).restore
    exact ⟨_, sm, fun p hp x => by
      simpa only [fee, fare_one, mul_one, current, virtual, Function.uncurry, Pi.sub_apply] using! b p hp x⟩

lemma air (press : B.Press U (fun p => (r p).toScroll) (B.virtual r)) :
    B.Bandcheck j.φ U r (B.virtual r) (B.current r) where
  roll := h.roll
  trim := h.patch.trim
  hidden := h.patch.hidden
  press := press
  shift := h.shift disk
  echo := by
    filter_upwards [h.patch.trim.showtime h.roll, h.good] with _ g v p hp
    exact (g p hp).actual_echo h.axle (v p hp) (Sample.API.exact h.ok)

include k

lemma pair_shift (act : Hy (Duo EnvFn)) (i) : B.Shift z U (fun p => B.virtualD r d act p i)
    (fun p => B.currentD r d act p i) where
  locked := filter_all _ => fun _ hx =>
    (h.axle.bare h.ok.shrink hx).mono fun _ g _ _ =>
      congrArg (· + _) ((g.denv _ _).trans (g.dprofile _ _ _).symm)
  tiny := by
    obtain ⟨η, sm, b⟩ := (h.wins disk).drestore (h.dshot k i) (Budget.base_le _)
      (filter_all _ => one_pos)
    refine ⟨_, sm, fun p hp x => (b p hp x).congr ?_⟩
    simp only [currentD, virtualD, Pi.sub_apply]
    exact filter_all _ => Eventually.of_forall fun _ => add_sub_add_right_eq_sub ..

lemma pair_air {act : Hy (Duo EnvFn)} {q : Hy (Duo TenField)}
    (ha : OnAir B.P z act) (hq : OnAir B.P z q)
    (press : B.PressPair z U (fun p => (r p).toScroll) (fun p i => (d p i).toScroll)
      (B.virtual r) (B.virtualD r d act) (fun _ => q)) :
    B.BandcheckPair z U r d (B.virtual r) (B.virtualD r d act) (B.currentD r d act)
      (fun _ => q) where
  roll := k.roll
  trim := k.patch.trim
  hidden := k.patch.hidden
  press := press
  shift := h.pair_shift k disk act
  echo := by
    filter_upwards [h.patch.trim.showtime h.roll, k.patch.trim.showtime k.roll, h.good, ha.echo]
      with _ g g' v a p hp
    exact ((g p hp).actual_decho h.axle (v p hp) (Sample.API.exact h.ok) (g' p hp)).add a
  rhs := hq.one

end ShiftTest

/-! ## First order change -/

attribute [local irreducible] AllJetAt

namespace ShiftTest

variable {B} {j : Beam} {r : Hy (X → Parade θ)}
variable (h : B.ShiftTest j U r)
include h

lemma by_sensor (ho : IsOpen U) {a : Hy ℝ} {f g : Hy (X → TenField)}
    (hf : B.On .base a 1 U B.flat f)
    (he : Ev (∀ p ∈ U, ∀ x ∈ B.E, x ∉ B.chip → g p x = f p x)) :
    Sample.Near scene U .base (fun _ => a) g := by
  intro p hp x hx
  have k := hf p hp x (hx.mono fun m => h.axle.sensor_flat m)
  simp only [fee, fare_one, mul_one] at k
  refine k.congr ?_
  filter_upwards [hp, hx, he] with _ hp hx he
  filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hp),
    continuousAt_snd.eventually (h.axle.isOpen_E.mem_nhds (h.axle.sensor_flat hx).1),
    continuousAt_snd.eventually (h.axle.closed.isOpen_compl.mem_nhds (h.axle.sensor_off hx))]
    with y hp m n
  exact he _ hp _ m n

variable {l : Lilt θ} {page : Page} (zero : 0 ∈ U)
variable (o : B.Root page l) (e : Ev ((r 0).l = l))
include zero o e

lemma first {c : Hy (X → Lilt θ)} (ahead : B.Ahead U l (fun p => (r p).l) c)
    (ho : IsOpen U) :
    Sample.First scene B.ω U (fun p => (r p).rep)
      (fun _ => B.key.base) (fun p => (l.dfilm (c p)).g) := by
  have eqn (x : Sp) (hx : x ∈ B.E) : l.film.g x = B.key.base x := by
    change l.g (l.Y x) = _
    simp only [Lilt.Y, o.ξ, add_zero, id_eq]
    exact o.field hx
  refine ⟨h.by_sensor ho (h.med.lilt.g.flat.freeze (U' := U)
      (p := 0) (filter_all _ => zero)) ?_, h.by_sensor ho ahead.rate.g.flat
      (filter_all _ => fun _ _ _ _ _ => rfl), ?_⟩
  · filter_upwards [e] with _ e _ _ x hx _
    rw [e, eqn x hx]
  · obtain ⟨a, _, ha, v⟩ := ahead.diff
    refine ⟨_, ha, h.by_sensor ho v.g.flat ?_⟩
    filter_upwards [h.fit] with _ g p hp x hx n
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ (eqn x hx).symm) rfl
    exact congrArg _ (h.axle.Y_off (g _ hp) n).symm

variable [Sample.API]

lemma column {c : Hy (X → TenField)}
    (k : Sample.First scene B.ω U (fun p => (r p).rep) (fun _ => B.key.base) c) :
    Sample.Bounded U .base 1 (fun p => Sample.dactual scene B.key.base (c p)) := by
  have b : Sample.Pack scene U (fun _ => 0) (fun _ => dryRep B.key.base) :=
    { g := k.base
      φ := fun _ _ _ _ => AllJetAt.zero
      amp := fun _ _ _ _ _ => AllJetAt.zero
      wave := fun _ _ => .zero
      good := by
        obtain ⟨S, cpt, v, m⟩ := h.med.valid
        refine ⟨_, cpt, v, ?_⟩
        filter_upwards [h.fit, m, e] with _ f m e _ _ x hx _
        rw [zero_smul, add_zero]
        have g := m 0 zero x (h.axle.sensor_now (f _ zero) hx)
        rwa [e, o.field (h.axle.sensor_flat hx).1] at g }
  have d : Sample.DPack scene B.P U .base 1 1 (fun p => dryRep (c p)) :=
    { g := fun p hp x hx => by simp only [fare_one, one_mul]; exact k.column p hp x hx
      φ := fun _ _ _ _ => AllJetAt.zero
      amp := fun _ _ _ _ _ => AllJetAt.zero
      cost := by ugrow [] }
  intro p hp x
  have v := (Sample.API.super h.ok).denv b d p hp x
  simp only [fare_one, one_mul] at v
  refine v.congr (filter_all _ => Eventually.of_forall fun _ => ?_)
  exact (congrFun ((Sample.API.exact h.ok).dquiet Showtime.dryRep_quiet Showtime.dryRep_quiet) _).symm

lemma change (disk : ∃ d, U = Metric.ball 0 d) {c : Hy (X → Lilt θ)}
    (ahead : B.Ahead U l (fun p => (r p).l) c) :
    B.All .base B.ω.σ 1 U (fun p => B.current r p - B.key.param) := by
  have k := h.first zero o e ahead (by obtain ⟨_, rfl⟩ := disk; exact Metric.isOpen_ball)
  obtain ⟨δ, sm, g⟩ := (h.wins disk).first k
  have d := h.column zero o e k
  intro p hp x
  have v := (d p hp x).const_smul (c := B.ω.σ) .rfl
  simp only [Pi.one_apply, mul_one] at v
  simp only [fee, fare_one, mul_one]
  refine (((g p hp x).mono (by ugrow [sm])).add v).congr ?_
  have eqn : B.key.param = Sample.actual scene B.key.base := rfl
  simp only [eqn, current, Pi.sub_apply, Pi.smul_apply, sub_add_cancel]
  exact filter_all _ => EventuallyEq.rfl

end ShiftTest

end Board

/-! ## Primed to valid -/

namespace Finale

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount] [Process]
variable [Cusp.Engine] [Sample.API] [Finale]
variable {e : Cal.Env}

local notation "B" => board e

theorem restore (a : (B).Axle) (pos : 0 < (B).P) (ok : Sample.OK (B).τ.scene (B).P)
    {j : Beam} (s : (B).Silver j) (c : Process.Compliant e j.φ) (m : Process.Audio e)
    (q : Process.Ready e) (h : Primed e) (w : (B).Reread j.φ (disk e)) : Valid e := by
  have d : ∃ b, disk e = Metric.ball 0 b := ⟨_, rfl⟩
  have f : (B).ShiftTest j (disk e) (path e) := ⟨a, ok, s, c.roll, m.medium, h.patch⟩
  have g := w.path (f.air d q.press)
  have pairs {r : GlobalK.Request e} (n : Asked r) :=
    let hx := requested_point n
    let f : (B).ShiftTest j (disk e) (spot r) :=
      ⟨a, ok, s, c.roll.freeze hx, m.medium.freeze hx m.medium.ready.region, h.patch.freeze hx⟩
    let k : (B).ShiftTestPair r.twist (disk e) (spot r) (pair r) :=
      ⟨n.good.twist_bound, c.pair_roll n, m.pair_medium n, h.patchPair n⟩
    w.pair (f.air d (q.press.freeze hx)) (f.pair_air k d
      (n.good.actuator_onAir pos) (n.good.rhs_onAir pos) (q.pair_press n))
  obtain ⟨_, ahead, _⟩ := c.ahead
  exact ⟨h.path.quiet, f.patch.trim, f.patch.pages, g.1, g.2,
    f.change (zero_disk e) c.origin (c.start.mono fun t => t.slow) d ahead,
    fun n => (h.patchPair n).trim, fun n => (h.pair n).pin,
    fun n => (pairs n).1, fun n => (pairs n).2⟩

end Finale
end

/-!
# Two-channel playback of a reduced Press

This proves `Reread`. We work simultaneously on the signal and a
linearized signal (possibly silent); `ReadJob` normalizes the
inputs. Along each moving
lens (`ReadPlay`) we extend the two channels affinely in an
auxiliary real parameter s. We vary representative and
environment in *physical*, not attached, coordinates; coordinates
also move with s when reading the errors, and bounds throughout are
on followed jets (`TJetAt`).

1. Move the Press to the actual settings. In sectors there's
   nothing to do; elsewhere use smooth dependence of Del.
2. Substitute the fast phase. The spoiling term in the formula is
   negligible thanks to eikonal smallness on-ray and the absence of
   amplitudes off-ray.
3. Add the wing. Only on tiny scales, so even fast second derivatives
   are now small perturbations of the slow ones, and smooth calculus
   for resid applies.
-/

section
namespace Board

open Ultra Filter Set Wedge Next EAlg
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped Weyl.Fast

sb_fix_matrix

open WJ

attribute [local irreducible] AllJetAt

variable {θ : Turf} (B : Board θ)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "K" => B.ω.K
local notation "β" => B.ω.poly

/-! ## ReadJob data -/

structure ClearSignal (x : Sp) (r : Parade θ) : Prop where
  field : ContDiffAt ℝ ∞ r.l.g x
  phase : ContDiffAt ℝ ∞ r.w.φ x
  amp (t) : ContDiffAt ℝ ∞ r.w.amp (x, t)
  wing : ContDiffAt ℝ ∞ r.plus.wing x

structure ReadJob (U : Set P) (φ : Scalar) (z : Hy ℂ) (A : Hy ℝ)
    (r d : Hy (P → Parade θ)) (m dm n dn : Hy (P → EnvFn)) (q : Hy (P → TenField)) :
    Prop extends B.Bandcheck φ U r m n where
  axle : B.Axle
  cd : IsOpen U
  margin : 100 ≤ B.baseDrop
  light : B.Bright φ
  tiny : Floor B.ω A
  clearD : Ev (∀ p ∈ U, ∀ x ∈ B.now (r p).l, ClearSignal x (d p))
  shineD : Ev (∀ p ∈ U, B.Shine 2 (r p).l (d p).w)
  hiddenD : B.Hidden U (fun p => (r p).l) (fun p => (d p).plus)
  ξ : B.All .base 1 z U (fun p => (d p).l.ξ)
  under : B.All .base 1 z U (fun p => ((r p).l.dfilm (d p).l).under)
  field : B.SoftOn .base 1 z U B.baseDrop
    (fun p => ((r p).l.dfilm (d p).l).g) (fun p => ((r p).l.dfilm (d p).l).under)
  amp : B.SoundA .base 1 z U B.baseDrop
    (fun p => (r p).l.followA (d p).l (r p).w.amp (d p).w.amp)
  phase : B.Sound .base 1 z U 0 (fun p => (r p).l.follow (d p).l (r p).w.φ (d p).w.φ)
  wing : B.Sound β A 1 U B.baseDrop (fun p => (r p).plus.wing ∘ (r p).l.Y)
  wingD : B.Sound β A z U B.baseDrop
    (fun p => (r p).l.follow (d p).l (r p).plus.wing (d p).plus.wing)
  rhs : B.All .base 1 z U q
  envD : B.All .base 1 z U dm
  shiftD : B.Shift z U dm dn
  slip : B.All β A 1 U (n - m)
  slipD : B.All β A z U (dn - dm)
  ink : B.Pale 1 U A (fun p => (r p).ink K⁻¹ (m p))
  inkD : B.Pale z U A (fun p => (r p).dink (d p).toScroll K⁻¹ (m p) (dm p) (q p))

variable {U : Set P} {φ : Scalar} {z : Hy ℂ} {A : Hy ℝ}
  {r d : Hy (P → Parade θ)} {m dm n dn : Hy (P → EnvFn)} {q : Hy (P → TenField)}

lemma Shift.all {B : Board θ} (h : B.Shift z U m n) (g : B.All .base 1 z U m) :
    B.All .base 1 z U n := by
  obtain ⟨_, a, b⟩ := h.tiny
  intro p hp x
  exact (((b p hp x).mono (by ugrow [a])).add (g p hp x)).congr
    (filter_all _ => Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

structure ReadPlay (U : Set P) (φ : Scalar) (z : Hy ℂ) (A : Hy ℝ)
    (r d : Hy (P → Parade θ)) (m dm n dn : Hy (P → EnvFn)) (q : Hy (P → TenField))
    (p : Hy P) (ℓ : Hy Lens) : Prop extends B.ReadJob U φ z A r d m dm n dn q where
  mem : Ev (p ∈ U)
  uses : Ev (B.Uses ℓ)

namespace ReadPlay

/-! ## Physical-coordinate test paths -/

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (κ : ℝ) (r d : P → Parade θ)
variable (m dm : P → EnvFn) (q : P → TenField)

def scroll (s : ℝ) (y : P) := (r y).rep + s • (d y).rep

@[simp] lemma scroll_zero (y) : scroll r d 0 y = (r y).rep := by simp [scroll]

def plume (s : ℝ) (y : P) := (r y).plus.wing + s • (d y).plus.wing
def body (s : ℝ) (y : P) := (scroll r d s y).eval κ + plume r d s y

@[simp] lemma body_zero (y) : body κ r d 0 y = (r y).u κ := by
  simp only [body, plume, scroll_zero, zero_smul, add_zero]
  rfl

def strike (s : ℝ) (y : P) : Carrier :=
  del κ⁻¹ ((m+s • dm) y) (scroll r d s y) - (s • q y) ∘ Prod.fst
def gliss (s : ℝ) (y : P) := eik (scroll r d s y)
def heard (s : ℝ) (y : P) := ress ((m+s • dm) y) (body κ r d s y) - s • q y

variable {κ r d}
variable {y : P} {x : Sp}
variable (g : ClearSignal x (r y)) (f : ClearSignal x (d y))
include g f

/-- At fixed physical x can use constant-in-space settings. -/
lemma performs (t : ℝ) :
    Performs (x, t) (fun s _ => (m+s • dm) y x) (fun _ => dm y x)
      (fun s => scroll r d s y) (d y).rep where
  settings := Varies.affine contDiffAt_const contDiffAt_const
  field := .affine g.field f.field
  amp := .affine (g.amp _) (f.amp _)
  phase := .affine g.phase f.phase

lemma strike_delta (t : ℝ) (hg : Reduced.Good ((r y).rep.g x))
    (hv : Reduced.Good ((r y).rep.g x + κ⁻¹ • (r y).rep.amp (x, t))) :
    delta (fun s => strike κ r d m dm q s y) (x, t) =
      (dDel κ⁻¹ (m y) (dm y) (r y).rep (d y).rep - q y ∘ Prod.fst : Carrier) (x, t) := by
  have h := ((performs m dm g f t).del κ⁻¹ (by simpa) (by simpa)).here
  simp only [zero_smul, add_zero, scroll_zero] at h
  simp only [delta, strike, Pi.sub_apply, del, dDel, delArgs] at h ⊢
  exact (h.sub (hasDerivAt_id' 0 |>.smul_const (q y x) |>.congr_deriv (one_smul ..))).deriv

lemma gliss_delta (hg : Reduced.Good ((r y).rep.g x)) :
    delta (fun s => gliss r d s y) x = dEik (r y).rep (d y).rep x := by
  have h := ((performs 0 0 g f 0).eik (by simpa)).here
  simp only [scroll_zero] at h
  exact h.deriv

lemma heard_delta (hk : κ ≠ 0) (hg : Reduced.Good ((r y).u κ x)) :
    delta (fun s => heard κ r d m dm q s y) x =
      (dRess (m y) (dm y) ((r y).u κ) ((r y).du (d y) κ) - q y) x := by
  have b := performs m dm g f
  have e := Performs.eval (b _) hk
  simp only [scroll_zero] at e
  have u : Varies x (fun s => body κ r d s y) ((r y).du (d y) κ) :=
    e.add (.affine g.wing f.wing)
  have h := ((b 0).settings.ress u (by simpa)).here
  simp only [zero_smul, add_zero, body_zero] at h
  simp only [delta, heard, Pi.sub_apply, ress, dRess] at h ⊢
  exact (h.sub (hasDerivAt_id' 0 |>.smul_const (q y x) |>.congr_deriv (one_smul ..))).deriv

end

/-! ## Raw materials on the lens -/

variable {B} {p : Hy P} {ℓ : Hy Lens}
variable (h : B.ReadPlay U φ z A r d m dm n dn q p ℓ)
include h

local notation "w" => B.fee z ℓ.x
local notation "Yₛ" =>
  ℓ.ride (fun y => Scroll.l (Parade.toScroll (r y))) (fun y => Scroll.l (Parade.toScroll (d y)))
local notation "eye" => (Yₛ 0 p ℓ.dot)
local notation "line" => scroll r d
local notation "drop" => ℓ.r ^ B.baseDrop
local notation:max "WaveJet" b:arg a:arg f:arg => Warped b w a Yₛ f p ℓ.dot
local notation:max "WavePad" b:arg a:arg f:arg t:arg => Warped b w a (padY Yₛ) f p (ℓ.dot, t)

lemma mike : B.Mic .base U z (fun y => (r y).l) (fun y => (d y).l) p ℓ where
  axle := h.axle
  motion := ⟨h.cd, h.roll.proper.mono fun g _ hp => (g _ hp).lilt.fit,
    h.roll.lilt.ξ, h.roll.lilt.ζ⟩
  mem := h.mem
  uses := h.uses
  ξ := by simpa only [one_mul] using! h.ξ p h.mem ℓ.x

lemma jack : B.Mic β U z (fun y => (r y).l) (fun y => (d y).l) p ℓ where
  axle := h.axle
  motion := ⟨h.cd, h.mike.motion.fit,
    fun _ a x => (h.mike.motion.ξ _ a x).mono_budget (Budget.base_le _),
    fun _ a x => (h.mike.motion.ζ _ a x).mono_budget (Budget.base_le _)⟩
  mem := h.mem
  uses := h.uses
  ξ := h.mike.ξ.mono_budget (Budget.base_le _)

lemma pos : Ev (0 < ℓ.r) := h.uses.mono fun t => h.axle.r_pos t
lemma small : ℓ.r ≲ 1 := h.axle.r_bound h.uses
lemma gain : drop ≲ ℓ.r ^ 3 := by
  simpa only [Real.rpow_ofNat]
    using h.mike.pow_le (show (3:ℝ) ≤ B.baseDrop from le_trans (by norm_num) h.margin)

variable [FiniteDimensional ℝ P]

lemma back :
    Ev (Tendsto (fun v : ℝ × P × Sp => (v.1, v.2.1, (r v.2.1).l.Z (Yₛ v.1 v.2.1 v.2.2)))
      (𝓝 (0, p, ℓ.dot)) (𝓝 (0, p, ℓ.x))) := by
  filter_upwards [h.mike.to_cam, all_cd (h.mike.motion.jet_ζ h.mem eye) 1,
    h.mem, h.mike.motion.fit] with _ t g hp fit
  have z : ContinuousAt (fun v : ℝ × P × Sp => (v.1, v.2.1, (r v.2.1).l.Z v.2.2)) (0, p, eye) :=
    continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
      (continuousAt_snd.snd.add
        (g.continuousAt.comp (x := ((0:ℝ), p, eye)) (f := Prod.snd) continuousAt_snd)))
  have v := z.tendsto.comp t
  simp only [Lens.ride_zero, (fit _ hp).left _] at v
  exact v

lemma reach : Ev (∀ᶠ v : ℝ × P × Sp in 𝓝 (0, p, ℓ.dot),
    v.2.1 ∈ U ∧ Yₛ v.1 v.2.1 v.2.2 ∈ B.now (r v.2.1).l) := by
  filter_upwards [h.back, h.mem, h.mike.inside, h.mike.motion.fit] with _ t hp mx fit
  filter_upwards [t.eventually (continuousAt_snd.snd.eventually (h.axle.isOpen_E.mem_nhds mx)),
    continuousAt_snd.fst.eventually (h.cd.mem_nhds hp)] with v mx hp
  exact ⟨hp, _, mx, (fit _ hp).right _⟩

lemma jG : WaveJet .base 1 (fun s y => j2 (line s y).g) :=
  h.mike.j2_soft h.roll.lilt.under h.under h.roll.lilt.g h.field
    (h.roll.proper.mono fun g _ hp _ mx =>
      ⟨((g _ hp).lilt.lit.g _ mx).differentiableAt (by decide),
        (g _ hp).lilt.lit.under.differentiable (by decide) _⟩)
    (le_trans (by norm_num) h.margin)

lemma waveG : WaveJet .base 1 (fun s y => (line s y).g) := h.jG.fst.fst

lemma waveφ : WaveJet .base 1 (fun s y => (line s y).φ) :=
  (h.mike.sound (h.roll.hiΦ h.light) h.phase).mono
    (by simp only [Real.rpow_zero, one_mul]; exact .rfl)

lemma waveAmp (t : Hy ℝ) : WavePad .base drop (fun s y => (line s y).amp) t :=
  (h.mike.soundA h.roll.hiAmp h.amp t).mono (by ugrow [])

lemma ampOne (t : Hy ℝ) : WavePad .base 1 (fun s y => (line s y).amp) t :=
  (h.waveAmp t).mono (by ugrow [h.gain, h.small])

lemma feathers : WaveJet β (A * drop) (plume r d) :=
  h.jack.sound h.wing h.wingD

lemma forcing : WaveJet .base 1 (fun s => s • q) := by
  have e : B.All .base 1 1 U (0 : Hy (P → TenField)) :=
    fun _ _ _ => AllJetAt.zero
  simpa only [zero_add] using! h.mike.all e h.rhs

lemma gGood {v} (k : Near (𝓝 v) ((line 0 p).g eye)) : Reduced.Good v := by
  obtain ⟨S, cpt, good, all⟩ := h.roll.valid
  refine good _ (k.closed cpt.isClosed ?_)
  filter_upwards [h.reach, all] with _ t all
  rw [scroll_zero]
  exact all _ t.self_of_nhds.1 _ t.self_of_nhds.2

lemma sneaks (t : Hy ℝ) : Near (𝓝 0) (K⁻¹ • (line 0 p).amp (eye, t)) := by
  obtain ⟨_, g⟩ := (h.ampOne t).exists_near
  have k : Near (𝓝 0) (K⁻¹) := near_zero_iff.mpr (by ugrow [B.ω.K_sub])
  simpa only [zero_smul] using! k.smul g

lemma good_here : Ev (
    Reduced.Good ((r p).rep.g eye) ∧
    (∀ t, Reduced.Good ((r p).rep.g eye + K⁻¹ • (r p).rep.amp (eye, t))) ∧
    Reduced.Good ((r p).u K eye)) := by
  obtain ⟨v, g⟩ := h.waveG.exists_near
  have j := Reduced.isOpen_good.mem_nhds (h.gGood g)
  have k t := g.add (h.sneaks t)
  simp only [scroll_zero, add_zero] at g k
  refine (g.mem j).and ((ev_forall.mpr fun t => (k t).mem j).and ?_)
  have b := h.feathers.near_zero (by ugrow [h.gain, h.small, h.tiny.tiny])
  simp only [plume, zero_smul, add_zero] at b
  have u := (k (WJ.angle (r p).rep.φ K⁻¹ eye).2).add b
  rw [add_zero] at u
  exact u.mem j

lemma well : Ev (∀ y ∈ U, ∀ x ∈ B.now (r y).l,
    ClearSignal x (r y) ∧ ClearSignal x (d y) ∧
    Reduced.Good ((r y).rep.g x) ∧
    (∀ t, Reduced.Good ((r y).rep.g x + K⁻¹ • (r y).rep.amp (x, t))) ∧
    Reduced.Good ((r y).u K x)) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => ?_
  have ex : Ev (∃ g, B.Uses g ∧ (r y).l.Y g.x = x) := by
    filter_upwards [hx] with _ mx
    obtain ⟨v, mv, e⟩ := mx
    obtain ⟨g, mg, rfl⟩ := exists_uses mv
    exact ⟨_, mg, e⟩
  obtain ⟨g, mg⟩ := ev_exists.mp ex
  have k := ReadPlay.good_here ⟨h.toReadJob, hy, (ev_and.mp mg).1⟩
  filter_upwards [h.roll.proper, h.trim.gleam, h.clearD, mg, k, hy, hx]
    with _ p e f a k hy hx
  have u := p _ hy
  refine ⟨⟨u.lilt.lit.g _ hx, u.flash.φ _ hx, u.flash.amp _ hx, (e _ hy).wing _ hx⟩,
    f _ hy _ hx, ?_⟩
  rw [← a.2]
  rw [Lens.ride_zero] at k
  exact k

/-! ## Reading physical tests on a lens -/

lemma close : Ev (∀ᶠ v : P × Sp in 𝓝 (p, ℓ.dot),
    v.1 ∈ U ∧ Yₛ 0 v.1 v.2 ∈ B.now (r v.1).l) := by
  filter_upwards [h.reach] with _ j
  exact (continuousAt_const.prodMk continuousAt_id).eventually j

lemma gliss_hold (ray : Ev (ℓ.x ∈ B.rays 9)) : WaveJet β (A * ℓ.r⁻¹) (gliss r d) := by
  have e : WaveJet .base (1 * ℓ.r⁻¹) (fun s y => eikArgs (line s y)) :=
    (h.waveG.mono (by ugrow [h.small, h.pos])).prodMk (h.mike.warp.grad h.waveφ)
  refine h.jack.warp.follow_iff.mpr ⟨fun k => ?_, ?_, ?_⟩
  · filter_upwards [h.mike.warp.cd e k, h.good_here] with _ c g
    refine ContDiffAt.comp _ ((GlobalK.eik_cd ?_).of_le ?_) c
    · dsimp only
      rw [scroll_zero]
      exact g.1
    · exact WithTop.coe_le_coe.mpr le_top
  · have f := h.ink.eik.uses h.mem h.uses ray
    simp only [gliss, scroll_zero, Lens.ride_zero]
    simpa only [fee, fare_one, one_mul, Real.rpow_neg_one] using! f
  · have f := h.inkD.eik.uses h.mem h.uses ray
    simp only [Real.rpow_neg_one] at f
    refine (f.mono (by ugrow [])).congr ?_
    filter_upwards [h.close, h.well] with _ c g
    filter_upwards [c] with v k
    obtain ⟨x, y, z, _⟩ := g _ k.1 _ k.2
    rw [along, gliss_delta x y z, Lens.ride_delta, Lens.ride_zero, gliss, scroll_zero]
    rfl

lemma args {v} (hv : WaveJet .base 1 v) (t : Hy ℝ) :
    WavePad .base (1 * ℓ.r⁻¹ ^ 2)
      (fun s y => delArgs K⁻¹ (v s y) (line s y)) t := by
  have k : 1 ≲[Budget.base] 1 * ℓ.r⁻¹ ^ 2 := by ugrow [h.small, h.pos]
  exact TJetAt.prodMk (.prodMk (.const (by ugrow [B.ω.K_sub, k]))
    (((Warp.lift hv t).mono k).prodMk ((Warp.lift h.jG t).mono k)))
    ((Warp.lift (h.mike.warp.jCov h.waveφ) t).prodMk (h.mike.warp.jFast (h.ampOne t)))

omit h [FiniteDimensional ℝ P] in
private lemma view_congr {b : Budget} {a : Hy ℝ} {f g : Hy (P × Pad → Ten ℝ)}
    {u : Hy (P × Pad)} (e : Ev (f =ᶠ[𝓝 u] g)) :
    AllJetAt b a f u ↔ AllJetAt b a g u :=
  ⟨fun hf => hf.congr (e.mono fun i => i.symm), fun hg => hg.congr e⟩

section

variable {v dv : Hy (P → EnvFn)}
lemma strike_iff (hv : WaveJet .base 1 (fun s => v + s • dv)) (t : Hy ℝ) :
    WavePad β A (strike K r d v dv q) t ↔
    AllJetAt β A (fun u => ((r u.1).ink K⁻¹ (v u.1)).1 (ℓ.cam u.2.1, u.2.2)) (p, ℓ.dot, t) ∧
    AllJetAt β (w*A) (fun u => ((r u.1).dink (d u.1).toScroll K⁻¹ (v u.1)
      (dv u.1) (q u.1)).1 (ℓ.cam u.2.1, u.2.2)) (p, ℓ.dot, t) := by
  rw [(h.jack.warp.pad t).follow_iff]
  refine (and_iff_right ?_).trans (and_congr ?_ ?_)
  · intro k
    filter_upwards [(h.mike.warp.pad t).cd (h.args hv t) k,
      (h.mike.warp.pad t).cd (Warp.lift h.forcing t) k, h.good_here] with _ g f j
    refine (ContDiffAt.comp (g := Reduced.qform.Del) _ ?_ g).sub f
    refine (Reduced.qform.cd_Del _ _ _ _ (Reduced.qform_smooth ?_)
      (Reduced.qform_smooth ?_)).of_le (WithTop.coe_le_coe.mpr le_top)
    · simpa only [scroll_zero] using! j.1
    · simpa only [scroll_zero] using! j.2.1 t
  · simp only [strike, zero_smul, add_zero, scroll_zero, Lens.rideA_zero]
    simp only [Pi.sub_apply, Function.comp_apply, Pi.zero_apply, sub_zero]
    rfl
  · refine view_congr ?_
    filter_upwards [h.well, h.close] with _ g c
    filter_upwards [((continuousAt_fst.prodMk continuousAt_snd.fst).eventually c)] with u hu
    obtain ⟨x, y, g, j, _⟩ := g _ hu.1 _ hu.2
    rw [along]
    erw [strike_delta v dv q x y u.2.2 g (j u.2.2)]
    rw [Lens.rideA_delta, Lens.rideA_zero, strike, scroll_zero,
      zero_smul, add_zero, zero_smul, Lens.ride_zero,
      show (0 : TenField) ∘ Prod.fst = (0 : Carrier) from rfl, sub_zero]
    rfl

end

/-! ## Shift of settings -/

lemma warpM : WaveJet .base 1 (fun s => m + s • dm) :=
  h.mike.all h.press.setting h.envD

lemma warpN : WaveJet .base 1 (fun s => n + s • dn) :=
  h.mike.all (h.shift.all h.press.setting) (h.shiftD.all h.envD)

lemma source (t : Hy ℝ) : WavePad β A (strike K r d m dm q) t := by
  refine (h.strike_iff h.warpM t).mpr ⟨?_, ?_⟩
  · simpa only [fee, fare_one, Real.rpow_zero, one_mul, mul_one] using!
      h.ink.del.uses h.mem h.uses t
  · exact (h.inkD.del.uses h.mem h.uses t).mono (by simp only [Real.rpow_zero]; ugrow [])

local notation "param" v:arg dv:arg =>
  (fun s y => delArgs K⁻¹ ((v + s • dv) y) (line s y))

lemma args_shift (t : Hy ℝ) :
    WavePad β A (fun s y x => (param n dn) s y x - (param m dm) s y x) t := by
  have v := h.jack.all h.slip h.slipD
  have e : WaveJet β A (fun s => (n + s • dn) - (m + s • dm)) := by
    simpa only [smul_sub, sub_add_sub_comm] using v
  refine TJetAt.prodMk (TJetAt.prodMk ?_ ((Warp.lift e t).prodMk ?_)) ?_
  all_goals simp only [delArgs, sub_self]; exact TJetAt.zero

section

omit [FiniteDimensional ℝ P]
variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma step (f : E → F) {x : Hy X} {u v : Hy (ℝ → X → E)} {e : E}
    (hu : TJetAt β w 1 u x)
    (hd : TJetAt β w A (fun s y => v s y - u s y) x)
    (en : Near (𝓝 e) (u 0 x)) (g : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ f z) :
    TJetAt β w A (fun s y => f (v s y) - f (u s y)) x := by
  have hn := (hd.near_zero h.tiny.tiny).add en
  simp only [sub_add_cancel, zero_add] at hn
  refine TJetAt.smooth_sub ?_ hu hd hn en g
  simpa only [sub_add_cancel] using (hd.mono (by ugrow [h.tiny.tiny])).add hu

end

set_option synthInstance.maxSize 256 in
lemma strike_flat (t : Hy ℝ) (hr : Ev (ℓ.r = 1)) :
    WavePad β A (strike K r d n dn q) t := by
  have j := (h.args h.warpM t).mono (b := 1) (by ugrow [hr])
  have : ProperSpace (QForm.Args Reduced.Param SymIx) := FiniteDimensional.proper_real _
  obtain ⟨x, e⟩ := j.exists_near
  have g := h.gGood e.fst.snd.snd.fst.fst
  have k : Near (𝓝 0) (K⁻¹) := near_zero_iff.mpr (by ugrow [B.ω.K_sub])
  have eqn := e.fst.fst.unique k
  have cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Reduced.qform.Del y := by
    have f := continuousAt_id (x := x)
    have v := f.fst.snd.snd.fst.fst
    filter_upwards [v.eventually (Reduced.isOpen_good.mem_nhds g),
      (v.add (f.fst.fst.smul f.snd.snd.fst.fst.fst)).eventually
        (Reduced.isOpen_good.mem_nhds (by
          change Reduced.Good (x.1.2.2.1.1 + x.1.1 • x.2.2.1.1.1)
          simpa only [eqn, zero_smul, add_zero]))]
      with y g j
    exact Reduced.qform.cd_Del _ _ _ _ (Reduced.qform_smooth g) (Reduced.qform_smooth j)
  have c := h.step Reduced.qform.Del (j.mono_budget (Budget.base_le _)) (h.args_shift t) e cd
  refine (c.add (h.source t)).congr (filter_all _ => Eventually.of_forall fun _ => ?_)
  exact (sub_add_sub_cancel ..).symm

lemma strike_actual (t : Hy ℝ) : WavePad β A (strike K r d n dn q) t := by
  rcases split_uses h.uses with ⟨_, _, e⟩ | ⟨_, k, e⟩
  · exact h.strike_flat t (e.mono fun e => by rw [e]; rfl)
  have c : Ev (eye ∈ B.chip) := by
    filter_upwards [k, e, h.mem, h.mike.motion.fit] with _ k e hp fit
    apply h.axle.sector_chip_now (fit _ hp)
    rw [Lens.ride_zero]
    refine ⟨_, ?_, rfl⟩
    change ℓ.x ∈ _
    rw [e, focus_x]
    exact ⟨_, k.1, rfl⟩
  refine (h.source t).congr ?_
  filter_upwards [c, h.shift.locked, h.shiftD.locked, h.mike.to_cam, h.reach] with
    _ c g j tend reach
  have pr : Tendsto (fun v : ℝ × P × Pad => (v.1, v.2.1, v.2.2.1))
      (𝓝 (0, p, ℓ.dot, t)) (𝓝 (0, p, ℓ.dot)) :=
    continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk continuousAt_snd.snd.fst)
  have tv := (continuousAt_snd.snd.tendsto.comp tend).comp pr
  filter_upwards [tv.eventually (g _ c), tv.eventually (j _ c), pr.eventually reach] with v e f a
  simp only [Function.uncurry, strike, del, delArgs, Pi.add_apply, Pi.smul_apply, padY,
    Prod.map, Pi.sub_apply]
  simp only [Function.comp_apply] at e f
  rw [e _ a.1, f _ a.1]

/-! ## Substitution of fast phase -/

local notation "bend" => (fun s y => WJ.angle (Rep.φ (line s y)) K⁻¹)

omit h [FiniteDimensional ℝ P] in
lemma del_actual [Reduced.ReducedAPI] {x : Sp} {v : Rep} {k : ℝ} {e : EnvFn} (hk : k ≠ 0)
    (hg : ContDiffAt ℝ ∞ v.g x)
    (hp : ContDiffAt ℝ ∞ v.φ x)
    (ha : ContDiffAt ℝ ∞ v.amp (WJ.angle v.φ k⁻¹ x)) :
    del k⁻¹ e v (WJ.angle v.φ k⁻¹ x) =
      ress e (v.eval k) x + (k * eik v x) • dTheta (dTheta v.amp) (WJ.angle v.φ k⁻¹ x) := by
  have j := Reduced.qform.del_eval 1 (inv_ne_zero hk) (e x)
    (hg.of_le (by decide)) (hp.of_le (by decide)) (ha.of_le (by decide))
  rw [Reduced.qform_one, inv_inv] at j
  exact j

lemma bend_comp {a : Hy ℝ} {f : Hy (ℝ → P → Carrier)}
    (g : ∀ t : Hy ℝ, WavePad β a f t) :
    WaveJet β a (fun s y => f s y ∘ bend s y) := by
  let u : Hy (ℝ → P × Sp → ℝ) := fun s y =>
    K⁻¹⁻¹ * (line s y.1).φ (Yₛ s y.1 y.2)
  have k : TJetAt β w 1 (fun _ _ => K⁻¹⁻¹) (p, ℓ.dot) :=
    .const (by ugrow [B.ω.K_poly])
  have b : TJetAt β w 1 u (p, ℓ.dot) :=
    (k.mul (h.waveφ.mono_budget (Budget.base_le _))).mono (by ugrow [])
  have c : TJetAt β w 1 (fun s y =>
      (y.1, y.2, u s y) - (p, ℓ.dot, u 0 (p, ℓ.dot))) (p, ℓ.dot) :=
    TJetAt.prodMk (Ride.centered_clm (x := (p, ℓ.dot)) (ContinuousLinearMap.fst ℝ P Sp)) (.prodMk
      (Ride.centered_clm (x := (p, ℓ.dot)) (ContinuousLinearMap.snd ℝ P Sp))
      (b.sub (.const b.base.val)))
  have a' := TJetAt.comp_centered (x := (p, ℓ.dot)) (f := fun s y => (y.1, y.2, u s y))
    (g := fun s y => f s y.1 (padY Yₛ s y.1 y.2)) (g _) c
  exact a'

lemma bendθ :
    WaveJet β drop (fun s y => dTheta (dTheta (line s y).amp) ∘ bend s y) :=
  h.bend_comp (f := fun s y => dTheta (dTheta (line s y).amp)) fun t =>
    (h.mike.warp.dTheta (h.mike.warp.dTheta (h.waveAmp t))).mono_budget (Budget.base_le _)

lemma bendθ_off (off : Ev (ℓ.x ∉ B.rays 9)) :
    Ev (∀ᶠ v : ℝ × P × Sp in 𝓝 (0, p, ℓ.dot),
      dTheta (dTheta (line v.1 v.2.1).amp)
        (bend v.1 v.2.1 (Yₛ v.1 v.2.1 v.2.2)) = 0) := by
  filter_upwards [off, h.back, h.mike.inside, h.reach, h.mike.motion.fit,
    h.roll.shine (s := 2) (by norm_num), h.shineD] with _ n j m t fit a b
  have g := h.axle.off_rays (c := 5) m n (by norm_num) (by norm_num)
  filter_upwards [t, j.eventually (continuousAt_snd.snd.eventually g)] with v k o
  have s := h.axle.amp_off (fit _ k.1) (a _ k.1) o.1 o.2 (by norm_num) (by norm_num)
  have u := h.axle.amp_off (fit _ k.1) (b _ k.1) o.1 o.2 (by norm_num) (by norm_num)
  rw [(fit _ k.1).right] at s u
  have e : (line v.1 v.2.1).amp =ᶠ[𝓝 (bend v.1 v.2.1 (Yₛ v.1 v.2.1 v.2.2))] 0 := by
    filter_upwards [continuousAt_fst.eventually s, continuousAt_fst.eventually u] with y g f
    change (r v.2.1).w.amp (y.1, y.2) + v.1 • (d v.2.1).w.amp (y.1, y.2) = 0
    rw [g, f, smul_zero, add_zero]
  rw [(dTheta_congr (dTheta_congr e)).eq_of_nhds]
  have zero : dTheta (0 : Carrier) = 0 := by ext; simp [dTheta]
  rw [zero, zero]
  rfl

lemma spoiled :
    WaveJet β A (fun s y x =>
      (K * gliss r d s y x) • (dTheta (dTheta (line s y).amp) (bend s y x))) := by
  by_cases e : Ev (ℓ.x ∈ B.rays 9)
  · have g : WaveJet β 1 (fun _ _ _ => K) := TJetAt.const (by ugrow [B.ω.K_poly])
    exact ((g.mul (h.gliss_hold e)).smul h.bendθ).mono (by ugrow [h.gain, h.pos, h.small])
  refine TJetAt.zero.congr ?_
  filter_upwards [h.bendθ_off (ev_not.mpr e)] with _ t
  filter_upwards [t] with v k
  simp only [Function.uncurry, k, smul_zero]

local notation "core" => (fun s y => Rep.eval (line s y) K)
local notation "envₛ" => (fun s => n + s • dn)

lemma unwound [Reduced.ReducedAPI] : WaveJet β A
    (fun s y => ress (envₛ s y) (core s y) - s • q y) := by
  refine ((h.bend_comp (h.strike_actual)).sub h.spoiled).congr ?_
  have ne : Ev (K ≠ 0) := B.ω.K_poly.2.nz (.of_forall one_ne_zero)
  filter_upwards [ne, h.reach, h.well] with _ ne t g
  filter_upwards [t] with v j
  obtain ⟨x, y, _⟩ := g _ j.1 _ j.2
  simp only [Function.uncurry, Function.comp_apply, strike, gliss, Pi.sub_apply]
  rw [del_actual (v := line v.1 v.2.1) ne (x.field.add (y.field.const_smul v.1))
    (x.phase.add (y.phase.const_smul v.1)) ((x.amp _).add ((y.amp _).const_smul v.1))]
  rw [sub_right_comm, add_sub_cancel_right]
  rfl

/-! ## Adding the wing -/

lemma jetplus {u v : Hy (ℝ → P → TenField)} {a : Hy ℝ}
    (g : WaveJet β 1 u) (j : WaveJet β a v) :
    WaveJet β (a * ℓ.r⁻¹ ^ 2)
      (fun s y x => j2 (u s y + v s y) x - j2 (u s y) x) := by
  refine (h.jack.warp.j2 j).congr ?_
  filter_upwards [h.jack.warp_cd2 g, h.jack.warp_cd2 j] with _ c e
  filter_upwards [c, e] with v c e
  exact sub_eq_iff_eq_add'.mpr (reads_j2.add c e)

lemma jet_fast :
    WaveJet β ℓ.r (fun s y x => j2 (core s y) x - j2 (line s y).g x) := by
  have j : WaveJet β drop (fun s y => (line s y).amp ∘ bend s y) :=
    h.bend_comp fun t => (h.waveAmp t).mono_budget (Budget.base_le _)
  have k : WaveJet β 1 (fun _ _ _ => K⁻¹) := TJetAt.const (by ugrow [B.ω.K_poly])
  exact (h.jetplus (u := fun s y => (line s y).g) (v := fun s y => K⁻¹ •
    ((line s y).amp ∘ bend s y)) (h.waveG.mono_budget (Budget.base_le _))
    (k.smul j)).mono (by ugrow [h.gain])

lemma jCore : WaveJet β 1 (fun s y => j2 (core s y)) := by
  simpa only [sub_add_cancel] using! (h.jet_fast.mono (b := 1)
    (by ugrow [h.small])).add (h.jG.mono_budget (Budget.base_le _))

lemma jet_wing :
    WaveJet β A (fun s y x => j2 (body K r d s y) x - j2 (core s y) x) :=
  (h.jetplus (u := core) h.jCore.fst.fst h.feathers).mono (by ugrow [h.gain, h.small])

lemma tiny_lens (sm : ℓ.r ≺[β] 1) :
    WaveJet β A (fun s y => ress (envₛ s y) (body K r d s y) - ress (envₛ s y) (core s y)) := by
  obtain ⟨x, e⟩ := h.jG.exists_near
  have c := (h.jet_fast.near_zero sm).add e
  simp only [sub_add_cancel, zero_add] at c
  have g := h.gGood e.fst.fst
  obtain ⟨y, t⟩ := h.warpN.exists_near
  let send (f : Hy (ℝ → P → TenField)) : Hy (ℝ → P × Sp → Reduced.Param × Jet2 (Ten ℝ)) :=
    fun s v => (envₛ s v.1 (Yₛ s v.1 v.2), j2 (f s v.1) (Yₛ s v.1 v.2))
  refine h.step Reduced.form.resid (v := send (body K r d)) (u := send core)
    (((h.warpN).mono_budget (Budget.base_le _)).prodMk h.jCore)
    (.prodMk ?_ h.jet_wing) (t.prodMk c) ?_
  · simp only [send, sub_self]
    exact TJetAt.zero
  · filter_upwards [continuousAt_snd.fst.fst.eventually (Reduced.isOpen_good.mem_nhds g)] with b v
    exact Reduced.form_resid_cd contDiffAt_id v

lemma big_lens (big : 1 ≲[β] ℓ.r) :
    Ev (∀ᶠ v : ℝ × P × Sp in 𝓝 (0, p, ℓ.dot),
      j2 (body K r d v.1 v.2.1) (Yₛ v.1 v.2.1 v.2.2) =
        j2 (core v.1 v.2.1) (Yₛ v.1 v.2.1 v.2.2)) := by
  filter_upwards [h.hidden ℓ h.uses big, h.hiddenD ℓ h.uses big,
    h.back, h.reach, h.mike.motion.fit] with _ a b t s fit
  filter_upwards [s, t.eventually (continuousAt_snd.snd.eventually
    (a.and b).eventually_nhds)] with v k g
  refine j2_congr ?_
  have f := fit _ k.1
  filter_upwards [f.Z_cd.continuous.continuousAt.eventually g] with x e
  have j := e.1 _ k.1
  have i := e.2 _ k.1
  rw [f.right] at j i
  simp only [body, plume, Pi.add_apply, Pi.smul_apply, j, i, smul_zero, add_zero]

variable [Reduced.ReducedAPI]

lemma sounded : WaveJet β A (heard K r d n dn q) := by
  by_cases big : 1 ≲[β] ℓ.r
  · refine h.unwound.congr ?_
    filter_upwards [h.big_lens big] with _ t
    filter_upwards [t] with v k
    simp only [Function.uncurry, heard, Pi.sub_apply, ress, k]
  · exact ((h.tiny_lens (by ugrow [big])).add h.unwound).congr
      (filter_all _ => Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)

lemma errors :
    AllJetAt β A
      (fun v => (r v.1).error K (n v.1) (ℓ.cam v.2)) (p, ℓ.dot) ∧
    AllJetAt β (w * A)
      (fun v => (r v.1).derror (d v.1) K (n v.1) (dn v.1) (q v.1) (ℓ.cam v.2)) (p, ℓ.dot) := by
  constructor
  · simpa only [heard, zero_smul, add_zero, sub_zero, body_zero, Lens.ride_zero] using!
      h.sounded.base
  · refine (h.jack.warp.ride_follow h.sounded).congr ?_
    have ne : Ev (K ≠ 0) := B.ω.K_poly.2.nz (.of_forall one_ne_zero)
    filter_upwards [h.close, h.well, ne] with _ c g ne
    filter_upwards [c] with v j
    obtain ⟨x, y, _, _, b⟩ := g _ j.1 _ j.2
    rw [Lens.ride_zero] at x y b
    rw [Lilt.follow, along, heard_delta n dn q x y ne b, heard, zero_smul, add_zero,
      body_zero, zero_smul, sub_zero]
    rfl

end ReadPlay

/-! ## ReadJob outputs -/

variable {B}

lemma Pale.pass [FiniteDimensional ℝ P] {f g : Hy (P → Defect)}
    (h : B.Pale z U A f) (a : B.Axle) (u : IsOpen U)
    (sector : Ev (∀ p ∈ U, ∀ x ∈ B.sector, ∀ t, (g p).1 (x, t) = (f p).1 (x, t)))
    (del : B.SoundA β A z U 0 (fun p => (g p).1))
    (eik : B.RaySound β A z U 9 (-1) (fun p => (g p).2)) :
    B.Pale z U A g := by
  refine ⟨del, eik, (del.turn a).flat, fun p hp x hx t => (h.angle.band p hp x hx t).congr ?_⟩
  filter_upwards [sector, hp, hx] with _ e hp hx
  have j : ∀ᶠ v : P × Pad in 𝓝 (p, 0, t), (B.camA x v.2).1 ∈ B.sector := by
    have c : ContinuousAt (B.cam x) 0 := (a.cam_cd (uses_focus hx)).continuous.continuousAt
    have v : ContinuousAt (fun v : P × Pad => v.2.1) (p, 0, t) := continuousAt_snd.fst
    exact v.eventually (c.eventually (a.isOpen_sector.mem_nhds
      (by rw [cam_zero]; exact ⟨_, hx.1, rfl⟩)))
  filter_upwards [continuousAt_fst.eventually (u.mem_nhds hp), j] with v hp m
  exact (dTheta_congr ((continuousAt_fst.eventually (a.isOpen_sector.mem_nhds m)).mono
    fun _ y => e _ hp _ y _)).eq_of_nhds

namespace ReadJob

variable (h : B.ReadJob U φ z A r d m dm n dn q)
include h

lemma play {p : Hy P} {ℓ : Hy Lens} (hp : Ev (p ∈ U)) (e : Ev (B.Uses ℓ)) :
    B.ReadPlay U φ z A r d m dm n dn q p ℓ := ⟨h, hp, e⟩

lemma sector : Ev (∀ p ∈ U, ∀ x ∈ B.sector, ∀ t,
    ((r p).ink K⁻¹ (n p)).1 (x, t) = ((r p).ink K⁻¹ (m p)).1 (x, t) ∧
    ((r p).dink (d p).toScroll K⁻¹ (n p) (dn p) (q p)).1 (x, t) =
      ((r p).dink (d p).toScroll K⁻¹ (m p) (dm p) (q p)).1 (x, t)) := by
  filter_upwards [h.shift.locked, h.shiftD.locked, h.roll.proper] with _ k j g p hp x hx t
  have c : ((r p).l.YA (x, t)).1 ∈ B.chip :=
    h.axle.sector_chip_now (g _ hp).lilt.fit ⟨_, hx, rfl⟩
  have e : del K⁻¹ (n p) (r p).rep =ᶠ[𝓝 ((r p).l.YA (x, t))] del K⁻¹ (m p) (r p).rep := by
    filter_upwards [continuousAt_fst.eventually (k _ c)] with y f
    rw [del, delArgs, del, delArgs, f _ hp]
  refine ⟨e.eq_of_nhds, ?_⟩
  simp only [Scroll.dink, Lilt.followA, along, Pi.sub_apply, dDel, delArgs, e.fderiv_eq,
    (k _ c).self_of_nhds _ hp, (j _ c).self_of_nhds _ hp]

variable [FiniteDimensional ℝ P]

lemma pale : B.Pale 1 U A (fun p => (r p).ink K⁻¹ (n p)) := by
  have k : B.RaySound β A 1 U 9 (-1) (fun p => eik (r p).rep ∘ (r p).l.Y) := h.ink.eik
  refine h.ink.pass h.axle h.cd (h.sector.mono fun g _ hp _ hx t => (g _ hp _ hx t).1)
    (soundA_of_uses fun p hp ℓ e t => ?_) k
  have v := h.play hp e
  simp only [fee, fare_one, Real.rpow_zero, mul_one]
  exact ((v.strike_iff v.warpN t).mp (v.strike_actual t)).1

lemma paleD : B.Pale z U A (fun p => (r p).dink (d p).toScroll K⁻¹ (n p) (dn p) (q p)) := by
  have k : B.RaySound β A z U 9 (-1)
      (fun p => (r p).l.follow (d p).l (eik (r p).rep) (dEik (r p).rep (d p).rep)) := h.inkD.eik
  refine h.inkD.pass h.axle h.cd (h.sector.mono fun g _ hp _ hx t => (g _ hp _ hx t).2)
    (soundA_of_uses fun p hp ℓ e t => ?_) k
  have v := h.play hp e
  simp only [Real.rpow_zero, mul_one]
  exact ((v.strike_iff v.warpN t).mp (v.strike_actual t)).2.mono (by ugrow [])

variable [Reduced.ReducedAPI]

lemma errs : B.Sound β A 1 U 0 (fun p => (r p).error K (n p)) :=
  sound_of_uses fun p hp ℓ e => by
    simpa only [fee, fare_one, Real.rpow_zero, one_mul, mul_one] using! (h.play hp e).errors.1

lemma errsD : B.Sound β A z U 0
    (fun p => (r p).derror (d p) K (n p) (dn p) (q p)) :=
  sound_of_uses fun p hp ℓ e => by
    simp only [Real.rpow_zero, mul_one]
    exact (h.play hp e).errors.2.mono (by ugrow [])

end ReadJob

/-! ## Constructing sessions -/

lemma Shift.level (h : B.Shift z U m n) :
    Admits B.ω (fun A => B.All β A z U (n - m)) := by
  obtain ⟨a, sm, j⟩ := h.tiny
  refine (Admits.pow sm).mono (fun A _ g p hp x =>
    ((j p hp x).mono_budget (Budget.base_le _)).mono ?_)
  ugrow [g 1]

lemma level_sound {f : Hy (P → TenField)} {a}
    (h : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[β] 1 ∧ B.Sound β A z U a f) :
    Admits B.ω (fun A => B.Sound β A z U a f) := by
  obtain ⟨_, _, sm, j⟩ := h
  exact (Admits.pow sm).mono fun _ _ g => sound_of_uses fun p hp ℓ e =>
    (j.uses hp e).mono (by ugrow [g 1])

lemma level_pale {f}
    (h : ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[β] 1 ∧ B.Pale z U A f) :
    Admits B.ω (fun A => B.Pale z U A f) := by
  obtain ⟨_, _, sm, j⟩ := h
  exact (Admits.pow sm).mono fun _ _ g =>
    ⟨soundA_of_uses fun _ hp _ e t => (j.del.uses hp e t).mono (by ugrow [g 1]),
    raySound_of_uses fun _ hp _ e r => (j.eik.uses hp e r).mono (by ugrow [g 1]),
    soundA_of_uses fun _ hp _ e t => (j.angle.uses hp e t).mono (by ugrow [g 1])⟩

def mute : Parade θ := ⟨⟨0, ⟨0, 0⟩⟩, ⟨0, 0, 0⟩⟩

lemma follow_mute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Lilt θ) (f : Sp → E) : l.follow mute.l f 0 = 0 := by
  funext x
  change 0 + (fderiv ℝ f _ : Sp →L[ℝ] E) 0 = 0
  simp

lemma followA_mute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Lilt θ) (f : Pad → E) : l.followA mute.l f 0 = 0 := by
  funext x
  change 0 + (fderiv ℝ f _ : Pad →L[ℝ] E) 0 = 0
  simp

lemma dink_mute (r : Scroll θ) (p : ℝ) (m : EnvFn) :
    r.dink mute.toScroll p m 0 0 = 0 := by
  have a : (mute (θ := θ)).toScroll.rep = 0 := rfl
  have b : dDel p m 0 r.rep 0 = 0 := by
    funext y
    rw [dDel, show delArgs 0 0 0 y = 0 by
      simp [delArgs]
      exact ⟨reads_j2.zero _, reads_jCov.zero _, reads_jFast.zero _⟩]
    simp
  have c : dEik r.rep 0 = 0 := by
    funext x
    rw [dEik, show eikArgs 0 x = 0 by
      simp [eikArgs]
      exact congrArg Prod.fst (reads_jCov.zero x)]
    simp
  rw [Scroll.dink, a, b, c, show (0 : TenField) ∘ Prod.fst = (0 : Carrier) from rfl,
    sub_zero, follow_mute, followA_mute]
  rfl

lemma film_mute (l : Lilt θ) : l.dfilm mute.l = 0 := by
  unfold Lilt.dfilm
  change Lilt.mk 0 0 0 0 (l.follow mute.l _ 0)
    (l.follow mute.l _ 0) (l.follow mute.l _ 0) = 0
  rw [follow_mute, follow_mute, follow_mute]
  rfl

lemma pale_mute : B.Pale z U A (fun _ => 0) where
  del := soundA_of_uses fun _ _ _ _ _ => AllJetAt.zero
  eik := raySound_of_uses fun _ _ _ _ _ => AllJetAt.zero
  angle := soundA_of_uses fun _ _ _ _ _ => by
    have e : dTheta (0 : Carrier) = 0 := by ext; simp [dTheta]
    simp only [Prod.fst_zero, e]
    exact AllJetAt.zero

namespace Bandcheck

variable (h : B.Bandcheck φ U r m n) (a : B.Axle) (l : B.Bright φ)
  (o : IsOpen U) (g : 100 ≤ B.baseDrop)
include h a l o g

lemma silent_session :
    ∃ A : Hy ℝ, B.ReadJob U φ 1 A r (fun _ => mute) m 0 n 0 0 := by
  obtain ⟨A, s, k, j, v⟩ := ((level_sound h.trim.wing).and
    (h.shift.level.and (level_pale h.press.pale))).choose
  refine ⟨_, ⟨h, a, o, g, l, s,
    filter_all _ => fun _ _ _ _ => ⟨contDiffAt_const, contDiffAt_const,
      fun _ => contDiffAt_const, contDiffAt_const⟩,
    filter_all _ => fun _ _ _ _ _ _ => rfl,
    fun _ _ _ => filter_all _ => Eventually.of_forall fun _ _ _ => rfl,
    fun _ _ _ => AllJetAt.zero, ?_, ?_, ?_, ?_, k, ?_,
    fun _ _ _ => AllJetAt.zero, fun _ _ _ => AllJetAt.zero, ?_, j, ?_, v, ?_⟩⟩
  · simp only [film_mute]
    exact fun _ _ _ => AllJetAt.zero
  · simp only [film_mute]
    change B.SoftOn _ _ _ _ _ 0 0
    refine ⟨fun _ _ _ _ => AllJetAt.zero, ?_, filter_all _ => fun _ _ _ _ => rfl⟩
    simp only [sub_self]
    exact fun _ _ _ _ => AllJetAt.zero
  · simp only [show (mute (θ := θ)).w.amp = 0 from rfl, followA_mute]
    exact soundA_of_uses fun _ _ _ _ _ => AllJetAt.zero
  · simp only [show (mute (θ := θ)).w.φ = 0 from rfl, follow_mute]
    exact sound_of_uses fun _ _ _ _ => AllJetAt.zero
  · simp only [show (mute (θ := θ)).plus.wing = 0 from rfl, follow_mute]
    exact sound_of_uses fun _ _ _ _ => AllJetAt.zero
  · refine ⟨filter_all _ => fun _ _ => Eventually.of_forall fun _ _ _ => rfl, _, s.tiny, ?_⟩
    simp only [sub_self]
    exact fun _ _ _ => AllJetAt.zero
  · simp only [sub_self]; exact fun _ _ _ => AllJetAt.zero
  · simp only [Pi.zero_apply, dink_mute]; exact pale_mute

lemma pair_session {d : Hy (P → Duo (Parade θ))}
    {dm dn : Hy (P → Duo EnvFn)} {q : Hy (P → Duo TenField)}
    (e : B.BandcheckPair z U r d m dm dn q) (i) :
    ∃ A : Hy ℝ, B.ReadJob U φ z A r (fun p => d p i) m (fun p => dm p i)
      n (fun p => dn p i) (fun p => q p i) := by
  obtain ⟨_, s, k, k', j, j', v, v'⟩ := ((level_sound h.trim.wing).and
    ((level_sound (e.trim.wing i)).and (h.shift.level.and
      ((e.shift i).level.and ((level_pale h.press.pale).and
        (level_pale (e.press.pale i))))))).choose
  refine ⟨_, ⟨h, a, o, g, l, s, ?_, ?_, e.hidden i,
    (e.roll.lilt i).ξ, (e.roll.lilt i).under, (e.roll.lilt i).g, e.roll.hiAmp i,
    e.roll.hiΦ i, k, k', e.rhs i, e.press.setting i, e.shift i, j, j', v, v'⟩⟩
  · filter_upwards [e.roll.proper, e.trim.gleam] with _ t u p hp x hx
    exact ⟨((t p hp).lilt.lit i).g _ hx, ((t p hp).flash i).φ _ hx,
      ((t p hp).flash i).amp _ hx, (u p hp i).wing _ hx⟩
  · exact (e.roll.shine (s := 2) (by norm_num)).mono fun t _ hp => t _ hp i

end Bandcheck

theorem Loft.replay [Reduced.ReducedAPI] [FiniteDimensional ℝ P]
    (a : B.Loft) (l : B.Bright φ) (o : IsOpen U) : B.Reread φ U where
  path h := by
    obtain ⟨_, s⟩ := h.silent_session a.toAxle l o (B.drop_large a.valid)
    exact ⟨⟨h.shift.all h.press.setting, _, s.tiny.pos, s.tiny.tiny, s.pale⟩,
      h.echo, _, s.tiny.pos, s.tiny.tiny, s.errs⟩
  pair h e := by
    refine ⟨⟨fun i => (e.shift i).all (e.press.setting i), fun i => ?_⟩, e.echo, fun i => ?_⟩
    · obtain ⟨_, s⟩ := h.pair_session a.toAxle l o (B.drop_large a.valid) e i
      exact ⟨_, s.tiny.pos, s.tiny.tiny, s.paleD⟩
    · obtain ⟨_, s⟩ := h.pair_session a.toAxle l o (B.drop_large a.valid) e i
      exact ⟨_, s.tiny.pos, s.tiny.tiny, s.errsD⟩

end Board
end

/-! ## Assembly -/

section
namespace Finale

open Board Wedge Ray.Layout

lemma margin {θ : Turf} (B : Board θ) (t : θ.Valid) (h : Cusp.Bright θ B.S.r) :
    B.baseDrop + 2 ≤ B.S.r.m ∧ B.capsule.start θ ≤ θ.prominence := by
  have hn := abs_lt.mp h.near
  unfold Turf.Splan at hn
  change _ ∧ B.S.r.m + _ ≤ _
  unfold baseDrop Frame.Rates.m Frame.Rates.mean
  constructor
  · have hd := B.drop_large t
    unfold baseDrop at hd
    linarith only [hn.1, hd, h.valid.α_small 0, h.valid.α_small 1]
  · have big : (θ.S : ℝ) ≤ θ.prominence := by
      exact_mod_cast Nat.le_add_right _ _
    have g : θ.α < 0.01 := Frame.common_small h.valid.large
    linarith only [hn.2, g, big, h.valid.α_pos 0, h.valid.α_pos 1]

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount]
  [Requested] [Plan.API] [Mount.API] [Cusp.Engine] [Spot] [Tracks] [Album.Media] [Wedges]

lemma loft {e} (he : Requested.valid e) : (board e).Loft := by
  have l := (Spot.on he).toLive
  have a := Mount.API.axle he
  obtain ⟨o, d⟩ := margin (board e) l.valid l.reg.bright
  exact ⟨a, a.auditorium (Plan.good he) l, ⟨⟨_, Wedges.tail he,
    (le_add_of_nonneg_right (by norm_num)).trans (Album.Media.good he).roomy.le⟩,
    a.fleet_core.width_pos⟩, o, d⟩

variable [Process] [Suit] [Process.API] [Process.ReadyAPI] [Process.ActorAPI] [SilverAPI]
  [Sample.API] [EAlg.Reduced.ReducedAPI] [Cusp.EmitAPI] [Cusp.FlashAPI] [Capsule.HeadAPI]
  [Capsule.ForwardAPI] [JointInterpAPI]

theorem realization : ∃ _ : Finale, API := by
  obtain ⟨f, h⟩ := exists_primed fun _ he => primable (loft he) (SilverAPI.silver he).phase
    (Process.API.compliant he) (Process.API.audio he) (Process.ActorAPI.actor he)
  have v (e) (he : Requested.valid e) : Valid e := by
    have a := loft he
    have l := Spot.on he
    have s := SilverAPI.silver he
    exact restore a.toAxle a.pos ⟨l.studio.setup, l.shrink⟩ s
      (Process.API.compliant he) (Process.API.audio he) (Process.ReadyAPI.ready he)
      (h _ he) (a.replay s.phase Metric.isOpen_ball)
  exact ⟨f, fun he => v _ he, fun he => (h _ he).able (loft he).toAxle
    (Spot.on he).toLive (Process.API.compliant he) (Process.API.audio he) (v _ he)⟩

@[instance_reducible]
def makeFinale : Finale := realization.choose

theorem makeFinaleAPI : letI := makeFinale; API :=
  realization.choose_spec

end Finale
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Laser.Exterior.Finale.makeFinale
  SmoothBranching.Stab.Laser.Exterior.Finale.makeFinaleAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior
