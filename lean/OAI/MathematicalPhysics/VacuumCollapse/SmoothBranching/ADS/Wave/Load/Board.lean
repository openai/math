module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineLoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Free oscillator wave from a bank

First step of the loading construction (`LoadTheory`, ADS qpackwall).
Install each entry of a packet bank. Render it over all sites and
words simultaneously, in the oscillator. The resulting wave still
has bounded band. Recover its coefficients also in weak form, which
allows evaluation against graviton probes and checking symmetries.
Calculate the diagonal pairing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Echo Lab Pack
open scoped ComplexConjugate

/-! ## Wave linearity -/

section

variable [Zoom]

private theorem jump_add (M) (x y : WallOsc) : kJump M (x + y) = kJump M x + kJump M y := by
  funext z
  simp only [Pi.add_apply, kJump, kip2_add_right, mul_add, integralZ_add, smul_add]

private theorem jump_scale (M) (b : KC) (x : WallOsc) : kJump M (b • x) = b • kJump M x := by
  funext z
  simp only [Pi.smul_apply, kJump, kip2_smul_right]
  rw [smul_comm b, smul_eq_mul]
  simp only [mul_left_comm _ b, integralZ_const_mul_c]

private theorem winst_add (q u) (x y : WallOsc) :
    winst q u (x + y) = winst q u x + winst q u y := by
  have h : wsqueeze u (x+y) = wsqueeze u x + wsqueeze u y := funext fun _ => smul_add _ _ _
  rw [winst, wtime, h, jump_add, smul_add, jump_add]; rfl

private theorem winst_scale (q u) (b : KC) (x : WallOsc) :
    winst q u (b • x) = b • winst q u x := by
  have h : wsqueeze u (b • x) = b • wsqueeze u x := funext fun _ => smul_comm u b _
  rw [winst, wtime, h, jump_scale _ b, smul_comm (KC.phase q) b, jump_scale]; rfl

private theorem inst_add (q u) (x y : Rad) : inst q u (x+y) = inst q u x + inst q u y := by
  unfold inst
  refine (congrArg₂ (fun v w => v + wflip w)
    (winst_add q u (fun z => x z 0) (fun z => y z 0))
    (winst_add q u (fun z => x z 1) (fun z => y z 1))).trans ?_
  have h (a b) : wflip (a+b) = wflip a + wflip b := rfl
  rw [h]
  exact add_add_add_comm ..

theorem inst_scale (q u) (b : KC) (x : Rad) :
    inst q u (b • x) = b • inst q u x := by
  unfold inst
  rw [smul_add]
  exact congrArg₂ (fun v w => v + wflip w)
    (winst_scale q u b (fun z => x z 0))
    (winst_scale q u b (fun z => x z 1))

private theorem lift_scale {T R : Type} [Reps T R] {s : Set T}
    {b : T → K} {f : T → WallOsc} (hb : LiftsOn b s) (hf : LiftPacket f s) :
    LiftPacket (fun t => b t • f t) s :=
  (hb.comp (.fst .id) (fun _ m => m)).smul hf

theorem inst_origin (q u) : inst q u 0 = 0 := by
  simpa only [zero_smul] using inst_scale q u 0 0

theorem inst_real (q u) (b : K) (x : Rad) : inst q u (b • x) = b • inst q u x := by
  simpa only [algebraMap_smul] using inst_scale q u (algebraMap K KC b) x

end

variable [Request] [Design] [Block] [Loom]

section

variable (g : Grid)

theorem board_zero (X : Bank) {i w} (h : X i w = 0) : g.board X i w = 0 := by
  rw [Grid.board, h, inst_origin, smul_zero]

theorem board_scale (X : Bank) (b : KC) (i w) : g.board (b • X) i w = b • g.board X i w := by
  rw [Grid.board, Pi.smul_apply, Pi.smul_apply, inst_scale, smul_comm _ b]
  rfl

/-- Unrestricted linearity because oscillator transformations are defined
using linear extension of integration. -/
@[expose] def waveMap : Bank →ₗ[KC] Phase → WallOsc where
  toFun := g.wave
  map_add' X Y := by
    funext θ z
    simp only [Grid.wave, Pi.add_apply, inst_add, mul_add, integralZ_add, smul_add]
  map_smul' b X := by
    funext θ z
    simp only [Grid.wave, Pi.smul_apply, inst_scale, smul_eq_mul,
      mul_left_comm _ b, integralZ_const_mul_c, RingHom.id_apply]
    simp only [← mul_smul_comm, integralZ_const_mul_c]

variable [TorusTheory]

theorem wave_render (X : Bank) (θ z) :
    g.wave X θ z = Phase.render (fun i w => g.board X i w z) θ := by
  unfold Grid.wave Phase.render
  refine integralZ_congr fun i _ => ?_
  rw [← integralZ_smul]
  refine integralZ_congr fun w _ => ?_
  rw [Phase.wave, Phase.single_dot, dotProduct_comm, ← mul_smul_comm]; rfl

theorem wave_phase (X : Bank) (φ θ) :
    g.wave (Bank.phase φ X) θ = g.wave X (θ + φ) := by
  funext z
  rw [wave_render, wave_render]
  refine integralZ_congr fun i _ => integralZ_congr fun w _ => ?_
  rw [Phase.wave_add, mul_smul]
  simp only [Grid.board, Bank.phase, inst_scale, Pi.smul_apply]
  rw [smul_comm (K.sqrt _) (KC.phase _), Phase.wave, Phase.wave, Phase.single_dot _ _ φ,
    dotProduct_comm]; rfl

end

/-! ## Width and admissibility -/

omit [Block] [Loom] in
set_option exponentiation.threshold 4096 in
theorem jj : 10 ^ 18 ≤ Jj := by
  suffices 10 ^ 18 ≤ c 80 by unfold Jj; exact_mod_cast this
  calc
    _ ≤ 2 ^ 60 := by decide
    _ ≤ 2 ^ 4096 := Nat.pow_le_pow_right (by decide) (by decide)
    2 ^ 4096 ≤ c 80 := (Slot.base_step Request.k).le.trans (c_start (by decide))

variable {P : Plan} {k U a : ℝ} {i : Site} {w : Word} {X Y : Bank}

theorem ten (h : P.Valid k) : 10 ≤ k := by linarith only [h.lower, jj]

theorem sqrt_price (h : P.Valid k) (i) : Price 0 (P.g.u i).sqrt :=
  (h.reg.small i).sqrt.mono (by linarith only [jj])

set_option genSizeOf false in
set_option genInjectivity false in
/-- A valid plan, focused at a site of valuation U. -/
structure Here (P : Plan) (k : ℝ) (i : Site) (U : ℝ) : Prop where
  valid : P.Valid k
  exact : ExactPrice U (P.g.u i)

theorem here (h : P.Valid k) (hi : P.g.u i ≠ 0) : ∃ U, Here P k i U :=
  let ⟨_, p⟩ := exists_exact hi; ⟨_, h, p⟩

namespace Here

variable (h : Here P k i U)
include h

theorem lower : 4 * Jj ≤ U := (h.valid.reg.small i).le h.exact.low

theorem upper : U ≤ k :=
  neg_le_neg_iff.mp ((h.valid.reg.lower i).le h.exact.inv.low)

theorem active : P.g.u i ≠ 0 := h.exact.low.ne_zero

theorem pos : 0 < P.g.u i := (h.valid.reg.nonneg i).lt_of_ne h.active.symm

theorem nonneg : 0 ≤ U := by linarith only [h.lower, jj]

theorem narrow {r : ℝ} (hr : r ≤ 10 ^ 18) : Narrow r U (P.g.u i) :=
  ⟨h.pos, h.exact, hr.trans (by linarith only [h.lower, jj])⟩

variable [InstallTheory]

theorem socket : Install (P.g.q i) (P.g.u i) := install _ h.pos

theorem iso {x y : Rad} (hx : RadBand 10 x) (hy : RadBand 10 y) :
    kip2 (inst (P.g.q i) (P.g.u i) x) (inst (P.g.q i) (P.g.u i) y) = kip2 x y :=
  kip2_inst (by norm_num) hy.band hx (h.narrow (by norm_num)) _

end Here

/-- A nonzero entry of a bank is present and at a short nonzero word. -/
theorem entry (hx : P.Cargo X) (hn : X i w ≠ 0) :
    P.g.u i ≠ 0 ∧ w ≠ 0 ∧ Short w := by
  have s := ((hx.tight.site i).shot hn).1
  refine ⟨fun h => hn (congrFun (hx.absent i h) w), ?_, s.1⟩
  rintro rfl
  obtain ⟨_, h⟩ := s.2
  exact h.1 rfl

/-- To get a renderable input from a bank it suffices to be liftable
and supported in the bank. -/
theorem input {A R : Type} [Reps A R] [Zero A] (hx : P.Cargo X) {f : Site → Word → A}
    (lift : LiftsOn (Function.uncurry f) {p | IntWord p.2})
    (van : ∀ i w, X i w = 0 → f i w = 0) : Phase.Input f where
  lifts := lift
  zero i := van i 0 (not_ne_iff.mp fun h => (entry hx h).2.1 rfl)
  bound i w _ h := (entry hx (mt (van i w) h)).2.2.price

/-! ## The individual oscillators -/

section
variable [FitTheory]

theorem rad (hx : P.Cargo X) (i w) : RadBand 10 (X i w) :=
  (hx.plain.site i).band w

variable [InstallTheory]

section

variable (h : P.Valid k) (hx : P.Cargo X)
include h hx

theorem board_pos (i w) : Pos (P.g.board X i w) := by
  by_cases hz : X i w = 0
  · rw [board_zero _ _ hz]; exact Pos.locus.zero
  obtain ⟨U, g⟩ := here h (entry hx hz).1
  exact Pos.locus.smulK (g.socket.pos (rad hx i w).ess) _

theorem board_even (i w) : winvert (P.g.board X i w) = P.g.board X i w := by
  by_cases hz : X i w = 0
  · rw [board_zero _ _ hz]; exact osc_laws.inversion.lin.zero
  obtain ⟨U, g⟩ := here h (entry hx hz).1
  have r := (rad hx i w).ess
  rw [Grid.board, osc_laws.inversion.lin.smulK (g.socket.pos r).1,
    ← g.socket.inst_rflip r, (hx.tight.site i).flip]

theorem board_band (i w) : Band k (P.g.board X i w) := by
  by_cases hz : X i w = 0
  · rw [board_zero _ _ hz]; exact .zero
  obtain ⟨U, g⟩ := here h (entry hx hz).1
  have b : 10 + |U|/2 ≤ k := by
    rw [abs_of_nonneg g.nonneg]
    linarith only [g.upper, h.lower, jj]
  have raw := g.socket.band (by norm_num) g.exact (rad hx i w).band
  exact (raw.mono b b).const_smul (P.g.u i).sqrt

theorem board_price (p : Price a X) : Price (a - 2*k) (P.g.board X) := by
  intro i w
  by_cases hz : X i w = 0
  · rw [board_zero _ _ hz]; exact .zero
  obtain ⟨U, g⟩ := here h (entry hx hz).1
  have raw := g.socket.price (by norm_num) g.exact (rad hx i w).band (p i w)
  refine ((sqrt_price h i).smul raw).mono ?_
  rw [abs_of_nonneg g.nonneg]
  linarith only [g.upper, h.lower, jj]

theorem board_pair (hy : P.Cargo Y) (i w) :
    kip2 (P.g.board X i w) (P.g.board Y i w) = P.g.u i • kip2 (X i w) (Y i w) := by
  rw [Grid.board, Grid.board, kip2_real_left, kip2_real_right, ← mul_smul,
    ← pow_two, K.sq_sqrt (h.reg.nonneg i)]
  by_cases hz : P.g.u i = 0
  · rw [hz, zero_smul, zero_smul]
  obtain ⟨U, g⟩ := here h hz
  rw [g.iso (rad hx i w) (rad hy i w)]

end
end

/-! ## Joint rows and the vacancy mask

On the index domain (parameter in an Echo family, site, integer word),
we may split liftability by active versus absent site.
We do *not* use a split by word positivity. -/

variable {T R : Type} [Reps T R] {F : Family T} {x : T → Bank}

namespace Row

abbrev Index (T : Type) := T × Site × Word

@[expose] def dom (F : Family T) : Set (Index T) :=
  {p | p.1 ∈ F.dom ∧ IntWord p.2.2}

abbrev u (F : Family T) (p : Index T) : K := (F.plan p.1).g.u p.2.1
abbrev q (F : Family T) (p : Index T) : K := (F.plan p.1).g.q p.2.1
abbrev entry (x : T → Bank) (p : Index T) : Rad := x p.1 p.2.1 p.2.2

@[expose] def hereSet (F : Family T) : Set (Index T) :=
  {p ∈ dom F | u F p ≠ 0}

theorem lifts_u (h : F.Route) : LiftsOn (u F) (dom F) :=
  h.grid.u.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ hp => hp.1)

theorem here_u (h : F.Route) : LiftsOn (u F) (hereSet F) :=
  (lifts_u h).mono fun _ hp => hp.1

theorem here_q (h : F.Route) : LiftsOn (q F) (hereSet F) :=
  h.grid.q.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ hp => hp.1.1)

theorem lift_entry : Bank.Joint x F.dom ↔ LiftPacket (entry x) (dom F) :=
  ⟨fun h => h.comp
    (.pair (.fst (.fst .id)) (.pair (.fst (.snd (.fst .id)))
      (.pair (.snd (.snd (.fst .id))) (.snd .id)))) (fun _ hp => hp),
   fun h => h.comp
    (.pair (.pair (.fst .id)
      (.pair (.fst (.snd .id)) (.fst (.snd (.snd .id))))) (.snd (.snd (.snd .id))))
      (fun _ hp => hp)⟩

theorem here_entry (hx : F.Sails a x) : LiftPacket (entry x) (hereSet F) :=
  ((lift_entry (F := F)).mp hx.joint).mono fun _ hp => hp.1

theorem detect_empty (h : F.Route) : DetectOn (dom F) (fun p => u F p = 0) := by
  refine (DetectOn.high (lifts_u h) F.k).congr fun p hp => ⟨fun hi => ?_, fun hz => ?_⟩
  · by_contra hn
    obtain ⟨_, g⟩ := here (h.plan _ hp.1) hn
    exact g.exact.low (hi.mono g.upper)
  · rw [hz]; exact .zero

theorem lifts_dom (h : F.Route) {A B M N : Type} [Reps A M] [Reps B N] [Zero B]
    {f : Index T → A → B}
    (vac : ∀ p ∈ dom F, u F p = 0 → f p = 0)
    (lift : LiftPacket f (hereSet F)) :
    LiftPacket f (dom F) := by
  refine LiftsOn.glue₂ ((detect_empty h).comp (.fst .id) (fun _ m => m))
    ((DetectOn.ne (lifts_u h) (.const 0)).comp (.fst .id) (fun _ m => m))
    (fun _ _ => em _) ?_ lift
  exact (LiftsOn.const 0).congr fun p hp => congrFun (vac _ hp.1 hp.2).symm _

end Row

theorem cargo_solid [FitTheory] (h : P.Valid k) : Solid P.Cargo :=
  Bank.solid_matchGrid _ h.tier h.grid

theorem sails [FitTheory] (h : P.Valid k) (hx : P.Cargo X) :
    ∃ a, (Family.singleton P k).Sails a (fun _ => X) :=
  let ⟨_, p⟩ := (cargo_solid h).priced hx
  ⟨_, Family.sails_singleton.mpr ⟨hx, p⟩⟩

variable [FitTheory] [InstallTheory]

theorem board_joint (h : F.Route) (hx : F.Sails a x) :
    LiftPacket (fun p : Row.Index T => (F.plan p.1).g.board (x p.1) p.2.1 p.2.2)
      (Row.dom F) := by
  refine Row.lifts_dom h (fun p hp hz => board_zero _ _
    (congrFun ((hx.cargo _ hp.1).absent _ hz) _)) ?_
  have hu (p) (hp : p ∈ Row.hereSet F) :
      0 < Row.u F p ∧ Price (-F.k) (Row.u F p) ∧ Price (-F.k) (Row.u F p)⁻¹ := by
    obtain ⟨_, g⟩ := here (h.plan _ hp.1.1) hp.2
    exact ⟨g.pos, g.exact.price.mono (by linarith only [g.nonneg, g.upper]), g.valid.reg.lower _⟩
  exact lift_scale (Row.here_u h).sqrt
    (lifts_inst hu (fun _ hp => (rad (hx.cargo _ hp.1.1) _ _).band)
      (Row.here_q h) (Row.here_u h) (Row.here_entry hx))

theorem board_lifts (h : P.Valid k) (hx : P.Cargo X) :
    LiftsOn (fun p : Site × Word × Sp => P.g.board X p.1 p.2.1 p.2.2)
      {p | IntWord p.2.1} :=
  let ⟨_, ha⟩ := sails h hx
  (board_joint (Family.route_singleton.mpr h) ha).comp
    (.pair (.pair (.const ()) (.pair (.fst .id) (.fst (.snd .id)))) (.snd (.snd .id)))
    (fun _ m => ⟨Set.mem_univ (), m⟩)

theorem wave_input (h : P.Valid k) (hx : P.Cargo X) (z) :
    Phase.Input (fun i w => P.g.board X i w z) :=
  input hx ((board_lifts h hx).comp
    (.pair (.fst .id) (.pair (.snd .id) (.const z))) (fun _ m => m))
    (fun _ _ hz => congrFun (board_zero _ _ hz) z)

/-! ## Oscillator synthesis -/

variable [TorusTheory]

omit [FitTheory] [InstallTheory] in
theorem lifts_render_joint {B S D N : Type} [Reps D N]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] [Module KC B] [IsScalarTower K KC B]
    {f : T → Site → Word → D → B}
    (inputs : ∀ t ∈ F.dom, ∀ z, Phase.Input (fun i w => f t i w z))
    (lift : LiftPacket (fun p => f p.1 p.2.1 p.2.2) (Row.dom F)) :
    LiftsOn (fun p : T × Phase × D => Phase.render (fun i w => f p.1 i w p.2.2) p.2.1)
      (F.dom ×ˢ Set.univ) :=
  (Phase.liftsOn_render (s := F.dom ×ˢ Set.univ)
    (b := fun p : T × D => fun i w => f p.1 i w p.2)
    (fun _ m => inputs _ m.1 _)
    (lift.comp (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
      (fun _ m => ⟨m.1.1, m.2⟩))).comp (f := fun p : T × Phase × D => ((p.1, p.2.2), p.2.1))
    (.pair (.pair (.fst .id) (.snd (.snd .id))) (.fst (.snd .id)))
    (fun _ m => ⟨⟨m.1, Set.mem_univ _⟩, Set.mem_univ _⟩)

theorem wave_joint (h : F.Route) (hx : F.Sails a x) :
    LiftsOn (fun p : T × Phase × Sp => (F.plan p.1).g.wave (x p.1) p.2.1 p.2.2)
      (F.dom ×ˢ Set.univ) := by
  simp only [wave_render]
  exact lifts_render_joint (F := F) (f := fun t => (F.plan t).g.board (x t))
    (fun _ ht => wave_input (h.plan _ ht) (hx.cargo _ ht)) (board_joint h hx)

section

omit [FitTheory] [InstallTheory]

theorem wave_order (g : Grid) (X : Bank) : Phase.Order 1 (g.wave X) := by
  simp only [Phase.order_pi, wave_render]
  exact fun _ => Phase.order_render _

theorem wave_per (g : Grid) (X : Bank) : Phase.Per (g.wave X) := by
  intro θ k hk
  funext z
  rw [wave_render, wave_render]
  exact Phase.per_render _ θ k hk

end

section

variable (h : P.Valid k) (hx : P.Cargo X)
include h hx

theorem wave_lifts : Lifts (Function.uncurry (P.g.wave X)) :=
  let ⟨_, ha⟩ := sails h hx
  (wave_joint (Family.route_singleton.mpr h) ha).comp (f := fun p : Phase × Sp => ((), p))
    (.pair (.const ()) .id)
    (fun _ m => ⟨Set.mem_univ (), m⟩)

theorem wave_price (p : Price a X) : Price (a - 3*k) (P.g.wave X) := by
  intro θ z
  rw [wave_render]
  exact ((wave_input h hx z).price_render (fun i w _ => board_price h hx p i w z) θ).mono
    (by linarith only [h.lower, jj])

theorem wave_band (θ) : Band k (P.g.wave X θ) where
  lifts := (wave_lifts h hx).comp (f := fun z => (θ, z))
    (.pair (.const θ) .id) (fun _ _ => Set.mem_univ _)
  support z hn := by
    by_contra hz
    apply hn
    have hp (i w) : P.g.board X i w z = 0 :=
      not_ne_iff.mp fun hne => hz ((board_band h hx i w).support z hne)
    simp only [wave_render, Phase.render, hp, smul_zero, integralZ_zero]
  hol z g ag mg := by
    simp only [wave_render]
    exact Phase.arc_render (b := fun t i w => P.g.board X i w (g t))
      (fun _ _ => wave_input h hx _)
      (fun i w _ => (board_band h hx i w).hol z ag mg) θ

theorem wave_pos (θ) : Pos (P.g.wave X θ) := by
  refine ⟨(wave_band h hx θ).softZ, fun φ z => ?_⟩
  have hp (i w) := (board_pos h hx i w).chiral φ z
  simp only [wave_render, Phase.render, hp, smul_eq_mul,
    mul_left_comm _ (KC.phase _), integralZ_const_mul_c]

theorem wave_hol (q : ℝ) (hq : 0 ≤ q) (θ z) :
    Hol (fun φ => P.g.wave X φ z) (disc q θ) := by
  have inp := wave_input h hx z
  intro φ ag mg
  simp only [wave_render]
  refine Phase.arc_shift_complex (fun _ _ => inp.lifts_render)
    (fun _ _ => Phase.per_render _) (fun _ _ => Phase.order_render _) ?_
    (fun _ => .const _) ag ?_
  · intro _ _ l hl hn
    obtain ⟨i, w, hw, rfl, hb⟩ := inp.coeff_render_ne hl hn
    have pw := inp.bound i w hw hb
    intro j
    rw [Phase.single_apply]
    split
    · exact pw
    · exact .zero
  · intro t ht
    rw [← sub_sub_sub_cancel_right (φ t) (φ 0) θ]
    exact ((mem_disc.mp (mg ht)).sub (mem_disc.mp (mg zero_mem_delta))).price.mono hq

end

/-! ## Weak synthesis

We check against oscillator tests. To exchange pairing and synthesis,
compare phase coefficients on both sides (equivalently one could
use a direct Fubini calculation). -/

variable [KIPTheory] {y : WallOsc}

section

omit [TorusTheory]

theorem kip_input (h : P.Valid k) (hx : P.Cargo X) (hy : SoftZ y) :
    Phase.Input (fun i w => kip2 y (P.g.board X i w)) := by
  refine input hx ?_ (fun i w hz => by rw [board_zero _ _ hz, kip2_zero_right])
  exact liftsOn_kip2 (f := fun _ => y) (g := fun p : Site × Word => P.g.board X p.1 p.2)
    (hy.lifts.comp (.snd .id) (fun _ _ => Set.mem_univ _))
    ((board_lifts h hx).comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
      (fun _ m => m.1))
    (fun _ _ z _ => (board_band h hx _ _).support z)

end

variable [IntegrationTheory] [GenericTheory]

omit [FitTheory] [InstallTheory] in
/-- Phase coefficients of weak evaluation. -/
theorem coeff_kip {z : Phase → WallOsc} (hz : Lifts (Function.uncurry z))
    (hb : ∀ θ, Band k (z θ)) (hy : SoftZ y) (l) :
    Phase.coeff (fun θ => kip2 y (z θ)) l =
      kip2 y (fun v => Phase.coeff (fun θ => z θ v) l) := by
  let g := fun θ => (-l).wave θ • z θ
  have lift : LiftsOn (Function.uncurry g) (Phase.haar.set ×ˢ Set.univ) :=
    (Phase.lifts_wave.comp (f := fun p : Phase × Sp => (-l, p.1)) (.pair (.const _) (.fst .id))
      (fun _ _ => Set.mem_univ _)).csmul (hz.restrict _)
  let ν := boxZ (fun _ => -mon (-k-1) : Sp) (fun _ => mon (-k-1))
  have supp : SupportZ (Function.uncurry g) (Phase.haar.set ×ˢ Set.univ) := by
    refine ⟨_, Phase.haar.compact_set.prod ν.compact_set,
      (fun _ m => ⟨m.1, Set.mem_univ _⟩), ?_⟩
    rintro ⟨θ, v⟩ m hn
    change (-l).wave θ • z θ v ≠ 0 at hn
    have pv := (hb θ).support v (fun e => hn (by rw [e, smul_zero]))
    have bh (i) := abs_le.mp ((pv i).high (sub_one_lt (-k))).abs_lt_mon.le
    exact ⟨m.1, fun i => Set.mem_uIcc.mpr (Or.inl (bh i.1))⟩
  have e := kip2_integralZ hy.lifts lift supp
  simp only [g, kip2_smul_right] at e
  exact e.symm

/-- The other-label case of `coeff_render_single`. -/
@[expose] def Elsewhere (l : Phase) : Prop := ¬ ∃ i w, IntWord w ∧ l = Phase.single i w

omit [FitTheory] [InstallTheory] [KIPTheory] [IntegrationTheory] [GenericTheory] in
theorem coeff_else {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] [Module KC B] [IsScalarTower K KC B]
    {b : Site → Word → B} (hb : Phase.Input b) {l : Phase} (hl : l.Label) (he : Elsewhere l) :
    Phase.coeff (Phase.render b) l = 0 := by
  by_contra h
  obtain ⟨i, w, hw, rfl, _⟩ := hb.coeff_render_ne hl h
  exact he ⟨i, w, hw, rfl⟩

theorem kip_render (h : P.Valid k) (hx : P.Cargo X) (hy : SoftZ y) (θ) :
    kip2 y (P.g.wave X θ) = Phase.render (fun i w => kip2 y (P.g.board X i w)) θ := by
  have inp := kip_input h hx hy
  have ord := (wave_order P.g X).map (kip2Linear y)
  refine congrFun (Phase.eq_of_coeff (f := fun θ => kip2 y (P.g.wave X θ))
    ?_ ?_ ord.spectral inp.lifts_render (Phase.per_render _) (Phase.order_render _).spectral
    ?_) θ
  · exact liftsOn_kip2 (f := fun _ => y)
      (hy.lifts.comp (.snd .id) (fun _ _ => Set.mem_univ _))
      ((wave_lifts h hx).restrict _)
      (fun _ _ z _ => (wave_band h hx _).support z)
  · exact fun _ _ hl => congrArg (kip2 y) (wave_per _ _ _ _ hl)
  · intro l hl
    rw [coeff_kip (wave_lifts h hx) (wave_band h hx) hy]
    simp only [wave_render]
    by_cases he : ∃ i w, IntWord w ∧ l = Phase.single i w
    · obtain ⟨i,w,hw,rfl⟩ := he
      rw [inp.coeff_render_single i hw]
      exact congrArg (kip2 y) (funext fun z => (wave_input h hx z).coeff_render_single i hw)
    · rw [coeff_else inp hl he, ← kip2_zero_right y]
      exact congrArg (kip2 y) (funext fun z => coeff_else (wave_input h hx z) hl he)

theorem wave_even (h : P.Valid k) (hx : P.Cargo X) (θ) :
    winvert (P.g.wave X θ) = P.g.wave X θ := by
  -- Isometry and weak synthesis suffice; no inversion formula needed here.
  let z := P.g.wave X θ
  have hz : SoftZ z := (wave_pos h hx θ).1
  have inv := osc_laws.inversion
  have cell (i w) : kip2 (winvert z) (P.g.board X i w) = kip2 z (P.g.board X i w) := by
    simpa only [board_even h hx i w] using inv.kip hz (board_pos h hx i w).1
  have whole : kip2 (winvert z) z = kip2 z z := by
    refine (kip_render h hx (inv.soft hz) θ).trans (Eq.trans ?_ (kip_render h hx hz θ).symm)
    simp only [cell]
  have rev : kip2 z (winvert z) = kip2 z z := by rw [← kip2_conj_symm, whole, kip2_conj_symm]
  refine sub_eq_zero.mp (((inv.soft hz).sub hz).integrableZ.kip2_self_eq_zero.mp ?_)
  change kip2 (winvert z - z) (winvert z - z) = 0
  rw [kip2_sub_left, kip2_sub_right, kip2_sub_right, whole, rev, inv.kip hz hz, sub_self]

theorem waving (h : P.Valid k) (hx : P.Cargo X) : Waving k (P.g.wave X) where
  wave_pos := wave_pos h hx
  wave_band _ hq θ := by
    have l : k ≤ loss k := by unfold loss; linarith only [ten h]
    exact (wave_band h hx θ).mono (l.trans hq) (l.trans hq)
  even := wave_even h hx
  per := wave_per _ _
  order := wave_order _ _
  wave_lifts := wave_lifts h hx
  wave_hol := wave_hol h hx

/-! ## Pairing -/

/-- The diagonal identity in weak coordinates. -/
theorem diagonal [SiteTheory] (h : P.Valid k) (hx : P.Cargo X) (hy : P.Cargo Y) :
    (∫ᶻ θ, kip2 (P.g.wave X θ) (P.g.wave Y θ) ∂Phase.haar) =
      ∫ᶻ i, (∫ᶻ w, P.g.u i • kip2 (X i w) (Y i w) ∂gridZ) ∂siteZ := by
  have render (θ) := kip_render h hy (wave_pos h hx θ).1 θ
  simp only [render]
  rw [Phase.render_diagonal (r := 0)]
  · refine integralZ_congr fun i _ => integralZ_congr fun w hw => ?_
    have test := (board_pos h hy i w).1
    have identity (θ) := (kip2_conj_symm (P.g.wave X θ) (P.g.board Y i w)).symm
    simp only [identity, kip_render h hx test, Phase.coeff_conj, neg_neg]
    rw [(kip_input h hx test).coeff_render_single i (gridZ_word.mp hw), kip2_conj_symm,
      board_pair h hx hy]
  · exact liftsOn_kip2 (f := fun p : Phase × Site × Word => P.g.wave X p.1)
      (g := fun p => P.g.board Y p.2.1 p.2.2)
      ((wave_lifts h hx).comp
        (f := fun p : (Phase × Site × Word) × Sp => (p.1.1, p.2))
        (.pair (.fst (.fst .id)) (.snd .id))
        (fun _ _ => Set.mem_univ _))
      ((board_lifts h hy).comp
        (.pair (.fst (.snd (.fst .id))) (.pair (.snd (.snd (.fst .id))) (.snd .id)))
        (fun _ m => m.1))
      (fun _ _ z _ => (board_band h hy _ _).support z)
  · exact fun θ => (kip_input h hy (wave_pos h hx θ).1).bound

/-! ## Equivariance -/

theorem wave_generator (h : P.Valid k) (hx : P.Cargo X) (hy : P.Cargo Y)
    {G : WallOsc → WallOsc} (g : OscGen G) (c : KC)
    (row : ∀ i, P.g.u i ≠ 0 → ∀ w,
      inst (P.g.q i) (P.g.u i) (Y i w) = c • G (inst (P.g.q i) (P.g.u i) (X i w)))
    (θ) : P.g.wave Y θ = c • G (P.g.wave X θ) := by
  have card (i w) : P.g.board Y i w = c • G (P.g.board X i w) := by
    by_cases e : P.g.u i = 0
    · simp only [Grid.board, e, K.sqrt_zero, zero_smul, g.lin.zero, smul_zero]
    obtain ⟨_, r⟩ := here h e
    rw [Grid.board, Grid.board, row i e w, g.lin.smulK (r.socket.pos (rad hx i w).ess).1,
      smul_comm (P.g.u i).sqrt c]
  have s := (wave_pos h hx θ).1
  refine (wave_pos h hy θ).1.kip2_ext ((g.soft s).const_smul c) (fun y sy => ?_)
  have each (i w) : kip2 y (P.g.board Y i w) = c * kip2 (G y) (P.g.board X i w) := by
    rw [card, kip2_smul_right, g.adj (board_pos h hx _ _).1 sy]
  rw [kip2_smul_right, g.adj s sy, kip_render h hy sy, kip_render h hx (g.soft sy)]
  simp only [Phase.render, each, smul_eq_mul, mul_left_comm _ c, integralZ_const_mul_c]

theorem wave_time (h : P.Valid k) (hx : P.Cargo X) (θ) :
    P.g.wave (Bank.rTime P.g X) θ = KC.I • wEnergy (P.g.wave X θ) := by
  refine wave_generator h hx (hx.retain.time h.reg) osc_laws.energy KC.I ?_ θ
  intro i hi w
  obtain ⟨_, g⟩ := here h hi
  rw [Bank.rTime, Pi.smul_apply, Sheaf.rTime, inst_real, inst_scale,
    g.socket.inst_rEnergy (rad hx i w).band.softZ,
    smul_comm (P.g.u i)⁻¹ KC.I, inv_smul_smul₀ hi]

theorem wave_turn (h : P.Valid k) (hx : P.Cargo X) (b : Fin 3 → K) (θ) :
    P.g.wave (Bank.rTurn b X) θ = -KC.I • wAng b (P.g.wave X θ) := by
  refine wave_generator h hx (hx.retain.spin b) (osc_laws.ang b) (-KC.I) ?_ θ
  intro i hi w
  obtain ⟨_, g⟩ := here h hi
  rw [Bank.rTurn, Sheaf.rTurn, inst_scale, g.socket.inst_rang (rad hx i w).band.softZ]

omit [TorusTheory] [InstallTheory] [KIPTheory] [IntegrationTheory] [GenericTheory] in
theorem wave_kg (hx : P.Cargo X) (σ) :
    P.g.wave (P.g.divU (Boat.kg ⟨P.g, σ, X⟩)) = KC.I • P.g.wave (Bank.detune P.g σ X) :=
  (congrArg P.g.wave (Boat.divU_kg ⟨P.g, σ, X⟩ hx.absent)).trans
    ((waveMap P.g).map_smul KC.I (Bank.detune P.g σ X))

omit [KIPTheory] [IntegrationTheory] [GenericTheory] in
theorem wave_reindex (h : P.Valid k) (e : Site ≃ Site) (he : Lifts e) {g : Grid}
    (hu : ∀ i, g.u i = P.g.u (e i)) (hq : ∀ i, g.q i = P.g.q (e i))
    (hx : P.Cargo X) (hr : ∀ i, Y i = X (e i)) (θ) :
    g.wave Y (Phase.reindex e he θ) = P.g.wave X θ := by
  have cell (i w) : g.board Y i w = P.g.board X (e i) w := by
    rw [Grid.board, Grid.board, hu, hq, hr]
  funext z
  simp only [wave_render, cell]
  exact Phase.render_reindex e he (wave_input h hx z) θ

omit [FitTheory] [InstallTheory] [TorusTheory] [KIPTheory] [IntegrationTheory] [GenericTheory] in
theorem wave_ghost {g : Grid} (hx : P.Cargo X)
    (hr : ∀ i, P.g.u i ≠ 0 → P.g.u i = g.u i ∧ P.g.q i = g.q i)
    {θ φ : Phase} (hp : ∀ i, P.g.u i ≠ 0 → φ i = θ i) :
    P.g.wave X φ = g.wave X θ := by
  funext z
  unfold Grid.wave
  refine integralZ_congr fun i _ => ?_
  by_cases hi : P.g.u i = 0
  · simp only [hx.absent _ hi, Pi.zero_apply, inst_origin, mul_zero, integralZ_zero, smul_zero]
  · rw [(hr i hi).1, (hr i hi).2, hp i hi]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load
