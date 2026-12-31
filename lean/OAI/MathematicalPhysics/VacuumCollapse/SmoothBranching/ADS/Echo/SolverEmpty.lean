module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverObstruction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysWallAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWall

/-!
# The empty linear solve

First invert the driving response. Then solve the linear problem
with source and prescribed momentum. Main result: EmptyTheory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Inverting the driving response

ADS qpackwall, qecho.

We take angular coefficients of the driving solutions by an
actual Fourier probe (`note`). To commute the obstruction
it is not necessary to take the probe through the whole
construction of the driving solution: the obstruction
depends only on drive and source. So we only have to commute
the probe through local differential operators (and the
increment and other simple symmetries). The flux theorem
`KDriveTheory` then relates drive and response packet by packet.

At a positive shot, both the drive and the response are
wall packets. For such a pair satisfying the flux relation,
`WallTheory` describes the response: third time derivative
with a nonzero factor, up to a smaller error in norm.
`Tuning.drive_ker` proves triviality of kernel: if response
vanishes, then this derivative must vanish; then so does the
drive by anti-periodicity.

`Tuning.pluck_gain` is our improvement step for inverting
the obstruction, correcting the drive using the third
primitive. `performance` iterates with the positive-shot
estimate. Here the gain is always measured in packet norm on the
positive shots; to pass to a final price estimate we use the
bound from packet norm to pointwise values, and then the
palette estimate from shots back to phase-dependent function.

Finally, we take limits by palette completeness (`tuned`).
The drive prescribed this way preserves families and depends
pointwise-in-phase on the desired response (`tune_sync`).
For use internally to the solver, `TuneTheory` collects these
results.
-/

section
open Set ZoomCalc Wave Wave.Lab FG Collar Ward Pack
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

namespace Tuning

section

variable (c : Phase → K)
  {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def take (u : Phase → A) : A :=
  ∫ᶻ θ, c θ • u θ ∂Phase.haar

theorem through (u : Phase → A) {f : A → B} (h : IsLinearMap K f) :
    f (take c u) = take c (fun θ => f (u θ)) :=
  (map_integralZ _ _ (h.mk' _)).trans (integralZ_congr fun _ _ => h.map_smul ..)

theorem take_eq_zero {u : Phase → A} (h : ∀ θ, u θ = 0) : take c u = 0 := by
  simp only [take, h, smul_zero, integralZ_zero]

theorem take_sub (u v : Phase → A) :
    take c u - take c v = take c (fun θ => u θ - v θ) := by
  simp only [take, smul_sub, integralZ_sub]

end

variable {c : Phase → K}

section

variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

/-- Differentiation under a weighted wave probe. -/
structure Ensemble (c : Phase → K) (D : Set X) (u : Phase → X → K) (v : X → K) : Prop where
  wide : WideZ D
  hol (θ) : Hol (u θ) D
  int : ∀ x ∈ D, IntegrableZ (fun θ => c θ • u θ x) Phase.haar
  mean : ∀ x ∈ D, v x = take c (fun θ => u θ x)

variable [ArcTheory] [IntegrationTheory] [TorusAPI.HaarTheory]

theorem Ensemble.dif {D : Set X} {u v} (h : Ensemble c D u v) (i : X) :
    Ensemble c D (fun θ x => difZ (u θ) x i) (fun x => difZ v x i) := by
  let f x θ := c θ • u θ x
  have hf : ∀ θ ∈ Phase.haar.set, Hol (fun x => f x θ) D :=
    fun θ _ => (Hol.const _).smul (h.hol θ)
  have e x (hx : x ∈ D) : (fun θ => c θ • difZ (u θ) x i) =
      fun θ => difZ (fun y => f y θ) x i :=
    funext fun θ => (((h.hol θ).atZ (h.wide.near hx)).difZ_const_smul _ _).symm
  refine ⟨h.wide, fun θ => (h.hol θ).hol_difZ_const h.wide i, ?_, ?_⟩
  · intro x hx
    rw [e x hx]
    exact integrableZ_difZ_hol hf h.int (h.wide.near hx) i
  · intro x hx
    rw [take, e x hx]
    exact ((hasDifZ_integralZ_hol hf h.int (h.wide.near hx) i).congr
      (Filter.mem_of_superset (h.wide.near hx) (fun y hy => (h.mean y hy).symm))).difZ

end

section

variable {X R : Type} [Reps X R] [Arcs X] [KClose X] {n : ℕ} {s : Set X}
  {r : ℝ} {u : Phase → X → Matrix (Fin n) (Fin n) K}

def note (c : Phase → K) (u : Phase → X → Matrix (Fin n) (Fin n) K) (x : X) :=
  take c (fun θ => u θ x)

theorem solo (h : RegularZ r (Function.uncurry u) (univ ×ˢ s))
    {x} (hx : x ∈ s) (θ) : Hol (u θ) (kBall r x) :=
  (h.hol (θ, x) ⟨trivial, hx⟩).comp ((Hol.const θ).pair Hol.id)
    (fun _ hy => by rw [kBall_prod]; exact ⟨mem_kBall, hy⟩)

theorem smooth_note [GenericTheory] [IntegrationTheory] [TorusAPI.HaarTheory]
    (h : SmoothZ (Function.uncurry u) (univ ×ˢ s)) (w : Lifts c) :
    SmoothZ (note c u) s := by
  obtain ⟨r, h⟩ := h
  refine ⟨r, regularZ_integralZ_finite ?_ (fun x hx θ _ => (Hol.const _).smul (solo h hx θ))⟩
  have l := h.lifts
  rw [kThick_prod, kThick_univ] at l
  exact (w.comp (.snd .id) (mapsTo_univ ..)).smul (l.comp (.pair (.snd .id) (.fst .id)) (fun _ hx => ⟨trivial, hx.1⟩))

end

abbrev Joint (u : LabTen) := SmoothZ (Function.uncurry u) (univ ×ˢ kTube)

variable {u : LabTen} {r : ℝ} {x : KV 4}

theorem solo_lifts (h : RegularZ r (Function.uncurry u) (univ ×ˢ kTube))
    (hx : x ∈ kTube) {y} (hy : y ∈ kBall r x) :
    LiftsOn (fun θ => u θ y) Phase.haar.set := by
  have l := h.lifts
  rw [kThick_prod, kThick_univ] at l
  exact l.comp (.pair .id (.const y)) (fun _ _ => ⟨trivial, x, hx, hy⟩)

variable [ArcTheory] [IntegrationTheory] [TorusAPI.HaarTheory]

open WAction in
theorem jet_note (h : Joint u) (w : Lifts c) (hx : x ∈ kTube) :
    jet (note c u) x = take c (fun θ => jet (u θ) x) := by
  obtain ⟨r, h⟩ := h
  have e (i j) : Ensemble c (kBall r x) (fun θ y => u θ y i j)
      (fun y => note c u y i j) :=
    ⟨WideZ.disc .., fun θ => (solo h hx θ).linear (Matrix.entryLinearMap K K i j),
      fun _ hy => ((w.mono (subset_univ _)).smul ((solo_lifts h hx hy).entry i j)).integrableZ,
      fun _ _ => through c _ (Matrix.entryLinearMap K K i j).isLinear⟩
  refine Prod.ext ((through c (fun θ => jet (u θ) x) (f := fun z : Raw.MJ (Fin 4) K => z.1)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩).symm) (Prod.ext ?_ ?_)
  · funext l; ext i j
    rw [through c _ (f := fun z : Raw.MJ (Fin 4) K => z.2.1 l i j)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩]
    simp only [jet, Ext.EE.Spot.dm, Matrix.of_apply, Cal.D_zoom]
    exact ((e i j).dif (Pi.single l 1)).mean _ mem_kBall
  · funext l m; ext i j
    rw [through c _ (f := fun z : Raw.MJ (Fin 4) K => z.2.2 l m i j)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩]
    simp only [jet, Ext.EE.Spot.ddm, Ext.EE.Spot.dm, Matrix.of_apply, Cal.D_zoom]
    exact (((e i j).dif (Pi.single m 1)).dif (Pi.single l 1)).mean _ mem_kBall

open WAction in
theorem lin_note (h : Joint u) (w : Lifts c) (hx : x ∈ kTube) :
    lin (note c u) x = take c (fun θ => lin (u θ) x) := by
  unfold lin WAction.dS dT wjet
  rw [jet_note h w hx, through c _ (Raw.weight_linear ..), through c _ (Raw.dT_linear ..)]

section

open Cal

def crop (y : K) (v : V3 K) (i j : Fin 3) : Collar.M4 K →ₗ[K] K where
  toFun T :=
    (Collar.co y ^ 2 • ((frame y v)ᵀ * T * frame y v)) i.succ j.succ
  map_add' _ _ := by rw [mul_add, add_mul, smul_add]; rfl
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

theorem Ensemble.dot_iter {D : Set K} {f g} (h : Ensemble c D f g) (n : ℕ) :
    Ensemble c D (fun θ => Cal.dot^[n] (f θ)) (Cal.dot^[n] g) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply'] using! ih.dif 1

variable [ZoomTheory]

omit [ArcTheory] [IntegrationTheory] in
theorem crop_play (h : Joint u) (w : Lifts c)
    (t : K) (v : KS2) (i j : Fin 3) :
    ∃ p, Ensemble c (disc p (0:K)) (fun θ y => gamma (u θ) y t v.1 i j)
      (fun y => gamma (note c u) y t v.1 i j) := by
  obtain ⟨r, h⟩ := h
  have hx := wall_mem (t, v)
  have a : HolAt (fun y => pt y t v.1) 0 := niceAtV_zoom.mp (niceAt_pt zero_abs)
  have b : HolAt (fun y => frame y v.1) 0 :=
    niceAtM_zoom.mp (nice_frame (nice_proj ()) zero_abs (niceV.const v.1))
  have b' : HolAt (fun y : K => Collar.co y ^ 2) 0 := niceAt_zoom.mp (nice_co.pow 2)
  have R : NearZ 0 ((fun y => pt y t v.1) ⁻¹' kBall r (put t v.1)) := by
    have e := tendsto_pt (t := t) (w := v.1)
    rw [hoodAt_zoom, hood_zoom] at e
    exact e (show kBall r (put t v.1) ∈ nhdsZ _ from NearZ.disc ..)
  obtain ⟨p₀, j₀⟩ := (a.pair b).pair b'
  obtain ⟨p, hp⟩ := (NearZ.disc p₀ 0).inter R
  refine ⟨p, WideZ.disc .., ?_, ?_, fun y _ => through c _ (crop y v.1 i j).isLinear⟩
  · intro θ
    have e := j₀.mono (hp.trans inter_subset_left)
    have g := (solo h hx θ).comp e.fst.fst (fun _ hy => (hp hy).2)
    have f := e.fst.snd
    exact (e.snd.smul (((f.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap).mul g).mul f)).linear
      (Matrix.entryLinearMap K K i.succ j.succ)
  · intro y hy
    have l := (solo_lifts h hx (show pt y t v.1 ∈ _ from (hp hy).2)).linear (crop y v.1 i j)
    exact ((w.mono (subset_univ _)).smul l).integrableZ

theorem coef_note (h : Joint u) (w : Lifts c) (t : K) (v : KS2) (n : ℕ) :
    FG.coef n (note c u) t v.1 = take c (fun θ => FG.coef n (u θ) t v.1) := by
  ext i j
  rw [through c _ (f := fun z : Collar.M3 K => z i j) ⟨fun _ _ => rfl, fun _ _ => rfl⟩]
  obtain ⟨_, e⟩ := crop_play h w t v i j
  simp only [FG.coef, coeffM, Matrix.of_apply, Cal.coeff, (e.dot_iter n).mean 0 mem_kBall]
  exact through c _ (f := fun z : K => z / _) ⟨fun _ _ => add_div .., fun _ _ => mul_div_assoc ..⟩

end

section
omit [ArcTheory] [IntegrationTheory] [TorusAPI.HaarTheory]

variable {n : ℕ} {f : Phase → Matrix (Fin n) (Fin n) K}

theorem take_vec_zero {v} (h : ∀ θ, f θ *ᵥ v = 0) : take c f *ᵥ v = 0 :=
  (through c f (f := (· *ᵥ v)) ⟨fun _ _ => Matrix.add_mulVec ..,
    fun _ _ => Matrix.smul_mulVec ..⟩).trans (take_eq_zero _ h)

theorem take_symm (h : ∀ θ, (f θ).IsSymm) : (take c f).IsSymm :=
  (through c f (f := Matrix.transpose) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).trans
    (congrArg (take c) (funext h))

theorem take_trace_zero (h : ∀ θ, (f θ).trace = 0) : (take c f).trace = 0 :=
  (through c f (f := Matrix.trace) ⟨Matrix.trace_add, Matrix.trace_smul⟩).trans (take_eq_zero _ h)

end

variable [Cal.ZoomTheory] [GenericTheory]
variable {s : Strip} {p : WallTen} {k : ℝ}

theorem note_cast (h : Joint u) (w : Lifts c) (d : s.OK k) (b : Batch s 0 p u) :
    Cast 0 (note c p) (note c u) where
  smooth := smooth_note h w
  symm x hx := take_symm (fun θ => (b θ).symm x hx)
  rim := rim_of_trim d fun x hx j => take_vec_zero (fun θ => (b θ).trim x hx j)
  wall x := by
    have e := coef_note h w x.1 x.2 0
    simpa only [coef_zero, fun θ => (b θ).wall x] using! e
  interior x hx := by
    rw [Pi.zero_apply, smul_zero, lin_note h w ((kTube_iff x).mpr hx.le)]
    exact take_eq_zero _ fun θ => ((b θ).interior x hx).trans (smul_zero _)

omit [GenericTheory] in
theorem note_corner (h : Joint u) (w : Lifts c) (x) :
    cornerK (note c u) x = take c (fun θ => cornerK (u θ) x) := by
  rw [cornerK, coef_note h w]
  exact through c _ (f := atf x.2.1) ⟨SmoothBranching.ADS.atf_add _, SmoothBranching.ADS.atf_smul _⟩

theorem note_response (w : Lifts c) (d : s.OK k) {v} (h : Rings s 0 p u v) :
    Response 0 (note c p) (note c (rind v)) := by
  refine ⟨_, note_cast h.smooth w d h.cast, funext fun x => ?_⟩
  rw [jump, note_corner h.smooth w, note_corner h.smooth w, take_sub]
  exact congrArg (take c) (funext fun θ => congrFun (h.jump θ) x)

end Tuning

namespace Tuning

def weight (ν : Phase) (a : KC) (θ : Phase) : K :=
  2 * (a * (-ν).wave θ).re

theorem lifts_weight [TorusAPI.DotTheory] (ν : Phase) (a : KC) :
    Lifts (weight ν a) :=
  (LiftsOn.const _).mul ((LiftsOn.const _).mul (Phase.lifts_wave.comp
    (.pair (.const (-ν)) .id) (mapsTo_univ ..))).re

theorem note_signal (ν : Phase) (a : KC) (p : WallTen) (x) (i j) :
    note (weight ν a) p x i j = 2 * ((a • signalCoeff ν p) x i j).re := by
  let L : KC →ₗ[K] K :=
    { toFun := fun z => 2 * (a * z).re
      map_add' := fun _ _ => by rw [mul_add, KC.add_re, mul_add]
      map_smul' := fun r _ => by rw [mul_smul_comm, KC.smul_re, mul_left_comm]; rfl }
  rw [note, through _ _ (f := fun z : Collar.M3 K => z i j) (Matrix.entryLinearMap K K i j).isLinear]
  change take _ _ = L (Phase.coeff (fun θ => (p θ x i j : KC)) ν)
  rw [Phase.coeff, map_integralZ]
  refine integralZ_congr fun θ _ => ?_
  change (2 * (a * (-ν).wave θ).re) * _ = 2 * (a * ((-ν).wave θ * _)).re
  rw [← mul_assoc a, mul_assoc]
  congr 1
  simp

theorem wall_signal (ν : Phase) (a : KC) (p : WallTen) :
    a • signalCoeff ν p + wconj (a • signalCoeff ν p) =
      fun x => (note (weight ν a) p x).map KC.ofK := by
  funext x
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, note_signal, Pi.add_apply, Matrix.add_apply, wconj, Matrix.map_apply]
  exact KC.ext (by rw [KC.add_re, KC.conj_re, KC.ofK_re, two_mul])
    (by rw [KC.add_im, KC.conj_im, KC.ofK_im, add_neg_cancel])

end Tuning

section

open Tuning

variable [ArcTheory] [IntegrationTheory] [TorusAPI.DotTheory] [TorusAPI.HaarTheory]
  [Cal.ZoomTheory] [GenericTheory] [Collar.Theory] [FG.Theory] [Hyp.ZoomAPI]
  [SecNorm] [KDriveTheory]

theorem Rings.driveMatch {s : Strip} {k p u v}
    (h : Rings s 0 p u v) (d : s.OK k) (m : SignalW p) (ν : Phase) :
    DriveMatch qDrive (signalCoeff ν p) (signalCoeff ν (rind v)) := by
  intro a _ z hz wall
  have w := lifts_weight ν a
  obtain ⟨_, b, j⟩ := note_response w d h
  rw [wall_signal]
  refine KDriveTheory.formula _ (smooth_note (by rw [univ_prod_univ]; exact m.smooth) w)
    (fun x => ⟨⟨take_symm (fun θ => (m.atf θ x).1),
      take_trace_zero (fun θ => (m.atf θ x).2.2)⟩, take_vec_zero (fun θ => (m.atf θ x).2.1)⟩)
    (fun t v k hk => congrArg (take _) (funext fun θ => m.time θ t v k hk)) b.driven hz ?_
  intro t v
  refine (congrFun j (t, v)).trans ?_
  rw [Grav.kWallReal, wall]
  exact Matrix.ext fun i j => note_signal _ _ _ _ i j

theorem Plan.Signal.driveMatch [RingerTheory] [LinearTheory] [PhasePaletteTheory]
    {P : Plan} {k w p} (m : P.Signal k w p) (d : P.Valid k) (ν : Phase) :
    DriveMatch qDrive (signalCoeff ν p) (signalCoeff ν (Echo.peal P.s p)) :=
  (m.rings d .zero Compatible.zero).driveMatch d.strip m.signal ν

end

/-! ### Positive-shot norm

We measure a signal at each positive shot by the packet norm there.
This measures all possible nonzero coefficients: by the palette theorem
we can pass back from such a bound to price (losing a fixed amount).
-/

namespace Plan

structure Beam (P : Plan) where
  i : Site
  v : Word
  present : P.g.u i ≠ 0
  pos : (P.c i).Positive v

variable {P : Plan} {k w z : ℝ} {p : WallTen}

namespace Beam

variable (b : P.Beam)

def coeff := signalCoeff (Phase.single b.i b.v)

/-- The packet data. -/
abbrev packet (U) :=
  MarkPackets (P.g.q b.i) (P.g.u b.i) P.p U
    ((P.c b.i).row false b.v) ((P.c b.i).row (P.useExt b.i) b.v)

theorem mark [FaceWallTheory] (m : P.Signal k w p) (d : P.Valid k) :
    MarkTube (P.g.q b.i) (P.g.u b.i) P.p
      ((P.c b.i).row false b.v) ((P.c b.i).row (P.useExt b.i) b.v) (b.coeff p) :=
  m.markTube d b.present b.pos.1

omit [Block] [Loom] in
theorem many : 10 ^ 20 ≤ Jj := by
  unfold Jj
  have h : 10 ^ 20 ≤ (2 : ℕ)^4096 :=
    le_trans (by decide : 10 ^ 20 ≤ (2 : ℕ)^80)
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by decide : 80 ≤ (4096:ℕ)))
  have g : 10 ^ 20 ≤ Design.c 80 := h.trans ((Slot.base_step _).le.trans (c_start (by decide)))
  exact_mod_cast g

theorem packet_data [WallTheory] (d : P.Valid k) :
    ∃ U, 1 ≤ U ∧ U ≤ k ∧ b.packet U := by
  obtain ⟨U, e⟩ := exists_exact b.present
  have l := (d.reg.small b.i).le e.low
  refine ⟨U, by linarith only [l, many], neg_le_neg_iff.mp ((d.reg.lower b.i).le e.inv.low),
    mark_packets _ (by linarith only [d.tier.1])
      ⟨lt_of_le_of_ne (d.reg.nonneg _) (Ne.symm b.present), e, by linarith only [l, many, d.tier.2]⟩ ?_⟩
  have h := d.grid b.i b.present
  have f := h.basic.rowGood d.tier h.fits b.pos
  cases hu : P.useExt b.i
  · exact (f false).refl
  · have g := h.basic
    rw [((Bool.and_eq_true ..).mp hu).2] at g
    exact ⟨f _, f _, rfl, g.row_gap b.pos.1⟩

end Beam

def Level (P : Plan) (z : ℝ) (p : WallTen) : Prop :=
  ∀ b : P.Beam, Price z (wwnorm (b.coeff p))

variable [FaceWallTheory] [WallTheory]

theorem Signal.level (m : P.Signal k w p) : P.Level w p :=
  fun _ => wwnorm_price (m.face.regular_signalCoeff _).smoothZ
    (m.signal.price_signalCoeff m.price _)

theorem Signal.from_level (m : P.Signal k w p) (d : P.Valid k) (h : P.Level z p) :
    P.Signal k (z - 4 * k) p := by
  have hp (b : P.Beam) : Price (z - 3*k) (b.coeff p) := by
    obtain ⟨_, _, hk, e⟩ := b.packet_data d
    exact (e.pointwise (b.mark m d) (h b)).mono (by linarith only [hk])
  have raw : Price (z - 3*k - 2*Jj) p := by
    refine m.face.price_of_signalCoeff d ?_
    intro ν hn
    by_cases he : signalCoeff ν p = 0
    · rw [he]; exact Price.zero
    obtain ⟨i, v, hi, hv, -, rfl⟩ := m.shot d hn he
    rcases (d.grid i hi).basic.pos_or_neg hv with f|f
    · exact hp ⟨i, v, hi, f⟩
    · rw [show Phase.single i v = -Phase.single i (-v) by rw [Phase.single_neg, neg_neg],
        signalCoeff_neg_label]
      exact fun x j l => (hp ⟨i, -v, hi, f⟩ x j l).conj
  exact {m with price := raw.mono (by linarith only [d.lower, Beam.many])}

end Plan

/-! ### The leading response -/

namespace Tuning

variable {X R : Type} [Reps X R] {F : Family X}
  {P : Plan} {k w z : ℝ} {p : WallTen}

section
omit [Loom]

theorem even_dt {f} (h : wEven f) : wEven (wdt f) := by
  intro t v
  simp only [wdt, fun t => h t v]

variable [IntegrationTheory] [ArcTheory] {q u : K} {a U : ℝ} {s t : RayRow} {f : WallFn}

theorem dt_zero (pkt : MarkPackets q u a U s t) (m : MarkTube q u a s t f)
    (h : wEven f) (d : wdt f = 0) : f = 0 := by
  funext ⟨x, v⟩
  have r := pkt.regular m
  have l := r.lifts
  rw [kThick_univ] at l
  have e : (∫ᶻ _ in x..(x+K.pi), (0 : Matrix (Fin 3) (Fin 3) KC)) =
      f (x+K.pi, v) - f (x, v) := by
    refine integralZ_eq_sub (l.comp (.pair .id (.const v)) (mapsTo_univ ..)) (.const _) ?_
    intro y _
    have i : HolAt (fun z => f (z, v)) y :=
      ⟨_, (r.hol (y, v) trivial).comp (Hol.id.pair (.const v)) (fun _ hz => by
        rw [kBall_prod]; exact ⟨hz, mem_kBall⟩)⟩
    exact (show difZ (fun z => f (z, v)) y 1 = 0 from congrFun d (y, v)) ▸ i.hasDifZ 1
  rw [integralZ_zero, ← h (x+K.pi) v, m.parity, ← neg_add', ← two_smul K] at e
  exact (smul_eq_zero.mp (neg_eq_zero.mp e.symm)).resolve_left two_ne_zero

/-- With zero response packet the drive packet vanishes too. -/
theorem silent [WallTheory] (pkt : MarkPackets q u a U s t) (pos : 0 < U)
    (m : MarkTube q u a s t f) (h : wEven f)
    {c : ℝ} (hc : c ≠ 0) (r : PacketResponse q u U c f 0) : f = 0 := by
  apply dt_zero pkt m h
  apply dt_zero pkt (pkt.dt m) (even_dt h)
  apply dt_zero pkt (pkt.dt (pkt.dt m)) (even_dt (even_dt h))
  have t := pkt.dt (pkt.dt (pkt.dt m))
  have z : wwnorm (wdt (wdt (wdt f))) = 0 := by
    by_contra g
    obtain ⟨p, e⟩ := exists_exact g
    have j := r.leading e.price
    rw [zero_sub, ← neg_smul, wwnorm_smul _ (pkt.regular t).smoothZ] at j
    have l := j.le (((ExactPrice.real (responseCoeff_ne_zero hc)).neg.abs.mul e).low)
    linarith only [l, pos]
  refine zero_of_price fun p => ?_
  exact (pkt.pointwise t (a := p + 3 * U) (z.symm ▸ Price.zero)).mono (by linarith only)

end

variable [SecNorm]

def lever : K := -(K.real (responseCoeff qDrive))⁻¹

def pluck (p : WallTen) := wPrim (wPrim (wPrim (lever • p)))

theorem pluck_sync {q : WallTen} {θ φ} (e : p θ = q φ) :
    pluck p θ = pluck q φ :=
  wPrim_congr (wPrim_congr (wPrim_congr (congrArg (lever • ·) e)))

omit [Loom] in
theorem scale : ExactPrice 0 (K.real (responseCoeff qDrive)) :=
  ExactPrice.real (responseCoeff_ne_zero SecNorm.ne)

omit [Loom] in
theorem lever_price : Price 0 lever :=
  scale.inv.neg.price.mono (by rw [neg_zero])

variable [PhasePaletteTheory] [FaceWallTheory]

theorem pluck_family (d : F.Valid) {q} (m : F.Signal w q) :
    F.Signal w (fun a => pluck (q a)) :=
  ((((m.const_smul lever_price).mono (by rw [zero_add])).wPrim d).wPrim d).wPrim d

theorem pluck_plan (d : P.Valid k) (m : P.Signal k w p) :
    P.Signal k w (pluck p) :=
  (pluck_family (Family.valid_singleton.mpr d) m.single).eval () (mem_univ _)

omit [PhasePaletteTheory] [SecNorm] in
theorem wdt_prim (d : P.Valid k) (m : P.Signal k w p) (ν) :
    wdt (signalCoeff ν (wPrim p)) = signalCoeff ν p := by
  rw [← (m.wPrim d).signal.signalCoeff_wTime, m.signal.wTime_wPrim]

theorem pluck_dt (d : P.Valid k) (m : P.Signal k w p) (ν) :
    wdt (wdt (wdt (signalCoeff ν (pluck p)))) = lever • signalCoeff ν p := by
  have i := (m.single.const_smul lever_price).eval () (mem_univ _)
  change P.Signal k _ (lever • p) at i
  rw [pluck, wdt_prim d ((i.wPrim d).wPrim d), wdt_prim d (i.wPrim d), wdt_prim d i,
    signalCoeff_smul]

variable [RingerTheory] [ArcTheory] [IntegrationTheory] [TorusAPI.DotTheory] [TorusAPI.HaarTheory]
  [Cal.ZoomTheory] [GenericTheory] [Collar.Theory] [FG.Theory] [Hyp.ZoomAPI]
  [KDriveTheory] [LinearTheory] [WallTheory]

theorem drive_ker (d : P.Valid k) (m : P.Signal k w p) (hz : peal P.s p = 0) : p = 0 := by
  have s (b : P.Beam) : b.coeff p = 0 := by
    obtain ⟨_, h, -, e⟩ := b.packet_data d
    have r := e.response SecNorm.ne (b.mark m d) (b.mark (m.peal d) d) (m.driveMatch d _)
    rw [hz, show b.coeff 0 = 0 from signalCoeff_zero _] at r
    exact silent e (one_pos.trans_le h) (b.mark m d) (m.signal.wEven _) SecNorm.ne r
  have l z : P.Level z p :=
    fun b => wwnorm_price (m.face.regular_signalCoeff _).smoothZ
      (show Price z (b.coeff p) by rw [s]; exact Price.zero)
  exact zero_of_price fun z => ((m.from_level d (l (z+4*k))).mono (by linarith only)).price

theorem pluck_gain (d : P.Valid k) (m : P.Signal k w p) (h : P.Level z p) :
    P.Level (z+1) (peal P.s (pluck p) + p) := by
  intro b
  obtain ⟨_, l, -, e⟩ := b.packet_data d
  have n := pluck_plan d m
  have r := e.response SecNorm.ne (b.mark n d) (b.mark (n.peal d) d) (n.driveMatch d _)
  have k : wdt (wdt (wdt (b.coeff (pluck p)))) = lever • b.coeff p := pluck_dt d m _
  have j := r.leading (a := z) (by
    rw [k, wwnorm_smul _ (e.regular (b.mark m d)).smoothZ]
    exact (lever_price.abs.mul (h b)).mono (by rw [zero_add]))
  rw [k, lever, neg_smul, smul_neg, smul_inv_smul₀ scale.ne_zero, sub_neg_eq_add] at j
  rw [Plan.Beam.coeff, signalCoeff_add]
  exact j.mono (by linarith only [l])

end Tuning

/-! ### Taking the limit -/

open Filter

section

variable {A : Type} [AddCommGroup A] [Prices A] {f : ℕ → A} {w : ℝ}

def harvest (f : ℕ → A) : A :=
  Classical.epsilon (Convs f)

def Ripe (w : ℝ) (f : ℕ → A) : Prop :=
  ∀ n : ℕ, Price (w+n) (f (n+1) - f n)

omit [Request] [Design] [Block] [Loom]

theorem plenty (w z : ℝ) : ∃ n : ℕ, z ≤ w+n :=
  let ⟨n, h⟩ := exists_nat_gt (z-w)
  ⟨n, by linarith only [h]⟩

variable [PriceGroup A]

theorem Ripe.further (h : Ripe w f) {n i : ℕ} (hi : n ≤ i) :
    Price (w+(n:ℝ)) (f i - f n) := by
  induction i, hi using Nat.le_induction with
  | base => rw [sub_self]; exact Price.zero
  | succ i hi ih =>
    rw [← sub_add_sub_cancel (f _) (f i) (f n)]
    exact ((h i).mono (add_le_add (le_refl w) (Nat.cast_le.mpr hi))).add ih

variable [PriceComplete A]

theorem Ripe.convs (h : Ripe w f) : Convs f (harvest f) := by
  refine Classical.epsilon_spec (PriceCauchy.complete ?_)
  intro z
  obtain ⟨n, hn⟩ := plenty w z
  refine ⟨n, fun i hi j hj => ?_⟩
  simpa only [sub_sub_sub_cancel_right] using ((h.further hi).sub (h.further hj)).mono hn

theorem Ripe.error (h : Ripe w f) (n : ℕ) : Price (w+n) (f n - harvest f) := by
  obtain ⟨_, hi, e⟩ := ((eventually_ge_atTop n).and (h.convs (w+n))).exists
  simpa only [sub_sub_sub_cancel_left] using e.sub (h.further hi)

omit [PriceComplete A] in
theorem lim_eq {g : ℕ → A} {x y} (a : LimZ atTop f x) (b : LimZ atTop g y)
    (e : ∀ n, f n = g n) : x = y :=
  a.uniq ((funext e).symm ▸ b)

end

omit [Loom] in
theorem symm_lim {n : ℕ} {f : ℕ → Matrix (Fin n) (Fin n) K} {x}
    (a : LimZ atTop f x) (e : ∀ k, (f k).IsSymm) : x.IsSymm :=
  lim_eq (a.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap) a e

def harvestW (f : ℕ → WallTen) : WallTen :=
  fun θ x => harvest (fun n => f n θ x)

theorem signal_lim {f : ℕ → WallTen} {p} (m : ∀ n, SignalW (f n))
    (l : ∀ θ x, LimZ atTop (fun n => f n θ x) (p θ x)) (g : SmoothW p) :
    SignalW p where
  toSmoothW := g
  atf θ x :=
    ⟨symm_lim (l θ x) (fun n => ((m n).atf θ x).1),
     lim_eq ((l θ x).linear (IsLinearMap.mk' (· *ᵥ x.2.1)
        ⟨fun _ _ => Matrix.add_mulVec .., fun _ _ => Matrix.smul_mulVec ..⟩))
        (.const 0) (fun n => ((m n).atf θ x).2.1),
     lim_eq ((l θ x).linear (Matrix.traceLinearMap _ K K))
        (.const 0) (fun n => ((m n).atf θ x).2.2)⟩
  odd θ t v := lim_eq (l _ _) (l _ _).neg (fun n => (m n).odd θ t v)
  deck θ t v := lim_eq (l _ _) (l _ _) (fun n => (m n).deck θ t v)
  invt θ t v := lim_eq (l _ _) (l _ _) (fun n => (m n).invt θ t v)

variable {X R : Type} [Reps X R] {F : Family X} {P : Plan} {k w z : ℝ}

theorem Family.Signal.harvest [PhasePaletteTheory] {p : X → ℕ → WallTen}
    (m : ∀ n, F.Signal w (fun a => p a n)) (d : F.Valid)
    (h : ∀ a ∈ F.dom, ∀ θ x, Ripe z (fun n => p a n θ x)) :
    F.Signal w (fun a => harvestW (p a)) := by
  have f : F.Face w (fun a => harvestW (p a)) :=
    Face.limit d (fun v =>
      let ⟨n, e⟩ := plenty z v
      ⟨_, (m n).face, fun a ha θ x => ((h a ha θ x).error n).mono e⟩)
  exact ⟨fun a ha => signal_lim (fun n => (m n).signal a ha)
    (fun _ _ => (h a ha _ _).convs.limZ) (f.face a ha).smoothW, f⟩

theorem Family.Signal.reprice {p} (m : F.Signal w p)
    (h : ∀ a ∈ F.dom, Price z (p a)) : F.Signal z p :=
  ⟨m.signal, m.face.reprice h⟩

namespace Tuning

variable [SecNorm] [RingerTheory]

def miss (s : Strip) (t p : WallTen) := peal s p - t

def play (s : Strip) (t : WallTen) : ℕ → WallTen
  | 0 => 0
  | n+1 => play s t n + pluck (miss s t (play s t n))

def tune (s : Strip) (t : WallTen) := harvestW (play s t)

theorem tune_sync {s : Strip} {t t' : WallTen} {θ φ} (e : t θ = t' φ) :
    tune s t θ = tune s t' φ := by
  have h n : play s t n θ = play s t' n φ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [play, play, Pi.add_apply, Pi.add_apply, ih]
      refine congrArg (_ + ·) ?_
      apply pluck_sync
      rw [miss, miss, Pi.sub_apply, Pi.sub_apply, peal_sync ih, e]
  exact funext fun x => congrArg harvest (funext fun n => congrFun (h n) x)

variable [PhasePaletteTheory] [FaceWallTheory] [Ward.CurlbackTheory] [TT.KTheory]
variable [ArcTheory] [IntegrationTheory] [TorusAPI.DotTheory] [TorusAPI.HaarTheory]
  [Cal.ZoomTheory] [GenericTheory] [Collar.Theory] [FG.Theory] [Hyp.ZoomAPI]
  [KDriveTheory] [LinearTheory] [WallTheory]

/-- Each step gains one in the positive-shot estimate. -/
theorem performance {t} (d : F.Valid) (m : F.Signal w t) (n : ℕ) :
    let p a := play (F.strip a) (t a) n
    let q a := miss (F.strip a) (t a) (p a)
    F.Signal (w - 4*F.k) p ∧
      F.Signal (w+n - 4*F.k) q ∧
      ∀ a ∈ F.dom, (F.plan a).Level (w+n) (q a) := by
  have k := d.cold.cost
  induction n with
  | zero =>
    intro p q
    rw [Nat.cast_zero, add_zero]
    have p₀ : F.Signal w p := .zero
    have q₀ := (p₀.peal d).sub (m.mono (by linarith only [k]))
    have raw : F.Signal w q :=
      q₀.reprice (fun a ha => by
        change Price w (peal (F.plan a).s 0 - t a)
        rw [Plan.peal_zero (d.plan a ha), zero_sub]
        exact (show Price w (t a) from (m.eval a ha).price).neg)
    exact ⟨p₀.mono (by linarith only [k]), raw.mono (by linarith only [k]),
      fun a ha => (raw.eval a ha).level⟩
  | succ n ih =>
    let p a := play (F.strip a) (t a) n
    let q a := miss (F.strip a) (t a) (p a)
    intro p' q'
    have hp : F.Signal _ p := ih.1
    have hq : F.Signal _ q := ih.2.1
    have epi : p' = p + (fun a => pluck (q a)) := funext fun a => by
      dsimp only [p']
      rw [play]
      rfl
    have hp' : F.Signal (w - 4*F.k) p' :=
      epi.symm ▸ hp.add ((pluck_family d hq).mono (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
    have raw : F.Signal _ q' := (hp'.peal d).sub (m.mono (by linarith only [k]))
    have gain a (ha : a ∈ F.dom) : (F.plan a).Level (w+(n+1:ℕ)) (q' a) := by
      have e : p' a - p a = pluck (q a) := by rw [epi, Pi.add_apply, add_sub_cancel_left]
      have j := pluck_gain (d.plan a ha) (hq.eval a ha) (ih.2.2 a ha)
      rw [← e, Plan.peal_sub (d.plan a ha) (hp'.eval a ha) (hp.eval a ha)] at j
      have k' : peal (F.plan a).s (p' a) - peal (F.plan a).s (p a) + q a = q' a :=
        sub_add_sub_cancel ..
      rw [k'] at j
      rwa [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact ⟨hp', raw.reprice (fun a ha => ((raw.eval a ha).from_level
      (d.plan a ha) (gain a ha)).price), gain⟩

theorem tuned {t} (d : F.Valid) (m : F.Signal w t) :
    F.Signal (w - 4*F.k) (fun a => tune (F.strip a) (t a)) ∧
      ∀ a ∈ F.dom, peal (F.strip a) (tune (F.strip a) (t a)) = t a := by
  let p a := play (F.strip a) (t a)
  have r a (ha : a ∈ F.dom) θ x : Ripe (w-4*F.k) (fun n => p a n θ x) := by
    intro n
    dsimp only [p]
    rw [play, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
    exact (((pluck_family d (performance d m n).2.1).eval a ha).price θ x).mono (by linarith only)
  have h := Family.Signal.harvest (p := p) (fun n => (performance d m n).1) d r
  refine ⟨h, ?_⟩
  intro a ha
  have hp := h.eval a ha
  let s := (F.plan a).s
  change peal s (harvestW (p a)) = t a
  refine eq_of_price (fun z => ?_)
  obtain ⟨n, e⟩ := plenty (w-4*F.k) (z + 5000*F.k)
  have hn := (performance d m n).1.eval a ha
  have g := hn.sub hp
  have pr := ({g with price := fun θ x => (r a ha θ x).error n} :
    (F.plan a).Signal F.k _ (p a n - harvestW (p a))).peal (d.plan a ha)
  rw [Plan.peal_sub (d.plan a ha) hn hp] at pr
  have e1 : Price z (peal s (p a n) - peal s (harvestW (p a))) :=
    (pr.mono (by linarith only [e])).price
  have e2 : Price z (peal s (p a n) - t a) :=
    (((performance d m n).2.1.eval a ha).mono (by linarith only [e, d.cold.cost])).price
  simpa only [sub_sub_sub_cancel_left] using e2.sub e1

end Tuning

/-- Inversion of the linear driving obstruction (on palette signals). -/
class TuneTheory [SecNorm] [RingerTheory] : Prop where
  tuned {X R : Type} [Reps X R] {F : Family X} {w t} :
    F.Valid → F.Signal w t →
    F.Signal (w - 4*F.k) (fun a => Tuning.tune (F.strip a) (t a)) ∧
      ∀ a ∈ F.dom, peal (F.strip a) (Tuning.tune (F.strip a) (t a)) = t a

  silent {P : Plan} {k w p} :
    P.Valid k → P.Signal k w p → peal P.s p = 0 → p = 0

  pairing {P : Plan} {k w p} :
    P.Signal k w p → P.Valid k → ∀ ν,
    DriveMatch qDrive (signalCoeff ν p) (signalCoeff ν (peal P.s p))

theorem makeTune [SecNorm] [PhasePaletteTheory] [FaceWallTheory] [CurlbackTheory] [TT.KTheory]
    [RingerTheory] [ArcTheory] [IntegrationTheory] [TorusAPI.DotTheory] [TorusAPI.HaarTheory]
    [Cal.ZoomTheory] [GenericTheory] [Collar.Theory] [FG.Theory] [Hyp.ZoomAPI]
    [KDriveTheory] [LinearTheory] [WallTheory] :
    TuneTheory where
  tuned := Tuning.tuned
  silent := Tuning.drive_ker
  pairing := Plan.Signal.driveMatch

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.makeTune

end

/-!
## Linear fill at the empty background

We now assemble the empty-space fill theory needed for the nonlinear
proof (`EmptyTheory`). Speed here is also zero. ADS qecho.

* A source is first made compatible using the tractor correction.
* To solve for a compatible source, cancel the obstruction by choosing
  wall drive; we then have a periodic solution. Adjust momentum by
  adding a free periodic solution, obtained as an increment.
* Twice in this construction, we use inversion of the obstruction operator
  for pure driving (`peal`). Its injectivity gives control of the drive.
* We also get pure gauge for the fill kernel (zero drive and linear
  momentum, hence corner zero, implying vanishing linearized Weyl;
  now use gauge recovery).

For the sector (deck and inversion) conditions, it is convenient to
project the corrections and solutions at a few of the steps.
-/

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

/-- Divergence at the unperturbed background. -/
abbrev stillD := divB 0 (bgT 0)

/-- The drive-independent part of the linear fill problem:
prescribing source and momentum. We include approximate compatibility. -/
structure Repairs (k : ℝ) (c : Cargo) (h : LabTen) : Prop where
  clean : CleanVar 0 (bgT 0) h
  mom : dmom 0 (bgT 0) h = c.2
  price {e} : PriceT e (stillD c.1) →
    PriceT (e - 1008*k) (linRes 0 (bgT 0) h - c.1)

/-- The empty fill solver. -/
class EmptyTheory where
  repair : Strip → Cargo → LabTen
  works {X R : Type} [Reps X R] {F : Family X} {w c} : F.Valid → F.Load w c →
    F.Variation 0 (w - 20000*F.k) (fun a => repair (F.strip a) (c a))
  laws {P : Plan} {k w c} : P.Valid k → P.Load k w c → Repairs k c (repair P.s c)
  sync {s σ τ r c d} : Relation σ τ r → MatchC r c d →
    MatchT r (repair s c) (repair s d)
  drive {P : Plan} {k w h} : P.Valid k → P.Variation k 0 w h →
    Jacobi 0 (bgT 0) h → dDrive 0 h = 0
  kernel {P : Plan} {k w h} : P.Valid k → P.Ghost k 0 (bgT 0) w h →
    ∃ Y, P.Gauge k (w - 1006*k) Y ∧ SameT (shift 0 (bgT 0) Y) h

export EmptyTheory (repair)

/-! ### Projection to the sector -/

variable {s : Strip} {k w : ℝ}

section

variable {A : Type} [AddCommGroup A] [Module K A]

def splitPair (a b : A) : A := (2:K)⁻¹ • (a+b)

omit [Loom] in
theorem split_self (a : A) : splitPair a a = a := by
  rw [splitPair, ← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]

omit [Loom] in
theorem split_swap (a b : A) : splitPair a b = splitPair b a :=
  congrArg _ (add_comm a b)

namespace Wrist

def act (M : Wrist → A → A) (b : Wrist) (u : TField A) : TField A :=
  fun θ x => M b (u (θ + b.delta) (b.symmetry.pos x))

variable (M : Wrist → A → A) (t : ∀ a, M tick a = a)

include t in
omit [AddCommGroup A] [Module K A] in
theorem act_tick (u : TField A) (θ y v) :
    act M tick u θ (ktx y v) = u (θ+Phase.deck) (ktx (y+K.pi) v) := by
  rw [act, t, symmetry, Bounce.tick_pos]; rfl

omit [AddCommGroup A] [Module K A] in
theorem act_flip (u : TField A) (θ y v) :
    act M flip u θ (ktx y v) = M flip (u θ (ktx y (-v))) := by
  rw [act, symmetry, Bounce.flip_pos, delta, add_zero]

include t in
theorem sector (i : ∀ a, M flip (M flip a) = a)
    (c : ∀ a b, M flip (splitPair a b) = splitPair (M flip a) (M flip b))
    {u} (p : PerT u kTube) :
    let h := splitPair u (act M tick u)
    let q := splitPair h (act M flip h)
    ∀ b, SameT q (act M b q) := by
  intro h q
  have a θ y v : h θ (ktx y v) =
      splitPair (u θ (ktx y v)) (u (θ+Phase.deck) (ktx (y+K.pi) v)) := by
    rw [← act_tick M t u]; rfl
  have d : DeckT h kTube := by
    intro θ y v hx
    have e := p.time (θ+Phase.deck+Phase.deck) _ _ hx 1 IntK.one
    rw [mul_one] at e
    rw [a, a, add_assoc y, ← two_mul, e, (p.phase _ hx).deck_twice]
    exact split_swap ..
  have l θ y v : q θ (ktx y v) =
      splitPair (h θ (ktx y v)) (M flip (h θ (ktx y (-v)))) := by
    rw [← act_flip M h]; rfl
  intro b θ x
  rw [← ktx_ksp x]
  intro hx
  cases b
  · rw [act_tick M t, l, l, d _ _ _ hx, d _ _ _ (Bounce.neg_tube hx)]
  · rw [act_flip, l, l, c, i, neg_neg]
    exact split_swap ..

end Wrist
end

namespace Wrist

open scoped Matrix

def foldT (b : Wrist) (h : LabTen) := splitPair h (b.ten h)
def foldV (b : Wrist) (Y : TField (KV 4)) := splitPair Y (b.vec Y)

def comb (h : LabTen) := flip.foldT (tick.foldT h)
def combV (Y : TField (KV 4)) := flip.foldV (tick.foldV Y)

theorem comb_sector {h : LabTen} (p : PerT h kTube) :
    DeckT (comb h) kTube ∧ InvtT (comb h) kTube :=
  ten_fixed_iff.mp (sector (fun b H => b.symmetry.mat K * H * b.symmetry.mat K)
    (fun _ => by rw [symmetry, Bounce.tick_mat, one_mul, mul_one])
    (fun _ => by
      rw [← mul_assoc, ← mul_assoc, Bounce.mat_sq, one_mul, mul_assoc, Bounce.mat_sq, mul_one])
    (fun _ _ => by simp [splitPair, mul_add, add_mul]) p)

theorem combV_sector {Y : TField (KV 4)} (p : PerT Y kTube) :
    ∀ b : Wrist, SameT (combV Y) (b.vec (combV Y)) :=
  sector (fun b a => b.symmetry.mat K *ᵥ a)
    (fun _ => by rw [symmetry, Bounce.tick_mat, Matrix.one_mulVec])
    (fun _ => by rw [Matrix.mulVec_mulVec, Bounce.mat_sq, Matrix.one_mulVec])
    (fun _ _ => by rw [splitPair, Matrix.mulVec_smul, Matrix.mulVec_add]; rfl) p

variable (b : Wrist)

theorem sync {σ τ r θ φ} (e : Relation σ τ r) (h : r θ φ) :
    r (θ + b.delta) (φ + b.delta) := by
  cases b
  · exact e.deck h
  · rwa [delta, add_zero, add_zero]

omit [Loom] in
theorem collar (d : s.OK k) (x) (h : s.Collar x) : s.Collar (b.symmetry.pos x) := by
  rw [Strip.Collar, show kZ (b.symmetry.pos x) = _ from b.symmetry.z_pos x,
    Bounce.pos, Collar.put_zero]
  have e := d.lip (x 0 + b.symmetry.time - K.pi / 2) (x 0 - K.pi / 2)
  have z : K.sin b.symmetry.time = 0 := by cases b; exact K.sin_pi; exact K.sin_zero
  rw [sub_sub_sub_cancel_right, add_sub_cancel_left, z, abs_zero, mul_zero] at e
  rw [sub_eq_zero.mp (abs_eq_zero.mp (e.antisymm (abs_nonneg _)))]
  exact h

omit [Loom] in
theorem price_sign (i) : Price 0 (b.symmetry.sign K i) := by
  cases i using Fin.cases
  · exact Price.one
  · rw [Bounce.sign, Collar.put_succ, Bounce.parity]
    split; exact Price.one.neg; exact Price.one

end Wrist

variable {X R : Type} [Reps X R] {F : Family X}

namespace Family.Bulk

variable [PhasePaletteTheory]

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {u v : X → TField A}

theorem split_pair (h : F.Bulk w u) (j : F.Bulk w v) :
    F.Bulk w (fun a => splitPair (u a) (v a)) := by
  have p : Price 0 ((2:K)⁻¹) := by simpa [← one_add_one_eq_two] using Price.real ((1+1)⁻¹)
  exact ((h.add j).const_smul p).mono (by rw [zero_add])

theorem turn_wrist [PaletteTheory] (h : F.Bulk w u) (d : F.Valid) (b : Wrist) :
    F.Bulk w (fun a θ x => u a (θ + b.delta) (b.symmetry.pos x)) := by
  have j := h.shift_const d b.delta
  cases b
  · have e x : Wrist.tick.symmetry.pos x = ktx (x 0 + K.pi) (ksp x) :=
      (congrArg _ (ktx_ksp x).symm).trans (Bounce.tick_pos ..)
    simp only [e]
    exact j.shift_time d K.sin_pi
  · have e x : Wrist.flip.symmetry.pos x = ktx (x 0) (-ksp x) :=
      (congrArg _ (ktx_ksp x).symm).trans (Bounce.flip_pos ..)
    simp only [e]
    exact j.inversion d

end

variable [PaletteTheory] {u : X → LabTen} {Y : X → TField (KV 4)}

theorem wrist (h : F.Bulk w u) (d : F.Valid) (b : Wrist) :
    F.Bulk w (fun a => b.ten (u a)) := by
  refine matrix fun i j => ?_
  simp only [Wrist.ten, Bounce.ten_apply]
  exact (((h.entry i j).turn_wrist d b).const_smul
    ((b.price_sign i).mul (b.price_sign j))).mono (by simp)

theorem wristV (h : F.Bulk w Y) (d : F.Valid) (b : Wrist) :
    F.Bulk w (fun a => b.vec (Y a)) := by
  refine pi fun i => ?_
  simp only [Wrist.vec, Bounce.vec_apply]
  exact (((h.apply i).turn_wrist d b).const_smul (b.price_sign i)).mono (by simp)

theorem foldT (h : F.Bulk w u) (d : F.Valid) (b : Wrist) :
    F.Bulk w (fun a => b.foldT (u a)) :=
  h.split_pair (h.wrist d b)

theorem comb (h : F.Bulk w u) (d : F.Valid) :
    F.Bulk w (fun a => Wrist.comb (u a)) :=
  (h.foldT d _).foldT d _

end Family.Bulk

open Wrist

variable {σ τ : Speed} {r : Phase → Phase → Prop} {f g : LabTen}

/-- Agreement at phases, including outside the tube. -/
def Full (r : Phase → Phase → Prop) (u v : LabTen) : Prop :=
  ∀ ⦃θ φ⦄, r θ φ → u θ = v φ

theorem Full.fold (e : Full r f g) (d : Relation σ τ r) (b : Wrist) :
    Full r (b.foldT f) (b.foldT g) := by
  intro θ φ h
  simp only [foldT, splitPair, Pi.smul_apply, Pi.add_apply, ten, e h, e (b.sync d h)]

theorem Full.comb (e : Full r f g) (d : Relation σ τ r) : Full r (comb f) (comb g) :=
  (e.fold d _).fold d _

theorem Full.matchT (e : Full r f g) : MatchT r f g :=
  fun _ _ h x _ => congrFun (e h) x

/-! ### Correcting the source -/

namespace Dock

def Heads (f h : LabTen) : Prop := ∀ θ, Tow.Yanks (Diverge (f θ)) (h θ)

section
variable [Cal.ZoomTheory] [Collar.Theory] [KmanTheory] {h : LabTen}

omit [KmanTheory] in
theorem bounce (a : SmoothT f kTube) (b : Wrist) (θ x) (hx : x ∈ kTube) :
    Diverge (b.ten f θ) x = b.symmetry.vec (Diverge (f (θ+b.delta))) x :=
  b.symmetry.divB_base (disk_nice (smooth_fixed a _) (b.symmetry.pos_tube hx))

theorem Heads.fold (i : Heads f h) (d : ReadyF f) (a : SmoothT f kTube)
    (n : SmoothT h kTube) (b : Wrist) :
    Heads f (b.foldT h) := by
  intro θ x hx
  obtain ⟨s, e⟩ := i θ x hx
  obtain ⟨u, l⟩ := i (θ+b.delta) _ (b.symmetry.pos_tube hx)
  refine ⟨(s.add (b.symmetry.symm_ten u)).smul (2:K)⁻¹, ?_⟩
  have j : Diverge (b.ten h θ) x = Diverge (f θ) x := by
    rw [diverge_eq (g := b.ten f θ) (smooth_fixed a _) (b.symmetry.smooth_ten (smooth_fixed a _))
        ((b.ready_fixed d).eqOn θ) hx, bounce a b θ x hx, bounce n b θ x hx,
        Bounce.vec, l]
    rfl
  have p := disk_nice (smooth_fixed n θ) hx
  have q : Cal.niceM (b.ten h θ) x :=
    disk_nice (b.symmetry.smooth_ten (smooth_fixed n _)) hx
  refine (divB_const_smul (2:K)⁻¹ (p.add q)).trans ?_
  unfold Diverge at *
  rw [divB_add p q, e, j]
  exact split_self _

end

variable [GaugeTheory]

def rescue (s : Strip) (f : LabTen) : LabTen :=
  comb (fun θ => Tow.tow s (Diverge (cloak f θ)))

def fix (s : Strip) (f : LabTen) : LabTen :=
  f - rescue s f

theorem fix_sync (e : MatchT r f g) (d : Relation σ τ r) :
    MatchT r (fix s f) (fix s g) := by
  refine e.sub (show MatchT r (rescue s f) (rescue s g) from ?_)
  unfold rescue
  apply Full.matchT
  refine Full.comb ?_ d
  exact fun _ _ h => congrArg (fun z => Tow.tow s (Diverge z)) (cloak_congr (e h))

variable [Cal.ZoomTheory] [Hyp.ZoomAPI] [Hyp.API] [PaletteTheory] [PhasePaletteTheory]
    [KmanTheory] [ElemTheory] [ArcTheory] [TractorTheory] [Collar.Theory]
    {u : X → LabTen}

theorem rescue_ok (d : F.Valid) (a : F.Source w u) {e}
    (p : ∀ z ∈ F.dom, PriceT e (stillD (u z))) :
    F.Source (e - 1008 * F.k) (fun z => rescue (F.strip z) (u z)) ∧
      ∀ z ∈ F.dom, Heads (u z) (rescue (F.strip z) (u z)) := by
  have b := a.bulk.cloak d
  have l z (hz : z ∈ F.dom) θ := diverge_eq (smooth_fixed (b.bulk z hz).smoothT θ)
    (smooth_fixed (a.bulk.bulk z hz).smoothT θ) ((cloak_same _).eqOn θ)
  obtain ⟨t, j⟩ := Tow.works d ((b.diverge d).reprice (w' := e) (fun z hz θ x hx => by
    rw [l z hz θ hx, ← divB_plain]; exact p z hz θ x hx)) (fun _ _ _ => Tow.allowed _)
  have q z (hz : z ∈ F.dom) : Heads (u z) (rescue (F.strip z) (u z)) := by
    have c := a.ready z hz
    have m := (a.bulk.bulk z hz).smoothT
    refine Heads.fold (Heads.fold ?_ c m (t.bulk z hz).smoothT tick) c m
      ((t.foldT d tick).bulk z hz).smoothT flip
    intro θ x hx
    rw [← l z hz θ hx]
    exact j z hz θ x hx
  refine ⟨⟨?_, t.comb d⟩, q⟩
  intro z hz
  have b := comb_sector (t.bulk z hz).smoothT.toPerT
  exact ⟨fun θ x hx => (q z hz θ x hx).1, b.1, b.2⟩

theorem fix_ok [LinearTheory] (d : F.Valid) (a : F.Source w u) :
    F.Source (w - 1010*F.k) (fun z => fix (F.strip z) (u z)) ∧
      ∀ z ∈ F.dom, Compatible (fix (F.strip z) (u z)) := by
  obtain ⟨t, j⟩ := rescue_ok d a (e := w-2*F.k) (fun z hz θ x hx => by
    rw [stillD, divB_plain]; exact (a.bulk.diverge d).price z hz θ x hx)
  refine ⟨(a.mono (by linarith only [d.cold.cost])).sub (t.mono (by linarith only)), ?_⟩
  intro z hz θ x hx
  rw [fix, (divB_linear _ _ θ hx).sub (a.bulk.bulk z hz).smoothT (t.bulk.bulk z hz).smoothT,
    divB_plain, divB_plain, (j z hz θ x hx).2, sub_self]; rfl

theorem fix_price {P : Plan} (d : P.Valid k) (a : P.Source k w f) {e} (p : PriceT e (stillD f)) :
    PriceT (e - 1008*k) (fix P.s f - f) := by
  rw [fix, sub_right_comm, sub_self, zero_sub]
  exact ((rescue_ok (Family.valid_singleton.mpr d) a.single (fun _ _ => p)).1.eval
    () (Set.mem_univ _)).price.neg

end Dock

/-! ### Projection of solutions -/

section

variable [Cal.ZoomTheory] [Collar.Theory] [WAction.Theory]
  {p q : WallTen} {h : LabTen}

theorem Batch.wrist (a : Batch s f p h) (d : ReadyF f) (m : SignalW p)
    (ok : s.OK k) (b : Wrist) :
    Batch s f p (b.ten h) := by
  rw [← b.signal_fixed m]
  exact fun θ => ((a _).bounce b.symmetry (b.collar ok)).congr
    ((b.ready_fixed d).symm.eqOn θ)

theorem Batch.foldT (a : Batch s f p h) (d : ReadyF f) (m : SignalW p)
    (ok : s.OK k) (b : Wrist) :
    Batch s f p (b.foldT h) := by
  intro θ
  have v := ((a θ).add (a.wrist d m ok b θ)).smul (2:K)⁻¹
  rw [show (2:K)⁻¹ • (f θ + f θ) = _ from split_self _,
      show (2:K)⁻¹ • (p θ + p θ) = _ from split_self _] at v
  exact v

theorem Batch.fold_corner (a : Batch s f p h) (d : ReadyF f) (m : SignalW p)
    (ok : s.OK k) (e : rind h = q) (n : SignalW q) (b : Wrist) : rind (b.foldT h) = q := by
  have z : rind (b.ten h) = q := by rw [Wrist.rind, e, b.signal_fixed n]
  funext θ
  have i := (a θ).smooth
  have j := (a.wrist d m ok b θ).smooth
  change Ward.cornerK ((2:K)⁻¹ • (h θ + b.ten h θ)) = _
  rw [corner_smul (h := h θ + _) (i.add j), corner_add i j]
  change splitPair (rind h θ) (rind (b.ten h) θ) = _
  rw [e, z, split_self]

theorem Batch.comb_corner (a : Batch s f p h) (d : ReadyF f) (m : SignalW p)
    (ok : s.OK k) (e : rind h = q) (n : SignalW q) : rind (comb h) = q :=
  (a.foldT d m ok tick).fold_corner d m ok (a.fold_corner d m ok e n tick) n flip

end

structure Fired (f h : LabTen) : Prop where
  clean : CleanVar 0 (bgT 0) h
  force : SameT (linRes 0 (bgT 0) h) f

theorem Fired.more [LinearTheory] {h j} (a : Fired f h) (b : Fired 0 j)
    (i : FitH 0 0 h) (l : FitH 0 0 j) :
    Fired f (h+j) := by
  refine ⟨a.clean.add b.clean i l, ?_⟩
  intro θ x hx
  exact ((linRes_linear plain_fit θ (Trim.shell_full.symm ▸ hx)).add i.toSmoothT l.toSmoothT).trans
    ((congrArg₂ (·+·) (a.force θ x hx) (b.force θ x hx)).trans (add_zero _))

theorem combed [Cal.ZoomTheory] [Collar.Theory] [WAction.Theory]
    [PhasePaletteTheory] [PaletteTheory] [FG.Theory] [KmanTheory] [Hyp.ZoomAPI]
    {v : ℝ} {h u : X → LabTen} {p : X → WallTen}
    (d : F.Valid) (b : F.Bulk w h)
    (t : F.Source v u) (n : ∀ z ∈ F.dom, SignalW (p z))
    (a : ∀ z ∈ F.dom, Batch (F.strip z) (u z) (p z) (h z)) :
    F.Variation 0 w (fun z => comb (h z)) ∧
      ∀ z ∈ F.dom, Fired (u z) (comb (h z)) := by
  have ok z (hz : z ∈ F.dom) : (F.strip z).OK F.k := (d.plan z hz).strip
  have q z (hz : z ∈ F.dom) : Batch (F.strip z) (u z) (p z) (comb (h z)) :=
    let m := t.ready z hz
    ((a z hz).foldT m (n z hz) (ok z hz) tick).foldT m (n z hz) (ok z hz) flip
  have c := b.comb d
  have j z hz := (t.bulk.bulk z hz).smoothT
  refine ⟨⟨?_, c⟩, fun z hz => ⟨(q z hz).clean (j z hz), (q z hz).forced (j z hz)⟩⟩
  intro z hz
  have i := comb_sector (b.bulk z hz).smoothT.toPerT
  exact (q z hz).ready (j z hz) (c.bulk z hz).smoothT i.1 i.2 (n z hz) (ok z hz) d.cold.cost.le

/-! ### Empty solve -/

abbrev tap := dmom 0 (bgT 0)

theorem Full.tap [Cal.ZoomTheory] [Collar.Theory] (e : Full r f g) :
    AgreeW r (tap f) (tap g) := by
  intro θ φ h
  rw [Echo.tap, dmom_plain, dmom_plain]
  funext x
  simp only [oddW, rind, e h]

namespace Dock

open Tuning
variable [SecNorm] [RingerTheory]

def cancelDrive (s : Strip) (f : LabTen) : WallTen :=
  tune s (-reply s f 0)

def crank (s : Strip) (f : LabTen) : LabTen :=
  comb (ringOut s f (cancelDrive s f))

def kick (s : Strip) (p : WallTen) : LabTen :=
  comb (beat s 0 (tune s p))

def engage (s : Strip) (f : LabTen) (p : WallTen) : LabTen :=
  let h := crank s f
  h + kick s (p - tap h)

theorem crank_sync (d : Relation σ τ r) (e : MatchT r f g) :
    Full r (crank s f) (crank s g) := by
  unfold crank cancelDrive
  refine Full.comb (fun _ _ h => (RingerTheory.sync (e h) (tune_sync ?_)).1) d
  exact congrArg Neg.neg (reply_sync (e h) rfl)

theorem kick_sync {p q} (d : Relation σ τ r) (e : AgreeW r p q) :
    Full r (kick s p) (kick s q) := by
  unfold kick
  refine Full.comb (fun θ φ h => (RingerTheory.sync (θ := θ) (φ := φ)
    (f := 0) (g := 0) (fun _ _ => rfl) (tune_sync (e h))).2) d

variable [Cal.ZoomTheory] [Collar.Theory]

theorem engage_sync {p q} (d : Relation σ τ r) (e : MatchT r f g) (i : AgreeW r p q) :
    MatchT r (engage s f p) (engage s g q) := by
  have j := crank_sync (s := s) d e
  exact j.matchT.add (kick_sync d (fun _ _ h => congrArg₂ (·-·) (i h) (j.tap h))).matchT

variable [PhasePaletteTheory] [PaletteTheory] [KmanTheory] [FG.Theory]
    [Hyp.ZoomAPI] [WAction.Theory] [LinearTheory] [TuneTheory]
    {p : X → WallTen} {u : X → LabTen}

theorem kick_ok (d : F.Valid) (m : F.Signal w p) :
    F.Variation 0 (w-4004*F.k) (fun z => kick (F.strip z) (p z)) ∧
      ∀ z ∈ F.dom, Fired 0 (kick (F.strip z) (p z)) ∧ tap (kick (F.strip z) (p z)) = p z := by
  obtain ⟨t, i⟩ := TuneTheory.tuned d m
  obtain ⟨a, b, _⟩ := RingerTheory.rings d .zero (fun _ _ => Compatible.zero) t
  obtain ⟨v, j⟩ := combed (p := 0) (v := w) d b .zero (fun _ _ => SignalW.zero)
    (fun z hz => (a z hz).beat)
  refine ⟨v.mono (by linarith only), fun z hz => ⟨j z hz, ?_⟩⟩
  erw [tap, dmom_plain, kick, (a z hz).beat.comb_corner .zero .zero
    (d.plan z hz).strip (i z hz) (m.signal z hz)]
  exact odd_value (m.signal z hz).odd

variable [Ward.CurlbackTheory] [TT.KTheory]

theorem crank_ok (d : F.Valid) (h : F.Source w u) (e : ∀ z ∈ F.dom, Compatible (u z)) :
    F.Variation 0 (w-9004*F.k) (fun z => crank (F.strip z) (u z)) ∧
      ∀ z ∈ F.dom, Fired (u z) (crank (F.strip z) (u z)) := by
  obtain ⟨t, i⟩ := TuneTheory.tuned d (Family.Signal.zero.reply d h e).neg
  have l := h.mono (show w-5000*F.k-4*F.k ≤ w by linarith only [d.cold.cost])
  obtain ⟨a, _, _, b⟩ := RingerTheory.rings d l e t
  rw [show w-9004*F.k = w-5000*F.k-4*F.k-4000*F.k by ring]
  refine combed d (b ?_) h t.signal (fun z hz => (a z hz).cast)
  intro z hz
  exact (Plan.reply_split (d.plan z hz) (l.eval z hz) (e z hz) (t.eval z hz)).trans
    ((congrArg (_ + ·) (i z hz)).trans (add_neg_cancel _))

variable [DetuneTheory] [ArcTheory]

theorem engage_ok (d : F.Valid) (h : F.Source w u) (e : ∀ z ∈ F.dom, Compatible (u z))
    (m : F.Signal w p) :
    let j z := engage (F.strip z) (u z) (p z)
    F.Variation 0 (w-13014*F.k) j ∧ ∀ z ∈ F.dom, Fired (u z) (j z) ∧ tap (j z) = p z := by
  obtain ⟨a, b⟩ := crank_ok d h e
  have k := d.cold.cost
  have n := (d.cold.bg _).dmom d d.cold.speed k le_rfl a
  obtain ⟨c, l⟩ := kick_ok d ((m.mono (by linarith only [k])).sub n)
  refine ⟨(a.mono (by linarith only [k])).add (c.mono (by linarith only)), ?_⟩
  intro z hz
  have i := (a.ready z hz).toFitH
  have r := (c.ready z hz).toFitH
  exact ⟨(b z hz).more (l z hz).1 i r,
    ((dmom_linear 0 _).add i.wall_smooth r.wall_smooth).trans
      ((congrArg (_ + ·) (l z hz).2).trans (add_sub_cancel ..))⟩

variable [GaugeTheory] [ElemTheory] [Hyp.API] [TractorTheory]

def mend (s : Strip) (q : Cargo) := engage s (fix s q.1) q.2

theorem mend_ok {c} (d : F.Valid) (i : F.Load w c) :
    F.Variation 0 (w - 20000*F.k) (fun z => mend (F.strip z) (c z)) ∧
      ∀ z ∈ F.dom, Repairs F.k (c z) (mend (F.strip z) (c z)) := by
  obtain ⟨b, e⟩ := fix_ok d i.source
  obtain ⟨a, j⟩ := engage_ok d b e (i.signal.mono (by linarith only [d.cold.cost]))
  refine ⟨a.mono (by linarith only [d.cold.cost]), ?_⟩
  intro z hz
  obtain ⟨f, l⟩ := j z hz
  exact ⟨f.clean, l, fun p => (fix_price (d.plan z hz) (i.source.eval z hz) p).congr
    (f.force.symm.sub (SameT.refl _))⟩

end Dock

/-! ### Pure gauge -/

section

abbrev stillShift := shift 0 (bgT 0)

theorem halves_balance (a b : TField (KV 4)) :
    splitPair a b - a = b - splitPair a b :=
  sub_eq_sub_iff_add_eq_add.mpr (by
    rw [← two_smul K, splitPair, smul_inv_smul₀ (by norm_num : (2:K) ≠ 0), add_comm])

omit [Loom] in
theorem balanced {A : Type} [AddCommGroup A] [Module K A] {a b : A}
    (h : a - b = b - a) : a = b := by
  have i : (2 : K) • (a-b) = 0 :=
    (two_smul _ _).trans ((congrArg (· + (a-b)) h).trans (by abel))
  exact sub_eq_zero.mp ((smul_eq_zero.mp i).resolve_left (by norm_num))

variable [Cal.ZoomTheory]
variable {Y Z : TField (KV 4)}

theorem split_shift (a : SameT (stillShift Y) f) (b : SameT (stillShift Z) f)
    (i : SmoothT Y kTube) (j : SmoothT Z kTube)
    (l : SmoothT (splitPair Y Z) kTube) :
    SameT (stillShift (splitPair Y Z)) f := by
  have m := (shift_sub Price.zero (bgT 0) l i).trans ((SameT.refl _).sub a)
  rw [halves_balance] at m
  have n := (shift_sub Price.zero (bgT 0) j l).trans (b.sub (SameT.refl _))
  exact fun θ x hx => balanced ((m.symm.trans n) θ x hx)

variable [Collar.Theory] [LinearTheory]

theorem turn_shift (a : SameT (stillShift Y) f) (i : SmoothT Y kTube)
    (b : Wrist) (m : SameT f (b.ten f)) :
    SameT (stillShift (b.vec Y)) f := by
  have h := plain_fit
  have e := ten_fixed_iff.mpr
    ⟨Trim.shell_full ▸ h.deck, Trim.shell_full ▸ h.invt⟩ b
  refine SameT.trans ?_ m.symm
  intro θ x hx
  refine (b.symmetry.shift_match Price.zero b.delta (Trim.shell_full ▸ h.toSmoothT)
    i e (fun _ _ _ => rfl) hx θ).trans ?_
  exact congrArg (fun A => b.symmetry.mat K * A * b.symmetry.mat K) (a _ _ (b.symmetry.pos_tube hx))

omit [Cal.ZoomTheory] [Collar.Theory] [LinearTheory] in
theorem Halt.foldV (h : Halt s Y) (d : s.OK k) (b : Wrist) : Halt s (b.foldV Y) := by
  intro θ x hx hc
  rw [Wrist.foldV, splitPair]
  simp only [Pi.smul_apply, Pi.add_apply, Wrist.vec, Bounce.vec, h θ x hx hc,
    h _ _ (b.symmetry.pos_tube hx) (b.collar d x hc), Matrix.mulVec_zero, add_zero, smul_zero]

end

section

variable {P : Plan} {h : LabTen}

abbrev SoloBulk (P : Plan) (k w : ℝ) (Y : TField (KV 4)) :=
  (Family.singleton P k).Bulk w (fun _ => Y)

variable [Cal.ZoomTheory] [Collar.Theory] [LinearTheory] [PhasePaletteTheory] [PaletteTheory]

theorem get_gauge (d : P.Valid k) (a : FitH 0 0 h)
    {Y} (i : SoloBulk P k w Y) (c : Halt P.s Y) (u : SameT (stillShift Y) h) :
    ∃ Z, P.Gauge k w Z ∧ SameT (stillShift Z) h := by
  have step {U} (b : Wrist) (j : SoloBulk P k w U) (v : SameT (stillShift U) h) :
      SoloBulk P k w (b.foldV U) ∧ SameT (stillShift (b.foldV U)) h := by
    have e := ten_fixed_iff.mpr
      ⟨Trim.shell_full ▸ a.deck, Trim.shell_full ▸ a.invt⟩ b
    have n := j.wristV (Family.valid_singleton.mpr d) b
    have m := j.split_pair n
    have r := (j.bulk () (Set.mem_univ _)).smoothT
    exact ⟨m, split_shift v (turn_shift v r b e) r (n.bulk () (Set.mem_univ _)).smoothT
      (m.bulk () (Set.mem_univ _)).smoothT⟩
  obtain ⟨j, v⟩ := step tick i u
  obtain ⟨q, z⟩ := step flip j v
  have s := combV_sector (i.bulk () (Set.mem_univ _)).smoothT.toPerT
  exact ⟨combV Y, ⟨q.bulk () (Set.mem_univ _), q.price () (Set.mem_univ _),
    (c.foldV d.strip tick).foldV d.strip flip, Bounce.tick_vec_iff.mpr (s tick),
    Bounce.flip_vec_iff.mpr (s flip)⟩, z⟩

variable [SecNorm] [RingerTheory] [TuneTheory] [Ward.CurlbackTheory] [TT.KTheory]
    [Hyp.ZoomAPI] [FG.Theory] [DetuneTheory] [ArcTheory] [KmanTheory]

theorem Jacobi.undriven (j : Jacobi 0 (bgT 0) h) (d : P.Valid k) (a : P.Variation k 0 w h) :
    dDrive 0 h = 0 ∧ Batch P.s 0 0 h := by
  have b : Batch P.s 0 (dDrive 0 h) h :=
    fun θ => (a.ready.batch d.strip θ).congr (j.linRes.eqOn θ)
  have l := (Family.valid_singleton.mpr d).cold
  have m : P.Signal k w (dDrive 0 h) :=
    (a.single.dDrive l.valid l.speed l.cost).eval () (Set.mem_univ _)
  have e := TuneTheory.silent d m ((m.responds d).unique (b.periodic a.bulk.smoothT))
  exact ⟨e, e ▸ b⟩

variable [GaugeTheory] [ElemTheory] [Hyp.API] [WCart.FluxTheory]
    [IntegrationTheory] [GenericTheory]

theorem Plan.Ghost.empty (j : P.Ghost k 0 (bgT 0) w h) (d : P.Valid k) :
    ∃ Y, P.Gauge k (w - 1006*k) Y ∧ SameT (shift 0 (bgT 0) Y) h := by
  have a := j.var
  have b := (j.jac.undriven d a).2
  have z : rind h = 0 :=
    (b.mom a.bulk.smoothT (Trim.shell_full ▸ a.ready.invt)).symm.trans j.zero
  obtain ⟨y, i, q⟩ := a.single.bulk.pure (Family.valid_singleton.mpr d)
    (fun _ _ θ => (b θ).seeded) (fun _ _ θ => (b θ).toCast.flat (congrFun z θ))
  have n : SoloBulk P k (w-1006*k) (y ()) :=
    Family.bulk_singleton.mpr ⟨i.bulk () (Set.mem_univ _), i.price () (Set.mem_univ _)⟩
  exact get_gauge d a.ready.toFitH n (q () (Set.mem_univ _)).1 (q () (Set.mem_univ _)).2

variable [WAction.Theory] [TractorTheory]

open Dock in
@[instance_reducible] def makeEmpty : EmptyTheory where
  repair := mend
  works d i := (mend_ok d i).1
  laws d i := (mend_ok (Family.valid_singleton.mpr d) i.single).2 () (Set.mem_univ _)
  sync d e := engage_sync d (fix_sync e.1 d) e.2
  drive d i j := (j.undriven d i).1
  kernel d j := j.empty d

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.makeEmpty

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
