module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineLoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainSpan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroLees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Diagonalization of optical potentials

Reflecting solution, ADS (`imech`, `isynth`). We keep the mean
optical potential on the *full* probe space at first. Averaging
over site phases diagonalizes to a sum over sites **and** row
charges. The torus argument works at a kinematically admissible
station; no equation or satellite division is required.

Applied on the primary radial cuts, this gives the fine
`MicroTheory` sensor estimate. Then the occupation-variable form
follows analytically. We keep some helpers for reuse off those
cuts to compute the velocity.

For comparison, when controlling the potentials at a single
phase we also give the decomposition including mixed terms
(`LeesTheory`), together with the kinematic conditions needed
to estimate those at the regular station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Micro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Pack Wave
open scoped Matrix ComplexConjugate

/-! ## Installing and summing rows -/

section

variable [Zoom]
variable {B T : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]
variable {X R : Type} [Reps X R]

/-- Family at a common bandwidth. -/
structure Roll (q : ℝ) (b : X → Sp → B) (s : Set X) : Prop where
  lifts : LiftPacket b s
  band : ∀ x ∈ s, Band q (b x)

namespace Roll

-- Some lemmas only involve pointwise operations.

set_option linter.unusedSectionVars false

variable {q : ℝ} {s : Set X} {b : X → Sp → B} {Y S : Type} [Reps Y S]

theorem mono (h : Roll q b s) {t} (ht : t ⊆ s) : Roll q b t :=
  ⟨h.lifts.mono (fun _ m => ht m), fun _ m => h.band _ (ht m)⟩

theorem comp (h : Roll q b s) {f : Y → X} {t}
    (hf : LiftsOn f t) (mf : Set.MapsTo f t s) :
    Roll q (fun y => b (f y)) t :=
  ⟨h.lifts.comp
    (.pair (hf.comp (.fst .id) (fun _ m => m)) (.snd .id))
    (fun _ m => mf m),
   fun _ m => h.band _ (mf m)⟩

theorem eval (h : Roll q b s) (z : Sp) :
    LiftsOn (fun x => b x z) s :=
  h.lifts.comp (.pair .id (.const z)) (fun _ m => m)

theorem times [Module KC B] [IsScalarTower K KC B] (h : Roll q b s)
    {r} (hr : LiftsOn (r : X → KC) s) :
    Roll q (fun x => r x • b x) s :=
  ⟨(hr.comp (.fst .id) (fun _ m => m)).csmul h.lifts,
    fun _ m => (h.band _ m).const_smul _⟩

theorem optic_lifts [OpticTheory] {f g : X → WallOsc}
    (hf : Roll q f s) (hg : Roll q g s) {Z : X → Zond} (hZ : LiftsOn Z s) :
    LiftsOn (fun x => optic (f x) (g x) (Z x)) s :=
  lifts_optic hf.band hg.band hf.lifts hg.lifts hZ

variable [IntegrationTheory] [GenericTheory]

theorem band_sum {μ : MeasureZ X} [μ.Finite] (h : Roll q b μ.set) :
    Band q (fun z => ∫ᶻ x, b x z ∂μ) where
  lifts := .integralZ_finite (h.lifts.comp (.pair (.snd .id) (.fst .id))
    (fun _ m => m.2))
  support z hn := by
    by_contra hz
    exact hn ((integralZ_congr (fun x m => not_ne_iff.mp fun hne =>
      hz ((h.band x m).support _ hne))).trans (integralZ_zero _))
  hol z _ ag mg := arc_integralZ_finite
    (fun x m => (h.band x m).hol z ag mg)
    (fun _ _ => h.eval _)

theorem sum {μ : MeasureZ Y} [μ.Finite] {f : X → Y → Sp → B}
    (h : Roll q (Function.uncurry f) (s ×ˢ μ.set)) :
    Roll q (fun x z => ∫ᶻ y, f x y z ∂μ) s where
  lifts := LiftsOn.integralZ_finite (f := fun (p : X × Sp) y => f p.1 y p.2)
    (h.lifts.comp (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
      (fun _ m => ⟨m.1, m.2⟩))
  band x m := (h.comp (.pair (.const x) .id) (fun _ t => ⟨m, t⟩)).band_sum

end Roll
end

variable [Request] [Design] [Block] [Loom]

abbrev track (v : Boat) := v.grid.board v.x
abbrev carrier (θ : Phase) (i : Site) (w : Word) :=
  (Phase.single i w).wave θ
abbrev play (v : Boat) (θ : Phase) (i : Site) (w : Word) :=
  carrier θ i w • track v i w
abbrev hum : ℝ := Load.loss (c 114)
abbrev slots := {r : Site × Word | IntWord r.2}

/-- Load theory consequences in a compact form. -/
structure Song (v : Boat) : Prop where
  plain : v.x.Plain
  row : Roll hum (Function.uncurry (track v)) slots
  cut {i w} : v.x i w = 0 → track v i w = 0
  wave : Roll hum v.wave Set.univ
  render (θ z) : v.wave θ z =
    ∫ᶻ i, (∫ᶻ w, play v θ i w z ∂gridZ) ∂siteZ
  coeff (i w) : IntWord w → ∀ z,
    Phase.coeff (fun θ => v.wave θ z) (Phase.single i w) = track v i w z

theorem song [FitTheory] [LoadTheory] [Echo.Box.MotionTheory] [TorusTheory]
    {v : Boat} {plate : Tray} {p : ℝ}
    (hv : v.Port plate false p) : Song v := by
  have L := hv.base.valid.load
  have r := L.charted hv.toMatchGrid
  have m := L.wave hv.toMatchGrid
  have e (z) : (fun θ => v.wave θ z) =
      Phase.render (fun i w => track v i w z) :=
    funext fun θ => r.wave_render θ z
  exact {
    plain := hv.plain
    row := ⟨r.lifts.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
      (fun _ h => h), fun _ _ => r.band _ _⟩
    cut := r.zero
    wave := ⟨m.wave_lifts.mono (fun _ _ => Set.mem_univ _),
      fun _ _ => m.wave_band _ le_rfl _⟩
    render θ z := congrFun (e z) θ
    coeff i w hw z := by
      rw [e z]
      exact (r.wave_input z).coeff_render_single i hw
  }

section
variable [TorusTheory]

theorem carrier_lifts : Lifts (fun p : Phase × Site × Word => carrier p.1 p.2.1 p.2.2) :=
  Phase.lifts_wave.comp
    (.pair (Phase.lifts_single.comp (.snd .id) (fun _ _ => Set.mem_univ _)) (.fst .id))
    (fun _ _ => Set.mem_univ _)

def tune (v : Boat) (θ : Phase) (i : Site) : WallOsc :=
  fun z => ∫ᶻ w, play v θ i w z ∂readZ

namespace Song

variable {v : Boat} (h : Song v)
include h

theorem player :
    Roll hum (fun p : Phase × Site × Word => play v p.1 p.2.1 p.2.2) {p | IntWord p.2.2} :=
  (h.row.comp (.snd .id) (fun _ m => m)).times
    (carrier_lifts.mono (fun _ _ => Set.mem_univ _))

theorem play_words (i) :
    Roll hum (fun p : Phase × Word => play v p.1 i p.2) (Set.univ ×ˢ readZ.set) :=
  h.player.comp (.pair (.fst .id) (.pair (.const i) (.snd .id)))
    (fun _ m => int_readZ m.2)

variable [IntegrationTheory]

theorem render_sum (θ) :
    v.wave θ = fun z => ∫ᶻ i, tune v θ i z ∂siteZ := by
  funext z
  rw [h.render θ z]
  refine integralZ_congr fun i _ => gridZ_eq_readZ ?_ ?_
  · exact (h.player.comp (.pair (.const θ) (.pair (.const i) .id)) (fun _ m => m)).eval z
  · exact fun w _ hn => (h.plain.site i).short (fun eq => hn (by
      simp only [play, h.cut eq, smul_zero, Pi.zero_apply]))

theorem tunes [GenericTheory] :
    Roll hum (Function.uncurry (tune v)) (Set.univ ×ˢ siteZ.set) :=
  Roll.sum (f := fun (p : Phase × Site) => play v p.1 p.2)
    (h.player.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
      (fun _ m => int_readZ m.2))

end Song

variable [OpticTheory]

/-! ## Diagonalization

Pass through two levels of sum in the linear slot. Then averaging across
the torus extracts just the corresponding phase coefficient from the
antilinear slot. Compare also the weak pairing calculation in
`Machine.Load`.
-/

namespace Song

variable {v : Boat} (h : Song v)
include h

theorem layer [GenericTheory] {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
    {f : Phase → WallOsc} {g : Phase → X → WallOsc}
    (hg : Roll hum (Function.uncurry g) (Set.univ ×ˢ μ.set))
    (hf : ∀ θ, f θ = fun z => ∫ᶻ x, g θ x z ∂μ)
    (Z : Zond) :
    (∫ᶻ θ, optic (f θ) (v.wave θ) Z ∂Phase.haar) =
    ∫ᶻ x, (∫ᶻ θ, optic (g θ x) (v.wave θ) Z ∂Phase.haar) ∂μ := by
  refine Eq.trans ?_ (integralZ_swap_finite ?_)
  · refine integralZ_congr fun θ _ => ?_
    rw [hf θ]
    have r := hg.comp (.pair (.const θ) .id)
      (t := μ.set) (fun _ m => ⟨Set.mem_univ _, m⟩)
    exact optic_integralZ_left r.band r.lifts (h.wave.band _ (Set.mem_univ _)).softZ Z
  · exact (hg.mono (fun _ m => ⟨Set.mem_univ _, m.2⟩)).optic_lifts
      (h.wave.comp (.fst .id) (fun _ _ => Set.mem_univ _)) (.const Z)

theorem base (i w) (hw : IntWord w) (Z : Zond) :
    (∫ᶻ θ, optic (play v θ i w) (v.wave θ) Z ∂Phase.haar) =
    optic (track v i w) (track v i w) Z := by
  let k := Phase.single i w
  let f := fun θ => (-k).wave θ • v.wave θ
  have hf : Roll hum f Phase.haar.set :=
    (h.wave.mono (fun _ _ => Set.mem_univ _)).times
      (Phase.lifts_wave.comp (.pair (.const _) .id) (fun _ _ => Set.mem_univ _))
  have av : (fun z => ∫ᶻ θ, f θ z ∂Phase.haar) = track v i w := funext (h.coeff i w hw)
  have ht : SoftZ (track v i w) := (h.row.band (i, w) hw).softZ
  have step := optic_integralZ_right ht hf.band hf.lifts Z
  rw [av] at step
  refine Eq.trans ?_ step.symm
  refine integralZ_congr fun θ _ => ?_
  have sw := (h.wave.band θ (Set.mem_univ _)).softZ
  refine ((optic_lin sw Z).smul ht (carrier θ i w)).trans ?_
  refine Eq.trans ?_ ((optic_anti ht Z).smul sw ((-k).wave θ)).symm
  have ec : conj ((-k).wave θ) = carrier θ i w := by
    rw [Phase.neg_wave, map_inv₀, Phase.wave, KC.conj_phase, KC.phase_neg, inv_inv]
    rfl
  rw [ec]

theorem diagonal [IntegrationTheory] [GenericTheory] [SiteTheory] (Z : Zond) :
    (∫ᶻ θ, (optic (v.wave θ) (v.wave θ) Z).re ∂Phase.haar) =
    ∫ᶻ i, (∫ᶻ w, (optic (track v i w) (track v i w) Z).re ∂readZ) ∂siteZ := by
  simp only [← re_integralZ]
  apply congrArg KC.re
  refine (h.layer h.tunes h.render_sum Z).trans (integralZ_congr fun i _ => ?_)
  exact (h.layer (g := fun θ w => play v θ i w) (h.play_words i) (fun _ => rfl) Z).trans
    (integralZ_congr fun w hw => h.base i w (int_readZ hw) Z)

end Song
end

/-! ## Self and other sites

The self estimate is kept also off radial. We exploit there
an estimate accurate through first order in the cell scale.
-/

def tone (v : Boat) (Z : Zond) (i : Site) (w : Word) : K :=
  (optic (track v i w) (track v i w) Z).re

def note (v : Boat) (Z : Zond) (i : Site) : K :=
  ∫ᶻ w, tone v Z i w ∂readZ

variable [OpticTheory]

namespace Song

variable {v : Boat} (h : Song v)
include h

theorem lifts_tone (Z i) : LiftsOn (tone v Z i) {w | IntWord w} := by
  have r := h.row.comp (t := {w | IntWord w}) (.pair (.const i) .id) (fun _ m => m)
  exact (r.optic_lifts r (.const Z)).re

theorem tone_zero (Z i w) (hw : IntWord w) (e : track v i w = 0) : tone v Z i w = 0 := by
  have he := (optic_lin (h.row.band (i, w) hw).softZ Z).zero
  change optic 0 (track v i w) Z = 0 at he
  unfold tone
  rw [e, show optic 0 0 Z = 0 by rwa [e] at he]
  simp

theorem note_grid [IntegrationTheory] (Z i) :
    note v Z i = ∫ᶻ w, tone v Z i w ∂gridZ :=
  (gridZ_eq_readZ (h.lifts_tone Z i) fun w hw hn =>
    (h.plain.site i).short (fun e => hn (h.tone_zero Z i w hw (h.cut e)))).symm

end Song

-- Two slots, for reuse in mixed optics.

section

-- Specialize to nonzero scalars; we often have the *scaled*
-- Packet acceptable directly from load theory.

omit [Loom] in
theorem optic_scale {A B : WallOsc} {r s : K} {b : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0)
    (hA : Band b (r • A)) (hB : Band b (s • B)) (Z : Zond) :
    (optic (r • A) (s • B) Z).re = r * s * (optic A B Z).re := by
  have un {t : K} {C : WallOsc} (ht : t ≠ 0) (hc : Band b (t • C)) : SoftZ C := by
    have h : SoftZ (t⁻¹ • (t • C)) := (hc.const_smul t⁻¹).softZ
    rwa [inv_smul_smul₀ ht] at h
  have a := un hr hA
  have e : optic A (s • B) Z = s • optic A B Z :=
    (optic_anti a Z).smulK (un hs hB) s
  have f : optic (r • A) (s • B) Z = r • optic A (s • B) Z :=
    (optic_lin hB.softZ Z).smulK a r
  rw [f, e, smul_smul, KC.smul_re]

end

abbrev raw (v : Boat) (i : Site) (w : Word) :=
  inst (v.grid.q i) (v.grid.u i) (v.x i w)

theorem Song.tone_pos {v : Boat} (h : Song v) (Z i w)
    (hw : IntWord w) (hu : 0 < v.grid.u i) :
    tone v Z i w =
    v.grid.u i * (optic (raw v i w) (raw v i w) Z).re := by
  have hr := (K.sqrt_pos.mpr hu).ne'
  have r : Band hum (K.sqrt (v.grid.u i) • raw v i w) := h.row.band (i, w) hw
  exact (optic_scale hr hr r r Z).trans (by rw [← pow_two, K.sq_sqrt hu.le])

def afTone (X : Sheaf) (L : K) (Z : Zond) (w : Word) : K :=
  (afOpt L (X w) (X w) Z).re

namespace GoodAF

variable {X : Sheaf} (h : X.Plain)
include h

theorem lifts (L Z) : LiftsOn (afTone X L Z) {w | IntWord w} :=
  (lifts_afOpt (fun _ _ => (h.band _).band) (fun _ _ => (h.band _).band)
    h.lifts h.lifts (.const L) (.const Z)).re

theorem crop [IntegrationTheory] (L Z) :
    (∫ᶻ w, afTone X L Z w ∂gridZ) = ∫ᶻ w, afTone X L Z w ∂readZ := by
  refine gridZ_eq_readZ (lifts h L Z) (fun w _ hn => h.short (fun e => hn ?_))
  have a : afOpt L 0 (X w) Z = 0 := (afOpt_lin (h.band w).band.softZ L Z).zero
  unfold afTone
  nth_rw 1 [e]
  rw [a]
  simp

theorem log (flip : ∀ w, rflip (X w) = X w) (L : K)
    {Z : Zond} (e : erg Z.1 = 1) :
    (∫ᶻ w, afTone X L Z w ∂gridZ) =
    (∫ᶻ w, afTone X 0 Z w ∂gridZ) + L * budMass 1 X := by
  rw [budMass, ← integralZ_const_mul, ← integralZ_add]
  refine integralZ_congr fun w _ => ?_
  have r := (h.band w).band.softZ
  have a := congrArg KC.re (afOpt_addL_even r r (flip w) (flip w) 0 L Z)
  simpa only [e, mul_one, zero_add, KC.add_re, KC.smul_re, one_pow, one_mul,
    afTone, waveMass] using a

end GoodAF

namespace Song

variable [IntegrationTheory] [GenericTheory]
variable {v : Boat} {plate : Tray} {p : ℝ} (h : Song v)
variable (hp : v.Port plate false p)
include h hp

/-- Self estimate at the primary site. -/
theorem note_self (hc : v.Cabin) {U : ℝ} (pu : Price U (v.grid.u 0))
    {Z : Zond} (e : erg Z.1 = 1) (pz : Price (-(2 * Jj)) Z) :
    Price (U + 0.1 * Vv)
      (note v (twLoc (v.grid.q 0) (v.grid.u 0) Z) 0 -
        ((∫ᶻ w, afTone (v.x 0) 0 Z w ∂gridZ) +
          -K.log (v.grid.u 0) * budMass 1 (v.x 0))) := by
  have hx := h.plain.site 0
  rw [← GoodAF.log hx (hp.tight.site 0).flip _ e, GoodAF.crop hx,
    note, ← integralZ_sub, ← zero_add (U + 0.1 * Vv)]
  refine price_integralZ_finite mass_readZ
    (((h.lifts_tone _ 0).sub (GoodAF.lifts hx _ _)).mono (fun _ => int_readZ)) ?_
  intro w m
  obtain ⟨q, hq⟩ := exists_exact hp.primary
  have pq := hq.price_iff.mp (hc.1 0)
  have nq : Narrow (10^17 * (2 * Jj)) q (v.grid.u 0) :=
    ⟨lt_of_le_of_ne (hp.reg.nonneg 0) (Ne.symm hp.primary), hq, by zprice [pq]⟩
  have hw : RadSmall (2 * Jj) (v.x 0 w) :=
    ⟨(hx.band w).mono (by zprice []), by rw [← neg_mul]; exact hc.2.1 0 w⟩
  have hz : Low (2 * Jj) Z.1 := by
    apply low_erg.mp
    rw [e]
    zprice []
  have a := (optic_self_af (by zprice []) nq hw hw pz hz (v.grid.q 0)).re
  rw [KC.sub_re, KC.smul_re] at a
  rw [h.tone_pos _ _ _ (int_readZ m) nq.pos]
  exact a.mono (by zprice [pq, hq.price_iff.mp pu])

end Song

abbrev pole (n : KS2) := (2 : K) • momUnit n

omit [Loom] [OpticTheory] in
theorem pole_erg (n : KS2) : erg (pole n) = 1 := by
  rw [erg, pole, smul_dotProduct, dotProduct_smul, (momUnit_spec n).2]
  norm_num

omit [Loom] [OpticTheory] in
theorem pole_exact (n : KS2) : ExactPrice 0 (pole n) := by
  constructor
  · apply price_erg.mp
    rw [pole_erg]
    zprice []
  · apply low_erg.mp
    rw [pole_erg]
    zprice []

namespace Song

variable [IntegrationTheory]
variable {v : Boat} {plate : Tray} {p : ℝ} (h : Song v)
variable (hp : v.Port plate false p)
include h hp

theorem note_broad (q n i) :
    note v (twBroad q (pole n)) i =
    opticField q (v.grid.q i) (v.grid.u i) 1 (v.x i) n := by
  simp only [h.note_grid, opticField, one_pow, one_mul, ← integralZ_const_mul]
  refine integralZ_congr fun w m => ?_
  rcases (hp.reg.nonneg i).eq_or_lt with e|e
  · rw [h.tone_zero _ _ _ (gridZ_word.mp m), ← e, zero_mul]
    apply h.cut
    rw [hp.absent i e.symm]
    rfl
  · exact h.tone_pos _ i w (gridZ_word.mp m) e

theorem note_stack [Through] [SiteTheory] (n) :
    let Z := twBroad (v.grid.q 0) (pole n)
    (∫ᶻ i, note v Z i ∂siteZ) =
      note v Z 0 +
      ((v.optField 1 0).first n -
        (-v.speed.d0 - K.log (v.grid.u 0) * budMass 1 (v.x 0))) := by
  intro Z
  rw [Boat.optField_first]
  simp only [Pi.one_apply, add_sub_cancel_left]
  rw [← sub_eq_iff_eq_add, ← integralZ_sub, siteZ_single 0]
  · simp
  · intro i hi
    apply sub_eq_zero.mpr
    rw [h.note_broad hp]
    by_cases ui : v.grid.u i = 0
    · simp [ui, opticField]
    · rw [ite_eq_left ⟨Ne.symm hi, hp.primary, ui⟩]

variable [GenericTheory] [SiteTheory] [TorusTheory] [OptNorm] [Screen.Tidy] [SceneRead]

theorem sensor (n) :
    Price (0.27 * (s 600 : ℝ)) (v.sensor n -
      ((∫ᶻ i, note v (twBroad (v.grid.q 0) (pole n)) i ∂siteZ) - v.speed.d0)) := by
  rw [hp.start]
  let Z := twBroad 0 (pole n)
  have e : (∫ᶻ i, note v Z i ∂siteZ) =
      ∫ᶻ θ, (optic (v.wave θ) (v.wave θ) Z).re ∂Phase.haar := (h.diagonal Z).symm
  rw [e, ← Phase.haar_const (v.sensor n), ← Phase.haar_const v.speed.d0,
    ← integralZ_sub, ← integralZ_sub]
  exact Phase.price_haar
    ((LiftsOn.const _).sub ((h.wave.optic_lifts h.wave (.const Z)).re.sub (.const _)))
    (fun θ => SceneRead.pulse hp θ n)

theorem radial [Through] (hc : v.Cabin) {U : ℝ} (pu : Price U (v.grid.u 0)) :
    Price (U + 0.1 * Vv)
      (v.sensor - air (v.x 0) - (v.optField 1 0).first) := by
  intro n
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub]
  refine ((h.sensor hp n).mono ?_).sub_trans ?_
  · zprice [pu, hp.primary, hp.reg.lower 0]
  rw [h.note_stack hp n]
  let Z : Zond := (pole n, 0)
  have e : erg Z.1 = 1 := pole_erg n
  have pz : Price (-(2 * Jj)) Z := ((pole_exact n).price.pair .zero).mono (by zprice [])
  have m : twLoc (v.grid.q 0) (v.grid.u 0) Z = twBroad (v.grid.q 0) (pole n) := by
    simp [Z, twLoc, twBroad]
  have a : (∫ᶻ w, afTone (v.x 0) 0 Z w ∂gridZ) = air (v.x 0) n := rfl
  have r := h.note_self hp hc pu e pz
  rw [m, a, neg_mul] at r
  convert r using 1
  abel

end Song

/-! ## Occupation continuation -/

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [SiteTheory] [TorusTheory]
variable [FitTheory] [LoadTheory] [Echo.Box.MotionTheory]
variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal]
variable [Through] [SceneRead] [Degree.SensorTheory] [TruncTheory]

theorem theory : MicroTheory where
  port hp hc pu := (song hp).radial hp hc pu
  deck {v} {_ _ _ _} hp hc hl pu := by
    have f := TruncTheory.graded hp hc
    rw [sub_sub]
    refine hp.divSensor_compare
      (g := fun lam => air (v.x 0) + (v.optField lam 0).first) ?_ ?_ hl
    · intro _ a m n
      exact (Arc.const _).add ((Trio.arc_iff.mp (f.hol_opt a m 0)).1 n)
    · intro z mz
      rw [← f.inflate_opt mz, ← sub_sub]
      have b := hp.port_full mz
      have d := hc.inflate (mz.price.mono (Nat.cast_nonneg _))
      simpa only [hp.inflate_primary] using (song b).radial b d pu

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Micro.theory

section

open ZoomCalc Pack Wave
open scoped Matrix ComplexConjugate

/-! ## Grouping by site

Sometimes we need a single phase. For this purpose we regain the form of
packet estimates for a single profile at each site by adding profiles
*before* installation. -/

variable [Request] [Design] [Block] [Loom]

def chorus (θ : Phase) (i : Site) (X : Sheaf) : Rad :=
  fun z => ∫ᶻ w, carrier θ i w • X w z ∂readZ

theorem chorus_flip {X : Sheaf} (hx : ∀ w, rflip (X w) = X w) (θ i) :
    rflip (chorus θ i X) = chorus θ i X := by
  funext z j
  rw [rflip, chorus]
  simp only [integralZ_apply, Pi.smul_apply]
  exact integralZ_congr fun w _ => congrArg (_ • ·) (congrFun (congrFun (hx w) z) j)

namespace Chorus

variable [TorusTheory] (θ : Phase) (i : Site)
variable {X : Sheaf} (h : X.Plain)
include h

theorem roll :
    Roll 10 (fun w => carrier θ i w • X w) {w | IntWord w} :=
  Roll.times ⟨h.lifts, fun _ _ => (h.band _).band⟩
    (carrier_lifts.comp (.pair (.const θ) (.pair (.const i) .id)) (fun _ _ => Set.mem_univ _))

theorem read :
    Roll 10 (fun w => carrier θ i w • X w) readZ.set :=
  (roll θ i h).mono (fun _ => int_readZ)

theorem grid [IntegrationTheory] :
    (fun z => ∫ᶻ w, KC.phase (θ i ⬝ᵥ w) • X w z ∂gridZ) = chorus θ i X := by
  funext z
  have e (w) : KC.phase (θ i ⬝ᵥ w) = carrier θ i w := by
    rw [carrier, Phase.wave, Phase.dot_comm, Phase.dot_single]
    rfl
  simp only [e]
  exact gridZ_eq_readZ ((roll θ i h).eval z)
    (fun _ _ hn => h.short (fun he => hn (by simp [he])))

variable [IntegrationTheory] [GenericTheory]

theorem price {a} (p : Price a X) : Price a (chorus θ i X) := by
  intro z
  rw [← zero_add a]
  refine price_integralZ_finite mass_readZ ((read θ i h).eval z) ?_
  intro w _
  have c : Price 0 (carrier θ i w) := by rw [carrier, Phase.wave]; zprice []
  rw [← zero_add a]
  exact c.smul (p w z)

theorem sub [FitTheory] {Y : Sheaf} (y : Y.Plain) {a} (p : Price a (X - Y)) :
    Price a (chorus θ i X - chorus θ i Y) := by
  have e : chorus θ i X - chorus θ i Y = chorus θ i (X - Y) := by
    funext z
    simp only [chorus, Pi.sub_apply, smul_sub, integralZ_sub]
  rw [e]
  exact price θ i (h.sub y) p

theorem small [InstallTheory] {a} (ha : 10 ≤ a) (p : Price (-a) X) :
    RadSmall a (chorus θ i X) := by
  have d := read θ i h
  refine ⟨(integral_radBand readZ ?_ d.lifts).mono ha, price θ i h p⟩
  intro w m
  exact ⟨d.band w m, (h.band w).helic.smul _, fun z hn => (h.band w).annular z
    (fun e => hn (by rw [Pi.smul_apply, e, smul_zero]))⟩

end Chorus

namespace Song

abbrev crew (v : Boat) (θ : Phase) (i : Site) := chorus θ i (v.x i)

abbrev sing (v : Boat) (θ : Phase) (i : Site) :=
  K.sqrt (v.grid.u i) • inst (v.grid.q i) (v.grid.u i) (crew v θ i)

variable [IntegrationTheory] [InstallTheory] [TorusTheory]
variable {v : Boat} (h : Song v) (u : ∀ i, 0 < v.grid.u i) (θ : Phase)
include h u

theorem sing_eq : sing v θ = tune v θ := by
  funext i
  have d := Chorus.read θ i (h.plain.site i)
  have r w : inst (v.grid.q i) (v.grid.u i) (carrier θ i w • v.x i w) =
      carrier θ i w • inst (v.grid.q i) (v.grid.u i) (v.x i w) :=
    (install _ (u i)).lin.smul (((h.plain.site i).band w).band.softZ) _
  have e : inst (v.grid.q i) (v.grid.u i) (crew v θ i) = _ :=
    inst_integral readZ d.band d.lifts _ (u i)
  rw [sing, e]
  funext z
  rw [Pi.smul_apply, ← integralZ_smul]
  refine integralZ_congr fun w _ => ?_
  rw [r, Pi.smul_apply, smul_comm]
  rfl

variable [GenericTheory]

theorem sing_roll : Roll hum (sing v θ) siteZ.set := by
  rw [h.sing_eq u θ]
  exact h.tunes.comp (f := fun i => (θ, i)) (.pair (.const θ) .id) (fun _ m => ⟨Set.mem_univ _, m⟩)

omit [GenericTheory] in
theorem sing_wave :
    v.wave θ = fun z => ∫ᶻ i, sing v θ i z ∂siteZ := by
  rw [h.sing_eq u]
  exact h.render_sum θ

variable [OpticTheory]

theorem sing_pair (Z i j) :
    (optic (sing v θ i) (sing v θ j) Z).re = leesPair v (crew v θ) Z i j :=
  optic_scale ((K.sqrt_pos.mpr (u i)).ne') ((K.sqrt_pos.mpr (u j)).ne')
    ((h.sing_roll u θ).band i (Set.mem_univ _))
    ((h.sing_roll u θ).band j (Set.mem_univ _)) Z

theorem sing_lifts (Z) :
    Lifts (Function.uncurry (leesPair v (crew v θ) Z)) := by
  have r := h.sing_roll u θ
  have z : Lifts (fun p : Site × Site => optic (sing v θ p.1) (sing v θ p.2) Z) :=
    (r.comp (.fst .id) (fun _ _ => Set.mem_univ _)).optic_lifts
      (r.comp (.snd .id) (fun _ _ => Set.mem_univ _)) (.const Z)
  exact z.re.congr (fun _ _ => h.sing_pair u θ Z _ _)

theorem sing_sum [SiteTheory] (Z) :
    (optic (v.wave θ) (v.wave θ) Z).re =
    ∫ᶻ i, (∫ᶻ j, leesPair v (crew v θ) Z i j ∂siteZ) ∂siteZ := by
  have r := h.sing_roll u θ
  rw [h.sing_wave u θ, optic_integralZ_left r.band r.lifts r.band_sum.softZ,
    re_integralZ]
  refine integralZ_congr fun i m => ?_
  rw [optic_integralZ_right (r.band i m).softZ r.band r.lifts, re_integralZ]
  exact integralZ_congr fun _ _ => h.sing_pair u θ Z i _

end Song

/-! ## At the cleared station

Collect a few useful facts for this and the finer analysis.
-/

namespace Now

-- Common ambient context for internal station lemmas.

set_option linter.unusedSectionVars false

variable [Loft] [Vapor] [Cleared] [Through]
variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [Turn] [Wish]
variable [ClearedSuccess] [RawAD] [LoftLaws] [HullLaw] [FitTheory]

abbrev x := Cleared.x
abbrev w : ℝ := Room.second.hi

theorem settled : x.Settled :=
  ClearedSuccess.profile.success.toSettled

theorem deck : x.day.Deck Loft.tray false w :=
  ClearedSuccess.profile.divide.toDeck

theorem x_primary : x.boat.x 0 = x.X 0 :=
  deck.inflate_primary x.z

theorem coast : x.Coast w :=
  settled.coast

theorem ledger : x.Ledger false w :=
  coast.near.ledger

theorem lam_mem : x.lam ∈ occPool :=
  ⟨coast.near.fits.lam, ledger.lam.high Degree.gap40⟩

theorem lam_primary : x.lam 0 = 0 :=
  not_ne_iff.mp fun e => (coast.near.fits.mobile 0 e).1 deck.nosat

theorem z_mem : x.z ∈ ampPool :=
  lam_mem.root

theorem z_price : Price 0 x.z :=
  z_mem.price.mono (Nat.cast_nonneg _)

theorem z_sq : x.z ^ 2 = x.lam :=
  Degree.sq_root settled.lam

theorem port : x.boat.Port Loft.tray false 1.1 :=
  deck.port_full z_mem

theorem X_price : Price (-c 40) x.X :=
  (Sh.price_iff.mp ledger.price).1

theorem x_price : Price (-c 40) x.boat.x :=
  Bank.price_inflate z_price X_price

theorem day_cabin : x.day.Cabin :=
  ⟨ClearedSuccess.profile.cabin.1, X_price.mono (by zprice []),
    ClearedSuccess.profile.cabin.2.2⟩

theorem buffered (i) :
    (Loft.tray i).Buffered false w :=
  deck.buffered i (ledger.u_pos i).ne'

theorem primary : Narrow Vv (Bb + Jj) (x.u 0) :=
  ⟨ledger.u_pos 0, ledger.primary,
    ledger.primary.price_iff.mp (ledger.scales 0)⟩

theorem ordinary {i} (hi : i ≠ 0) :
    ∃ U ≤ Vv + 2 * Jj, Narrow Vv U (x.u i) := by
  obtain ⟨U, p⟩ := exists_exact (ledger.u_pos i).ne'
  exact ⟨U, by zprice [p, ledger.ordinary hi],
    ledger.u_pos i, p, p.price_iff.mp (ledger.scales i)⟩

theorem narrow (i) : ∃ U, Narrow Vv U (x.u i) := by
  obtain rfl|hi := eq_or_ne i 0
  · exact ⟨_, primary⟩
  obtain ⟨_, _, h⟩ := ordinary hi
  exact ⟨_, h⟩

theorem across {i j} (h : i ≠ j) :
    Across (c 81) (x.q i) (x.q j) := by
  have e := ledger.grid.apart (ledger.u_pos i).ne' (ledger.u_pos j).ne' h
  change Low _ (K.sin (x.grid.q i - x.grid.q j))
  zprice [e]

theorem omega : Price (-2 * Vv) x.speed.Ω := by
  have p : Price 0 axisZ := by
    intro i
    rw [axisZ, Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact (ledger.rate.price.smul p).mono (by zprice [])

theorem sings [TorusTheory] [LoadTheory] [Echo.Box.MotionTheory] : Song x.boat :=
  song port

variable [Book] [Prime] [Mem.Palette] [Script] [Lock.Foundry] [LoftLinks]

theorem X_close : Price (0.001 * Jj) (x.X 0 - Prime.stem.X) := by
  rw [← LoftLinks.X_zero]
  exact (Sh.price_iff.mp settled.regular.price).1 0

theorem nu_close : Price (0.001 * Jj) (x.nu 0 - Prime.stem.nu) := by
  rw [← LoftLinks.nu_zero]
  exact (Sh.price_iff.mp settled.regular.price).2.2.1 0

theorem ref_fits : Prime.stem.X.Fits (Loft.tray 0) false w := by
  rw [← LoftLinks.X_zero]
  exact (Loft.fits (ext := false) Room.second.hi_mem).X.site 0

theorem ref_plain : Prime.stem.X.Plain :=
  ref_fits.plain (buffered 0)

theorem ref_price : Price (-c 40) Prime.stem.X := by
  rw [← LoftLinks.X_zero]
  exact (Sh.price_iff.mp LoftLaws.regular.price).1 0

variable [TorusTheory] [LoadTheory] [Echo.Box.MotionTheory]
variable [IntegrationTheory] [GenericTheory] [SiteTheory]
variable [InstallTheory] [OpticTheory]

set_option linter.unusedSectionVars true in
theorem lees : LeesTheory where
  data θ := by
    have u : ∀ i, 0 < x.boat.grid.u i := ledger.u_pos
    have hx := sings.plain.site
    have d : 10 ≤ (c 65 : ℝ) := by zprice []
    have d' : -(c 65 : ℝ) ≤ -c 40 := by zprice []
    have key : Price (c 70) (x.boat.x 0 - Prime.stem.X) := by
      rw [x_primary]
      exact X_close.mono (by zprice [])
    exact ⟨Song.crew x.boat θ, θ 0, {
      start := deck.start
      d0 := ledger.d0.price.mono (by zprice [])
      omega := omega
      primary := primary
      ordinary := ordinary
      across := across
      small i := Chorus.small _ _ (hx i) d ((x_price i).mono d')
      flip := chorus_flip (port.tight.site 0).flip θ 0
      ideal := (Chorus.grid θ 0 ref_plain).symm ▸ Chorus.small _ _ ref_plain d (ref_price.mono d')
      close := (Chorus.grid θ 0 ref_plain).symm ▸ Chorus.sub θ 0 (hx 0) ref_plain key
      joint := (sings.sing_roll u θ).lifts
      wave := sings.sing_wave u θ
      lifts := sings.sing_lifts u θ
      sum := sings.sing_sum u θ
    }⟩

end Now
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Micro.Now.lees

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Micro
