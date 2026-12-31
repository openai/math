module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.Screen
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic

/-!
# Construction and bounds on the low-degree model

After packaging the recipe, prove the estimates at fixed time
and per label, and the preservation properties. Then study
differentiation and exit formulas. Paper II A8.6.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Package the low-degree model

Paper II A8.6. The recipe gives continuous linear and bilinear
operations on the pressure and grating, useful e.g. for
analyticity in parameters and the Fourier calculation.
-/

namespace HarmonicTransfer.Frozen
open AsymptoticField Packet
open scoped FastPack

noncomputable section

section
open ContinuousLinearMap
variable [Scale]

-- Helpers for bundling bilinear operations efficiently.
section
variable {E F G G' G'' : Type}
  [NormedAddCommGroup E] [NormedSpace 𝓒 E]
  [NormedAddCommGroup F] [NormedSpace 𝓒 F]
  [NormedAddCommGroup G] [NormedSpace 𝓒 G]
  [NormedAddCommGroup G'] [NormedSpace 𝓒 G']
  [NormedAddCommGroup G''] [NormedSpace 𝓒 G'']

def pre (m : Bilin G G' G'') (a : E →L[𝓒] G) (b : F →L[𝓒] G') : Bilin E F G'' :=
  m.bilinearComp a b

def post (a : G →L[𝓒] G') (m : Bilin E F G) : Bilin E F G' :=
  compL 𝓒 F G G' a ∘L m

def sumB (a b : Bilin E F G) : Bilin E F G := a + b

end

def kickOp : Bilin Qpkt Qpkt Qpkt :=
  (2 : 𝓒)⁻¹ • pre (ContinuousLinearMap.mul 𝓒 Qpkt) vel vel

variable [KPop] [GratingSpectrum]

def crossOp (s : Bank) : Bilin (Ypk × Skt) Ypk Ypk :=
  let p := liftQ ∘L fst 𝓒 Ypk Skt
  let w := den s ∘L p + frost ∘L snd ..
  post collect (sumB
    (post (den s) (pre kickOp p liftQ))
    (post vel (pre (ContinuousLinearMap.mul ..) w (vel ∘L liftQ))))

def combine (o : Bilin Skt Skt Ypk) : Bilin (Skt × Skt) Skt Skt :=
  sumB
    (post (intY .core ∘L kp)
      (pre (crossOp .core) ((liftY ∘L fst ..).prod (snd ..)) liftY))
    (post (intY .spin) (pre o (fst ..) (.id ..)))

-- Assemble the recipe; leaving the moment operator abstract here
-- helps the definitional equality checks.
theorem package
    (moment : Bank → Ypk →L[𝓒] Ypk) (screen : Ypk →L[𝓒] Ypk)
    (hm : ∀ s p, moment s p = (K : 𝓒) • intQ (den s (liftQ p)))
    (hs : ∀ m, screen m = m + moment .spin (Elastic.pad (screen m)))
    (hi : ∀ m, screen (m - moment .spin (Elastic.pad m)) = m) :
    ∃ _ : Data, ∃ _ : Model, Formula := by
  let outer := screen ∘L moment .spin ∘L liftY
  let level := liftY + Elastic.pad ∘L outer
  let disp := impOp + intY .core ∘L moment .core ∘L liftY + intY .spin ∘L outer
  let cross := crossOp
  let outBil := post (screen ∘L kp) (pre (cross .spin) (level.prod 0) level)
  let bil := combine outBil
  let energy := pre kickOp (liftQ ∘L level) (liftQ ∘L level)
  let spinKick := post turn (sumB (post (liftQ ∘L Elastic.pad) outBil) energy)
  let data : Data := { moment, screen, outer, level, disp, cross, outBil, bil, energy, spinKick }
  refine ⟨data, ?_, ?_⟩
  · constructor
    · exact hs
    · exact hi
    · intro p
      change outer p = moment .spin (liftY p + Elastic.pad (outer p))
      rw [ContinuousLinearMap.map_add]
      exact hs (moment .spin (liftY p))
    · intro; rfl
    · intro; rfl
    · intro p q; rfl
    · intro p b q; rfl
  · exact ⟨hm, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end

theorem exists_data [Scale] [KPop] [GratingSpectrum] [KPopBounds] :
    ∃ _ : Data, ∃ _ : Model, Formula := by
  obtain ⟨S, h, g⟩ := inverse_response
  exact package response S (fun _ _ => rfl) h g

end

/-!
## Linear part of mismatch

Including the affine impedance multiplier. Paper II A8.6.
Here we collect its macro, slice, etc. properties; for the
dispersion calculation see Disp.
-/

@[expose] public noncomputable section

variable [Scale]

section
open Label

lemma impOp_at {p i t M} (ht : t ∈ timeTile.dom) (hp : SAt p t i M) :
    SAt (impOp p) t i M :=
  impOp_le ht hp

variable [KPop] [GratingSpectrum] [Data] [Model] [Formula] [KPopBounds]

lemma disp_macro {w p} (hp : Macro w p) : Macro w (disp p) := by
  rw [Model.disp_eq]
  exact ((macro_impOp hp).add
    ((vert_intY _).isMacro (moment_macro _ (vert_liftY.isMacro hp)))).add
      ((vert_intY _).isMacro (outer_macro hp))

lemma disp_kp {p} (hp : kp p = p) : kp (disp p) = disp p := by
  rw [Model.disp_eq]
  have h : kp (liftY p) = liftY p := by rw [← vert_liftY.kp, hp]
  simp only [ContinuousLinearMap.map_add, impOp_kp, ← (vert_intY _).kp, outer_kp hp,
    moment_kp _ h]

lemma disp_star (p) : disp (star p) = star (disp p) := by
  simp only [Model.disp_eq, impOp_star, outer_star, vert_liftY.star, moment_star,
    (vert_intY _).star, star_add]

lemma disp_at {p i t M} (ht : t ∈ timeTile.dom) (hp : SAt p t i M) :
    SAt (disp p) t i (responseCost * M) := by
  rw [Model.disp_eq]
  exact (((impOp_at ht hp).mono (le_mul_of_one_le_left hp.nonneg (by tfast))).add
    ((moment_at _ ht (hp.lift ht)).int ht _)).add ((outer_at ht hp).int ht _)

lemma disp_silent {p} (hp : Silent p) : Silent (disp p) := by
  rintro i ⟨t, z⟩ hx he
  have h : SAt p t i 0 := fun _ => norm_le_zero_iff.mpr (hp i _ ⟨hx.1, trivial⟩ he)
  simpa using disp_at hx.1 h z

end

/-!
## Quadratic density response and its moment

Fixed-time bounds at each label. We need not sum over contributing
pairs, and we need only a speed width coarse enough to include the
whole band, so we aren't tracking the individual resonances here.
-/

section
variable {t y : 𝓡} {M : ℝ} {i : Label}

abbrev narrow (q : 𝓡) : Prop := ‖q - 1‖ ≤ ‖D ^ 2 / K‖

abbrev kickCost : ℝ := Real.exp (6 * Ex.b) * ‖K‖ ^ 2
abbrev beatsCost : ℝ := Real.exp (12 * Ex.b) * ‖K‖ ^ 2
abbrev bilCost : ℝ := ‖D‖ ^ 20 * ‖K‖ ^ 2

/-- At a fixed time, level, and output label, uniformly bound the sizes
of interacting inputs. Charge the grating in pressure units. -/
def Interaction (p : Ypk) (b : Skt) (p' : Ypk) (t y : 𝓡) (i : Label) (M : ℝ) : Prop :=
  ∀ j k, j + k = i → ∀ z z',
    max ‖p j ((t, z), y)‖ (‖K‖ * ‖b j (t, z)‖) * ‖p' k ((t, z'), y)‖ ≤ M

variable {p p' : Ypk} {w : Width} {b : Skt} {r : Fiber}

lemma Interaction.nonneg (h : Interaction p b p' t y i M) : 0 ≤ M :=
  le_trans (by positivity) (h i 0 (add_zero _) 0 0)

/-- Interact a response to the first input with the linear velocity
from the second input. -/
lemma Interaction.flux (h : Interaction p b p' r.t r.y i M)
    {f : Qpkt} {E : ℝ} (he : 0 ≤ E)
    (hf : ∀ j N, (∀ z, max ‖p j ((r.t, z), r.y)‖ (‖K‖ * ‖b j (r.t, z)‖) ≤ N) →
      Along f r j (E * N)) :
    Along (f * vel (liftQ p')) r i (E * (Real.exp (3 * Ex.b) * ‖K‖) * M) := by
  intro z
  apply norm_mul_at_le
  intro j k hi
  rw [norm_mul]
  exact pair_mul (h j k hi) (norm_nonneg _) (fun _ => norm_nonneg _) h.nonneg he (by tfast)
    (fun N hp => hf j N hp z) (fun _ hp' => (Along.lift hp').vel z)

lemma Interaction.kick (h : Interaction p b p' r.t r.y i M) :
    Along (kick (liftQ p) (liftQ p')) r i (kickCost * M) := by
  apply Along.smul _ (by simp)
  let E := Real.exp (3 * Ex.b) * ‖K‖
  rw [show kickCost = E * E by unfold E; tfast]
  exact h.flux (by unfold E; tfast) fun _ _ hp => Along.vel (.lift
    (fun z => (le_max_left _ _).trans (hp z)))

variable [KPop] [KPopBounds] [GratingSpectrum]

lemma Along.waves (hb : Compilation w b) (s)
    (hp : ∀ z, max ‖p i ((r.t, z), r.y)‖ (‖K‖ * ‖b i (r.t, z)‖) ≤ M) :
    Along (waves s p b) r i (Real.exp (6 * Ex.b) * M) := by
  have hp' : Along (liftQ p) r i M :=
    .lift fun z => (le_max_left _ _).trans (hp z)
  refine (hp'.den s).add ?_
  intro z
  have hz : ∀ z, ‖b i (r.t, z)‖ ≤ ‖K‖⁻¹ * M := fun z =>
    (le_inv_mul_iff₀ (by tfast)).mpr ((le_max_right _ _).trans (hp z))
  refine (hb.frost_local i _ (r.dom z) hz).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by tfast) hp'.nonneg

lemma Interaction.beats (h : Interaction p b p' r.t r.y i M)
    (hb : Compilation w b) (s) :
    Along (beats s p b p') r i (beatsCost * M) := by
  apply Along.add
  · refine (h.kick.den s).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) h.nonneg
  · refine (h.flux (by tfast) (fun _ _ => Along.waves hb s)).vel.mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) h.nonneg

lemma waves_compact (hp : Macro w p) (hb : Compilation w b) (s) :
    CompactSym w (waves s p b) :=
  (hp.compactLift.den s).add hb.frost_compact

lemma beats_compact (hp : Macro w p) (hb : Compilation w b)
    (hp' : Macro w p') (s) : CompactSym w (beats s p b p') :=
  ((hp.compactLift.kick hp'.compactLift).den s).add
    ((waves_compact hp hb _).mul hp'.compactLift.vel).vel

/-! ### Speed support -/

omit [GratingSpectrum] in
lemma den_off (s) (f : Qpkt) (i) (hq : ¬narrow r.q) :
    Along (den s f) r i 0 := by
  have h : popK s r.q = 0 :=
    not_ne_iff.mp fun hn => hq ((KPopBounds.properties s).short _ hn)
  intro z
  rw [den_coeff, TrigonometricField.mul_apply, popFld_apply _ (r.dom z),
    show popK s (r.pt z).2 = 0 from h]
  simp

variable [GrateGood]

omit [KPop] [KPopBounds] in
lemma compilation (hb : Macro w b) (hk : kp b = b) : Compilation w b :=
  GrateGood.compile (.of_K hb fun _ hn => by_contra fun hi => hn (kp_off hk hi))

lemma waves_off (hb : Compilation w b) (hk : kp b = b) (hq : ¬narrow r.q)
    (s p i) : Along (waves s p b) r i 0 := by
  refine (den_off _ _ _ hq).add ?_
  intro z
  by_cases hi : i.isK
  · refine norm_le_zero_iff.mpr (not_ne_iff.mp fun hn => hq ?_)
    exact ((hb.frost_detune _ _ (r.dom z) hn).nearK hi).trans (by tfast)
  · rw [GrateGood.frost_zero _ _ (kp_off hk hi)]
    simp

lemma beats_off (hb : Compilation w b) (hk : kp b = b) (hq : ¬narrow r.q)
    (s p p' i) : Along (beats s p b p') r i 0 := by
  refine (den_off _ _ _ hq).add ?_
  have flux : Along (waves s p b * vel (liftQ p')) r i 0 :=
    fun z => norm_mul_at_le fun j _ _ => by
      rw [(waves_off hb hk hq s p j).null z, zero_mul, norm_zero]
  simpa only [mul_zero] using flux.vel

/-! ### Moment of beats -/

variable [Data] [Formula]

omit [KPopBounds] [GrateGood] in
lemma cross_collect (s p b p') : cross s (p, b) p' = collect (beats s p b p') :=
  Formula.cross_eq ..

lemma cross_macro (s) (hp : Macro w p) (hb : Macro w b)
    (hk : kp b = b) (hp' : Macro w p') :
    Macro w (cross s (p, b) p') := by
  rw [cross_collect]
  exact collect_macro (beats_compact hp (compilation hb hk) hp' s)

lemma Interaction.cross (h : Interaction p b p' t y i M) (hb : Macro w b)
    (hk : kp b = b) (ht : t ∈ timeTile.dom) (hy : y ∈ yBand.dom) (s z) :
    ‖cross s (p, b) p' i ((t, z), y)‖ ≤ bilCost * M := by
  rw [cross_collect]
  refine le_trans (b := ‖K‖ * (‖D ^ 2 / K‖ * (beatsCost * M)))
    (collect_width (x := ((t, z), y)) ⟨⟨ht, trivial⟩, hy⟩ {1} ?_) ?_
  · intro q hq
    let r : Fiber := ⟨t, y, q, ht, hy, hq⟩
    refine ⟨1, by simp, ?_⟩
    change _ * ‖Frozen.beats _ _ _ _ _ (r.pt z)‖ ≤ _
    have g := compilation hb hk
    by_cases he : narrow q
    · exact mul_le_mul he (h.beats (r := r) g s z) (norm_nonneg _) (norm_nonneg _)
    · rw [(beats_off (r := r) g hk he s p p' i).null z, norm_zero, mul_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (by tfast) h.nonneg)
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) h.nonneg

end

/-! ## Bounds on quadratic responses -/

section
variable {t : 𝓡} {M : ℝ} {i : Label} {p p' : Skt}

lemma PairAt.nonneg (h : PairAt p p' t i M) : 0 ≤ M :=
  le_trans (by positivity) (h i 0 (add_zero _) 0 0)

variable [KPop] [GratingSpectrum] [Data] [KPopBounds] [Model] [Formula]

lemma PairAt.level (h : PairAt p p' t i M) (ht : t ∈ timeTile.dom)
    {y} (hy : y ∈ yBand.dom) :
    Interaction (level p) 0 (level p') t y i M := by
  intro j k hi z z'
  rw [Pack.zero_apply, TrigonometricField.zero_apply, norm_zero, mul_zero,
    max_eq_left (norm_nonneg _)]
  conv_rhs => rw [← one_mul M, ← mul_one (1 : ℝ)]
  refine pair_mul (h _ _ hi) (norm_nonneg _) (fun _ => norm_nonneg _) h.nonneg
    zero_le_one zero_le_one ?_ ?_
  · exact fun _ hp => (level_at ht hp z y hy).trans_eq (one_mul _).symm
  · exact fun _ hp => (level_at ht hp z' y hy).trans_eq (one_mul _).symm

lemma energy_at (ht : t ∈ timeTile.dom) (h : PairAt p p' t i M) :
    QAt (energy p p') t i (kickCost * M) := by
  rw [Formula.energy_eq]
  intro z y hy q hq
  exact (h.level ht hy).kick (r := ⟨t, y, q, ht, hy, hq⟩) z

lemma outBil_kp (p p') : kp (outBil p p') = outBil p p' := by
  rw [Model.outBil_eq]
  exact screen_kp (kp_kp _)

variable [GrateGood] {w : Width} {b : Skt}

lemma outBil_macro (hp : Macro w p) (hp' : Macro w p') :
    Macro w (outBil p p') := by
  rw [Model.outBil_eq]
  exact screen_macro (cross_macro _ (level_macro hp) .zero (map_zero _) (level_macro hp')).kp

lemma bil_macro (hp : Macro w p) (hb : Macro w b) (hk : kp b = b)
    (hp' : Macro w p') : Macro w (bil (p, b) p') := by
  rw [Model.bil_eq]
  exact ((vert_intY _).isMacro (cross_macro _ (vert_liftY.isMacro hp) hb hk
    (vert_liftY.isMacro hp')).kp).add ((vert_intY _).isMacro (outBil_macro hp hp'))

lemma outBil_at (ht : t ∈ timeTile.dom) (h : PairAt p p' t i M) :
    YAt (outBil p p') t i (bilCost * M) := by
  rw [Model.outBil_eq]
  apply screen_at ht
  apply YAt.proj
  intro z y hy
  exact (h.level ht hy).cross (w := .wide) .zero (map_zero _) ht hy _ z

lemma spinKick_at (ht : t ∈ timeTile.dom) (h : PairAt p p' t i M) :
    QAt (spinKick p p') t i (responseCost * ‖K‖ ^ 2 * M) := by
  rw [Formula.spinKick_eq]
  have ho : QAt (liftQ (Elastic.pad (outBil p p'))) t i (kickCost * M) := by
    refine (((outBil_at ht h).pad ht).mono ?_).lift ht
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) h.nonneg
  intro z y hy q hq
  let r : Fiber := ⟨t, y, q, ht, hy, hq⟩
  have hf : Along (liftQ (Elastic.pad (outBil p p')) + energy p p') r i (kickCost * M) :=
    Along.add (fun z => ho z y hy q hq) (fun z => energy_at ht h z y hy q hq)
  refine (hf.turn z).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by tfast) h.nonneg

lemma bil_at (hb : Macro w b) (hk : kp b = b) (ht : t ∈ timeTile.dom)
    (h : ∀ j k : Label, j + k = i → ∀ z z',
      max ‖p j (t, z)‖ (‖K‖ * ‖b j (t, z)‖) * ‖p' k (t, z')‖ ≤ M) :
    SAt (bil (p, b) p') t i (bilCost * M) := by
  rw [Model.bil_eq]
  have h' : PairAt p p' t i M := fun j k hi z z' =>
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (h j k hi z z')
  refine SAt.add ((YAt.proj ?_).int ht _) ((outBil_at ht h').int ht _)
  intro z y hy
  have dom (u) : ((t, u), y) ∈ ySlab.dom := ⟨⟨ht, trivial⟩, hy⟩
  refine Interaction.cross ?_ hb hk ht hy _ z
  intro j k hi u u'
  rw [liftY_apply _ _ (dom u), liftY_apply _ _ (dom u')]
  exact h _ _ hi _ _

theorem moves_aux : Moves where
  moment_macro := moment_macro
  moment_kp := moment_kp
  screen_macro := screen_macro
  screen_kp := screen_kp
  outer_macro := outer_macro
  outer_kp := outer_kp
  level_macro := level_macro
  level_kp := level_kp
  disp_macro := disp_macro
  disp_silent := disp_silent
  disp_kp := disp_kp
  disp_star := disp_star
  cross_macro s := cross_macro s
  outBil_macro := outBil_macro
  outBil_kp := outBil_kp
  bil_macro := bil_macro

theorem sizes_aux : Sizes where
  moment_at := moment_at
  screen_at := screen_at
  screen_sub := screen_sub
  outer_at := outer_at
  level_at := level_at
  level_sub := level_sub
  disp_at := disp_at
  cross_at s _ _ _ _ hb hk _ _ _ ht h := fun z y hy =>
    Interaction.cross (fun _ _ g _ _ => h _ _ g _ _ y hy) hb hk ht hy s z
  outBil_at := outBil_at
  bil_at hb hk := bil_at hb hk
  energy_at ht h := fun z y hy q hq => (energy_at ht h z y hy q hq).trans
    (mul_le_mul_of_nonneg_right (by tfast) h.nonneg)
  spinKick_at := spinKick_at

end

/-!
## Differentiating through the low-degree model

Paper II A8.6; outgoing spin wave. As we don't have to differentiate
through the grating for the second harmonic, we assume zero grating
input here.

Key points:

* A wave vanishing to the left triggers commutation through the
  frozen transport inverse on the core (and to the left).
* Its pressure-moment contribution at K labels has exact localization,
  so on such contributions the commutation is global.

The latter is also what we need to get through the linear pressure
feedback.
-/

open Compact
open ContinuousLinearMap renaming map_add → ladd, map_smul → lsmul

variable {w : Width}

/-! ### Macro packets localized to K labels -/

section
variable {X : Type} {X₀ : ℕ → Type} [AsymptoticField.Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X} {f g : Packet b}

structure Sharp (w : Width) (f : Packet b) : Prop where
  «macro» : Macro w f
  proj : kp f = f

namespace Sharp

lemma project (hf : Macro w f) : Sharp w (kp f) := ⟨hf.kp, kp_kp _⟩

lemma add (hf : Sharp w f) (hg : Sharp w g) : Sharp w (f + g) :=
  ⟨hf.macro.add hg.macro, by rw [ladd, hf.proj, hg.proj]⟩

lemma dz [Panel b] (hf : Sharp w f) : Sharp w (dz f) :=
  ⟨hf.macro.dz, by rw [← pd_kp, hf.proj]⟩

lemma edge (hf : Sharp w f) (i) {x} (hx : x ∈ b.dom)
    (he : ‖B‖ / ‖K‖ < ‖Frame.z x‖) : f i x = 0 := by
  by_cases hi : Label.isK i
  · exact hf.macro.core.short hi hx he
  rw [← hf.proj]
  simp [kp, hi]

lemma ext (hf : Sharp w f) (hg : Sharp w g)
    (h : ∀ i x, x ∈ b.dom → ‖Frame.z x‖ ≤ Real.exp Ex.b → f i x = g i x) :
    f = g := by
  refine Pack.ext fun i => TrigonometricField.ext fun x hx => ?_
  rcases le_or_gt ‖Frame.z x‖ (Real.exp Ex.b) with hz | hz
  · exact h i x hx hz
  · have he := lt_trans (show ‖B‖ / ‖K‖ < _ by tfast) hz
    rw [hf.edge i hx he, hg.edge i hx he]

end Sharp
end

namespace Sharp

lemma left {f : Qpkt} (hf : Sharp w f) : Left f :=
  .of_core hf.macro.core hf.proj

lemma pad {p} (hp : Sharp w p) : Sharp w (Elastic.pad p) :=
  ⟨Elastic.macro_pad hp.macro, by rw [← Elastic.pad_kp, hp.proj]⟩

lemma liftY {p : Skt} (hp : Sharp w p) : Sharp w (liftY p) :=
  ⟨vert_liftY.isMacro hp.macro, by rw [← vert_liftY.kp, hp.proj]⟩

lemma liftQ {p : Ypk} (hp : Sharp w p) : Sharp w (liftQ p) :=
  ⟨vert_liftQ.isMacro hp.macro, by rw [← vert_liftQ.kp, hp.proj]⟩

variable [Data] [Moves]

lemma moment (s) {p} (hp : Sharp w p) : Sharp w (moment s p) :=
  ⟨Moves.moment_macro _ hp.macro, Moves.moment_kp _ hp.proj⟩

lemma screen {p} (hp : Sharp w p) : Sharp w (screen p) :=
  ⟨Moves.screen_macro hp.macro, Moves.screen_kp hp.proj⟩

lemma level {p} (hp : Sharp w p) : Sharp w (level p) :=
  ⟨Moves.level_macro hp.macro, Moves.level_kp hp.proj⟩

lemma cross (s) {p q} (hp : Sharp w p) (hq : Sharp w q) :
    Sharp w (kp (cross s (p, 0) q)) :=
  project (Moves.cross_macro _ hp.macro .zero (map_zero _) hq.macro)

lemma outBil {p q} (hp : Sharp w p) (hq : Sharp w q) :
    Sharp w (outBil p q) :=
  ⟨Moves.outBil_macro hp.macro hq.macro, Moves.outBil_kp _ _⟩

end Sharp

lemma collect_glue {f g : Qpkt} (hf : Sharp w (collect f)) (hg : Sharp w (collect g))
    (h : Agree zone f g) : collect f = collect g := by
  refine hf.ext hg fun i x hx hz => ?_
  rw [collect_apply _ _ hx, collect_apply _ _ hx]
  exact congrArg (_ • ·) (intervalIntegral_congr fun _ hq =>
    h _ _ ⟨hx, qBand.uIcc_dom hq⟩ (.inr hz))

/-! ### Differentiation in the core -/

lemma dz_kick {f g} (hf : Left f) (hg : Left g) :
    Agree zone (dz (kick f g)) (kick (dz f) g + kick f (dz g)) := by
  simp only [kick, lsmul, pd_mul, ← smul_add]
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (((dz_vel hf).mul_right _).add ((dz_vel hg).mul_left _)).mul_left _

variable [KPop] [GratingSpectrum]

lemma beats_zero (s p q) :
    beats s p 0 q =
      den s (kick (liftQ p) (liftQ q)) + vel (den s (liftQ p) * vel (liftQ q)) := by
  simp only [beats, waves, ContinuousLinearMap.map_zero, add_zero]

lemma dz_beats (s) {p q : Ypk} (hp : Left (liftQ p)) (hq : Left (liftQ q)) :
    Agree zone (dz (beats s p 0 q)) (beats s (dz p) 0 q + beats s p 0 (dz q)) := by
  simp only [beats_zero, vert_liftQ.dz]
  rw [add_add_add_comm]
  simp only [← ladd]
  rw [ladd]
  refine Agree.add ?_ ?_
  · exact (dz_den (hp.kick _) _).trans (agree_den (dz_kick hp hq) _)
  · refine (dz_vel ((hp.den s).mul _)).trans (agree_vel ?_)
    rw [pd_mul]
    exact ((dz_den hp _).mul_right _).add ((dz_vel hq).mul_left _)

/-! ### Global differentiation -/

variable [Data] [Moves] [Formula]

lemma dz_moment (s) {p} (hp : Sharp w p) :
    dz (moment s p) = moment s (dz p) := by
  have hf := (hp.moment s).dz
  have hg := hp.dz.moment s
  simp only [moment_response, response_eq, ← collect_dz, vert_liftQ.dz] at hf hg ⊢
  exact collect_glue hf hg (dz_den hp.liftQ.left _)

lemma dz_cross (s) {p q} (hp : Sharp w p) (hq : Sharp w q) :
    dz (kp (cross s (p, 0) q)) =
      kp (cross s (dz p, 0) q) + kp (cross s (p, 0) (dz q)) := by
  have hf := (hp.cross s hq).dz
  have hg := (hp.dz.cross s hq).add (hp.cross s hq.dz)
  simp only [pd_kp, ← ladd, cross_collect, ← collect_dz, ← collect_kp] at hf hg ⊢
  exact collect_glue hf hg ((dz_beats s hp.liftQ.left hq.liftQ.left).part _)

variable [Model]

lemma dz_screen {p} (hp : Sharp w p) : dz (screen p) = screen (dz p) := by
  apply Eq.symm
  apply screen_ext
  conv_lhs => rw [Model.screen_eq, ladd, dz_moment _ hp.screen.pad, ← Elastic.pad_dz]

lemma dz_outer {p} (hp : Sharp w p) : dz (outer p) = outer (dz p) := by
  simp only [outer_eq, dz_screen (hp.liftY.moment .spin), dz_moment _ hp.liftY, vert_liftY.dz]

lemma dz_level {p} (hp : Sharp w p) : dz (level p) = level (dz p) := by
  simp only [Model.level_eq, ladd, ← Elastic.pad_dz, dz_outer hp, vert_liftY.dz]

lemma dz_outBil {p q} (hp : Sharp w p) (hq : Sharp w q) :
    dz (outBil p q) = outBil (dz p) q + outBil p (dz q) := by
  simp only [Model.outBil_eq, dz_screen (hp.level.cross .spin hq.level),
    dz_cross _ hp.level hq.level, ladd, dz_level hp, dz_level hq]

lemma dz_bil {p q} (hp : Sharp w p) (hq : Sharp w q) :
    dz (bil (p, 0) q) = bil (dz p, 0) q + bil (p, 0) (dz q) := by
  simp only [Model.bil_eq, ladd, ← (vert_intY _).dz, dz_cross _ hp.liftY hq.liftY,
    dz_outBil hp hq, vert_liftY.dz]
  exact add_add_add_comm ..

lemma dz_energy {p q} (hp : Sharp w p) (hq : Sharp w q) :
    Agree zone (dz (energy p q)) (energy (dz p) q + energy p (dz q)) := by
  simp only [Formula.energy_eq, ← dz_level hp, ← dz_level hq, vert_liftQ.dz]
  exact dz_kick hp.level.liftQ.left hq.level.liftQ.left

omit [Model] in
lemma left_energy {p} (hp : Sharp w p) (q) : Left (energy p q) := by
  rw [Formula.energy_eq]
  exact hp.level.liftQ.left.kick _

omit [Model] in
lemma left_drive {p q} (hp : Sharp w p) (hq : Sharp w q) :
    Left (liftQ (Elastic.pad (outBil p q)) + energy p q) :=
  (hp.outBil hq).pad.liftQ.left.add (left_energy hp _)

lemma dz_spinKick {p q} (hp : Sharp w p) (hq : Sharp w q) :
    Agree zone (dz (spinKick p q)) (spinKick (dz p) q + spinKick p (dz q)) := by
  simp only [Formula.spinKick_eq, ← ladd]
  refine (dz_turn (left_drive hp hq)).trans (agree_turn ?_)
  rw [add_add_add_comm]
  simp only [ladd, ← vert_liftQ.dz, ← Elastic.pad_dz, dz_outBil hp hq]
  exact (Agree.refl _ _).add (dz_energy hp hq)

/-! ### Transport at the exit -/

section
omit [Model]

lemma energy_out {p q} (hp : Sharp w p) (hq : Sharp w q)
    (i) {x} (hx : x ∈ qSlab.dom) (hz : x ∈ zone)
    (hs : ‖B‖ / ‖K‖ < ‖Frame.z x‖) :
    stream (energy p q) i x = 0 := by
  have away {f} (hf : Sharp w f) (j) : stream (vel f) j x = 0 := by
    rw [stream_vel hf.left j x hx hz, Pack.neg_apply, TrigonometricField.neg_apply,
      hf.dz.edge j hx hs, neg_zero]
  simp only [Formula.energy_eq, kick, lsmul, stream_mul,
    Pack.smul_apply, TrigonometricField.smul_apply,
    Pack.add_apply, TrigonometricField.add_apply]
  rw [mul_at_zero (fun j _ _ => by rw [away hp.level.liftQ j, zero_mul]),
    mul_at_zero (fun _ k _ => by rw [away hq.level.liftQ k, mul_zero]), add_zero, smul_zero]

lemma spinKick_out {p q} (hp : Sharp w p) (hq : Sharp w q)
    (i) {x} (hx : x ∈ qSlab.dom) (hz : x ∈ zone)
    (hs : ‖B‖ / ‖K‖ < ‖Frame.z x‖) :
    stream (spinKick p q) i x = -(Label.im i * energy p q i x) := by
  simp only [Formula.spinKick_eq, stream_turn (left_drive hp hq) i x hx hz,
    Pack.neg_apply, TrigonometricField.neg_apply, da_apply,
      TrigonometricField.smul_apply, Pack.add_apply, TrigonometricField.add_apply,
    (hp.outBil hq).pad.liftQ.edge i hx hs, zero_add]
  rfl

end

lemma tail_aux : Tail where
  edge hp kp' hq kq := by
    have a : Sharp _ _ := ⟨hp, kp'⟩
    have b : Sharp _ _ := ⟨hq, kq⟩
    refine ⟨dz_bil a b, fun i _ hx hz => dz_energy a b i _ hx (.inr hz),
      fun i _ hx hz => dz_spinKick a b i _ hx (.inr hz), ?_, ?_⟩
    · intro i x hx hz hs
      rw [← stream_at _ _ hx, energy_out a b i hx (.inr hz) hs]
    · intro i x hx hz hs
      rw [← stream_at _ _ hx, spinKick_out a b i hx (.inr hz) hs]

end

public theorem build :
    WStep (KPopBounds GrateGood)
      (Data Model Formula Responds Sizes Moves : Tail) := by
  filter_upwards
  intros
  obtain ⟨d, m, f⟩ := exists_data
  have mo : Moves := moves_aux
  exact ⟨d, m, f, responds_aux, sizes_aux, mo, tail_aux⟩

end HarmonicTransfer.Frozen

end OAI.MathematicalPhysics.NavierStokes
