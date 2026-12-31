module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstCovMesh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom

/-!
# Commuting rough multipliers through generator pickup

In matching the beam stamps with frozen-derivative stencils, a rough coefficient
must move from inside the generator to outside (multiplication at the event).
For an incoming plate row (slow symbol before spatial phase), write generator
pickup as kernel integral. By off-lattice Poisson decay, only wavelength-scale
offsets matter. At those offsets we have a local oscillation estimate with slice
loss for the rough coefficient. No symbolic expansions of the generator for this step.

Putting this estimate to work in the cylinder stamp recurrence, we follow the
comparison through arbitrary wavelength-scale jet reads. At one event compare
dry (base), low-insertion, full-insertion, and stencil-test reads (`Tab`). We want
full minus low equal a linear combination of test-minus-dry, with rack of coefficients
(high metric stencil components, suitably scaled), to high accuracy with slice loss.
The gap functional records the error. Through bilinear operations one uses a product
rule (cross terms easy because *all* deviations from dry save over a wavelength).
When gap meets generator pickup, on the incoming base stamp use the kernel estimate
on its plate approximation. On the plate error, an operator estimate suffices
(full-minus-low term affordable because its generator estimate improves over the one on
the low; stencil term affordable because of small rack). Finally assemble to show
the same comparison on the punctured-space read (`Ticket.table_pair`, `Ticket.table_gap`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance StableAttractors.Price
open Torus Beam Gauge Filter Stat MeasureTheory Tay
open scoped ComplexConjugate Topology Accelerate
attribute [local instance] Run.curr slot_nonempty

/-! ## Kernel formula -/

/-- Tensor row, indexed by slots (cylinder version). -/
abbrev Stack [Trial] := Port → MX ℂ

section
variable [Trial]

/-- Generator pickup on a row: the action of `drive` for the tick-scaled time derivative. -/
def stir (z : X 4) : Spool →ₗ[ℝ] Stack →ₗ[ℝ] Stack :=
  LinearMap.mk₂ ℝ (fun D a i => tick • ∑ j, drive D (z 0) i j • a j)
    (by intros; funext i; simp [add_smul, Finset.sum_add_distrib])
    (by
      intros; funext i
      simp only [map_smul, Pi.smul_apply, smul_assoc, Finset.smul_sum, smul_comm tick])
    (by intros; funext i; simp [smul_add, Finset.sum_add_distrib])
    (by intro c _ _; funext i; simp only [Pi.smul_apply, Finset.smul_sum, smul_comm _ c])

abbrev FoilMat := Polar → MX ℂ

/-- Model row: profile on continuous frequency, sampled with spatial phase. -/
def plate (z : X 4) (a : X 3 → FoilMat) : Stack :=
  fun i => dust • phase i z • a (η tick i) i.2

/-- Generator symbol before skew projection, in tick units. -/
def tooth (D : Spool) (z : X 4) (ξ : X 3) (i : Polar) : Audio :=
  tick • lever i (swatch D ξ z)

/-- Two-frequency amplitude after skew projection. -/
def rub (D : Spool) (y : X 4) (i : Port) (ξ : X 3) (j : Polar) : ℂ :=
  (tooth D y (η tick i) i.2 j - conj (tooth D y ξ j i.2)) / 2

def slideTo (z : X 4) (h : X 3) : X 4 :=
  X.cons (z 0) (h + X.tail z)

def bite (D : Spool) (i j : Port) (y : X 4) : ℂ :=
  conj (phase j y) * cog D i y j.2

/-- Spatial density for building the actual generator matrix. -/
def toothpick (D : Spool) (i j : Port) (y : X 4) : ℂ :=
  (bite D i j y - conj (bite D j i y)) / 2

lemma toothpick_id (D : Spool) (i j : Port) (y : X 4) :
    tick • toothpick D i j y =
      phase i y * conj (phase j y) * rub D y i (η tick j) j.2 := by
  simp [toothpick, bite, cog, spoolRow_spec, rub, tooth]; ring

lemma bite_cp {D : Spool} (hd : ∀ i, CPer (cog D i)) (i j : Port) : CPer (bite D i j) := by
  constructor
  · exact ((phase_cper j).1.star).mul (continuous_apply _ |>.comp (hd i).1)
  · intro k y; simp [bite, (phase_cper j).2 _, (hd i).2 _]

omit [Trial] in
lemma slide_cv (z : X 4) : Continuous (slideTo z) :=
  (continuous_fixed _).comp (continuous_id.add continuous_const)

lemma toothpick_cv {D : Spool} (hd : ∀ i, CPer (cog D i)) (i j : Port) (z : X 4) :
    Continuous (fun h => toothpick D i j (slideTo z h)) :=
  (((bite_cp hd i j).1.sub (bite_cp hd j i).1.star).div_const _).comp (slide_cv z)

lemma integral_toothpick {D : Spool} (hd : ∀ i, CPer (cog D i)) (i j : Port) (z : X 4) :
    ∫ h, toothpick D i j (slideTo z h) ∂μ 3 = drive D (z 0) i j := by
  have h (i j : Port) :
      ∫ h, bite D i j (slideTo z h) ∂μ 3 = listen seats (cog D i) (z 0) j := by
    refine (((bite_cp hd i j).slice (z 0)).2.integral_add z.tail).trans ?_
    rw [listen_apply _ (hd i)]
    simp [bite, phase, hear, k, fc, conj_wave]
  unfold toothpick
  rw [integral_div, integral_sub, integral_conj, h, h]
  · rfl
  · exact integrable_μ ((bite_cp hd i j).1.comp (slide_cv z))
  · exact integrable_μ ((bite_cp hd j i).1.comp (slide_cv z)).star

/-- Integrand writing generator pickup as spatial average over offsets `h`. -/
def scoop (D : Spool) (z : X 4) (b : Stack) (i : Port) (h : X 3) : MX ℂ :=
  tick • ∑ j, toothpick D i j (slideTo z h) • b j

lemma scoop_cv {D : Spool} (hd : ∀ i, CPer (cog D i)) (z : X 4) (b : Stack) (i : Port) :
    Continuous (scoop D z b i) := by
  unfold scoop
  have hc := toothpick_cv hd i
  fun_prop

lemma integral_scoop {D : Spool} (hd : ∀ i, CPer (cog D i)) (z : X 4) (b : Stack) (i : Port) :
    ∫ h, scoop D z b i h ∂μ 3 = stir z D b i := by
  unfold scoop
  rw [integral_smul, integral_finsetSum]
  · simp_rw [integral_smul_const, integral_toothpick hd]
    rfl
  · exact fun j _ => integrable_μ ((toothpick_cv hd i j z).smul continuous_const)

def bitCoat (D : Spool) (a : X 3 → FoilMat) (i : Port) (j : Polar) (y : X 4)
    (ξ : X 3) : MX ℂ :=
  rub D y i ξ j • a ξ j

/-- On an incoming plate, that's a lattice kernel. -/
lemma scoop_plate (D : Spool) (z : X 4) (a : X 3 → FoilMat) (i : Port) (h : X 3) :
    scoop D z (plate z a) i h =
      dust • phase i (slideTo z h) • ∑ j, lattice (bitCoat D a i j (slideTo z h)) h := by
  rw [scoop, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [lattice, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_assoc, toothpick_id, plate, smul_comm _ dust]
  simp only [bitCoat, smul_smul]
  simp only [phase, slideTo, Fin.isValue, X.tail_cons, wave_add, map_mul, conj_wave, mul_assoc]
  rw [mul_left_comm _ (rub ..), wave_neg_mul, mul_one]
  rfl
end

/-! ## Lattice kernels -/

variable [Run]

private lemma hush_mass :
    N.g.MassDom (μ 3) (fun h => (1 + ‖freq • h‖) ^ (-(4 : ℝ))) (freq ^ 3)⁻¹ := by
  let f : X 3 → ℝ := fun h => (1 + ‖h‖) ^ (-(4 : ℝ))
  have hn : Module.finrank ℝ (X 3) = 3 := by simp [X]
  have hi : Integrable f := integrable_one_add_norm (by rw [hn]; norm_num)
  let c := ∫ x, ‖f x‖
  apply MassDom.trans (r := (freq ^ 3)⁻¹ * c) _ (by dominance only)
  apply MassDom.of_mass
  have hp : Ev (0 < freq) := by dominance only [nfreq]
  evt [hp] with hp
  have hm := (μ_le_restrict 3).trans Measure.restrict_le_self
  have hh := hi.comp_smul hp.ne'
  refine ⟨hh.mono_measure hm, le_trans (integral_mono_measure hm
    (ae_of_all _ fun _ => norm_nonneg _) hh.norm) ?_⟩
  have ht := volume.integral_comp_smul_of_nonneg (fun x => ‖f x‖) freq (hR := hp.le)
  rw [hn] at ht
  exact ht.le

lemma port_card : N.Bd 3 (Fintype.card Port : ℋ ℝ) := by
  simpa only [mul_one] using auditorium.card

lemma lattice_cost {b : ℋ (X 3 → MX ℂ)} {c : ℋ ℝ}
    (hc : ∀ ξ : ℋ (X 3), N.g.Dom (b ξ) c) (h : ℋ (X 3)) :
    N.g.Dom (lattice b h) (freq ^ 3 * c) := by
  have : ∀ [Cur], Nonempty (Beam.box seats) := (slot_nonempty seats).map Prod.fst
  refine (budget_sum fun i => show N.g.Dom _ c from ?_).trans ?_
  · have hw : Ev (‖wave (-lat i) h‖ = 1) := Ev.all (norm_wave ..)
    dominance only [hc (spat i), hw]
  · have sb : N.Bd 3 (Nat.cast (R := ℝ) (Fintype.card (Beam.box seats))) := by
      apply port_card.mono_left
      evt []
      rw [Real.norm_natCast, Real.norm_natCast, Nat.cast_le]
      exact Fintype.card_le_of_surjective _ Prod.fst_surjective
    dominance only [sb, nfreq]

open Classical in
/-- Charge c within a wavelength; unit cost otherwise. -/
def rangeCost (c : ℋ ℝ) (u : ℋ (X 3)) : ℋ ℝ := if N.Bd (-1) u then c else 1

/-- Frequency regularity of a spool difference for use in generator pickup.
`c` is the improved size of that spool within one wavelength. -/
structure Remnant (D : ℋ Spool) (z : ℋ (X 4)) (c : ℋ ℝ) : Prop where
  sym (u ξ : ℋ (X 3)) :
    N.g.Sym ⊤ (fun η => swatch D η (slideTo z u)) ξ 1 (rangeCost c u)
  cv : Ev (∀ ξ, Continuous (swatch D ξ))

/-- A unit-cost profile supported in-band. -/
structure Grooved (a : ℋ (X 3 → FoilMat)) : Prop where
  sym (ξ : ℋ (X 3)) : N.g.Sym ⊤ a ξ 1 1
  supp : Ev (tsupport a ⊆ band spanR)

namespace Remnant
variable {D : ℋ Spool} {z : ℋ (X 4)} {c : ℋ ℝ} (h : Remnant D z c)
include h

lemma cog_cp : Ev (∀ i, CPer (cog D i)) := by
  evt [h.cv] with hc
  intro i
  exact ⟨(phase_cper i).1.smul ((lever i.2).continuous.comp (hc (η tick i))),
    spoolRow_per lever D i⟩

lemma tooth_sym (u : ℋ (X 3)) (ξ : ℋ (X 3)) :
    N.g.Sym ⊤ (tooth D (slideTo z u)) ξ 1 (rangeCost c u) := by
  apply Sym.pi
  intro k
  exact ((Sym.const tick_mag.bd.dom).smul (lever_sym k (h.sym u ξ))).mono (by dominance only [nfreq])

lemma rub_sym (u : ℋ (X 3)) (i : ℋ Port) (ξ : ℋ (X 3)) (j : Polar) :
    N.g.Sym ⊤ (fun e => rub D (slideTo z u) i e j) ξ 1 (rangeCost c u) := by
  have hs : N.g.Sym ⊤ (fun e => tooth D (slideTo z u) e j i.2) ξ 1 (rangeCost c u) := by
    obtain ⟨k, hk⟩ := Ev.exists_const i.2
    exact (((h.tooth_sym u ξ).apply j).apply k).congr (by
      evt [hk] with hk; simp [hk])
  have ht := (h.tooth_sym u (η tick i)).val.entry₂ i.2 j
  simp only [rub, div_eq_mul_inv]
  exact (((Sym.const ht).sub (hs.clm Complex.conjCLE.toContinuousLinearMap)).mul
    (Sym.const (show N.g.Dom ((2 : ℂ)⁻¹) 1 from by dominance only))).mono (by dominance only)

variable {a : ℋ (X 3 → FoilMat)} (ha : Grooved a)
include ha

/-- An envelope for integration. Within a wavelength: use pointwise
smallness; outside: use frequency regularity to get kernel decay. -/
lemma kernel (i : ℋ Port) (j : Polar)
    (hc : N.g.Dom (N.val ^ (-4 : ℝ)) c)
    (u : ℋ (X 3)) (hr : Ev (‖u‖ ≤ 6)) :
    N.g.Dom (lattice (bitCoat D a i j (slideTo z u)) u)
      ((1 + ‖freq • u‖) ^ (-(4 : ℝ)) * (freq ^ 3 * c)) := by
  have hs (ξ : ℋ (X 3)) :
      N.g.Sym ⊤ (bitCoat D a i j (slideTo z u)) ξ 1 (rangeCost c u) :=
    ((h.rub_sym u i ξ j).smul ((ha.sym ξ).apply j)).mono (by dominance only)
  unfold rangeCost at hs
  split at hs
  · rename_i hf
    exact (lattice_cost (fun ξ => (hs ξ).val) u).trans (by dominance only [hf, nfreq])
  · rename_i hf
    have hg : GridSym 0 0 (bitCoat D a i j (slideTo z u)) := by
      refine ⟨?_, fun ξ _ => by simp only [Real.rpow_zero]; exact hs ξ⟩
      evt [ha.supp] with ha
      refine (closure_mono ?_).trans ha
      exact fun ξ hξ h => hξ (by simp [bitCoat, h])
    dominance only [nfreq, lattice_decay hr hf hg (-9), hr, hc]

/-- On a plate, get the improved size for generator pickup. -/
lemma pick_cost (hc : N.g.Dom (N.val ^ (-4 : ℝ)) c)
    (i : ℋ Port) :
    N.g.Dom (stir z D (plate z a) i) (dust * c) := by
  have hm : N.g.MassDom (μ 3) (scoop D z (plate z a) i)
      ((freq ^ 3)⁻¹ * (dust * (freq ^ 3 * c))) := by
    apply hush_mass.scale_on _ _ (Ev.all (ae_cube 3))
    · intro u hu
      have hr : Ev (‖u‖ ≤ 6) :=
        hu.mono fun hu => (norm_le_of_mem_cube hu).trans (by linarith only [Real.pi_le_four])
      simp_rw [scoop_plate]
      have hs : N.g.Dom (∑ j, lattice (bitCoat D a i j (slideTo z u)) u)
          ((1 + ‖freq • u‖) ^ (-(4 : ℝ)) * (freq ^ 3 * c)) :=
        Dom.sum _ fun j _ => h.kernel ha i j hc u hr
      have hp : Ev (‖phase i (slideTo z u)‖ = 1) := Ev.all (norm_wave ..)
      dominance only [hs, hp]
    · exact h.cog_cp.mono fun h => (scoop_cv h ..).aestronglyMeasurable
  exact (hm.dom.congr (h.cog_cp.mono fun h => integral_scoop h ..)).trans (by dominance only [nfreq])

end Remnant

open Roll

/-! ## Base groove approximates each scan -/

/-- Plane profile for a stamp (leading polarization times plane jet factor). -/
def groove [Trial] (b : Cell) (w : List (Fin 4)) (z : X 4) (ξ : X 3) : FoilMat :=
  fun j => Complex.I^w.length • injectMX (frontJet b.g (bulb b) w (z, ξ) j)

omit [Run] in
lemma groove_supp [Trial] (b : Cell) (w : List (Fin 4)) :
    tsupport (Function.uncurry (groove b w)) ⊆ tsupport (bulb b) :=
  closure_mono fun p hp h => hp (by
    funext j
    simp [Function.uncurry, groove, frontJet, front, h])

lemma groove_sym {b : ℋ Cell} (hb : Background b) (w : List (Fin 4)) (p : ℋ Phase) :
    N.g.Sym ⊤ (Function.uncurry (groove b w)) p 1 1 := by
  apply Sym.of_tsupport
  intro hp
  have ha := bulb_air hb (hp.mono fun hp => groove_supp _ _ hp)
  have hk := prodUnit (k := rootP b.g) w ((root_sym ha hb.climate).apply)
  apply Sym.pi
  intro j
  exact ((Sym.fixed (Complex.I ^ w.length)).smul
    (((hk.smul (face_damped hb p)).apply j).clm injectMX)).mono
      (by dominance only [w_unit p.1])

lemma chord_grooved {b : ℋ Cell} (hb : Background b) (w : List (Fin 4)) (z : ℋ (X 4)) :
    Grooved (groove b w z) where
  sym ξ := by
    have h := thenSym (fits_pair (Fits.const z) Fits.id) (groove_sym hb w (z, ξ))
    exact h
  supp := by
    evt [bulb_scene hb] with hs
    intro ξ hξ
    exact (hs (z, ξ) (groove_supp _ w (phase_slot hξ (fun _ => id)))).2

section
omit [Run]
variable [Trial]

/-- Stamp for `w` as row function on cylinder, with dust (before demodulation). -/
def cutout (D : Spool) (w : List (Fin 4)) (z : X 4) : Stack :=
  fun i => dust • tile (scan D w i) z

lemma patch_bulb (b : Cell) (k : ℤ) : patchAmp b 0 k = bulb (focus k b) := by
  change bulb (focus k b) + _ = _
  rw [show (DSS.patch k (0 : Cell).g, DSS.patch k (0 : Cell).β) = 0 from rfl, map_zero, add_zero]

lemma plate_error_eq (b : Cell) (k : ℤ) (w : List (Fin 4)) (z : X 4) (i : Port)
    {D : Spool} (hd : drive D = D.gen tick) :
    (cutout D w z - plate z (groove (focus k b) w (torCell z))) i =
      dust • phase i z • Complex.I ^ w.length •
      planeErr tick (DSS.patch k (b.g + (0 : Cell).g)) (patchAmp b 0 k) D w i (torCell z) := by
  simp only [planeErr, patch_bulb, show (0 : Cell).g = 0 from rfl, add_zero, smul_sub, Pi.sub_apply]
  congr 1
  have hp : phase i z = phase i (torCell z) := ((phase_cper i).2 _ _).symm
  rw [hp, smul_smul (Complex.I ^ _), ← mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I,
    neg_neg, one_pow, one_mul, smul_smul]
  simp only [phase, conj_wave, wave_mul_neg, one_smul, cutout, scan, hd]
  rfl

end

/-- For each read of a base stamp we have a plate model to tick accuracy. -/
lemma Ready.plate_fit {s : ℋ Stage} (h : Ready s) (k : ℋ ℤ) (w : List (Fin 4)) (z : ℋ (X 4)) :
    Row (cutout (Cov.dye s k) w z - plate z (groove (focus k s.b) w (torCell z))) tick := by
  apply dust_row port_card; intro i
  have hp : Ev (‖phase i z‖ = 1) := Ev.all (norm_wave ..)
  apply Dom.congr _ ((h.dry.exact_drive k).mono fun hd => (plate_error_eq _ _ _ _ _ hd).symm)
  dominance only [hp, (h.dry.raw_plane k i (torCell z) w).1]

lemma Ready.plate {s : ℋ Stage} (h : Ready s) (k : ℋ ℤ) (w : List (Fin 4)) (z : ℋ (X 4)) :
    ∃ a : ℋ (X 3 → FoilMat), Grooved a ∧ Row (cutout (Cov.dye s k) w z - plate z a) tick := by
  exact ⟨_, chord_grooved (background_focus h.bg k) w (torCell z), h.plate_fit k w z⟩

lemma Row.left {I J : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Fintype J]
    {m : ℋ (I → J → ℂ)} {v : ℋ (J → ℂ)} {t u : ℋ ℝ}
    (h : Row v t) (hm : N.g.Dom (op m) u) :
    Row (fun i => ∑ j, m i j • v j) (u*t) := by
  apply Row.cong (f := act (fun j i => m i j) v) _ (by evt []; funext; simp [act, mul_comm])
  unfold Row
  have hx : Ev (‖rss (act (fun j i => m i j) v)‖ ≤ op m * rss v) := by
    evt []
    rw [Real.norm_of_nonneg (rss_nonneg _), ← op_swap m]
    exact rss_act ..
  unfold Row at h
  dominance only [hx, h, hm]

lemma Row.stir {a : ℋ Stack} {t : ℋ ℝ} (ha : Row a t) {D : ℋ Spool} {e : ℝ}
    (hd : Active e D) (z : ℋ (X 4)) :
    Row (stir z D a) (N.val ^ e * t) := by
  apply Row.pi; intro k; apply Row.pi; intro l
  have hg := (((ha.entry k).entry l).left (hd.bd (z 0)).dom).mul tick_mag.bd.dom
  refine (hg.up (by dominance only)).cong ?_
  evt []
  funext i
  simp [Cov.stir, Finset.sum_apply]

/-! ## The high insertion stencil coefficients -/

/-- A sum with subpower many summands, a given size in sup, and gaining
one derivative in slice. -/
def Hiss (e : ℝ) (v : ℋ Met) : Prop :=
  ∃ (s : ℋ (Finset (Option ℕ))) (f : ℋ (Option ℕ → Met)), N.Bd 0 (Nat.cast (R := ℝ) s.card) ∧
    Ev (v = ∑ i ∈ s, f i) ∧
    ∀ i : ℋ (Option ℕ), Ev (i ∈ s) → ∃ b, 0 ≤ b ∧ b ≤ Iexp ∧
      Cost 0 b .sup e (f i) ∧ Cost 0 b .slice (e-b) (f i)

def hush (τ : ℝ) := -1e-14 * τ

/-- High insertion measured in units of our budget `stepSize`. The
components will be the coefficients to use for frozen comparison. -/
def needle [Trial] (τ : ℝ) (x : Input) : Met :=
  stepSize⁻¹ • high τ x

omit [Run] in
lemma Splits.hush {τ : ℝ} (h : Splits τ) : -1e-14 < Cov.hush τ ∧ Cov.hush τ < 0 := by
  unfold Cov.hush
  constructor <;> linarith only [h.pos, h.hi, I_one]

lemma step_mag : N.Mag radExp stepSize := by unfold stepSize; dominance only [nfreq]

/-- Check costs for each inlet dyad above the split (by Bernstein),
and for one more term (the extra). All strictly save even for a derivative
in slice. -/
lemma Ticket.hiss [Cut] {τ : ℝ} {s : ℋ (Studio τ)} {x : ℋ Input}
    (hx : Ticket s x) : Hiss (hush τ) (needle τ x) := by
  have ht := hx.split
  let f : ℋ (Option ℕ → Met) := fun i => stepSize⁻¹ • i.elim x.2 x.1.piece
  refine ⟨(rowset τ).insertNone, f, ?_, ?_, fun i hi => ?_⟩
  · simp only [Finset.card_insertNone, Nat.cast_add, Nat.cast_one]
    exact (rowset_card τ).add (by dominance only)
  · evt [high_rowset ht] with h
    rw [needle, h, smul_add, Finset.sum_insertNone, Finset.smul_sum]
    exact add_comm ..
  have hd : N.Bd (-radExp) stepSize⁻¹ := by dominance only [step_mag]
  by_cases he : Ev (i = none)
  · obtain ⟨b, hb, hb', hc⟩ := hx.extra
    have hg : Cost 0 b .sup (hush τ - b) (f i) := by
      refine ((hc.smul hd).up ?_).congr (by evt [he] with he; rw [he]; rfl)
      unfold radExp; unfold Iexp at hb'
      linarith only [hb', ht.hush.1]
    exact ⟨b, hb, hb', hg.up (sub_le_self _ hb), hg.toSlice⟩
  obtain ⟨j, hj⟩ := Ev.exists_iff.mp <| (Ev.not_iff.mpr he).mono fun hn =>
    Option.ne_none_iff_exists'.mp hn
  obtain ⟨htop, b, hb, hb', hl⟩ :=
    rowset_mag ht (k := j) (by evt [hi, hj] with hi hj; exact Finset.mem_insertNone.mp hi j hj)
  have hg := ((hx.feeds.size htop hl).smul hd).congr (g := f i)
    (by evt [hj] with hj; rw [hj]; rfl)
  have hn := ht.pos.le.trans hb
  exact ⟨b, hn, hb', (hg.bern hn).mono hn le_rfl (by unfold hush; price only [ht.pos, hb]),
    hg.mono hn le_rfl (by unfold hush; price only [ht.pos, hb])⟩

lemma Hiss.cost {e : ℝ} {v : ℋ Met} (hv : Hiss e v) : Cost 0 Iexp .sup e v := by
  obtain ⟨s, f, hc, he, h⟩ := hv
  apply Cost.congr _ (he.mono Eq.symm)
  exact Cost.sum hc fun i hi => by
    obtain ⟨_, _, hb, hf, _⟩ := h i hi
    exact hf.band_mono le_rfl hb

/-- Scalar cost on cylinder. -/
abbrev Fade (b : ℝ) (m : Mode) (e : ℝ) (f : ℋ (X 4 → ℝ)) :=
  PriceT N 0 b m e (fun (_ _ _ : Unit) => f)

namespace Fade
variable {b e : ℝ} {m : Mode} {f : ℋ (X 4 → ℝ)}

lemma pd (h : Fade b m e f) (a : Fin 4) : Fade b m (e+b) (pd a f) :=
  PriceT.pd h (Few.const ..) (Few.const ..) a

lemma listen (h : Fade b .slice e f) : ∀ᶠ r in mic, N.g.Dom (f r.x) (N.val ^ e * r.b) := by
  simp only [← heard_one]
  exact VoiceT.heard h

lemma diff (h : Fade b m e f) : Ev (Differentiable ℝ f) :=
  ((h.band () () ()).reg.contDiff 1).mono fun hc => hc.differentiable (by simp)

lemma hpd (h : Fade b m e f) (a : Fin 4) : Ev (Hamel.pd a f = StableAttractors.pd a f) :=
  h.diff.mono fun hd => funext fun _ => Hamel.pd_eq (hd _) a

lemma level (h : Fade b .sup e f) (x : ℋ (X 4)) : N.Bd e (f x) := (cap_iff.mp h).2 x

/-- At frequency below hard, can listen with a wavelength-sized error in
position for free. -/
lemma near (hb : 0 ≤ b) (hb' : b < 1)
    (h : Fade b .slice e f) :
    ∀ᶠ r in mic, ∀ y : ℋ (X 4), N.Bd (-1) (y-r.x) →
      N.g.Dom (f y) (N.val^e*r.b) := by
  rw [← add_zero e]
  -- Bootstrap down from Bernstein, gaining 1−b each step.
  refine arch_back (fun d => ∀ e (f : ℋ (X 4 → ℝ)), Fade b .slice e f →
    ∀ᶠ r in mic, ∀ y : ℋ (X 4), N.Bd (-1) (y-r.x) →
      N.g.Dom (f y) (N.val^(e+d)*r.b)) (sub_pos.mpr hb') (1.5*b) ?_ ?_ e f h
  · intro d hd e f h
    apply Eventually.of_forall
    intro r y _
    dominance only [level (h.bern (Few.const ..) (Few.const ..) hb) y, r.ok, hd]
  · intro d hd ih e f h
    filter_upwards [h.listen, eventually_all.mpr fun a => ih _ _ (h.pd a)] with r hr hr' y hy
    have hg := dom_segment fun z hz =>
      ⟨h.diff.mono (fun hd => hd z), fun a => hr' a z (hy.segment_left hz)⟩
    apply Dom.congr _ (Ev.all (sub_add_cancel _ (f r.x)))
    dominance only [hg, hr, hy, hd]

lemma variation (hb : 0 ≤ b) (hb' : b < 1) (hd : Ev (Differentiable ℝ f))
    (h : ∀ a, Fade b .slice e (StableAttractors.pd a f)) :
    ∀ᶠ r in mic, ∀ y : ℋ (X 4), N.Bd (-1) (y-r.x) →
      N.g.Dom (f y - f r.x) (N.val^(e-1)*r.b) := by
  filter_upwards [eventually_all.mpr fun a => near hb hb' (h a)] with r hr y hy
  exact (dom_segment fun z hz =>
    ⟨hd.mono (fun hd => hd z), fun a => hr a z (hy.segment_left hz)⟩).trans (by dominance only [hy])

end Fade

/-- Potentiometer: scalar coefficient for the comparison; affordable in sup
and through first derivatives in slice. -/
structure Pot (e : ℝ) (f : ℋ (X 4 → ℝ)) : Prop where
  cap : Fade Iexp .sup e f
  turn (a : Fin 4) : Fade Iexp .slice e (pd a f)

lemma Pot.slide {e : ℝ} {f : ℋ (X 4 → ℝ)} (h : Pot e f) :
    ∀ᶠ r in mic, ∀ u : ℋ (X 3), N.Bd (-1) u →
      N.g.Dom (f (slideTo r.x u) - f r.x) (N.val^(e-1)*r.b) := by
  filter_upwards [Fade.variation I_nn I_one h.cap.diff h.turn] with r hr u hu
  apply hr
  apply Scale.Bd.mono_left hu
  evt []
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  cases i using Fin.cases with
  | zero => simp [slideTo]
  | succ i => simpa [slideTo, X.tail] using norm_le_pi_norm u i

lemma cost_fade {b e : ℝ} {m : Mode} {v : ℋ Met}
    (h : Cost 0 b m e v) (i : ℋ ℤ) (k : ℋ Mass.Index) :
    Fade b m e (weight i k v) :=
  weighted_price (h.family Unit) i k

lemma Hiss.pot {e : ℝ} {v : ℋ Met} (h : Hiss e v) (i : ℋ ℤ) (k : ℋ Mass.Index) :
    Pot e (weight i k v) := by
  have hc := cost_fade h.cost i k
  refine ⟨hc, fun a => ?_⟩
  obtain ⟨s, f, hs, he, hf⟩ := h
  apply PriceT.congr (PriceT.sum
    (u := fun l (_ _ _ : Unit) => Hamel.pd a (weight i k (f l))) hs _)
  · evt [he, hc.hpd a] with he hd
    funext p _ _
    rw [← hd, he, map_sum, map_sum]
  · intro l hl
    obtain ⟨_, _, hb, _, hl'⟩ := hf l hl
    have hg := cost_fade hl' i k
    refine ((hg.pd a).mono le_rfl hb (by price)).congr ?_
    evt [hg.hpd a] with ha
    rw [ha]

/-! ## Frozen comparisons

Index the four types of test by `Tab`. The gap must be sharp; cross terms are
easy because even low variations save a power over the tick size. -/

/-- Dry (base), stencil sample (a unit-component test scaled by our budget),
actual low insertion, full insertion. -/
inductive Tab
| dry
| test (k : Mass.Index)
| low
| full
deriving DecidableEq, Fintype

/-- Departure from base should cost only this. `radExp` is our budget
exponent; `liftFee` a little larger. -/
def Tab.drop : Tab → ℝ
  | test _ => radExp
  | _ => liftFee

omit [Run] in
lemma Tab.fee (t : Tab) : radExp ≤ t.drop ∧ t.drop ≤ liftFee := by
  cases t <;> simp [Tab.drop, lift_ge]

omit [Run] in
lemma Tab.small (t : Tab) : t.drop < -1 :=
  t.fee.2.trans_lt lift_small

/-- Target gap exponent, strictly better than the budget times tick. -/
def goalExp (τ : ℝ) := radExp - 1 + hush τ

section
omit [Run]
variable {τ : ℝ}

lemma Splits.goal (h : Splits τ) : -3 ≤ goalExp τ ∧ goalExp τ < radExp - 1 := by
  unfold goalExp radExp; constructor <;> linarith [h.hush]

lemma Splits.twice (h : Splits τ) (t : Tab) : 2 * t.drop ≤ goalExp τ := by
  have := t.fee.2
  unfold liftFee at this; unfold goalExp radExp; linarith [h.hush]

abbrev Rack := Mass.Index → ℝ

variable {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- Frozen comparison residual; need to estimate it with slice loss. -/
def gap (p : Rack) : (Tab → E) →ₗ[ℝ] E where
  toFun f := f .full - f .low - ∑ k, p k • (f (.test k) - f .dry)
  map_add' f g := by
    simp only [Pi.add_apply, add_sub_add_comm, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp [smul_sub, smul_comm _ c, Finset.smul_sum]

lemma gap_eval (p : Rack) (f : Tab → E) :
    gap p f = f .full - f .low - ∑ k, p k • (f (.test k) - f .dry) := rfl

lemma gap_const (p : Rack) (x : E) : gap p (fun _ => x) = 0 := by simp [gap_eval]

lemma gap_apply (p : Rack) {ι : Type} (f : Tab → ι → E) (i : ι) :
    gap p f i = gap p (fun t => f t i) := by simp [gap_eval, Finset.sum_apply]

lemma gap_map (p : Rack) (L : E →ₗ[ℝ] F) (f : Tab → E) :
    gap p (fun t => L (f t)) = L (gap p f) := by simp [gap_eval]

lemma gap_sum (p : Rack) {ι : Type} (s : Finset ι) (f : ι → Tab → E) :
    gap p (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, gap p (f i) := by
  rw [← map_sum]; congr; funext t; simp

lemma gap_bilin (p : Rack) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (f : Tab → E) (g : Tab → F) :
    gap p (fun t => B (f t) (g t)) =
      B (f .dry) (gap p g) + B (gap p f) (g .dry)
        + gap p (fun t => B (f t - f .dry) (g t - g .dry)) := by
  rw [← gap_map _ (B _), ← LinearMap.flip_apply B _ (g .dry), ← gap_map,
    ← map_add, ← map_add, ← add_zero (gap p _), ← gap_const p (B (f .dry) (g .dry)), ← map_add]
  congr 1
  funext t
  simp only [Pi.add_apply, map_sub, LinearMap.sub_apply, LinearMap.flip_apply]
  abel

end

section
variable {p : ℋ Rack}

def SoftRack (p : ℋ Rack) : Prop := ∀ k : Mass.Index, N.g.Dom (p k) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma SoftRack.dom {f : ℋ (Tab → E)} {c : ℋ ℝ}
    (hp : SoftRack p) (h : ∀ t : Tab, N.g.Dom (f t) c) : N.g.Dom (gap p f) c := by
  simp_rw [gap_eval]
  refine ((h _).sub (h _)).sub (Dom.sum _ fun k _ => ?_)
  exact ((hp k).smul ((h _).sub (h _))).trans (by dominance only)

variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]

lemma SoftRack.row {f : ℋ (Tab → I → E)} {c : ℋ ℝ}
    (hp : SoftRack p) (h : ∀ t : Tab, Row (f t) c) : Row (gap p f) c := by
  apply Cov.row
  filter_upwards [eventually_all.mpr fun t => (h t).play] with r hr
  simp_rw [gap_apply]
  exact hp.dom hr

omit [NormedSpace ℝ E] in
lemma row_sum {J : Type} [Finite J] {s : Finset J} {f : ℋ (J → I → E)} {c : ℋ ℝ}
    (h : ∀ j, Row (f j) c) : Row (∑ j ∈ s, f j) c := by
  apply row
  filter_upwards [eventually_all.mpr fun t => (h t).play] with r hr
  simp_rw [Finset.sum_apply]
  exact Dom.sum _ fun j _ => hr j

end

section
variable {D : ℋ (Tab → Spool)} {p : ℋ Rack} {z : ℋ (X 4)} {e : ℝ}
    {hsave : ℝ}

-- Operator estimate for remnant applied to a row via decomposition.

lemma row_stir_gap
    (hd : Active (radExp+hsave) (D .full - D .low))
    (ht : ∀ k, Active radExp (D (.test k) - D .dry))
    (hp : ∀ k, N.Bd hsave (p k))
    {a : ℋ Stack} {c : ℋ ℝ} (ha : Row a c) :
    Row (stir z (gap p D) a) (N.val^(radExp+hsave)*c) := by
  have h₁ := ha.stir hd z
  have h₂ (k : Mass.Index) : Row (p k • stir z (D (.test k)-D .dry) a) (N.val^(radExp+hsave)*c) :=
    ((ha.stir (ht k) z).mul (hp k).dom).up (by dominance only)
  apply (h₁.sub (row_sum (s := Finset.univ) h₂)).cong
  evt []
  simp [gap_eval]

end

/-! ## Tabulated spools -/

section
omit [Run]
variable [Trial] {τ : ℝ}

/-- Comparison coefficients on a cylinder. -/
def calRack (τ : ℝ) (x : Input) (i : ℤ) (z : X 4) : Rack :=
  fun k => weight i k (needle τ x) z

/-- Spools for each setting (including full = actual). -/
def rollCall (s : Studio τ) (x : Input) : Tab → ℤ → Spool
  | .dry => basicDeck s
  | .test k => sampleDeck s k
  | .low => lowDeck s x.1
  | .full => whole s x

def reelTab (s : Studio τ) (x : Input) (i : ℤ) (t : Tab) :=
  rollCall s x t i

/-- Update for a stencil sample. -/
def gleam (s : Studio τ) (i : ℤ) (k : Mass.Index) :=
  wash s.toStage s.H i (sampleCell k)

variable (s : Studio τ) (x : Input) (i : ℤ)

lemma test_part (k : Mass.Index) :
    reelTab s x i (.test k) - reelTab s x i .dry = gleam s i k :=
  add_sub_cancel_left _ _

lemma low_part :
    reelTab s x i .low - reelTab s x i .dry =
      wash s.toStage lowWidth i (lowCell τ x.1) :=
  add_sub_cancel_left _ _

lemma full_part :
    reelTab s x i .full - reelTab s x i .low = paint s.toStage s.H i (high τ x) := by
  exact (show ∀ a b c : Spool, a + (b+c) - (a+b) = c by intros; abel) _ _ _

lemma needle_eq : high τ x = stepSize • needle τ x :=
  (smul_inv_smul₀ (Real.rpow_pos_of_pos (zero_lt_one.trans one_lt_freq) _).ne' _).symm

/-- Gap of spool, evaluated at a different point than the one used to freeze
the coefficients. Note the RHS has a difference factor. -/
lemma reel_gap (z y : X 4) (ξ : X 3) :
    swatch (gap (calRack τ x i z) (reelTab s x i)) ξ y =
      ∑ k, (calRack τ x i y k - calRack τ x i z k) • swatch (gleam s i k) ξ y := by
  simp only [swatch, gap_eval, full_part, test_part, calRack, gleam, tile, LinearMap.coe_mk,
    AddHom.coe_mk, Finset.smul_sum,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, paint_apply, needle_eq,
    map_smul, sub_smul, Finset.sum_sub_distrib, sampleCell]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show weight i k (needle τ x) y = weight i k (needle τ x) (torCell y)
      from (weight_per _ _ _ _ _).symm, smul_comm]

lemma cutout_nil (D : Spool) (z : X 4) (j : Port) :
    cutout D [] z j = dust • emitterRow D j z := by rw [cutout, tile_scan]

def startCut (z : X 4) : Spool →ₗ[ℝ] Stack where
  toFun D := cutout D [] z
  map_add' _ _ := by ext1; simp [cutout_nil, smul_add]
  map_smul' c D := by
    ext1; simp [cutout_nil, smul_comm _ c]

lemma cutout_gap_nil (z : X 4) :
    gap (calRack τ x i z) (fun t => cutout (reelTab s x i t) [] z) = 0 := by
  have h : cutout (gap (calRack τ x i z) (reelTab s x i)) [] z = 0 := by
    simp [funext_iff, cutout, tile_scan, emitterRow, spoolRow_spec, reel_gap]
  rw [← h]
  exact gap_map _ (startCut z) _

end

attribute [local instance] Clip.populated
variable {τ : ℝ}

section
variable {s : ℋ (Studio τ)} (hs : Fund s) (i : ℋ ℤ) (k : Mass.Index)
include hs

omit hs [Run] in
lemma gleam_eq [Trial] (s : Studio τ) (i : ℤ) (k : Mass.Index) (z : X 4) (ξ : X 3) :
    swatch (gleam s i k) ξ z =
      stepSize • ∑ m : Clip.Mode s.H, tile (foil s.toStage i k m) z • Clip.cloth m ξ := by
  rw [gleam, sampleCell, map_smul, wash_stitch]
  unfold swatch
  change (stepSize • (_ : Spool)) (torCell z, ξ) = _
  rw [Pi.smul_apply, Finset.sum_apply]
  rfl

omit hs in
private lemma few_sym {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    {ξ : ℋ (X 3)} {f : ℋ (I → X 3 → Dye)}
    (hc : N.Bd 0 (Nat.cast (R := ℝ) (Fintype.card I)))
    (h : ∀ j : ℋ I, N.g.Sym ⊤ (f j) ξ 1 1) :
    N.g.Sym ⊤ (fun η => ∑ j, f j η) ξ 1 1 := by
  have hu (n : ℕ) : Ev (∀ j, CAt n (f j) ξ) := Ev.forall_dep.mpr fun j => (h j).uc n le_top
  refine ⟨fun n _ => ?_, fun w _ _ => ?_⟩
  · evt [hu n] with h
    exact ContDiffAt.sum fun j _ => h j
  · refine ((budget_sum (f := fun j => pds w (f j) ξ) fun j =>
      (h j).bound w le_top).trans (by dominance only [hc])).congr ?_
    evt [hu w.length] with h
    exact (pds_sum w fun j _ => h j).symm

lemma gleam_cv : Ev (∀ ξ, Continuous (swatch (gleam s i k) ξ)) := by
  have hu : Ev (∀ m : Clip.Mode s.H, Continuous (tile (foil s.toStage i k m))) :=
    Ev.forall_dep.mpr fun m =>
      (Fade.diff (foil_price hs.ready hs.width i k m)).mono fun h => h.continuous
  evt [hu] with h
  intro ξ
  simp_rw [show swatch _ _ = _ from funext fun z => gleam_eq s i k z ξ]
  fun_prop

lemma gleam_sym (z : ℋ (X 4)) (ξ : ℋ (X 3)) :
    N.g.Sym ⊤ (fun η => swatch (gleam s i k) η z) ξ 1 stepSize := by
  simp_rw [gleam_eq]
  refine ((Sym.const (show N.g.Dom stepSize stepSize from by dominance only)).smul
    (few_sym ?_ ?_)).mono (by dominance only)
  · simpa only [mul_zero] using Clip.card hs.width
  intro m
  have ha := (Fade.level (foil_price hs.ready hs.width i k m) z).dom
  have hb := Clip.cloth_sym hs.width m ξ
  simp only [Real.rpow_zero] at hb
  exact ((Sym.const ha).smul hb).mono (by dominance only)

lemma gleam_cheap : Cheap radExp (fun (_ : Unit) => gleam s i k) := by
  refine Cheap.up (cheap_wash (q := radExp) hs.width (by norm_num) ?_) (by price)
  intro m _
  simp_rw [sampleCell, map_smul]
  dominance only [step_mag, hs.ready.dab_budget i k m]

end

namespace Ticket
variable [Cut] {s : ℋ (Studio τ)} {x : ℋ Input} (h : Ticket s x) (i : ℋ ℤ)
include h

lemma pot (k : Mass.Index) : Pot (hush τ) (fun z => calRack τ x i z k) := h.hiss.pot i k

lemma dial (z : ℋ (X 4)) (k : Mass.Index) :
    N.Bd (hush τ) (calRack τ x i z k) := (h.pot i k).cap.level z

lemma soft (z : ℋ (X 4)) : SoftRack (calRack τ x i z) :=
  fun k => by dominance only [h.split.hush.2, h.dial i z k]

/-- Near-field difference gain for the coefficients gives the crucial
improvement in the `Remnant` bound. -/
lemma remnant :
    ∀ᶠ r in mic, Remnant (gap (calRack τ x i r.x) (reelTab s x i)) r.x
      (N.val ^ goalExp τ * r.b) := by
  filter_upwards [eventually_all.mpr fun k => (h.pot i k).slide] with r hr
  constructor
  · intro u ξ
    simp only [reel_gap]
    refine Sym.sum _ fun k _ =>
      ((Sym.const Dom.refl).smul (gleam_sym h.toFund i k _ ξ)).mono ?_
    unfold rangeCost
    split
    · rename_i hu
      unfold goalExp
      dominance only [step_mag, hr k u hu]
    · dominance only [step_mag, lift_ge.trans_lt lift_small, h.soft i (slideTo r.x u) k, h.soft i r.x k]
  · have hc : Ev (∀ k, Continuous (fun y => calRack τ x i y k)) :=
      Ev.forall_finite.mpr fun k => (h.pot i k).cap.diff.mono fun h => h.continuous
    evt [hc, Ev.forall_finite.mpr (gleam_cv h.toFund i)] with hc hg
    intro ξ
    simp_rw [show swatch _ _ = _ from funext fun y => reel_gap s x i r.x y ξ]
    exact continuous_finsetSum _ fun k _ => ((hc k).sub continuous_const).smul (hg k ξ)

/-- Scalar deterministic budget. -/
abbrev BareFee (q : ℝ) (D : ℋ Spool) :=
  Cheap q (fun (_ : Unit) => D)

lemma cheap_high :
    BareFee (radExp+hush τ) (reelTab s x i .full - reelTab s x i .low) := by
  simp_rw [full_part]
  apply cheap_fixed h.ready h.width i I_one
  simp only [needle_eq]
  exact h.hiss.cost.smul step_mag.bd

lemma cheap_depart (t : Tab) :
    BareFee t.drop (reelTab s x i t - reelTab s x i .dry) := by
  cases t with
  | dry =>
    simpa only [sub_self, BareFee, map_zero] using
      cheap_fixed (P := Unit) h.ready h.width i (q := Tab.dry.drop)
        I_one (a := 0) (v := 0) Cost.zero
  | low => simp only [low_part]; exact h.party.cheap_low i
  | test k => simp_rw [test_part]; exact gleam_cheap h.toFund i k
  | full =>
    change BareFee liftFee (dye _ _ + adjust _ _ _ - dye _ _)
    simp only [add_sub_cancel_left]
    exact h.party.cheap i

lemma cheap (t : Tab) : BareFee 0 (reelTab s x i t) := by
  have ha := Cheap.up (q' := 0) (h.cheap_depart i t) (by linarith only [t.small])
  have hd : BareFee 0 (reelTab s x i .dry) := h.ready.cheap Unit i
  simpa [BareFee] using Cheap.add ha hd

lemma woven (t : Tab) : Ev (Woven (reelTab s x i t)) := by
  evt [h.ready.dry.woven i, wash_woven, h.toFund.fabric x i] with hd hw hf
  cases t with
  | dry => exact hd
  | test k => exact hd.add (hw _ _ _ _)
  | low => exact hd.add (hw _ _ _ _)
  | full => exact hf

/-- Pickup commutator on an incoming base scan has the required gap cost. -/
lemma pickup (w : List (Fin 4)) :
    ∀ᶠ r in mic, Row
      (stir r.x (gap (calRack τ x i r.x) (reelTab s x i))
        (cutout (reelTab s x i .dry) w r.x))
      (N.val ^ goalExp τ * r.b) := by
  filter_upwards [h.remnant i] with r hr
  obtain ⟨a, ha, hc⟩ := h.ready.plate i w r.x
  change Row (cutout (reelTab s x i .dry) w r.x - plate r.x a) tick at hc
  have hp := dust_row port_card (hr.pick_cost ha (by dominance only [r.ok, h.split.goal.1]))
  have hd := row_stir_gap (D := reelTab s x i) (z := r.x) ((h.cheap_high i).active ())
    (fun k => (h.cheap_depart i (.test k)).active ()) (h.dial i r.x) hc
  apply ((hd.up (by unfold goalExp; dominance only [tick_mag, r.ok])).add hp).cong
  evt []
  rw [map_sub, sub_add_cancel]

end Ticket

/-! ## Following all the stamps -/

abbrev Belt [Trial] := X 4 → Tab → Stack
abbrev Rail := X 4 → Rack

/-- Control of a table of row functions on the cylinder: band; level and departure
in sup; gap in slice. -/
structure Clad (p : ℋ Rail) (e : ℝ) (f : ℋ Belt) : Prop where
  band (t : Tab) (i : ℋ Port) : N.BandT 0 1 (fun z => f z t i)
  level (z : ℋ (X 4)) (t : Tab) : Row (f z t) 1
  depart (z : ℋ (X 4)) (t : Tab) : Row (f z t - f z .dry) (N.val^t.drop)
  skip : ∀ᶠ r in mic, Row (gap (p r.x) (f r.x)) (N.val ^ e * r.b)

namespace Clad

variable {p : ℋ Rail} {e : ℝ} {f g : ℋ Belt}

lemma congr (hf : Clad p e f) (he : Ev (f = g)) : Clad p e g where
  band t i := (hf.band t i).congr (by evt [he] with h; rw [h])
  level z t := (hf.level z t).cong (by evt [he] with h; rw [h])
  depart z t := (hf.depart z t).cong (by evt [he] with h; rw [h])
  skip := hf.skip.mono fun _ hr => hr.cong (by evt [he] with h; rw [h])

lemma add (hf : Clad p e f) (hg : Clad p e g) : Clad p e (fun z => f z + g z) where
  band t i := (hf.band t i).add (hg.band t i)
  level z t := (hf.level z t).add (hg.level z t)
  depart z t := by
    simpa only [Pi.add_apply, add_sub_add_comm] using (hf.depart z t).add (hg.depart z t)
  skip := by
    filter_upwards [hf.skip, hg.skip] with _ h k
    simp only [map_add]; exact h.add k

lemma sum {J : Type} [Fintype J] [Nonempty J] {f : ℋ (J → Belt)}
    (hf : ∀ j : J, Clad p e (f j)) :
    Clad p e (fun z => ∑ j, f j z) := by
  simpa only [Finset.sum_fn] using (Finset.sum_induction_nonempty (fun j => (f j : ℋ Belt))
    (Clad p e)
    (fun _ _ => Clad.add) Finset.univ_nonempty (fun j _ => hf j))

lemma belt_band {b : ℝ} {a : ℋ (X 4 → ℝ)} {v : ℋ (X 4 → MX ℂ)}
    (ha : N.BandT 0 b a) (hb : b ≤ 1) (hv : N.BandT 0 1 v) :
    N.BandT 0 1 (fun z => a z • v z) :=
  (ha.bilin hv (ContinuousLinearMap.lsmul ℝ ℝ)).mono le_rfl (by simpa)

lemma scale (hf : Clad p e f) {a : ℋ (X 4 → ℝ)} (ha : Cap 0 1 0 a) :
    Clad p e (fun z => a z • f z) := by
  have hv (z : ℋ (X 4)) : N.g.Dom (a z) 1 := by dominance only [(cap_iff.mp ha).2 z]
  constructor
  · exact fun t i => belt_band (cap_iff.mp ha).1 le_rfl (hf.band t i)
  · exact fun z t => ((hf.level z t).mul (hv z)).up (by dominance only)
  · intro z t
    simp only [Pi.smul_apply, ← smul_sub]
    exact ((hf.depart z t).mul (hv z)).up (by dominance only)
  · filter_upwards [hf.skip] with r hr
    simp only [map_smul]
    exact (hr.mul (hv r.x)).up (by dominance only)

lemma voice {q : ℝ} (hf : Clad p e f) (hp : ∀ k : Mass.Index, Pot q (fun z => p z k)) :
    VoiceT 0 1 .slice e (fun i z => gap (p z) (f z) i) := by
  refine voiceT ?_ hf.skip
  intro i
  simp only [gap_apply, gap_eval]
  refine ((hf.band .full i).sub (hf.band .low i)).sub (band_sum (Few.const ..) fun k => ?_)
  obtain ⟨j, hj⟩ := Ev.exists_const k
  have hb := ((hp j).cap.band () () ()).mono le_rfl I_one.le
  exact (belt_band hb le_rfl ((hf.band (.test j) i).sub (hf.band .dry i))).congr
    (by evt [hj] with h; rw [h])

def hit [Trial] (l : Fin 4) (f : Belt) : Belt :=
  fun z t i => tick • pd l (fun y => f y t i) z

lemma diff (hf : Clad p e f) :
    Ev (∀ t i, Differentiable ℝ (fun z => f z t i)) :=
  Ev.forall_finite.mpr fun t => Ev.forall_dep.mpr fun i =>
    ((hf.band t i).reg.contDiff 1).mono fun h => h.differentiable (by simp)

lemma voice_hit {v : ℋ (Port → X 4 → MX ℂ)} {m : Mode}
    (hv : VoiceT 0 1 m e v) (l : Fin 4) :
    VoiceT 0 1 m e (fun i z => tick • pd l (v i) z) := by
  have hh := (PriceT.pd hv auditorium.few (Few.const ..) l)
  exact PriceT.up (hh.smul tick_mag.bd) (by price)

omit [Run] in
lemma gap_hit [Trial] (l : Fin 4) (p : Rail) (f : Belt) (z : X 4)
    (hf : ∀ t i, Differentiable ℝ (fun y => f y t i))
    (hp : ∀ k, Differentiable ℝ (fun y => p y k)) :
    gap (p z) (hit l f z) =
      (fun i => tick • pd l (fun y => gap (p y) (f y) i) z)
      + ∑ k, (tick * pd l (fun y => p y k) z) • (f z (.test k) - f z .dry) := by
  ext1 i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, gap_apply,
    gap_eval, hit]
  have hg (k) := (hp k z).fun_smul ((hf (.test k) i z).fun_sub (hf .dry i z))
  rw [pd_sub _ ((hf ..).fun_sub (hf ..)) (DifferentiableAt.fun_sum fun k _ => hg k),
    pd_sub _ (hf ..) (hf ..), pd_sum _ (fun k _ => hg k)]
  simp_rw [fun k => pd_smul l (hp k z) ((hf (.test k) i z).fun_sub (hf .dry i z)),
    fun k => pd_sub l (hf (.test k) i z) (hf .dry i z)]
  simp only [mul_smul, ← smul_sub tick, smul_comm (p z _) tick,
    ← Finset.smul_sum, Finset.sum_add_distrib, ← smul_add]
  rw [sub_add_eq_sub_sub_swap, sub_add_cancel]

/-- `Clad` propagates through a tick-scaled derivative. For the gap, a
commutator term has differentiated coefficient times stencil departure. -/
lemma hit_ok (hf : Clad p (goalExp τ) f)
    (hp : ∀ k, Pot (hush τ) (fun z => p z k)) (l : Fin 4) :
    Clad p (goalExp τ) (hit l f) := by
  have hs (t : Tab) : VoiceT 0 1 .sup 0 (fun i z => hit l f z t i) := by
    refine voice_hit (v := fun i z => f z t i)
      (voiceT_sup (hf.band t) (fun z => Scale.Bd.zero_iff.mpr (hf.level z t))) l
  refine ⟨fun t i => (hs t).band () i (),
    fun z t => Scale.Bd.zero_iff.mp ((hs t).level z), fun z t => ?_, ?_⟩
  · have hv := voice_hit (v := fun i z => f z t i - f z .dry i) (e := t.drop)
      (voiceT_sup (fun i => (hf.band t i).sub (hf.band .dry i))
        (fun z => Scale.Bd.of_dom (hf.depart z t))) l
    refine Row.cong ((hv.level z).dom) ?_
    evt [hf.diff] with hd
    ext1 i
    rw [pd_sub _ (hd ..) (hd ..), smul_sub]
    rfl
  · have hg := hf.voice hp
    filter_upwards [(voice_hit hg l).heard,
      eventually_all.mpr fun k => ((hp k).turn l).listen] with r hr hr'
    unfold Heard at hr
    apply Row.cong _ (by
      evt [hf.diff, Ev.forall_finite.mpr fun k => (hp k).cap.diff] with hd hd'
      exact (gap_hit l p f r.x hd hd').symm)
    refine Row.add hr (row_sum fun k =>
      ((hf.depart r.x (.test k)).mul ((tick_mag.bd.dom).mul (hr' k))).up ?_)
    unfold goalExp
    simp only [Tab.drop]
    dominance only

/-- `Clad` propagates through generator action, provided the gap generator
acting on the dry row has the good estimate. -/
lemma stir_ok (ht : Splits τ)
    (hf : Clad p (goalExp τ) f) (hp : ∀ z : ℋ (X 4), SoftRack (p z))
    {d : ℋ (Tab → Spool)}
    (ha : ∀ t : Tab, Active 0 (d t))
    (hb : ∀ t : Tab, Active t.drop (d t - d .dry))
    (hc : ∀ᶠ r in mic, Row (stir r.x (gap (p r.x) d) (f r.x .dry))
      (N.val^goalExp τ*r.b)) :
    Clad p (goalExp τ) (fun z t => stir z (d t) (f z t)) where
  band t i := by
    refine belt_band (Scale.BandT.const tick_mag.bd.modt) (by price)
      (band_sum auditorium.few fun j => ?_)
    exact (((ha t).pulse i j).band.bilin (hf.band t j)
      (ContinuousLinearMap.lsmul ℝ ℂ)).mono le_rfl (by simp)
  level z t := ((hf.level z t).stir (ha t) z).up (by dominance only)
  depart z t := by
    refine (((hf.level z t).stir (hb t) z).up (by dominance only) |>.add
      (((hf.depart z t).stir (ha .dry) z).up (by dominance only))).cong ?_
    evt []
    simp only [LinearMap.map_sub, LinearMap.sub_apply, sub_add_sub_cancel]
  skip := by
    filter_upwards [hc, hf.skip] with r hr hr'
    apply Row.cong _ (Ev.all (gap_bilin _ _ _ _).symm)
    exact (((hr'.stir (ha .dry) r.x).up (by dominance only)).add hr).add
      ((hp r.x).row (fun t => ((hf.depart r.x t).stir (hb t) r.x).up
        (by dominance only [ht.twice t, r.ok])))

end Clad

open Clad

def pedal [Trial] (a l : Fin 4) : X 4 → ℝ :=
  tile fun z => zone 2 z * dir a z l

def sustain [Trial] (a : Fin 4) (n : ℕ) : X 4 → ℝ :=
  tile fun z => zone 2 z * (-tick * (dir a z 0 * C (z 0) * n))

lemma pad_cap {f : ℋ (X 4 → ℝ)}
    (h : ∀ z : ℋ (X 4), Ev (Large z) → N.g.Sym ⊤ f z 1 1) :
    Cap 0 1 0 (tile (fun z => zone 2 z * f z)) := by
  let g : ℋ (X 4 → ℝ) := fun z => zone 2 z * f z
  have hs : Ev (∀ z ∈ tsupport g, ‖z‖ < Real.pi) :=
    (zone_inside 2).mono fun hh z hz => hh z (tsupport_mul_subset_left hz)
  refine PriceT.band_mono (b := 0) (cap_of_sym le_rfl (Ev.all (tile_per _)) ?_) le_rfl (by price)
  simp only [Real.rpow_zero]
  intro z
  refine sym_tile hs (Sym.of_tsupport fun hz => ?_)
  have hx : Ev (Large (torCell z)) := by
    evt [frame_ok, hz] with hh hz
    exact hh.outer _ (tsupport_mul_subset_left hz)
  exact mulUnit (zone_sym 2 _) (h _ hx)

lemma pedal_cap (a l : Fin 4) : Cap 0 1 0 (pedal a l) :=
  pad_cap fun _ hz => (Beam.dir_sym hz a).1.apply l

lemma sustain_cap (a : Fin 4) (n : ℕ) : Cap 0 1 0 (sustain a n) :=
  pad_cap fun _ hz => ((Sym.const tick_mag.bd.dom.neg).mul
    ((((Beam.dir_sym hz a).1.apply 0).mul (Beam.dir_sym hz a).2).mul
      (Sym.fixed (n : ℝ)))).mono (by dominance only)

omit [Run] in
/-- Stamp recurrence: derivative, lower order and generator terms,
with scalar weights `pedal` and `sustain`. -/
lemma recur [Trial] {D : Spool} (hD : Woven D)
    (hs : FrameOK)
    (a : Fin 4) (w : List (Fin 4)) (z : X 4) (he : drive D (z 0) = drive D (torCell z 0))
    (i : Port) :
    cutout D (a::w) z i =
      (∑ l, pedal a l z • tick • pd l (fun y => cutout D w y i) z)
        + sustain a w.length z • cutout D w z i
        + pedal a 0 z • stir z D (cutout D w z) i := by
  have hd (l : Fin 4) :
      pd l (fun y => cutout D w y i) z = dust • pd l (scan D w i) (torCell z) := by
    change pd l (dust • tile (scan D w i)) z = _
    simp only [pd, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
      fderiv_tile ((hD.scanned w i).okTile hs)]
  have hs' : scan D (a::w) i (torCell z) = zone 2 (torCell z) • scan D (a::w) i (torCell z) := by
    by_cases hn : torCell z ∈ tsupport (zone 1)
    · rw [(hs.overlap _ hn).self_of_nhds, Pi.one_apply, one_smul]
    · rw [hD.scanned _ _ hn, smul_zero]
  simp only [hd]
  simp only [cutout, pedal, sustain, tile, stir, LinearMap.mk₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hs', scan_next, ink, fderiv_eq_sum, he]
  simp only [Axes.coord_pi, mul_smul, neg_smul, smul_comm (dir _ _ _) tick,
    smul_comm (_ : ℝ) dust, smul_comm (_ : ℂ) dust, ← Finset.smul_sum,
    ← smul_neg, ← smul_add, sub_eq_add_neg]

lemma Active.tiled {D : ℋ Spool} {e : ℝ} (h : Active e D) :
    Ev (∀ z : X 4, drive D (z 0) = drive D (torCell z 0)) := by
  have hv : Ev (∀ i j, Per (fun z : X 4 => drive D (z 0) i j)) :=
    Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr fun j => (h.pulse i j).band.reg.per
  evt [hv] with h
  exact fun z => funext fun i => funext fun j => (h i j _ _).symm

def leaves [Trial] (s : Studio τ) (x : Input) (i : ℤ) (w : List (Fin 4)) : Belt :=
  fun z t => cutout (reelTab s x i t) w z

namespace Ticket

lemma start {D : ℋ Spool} {e : ℝ} (h : BareFee e D) :
    VoiceT 0 1 .sup e (fun j z => cutout D [] z j) := by
  simp_rw [cutout_nil]
  exact (((h.carrier.bernPos auditorium.few (by price)).smul dust_mag.bd).mono
    (by price) le_rfl (by price))

variable [Cut] {s : ℋ (Studio τ)} {x : ℋ Input} (h : Ticket s x) (i : ℋ ℤ)
include h

lemma begin_reel : Clad (calRack τ x i) (goalExp τ) (leaves s x i []) where
  band t j := (start (h.cheap i t)).band () j ()
  level z t := Scale.Bd.zero_iff.mp ((start (h.cheap i t)).level z)
  depart z t := by
    apply Row.cong (((start (h.cheap_depart i t)).level z).dom)
    evt []
    exact map_sub (startCut z) _ _
  skip := by
    apply Eventually.of_forall
    intro r
    unfold leaves
    simp only [Row, cutout_gap_nil, rss_zero]; exact Dom.zero

/-- Frozen-stencil comparison for arbitrary wavelength-scaled stamps. -/
lemma stamps (w : List (Fin 4)) :
    Clad (calRack τ x i) (goalExp τ) (leaves s x i w) := by
  induction w with
  | nil => exact h.begin_reel i
  | cons a w hw =>
    have ha (t) : Active 0 (reelTab s x i t) := (h.cheap i t).active ()
    have hr := stir_ok h.split hw (h.soft i) ha
      (fun t => (h.cheap_depart i t).active ()) (h.pickup i w)
    refine (((Clad.sum fun l => (hit_ok hw (h.pot i) l).scale (pedal_cap a l)).add
      (hw.scale (sustain_cap a w.length))).add (hr.scale (pedal_cap a 0))).congr ?_
    evt [frame_ok, Ev.forall_finite.mpr (h.woven i),
      Ev.forall_finite.mpr fun t => (ha t).tiled] with hs hw hd
    funext z t j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    exact (recur (hw t) hs a w z (hd t z) j).symm

end Ticket

/-! ## Reading back at punctured events -/

/-- Comparison coefficients for global readings. -/
def houseRack [Trial] (τ : ℝ) (x : Input) (y : X 4) : Rack :=
  fun k => needle τ x y k.1 k.2

/-- Relay cylinder slice estimates to the global listeners simultaneously.
Assemble norms with a slightly larger cutoff; this nonnegative envelope
hears every active chart. -/
lemma relay {f : ℋ (ℤ → X 4 → Stack)} {q : ℝ}
    (h : ∀ i : ℋ ℤ, VoiceT 0 1 .slice q (fun j z => f i z j)) :
    ∀ᶠ r in antenna, ∀ i : ℋ ℤ, Ev (atPatch i r.x ∈ tsupport (zone 1)) →
      Row (f i (atPatch i r.x)) (N.val^q * r.b) := by
  let g : ℋ (ℤ → X 4 → ℝ) := fun i z => rss (f i z)
  have ha : ∀ᶠ r in antenna, N.g.Dom (assemble 2 g r.x) (N.val^q * r.b) := by
    simp only [← heard_one]
    refine antenna_heard (tone_assemble _ ?_)
    intro i
    have hc : Ev (CPer (g i)) := by
      evt [(h i).tone.cper] with h
      exact ⟨rss_continuous (fun j => (h () j ()).1), fun k z =>
        congrArg rss (funext fun j => (h () j ()).2 _ _)⟩
    refine ((mic_tone (hc.mono fun h _ => h)).mp ?_).congr ?_
    · simp only [heard_one]
      exact (h i).heard
    · evt [hc] with hc
      funext _ _ _
      exact (tile_id hc.2).symm
  filter_upwards [ha] with r hr i hi
  apply hr.mono_left
  evt [frame_ok, zone_spec 2, mem_patches, hi] with hs hz hp hi
  rw [Real.norm_of_nonneg (rss_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  have hm := hp r.x r.x (by constructor <;> linarith only [len_nonneg r.x]) i (hs.inner _ hi)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) hm)
  · rw [(hs.overlap _ hi).eq_of_nhds, Pi.one_apply, one_smul]
  · exact mul_nonneg (hz.1 _).1 (rss_nonneg _)

section
omit [Run]
variable [Trial]

/-- The jet rows for one event, for all versions at once. -/
def table (s : Studio τ) (x : Input) (w : List (Fin 4)) (y : X 4) (t : Tab) :=
  message (rollCall s x t) w y y

open Classical in
/-- Route between chart and global readings. On an active chart, demodulate
and put back the local wavelength scaling. -/
def EQGain (w : List (Fin 4)) (z : X 4) : Stack →ₗ[ℝ] Stack :=
  if z ∈ tsupport (zone 1) then {
    toFun b j := u z ^ w.length • conj (phase j z) • b j
    map_add' _ _ := by funext j; simp [smul_add]
    map_smul' c _ := by funext j; simp [smul_comm _ c]
  } else 0

lemma gain_cut (hs : FrameOK) {D : Spool} (hw : Woven D) (w : List (Fin 4)) (z : X 4) :
    EQGain w z (cutout D w z) = fun j => dust • demod D w j z := by
  funext j
  unfold EQGain
  split
  · rename_i hz
    simp [demod, cutout, tile, Large_tile (hs.inner _ hz), smul_comm dust,
      smul_comm (_ ^ _ : ℝ) (conj _)]
  · rename_i hz
    simp [hw.demodulated _ _ hz]

lemma cal_house (hs : FrameOK) (x : Input) {y : X 4} (c : ClassId)
    (hz : spot y y c ∈ tsupport (zone 1)) :
    calRack τ x (pick y c) (spot y y c) = houseRack τ x y := by
  ext1 k
  change (zone 2 (torCell _) • needle τ x (lab _ (torCell _))) _ _ = _
  rw [Large_tile (hs.inner _ hz), (hs.overlap _ hz).self_of_nhds, Pi.one_apply,
    one_smul, spot, lab_patch]
  rfl

end

lemma gain_row (w : List (Fin 4)) (z : ℋ (X 4)) {b : ℋ Stack} {a : ℋ ℝ}
    (h : Ev (z ∈ tsupport (zone 1)) → Row b a) :
    Row (EQGain w z b) a := by
  apply row
  by_cases hz : Ev (z ∈ tsupport (zone 1))
  · have hl : Ev (Large z) := by evt [frame_ok, hz] with hs hz; exact hs.inner _ hz
    filter_upwards [(h hz).play] with r hr
    have hp : Ev (‖phase r.i z‖ = 1) := Ev.all (norm_wave ..)
    have he : Ev (EQGain w z b r.i = u z ^ w.length • conj (phase r.i z) • b r.i) :=
      hz.mono fun hz => by rw [EQGain, ite_eq_left hz]; rfl
    dominance only [he, hp, hr, u_mag hl]
  · exact Eventually.of_forall fun _ =>
      Dom.zero.congr ((Ev.not_iff.mpr hz).mono fun hz => by simp [EQGain, hz])

lemma class_row {E : Type} [NormedAddCommGroup E] {f : ℋ (Wire → E)} {a : ℋ ℝ}
    (h : ∀ c : ℋ ClassId, Row (fun j => f (c, j)) a) : Row f a := by
  unfold Row at *
  have he : N.g.Dom (rss f ^ 2) (a ^ 2) := by
    simp only [(fun [Cur] => rss_prod f), rss_sq]
    exact budget_class fun i => (h i).norm.pow _
  dominance only [he]

namespace Ticket
variable [Cut] {s : ℋ (Studio τ)} {x : ℋ Input} (h : Ticket s x)
include h

lemma table_eq (w : List (Fin 4)) (y : ℋ (X 4)) (c : ℋ ClassId) :
    Ev (∀ t, EQGain w (spot y y c) (leaves s x (pick y c) w (spot y y c) t) =
      fun j => table s x w y t (c, j)) := by
  apply Ev.forall_finite.mpr
  intro t
  evt [frame_ok, h.woven (pick y c) t] with hs hw
  exact gain_cut hs hw w _

/-- At every point: level, departure from dry. -/
lemma table_pair (w : List (Fin 4)) (y : ℋ (X 4)) (t : Tab) :
    Row (table s x w y t) 1 ∧ Row (table s x w y t - table s x w y .dry) (N.val^t.drop) := by
  refine ⟨class_row fun c => ?_, class_row fun c => ?_⟩
  · apply (gain_row w (spot y y c) fun _ =>
      (h.stamps (pick y c) w).level (spot y y c) t).cong
    exact (h.table_eq w y c).mono fun he => he t
  · apply (gain_row w (spot y y c) fun _ =>
      (h.stamps (pick y c) w).depart (spot y y c) t).cong
    evt [h.table_eq w y c] with he
    rw [map_sub, he, he]
    rfl

/-- For slice listeners, our comparison for jet rows.
Use `relay` on the chart gap and apply `EQGain` as before.
Global and chart gap agree where the chart is active. -/
lemma table_gap (w : List (Fin 4)) :
    ∀ᶠ r in antenna, Row (gap (houseRack τ x r.x) (table s x w r.x))
      (N.val ^ goalExp τ * r.b) := by
  have hc := relay (f := fun i z => gap (calRack τ x i z) (leaves s x i w z))
    (fun i => (h.stamps i w).voice (h.pot i))
  filter_upwards [hc] with r hr
  refine class_row fun c => ?_
  apply (gain_row w (spot r.x r.x c) (b := gap (houseRack τ x r.x)
    (leaves s x (pick r.x c) w (spot r.x r.x c))) _).cong
  · evt [h.table_eq w r.x c] with he
    rw [← gap_map]
    funext j
    simp only [he, gap_apply]
  · intro hz
    refine (hr _ hz).cong ?_
    evt [frame_ok, hz] with hs hz
    rw [← cal_house hs _ _ hz]
    rfl

end Ticket

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
