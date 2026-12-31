module

public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
public import OAI.Analysis.Calculus.RightDerivative.Calculus
import OAI.Analysis.Calculus.JointSpatial.Calculus

/-! # Stating wellposedness for chambers

Canonical solutions allow restriction to prefixes without changing the function.
Our continuation criteria hence have the form: assuming a bound for the terminal
value at every time where the solution exists, prove the solution exists globally.

This file covers equations, solution selectors (including `chamberSpeed`: speed argument
multiplying the self-induced velocity), restriction, causality, and the definitions of
`Regular` etc. (existence through b) and `Visc` (good viscosity).
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace Vorticity

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝕜 : Type} [RCLike 𝕜] {k : ℕ∞ω} {L a b : ℝ}

/-! ## Regularity -/

section
variable {T : Type*} [TopologicalSpace T]
variable {I J : Set T} {f g : T → V d → E}

theorem SpatiallyPeriodic.of_le {f : V d → E} (hf : SpatiallyPeriodic k L f) {j : ℕ∞ω} (hj : j ≤ k) :
    SpatiallyPeriodic j L f :=
  ⟨hf.smooth.of_le hj, hf.per⟩

theorem CxPer.slice (hf : CxPer k L f I) (t : T) (ht : t ∈ I) :
    SpatiallyPeriodic k L (f t) :=
  ⟨hf.toSpatialContDiffOn.contDiff ht, hf.per t ht⟩

theorem CxPer.of_le (hf : CxPer k L f I) {j : ℕ∞ω} (hj : j ≤ k) :
    CxPer j L f I :=
  ⟨hf.toSpatialContDiffOn.of_le hj, hf.per⟩

theorem CxPer.mono (hf : CxPer k L f I) (h : J ⊆ I) :
    CxPer k L f J where
  toSpatialContDiffOn := hf.toSpatialContDiffOn.mono (prod_mono h Subset.rfl)
  per t ht := hf.per t (h ht)

theorem CxPer.congr (hf : CxPer k L f I) (he : EqOn g f I) :
    CxPer k L g I where
  toSpatialContDiffOn := hf.toSpatialContDiffOn.congr fun _ _ hx => EventuallyEq.of_eq (he hx.1)
  per _ ht := he ht ▸ hf.per _ ht

end

variable {I J : Set ℝ}

section
variable {f g : ℝ → V d → E}

theorem CxRPer.per (hf : CxRPer k L f I) (t : ℝ) (ht : t ∈ I) :
    IsPer L (f t) :=
  (hf.slice t ht).per

theorem CxRPer.of_le (hf : CxRPer k L f I) {j : ℕ∞ω} (hj : j ≤ k) :
    CxRPer j L f I where
  slice t ht := (hf.slice t ht).of_le hj
  bdd i hi := hf.bdd i (hi.trans hj)
  tendsto i hi := hf.tendsto i (hi.trans hj)

theorem CxRPer.mono (hf : CxRPer k L f I) (h : J ⊆ I) :
    CxRPer k L f J where
  slice t ht := hf.slice t (h ht)
  bdd i hi := (hf.bdd i hi).imp fun _ hb t ht => hb t (h ht)
  tendsto i hi t ht :=
    (hf.tendsto i hi t (h ht)).mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ h))

theorem CxRPer.congr (hf : CxRPer k L f I) (he : EqOn g f I) :
    CxRPer k L g I where
  slice t ht := he ht ▸ hf.slice t ht
  bdd i hi := (hf.bdd i hi).imp fun _ hb t ht => he ht ▸ hb t ht
  tendsto i hi t ht := by
    refine (hf.tendsto i hi t ht).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs using by rw [he hs.1, he ht]

theorem MeasPer.mono {m : ℕ} (hf : MeasPer m L f I) (h : J ⊆ I) :
    MeasPer m L f J where
  slice t ht := hf.slice t (h ht)
  bdd := hf.bdd.imp fun _ hb t ht => hb t (h ht)
  meas x := (hf.meas x).mono_set h

end

/-! ## Restriction and congruence

We include right-open congruences to glue solutions on consecutive closed intervals.
-/

variable {ν ν' : ℝ → 𝕜}

namespace TransportEquation

variable [NormedSpace 𝕜 E]
variable {B : (V d → V d 𝕜) → (V d → E) → V d → E}
variable {v v' : ℝ → V d → V d 𝕜} {F F' u u' : ℝ → V d → E}

theorem hasDtR (h : TransportEquation B ν v F u I) :
    HasDtR u (fun t x => ν t • coordLaplacian (u t) x - B (v t) (u t) x + F t x) I :=
  h

theorem mono (h : TransportEquation B ν v F u I) (hs : J ⊆ I) :
    TransportEquation B ν v F u J :=
  h.hasDtR.mono hs

theorem congr (h : TransportEquation B ν v F u I)
    (hn : EqOn ν' ν I) (hv : EqOn v' v I) (hF : EqOn F' F I) (hu : EqOn u' u I) :
    TransportEquation B ν' v' F' u' I := by
  refine h.hasDtR.congr hu (fun t ht => ?_)
  rw [hn ht, hv ht, hu ht, hF ht]

theorem congr_Ico (h : TransportEquation B ν v F u (Icc a b))
    (hn : EqOn ν' ν (Ico a b)) (hv : EqOn v' v (Ico a b)) (hF : EqOn F' F (Ico a b))
    (he : EqOn u' u (Icc a b)) :
    TransportEquation B ν' v' F' u' (Icc a b) :=
  HasDtR.congr_Ico h he fun _ ht => by rw [hn ht, hv ht, hF ht, he (Ico_subset_Icc_self ht)]

end TransportEquation

local notation "VF" => R3 → V 3 𝕜
variable {v v' H H' F F' w w' : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}

theorem VorticityEquation.trEq {u : ℝ → VF}
    (h : VorticityEquation ν v F u I) : TransportEquation lieTwo ν v F u I := h

theorem VorticityEquation.mono (hw : VorticityEquation ν v F w I) (h : J ⊆ I) :
    VorticityEquation ν v F w J :=
  hw.trEq.mono h

theorem VorticityEquation.congr (hw : VorticityEquation ν v F w I)
    (hn : EqOn ν' ν I) (hv : EqOn v' v I) (hF : EqOn F' F I) (he : EqOn w' w I) :
    VorticityEquation ν' v' F' w' I :=
  hw.trEq.congr hn hv hF he

theorem VorticityEquation.congr_Ico (hw : VorticityEquation ν v F w (Icc a b))
    (hn : EqOn ν' ν (Ico a b)) (hv : EqOn v' v (Ico a b)) (hF : EqOn F' F (Ico a b))
    (he : EqOn w' w (Icc a b)) :
    VorticityEquation ν' v' F' w' (Icc a b) :=
  hw.trEq.congr_Ico hn hv hF he

theorem Impulses.trEq {u : ℝ → VF} (h : Impulses ν v F u I) : TransportEquation lieOne ν v F u I := h

theorem Impulses.mono (hw : Impulses ν v F w I) (h : J ⊆ I) :
    Impulses ν v F w J :=
  hw.trEq.mono h

theorem Impulses.congr (hw : Impulses ν v F w I)
    (hn : EqOn ν' ν I) (hv : EqOn v' v I) (hF : EqOn F' F I) (he : EqOn w' w I) :
    Impulses ν' v' F' w' I :=
  hw.trEq.congr hn hv hF he

section
variable [NormedSpace 𝕜 E] {P P' u u' : ℝ → R3 → E}

theorem Passive.trEq {F : ℝ → R3 → E} (h : Passive ν v F u I) :
    TransportEquation advect ν v F u I := h

theorem Passive.mono (hw : Passive ν v P u I) (h : J ⊆ I) :
    Passive ν v P u J :=
  hw.trEq.mono h

theorem Passive.congr (hw : Passive ν v P u I)
    (hn : EqOn ν' ν I) (hv : EqOn v' v I) (hF : EqOn P' P I) (he : EqOn u' u I) :
    Passive ν' v' P' u' I :=
  hw.trEq.congr hn hv hF he

end

theorem MildVorticityEquation.mono (hw : MildVorticityEquation ν v F w I) (h : J ⊆ I) :
    MildVorticityEquation ν v F w J :=
  fun s hs t ht => hw s (h hs) t (h ht)

theorem MildVorticityEquation.congr_ae (hw : MildVorticityEquation ν v F w I) (hI : I.OrdConnected)
    (hn : ν' =ᵐ[volume.restrict I] ν) (hv : v' =ᵐ[volume.restrict I] v)
    (hF : F' =ᵐ[volume.restrict I] F) (he : EqOn w' w I) :
    MildVorticityEquation ν' v' F' w' I := by
  intro s hs t ht hst x
  have hν {u} (hu : u ∈ I) : (∫ r in u..t, ν' r) = ∫ r in u..t, ν r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict hn] with r hr hm
    exact hr (hI.uIcc_subset hu ht (uIoc_subset_uIcc hm))
  rw [he ht, hν hs, he hs, hw s hs t ht hst x, add_right_inj]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hv, ae_imp_of_ae_restrict hF] with τ ev ef hτ
  have hm := hI.uIcc_subset hs ht (uIoc_subset_uIcc hτ)
  rw [hν hm, ev hm, he hm, ef hm]

theorem MildVorticityEquation.congr (hw : MildVorticityEquation ν v F w I) (hI : I.OrdConnected)
    (hn : EqOn ν' ν I) (hv : EqOn v' v I) (hF : EqOn F' F I) (he : EqOn w' w I) :
    MildVorticityEquation ν' v' F' w' I :=
  hw.congr_ae hI (hn.aeEq_restrict hI.measurableSet)
    (hv.aeEq_restrict hI.measurableSet) (hF.aeEq_restrict hI.measurableSet) he

theorem MildVorticityEquation.congr_Ico (hw : MildVorticityEquation ν v F w (Icc a b))
    (hn : EqOn ν' ν (Ico a b)) (hv : EqOn v' v (Ico a b)) (hF : EqOn F' F (Ico a b))
    (he : EqOn w' w (Icc a b)) :
    MildVorticityEquation ν' v' F' w' (Icc a b) := by
  refine hw.congr_ae ordConnected_Icc ?_ ?_ ?_ he <;>
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm] <;>
    apply EqOn.aeEq_restrict _ measurableSet_Ico <;> assumption

theorem induced_congr (L : ℝ) (hv : EqOn v v' I) (hw : EqOn w w' I) :
    EqOn (induced L v w) (induced L v' w') I := by
  intro t ht
  funext x
  rw [induced, induced, hv ht, hw ht]

/-! ## Solution selectors -/

theorem Chamber.select_initial {X : Type*}
    (P : (ℝ → X) → Set ℝ → Prop) (a : ℝ) (f : X) :
    select P a f a = f := by
  unfold select
  split
  · rename_i h
    exact h.choose_spec.2
  · rfl

theorem Chamber.select_congr {X : Type*} {P Q : (ℝ → X) → Set ℝ → Prop} {f : X} {a t : ℝ}
    (he : ∀ u, P u (Icc a t) ↔ Q u (Icc a t)) :
    select P a f t = select Q a f t := by
  classical
  let terminal (R : (ℝ → X) → Prop) :=
    if h : ∃ u, R u ∧ u a = f then h.choose t else f
  exact congrArg terminal (funext fun u => propext (he u))

section
variable [NormedSpace 𝕜 E] {v v' : ℝ → V d → V d 𝕜} {F F' : ℝ → V d → E} {f : V d → E}
variable (B : (V d → V d 𝕜) → (V d → E) → V d → E)

theorem Chamber.trSelect_initial : trSelect B L ν v F a f a = f :=
  select_initial ..

theorem Chamber.trSelect_congr_Ico
    (hn : EqOn ν ν' (Ico a b)) (hv : EqOn v v' (Ico a b)) (hF : EqOn F F' (Ico a b)) :
    EqOn (trSelect B L ν v F a f) (trSelect B L ν' v' F' a f) (Icc a b) := by
  intro t ht
  have hI : Ico a t ⊆ Ico a b := Ico_subset_Ico_right ht.2
  apply select_congr
  intro u
  apply and_congr_right
  intro _
  exact ⟨fun h => h.congr_Ico (hn.symm.mono hI) (hv.symm.mono hI) (hF.symm.mono hI) (eqOn_refl ..),
    fun h => h.congr_Ico (hn.mono hI) (hv.mono hI) (hF.mono hI) (eqOn_refl ..)⟩

theorem Chamber.trSelect_congr
    (hn : EqOn ν ν' (Icc a b)) (hv : EqOn v v' (Icc a b)) (hF : EqOn F F' (Icc a b)) :
    EqOn (trSelect B L ν v F a f) (trSelect B L ν' v' F' a f) (Icc a b) :=
  have i : Ico a b ⊆ Icc a b := Ico_subset_Icc_self
  trSelect_congr_Ico B (hn.mono i) (hv.mono i) (hF.mono i)

end

@[simp]
theorem vorts_initial : vorts L ν v F a f a = f :=
  Chamber.trSelect_initial _

theorem vorts_congr (hne : EqOn ν ν' (Icc a b))
    (hve : EqOn v v' (Icc a b)) (hFe : EqOn F F' (Icc a b)) :
    EqOn (vorts L ν v F a f) (vorts L ν' v' F' a f) (Icc a b) :=
  Chamber.trSelect_congr lieTwo hne hve hFe

theorem vorts_congr_Ico (hn : EqOn ν ν' (Ico a b))
    (hv : EqOn v v' (Ico a b)) (hF : EqOn F F' (Ico a b)) :
    EqOn (vorts L ν v F a f) (vorts L ν' v' F' a f) (Icc a b) :=
  Chamber.trSelect_congr_Ico lieTwo hn hv hF

@[simp]
theorem impulse_initial : impulse L ν v F a f a = f :=
  Chamber.trSelect_initial _

theorem impulse_congr (hne : EqOn ν ν' (Icc a b))
    (hve : EqOn v v' (Icc a b)) (hFe : EqOn F F' (Icc a b)) :
    EqOn (impulse L ν v F a f) (impulse L ν' v' F' a f) (Icc a b) :=
  Chamber.trSelect_congr lieOne hne hve hFe

section
variable [NormedSpace 𝕜 E] {F F' : ℝ → R3 → E} {f : R3 → E}

@[simp]
theorem passive_initial : passive L ν v F a f a = f :=
  Chamber.trSelect_initial _

theorem passive_congr (hne : EqOn ν ν' (Icc a b))
    (hve : EqOn v v' (Icc a b)) (hFe : EqOn F F' (Icc a b)) :
    EqOn (passive L ν v F a f) (passive L ν' v' F' a f) (Icc a b) :=
  Chamber.trSelect_congr advect hne hve hFe

end

/-! ## Chamber with speed

This version allows a scalar "speed" multiplying the self-induced velocity;
the viscosity and prescribed drift are assumed to already include any speed
factor. We keep a parallel API so that clients not needing this generality
can simply omit the speed argument.
-/

variable {σ σ' : ℝ → 𝕜}

def inducedSpeed (L : ℝ) (σ : ℝ → 𝕜) (H w : ℝ → VF) (t : ℝ) : VF :=
  H t + σ t • biotSavart L (w t)

def chamberSpeed (L : ℝ) (ν σ : ℝ → 𝕜) (H F : ℝ → VF) : ℝ → (VF) → ℝ → VF :=
  Chamber.select (fun w I => CxPer 2 L w I ∧ MildVorticityEquation ν (inducedSpeed L σ H w) F w I)

theorem inducedSpeed_congr (L : ℝ) {I : Set ℝ}
    (hs : EqOn σ σ' I) (hH : EqOn H H' I) (hw : EqOn w w' I) :
    EqOn (inducedSpeed L σ H w) (inducedSpeed L σ' H' w') I := by
  intro t ht
  rw [inducedSpeed, inducedSpeed, hs ht, hH ht, hw ht]

@[simp]
theorem chamberSpeed_initial : chamberSpeed L ν σ H F a f a = f :=
  Chamber.select_initial ..

theorem inducedSpeed_one : inducedSpeed (𝕜 := 𝕜) L 1 = induced L := by
  funext H w t x
  simp [inducedSpeed, induced]

theorem chamberSpeed_one : chamberSpeed L ν 1 = chamber L ν := by
  unfold chamberSpeed chamber
  rw [inducedSpeed_one]

theorem chamberSpeed_congr_Ico (hne : EqOn ν ν' (Ico a b)) (hse : EqOn σ σ' (Ico a b))
    (hHe : EqOn H H' (Ico a b)) (hFe : EqOn F F' (Ico a b)) :
    EqOn (chamberSpeed L ν σ H F a f) (chamberSpeed L ν' σ' H' F' a f) (Icc a b) := by
  intro t ht
  have hI : Ico a t ⊆ Ico a b := Ico_subset_Ico_right ht.2
  apply Chamber.select_congr
  intro u
  have hn := hne.mono hI
  have hv := inducedSpeed_congr L (hse.mono hI) (hHe.mono hI) (eqOn_refl u _)
  have hF := hFe.mono hI
  apply and_congr_right
  intro _
  exact ⟨fun h => h.congr_Ico hn.symm hv.symm hF.symm (eqOn_refl ..),
    fun h => h.congr_Ico hn hv hF (eqOn_refl ..)⟩

theorem chamberSpeed_congr (hne : EqOn ν ν' (Icc a b)) (hse : EqOn σ σ' (Icc a b))
    (hHe : EqOn H H' (Icc a b)) (hFe : EqOn F F' (Icc a b)) :
    EqOn (chamberSpeed L ν σ H F a f) (chamberSpeed L ν' σ' H' F' a f) (Icc a b) :=
  have i : Ico a b ⊆ Icc a b := Ico_subset_Icc_self
  chamberSpeed_congr_Ico (hne.mono i) (hse.mono i) (hHe.mono i) (hFe.mono i)

@[simp]
theorem chamber_initial : chamber L ν v F a f a = f :=
  Chamber.select_initial ..

theorem chamber_congr (hne : EqOn ν ν' (Icc a b))
    (hve : EqOn v v' (Icc a b)) (hFe : EqOn F F' (Icc a b)) :
    EqOn (chamber L ν v F a f) (chamber L ν' v' F' a f) (Icc a b) := by
  rw [← chamberSpeed_one, ← chamberSpeed_one]
  exact chamberSpeed_congr hne (eqOn_refl ..) hve hFe

theorem chamber_congr_Ico (hn : EqOn ν ν' (Ico a b))
    (hv : EqOn v v' (Ico a b)) (hF : EqOn F F' (Ico a b)) :
    EqOn (chamber L ν v F a f) (chamber L ν' v' F' a f) (Icc a b) := by
  rw [← chamberSpeed_one, ← chamberSpeed_one]
  exact chamberSpeed_congr_Ico hn (eqOn_refl ..) hv hF

/-! ## Existence on an interval (a.k.a. regularity) -/

namespace Chamber

/-- Success of the chamber on [a,b], classical formulation. -/
@[mk_iff]
structure Regular (k : ℕ∞ω) (L : ℝ) (ν : ℝ → 𝕜) (H F : ℝ → VF)
    (a : ℝ) (f : VF) (b : ℝ) : Prop where
  cx : CxPer k L (chamber L ν H F a f) (Icc a b)
  eqn : VorticityEquation ν (induced L H (chamber L ν H F a f)) F
    (chamber L ν H F a f) (Icc a b)

theorem Regular.mono (h : Regular k L ν H F a f b) {t : ℝ} (ht : t ≤ b) :
    Regular k L ν H F a f t :=
  ⟨h.cx.mono (Icc_subset_Icc_right ht), h.eqn.mono (Icc_subset_Icc_right ht)⟩

theorem Regular.of_le (h : Regular k L ν H F a f b) {j : ℕ∞ω} (hj : j ≤ k) :
    Regular j L ν H F a f b :=
  ⟨h.cx.of_le hj, h.eqn⟩

theorem Regular.congr (h : Regular k L ν H F a f b) {H' : ℝ → VF}
    (hn : EqOn ν' ν (Icc a b)) (hv : EqOn H' H (Icc a b)) (hF : EqOn F' F (Icc a b)) :
    Regular k L ν' H' F' a f b := by
  have he := chamber_congr (L := L) (f := f) hn hv hF
  exact ⟨h.cx.congr he, h.eqn.congr hn (induced_congr L hv he) hF he⟩

/-- Success of the chamber on [a,b], mild formulation. -/
@[mk_iff]
structure MildRegular (k : ℕ∞ω) (L : ℝ) (ν : ℝ → 𝕜) (H F : ℝ → VF)
    (a : ℝ) (f : VF) (b : ℝ) : Prop where
  cx : CxPer k L (chamber L ν H F a f) (Icc a b)
  eqn : MildVorticityEquation ν (induced L H (chamber L ν H F a f)) F
    (chamber L ν H F a f) (Icc a b)

theorem MildRegular.mono (h : MildRegular k L ν H F a f b) {t : ℝ} (ht : t ≤ b) :
    MildRegular k L ν H F a f t :=
  ⟨h.cx.mono (Icc_subset_Icc_right ht), h.eqn.mono (Icc_subset_Icc_right ht)⟩

theorem MildRegular.of_le (h : MildRegular k L ν H F a f b) {j : ℕ∞ω} (hj : j ≤ k) :
    MildRegular j L ν H F a f b :=
  ⟨h.cx.of_le hj, h.eqn⟩

@[mk_iff]
structure SpeedRegular (k : ℕ∞ω) (L : ℝ) (ν σ : ℝ → 𝕜) (H F : ℝ → VF)
    (a : ℝ) (f : VF) (b : ℝ) : Prop where
  cx : CxPer k L (chamberSpeed L ν σ H F a f) (Icc a b)
  eqn : VorticityEquation ν (inducedSpeed L σ H (chamberSpeed L ν σ H F a f)) F
    (chamberSpeed L ν σ H F a f) (Icc a b)

theorem speedRegular_one :
    SpeedRegular k L ν 1 H F a f b ↔ Regular k L ν H F a f b := by
  rw [regular_iff, speedRegular_iff, chamberSpeed_one, inducedSpeed_one]

@[mk_iff]
structure MildSpeedRegular (k : ℕ∞ω) (L : ℝ) (ν σ : ℝ → 𝕜) (H F : ℝ → VF)
    (a : ℝ) (f : VF) (b : ℝ) : Prop where
  cx : CxPer k L (chamberSpeed L ν σ H F a f) (Icc a b)
  eqn : MildVorticityEquation ν (inducedSpeed L σ H (chamberSpeed L ν σ H F a f)) F
    (chamberSpeed L ν σ H F a f) (Icc a b)

namespace MildSpeedRegular

variable (h : MildSpeedRegular k L ν σ H F a f b)
include h

theorem mono {t : ℝ} (ht : t ≤ b) :
    MildSpeedRegular k L ν σ H F a f t :=
  ⟨h.cx.mono (Icc_subset_Icc_right ht), h.eqn.mono (Icc_subset_Icc_right ht)⟩

theorem of_le {j : ℕ∞ω} (hj : j ≤ k) :
    MildSpeedRegular j L ν σ H F a f b :=
  ⟨h.cx.of_le hj, h.eqn⟩

theorem congr (hn : EqOn ν' ν (Icc a b)) (hs : EqOn σ' σ (Icc a b))
    (hv : EqOn H' H (Icc a b)) (hF : EqOn F' F (Icc a b)) :
    MildSpeedRegular k L ν' σ' H' F' a f b := by
  have he := chamberSpeed_congr (L := L) (f := f) hn hs hv hF
  exact ⟨h.cx.congr he, h.eqn.congr ordConnected_Icc hn (inducedSpeed_congr L hs hv he) hF he⟩

end MildSpeedRegular

theorem mildSpeedRegular_one :
    MildSpeedRegular k L ν 1 H F a f b ↔ MildRegular k L ν H F a f b := by
  rw [mildRegular_iff, mildSpeedRegular_iff, chamberSpeed_one, inducedSpeed_one]

/-! ## Viscosity -/

open RCLike (re)

/-- Bounded, right-continuous, uniformly parabolic, fixed sector. -/
structure Visc (ν : ℝ → 𝕜) (I : Set ℝ) : Prop where
  cont : ContinuousOnR ν I
  bdd : ∃ B, ∀ t ∈ I, ‖ν t‖ ≤ B
  pos : ∃ m > 0, ∀ t ∈ I, m ≤ re (ν t)
  sector : ∀ t ∈ I, ‖ν t‖ ≤ 4 * re (ν t)

theorem Visc.brcOn (h : Visc ν I) : BRCOn ν I := ⟨h.cont, h.bdd⟩

theorem Visc.mono (h : Visc ν I) (hJI : J ⊆ I) : Visc ν J where
  cont := h.cont.mono hJI
  bdd := h.bdd.imp fun _ hb t ht => hb t (hJI ht)
  pos := h.pos.imp fun _ hm => ⟨hm.1, fun t ht => hm.2 t (hJI ht)⟩
  sector t ht := h.sector t (hJI ht)

/-- Perturbation of a positive constant. -/
structure Near (ν : ℝ → 𝕜) (I : Set ℝ) (η ε : ℝ) : Prop where
  cont : ContinuousOnR ν I
  pos : 0 < η
  nonneg : 0 ≤ ε
  small : ε ≤ 1 / 2
  close : ∀ t ∈ I, ‖ν t - (η : 𝕜)‖ ≤ ε * η

variable {η ε : ℝ}

theorem Near.lower (h : Near ν I η ε) (t : ℝ) (ht : t ∈ I) :
    η / 2 ≤ re (ν t) := by
  have h1 := (h.close t ht).trans (mul_le_mul_of_nonneg_right h.small h.pos.le)
  have h2 := RCLike.re_le_norm ((η : 𝕜) - ν t)
  rw [map_sub, RCLike.ofReal_re, norm_sub_rev] at h2
  linarith

theorem Near.upper (h : Near ν I η ε) (t : ℝ) (ht : t ∈ I) :
    ‖ν t‖ ≤ 2 * η := by
  have h1 := (h.close t ht).trans (mul_le_mul_of_nonneg_right h.small h.pos.le)
  have h2 := norm_sub_norm_le (ν t) (η : 𝕜)
  rw [RCLike.norm_ofReal, abs_of_pos h.pos] at h2
  linarith [h.pos]

theorem Near.mono (h : Near ν I η ε) (hJI : J ⊆ I) : Near ν J η ε where
  cont := h.cont.mono hJI
  pos := h.pos
  nonneg := h.nonneg
  small := h.small
  close t ht := h.close t (hJI ht)

theorem Near.visc (h : Near ν I η ε) : Visc ν I where
  cont := h.cont
  bdd := ⟨_, h.upper⟩
  pos := ⟨_, half_pos h.pos, h.lower⟩
  sector t ht := by linarith [h.lower t ht, h.upper t ht]

theorem near_ofReal (hp : 0 < η) : Near (fun _ => (η : 𝕜)) I η 0 where
  cont := continuousOnR_of_continuousOn continuousOn_const
  pos := hp
  nonneg := le_refl _
  small := by norm_num
  close := by simp

theorem visc_ofReal (hp : 0 < η) : Visc (fun _ => (η : 𝕜)) I :=
  (near_ofReal hp).visc

theorem visc_real (hp : 0 < η) : Visc (fun _ => η) I :=
  visc_ofReal hp

end Chamber
end Vorticity

end

end OAI.Analysis.IncompressibleFlow
