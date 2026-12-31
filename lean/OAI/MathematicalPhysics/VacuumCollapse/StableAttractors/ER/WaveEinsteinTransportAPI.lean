module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import Mathlib.Analysis.Calculus.Deriv.Abs -- internal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTangent -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Weight -- internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

-- internal

/-!
# Instantaneous transport identities (V E1)

* Consequences for derivatives along rays.
* Frame and spin changes.
* Bridge to WKB transport and the spatial half-density transport of A5.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped PolyRel.Tactic Tensor

open Raw Filter Topology

lemma pair_exists {g u : Ten ℝ} {ξ : X 4} (hu : IsInv g u) (hz : ξ ≠ 0)
    (hn : quad u ξ = 0) : ∃ η, PairNull u ξ η := /-impl-/ by
  obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := Function.ne_iff.mp hz
  refine ⟨_, partner_pair (ζ := (ξ i)⁻¹ • unpack g i) hn ?_⟩
  ein_tensor [bil] with [hu, inv_mul_cancel₀ hi]

section

variable {g : Ten ℝ} {ξ : X 4} {e f : Basis2 ℝ}

lemma rot_screen (he : Screen g ξ e) (θ : ℝ) :
    Screen g ξ (rotScreen e θ) := /-impl-/ by
  constructor
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      ein_tensor [rotScreen, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct]
        with [he.ker 0, he.ker 1]
  · simp +decide only [Fin.forall_fin_two, ↓reduceIte]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      ein_tensor [rotScreen, Matrix.cons_val_zero, Matrix.cons_val_one, bil]
        with [he.unit 0, he.unit 1, he.cross, Real.sin_sq_add_cos_sq θ]

lemma spin_smul (g u : Ten ℝ) (p : Four (Ten ℝ)) (σ : ℝ) (ξ : X 4) (e de : Basis2 ℝ) :
    spin g u p (σ • ξ) e (σ • de) = σ * spin g u p ξ e de := /-impl-/ by
  ein_tensor [spin, mv, bil]

variable (hd : Mat.det (unpack g) ≠ 0) (hz : ξ ≠ 0) (hn : quad (invTen g) ξ = 0)
    (he : Screen g ξ e) (hf : Screen g ξ f)

include hd hz hn he hf

omit hf in
lemma screen_resolve {v w : X 4} (hv : ξ ⬝ᵥ v = 0) (hw : ξ ⬝ᵥ w = 0) :
    bil g (e 0) v * bil g (e 0) w + bil g (e 1) v * bil g (e 1) w = bil g v w := /-impl-/ by
  have hu := invTen_isInv hd
  obtain ⟨η, h⟩ := pair_exists hu hz hn
  conv_rhs =>
    rw [← hu.symm.mv_mv v, decomposition hu h (adapt_left hu h he) (adapt_right hu h he)]
  ein_tensor [adapt, symMul, bil, mv, dotProduct] with [hu, hv, hw]

lemma screen_norm (i : Fin 2) :
    bil g (e 0) (f i) ^ 2 + bil g (e 1) (f i) ^ 2 = 1 := /-impl-/ by
  rw [sq, sq, screen_resolve hd hz hn he (hf.ker i) (hf.ker i), hf.unit]

lemma screen_cross :
    bil g (e 0) (f 0) * bil g (e 0) (f 1) + bil g (e 1) (f 0) * bil g (e 1) (f 1) = 0 := /-impl-/ by
  rw [screen_resolve hd hz hn he (hf.ker 0) (hf.ker 1), hf.cross]

lemma screenDet_sq : screenDet g e f ^ 2 = 1 := /-impl-/ by
  ein_tensor [screenDet] with
    [screen_norm hd hz hn he hf 0, screen_norm hd hz hn he hf 1, screen_cross hd hz hn he hf]

lemma oriented (ho : 0 < screenDet g e f) :
    bil g (e 0) (f 1) = -bil g (e 1) (f 0) ∧ bil g (e 1) (f 1) = bil g (e 0) (f 0) := /-impl-/ by
  have h : screenDet g e f = 1 := by nlinarith only [ho, screenDet_sq hd hz hn he hf]
  suffices
      bil g (e 0) (f 1) = -bil g (e 1) (f 0) * screenDet g e f ∧
      bil g (e 1) (f 1) = bil g (e 0) (f 0) * screenDet g e f by simpa [h] using this
  constructor <;>
    ein_tensor [screenDet] with [screen_norm hd hz hn he hf 0, screen_cross hd hz hn he hf]

lemma screenAngle_spec (ha : -1 < bil g (e 0) (f 0)) :
    Real.cos (screenAngle g e f) = bil g (e 0) (f 0) ∧
    Real.sin (screenAngle g e f) = bil g (e 1) (f 0) := /-impl-/ by
  have h := screen_norm hd hz hn he hf 0
  unfold screenAngle
  generalize bil g (e 0) (f 0) = c, bil g (e 1) (f 0) = s at ha h ⊢
  have hp : 1 + c ≠ 0 := by linarith only [ha]
  have hq : 2 * Real.cos (Real.arctan (s/(1+c))) ^ 2 = 1 + c := by
    rw [Real.cos_sq_arctan]
    field_simp
    ein_tensor with [h]
  rw [Real.cos_two_mul, hq, Real.sin_two_mul]
  rw [← Real.tan_mul_cos (Real.cos_arctan_pos _).ne', Real.tan_arctan]
  constructor
  · ring
  · field_simp
    ein_tensor with [hq]

end

/-! ## Along a ray

Take polarization derivatives via TangentAt. This gives dual-number
variations, which we reduce to the unit-speed, μ=ν=0 identities of
SymbolRing by simple algebra. In particular, although we allow rescaling
the frequency (ν) as well as a common scalar term μ in the transport
generator, derivative symbols only shift the scalar rate to μ+ν.
-/

namespace HamAt
open scoped Weight

variable {I : Set ℝ} {t : ℝ} {g : ℝ → Ten ℝ} {ξ : ℝ → X 4} {p : Four (Ten ℝ)}
    {σ ν : ℝ} (hr : HamAt I t g ξ p σ ν)
    {a : Aux ℝ} {h k : ℝ → Ten ℝ} {v : ℝ → X 4} {μ : ℝ}
    {e f : ℝ → Basis2 ℝ} {de df : Basis2 ℝ}

local notation "U" => (invTen (g t))
local notation "Ed" => (eDrift (g t) U p a (ξ t))
local notation "Xd" => (xDrift U a (C (g t) U p a) (ξ t))
local notation "Cd" => (cDrift (g t) U a (C (g t) U p a) (ξ t))
local notation "ω" => (spin (g t) U p (σ • ξ t))
local notation "Cₜ" => (symC U (ξ t))
local notation "Jₜ" => (symJ (g t) (ξ t))

include hr
local notation "dg" => (σ • gDrift U p (ξ t))
local notation "dξ" => (σ • freqDrift U p (ξ t) + ν • ξ t)

lemma inv_deriv : HasDerivWithinAt (fun s => invTen (g s)) (-raiseBoth U dg) I t := /-impl-/ by
  have hu := TangentAt.of_fderiv ((invTen_cAt hr.det).diff le_top) (fderiv_invTen hr.det dg)
  exact (hu.comp (TangentAt.of_derivWithin hr.metric)).derivWithin

/-- Applying the constraint symbol intertwines E with C (also allowing
an inhomogeneous term F in the E transport). -/
lemma symC_deriv_add {F : Ten ℝ}
    (dh : HasDerivWithinAt h (σ • Ed (h t) + μ • h t + F) I t) :
    HasDerivWithinAt (fun s => symC (invTen (g s)) (ξ s) (h s))
      (σ • Cd (Cₜ (h t)) + (μ + ν) • Cₜ (h t) + Cₜ F) I t := /-impl-/ by
  rw [← intertwine_C (invTen_isInv hr.det) p a hr.null]
  have h1 := (TangentAt.of_derivWithin hr.inv_deriv).poly
  have h2 := (TangentAt.of_derivWithin hr.freq).poly
  have h3 := (TangentAt.of_derivWithin dh).poly
  convert! (TangentAt.of_poly (symC (withU U dg) (withVar (ξ t) dξ)
    (withVar (h t) (σ • Ed (h t) + μ • h t + F))) ?_).derivWithin using 1
  · ein_dual [withU, raiseBoth_pair, symC, tr, mv]
  polyrel0; exact h1 _

lemma symC_deriv (dh : HasDerivWithinAt h (σ • Ed (h t) + μ • h t) I t) :
    HasDerivWithinAt (fun s => symC (invTen (g s)) (ξ s) (h s))
      (σ • Cd (Cₜ (h t)) + (μ + ν) • Cₜ (h t)) I t := /-impl-/ by
  have h0 := (symC_linear U (ξ t)).map_zero
  simpa only [h0, add_zero] using
    hr.symC_deriv_add (a := a) (μ := μ) (F := 0) (by simpa only [add_zero])

lemma symJ_deriv (dv : HasDerivWithinAt v (σ • Xd (v t) + μ • v t) I t) :
    HasDerivWithinAt (fun s => symJ (g s) (ξ s) (v s))
      (σ • Ed (Jₜ (v t)) + (μ + ν) • Jₜ (v t)) I t := /-impl-/ by
  rw [← intertwine_J (invTen_isInv hr.det) p a hr.null]
  have h1 := (TangentAt.of_derivWithin hr.metric).poly
  have h2 := (TangentAt.of_derivWithin hr.freq).poly
  have h3 := (TangentAt.of_derivWithin dv).poly
  convert! (TangentAt.of_poly (symJ (withVar (g t) dg) (withVar (ξ t) dξ)
    (withVar (v t) (σ • Xd (v t) + μ • v t))) ?_).derivWithin using 1
  · ein_dual [symJ, symMul, mv]
  polyrel0

lemma deWitt_deriv (dh : HasDerivWithinAt h (σ • Ed (h t) + μ • h t) I t)
    (dk : HasDerivWithinAt k (σ • Ed (k t) + μ • k t) I t)
    (hh : Cₜ (h t) = 0) (hk : Cₜ (k t) = 0) :
    HasDerivWithinAt (fun s => deWitt (invTen (g s)) (h s) (k s))
      (2 * μ * deWitt U (h t) (k t)) I t := /-impl-/ by
  have h1 := (TangentAt.of_derivWithin hr.inv_deriv).poly
  have h2 := (TangentAt.of_derivWithin dh).poly
  have h3 := (TangentAt.of_derivWithin dk).poly
  convert! (TangentAt.of_rel (deWitt (withU U dg)
    (withVar (h t) (σ • Ed (h t) + μ • h t))
    (withVar (k t) (σ • Ed (k t) + μ • k t))) ?_).derivWithin using 1
  · ein_dual [deWitt, pair, withU, raiseBoth_pair, tr] with
      [deWitt_conserved (invTen_isInv hr.det) p a hh hk]
  polyrel0; exact h1 _

/-! To read off TT components, take variations also of the screen basis.
It's convenient to absorb speed σ into the jets p, and likewise a. -/

set_option linter.unusedSectionVars false in -- uniform hr API
lemma spin_speed (e de : Basis2 ℝ) :
    spin (g t) U (σ • p) (ξ t) e de = ω e de := /-impl-/ by
  ein_tensor [spin, gamma_pair, mv, bil]

local notation "gg" => (withVar (g t) (gDrift U (σ • p) (ξ t)))
local notation "ff" => (withVar (ξ t) (freqDrift U (σ • p) (ξ t)))

lemma metric_dual :
    HasDerivWithinAt g (gDrift U (σ • p) (ξ t)) I t := /-impl-/ by
  convert! hr.metric using 1
  ein_tensor [gDrift]

lemma screen_dual (he : HasDerivWithinAt e de I t)
    (hs : ∀ᶠ s in 𝓝[I] t, Screen (g s) (ξ s) (e s))
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) :
    Screen gg ff (fun i => withVar (e t i) (de i)) := /-impl-/ by
  have test {u : ℝ → ℝ} {c : ℝ} {a : DualNumber ℝ}
      (ha : (PolyRel.tangent ℝ I t 1).rel 0 u a) (hc : ∀ᶠ s in 𝓝[I] t, u s = c) :
      a = ⟨c, 0⟩ := by
    have d := (hasDerivWithinAt_const t I c).congr_of_eventuallyEq_of_mem hc ht
    exact TrivSqZeroExt.ext (ha.1.symm.trans (hc.self_of_nhdsWithin ht))
      (((TangentAt.of_rel a ha).derivWithin.derivWithin hu).symm.trans (d.derivWithin hu))
  have g1 := (TangentAt.of_derivWithin hr.metric_dual).poly
  have f1 := (TangentAt.of_derivWithin hr.freq).poly
  have e1 := fun i => ((TangentAt.of_derivWithin he).proj i).poly
  constructor
  · intro i
    have h : withVar (ξ t) dξ ⬝ᵥ withVar (e t i) (de i) = ⟨0, 0⟩ :=
      test (u := fun s => ξ s ⬝ᵥ e s i) (by polyrel0) (hs.mono fun _ h => h.ker i)
    apply TrivSqZeroExt.ext <;> ein_dual [freqDrift, bil]
      with [congrArg TrivSqZeroExt.fst h, congrArg TrivSqZeroExt.snd h]
  · intro i j
    rw [show (if i = j then 1 else 0 : DualNumber ℝ) =
      ⟨if i = j then 1 else 0, 0⟩ by split <;> rfl]
    exact test (u := fun s => bil (g s) (e s i) (e s j))
      (by polyrel0) (hs.mono fun _ h => h.ortho i j)

lemma readTT_deriv (dh : HasDerivWithinAt h (σ • Ed (h t) + μ • h t) I t)
    (hh : Cₜ (h t) = 0) (he : HasDerivWithinAt e de I t)
    (hs : ∀ᶠ s in 𝓝[I] t, Screen (g s) (ξ s) (e s)) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => readTT (e s) (h s))
      (ttDrift (ω (e t) de) (readTT (e t) (h t)) + μ • readTT (e t) (h t)) I t := /-impl-/ by
  by_cases hu : UniqueDiffWithinAt ℝ I t
  swap; · exact HasFDerivWithinAt.of_not_accPt (mt AccPt.uniqueDiffWithinAt hu)
  have hi := invTen_isInv hr.det
  obtain ⟨η, hn⟩ := pair_exists hi hr.ne hr.null
  have esc : eDrift (g t) U (σ • p) (σ • a) (ξ t) (h t) = σ • Ed (h t) := by
    apply Weight.smul1
    poly_scaling <;> simp [Weight.scaling]
  rw [← hr.spin_speed,
    ← readTT_transport hi _ (σ • a) hn (hr.screen_dual he hs ht hu) hh, esc]
  have h1 := (TangentAt.of_derivWithin dh).poly
  have e1 := fun i => ((TangentAt.of_derivWithin he).proj i).poly
  convert! (TangentAt.of_poly (readTT (fun i => withVar (e t i) (de i))
    (withVar (h t) (σ • Ed (h t) + μ • h t))) ?_).derivWithin using 1
  · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      ein_dual [readTT, bil, Matrix.cons_val_zero, Matrix.cons_val_one]
  polyrel0

/-! ### Frame changes

The two sets of axes are related by an orthogonal matrix. Assuming
orientation agreement, differentiate its first column (`coords_deriv`).
For given rotation θ this gives the spin change (`spin_rot`); for
given axes we can use `screenAngle` locally.
-/

lemma screen_spin {e f de df : Basis2 ℝ} (he : Screen (g t) (ξ t) e) (hf : Screen (g t) (ξ t) f)
    (he' : Screen gg ff (fun i => withVar (e i) (de i)))
    (hf' : Screen gg ff (fun i => withVar (f i) (df i)))
    (ho : 0 < screenDet (g t) e f) :
    (bil gg (withVar (e 0) (de 0)) (withVar (f 0) (df 0))).snd =
      -bil (g t) (e 1) (f 0) * (ω e de - ω f df) ∧
    (bil gg (withVar (e 1) (de 1)) (withVar (f 0) (df 0))).snd =
      bil (g t) (e 0) (f 0) * (ω e de - ω f df) := /-impl-/ by
  have hi := invTen_isInv hr.det
  let D (v dv : X 4) := dv + fun k => bil (gamma U (σ • p) k) (mv U (ξ t)) v
  have ker {v dv : X 4} (h : ff ⬝ᵥ withVar v dv = 0) : ξ t ⬝ᵥ D v dv = 0 := by
    ein_dual [D, bil, gamma_pair, freqDrift, mv] with [congrArg TrivSqZeroExt.snd h]
  have db (v dv w dw : X 4) :
      (bil gg (withVar v dv) (withVar w dw)).snd =
        bil (g t) v (D w dw) + bil (g t) w (D v dv) := by
    ein_dual [D, bil, gamma_pair, gDrift, mv] with [hi]
  have sk {e de : Basis2 ℝ} (h : Screen gg ff (fun i => withVar (e i) (de i))) (i j : Fin 2) :
      bil (g t) (e i) (D (e j) (de j)) + bil (g t) (e j) (D (e i) (de i)) = 0 := by
    rw [← db, h.ortho]
    split <;> rfl
  -- To pair an e-vector with Df resolve in f frame; vice versa.
  have esp (e de : Basis2 ℝ) : ω e de = bil (g t) (e 0) (D (e 1) (de 1)) := by
    rw [← hr.spin_speed]
    rfl
  have def₁ (i : Fin 2) := screen_resolve hr.det hr.ne hr.null he (hf.ker 0) (ker (he'.ker i))
  have def₂ (i : Fin 2) := screen_resolve hr.det hr.ne hr.null hf (he.ker i) (ker (hf'.ker 0))
  obtain ⟨o₁, o₂⟩ := oriented hr.det hr.ne hr.null he hf ho
  rw [db, db, esp, esp, ← def₁, ← def₁, ← def₂, ← def₂]
  constructor <;> ein_tensor [bil] with [o₁, o₂, sk he' 0 0, sk he' 1 1, sk he' 0 1,
    sk hf' 0 0, sk hf' 0 1]

lemma coords_deriv (he : HasDerivWithinAt e de I t) (hf : HasDerivWithinAt f df I t)
    (se : ∀ᶠ s in 𝓝[I] t, Screen (g s) (ξ s) (e s))
    (sf : ∀ᶠ s in 𝓝[I] t, Screen (g s) (ξ s) (f s))
    (ho : 0 < screenDet (g t) (e t) (f t)) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => bil (g s) (e s 0) (f s 0))
      (-bil (g t) (e t 1) (f t 0) * (ω (e t) de - ω (f t) df)) I t ∧
    HasDerivWithinAt (fun s => bil (g s) (e s 1) (f s 0))
      (bil (g t) (e t 0) (f t 0) * (ω (e t) de - ω (f t) df)) I t := /-impl-/ by
  by_cases hu : UniqueDiffWithinAt ℝ I t
  swap; · constructor <;> exact HasFDerivWithinAt.of_not_accPt (mt AccPt.uniqueDiffWithinAt hu)
  obtain ⟨h1, h2⟩ := hr.screen_spin (se.self_of_nhdsWithin ht) (sf.self_of_nhdsWithin ht)
    (hr.screen_dual he se ht hu) (hr.screen_dual hf sf ht hu) ho
  rw [← h1, ← h2]
  have g1 := (TangentAt.of_derivWithin hr.metric_dual).poly
  have e1 := fun i => ((TangentAt.of_derivWithin he).proj i).poly
  have f1 := fun i => ((TangentAt.of_derivWithin hf).proj i).poly
  constructor <;> refine (TangentAt.of_rel _ ?_).derivWithin <;> polyrel0

lemma angle_deriv (he : HasDerivWithinAt e de I t) (hf : HasDerivWithinAt f df I t)
    (se : ∀ᶠ s in 𝓝[I] t, Screen (g s) (ξ s) (e s))
    (sf : ∀ᶠ s in 𝓝[I] t, Screen (g s) (ξ s) (f s))
    (ho : 0 < screenDet (g t) (e t) (f t))
    (ha : -1 < bil (g t) (e t 0) (f t 0)) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => screenAngle (g s) (e s) (f s))
      (ω (e t) de - ω (f t) df) I t := /-impl-/ by
  obtain ⟨hc, hs⟩ := hr.coords_deriv he hf se sf ho ht
  have hp : 1 + bil (g t) (e t 0) (f t 0) ≠ 0 := by linarith only [ha]
  have hn := screen_norm hr.det hr.ne hr.null (se.self_of_nhdsWithin ht) (sf.self_of_nhdsWithin ht) 0
  convert! ((hs.div (hc.const_add 1) hp).arctan.const_mul 2) using 1
  dsimp only [Pi.div_apply]
  field_simp
  ein_tensor with [hn]

lemma spin_rot {θ : ℝ → ℝ} {dθ : ℝ}
    (he : HasDerivWithinAt e de I t) (hθ : HasDerivWithinAt θ dθ I t)
    (hf : HasDerivWithinAt (fun s => rotScreen (e s) (θ s)) df I t)
    (hs : ∀ᶠ s in 𝓝[I] t, Screen (g s) (ξ s) (e s))
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) :
    ω (rotScreen (e t) (θ t)) df = ω (e t) de - dθ := /-impl-/ by
  -- First column here is just (cos θ, sin θ).
  have hi : ∀ᶠ s in 𝓝[I] t, bil (g s) (e s 0) (rotScreen (e s) (θ s) 0) = Real.cos (θ s) ∧
      bil (g s) (e s 1) (rotScreen (e s) (θ s) 0) = Real.sin (θ s) ∧
      screenDet (g s) (e s) (rotScreen (e s) (θ s)) = 1 := by
    filter_upwards [hs] with s h
    refine ⟨?_, ?_, ?_⟩ <;>
      ein_tensor [bil, screenDet, rotScreen, Matrix.cons_val_zero, Matrix.cons_val_one]
        with [h.unit 0, h.unit 1, h.cross, Real.sin_sq_add_cos_sq (θ s)]
  obtain ⟨h0, h1, h2⟩ := hi.self_of_nhdsWithin ht
  obtain ⟨hc, hs⟩ := hr.coords_deriv he hf hs (hs.mono fun _ h => rot_screen h _)
    (by rw [h2]; norm_num) ht
  have c := hc.derivWithin hu
  have s := hs.derivWithin hu
  rw [(hθ.cos.congr_of_eventuallyEq_of_mem (hi.mono fun _ h => h.1) ht).derivWithin hu, h1] at c
  rw [(hθ.sin.congr_of_eventuallyEq_of_mem (hi.mono fun _ h => h.2.1) ht).derivWithin hu, h0] at s
  have := Real.sin_sq_add_cos_sq (θ t)
  rw [← sub_eq_zero, ← one_mul (_ - _), ← this]
  ein_tensor with [c, s]

end HamAt

/-! ## Wave transport

* The first-order matrix symbol `ξ·b` in our wave formulation is 2
  times the drift, plus τ times identity — all multiplied by N,
  the acceleration normalizer.
* Verify the scalar growth factor in `gen`. We separate the calculation
  into the log flux derivative (in `gainRate_formula`), speed derivative
  and divergence. In `gen_gain` we put it together, notably cancelling
  derivatives of N.
-/

open Wave
open scoped Matrix

namespace Inp
variable (j : Inp ℝ) (ξ : X 4)
local notation "τ" => (trConn j.u j.a (j.C j.u) ⬝ᵥ ξ)

lemma mkCoeff_b {ι : Type} [Fintype ι] [DecidableEq ι]
    {first : Four (ι → ℝ) → ι → ℝ} (hp : IsLinearMap ℝ first)
    (g : Ten ℝ) (pot : (ι → ℝ) → ι → ℝ) (v : ι → ℝ) :
    (∑ i, ξ i • (mkCoeff g first pot).b i) *ᵥ v = first (fun i => ξ i • v) := /-impl-/ by
  let f := hp.mk' first
  change (∑ i, ξ i • (mkCoeff g f pot).b i) *ᵥ v = f _
  have h : (fun i => ξ i • v) =
      ∑ k, ξ k • ∑ j, v j • Pi.single k (Pi.single j (1 : ℝ)) := by
    funext k j
    simp [Pi.single_apply, apply_ite (fun x : ι → ℝ => x j)]
  rw [h, Matrix.sum_mulVec]
  funext i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.smul_mulVec, Matrix.mulVec,
    Coeff.b, Coeff.low, mkCoeff, Matrix.of_apply, dotProduct, smul_eq_mul, mul_comm]

lemma eCoeff_b (h : Ten ℝ) :
    (∑ i, ξ i • j.eCoeff.b i) *ᵥ h =
      j.r • ((2 : ℝ) • eDrift j.g j.u j.p j.a ξ h + τ • h) := /-impl-/ by
  rw [eCoeff, mkCoeff_b]
  · ein_tensor [eDrift, Inp.C]
  polylinear

lemma xCoeff_b (v : X 4) :
    (∑ i, ξ i • j.xCoeff.b i) *ᵥ v =
      j.r • ((2 : ℝ) • xDrift j.u j.a (j.C j.u) ξ v + τ • v) := /-impl-/ by
  rw [xCoeff, xCoeffWith, mkCoeff_b]
  · ein_tensor [xDrift]
  polylinear

lemma cCoeff_b (c : X 4) :
    (∑ i, ξ i • j.cCoeff.b i) *ᵥ c =
      j.r • ((2 : ℝ) • cDrift j.g j.u j.a (j.C j.u) ξ c + τ • c) := /-impl-/ by
  rw [cCoeff, cCoeffWith, mkCoeff_b]
  · ein_tensor [cDrift]
  polylinear

end Inp

lemma fluxFactor_pos {g : Ten ℝ} {ξ : X 4} (ht : Temporal (unpack g))
    (hz : ξ ≠ 0) (hn : quad (invTen g) ξ = 0) :
    0 < fluxFactor g ξ := /-impl-/ by
  exact mul_pos (density_pos ht.lorentz.det) (abs_pos.mpr (null_spatial ht hn hz).1)

lemma fluxFactor_smooth {g : Ten ℝ} {ξ : X 4} (ht : Temporal (unpack g))
    (hz : ξ ≠ 0) (hn : quad (invTen g) ξ = 0) :
    CAt ⊤ (Function.uncurry fluxFactor) (g, ξ) := /-impl-/ by
  have hd := ht.lorentz.det
  have h1 : CAt ⊤ (fun p => mv (invTen p.1) p.2 0) (g, ξ) := by
    polysmooth
    exact (invTen_cAt hd).comp (g, ξ) (f := Prod.fst) contDiffAt_fst
  exact ((density_cAt hd).comp (g, ξ) (f := Prod.fst) contDiffAt_fst).mul
    (h1.abs (null_spatial ht hn hz).1)

namespace Frozen

variable (s : Frozen) {g : TenF} {x ξ : X 4}
    (hg : CAt 1 g x) (ht : Temporal (tensor g x))
    (hz : ξ ≠ 0) (hn : quad (invTen (g x)) ξ = 0)
local notation "U" => (invTen (g x))
local notation "r" => ((mv U ξ 0)⁻¹)

include hg ht hz hn

local notation "P" => (grad4 g x)
local notation "dg" => (gDrift U P ξ)
local notation "dξ" => (freqDrift U P ξ)
local notation "vel" => (mv U ξ)
local notation "dv" => (mv U dξ - mv (raiseBoth U dg) ξ)

lemma gainRate_formula :
    s.gainRate g x ξ =
      -r * ((z (s.a x) ⬝ᵥ vel) + half * (half * tr U dg + r * dv 0)) := /-impl-/ by
  have hd := ht.lorentz.det
  have hs := (null_spatial ht hn hz).1
  have hp := (density_pos hd).ne'
  let S (p : X 4 × X 4) := mv (invTen (g p.1)) p.2 0
  let A (p : X 4 × X 4) := density (g p.1) * S p
  have tg := (TangentAt.of_fderiv (hg.diff le_rfl)
    (show fderiv ℝ g x vel = dg by rw [fderiv_eq_sum]; rfl)).comp
    (TangentAt.clm (.fst ℝ (X 4) (X 4)) (s := Set.univ) (x := (x, ξ)) (v := (vel, dξ)))
  have tS : TangentAt Set.univ (x, ξ) (vel, dξ) S (vel 0) (dv 0) := by
    have h1 := ((TangentAt.of_fderiv ((invTen_cAt hd).diff le_top)
      (fderiv_invTen hd dg)).comp tg).poly
    have h2 := (TangentAt.clm (.snd ℝ (X 4) (X 4))
      (s := Set.univ) (x := (x, ξ)) (v := (vel, dξ))).poly
    unfold S
    convert! TangentAt.of_rel (mv (withU U dg) (withVar ξ dξ) 0) ?_ using 1
    · ein_dual [mv, withU]
    · polyrel0
      · exact h1 _
      · exact h2 _
  have td := (TangentAt.of_fderiv ((density_cAt hd).diff le_top)
    (fderiv_density hd dg)).comp tg
  have tA := td.mul tS
  have eq : (fun p : X 4 × X 4 => Real.log (fluxFactor (g p.1) p.2)) =
      fun p => Real.log (A p) := by
    funext p
    unfold fluxFactor A S
    rw [← Real.log_abs, abs_mul, abs_abs, ← abs_mul, Real.log_abs]
  obtain ⟨-, L, hL, hLv⟩ := tA
  have d := (hasFDerivWithinAt_univ.mp hL).log (mul_ne_zero hp hs)
  change HasFDerivAt (fun p => Real.log (A p)) ((density (g x)*vel 0)⁻¹ • L) _ at d
  dsimp only [gainRate]
  rw [eq, d.fderiv, map_smul]
  simp only [smul_apply, hLv]
  ein_dual [mul_inv, Prod.smul_fst] with [inv_mul_cancel₀ hp, inv_mul_cancel₀ hs]

local notation "q" => (fun y => wp (g y))
local notation "N" => (normalizer (g x))
local notation "dN" => (fun i => pd i (fun y => normalizer (g y)) x)

omit hg hz hn in
lemma wp_ell : (wp (g x)).ell = N • unpack U := /-impl-/ by
  rw [wp, normalizer, invTen_unpack]
  exact ht.ell_wpOf

omit hz hn in
lemma wp_ellDer (i : Fin 4) :
    ellDer q i x = unpack (dN i • U - N • raiseBoth U (P i)) := /-impl-/ by
  have hd := ht.lorentz.det
  have hu := (invTen_cAt hd).diff le_top
  have dg' := hg.diff le_rfl
  have h0 : unpack U 0 0 ≠ 0 := by simpa [normalizer] using normalizer_ne ht
  have nd := (normalizer_cAt hd h0).diff le_top
  unfold ellDer
  have eq : (fun y => (wp (g y)).ell) =ᶠ[𝓝 x]
      (fun y => unpack (normalizer (g y) • invTen (g y))) :=
    (hg.continuousAt.eventually (temporal_eventually ht)).mono fun _ h => wp_ell h
  have pd1 := pd_smul i (nd.comp x dg') (hu.comp x dg')
  simp only [Function.comp_def] at pd1
  rw [pd_congr i eq, pd_unpack, pd1,
    pd_chain i hu dg', fderiv_invTen hd, smul_neg, ← sub_eq_add_neg]
  rfl

omit hg hz hn in
lemma wp_speed : (wp (g x)).ell.mv ξ 0 = N * vel 0 := /-impl-/ by
  rw [wp_ell ht]
  ein_tensor [Mat.mv, mv, dotProduct]

lemma wp_speedDer : speedDer q x ξ * vel 0 =
    (dN ⬝ᵥ vel) * vel 0 + N * dv 0 := /-impl-/ by
  apply mul_left_cancel₀ (normalizer_ne ht)
  rw [← mul_assoc, mul_comm N (speedDer _ _ _), mul_assoc, ← wp_speed ht]
  dsimp only [speedDer]
  rw [div_mul_cancel₀ _ (by
    rw [wp_speed ht]
    exact mul_ne_zero (normalizer_ne ht) (null_spatial ht hn hz).1)]
  ein_tensor [wp_ell ht, wp_ellDer hg ht, Mat.mv, mv, dotProduct, Mat.bil,
    raiseBoth_pair, freqDrift, gDrift, quad, bil] with [hn]

local notation "τ" => (trConn U (s.a x) (s.C g x) ⬝ᵥ ξ)

omit hz hn in
lemma wp_div :
    (∑ i, (ellDer q i x).mv ξ i) + N * τ =
      (dN ⬝ᵥ vel) - N * (half * tr U dg + 2 * (z (s.a x) ⬝ᵥ vel)) := /-impl-/ by
  have hu := invTen_isInv_temporal ht
  change _ + _ * (trConn _ _ (Raw.C (g x) U P (s.a x)) ⬝ᵥ ξ) = _
  rw [trConn_pchrist hu]
  ein_tensor [wp_ellDer hg ht, Mat.mv, dotProduct, Parallel.pchrist, gamma_pair, mv,
    tr, raiseBoth_pair, gDrift, physD] with [hu]

lemma gen_gain {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : LinearEq ι} (hp : L.prin = q) {h b : ι → ℝ}
    (hb : (∑ i, ξ i • (L x).b i) *ᵥ h = N • ((2 : ℝ) • b + τ • h)) :
    gen L x ξ *ᵥ h = r • b + s.gainRate g x ξ • h := /-impl-/ by
  have he : (L x).p.ell.mv ξ 0 = N * vel 0 := by
    change (L.prin x).ell.mv ξ 0 = _
    rw [hp, wp_speed ht]
  dsimp only [gen]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hb, hp, he, gainRate_formula s hg ht hz hn]
  have hdiv := wp_div s hg ht (ξ := ξ)
  have hsd := wp_speedDer hg ht hz hn
  have hN := normalizer_ne ht
  have hv := (null_spatial ht hn hz).1
  -- speed derivative expressed in terms of lapse variation etc., with division
  rw [(eq_div_iff hv).mpr hsd]
  ein_tensor [mul_inv] with [hdiv, inv_mul_cancel₀ hv, inv_mul_cancel₀ hN]

lemma gen_eWave (h : Ten ℝ) :
    gen (s.eWave g) x ξ *ᵥ h =
      r • eDrift (g x) U (grad4 g x) (s.a x) ξ h + s.gainRate g x ξ • h := /-impl-/
  gen_gain s hg ht hz hn rfl ((s.input g x).eCoeff_b ξ h)

lemma gen_xWave (v : X 4) :
    gen (s.xWave g) x ξ *ᵥ v =
      r • xDrift U (s.a x) (s.C g x) ξ v + s.gainRate g x ξ • v := /-impl-/
  gen_gain s hg ht hz hn rfl ((s.input g x).xCoeff_b ξ v)

lemma gen_cWave (c : X 4) :
    gen (s.cWave g) x ξ *ᵥ c =
      r • cDrift (g x) U (s.a x) (s.C g x) ξ c + s.gainRate g x ξ • c := /-impl-/
  gen_gain s hg ht hz hn rfl ((s.input g x).cCoeff_b ξ c)

end Frozen

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
