module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveFreeze
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Log-frequency modes: strip control and radial masks

A mode is encoded by two fields, thought of as real and imaginary parts.
Scaling acts by a rotation; in particular bounds on one strip give bounds
on all strips.

To detune a mode (move it to a nearby frequency), multiply by a slowly
varying phase `exp(iν log r)`. More generally, we want to smoothly cut
fields off in `log r` in a way compatible with scaling and freezing.
`Masks` is the corresponding interface; `Detune` specializes to the phase.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Accelerate FastAdditive

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]

-- Generalizing the strip bound from the center approximation argument.

lemma Mode.strip_le {k : ℕ} {ω s : ℝ} {f g : F}
    (hm : Mode ω f g) (hf : Has k s f) (hg : Has k s g)
    (i j : ℤ) : strip i s f ≤ strip j s f + strip j s g ∧
    strip i s g ≤ strip j s f + strip j s g := by
  have hb (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      strip j s (a • f + b • g) ≤ strip j s f + strip j s g :=
    ((hf.smul a).strip_add (hg.smul b) j).trans (add_le_add
      ((hf.strip_smul a j).trans (mul_le_of_le_one_left (strip_nonneg ..) ha))
      ((hg.strip_smul b j).trans (mul_le_of_le_one_left (strip_nonneg ..) hb)))
  obtain ⟨he, he'⟩ := hm (2^(i-j)) (by positivity)
  have ha (v : F) := strip_patch v j (i-j) s
  simp only [add_sub_cancel _ _] at ha
  rw [← ha f, ← ha g, he, he', sub_eq_add_neg, ← neg_smul]
  exact ⟨hb _ _ (Real.abs_cos_le_one _) (by rw [abs_neg]; exact Real.abs_sin_le_one _),
    hb _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)⟩

/-! ## Smooth masks -/

/-- Mask convergence: smooth on compact sets. -/
structure Glint (m : ℋ (ℝ → ℝ)) (m₀ : ℝ → ℝ) : Prop where
  reg : Ev (∀ z, CAt ⊤ m z)
  jet {z : ℝ} {y : ℋ ℝ} (hy : Cv y z) : CvJet ⊤ m y m₀ z

lemma glint_fixed {m : ℝ → ℝ} (r : ∀ z, CAt ⊤ m z) : Glint m m :=
  ⟨Ev.all r, fun hy => .fixed (r _) hy⟩

/-- Bilinear action of masks (functions of log-radius). -/
class Masks (F : Type) [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F] where
  mask : (ℝ → ℝ) →ₗ[ℝ] F →ₗ[ℝ] F
  const (c : ℝ) (f : F) : mask (fun _ => c) f = c • f
  shift {f : F} (hf : Rep f) {t : ℝ} (ht : 0 < t) (m) :
    scale t (mask m f) = mask (fun z => m (Real.log t + z)) (scale t f)
  freeze {n : ℕ∞} {m : ℋ (ℝ → ℝ)} {m₀ : ℝ → ℝ} {f : ℋ F} {f₀ : F}
    (hm : Glint m m₀) (hf : Freeze n f f₀) : Freeze n (mask m f) (mask m₀ f₀)

export Masks (mask)

lemma mask_c [Masks F] {n : ℕ∞} {m : ℝ → ℝ} (r : ∀ z, CAt ⊤ m z)
    {f : F} (hf : C n f) : C n (mask m f) :=
  (Masks.freeze (glint_fixed r) hf.freeze).reg₀

namespace Masks

instance [Masks F] {G : Type} [Gear G] [AddCommGroup G] [Module ℝ G] [Lawful G]
    [Masks G] : Masks (F × G) where
  mask :=
    { toFun := fun m => (mask m).prodMap (mask m)
      map_add' := by
        intro a b
        simp only [map_add]; rfl
      map_smul' := by
        intro c a
        simp only [map_smul]; rfl }
  const _ _ := Prod.ext (const _ _) (const _ _)
  shift hf _ ht m := Prod.ext (shift hf.fst ht m) (shift hf.snd ht m)
  freeze hm hf := (freeze hm hf.fst).prod (freeze hm hf.snd)

variable {d : ℕ} {E : Type}

def logRad (x : X d) := Real.log (len x)

def radial [AddCommGroup E] [Module ℝ E] :
    (ℝ → ℝ) →ₗ[ℝ] (X d → E) →ₗ[ℝ] X d → E where
  toFun m :=
    { toFun := fun f x => m (logRad x) • f x
      map_add' := fun _ _ => funext fun _ => smul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => smul_comm _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_smul _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_smul _ _ _

lemma radial_shift [AddCommGroup E] [Module ℝ E]
    {f : X d → E} (hz : f 0 = 0) {t : ℝ} (ht : 0 < t) (m : ℝ → ℝ) (x : X d) :
    m (logRad (t • x)) • f (t • x) = m (Real.log t + logRad x) • f (t • x) := by
  by_cases hx : x = 0
  · simp [hx, hz]
  · unfold logRad
    rw [len_smul, abs_of_pos ht, Real.log_mul ht.ne' (len_pos.mpr hx).ne']

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℋ (ℝ → ℝ)} {m₀ : ℝ → ℝ} {n : ℕ∞}

lemma frost (hm : Glint m m₀) :
    Red.Frost n (m ∘ logRad (d := d)) (m₀ ∘ logRad) := by
  intro x hx y hy
  have r : CAt ⊤ logRad x := (contDiffAt_len hx).log (len_pos.mpr hx).ne'
  have a := CvJet.fixed r hy
  exact ((hm.jet a.val).comp a).lower le_top

lemma radial_c {m : ℝ → ℝ} (hm : ∀ z, CAt ⊤ m z)
    {f : X d → E} (hf : C n f) : C n (radial m f) := by
  refine ⟨?_, fun x hx =>
    (frost (glint_fixed hm) (n := n) x hx _ tendsto_const_nhds).reg.smul (hf.2 x hx)⟩
  change (_ : ℝ) • f 0 = _
  rw [hf.1, smul_zero]

instance : Masks (X d → E) where
  mask := radial
  const _ _ := rfl
  shift hf _ ht m := funext (radial_shift hf.1 ht m)
  freeze hm hf := by
    refine ⟨?_, radial_c (fun _ => (hm.jet tendsto_const_nhds).reg) hf.reg₀,
      fun _ _ hx _ hy => (frost hm _ hx _ hy).smul (hf.frost _ hx _ hy)⟩
    evt [hm.reg, hf.reg] with r a
    exact radial_c r a

end Masks

/-! ## Detuning -/

namespace Detune

variable [Masks F]

def c (ν r : ℝ) := Real.cos (ν * r)
def s (ν r : ℝ) := Real.sin (ν * r)

/-- Multiply a mode pair (false = real) by `exp(iν log r)`. -/
def turn (ν : ℝ) (w : Bool → F) : Bool → F
  | false => mask (c ν) (w false) - mask (s ν) (w true)
  | true => mask (s ν) (w false) + mask (c ν) (w true)

lemma mode {ω : ℝ} {w : Bool → F} (hw : ∀ i, Rep (w i))
    (hm : Mode ω (w false) (w true)) (ν : ℝ) :
    Mode (ν+ω) (turn ν w false) (turn ν w true) := by
  intro t ht
  have ac : (fun z => c ν (Real.log t + z)) =
      c ν (Real.log t) • c ν - s ν (Real.log t) • s ν := by
    funext z
    simp [c, s, mul_add, Real.cos_add]
  have as' : (fun z => s ν (Real.log t + z)) =
      s ν (Real.log t) • c ν + c ν (Real.log t) • s ν := by
    funext z
    simp [c, s, mul_add, Real.sin_add]
  simp only [turn, scale_add, scale_sub, Masks.shift (hw _) ht,
    (hm _ ht).1, (hm _ ht).2, ac, as', map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    add_mul, Real.cos_add, Real.sin_add]
  unfold c s
  constructor <;> module

lemma phase {φ : ℝ → ℝ} (r : ∀ x, CAt ⊤ φ x) {ν : ℋ ℝ} (hν : Cv ν 0) :
    Glint (fun z => φ (ν*z)) (fun _ => φ 0) := by
  have e : (fun _ : ℝ => φ 0) = fun z => φ (0*z) := by simp
  rw [e]
  exact ⟨Ev.all (fun z => (r _).comp z (contDiffAt_const.mul contDiffAt_id)),
    fun hy => ((CvJet.const hν).mul (.id hy)).smooth (r _)⟩

lemma freeze {w : Bool → F} {n : ℕ∞} (hw : ∀ i, C n (w i))
    {ν : ℋ ℝ} (hν : Cv ν 0) (i : Bool) :
    Freeze n (turn ν w i) (w i) := by
  have hc (i) := Masks.freeze (phase (fun _ => Real.contDiff_cos.contDiffAt) hν) (hw i).freeze
  have hs (i) := Masks.freeze (phase (fun _ => Real.contDiff_sin.contDiffAt) hν) (hw i).freeze
  simp only [Real.cos_zero, Real.sin_zero, Masks.const, one_smul, zero_smul] at hc hs
  cases i
  · simpa only [sub_zero] using! (hc false).sub (hs true)
  · simpa only [zero_add] using! (hs false).add (hc true)

end Detune

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
