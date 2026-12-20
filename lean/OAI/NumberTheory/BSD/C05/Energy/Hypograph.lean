module

public import OAI.NumberTheory.BSD.C05.Energy.Euler
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Convex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Matrix hypograph and flag extension

Defines closedness of a matrix degree, the layer integral, simple regular
flags and the full regular domain. Establishes elementary properties
(particularly, scalarization). More results on closedness, energy and
general regular flags in subsequent files.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Paints

open HeckeWeil.AR Filter Topology MeasureTheory

/-! ## Integrability into swatches -/

theorem integrable_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → E} (h : ∀ g : E →ₗ[ℝ] ℝ, Integrable (fun x => g (f x)) μ) :
    Integrable f μ := by
  let b := Module.finBasis ℝ E
  have hb : (fun x => ∑ i, b.coord i (f x) • b i) = f := by
    funext x
    simp only [Module.Basis.coord_apply, Module.Basis.sum_repr]
  rw [← hb]
  exact integrable_finsetSum _ fun i _ => (h _).smul_const _

namespace Paint
variable (P : Paint)

theorem dotB_bijective : Function.Bijective P.dotB := by
  have hi : Function.Injective P.dotB :=
    fun _ _ h => P.eq_of_dot_right fun m => DFunLike.congr_fun h m
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → P.Swatch}

theorem integrable_dot (X : P.Swatch) (h : Integrable f μ) :
    Integrable (fun x => X ⬝ₘ f x) μ :=
  (P.dotL.right X).integrable_comp h

theorem integrable_of_dot
    (h : ∀ X, Integrable (fun x => X ⬝ₘ f x) μ) :
    Integrable f μ := by
  apply integrable_of_dual
  intro g
  obtain ⟨X, rfl⟩ := P.dotB_bijective.surjective g
  exact h X

theorem dot_integral (X : P.Swatch) (h : Integrable f μ) :
    X ⬝ₘ (∫ x, f x ∂μ) = ∫ x, X ⬝ₘ f x ∂μ :=
  ((P.dotL.right X).integral_comp_comm h).symm

end Paint

namespace MatrixDegree

variable {P : Paint} {L : Type*} [RankLat L] (D : MatrixDegree P L)

/-! ## Hypograph -/

def hypograph : Set (L × P.Swatch) := {p | D.reg p.1 ∧ p.2 ≤ D.d p.1}

/-- Closed matrix hypograph. -/
def Closed : Prop := IsClosed D.hypograph

/-- Upper semicontinuity in PSD order on regular cuts. -/
def RUSC : Prop :=
  ∀ ⦃x⦄, D.reg x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y in 𝓝 x, D.reg y → D.d y ≤ D.d x + ε • 1

section Closed
variable {D}

lemma Closed.isClosed (h : D.Closed) : IsClosed D.hypograph := h

lemma Closed.limit (h : D.Closed) {ι : Type*} {l : Filter ι} [l.NeBot]
    {X : ι → L} {x} {f : ι → P.Swatch} {a}
    (hX : Tendsto X l (𝓝 x)) (hf : Tendsto f l (𝓝 a))
    (hmem : ∀ᶠ i in l, D.reg (X i) ∧ f i ≤ D.d (X i)) :
    D.reg x ∧ a ≤ D.d x :=
  h.isClosed.mem_of_tendsto (hX.prodMk_nhds hf) hmem

lemma Closed.level (h : D.Closed) (m : P.Swatch) :
    IsClosed {x | D.reg x ∧ m ≤ D.d x} :=
  h.isClosed.preimage (continuous_id'.prodMk continuous_const)

lemma Closed.addRegular (h : D.Closed) {f : L → P.Swatch} (hf : Continuous f)
    {hb hs hc} : (D.addRegular f hb hs hc).Closed := by
  let g (p : L × P.Swatch) := (p.1, p.2 - f p.1)
  have he : (D.addRegular f hb hs hc).hypograph = g ⁻¹' D.hypograph := by
    ext p
    simp only [hypograph, Set.mem_ofPred, Set.mem_preimage, reg_addRegular, g,
      sub_le_iff_le_add]
    by_cases hp : D.reg p.1
    · rw [D.d_addRegular hp]
    · simp [hp]
  rw [Closed, he]
  exact h.isClosed.preimage (continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst)))

end Closed

/-! ## Flags -/

def layer (F : ShaFiniteness.F L) (t : ℝ) : P.Swatch :=
  D.d (cut F t) - if t ≤ 0 then D.d ⊤ else 0

/-- Degree spread to flags by layer integration. -/
def spread (F : ShaFiniteness.F L) : P.Swatch :=
  ∫ t, D.layer F t

/-- Regular simple flag: every cut regular. -/
structure Simple (F : ShaFiniteness.F L) : Prop where
  simple : ShaFiniteness.Simple F
  reg (t : ℝ) : D.reg (cut F t)

/-- Regular flag: almost every cut regular, layer integrable. -/
structure Regular (F : ShaFiniteness.F L) : Prop where
  reg : ∀ᵐ t, D.reg (cut F t)
  int : Integrable (D.layer F)

variable {F G : ShaFiniteness.F L} {X : P.Swatch}

lemma isSublattice : IsSublattice {x | D.reg x} :=
  ⟨fun _ hx _ hy => D.reg_sup hx hy, fun _ hx _ hy => D.reg_inf hx hy⟩

lemma simple_iff : D.Simple F ↔ ShaFiniteness.SimpleOn {x | D.reg x} F :=
  ⟨fun h => ⟨h.simple, h.reg⟩, fun h => ⟨h.simple, h.mem⟩⟩

@[simp]
lemma simple_zero : D.Simple 0 :=
  ⟨ShaFiniteness.simple_zero, fun _ => by rw [cut_zero]; split <;> simp⟩

lemma simple_indic {x} (h : D.reg x) : D.Simple (ShaFiniteness.indic x) :=
  ⟨ShaFiniteness.simple_ind (X := ShaFiniteness.F L) x, fun _ => by rw [ShaFiniteness.indic, cut_ind]; split_ifs <;> simp [h]⟩

namespace Simple
variable {D}

lemma on (h : D.Simple F) : ShaFiniteness.SimpleOn {x | D.reg x} F := D.simple_iff.mp h

lemma shift (h : D.Simple F) (a : ℝ) : D.Simple (shift F a) :=
  D.simple_iff.mpr (h.on.shift _)

lemma dil (h : D.Simple F) (a : ℝ) : D.Simple (dil a F) :=
  D.simple_iff.mpr (h.on.dil _)

lemma inf (h : D.Simple F) (k : D.Simple G) : D.Simple (F ⊓ G) :=
  D.simple_iff.mpr (h.on.inf k.on D.isSublattice)

lemma sup (h : D.Simple F) (k : D.Simple G) : D.Simple (F ⊔ G) :=
  D.simple_iff.mpr (h.on.sup k.on D.isSublattice)

lemma cadd (h : D.Simple F) (k : D.Simple G) : D.Simple (cadd F G) :=
  D.simple_iff.mpr (h.on.cadd k.on D.isSublattice)

lemma chord (h : D.Simple F) (k : D.Simple G) (t) : D.Simple (chord F G t) :=
  D.simple_iff.mpr (h.on.chord k.on D.isSublattice _)

end Simple

@[simp]
lemma simple_anchor (a : ℝ) : D.Simple (anchor a) :=
  D.simple_zero.shift a

lemma dot_layer (X : P.Swatch) (F t) :
    X ⬝ₘ D.layer F t = HeckeWeil.AR.layer (fun x => X ⬝ₘ D.d x) F t := by
  rw [layer, HeckeWeil.AR.layer, Paint.dot_sub_right]
  split <;> simp

lemma layer_view (h : 0 ≤ X) (F t) :
    HeckeWeil.AR.layer (D.view X).d F t = X ⬝ₘ D.layer F t := by
  rw [dot_layer, funext (D.d_view h)]
  rfl

lemma integrable_layer (h : ShaFiniteness.Simple F) : Integrable (D.layer F) := by
  apply P.integrable_of_dot
  intro X
  simp only [dot_layer]
  exact h.integrable_layer (by simp)

lemma dot_spread (h : Integrable (D.layer F)) (X : P.Swatch) :
    X ⬝ₘ D.spread F = ShaFiniteness.spread (fun x => X ⬝ₘ D.d x) F := by
  rw [spread, P.dot_integral X h, ShaFiniteness.spread]
  simp only [dot_layer]

lemma dot_spread_simple (h : ShaFiniteness.Simple F) (X : P.Swatch) :
    X ⬝ₘ D.spread F = ShaFiniteness.spread (fun x => X ⬝ₘ D.d x) F :=
  D.dot_spread (D.integrable_layer h) _

lemma Simple.regular {D : MatrixDegree P L} (h : D.Simple F) : D.Regular F :=
  ⟨.of_forall h.reg, D.integrable_layer h.simple⟩

@[simp]
lemma regular_zero : D.Regular 0 := D.simple_zero.regular

lemma regular_indic {x} (h : D.reg x) : D.Regular (ShaFiniteness.indic x) :=
  (D.simple_indic h).regular

@[simp]
lemma regular_anchor (a : ℝ) : D.Regular (anchor a) :=
  (D.simple_anchor a).regular

@[simp]
lemma spread_zero : D.spread 0 = 0 := by
  apply P.eq_of_dot_left
  intro X
  rw [D.dot_spread_simple ShaFiniteness.simple_zero, Paint.dot_zero_right]
  exact ShaFiniteness.spread_zero (by simp)

@[simp]
lemma spread_indic (x) : D.spread (ShaFiniteness.indic x) = D.d x := by
  apply P.eq_of_dot_left
  intro X
  rw [ShaFiniteness.indic, D.dot_spread_simple (ShaFiniteness.simple_ind _)]
  exact ShaFiniteness.spread_ind (by simp) _

@[simp]
lemma spread_anchor (a : ℝ) : D.spread (anchor a) = a • D.d ⊤ := by
  apply P.eq_of_dot_left
  intro X
  rw [D.dot_spread_simple (ShaFiniteness.simple_anchor _), Paint.dot_smul_right]
  exact ShaFiniteness.spread_anchor (by simp) _

lemma spread_shift_simple (h : ShaFiniteness.Simple F) (a : ℝ) :
    D.spread (shift F a) = D.spread F + a • D.d ⊤ := by
  apply P.eq_of_dot_left
  intro X
  rw [D.dot_spread_simple (h.shift _), Paint.dot_add_right,
    D.dot_spread_simple h, Paint.dot_smul_right]
  exact h.spread_shift (by simp) _

lemma spread_dil_simple (h : ShaFiniteness.Simple F) {a : ℝ} (ha : 0 ≤ a) :
    D.spread (dil a F) = a • D.spread F := by
  apply P.eq_of_dot_left
  intro X
  rw [D.dot_spread_simple (h.dil _), Paint.dot_smul_right, D.dot_spread_simple h]
  exact ShaFiniteness.spread_dil (by simp) ha F

lemma le_spread_cadd_simple (h : D.Simple F) (k : D.Simple G) :
    D.spread F + D.spread G ≤ D.spread (cadd F G) := by
  apply P.le_iff_probe.mpr
  intro i x
  rw [Paint.dot_add_right, D.dot_spread_simple h.simple, D.dot_spread_simple k.simple,
    D.dot_spread_simple (h.cadd k).simple]
  apply h.on.le_spread_cadd k.on D.isSublattice (by simp)
  intro a ha b hb
  rw [← Paint.dot_add_right, ← Paint.dot_add_right]
  exact P.dot_mono_right (P.probe_nonneg i x) (D.supermod ha hb)

section Map

variable {Q : Paint} (f : P.Swatch →ₗ[ℝ] Q.Swatch) (hf : Monotone f)

@[simp]
lemma simple_map : (D.map f hf).Simple F ↔ D.Simple F := by
  rw [simple_iff, simple_iff, reg_map]

lemma layer_map (F : ShaFiniteness.F L) (t : ℝ) :
    (D.map f hf).layer F t = f (D.layer F t) := by
  simp only [layer, d_map, map_sub]
  split <;> simp

lemma Regular.map {D : MatrixDegree P L} (h : D.Regular F) :
    (D.map f hf).Regular F := by
  refine ⟨h.reg, ?_⟩
  rw [funext (D.layer_map f hf F)]
  exact f.toContinuousLinearMap.integrable_comp h.int

lemma spread_map (h : Integrable (D.layer F)) :
    (D.map f hf).spread F = f (D.spread F) := by
  simp only [spread, layer_map]
  exact f.toContinuousLinearMap.integral_comp_comm h

end Map

end MatrixDegree
end OAI.NumberTheory.BSD.Paints
