module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Cancel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.Relax
public import Mathlib.Analysis.Real.Cardinality

/-!
# Recovery from width-indexed slot heights
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

open Langlands

structure CostData (N : Profile G → ℝ → ℝ → ℝ) (h : ℝ → Profile G → ℝ≥0∞) : Prop where
  lsc (d : ℝ) : LowerSemicontinuous (h d)
  zero {d : ℝ} {f : Profile G} : d ≤ f.mass → h d f = 0
  submod {d e : ℝ} (hd : d ≤ e) (f g : Profile G) (hf : (f ⊔ g).mass < d) :
    h d (f ⊔ g) + h e (f ⊓ g) ≤ h e f + h d g
  zoom (d : ℝ) (f : Profile G) (z : TimeGroup G) :
    h d f = ENNReal.ofReal (scale z) * h (d/scale z) (f.zoom z)
  tendsto (d : ℝ) {f : Profile G} (hf : f.Jordan) :
    Tendsto (fun b => ENNReal.ofReal (N f b d - b*f.mass)) atTop (𝓝 (h d f))

namespace CostData

variable {N : Profile G → ℝ → ℝ → ℝ} {h : ℝ → Profile G → ℝ≥0∞} (hs : CostData N h)
include hs

lemma input (d : ℝ) : ∃ c p, RecoveryInput d (h d) c p := by
  let c (z : TimeGroup G) := ((scale z)⁻¹).toNNReal
  have hc : Tendsto c (𝓝 1) (𝓝 1) := by
    have hc : ContinuousAt c 1 := by
      unfold c
      fun_prop (disch := exact (scale_pos _).ne')
    simpa [c] using hc.tendsto
  refine ⟨c,c,hs.lsc _,hc,hc,Eventually.of_forall ?_⟩
  intro z hz f g hf
  have hd := f.mass_nonneg.trans_lt hf
  have hz' : scale z ≤ 1 := Real.exp_le_one_iff.mpr hz
  have hd' : d ≤ d/scale z :=
    (le_div_iff₀ (scale_pos _)).mpr (by simpa using mul_le_mul_of_nonneg_left hz' hd.le)
  have he (F : Profile G) :
      (c z : ℝ≥0∞)*h d F = h (d/scale z) (F.zoom z) := by
    rw [hs.zoom d F z, ← mul_assoc]
    change ENNReal.ofReal _ * _ * _ = _
    rw [← ENNReal.ofReal_mul (inv_pos.mpr (scale_pos z)).le,
      inv_mul_cancel₀ (scale_ne_zero z), ENNReal.ofReal_one, one_mul]
  have hc (z) : (c z : ℝ) = (scale z)⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr (scale_pos z)).le
  have hzoom (z) (f : Profile G) : c z • f.left z = f.zoom z :=
    congrArg (· • f.left z) (NNReal.eq (hc z))
  rw [hzoom, show (c z)⁻¹ = c z⁻¹ by ext; simp [hc, scale_inv],
      hzoom, he, he, Profile.zoom_inf, Profile.zoom_zoom, mul_inv_cancel, Profile.zoom_one]
  exact hs.submod hd' _ _

lemma affine (m : Market N) (t : Tail N)
    {f : Profile G} (hf : f.Jordan) {w : ℝ} (hw : f.mass < w) :
    h w f = ENNReal.ofReal ((w - f.mass) * f.moment) + intercept N f :=
  tendsto_nhds_unique (hs.tendsto w hf) (m.tendsto_affine t hf hw)

lemma source (m : Market N) (t : Tail N) : Law.Source h (intercept N) where
  input := hs.input
  affine hf _ hw := hs.affine m t hf hw
  smul {_} _ := m.intercept_smul _
  zoom {_} _ := m.intercept_zoom _
  dual {_} _ := m.intercept_dual _

lemma unique [T2Space G] [SecondCountableTopology G] [RecoveryTheory.{0}]
    {h' : ℝ → Profile G → ℝ≥0∞} (hs' : CostData N h') (m : Market N) (t : Tail N) :
    h = h' := by
  ext d f
  rcases lt_or_ge f.mass d with hw | hw
  · rw [(hs.source m t).relax_affine hw, (hs'.source m t).relax_affine hw]
  rw [hs.zero hw, hs'.zero hw]

end CostData

variable {S : Space} (T : Stage G ℝ S)

/-- Inputs for the final analytic closure in a saturated stage. -/
structure Results : Prop where
  costs : ∀ i : ℝ, ∃ h, CostData T.slots.number h ∧
    ∀ (p : Pack) (b : MP G ℝ), b.Fresh i → ∀ f : Profile G,
      ENNReal.ofReal p.size * T.gauge i (T.slot p (b + Finsupp.single i f)) =
        h (p.size - b.mass) f
  rows : ∀ f g : Profile G, f.Jordan → g.Jordan →
    ∃ t, Bound T.slots.number f g t ∧ Pays T.slots.number f g t

variable {T}

lemma Results.energized [T2Space G] [SecondCountableTopology G]
    [RecoveryTheory.{0}] [Law.Theory.{0}] [TailTheory]
    (r : Results T) (hs : T.slots.Scene) :
    ∃ h E, T.Energized h E ∧ Certificate T.slots.number h E := by
  obtain ⟨h, hd, _⟩ := r.costs 0
  obtain ⟨E, hl, hint⟩ := Law.Theory.heightLaw (hd.source hs.market hs.tail)
    (restriction hs.market r.rows)
  refine ⟨h,E, ⟨hl, fun i => ?_⟩, hd.input, hint, hs.tail, ?_⟩
  · obtain ⟨h', hd', hc⟩ := r.costs i
    rw [hd.unique hd' hs.market hs.tail]
    exact hc
  intro k hk d e hw f g hf hg hf' hg'
  obtain ⟨_, a, b⟩ := r.rows f g hf hg
  exact cancel hs.market a b hf' hg' hk hw

end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
