module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyJetBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyHalfCriterion

/-!
# A chiral Green operator

A solution of the compatible spin-two system (ADS qecho) in
Green-operator form. `D` denotes the Dirac system, `Q`
its compatibility operator. Given a compatible chiral source `b`,
the operator produces a field with
\[
 D C = (b(t)-b(t-2\pi))/(2\pi).
\]
It operates on the two chiralities jointly; the source normal flux
should match across the wall; then the output matches in value.

Here this is a result on real spacetime, using the cylinder and its
right frame; no periodicity required. We include quantitative control
as a statement on bounded families of smooth fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Echo
open WCart
open scoped ContDiff Real Matrix.Norms.Elementwise

namespace Chime

abbrev Input := ESU → RHS ℂ
abbrev Output := ESU → R4 ℂ

def normal (x : ESU) : V3 ℂ := Complex.ofReal ∘ S3.xyz x.2

/-- Full smooth extensions; compatibility is needed only on the
physical half-cylinder. -/
structure Source (bp bm : Input) : Prop where
  smoothPlus : Cm ESU ∞ bp
  smoothMinus : Cm ESU ∞ bm
  plus : ∀ x ∈ ESU.half, Stf (bp x).1 ∧ TT.q Complex.I bp x = 0
  minus : ∀ x ∈ ESU.half, Stf (bm x).1 ∧ TT.q (-Complex.I) bm x = 0
  seam : ∀ x, ESU.z x = 0 → FluxMatch Complex.I (normal x) (bp x) (bm x)

def difference (b : Input) (x : ESU) : RHS ℂ :=
  (2 * π)⁻¹ • (b x - b (ESU.shift (-(2 * π)) x))

structure Solution (bp bm : Input) (w : Output) : Prop where
  isW : ∀ x ∈ ESU.half, IsW (w x)
  plus : ∀ x ∈ ESU.half, TT.d Complex.I (chiral Complex.I ∘ w) x = difference bp x
  minus : ∀ x ∈ ESU.half, TT.d (-Complex.I) (chiral (-Complex.I) ∘ w) x = difference bm x
  seam : ∀ x, ESU.z x = 0 →
    Match (normal x) (chiral Complex.I (w x)) (chiral (-Complex.I) (w x))

end Chime

open Chime

class ChimeTheory where
  play : Input → Input → Output
  solves {bp bm} : Source bp bm → Solution bp bm (play bp bm)
  nice {ι : Type} {bp bm : ι → Input} {n : ℕ} :
    Nice ESU (4*n+100) bp Set.univ →
    Nice ESU (4*n+100) bm Set.univ →
    Nice ESU n (fun i => play (bp i) (bm i)) Set.univ
  /-- Joint complex linearity and time translation equivariance,
  packaged here as preservation of finite linear relations among
  translated fields. -/
  linear {ι : Type} {bp bm : ι → Input} (s : Finset ι)
      (t : ι → ℝ) (c : ι → ℂ) :
    (∀ i, Cm ESU ∞ (bp i)) →
    (∀ i, Cm ESU ∞ (bm i)) →
    (∀ x, ∑ i ∈ s, c i • bp i (ESU.shift (t i) x) = 0) →
    (∀ x, ∑ i ∈ s, c i • bm i (ESU.shift (t i) x) = 0) →
    ∀ x, ∑ i ∈ s, c i • play (bp i) (bm i) (ESU.shift (t i) x) = 0

end Echo
end

/-! ## A convenience for bounded families -/

open Set Filter
open scoped Topology ContDiff

variable [HalfTheory] {ι : Type*} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞ω} {n : ℕ} {f : ι → ESU → F}

lemma jetBound_halfExt (hn : n ≤ k) (hk : k ≤ ∞)
    (hf : ∀ i x, x ∈ ESU.half → CmAt ESU k (f i) x)
    (hb : ∀ a b : ℝ, ∃ C, ∀ i, DSup n (f i) (iSlab (Icc a b)) C) :
    JetBound ESU k n (fun i => halfExt (f i)) univ := by
  refine JetBound.of_frNorm hn ESU.isDFrame (fun i _ _ => .of_forall ?_) ?_
  · exact cm_halfExt hk (fun _ hx => (hf i _ hx).cmWithinAt)
  intro x _
  have ha : x.1 - 1 < x.1 := sub_lt_self _ one_pos
  have he : x.1 < x.1 + 1 := lt_add_one _
  obtain ⟨C, hC⟩ := hb (x.1 - 1) (x.1 + 1)
  have ev : Slab (Icc (x.1 - 1) (x.1 + 1)) ∈ 𝓝 x :=
    continuous_fst.continuousAt (Icc_mem_nhds ha he)
  refine ⟨extCost n * max C 0, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ev] with y hy i
  exact dSup_iff.mp ((halfExtension (ha.trans he)).dSup_le
    (fun _ hz => (hf i _ hz.2).of_le hn) (le_max_right C _)
    (fun _ hw _ hz => le_max_of_le_left (hC i _ hw _ hz))) y hy

lemma JetBound.halfExt (hf : JetBound ESU k n f ESU.half) (hk : k ≤ ∞) :
    JetBound ESU k n (fun i => halfExt (f i)) univ := by
  refine jetBound_halfExt hf.le hk hf.cmAt fun a b => ?_
  have hK : IsCompact (iSlab (Icc a b)) := SlabLaw.compact_half isCompact_Icc
  obtain ⟨C, hC⟩ := (hf.mono (fun _ h => h.2)).compact_frNorm ESU.isDFrame hK
  exact ⟨C, fun i => dSup_iff.mpr (fun x hx => hC x hx i)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
