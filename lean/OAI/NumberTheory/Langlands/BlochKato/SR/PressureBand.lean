module

public import OAI.NumberTheory.Langlands.BlochKato.SR.PressureInk
public import OAI.NumberTheory.Langlands.BlochKato.SR.Price
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The shape and cost of a narrow band
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

theorem Patch.slot {f} (h : Patch T f) (i) :
    (T.stencil i).Slot (T.pull i f) where
  nonneg := T.pull_pos i h.nonneg
  narrow := T.pull_short i h.short
  coarse z w ht hg := by
    change f (z.1, B.C.tr _ z.2) = f (w.1, B.C.tr _ w.2)
    rw [ht]
    apply h.hue.2
    change B.C.shade _ = B.C.shade _
    simp only [← B.C.pigment_label]
    rw [show B.C.label _ z.2 = _ from hg]
    rfl
  same z w hz hw := by
    change B.C.pigment _ (B.C.label _ z.2) = B.C.pigment _ (B.C.label _ w.2)
    simp only [B.C.pigment_label]
    obtain ⟨l,hl⟩ := h.hue.1
    exact (not_ne_iff.mp (mt (hl (T.blur i z)) hz)).trans
      (not_ne_iff.mp (mt (hl (T.blur i w)) hw)).symm

theorem narrow_short {f} (hf : T.music.Narrow f) : Surface.Short f := by
  obtain ⟨X,l,h⟩ := hf
  refine ⟨X-1/25,X+1/25,by linarith,fun z hz => ?_⟩
  by_contra ne
  have := abs_le.mp (h z ne).1
  exact hz ⟨by linarith, by linarith⟩

/-- Broaden within the pitch allowance to a payable patch. -/
theorem patch_sup {f : Age B.C.base.G} (hp : 0 ≤ f) (hf : T.music.Narrow f)
    {L} (hL : ∀ z, f.sig z ≤ L) :
    ∃ g, Patch T g ∧ f ≤ g ∧ ∀ z, g.sig z ≤ L := by
  obtain ⟨X,l,h⟩ := hf
  let a := X-1/24
  let b := X+1/24
  let s := {y : B.C.base.G | T.music.paint y = T.music.paint l}
  have hs : IsClopen s :=
    (isClopen_discrete {B.C.shade l}).preimage B.C.shade.continuous
  let g := (L • Age.box 0 a b).mask hs
  have lp : 0 ≤ L := le_trans (Age.sig_nonneg.mpr hp 1) (hL 1)
  have pos : 0 ≤ g := by
    apply Age.mask_nonneg
    exact fun z => mul_nonneg lp (Age.box_nonneg 0 a b z)
  refine ⟨g,⟨⟨a,b,by unfold a b; linarith,?_⟩,⟨⟨l,?_⟩,?_⟩,pos⟩,?_,?_⟩
  · intro z hz
    have h' : z.1.toAdd ∉ Set.Ioc a b := mt (@Set.Ioc_subset_Icc_self _ _ _ _ _) hz
    simp [g, Age.mask_apply, Set.indicator, Age.box_apply, h']
  · intro z hz
    exact Set.indicator_of_notMem (s := Prod.snd ⁻¹' s) (a := z) hz _
  · intro x u v e
    unfold g; rw [Age.mask_apply,Age.mask_apply]
    have w : (x,u) ∈ Prod.snd ⁻¹' s ↔ (x,v) ∈ Prod.snd ⁻¹' s := ⟨fun q => e.symm.trans q,fun q => e.trans q⟩
    by_cases z : (x,u) ∈ Prod.snd ⁻¹' s
    · rw [Set.indicator_of_mem z, Set.indicator_of_mem (w.mp z),
        Age.smul_apply, Age.smul_apply, Age.box_apply,Age.box_apply]
    · rw [Set.indicator_of_notMem z, Set.indicator_of_notMem (w.not.mp z)]
  · intro z
    change f z ≤ g z
    by_cases hz : f z = 0
    · rw [hz]; exact pos z
    obtain ⟨ht,he⟩ := h z hz
    have ht' : z.1.toAdd ∈ Set.Ioc a b := by
      obtain ⟨_,_⟩ := abs_le.mp ht
      constructor <;> (first|unfold a|unfold b) <;> linarith
    rw [f.apply_eq, g.apply_eq]
    gcongr
    · exact inv_nonneg.mpr (Age.rt_pos _).le
    have : z ∈ Prod.snd ⁻¹' s := he
    simp only [g,Age.sig_mask,Set.indicator_of_mem this, Age.sig_smul, Pi.smul_apply, smul_eq_mul, Age.sig_box, ite_eq_left ht', zero_mul, Real.exp_zero, mul_one]
    exact hL z
  · intro z
    simp [g,Age.sig_mask,Set.indicator, Age.sig_box]
    split_ifs; exacts [le_rfl, lp, lp]

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
open TimeGroup

private theorem average {f : Age G} {a b C : ℝ}
    (h : f.InPitch (Set.Icc a b)) (lt : b-a < 1/10)
    (pos : 0 ≤ C) (bound : ∀ z, f z ≤ C) : Age.H f ≤ C := by
  let S := {z : TimeGroup G | z.1.toAdd ∈ Set.Icc a b}
  have vol : (kappa G) S ≤ 1 := by
    rw [show S = Prod.fst ⁻¹' {x | x.toAdd ∈ Set.Icc a b} from rfl, kappa,
        ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
    change volume (Set.Icc a b) ≤ 1
    rw [Real.volume_Icc, ENNReal.ofReal_le_one]
    linarith
  rw [Age.H_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) h]
  calc
    _ ≤ ∫ _z in S, C ∂kappa G := integral_mono f.integrable.integrableOn
      (integrableOn_const (vol.trans_lt ENNReal.one_lt_top).ne) bound
    _ ≤ C := by
      rw [setIntegral_const, smul_eq_mul]
      apply mul_le_of_le_one_left pos
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top vol

theorem aperture {f : Age G} (hp : 0 ≤ f) (h : Surface.Short f)
    {L : ℝ} (hL : ∀ z, f.sig z ≤ L) :
    ∃ D : ℝ, 0 < D ∧ (∀ z, Age.u z * f z ≤ D) ∧ Age.H f * D ≤ 100 * L^2 := by
  have lp : 0 ≤ L := le_trans (Age.sig_nonneg.mpr hp 1) (hL 1)
  rcases lp.eq_or_lt with e|l
  · subst L
    have : f = 0 := le_antisymm (Age.sig_le_sig.mp (by rw [Age.sig_zero]; exact hL)) hp
    exact ⟨1,by simp [this]⟩
  obtain ⟨a,b,ht,p⟩ := h
  refine ⟨Real.exp (b/2)*L, by positivity, ?_, ?_⟩
  · intro z
    by_cases hz : z.1.toAdd ∈ Set.Icc a b
    · rw [← Age.rt_mul_sig, Age.rt]
      exact mul_le_mul_of_nonneg (by gcongr; exact hz.2) (hL z) (Real.exp_pos _).le lp
    rw [p z hz,mul_zero]
    positivity
  · have ub : Age.H f ≤ Real.exp (-(a/2))*L := average p ht (by positivity) fun z => by
      by_cases hz : z.1.toAdd ∈ Set.Icc a b
      · rw [f.apply_eq, Age.rt, ← Real.exp_neg]
        exact mul_le_mul_of_nonneg (by gcongr; exact hz.1) (hL z) (Real.exp_pos _).le lp
      rw [p z hz]; positivity
    apply (mul_le_mul_of_nonneg_right ub (by positivity)).trans
    rw [mul_mul_mul_comm, ← Real.exp_add, ← sq]
    gcongr
    apply le_trans (b := Real.exp 1) (Real.exp_le_exp.mpr (by linarith))
    linarith [Real.exp_one_lt_three]
end
end OAI.NumberTheory.Langlands.BlochKato.SR
