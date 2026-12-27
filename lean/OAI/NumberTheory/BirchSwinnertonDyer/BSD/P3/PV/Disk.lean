module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Apply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Settle.Settle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Substitution.PullRiesz
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Cancellation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Substitution.PullResults
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Substitute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.Entire

/-! # Germ length and curvature -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Limits
open TopologicalSpace Filter
open Vol ArcCat Germ

variable {S : Probe} [S.Saturated] {U : Opens ℂ}

open MeasureTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Paired Potential
open scoped ENNReal Topology

open SharedCat

/-- A local pivot injects on germs, with cokernel length computed by the disk mass.
`d` records the log determinant on the domain, `w` its Riesz measure there. -/
theorem pivot {A : ArcCat U S} (f : A ⟶ A) (hf : NColumn (f - 𝟙 _))
    {d : ℂ → EReal} {w} (hm : Potential.Local.Riesz d U w)
    (he : ∀ z (hz : z ∈ U), Det.D ((eval z hz).map f) = d z)
    (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U) :
    Mono ((sheaf i D hD).map f) ∧
    elen (cokernel ((sheaf i D hD).map f)) = w D.set := by
  exact (show Impl.Square f d w from ⟨hf, hm, he⟩).pivot i hD

def sz (F : Pair (ArcCat U S) ℤ)
    (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U) (j : ℤ) : ℝ≥0∞ :=
  elen ((F.map (sheaf i D hD)).complex.homology j)

def χ (F : Pair (ArcCat U S) ℤ)
    (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U) (m : ℝ) : Prop :=
  ∑' j, sz F i D hD j < ∞ ∧ m = ∑' j, (-1)^j * (sz F i D hD j).toReal

lemma length_of (F : Pair (ArcCat U S) ℤ)
    (hf : ∀ j, NColumn (F.blocks.p j - 𝟙 _))
    {d : ℤ → ℂ → EReal} {w : ℤ → Measure ℂ}
    (hm : ∀ j, Potential.Local.Riesz (d j) U (w j))
    (he : ∀ j z (hz : z ∈ U), Det.D ((eval z hz).map (F.blocks.p j)) = d j z)
    (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U)
    (hs : ∑' j, w j D.set < ∞) :
    χ F i D hD (∑' j, (-1)^(j+1) * (w j D.set).toReal) := by
  let K := F.map (sheaf i D hD)
  let L := LengthInf.std (i.site S).RAb
  have h j := pivot _ (hf j) (hm j) (he j) i D hD
  have mono j : Mono (K.blocks.p j) := (h j).1
  have e j : L (cokernel (K.blocks.p j)) = w j D.set := (h j).2
  have hi : (∑' j, L (cokernel (K.blocks.p j))) < ∞ := by
    simp_rw [e]; exact hs
  refine ⟨(Jensen.tsum_le_pivot K L mono).trans_lt hi, ?_⟩
  symm
  refine (Jensen.euler K L mono hi).trans ?_
  simp_rw [e]

lemma Admissible.eval {F : plane S} (h : Admissible F)
    {K} (hK : IsCompact K) :
    (μ F).eval K = ∑' j, (-1)^(j+1) * (riesz (u F j) K).toReal := by
  have ha := ENNReal.lt_top_of_tsum_ne_top (h.finite K hK).ne
  simp only [Mass.eval, μ, measureReal_def]
  rw [Jensen.mix_eq_sub (ENNReal.summable_toReal (h.finite K hK).ne),
    Measure.sum_apply _ hK.measurableSet, Measure.sum_apply _ hK.measurableSet,
    ENNReal.tsum_toReal_eq fun j ↦ (ha _).ne, ENNReal.tsum_toReal_eq fun j ↦ (ha _).ne]

/-- Curvature equals length of cohomology on the disk, even points. -/
theorem Admissible.length {F : plane S} (h : Admissible F)
    (i : Precision.Index) (D : Disk) :
    χ F i D (on_top D) ((μ F).eval D.set) := by
  rw [h.eval D.compact]
  exact length_of F h.nuclear
    (fun j => (h.subharmonic j).riesz_univ (h.proper j))
    (fun _ _ _ => rfl) i D (on_top D) (h.finite _ D.compact)

/-- Disk formula after holomorphic substitution, even ramified. -/
theorem Admissible.length_pull {F : plane S} (h : Admissible F)
    {g : ℂ → ℂ} (hg : Substitution U g)
    (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U) :
    χ (F.map (pull hg.analytic)) i D hD ((μ F).integral (countZeros g D)) := by
  obtain ⟨hs,he⟩ := hg.integral_sum hD _ h.finite
  rw [μ,he]
  have hμ j := (h.subharmonic j).riesz_univ (h.proper j)
  choose w hw using fun j => (hg.proper_comp (hμ j).toProper (fun _ _ => trivial)).exists_riesz
  have eq j := hg.pull_riesz (hμ j) (fun _ _ => trivial) (hw j) hD
  simp_rw [← eq] at hs ⊢
  refine length_of _ (fun j => ?_) hw (fun j z hz => ?_) i D hD hs
  · have n : NColumn (F.blocks.p j - 𝟙 _) := h.nuclear j
    have := n.pull hg.analytic (fun _ _ => trivial)
    rw [Functor.map_sub,CategoryTheory.Functor.map_id] at this
    exact this
  · change Det.D ((ArcCat.eval z hz).map ((pull hg.analytic).map (F.blocks.p j))) = _
    rw [eval_pull]; rfl

theorem Hyp.bounds {F : plane S} (h : Hyp F) : Bounds F := by
  exact Settle.bounds h

/-- For planes with nuclear columns and locally finite area integral of V we
still have regularity, curvature and the disk length formulas. -/
lemma regularity_of_area {F : plane S} (col : ∀ j, NColumn (diff F .p j))
    (hi : ∀ K, IsCompact K → (∫⁻ z in K, absSum F z) < ∞) :
    Regularity F := by
  exact Settle.of_area col hi

variable (F : Pair (Entire (Ban ℂ S)) ℤ)

lemma u_of_entire (j : ℤ) :
    u (F.map (ofEntire ⊤)) j = Jensen.ld (F.blocks.p j) := by
  funext z
  change Det.D ((eval z _).map ((ofEntire ⊤).map (F.blocks.p j))) = _
  rw [eval_ofEntire]; rfl

lemma μ_of_entire : μ (F.map (ofEntire ⊤)) = Jensen.potMass F.blocks.p := by
  simp [μ, Jensen.potMass, u_of_entire]

lemma admissible_of_entire (h : Jensen.Sector F.blocks.p) :
    Admissible (F.map (ofEntire ⊤)) where
  nuclear j := by
    have := (h.nuc j).nColumn ⊤
    rw [Functor.map_sub, CategoryTheory.Functor.map_id] at this
    exact this
  subharmonic j := by rw [u_of_entire]; exact h.subharmonic j
  proper j := by rw [u_of_entire]; exact h.exists_ld_ne_bot j
  finite K hK := by simp_rw [u_of_entire]; exact h.mass_lt_top hK

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
