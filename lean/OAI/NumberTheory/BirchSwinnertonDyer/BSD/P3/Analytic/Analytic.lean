module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Cancellation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Pivot


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace BSD.P3.Analytic

open Vol Jensen Germ Paired Potential SharedCat

variable {S : Probe} [S.Saturated]
variable (F : Pair (Entire (Ban ℂ S)) ℤ)

/-- Log determinants of the pivots. -/
def u (j : ℤ) : ℂ → EReal := ld (F.blocks.p j)

/-- The alternating sum of log determinants (intended off polar set). -/
def Φ : ℂ → ℝ := pot F.blocks.p

/-- Length of cohomology of the germ complex. -/
def size (i : Precision.Index) (B : Disk) (j : ℤ) : ℝ≥0∞ :=
  elen ((F.map (O i B)).complex.homology j)

/-- At a regular point the potential is the desired alternating sum. -/
def Regular (z : ℂ) : Prop :=
  (∑' j, (u F j z).abs) < ∞ ∧
    HasSum (fun j ↦ (-1)^(j+1) * (u F j z).toReal) (Φ F z)

lemma regular {z : ℂ} (h : Jensen.Regular F.blocks.p z) : Regular F z :=
  ⟨regular_iff.mp h, h.summable_signed.hasSum⟩

lemma length (h : Sector F.blocks.p) (i : Precision.Index) (B : Disk) :
    (∑' j, size F i B j) < ∞ ∧
    (potMass F.blocks.p).eval B.set = ∑' j, (-1)^j * (size F i B j).toReal := by
  rw [h.eval B.compact]
  let K := F.map (O i B)
  let L := LengthInf.std (i.site S).RAb
  have hm (j) : Mono (K.blocks.p j) :=
    mono_O i B (h.nuc j) (h.exists_ld_ne_bot j)
  have e j : L (cokernel (K.blocks.p j)) = riesz (u F j) B.set :=
    elen_cokernel_O i B (h.nuc j) (h.exists_ld_ne_bot j)
  have hi : (∑' j, L (cokernel (K.blocks.p j))) < ∞ := by
    simp_rw [e]
    exact h.mass_lt_top B.compact
  refine ⟨(tsum_le_pivot K L hm).trans_lt hi, ?_⟩
  symm
  refine (euler K L hm hi).trans ?_
  simp_rw [e]
  rfl

/-- Summability, curvature and its values on closed disks, including points.
`Sector` here includes hypotheses on coefficients and growth, not just
the decay in a sector. The potential and the log determinants have further
normalization properties; see `Sector.conclusion` and `Sector.normalized`. -/
theorem curvature_length (h : Sector F.blocks.p) :
    (∀ j, Subharmonic (u F j)) ∧
    (∃ g : ℂ → EReal, Subharmonic g ∧ (∃ z, g z ≠ ⊥) ∧
      ∀ z, g z ≠ ⊥ → Regular F z) ∧
    (∃ μ, HasCurvature (Φ F) μ ∧
      ∀ i : Precision.Index, ∀ B : Disk,
        (∑' j, size F i B j) < ∞ ∧
        μ.eval B.set = ∑' j, (-1)^j * (size F i B j).toReal) := by
  refine ⟨h.subharmonic, ?_, _, h.hasCurvature, length F h⟩
  obtain ⟨g, hg, hg', -⟩ := h.conclusion.polar
  exact ⟨g, hg, h.exists_regular.imp (fun z => (hg' z).mpr),
    fun z hz => regular F ((hg' z).mp hz)⟩

end BSD.P3.Analytic

end
end OAI.NumberTheory.BirchSwinnertonDyer
