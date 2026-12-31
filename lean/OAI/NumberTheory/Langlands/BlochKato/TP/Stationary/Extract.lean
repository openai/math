module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HasStill.StationaryAPI
public import OAI.NumberTheory.Langlands.HeckeChar.HeckeLaw
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.Small
import OAI.NumberTheory.Langlands.QuotientSeparation

/-! # Extract a stationary unit marker from a central zero -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Stationary

open Langlands

open Langlands.GlobalLanglandsGroup Langlands.HeckeLFunctions _root_.Topology

variable {K E : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [HasPicard K] [Picard K]
  {H : HilbRep (TimeGroup K)}
  [Field E] [NumberField E]

public theorem extract
    (ι : ClosureHom ℚ E) (χ : HeckeChar E)
    (ht : ∀ t, χ (IdeleClass.sectionTime E t) = 1)
    (law : χ.Law H ι) (ord : χ.euler.completed.ord (1 / 2) ≠ 0) :
    HasStill H := by
  -- Choose a unit vector.
  have : Nontrivial (χ.eigenspace H ι 0) := by
    have n : χ.m H ι 0 ≠ 0 := by
      rw [law.ord] at ord
      simpa [EulerData.signedSpectrum] using ord
    exact Module.nontrivial_of_finrank_pos (R := ℂ) (Nat.pos_of_ne_zero n)
  obtain ⟨v, nv⟩ : ∃ v : χ.eigenspace H ι 0, ‖v‖ = 1 := by
    obtain ⟨w, nw⟩ := exists_ne (0 : χ.eigenspace H ι 0)
    exact ⟨(‖w‖ : ℂ)⁻¹ • w, by simp [norm_smul, nw]⟩
  let f := χ.comp (picard K ι)
  have time (t : Multiplicative ℝ) : f (t, 1) = 1 := by
    change χ (picard K ι (t, 1)) = _
    rw [Picard.split, ht]
  -- Small kernel in K, contained in KF and in the pullback character's kernel.
  let r := f.comp (ContinuousMonoidHom.inr _ _)
  obtain ⟨U, near, small⟩ := r.exists_small
  have : Subtype.val '' U ∈ 𝓝 (1 : K) :=
    ((KF K ι).isOpen.isOpenMap_subtype_val).image_mem_nhds near
  obtain ⟨q, sub⟩ := LieQuotient.exists_kernel_subset this
  let S := q.kernel.comap (KF.subtype K ι).toMonoidHom
  have inc : S ≤ r.ker := by
    apply small
    intro z hz
    obtain ⟨y, hy, e⟩ := sub (show z.val ∈ q.kernel from hz)
    rwa [← Subtype.ext e]
  refine ⟨v, q, nv, ?_⟩
  rintro ⟨t, g⟩ hg
  obtain ⟨z, _, rfl⟩ := sub ((q.proj_eq_one g).mp hg)
  have h : f (t, z) = 1 := by
    have hz : f (1, z) = 1 := inc (show z ∈ S from (q.proj_eq_one z.val).mp hg)
    rw [show (t, z) = (t, 1) * (1, z) by simp, map_mul, time, hz, mul_one]
  have h' : χ.pic K ι (t, z) = 1 := congrArg Units.val h
  simpa [h'] using v.prop (t, z)

end OAI.NumberTheory.Langlands.BlochKato.TP.Stationary
