module
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

open MeasureTheory

/-!
# Approximation of rectangles

Used for continuity of diagonals.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Profile
open Set Filter Topology

variable {G : QGroup}

/-- Graph at positive values. -/
public def posGraph (P : Profile G) : Set (Z G × ℝ) :=
  {p | 0 < p.2 ∧ P p.1 = p.2}

public theorem mem_posGraph (P : Profile G) (p) :
    p ∈ P.posGraph ↔ 0 < p.2 ∧ P p.1 = p.2 := Iff.rfl

public theorem measurableSet_posGraph (P : Profile G) : MeasurableSet P.posGraph :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_eq_fun (P.measurable.comp measurable_fst) measurable_snd)

/-- Approximation from below, with compact positive graph. -/
public theorem exists_compact_graph_le (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Profile G, Q ≤ P ∧ IsCompact Q.posGraph ∧ dist P Q < ε := by
  let f (x : Z G) := (x, P x)
  have hf : Measurable f := measurable_id.prodMk P.measurable
  have hs : f ⁻¹' P.posGraph = P.support := by
    ext x
    simp [mem_posGraph, f]
  let μ := (kappa G).withDensity (fun x => ENNReal.ofReal (P x))
  have hμ (s : Set (Z G)) (h : MeasurableSet s) :
      μ s = ENNReal.ofReal (∫ x in s, P x ∂kappa G) :=
    (withDensity_apply _ h).trans
      (ofReal_integral_eq_lintegral_ofReal P.integrable.integrableOn
        (Eventually.of_forall P.nonneg)).symm
  have : IsFiniteMeasure μ := ⟨by rw [hμ _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨K, hk, hc, hsmall⟩ :=
    P.measurableSet_posGraph.exists_isCompact_sdiff_lt (μ := μ.map f)
      (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hε).ne'
  let S := f ⁻¹' K
  have hm : MeasurableSet S := hf hc.measurableSet
  have hsp : S ⊆ P.support := hs ▸ preimage_mono hk
  refine ⟨P.piece S, P.piece_le, ?_, ?_⟩
  · suffices (P.piece S).posGraph = K from this.symm ▸ hc
    apply Subset.antisymm
    · rintro ⟨x, y⟩ ⟨(hy : 0 < y), (he : P.piece S x = y)⟩
      by_cases h : x ∈ S
      · rw [P.piece_apply_of_mem hm h] at he
        rw [← he]
        exact h
      · rw [P.piece_apply_of_notMem h] at he
        exact (hy.ne he).elim
    · rintro ⟨x, y⟩ hp
      obtain ⟨hy, (he : P x = y)⟩ := hk hp
      subst y
      exact ⟨hy, P.piece_apply_of_mem hm hp⟩
  · rw [Measure.map_apply hf (P.measurableSet_posGraph.diff hc.measurableSet),
      preimage_sdiff, hs, hμ _ (P.measurableSet_support.diff hm),
      setIntegral_sdiff hm P.integrable.integrableOn hsp,
      ENNReal.ofReal_lt_ofReal_iff hε] at hsmall
    rw [dist_eq_mass_sub_of_le P.piece_le, mass_piece P hm, mass,
      ← setIntegral_support]
    exact hsmall

private theorem rect_of_strict {p : ℕ → Profile G} {P F H : Profile G}
    (hp : ∀ n, (p n).Lsc) (hm : Monotone p)
    (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z)))
    (hf : IsCompact F.posGraph) (hh : IsCompact H.posGraph)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ x y, 0 < F x → 0 < H y →
      x.R * (c * F x) + y.R * H y < y.R * P (y*x⁻¹)) :
    ∃ n, (p n).Rect (F.scale c) H := by
  let f (t : (Z G × ℝ) × (Z G × ℝ)) :=
    (t.2.1 * t.1.1⁻¹,
      (t.1.1.R * (c * t.1.2) + t.2.1.R * t.2.2) / t.2.1.R)
  have hcf : Continuous f := by
    unfold f
    exact Continuous.prodMk (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) (fun _ => Z.R_ne_zero _))
  let U (n : ℕ) := f ⁻¹' {q | q.2 < p n q.1}
  have ho (n) : IsOpen (U n) := (hp n).isOpen_under.preimage hcf
  have hm' : Monotone U :=
    fun _ _ hij t ht => lt_of_lt_of_le ht (hm hij (f t).1)
  have hcov : F.posGraph ×ˢ H.posGraph ⊆ ⋃ n, U n := by
    rintro ⟨⟨x, r⟩, ⟨y, s⟩⟩ ⟨⟨hr, (he : F x = r)⟩, ⟨hs, (he' : H y = s)⟩⟩
    subst r s
    obtain ⟨n, hn⟩ := ((hl (y*x⁻¹)).eventually
      (lt_mem_nhds ((div_lt_iff₀' y.R_pos).mpr (h x y hr hs)))).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := (hf.prod hh).elim_directed_cover U ho hcov hm'.directed_le
  use n
  intro x y hx hy
  rw [F.scale_apply_of_nonneg hc.le] at hx ⊢
  refine le_of_lt ((div_lt_iff₀' y.R_pos).mp ?_)
  exact hn (a := ((x, F x), (y, H y)))
    ⟨⟨(mul_pos_iff_of_pos_left hc).mp hx, rfl⟩, ⟨hy, rfl⟩⟩

/-- Rectangles at a pointwise increasing limit can be approximated in profile
metric by rectangles at finite stages (both profiles shrinking).

We approximate by subprofiles with compact graph at positive values (via
inner regularity on the graph), then shrink one profile by a factor just
below one to make the rectangle inequality strict on the compact product. -/
public theorem Rect.mem_closure {p : ℕ → Profile G} {P F H : Profile G}
    (h : P.Rect F H)
    (hp : ∀ n, (p n).Lsc) (hm : Monotone p)
    (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z))) :
    (F, H) ∈ closure {q : Profile G × Profile G |
      q.1 ≤ F ∧ q.2 ≤ H ∧ ∃ n, (p n).Rect q.1 q.2} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨F', hle, hf, hd⟩ := F.exists_compact_graph_le hε
  obtain ⟨H', hle', hh, hd'⟩ := H.exists_compact_graph_le hε
  have hcont : Continuous fun t => dist F (F'.scale t) := by fun_prop
  have he : ∀ᶠ t in 𝓝[<] (1 : ℝ), dist F (F'.scale t) < ε :=
    hcont.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hd))
  obtain ⟨c, hdist, hc, hc'⟩ := (he.and (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
  refine ⟨(F'.scale c, H'), ⟨?_, hle', ?_⟩, ?_⟩
  · exact (F'.scale_mono_right hc'.le).trans (F'.scale_one.trans_le hle)
  · apply rect_of_strict hp hm hl hf hh hc
    intro x y hx hy
    apply lt_of_lt_of_le _ (h (hx.trans_le (hle x)) (hy.trans_le (hle' y)))
    exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left ((mul_lt_of_lt_one_left hx hc').trans_le (hle x)) x.R_pos)
      (mul_le_mul_of_nonneg_left (hle' y) y.R_pos.le)
  · rw [Prod.dist_eq]
    exact max_lt hdist hd'

end OAI.NumberTheory.BSD.RADCOM.Profile
