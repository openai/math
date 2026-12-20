module

public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C07.Haar.Spec
import OAI.NumberTheory.BSD.C07.Profile.Approx
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.BSD

variable {G : PhaseGroup}

namespace LayerLaw

/-- Averaged section mass. -/
private def avgSection (s : Set (Z G × ℝ)) (x : ℝ × ℝ) : ℝ≥0∞ :=
  G.haar {g | (Z.mk x.1 g, x.2) ∈ s}

private theorem lintegral_mass_tl_eq (L : LayerLaw G) (P : Profile G) :
    ∫⁻ g, ENNReal.ofReal (L.mass (P.tl (Z.mk 0 g))) ∂G.haar =
      ∫⁻ x, avgSection P.subgraph x ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi 0))) := by
  let S : Set (G × Z G × ℝ) :=
    (fun y => ((Z.mk 0 y.1)⁻¹ * y.2.1, y.2.2)) ⁻¹' P.subgraph
  have hs : MeasurableSet S := P.measurableSet_subgraph.preimage (by fun_prop)
  have hm : Measurable (avgSection P.subgraph) :=
    measurable_measure_prodMk_left (P.measurableSet_subgraph.preimage
      (show Measurable (fun y : (ℝ × ℝ) × G => (Z.mk y.1.1 y.2, y.1.2)) by fun_prop))
  simp only [ofReal_mass]
  change ∫⁻ g, L.μ (Prod.mk g ⁻¹' S) ∂G.haar = _
  rw [← Measure.prod_apply hs, Measure.prod_apply_symm hs, ← L.marginal, lintegral_map hm Z.measurable_base]
  refine lintegral_congr fun ⟨z, u⟩ => ?_
  have hp := (measurePreserving_mul_right G.haar z.g).comp (Measure.measurePreserving_inv G.haar)
  have hm' : MeasurableSet {g | (Z.mk z.t g, u) ∈ P.subgraph} :=
    P.measurableSet_subgraph.preimage (by fun_prop)
  refine Eq.trans ?_ (hp.measure_preimage hm'.nullMeasurableSet)
  congr 1
  ext g
  simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
  rw [show (Z.mk 0 g)⁻¹ * z = Z.mk z.t (g⁻¹ * z.g) by ext <;> simp]
  rfl

/-- Haar mass by averaging layer mass over left angle translations. -/
public theorem lintegral_mass_tl (L : LayerLaw G) (P : Profile G) :
    ∫⁻ g, ENNReal.ofReal (L.mass (P.tl (Z.mk 0 g))) ∂G.haar = ENNReal.ofReal P.mass := by
  rw [lintegral_mass_tl_eq, ← lintegral_mass_tl_eq (haar G)]
  simp

public theorem le_mass_of_tl (L : LayerLaw G) {P : Profile G} {w : ℝ}
    (h : ∀ g : G, w ≤ L.mass (P.tl (Z.mk 0 g))) :
    w ≤ P.mass := by
  rw [← ENNReal.ofReal_le_ofReal_iff P.mass_nonneg, ← lintegral_mass_tl L]
  exact (le_of_eq (by simp)).trans (lintegral_mono (f := fun _ => ENNReal.ofReal w)
    fun _ => ENNReal.ofReal_le_ofReal (h _))

/-- Continuous testing forces Haar. The one-sided comparison first
passes to lower semicontinuous profiles using only monotonicity.
Apply at the restriction of each box profile to any open set; conclude
by outer regularity. -/
public theorem eq_haar_of_ge (L : LayerLaw G)
    (h : ∀ P : Profile G, Continuous P → P.mass ≤ L.mass P) :
    L = haar G := by
  have h' (P : Profile G) (hp : P.Lsc) : (haar G).mass P ≤ L.mass P := by
    rw [mass_haar]
    obtain ⟨_, -, hcont, hle, -, ht, -⟩ := hp.exists_exhaustion
    exact le_of_tendsto' ((Profile.continuous_mass.tendsto P).comp ht)
      fun n => (h _ (hcont n)).trans (L.mass_mono (hle n))
  refine (ext_project_box fun B => Measure.eq_of_le_of_measure_univ_eq ?_ ?_).symm
  · refine Measure.le_iff'.mpr fun S => ?_
    rw [S.measure_eq_iInf_isOpen (L.project _)]
    refine le_iInf fun U => le_iInf fun hsub => le_iInf fun hopen =>
      (measure_mono hsub).trans ?_
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
      ← Measure.real_def, ← Measure.real_def,
      ← mass_cut _ _ hopen.measurableSet, ← mass_cut _ _ hopen.measurableSet]
    exact h' _ ((B.profile_lsc G).cut hopen)
  · rw [project_univ, project_univ, ← ofReal_mass, ← ofReal_mass, mass_box, mass_box]

end LayerLaw

namespace Masks.Base
open AC ShaFiniteness Stage Obj HeckeWeil.AR

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
    {V : PlaceEnv A pr} {M : Masks x G}
    [GenericAPI] (h : M.Base V)
include h

private theorem haar_of_vanish (hr : 0 < x.rho)
    (hv : ∀ (a : ℝ) (P : Profile G), 0 < a → Continuous P → a < P.mass → M.tapeKer a P = ⊥) :
    M.law = LayerLaw.haar G := by
  refine M.law.eq_haar_of_ge fun P hP => ?_
  by_contra! hlt
  obtain ⟨a, ha, ha'⟩ := exists_between hlt
  have hc := h.tape.colen_tapeKer_le a P
  rw [hv a P ((M.law.mass_nonneg P).trans_lt ha) hP ha', len_bot, sub_zero,
      h.pre.tape_rank] at hc
  exact (mul_lt_mul_of_pos_left (ha.trans_le (le_max_left ..)) hr).not_ge hc

private theorem colen_mono (P : Profile G) :
    Monotone fun w => (x.tape w).rank - len (M.tapeKer w P) := by
  intro a b hab
  have hh := h.tape.incr_tapeKer_width hab (show 0 ≤ P from P.nonneg)
  rw [h.tape.tapeKer_zero, h.tape.tapeKer_zero] at hh
  exact hh

private theorem len_of_vanish (w : ℝ) (P : Profile G)
    (hup : (x.tape w).rank - len (M.tapeKer w P) ≤ x.rho * P.mass)
    (hv : 0 < x.rho → ∀ a : ℝ, 0 < a → a < P.mass → M.tapeKer a P = ⊥) :
    len (M.tapeKer w P) = x.rho * max (w - P.mass) 0 := by
  have hc : 0 ≤ (x.tape w).rank - len (M.tapeKer w P) :=
    sub_nonneg.mpr (strictMono_len.monotone (le_top (a := M.tapeKer w P)))
  have lower : x.rho * min w P.mass ≤ (x.tape w).rank - len (M.tapeKer w P) := by
    have ht : Tendsto (fun a => x.rho * a) (𝓝[<] (min w P.mass)) (𝓝 _) :=
      tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (min w P.mass))] with a ha
    obtain ⟨haw, ham⟩ := lt_min_iff.mp (Set.mem_Iio.mp ha)
    rcases le_or_gt (x.rho * a) 0 with h0 | h0
    · exact h0.trans hc
    have ha0 := pos_of_mul_pos_right h0 x.rho_nonneg
    have hr := pos_of_mul_pos_left h0 ha0.le
    refine le_trans ?_ (h.colen_mono P haw.le)
    dsimp
    rw [hv hr a ha0 ham, h.pre.tape_rank, len_bot, sub_zero, max_eq_left ha0.le]
  cash only [x.rho_nonneg, P.mass_nonneg, h.pre.tape_rank w, hup, hc, lower,
    HeckeWeil.AR.len_nonneg (M.tapeKer w P)]

/-- Haar law and interpolation, from excess vanishing on continuous profiles. -/
public theorem interpolate
    (hv : 0 < x.rho → ∀ (a : ℝ) (P : Profile G),
      0 < a → Continuous P → a < P.mass → M.tapeKer a P = ⊥) :
    (0 < x.rho → M.law = LayerLaw.haar G) ∧
      ∀ (w : ℝ) (P : Profile G), len (M.tapeKer w P) = x.rho * max (w - P.mass) 0 := by
  have haar hr := h.haar_of_vanish hr (hv hr)
  refine ⟨haar, fun w P => ?_⟩
  have cont : LipschitzWith ⟨x.rho, x.rho_nonneg⟩ (M.tapeKer w) := by
    refine LipschitzWith.of_dist_le_mul fun Q R => (h.tape.dist_tapeKer_le w Q R).trans ?_
    change _ ≤ x.rho * dist Q R
    rcases x.rho_nonneg.eq_or_lt with he | hr
    · rw [← he, zero_mul, zero_mul]
    · rw [haar hr, LayerLaw.mass_haar, LayerLaw.mass_haar, Profile.dist_eq_mass]
  refine congrFun (Continuous.ext_on Profile.dense_continuous
    (continuous_len.comp cont.continuous)
    (show Continuous (fun Q : Profile G => x.rho * max (w - Q.mass) 0) from by fun_prop)
    ?_) P
  intro Q hQ
  refine h.len_of_vanish w Q ?_ (fun hr a ha => hv hr a Q ha hQ)
  refine (h.tape.colen_tapeKer_le w Q).trans ?_
  rcases x.rho_nonneg.eq_or_lt with he | hr
  · rw [← he, zero_mul, zero_mul]
  · rw [haar hr, LayerLaw.mass_haar]

/-- Abstract kernel laws needed in the Haar argument. -/
public theorem kernelLaw (hr : 0 < x.rho) :
    RotLaw.KernelLaw (fun w P => len (M.tapeKer w P)) where
  nonneg _ _ _ := HeckeWeil.AR.len_nonneg _
  antitone w _ _ _ hPQ := strictMono_len.monotone (h.tape.tapeKer_anti w hPQ)
  supermod w _ P Q := by
    rw [h.tape.tapeKer_sup, ← len_val]
    refine add_le_add le_rfl (strictMono_len.monotone ?_)
    exact sup_le (h.tape.tapeKer_anti w inf_le_left) (h.tape.tapeKer_anti w inf_le_right)
  average w _ _ hz := h.tape.le_mass_of_tl hr fun g => (len_eq_zero.mp (hz g))

end Masks.Base
end OAI.NumberTheory.BSD
