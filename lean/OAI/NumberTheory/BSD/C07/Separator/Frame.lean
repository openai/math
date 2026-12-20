module

public import OAI.NumberTheory.BSD.C07.Separator.Sector
public import OAI.NumberTheory.BSD.C07.Separator.Spec
public import OAI.NumberTheory.BSD.C07.Separator.Efficient
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Sector frame rigidity

Under a candidate and a coset PNT, define a tape cut for a sector by taking
the largest member of the closure of the ideal of cuts efficient on that
sector. We identify this cut with the profile kernel for any one-box
frame restricted to the sector.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory Topology

namespace OAI.NumberTheory.BSD.Masks

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}
variable (M : Masks x G) (l : Ultrafilter ℝ)
variable {w v : ℝ} {D D' : (x.tape w).Cut} {s : Set G}

def silent (w : ℝ) (s : Set G) : Set (x.tape w).Cut :=
  closure {D | ∀ g ∈ s, M.Efficient l D (Z.mk 0 g)}

def mute (w : ℝ) (s : Set G) : (x.tape w).Cut :=
  ⨆ D ∈ M.silent l w s, D

variable {M l}

theorem silent_sup (h : D ∈ M.silent l w s) (h' : D' ∈ M.silent l w s) :
    D ⊔ D' ∈ M.silent l w s := by
  rw [silent] at *
  exact map_mem_closure₂ (continuous_fst.sup continuous_snd) h h'
    (fun _ ha _ hb g hg => (ha g hg).sup (hb g hg))

theorem le_mute (h : D ∈ M.silent l w s) : D ≤ M.mute l w s :=
  le_iSup₂ (f := fun d (_ : d ∈ M.silent l w s) => d) D h

variable [A.Tensor] {V : PlaceEnv A pr}

structure Bands (M : Masks x G) (R : Rot V G) (l : Ultrafilter ℝ) (H : ClosedSubgroup G) :
    Prop extends M.Candidate R where
  late : (l : Filter ℝ) ≤ atTop
  pnt : R.law.CosetPNT l H

namespace Bands

variable {R : Rot V G} {H : ClosedSubgroup G}
variable (h : M.Bands R l H) [GenericAPI]
include h

private theorem efficient_map (p : pr) (hle : w ≤ v) {z : Z G}
    (hd : M.Efficient l D z) :
    M.Efficient l ((x.trad p hle).fiber.map D) z := by
  unfold Efficient EfficientOn
  simp_rw [Hom.gap_map, h.tape.comap_trad]
  exact hd

theorem silent_map (p : pr) (hle : w ≤ v) (hd : D ∈ M.silent l w s) :
    (x.trad p hle).fiber.map D ∈ M.silent l v s := by
  unfold silent at hd ⊢
  refine Set.MapsTo.closure ?_ (x.trad p hle).fiber.continuous_map hd
  exact fun _ hd' g hg => h.efficient_map p hle (hd' g hg)

variable [SlotAPI]

private theorem silent_inf (hw : 0 < w)
    (hd : D ∈ M.silent l w s) (hd' : D' ∈ M.silent l w sᶜ) :
    D ⊓ D' = ⊥ := by
  change D ⊓ D' ∈ ({⊥} : Set (x.tape w).Cut)
  rw [← closure_singleton]
  apply map_mem_closure₂ (continuous_fst.inf continuous_snd) hd hd'
  intro D₁ h₁ D₂ h₂
  change D₁ ⊓ D₂ = ⊥
  apply eq_bot_of_efficient h.toBase h.late hw
  intro g
  by_cases hg : g ∈ s
  · exact (h₁ g hg).mono inf_le_left
  · exact (h₂ g hg).mono inf_le_right

private theorem mute_eq (hw : 0 < w)
    (hd : D ∈ M.silent l w s) (hd' : D' ∈ M.silent l w sᶜ)
    (hsup : D ⊔ D' = ⊤) :
    M.mute l w s = D := by
  refine le_antisymm (iSup₂_le fun Y hY => ?_) (le_mute hd)
  have e := h.silent_inf hw (silent_sup hd hY) hd'
  apply le_trans (le_sup_right (a := D))
  have m := sup_inf_assoc_of_le D' (show D ≤ D ⊔ Y from le_sup_left)
  rw [hsup, top_inf_eq, inf_comm, e, sup_bot_eq] at m
  exact m.le

variable {B : Box}

/-! ### One-box frames -/

omit [SlotAPI] in
theorem tapeKer_wedge (hs : Sector H s) (B : Box) (w : ℝ) :
    M.tapeKer w (wedge B s) =
      (x.eval B w).fiber.comap (M.mask B w (Z.g ⁻¹' s)) := by
  rw [h.tape.tapeKer_one_box w (wedge_le B s), wedge, h.slot.slotKer_mask B w hs.pre]

private theorem wedge_compl (hs : Sector H s) (hB : B.m = w) :
    IsCompl (M.tapeKer w (wedge B sᶜ)) (M.tapeKer w (wedge B s)) := by
  rw [h.tapeKer_wedge hs.compl, h.tapeKer_wedge hs, Set.preimage_compl,
    mask, (M.label B w).cell_compl hs.pre]
  have hf := h.pre.eval_fiber_injective hB.ge
  have hg := h.pre.eval_fiber_surjective hB.le
  have hp : ((M.label B w).cell (Z.g ⁻¹' s)).Preserves (x.eval B w).fiber.range := by
    rw [Hom.range_eq_top.mpr hg]
    exact Cell.preserves_top _
  exact hp.isCompl_comap hf

private theorem trad_injective (p : pr) (hvw : v ≤ w) (hB : B.m = w) :
    Function.Injective (x.trad p hvw).fiber := by
  have e := h.tape.comap_trad p hvw (B.profile G)
  rw [h.tape.tapeKer_box, h.tape.tapeKer_box,
    Hom.ker_eq_bot.mpr (h.pre.eval_fiber_injective hB.ge),
    Hom.ker_eq_bot.mpr (h.pre.eval_fiber_injective (hvw.trans hB.ge)),
    Hom.comap_bot] at e
  exact Hom.ker_eq_bot.mp e

omit h [GenericAPI] [SlotAPI] in
/-- Measure of phases in a box (scaled by the system multiplier). -/
def phaseMeasure (M : Masks x G) (B : Box) : Measure G :=
  ENNReal.ofReal x.rho • (M.law.project (B.profile G)).map Z.g

omit h [GenericAPI] [SlotAPI] [A.Tensor] in
instance phaseMeasure_finite (M : Masks x G) (B : Box) :
    IsFiniteMeasure (phaseMeasure M B) := by
  constructor
  rw [phaseMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)

omit h [GenericAPI] [SlotAPI] [A.Tensor] in
private theorem phaseMeasure_wedge (M : Masks x G) (hs : Sector H s) (B : Box) :
    (phaseMeasure M B).real s = x.rho * M.law.mass (wedge B s) := by
  rw [phaseMeasure, Measure.real, Measure.smul_apply,
    Measure.map_apply Z.continuous_g.measurable hs.meas,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal x.rho_nonneg,
    wedge, M.law.mass_cut _ hs.pre, Measure.real]

omit [SlotAPI] in
private theorem len_wedge (hs : Sector H s) (hB : B.m = w) :
    len (M.tapeKer w (wedge B s)) = x.rho * w - (phaseMeasure M B).real s := by
  have hw : 0 ≤ w := hB ▸ B.m_pos.le
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, phaseMeasure_wedge M hs B,
    ← h.tape.colen_tapeKer hB.le (wedge_le B s), h.pre.tape_rank, max_eq_left hw]

variable [A.Ambient] [PropagationAPI]

omit [SlotAPI] in
private theorem efficient_wedge (hs : Sector H s) (op : IsOpen s)
    (hw : 0 < w) (hlt : w < B.m) (g : G) (hg : g ∈ s) :
    M.Efficient l (M.tapeKer w (wedge B s)) (Z.mk 0 g) := by
  obtain ⟨P, hc, hi, hP, hn⟩ := hs.taper op hlt hg
  have he : Z.mk 0 g ∈ R.law.excess l w P := by
    obtain ⟨a,hwa,ha⟩ := exists_between hn
    refine ⟨a-w, sub_pos.mpr hwa, ?_⟩
    filter_upwards [(h.pnt P hc hi g).eventually (lt_mem_nhds ha)] with t ht
    have e : Z.e t * Z.mk 0 g = Z.mk t g := by ext <;> simp
    rwa [e, add_sub_cancel]
  exact ((efficient_tapeKer_iff h.toBase _ _).mpr
    (h.propagation.loss l h.late w hw P hc _ he)).mono (h.tape.tapeKer_anti w hP)

/-- At frame mass, pass in rank distance from slightly smaller widths
and slightly larger sectors. -/
private theorem silent_wedge (hs : Sector H s) (hB : B.m = w) :
    M.tapeKer w (wedge B s) ∈ M.silent l w s := by
  have hw : 0 < w := hB ▸ B.m_pos
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t,ht,op,sub,hμ⟩ := hs.outer (phaseMeasure M B) (half_pos hε)
  obtain ⟨v,hv,hvw,hv'⟩ : ∃ v, 0 < v ∧ v < w ∧ x.rho*w - x.rho*v < ε/2 := by
    apply Eventually.exists (f := 𝓝[<] w)
    have htend : Tendsto (fun v => x.rho*w - x.rho*v) (𝓝[<] w) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 w)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio w))).const_mul x.rho).const_sub (x.rho*w)
    filter_upwards [Ioo_mem_nhdsLT hw, htend.eventually (gt_mem_nhds (half_pos hε))]
      with v hv he using ⟨hv.1,hv.2,he⟩
  obtain ⟨p⟩ := V.exists_prime
  let D := (x.trad p hvw.le).fiber.map (M.tapeKer v (wedge B t))
  refine ⟨D, fun g hg => h.efficient_map p hvw.le
    (h.efficient_wedge ht op hv (hB.symm ▸ hvw) g (sub hg)), ?_⟩
  have le : D ≤ M.tapeKer w (wedge B s) := by
    unfold D
    rw [Hom.gc, h.tape.comap_trad]
    exact h.tape.tapeKer_anti _ (hs.wedge_mono ht sub le_rfl)
  rw [dist_comm, dist_rank_of_le le, h.len_wedge hs hB]
  unfold D
  rw [Hom.len_map_of_injective (h.trad_injective p hvw.le hB)]
  have e := h.tape.colen_tapeKer_le v (wedge B t)
  rw [h.pre.tape_rank, max_eq_left hv.le, ← phaseMeasure_wedge M ht B] at e
  cash only [e, hμ, hv']

/-- Frame independence and identification. -/
theorem mute_frame (hs : Sector H s) (hB : B.m = w) :
    M.mute l w s = M.tapeKer w (wedge B s) :=
  h.mute_eq (hB ▸ B.m_pos) (h.silent_wedge hs hB)
    (h.silent_wedge hs.compl hB) (h.wedge_compl hs hB).symm.sup_eq_top

theorem len_mute (hs : Sector H s) (hB : B.m = w) :
    len (M.mute l w s) = x.rho * w - (phaseMeasure M B).real s := by
  rw [h.mute_frame hs hB, h.len_wedge hs hB]

omit h [GenericAPI] [SlotAPI] [PropagationAPI] in
theorem frame (hw : 0 < w) (I : Band) : ∃ B : Box, B.m = w ∧ B.band = I :=
  ⟨⟨I,w/I.ell,div_pos hw I.ell_pos⟩, div_mul_cancel₀ _ I.ell_pos.ne', rfl⟩

omit [GenericAPI] [SlotAPI] [A.Ambient] [PropagationAPI] in
theorem trivial (hw : w ≤ 0) (D : (x.tape w).Cut) : D = ⊥ := by
  refine HeckeWeil.AR.len_eq_zero.mp (le_antisymm ?_ (len_nonneg _))
  apply (len_mono le_top).trans
  change (x.tape w).rank ≤ _
  rw [h.pre.tape_rank, max_eq_right hw, mul_zero]

theorem mute_compl (hs : Sector H s) (w : ℝ) :
    IsCompl (M.mute l w sᶜ) (M.mute l w s) := by
  rcases lt_or_ge 0 w with hw|hw
  · obtain ⟨B,hB,_⟩ := frame hw default
    rw [h.mute_frame hs.compl hB, h.mute_frame hs hB]
    exact h.wedge_compl hs hB
  · exact IsCompl.of_eq (h.trivial hw _) ((h.trivial hw _).trans (h.trivial hw _).symm)

theorem map_trad_mute (hs : Sector H s) (p : pr) (hle : w ≤ v) :
    (x.trad p hle).fiber.map (M.mute l w s) ≤ M.mute l v s := by
  rcases lt_or_ge 0 w with hw|hw
  · obtain ⟨B,hB,_⟩ := frame hw default
    rw [h.mute_frame hs hB]
    exact le_mute (h.silent_map p hle (h.silent_wedge hs hB))
  · rw [h.trivial hw (M.mute ..), Hom.map_bot]
    exact bot_le

theorem mute_le (hs : Sector H s) (B : Box) (w : ℝ) :
    M.mute l w s ≤ M.tapeKer w (wedge B s) := by
  rcases le_total B.m w with hw|hw
  · obtain ⟨C,hC,e⟩ := frame (B.m_pos.trans_le hw) B.band
    have hh : B.h ≤ C.h := by
      apply le_of_mul_le_mul_right _ B.band.ell_pos
      simpa only [Box.m, e] using hw.trans_eq hC.symm
    rw [h.mute_frame hs hC]
    exact h.tape.tapeKer_anti _ (hs.wedge_mono hs le_rfl ⟨e.ge, hh⟩)
  · obtain ⟨p⟩ := V.exists_prime
    rw [← h.tape.comap_trad p hw, ← Hom.gc, ← h.mute_frame hs (B := B) rfl]
    exact h.map_trad_mute hs p hw

theorem map_eval_mute (hs : Sector H s) (B : Box) (w : ℝ) :
    (x.eval B w).fiber.map (M.mute l w s) ≤ M.mask B w (Z.g ⁻¹' s) := by
  rw [Hom.gc, ← h.tapeKer_wedge hs]
  exact h.mute_le hs B w

end Bands
end OAI.NumberTheory.BSD.Masks
