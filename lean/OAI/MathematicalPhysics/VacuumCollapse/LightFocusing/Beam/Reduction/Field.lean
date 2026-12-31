module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionBundles
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferMask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# The section-to-array map

We call a field regular here when it is smooth and periodic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.Micro

lemma periodic_tube {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : V 3 → E → F} (h : Continuous (Function.uncurry f)) (hz : ∀ x, f x 0 = 0)
    (hp : TPer f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x e, ‖e‖ ≤ δ → ‖f x e‖ ≤ ε := by
  let K := Set.Icc 0 ((0 : V 3) + 1)
  have hg : IsOpen {p : V 3 × E | ‖f p.1 p.2‖ < ε} := isOpen_lt h.norm continuous_const
  have hsub : K ×ˢ {0} ⊆ {p : V 3 × E | ‖f p.1 p.2‖ < ε} := by
    rintro ⟨x, e⟩ ⟨-, he⟩
    change e = 0 at he
    simpa [he, hz]
  obtain ⟨s,t,-,ht,hKs,h0,hst⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hg hsub
  obtain ⟨δ,hδ,hδt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ht.mem_nhds (h0 rfl))
  refine ⟨δ,hδ, fun x e he => ?_⟩
  obtain ⟨k,hk⟩ := exists_grid_Icc 0 x
  rw [← hp x k]
  apply le_of_lt
  exact @hst (x + grid k, e) ⟨hKs hk, hδt (by simpa)⟩

structure SmoothPer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V 3 → E) : Prop where
  cd : ContDiff ℝ ∞ f
  per : TPer f

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : V 3 → E}

namespace SmoothPer

variable (h : SmoothPer f)
include h

lemma diff : Differentiable ℝ f := h.cd.differentiable (by simp)

lemma map {u : V 3 → E → F}
    (hu : ContDiff ℝ ∞ (fun z : V 3 × E => u z.1 z.2)) (hp : TPer u) :
    SmoothPer (fun x => u x (f x)) :=
  ⟨hu.comp (contDiff_id.prodMk h.cd), fun _ _ => by rw [hp, h.per]⟩

lemma comp {u : E → F} (hu : ContDiff ℝ ∞ u) :
    SmoothPer (fun x => u (f x)) :=
  ⟨hu.comp h.cd, fun _ _ => congrArg _ (h.per ..)⟩

lemma prod {g : V 3 → F} (hg : SmoothPer g) : SmoothPer (fun x => (f x, g x)) :=
  ⟨h.cd.prodMk hg.cd, fun _ _ => Prod.ext (h.per ..) (hg.per ..)⟩

lemma smul {g : V 3 → ℝ} (hg : SmoothPer g) :
    SmoothPer (fun x => g x • f x) :=
  ⟨hg.cd.smul h.cd, fun _ _ => by rw [hg.per, h.per]⟩

lemma add {g : V 3 → E} (hg : SmoothPer g) :
    SmoothPer (fun x => f x + g x) :=
  ⟨h.cd.add hg.cd, fun _ _ => by rw [h.per, hg.per]⟩

lemma window (Y : Mfd 3) [Pack Y] : SmoothPer (fun x => joined (pcut Y) x • f x) :=
  h.smul ⟨(pmask_pcut Y).joined_cd, (pmask_pcut Y).joined_per⟩

lemma encoded [Axis E] : SmoothPer (fun x => enc (f x)) := h.comp enc.contDiff

end SmoothPer

section Arrays
variable [Axis E] [Axis F] (Y : Mfd 3) [Pack Y]

/-- The unwindowed array. -/
def parse : (V 3 → E) →ₗ[ℝ] FSeq 3 (Idx E) :=
  (vanalyze.restrictScalars ℝ).comp
    (LinearMap.pi fun x => enc.toLinearMap.comp (LinearMap.proj x))

lemma parse_eq : parse f = vanalyze (fun x => enc (f x)) := rfl

lemma parse_window : parse (fun x => joined (pcut Y) x • f x) = store Y f := by
  simp only [parse_eq, map_smul, store_eq]

lemma mmul_parse {u : E → F} (hu : IsLinearMap ℝ u) (f : V 3 → E) :
    mmulOp (fun _ => mtx u) (parse f) = parse (fun x => u (f x)) := by
  simp only [parse_eq, ← vanalyze_mulVec, mtx_enc hu]

lemma mmul_store {u : E → F} (hu : IsLinearMap ℝ u) (f : V 3 → E) :
    mmulOp (fun _ => mtx u) (store Y f) = store Y (fun x => u (f x)) := by
  simp only [← parse_window, mmul_parse hu, hu.map_smul]

lemma vmul_parse {u : V 3 → E → F} (hu : ∀ x, IsLinearMap ℝ (u x))
    (hc : Continuous (fun x => mtx (u x))) (hf : SmoothPer f) :
    vmulOp (fun x => mtx (u x)) (parse f) = parse (fun x => u x (f x)) := by
  rw [parse_eq, vmulOp_vanalyze (matLp hc _) (memLp_tvol hf.encoded.cd.continuous _)]
  simp only [mtx_enc (hu _), parse_eq]

lemma vmul_store {u : V 3 → E → F} (hu : ∀ x, IsLinearMap ℝ (u x))
    (hc : Continuous (fun x => mtx (u x))) (hf : SmoothPer f) :
    vmulOp (fun x => mtx (u x)) (store Y f) = store Y (fun x => u x (f x)) := by
  rw [← parse_window, vmul_parse hu hc (hf.window Y)]
  simp only [(hu _).map_smul, parse_window]

lemma parse_real : vflipConj (parse f) = parse f := by
  rw [parse_eq, vflipConj_vanalyze]
  exact congrArg _ (funext fun _ => enc_star _)

lemma store_real : vflipConj (store Y f) = store Y f := by
  rw [← parse_window, parse_real]

lemma SmoothPer.parse_rapid (hf : SmoothPer f) : VRapid (parse f) :=
  fits_vanalyze_smooth hf.encoded.per hf.encoded.cd

lemma SmoothPer.store_rapid (hf : SmoothPer f) : VRapid (store Y f) := by
  rw [← parse_window]; exact (hf.window Y).parse_rapid

lemma SmoothPer.vsynth_store (hf : SmoothPer f) :
    vsynth (store Y f) = fun x => joined (pcut Y) x • enc (f x) :=
  vsynth_vanalyze_smooth (hf.encoded.window Y).per (hf.encoded.window Y).cd

end Arrays

/-! ## Coherence -/

variable [Turns E] [Turns F] {Y : Mfd 3} [Pack Y]

structure SectionAt (a : Auxiliary Y) (r : ℝ) (f : V 3 → E) : Prop extends SmoothPer f where
  coh : a.Coh r f

namespace SectionAt

variable {a : Auxiliary Y} {r : ℝ}

lemma zero (a : Auxiliary Y) (r : ℝ) : SectionAt a r (fun _ => (0 : E)) :=
  ⟨⟨contDiff_const, fun _ _ => rfl⟩, fun _ _ _ _ => map_zero _⟩

variable (hf : SectionAt a r f)
include hf

lemma mono {s} (hs : s ≤ r) : SectionAt a s f :=
  ⟨hf.toSmoothPer, fun _ _ _ hx => hf.coh (hx.mono hs)⟩

lemma prod {g : V 3 → F} (hg : SectionAt a r g) :
    SectionAt a r (fun x => (f x, g x)) :=
  ⟨hf.toSmoothPer.prod hg.toSmoothPer, hf.coh.prod hg.coh⟩

lemma add {g : V 3 → E} (hg : SectionAt a r g) :
    SectionAt a r (fun x => f x + g x) :=
  ⟨hf.toSmoothPer.add hg.toSmoothPer, fun _ _ _ hx => by
    rw [map_add, hf.coh hx, hg.coh hx]⟩

variable [Axis E]

lemma eq_of_store_eq {g : V 3 → E} (hg : SectionAt a r g) (hr : 0.5 ≤ r) (hs : r ≤ 1)
    (h : store Y f = store Y g) {i : Disk Y} {x} (hx : x ∈ orbit i r) : f x = g x := by
  obtain ⟨j,-,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((pcut_square (orbit_mono hs hx)).trans_ne one_ne_zero)
  have hj' := mt (fun h => sq_eq_zero_iff.mpr h) hj
  have hy := orbit_mono hr ((pmask_pcut Y).mem hj')
  have ho : Overlap i j r x := ⟨hx, hy⟩
  rw [← hf.coh ho, ← hg.coh ho]
  congr 1
  apply enc_injective
  apply smul_right_injective _ hj'
  rw [← (pmask_pcut Y).joined_eq (by norm_num) (orbit_mono hs hy)]
  have he := congrArg vsynth h
  rw [hf.vsynth_store Y, hg.vsynth_store Y] at he
  exact congrFun he _

lemma eq_zero_of_store_eq_zero (hr : 0.5 ≤ r) (hs : r ≤ 1)
    (h : store Y f = 0) {i : Disk Y} {x} (hx : x ∈ orbit i r) : f x = 0 :=
  hf.eq_of_store_eq (zero a r) hr hs (h.trans (map_zero _).symm) hx

end SectionAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
