module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Verify.Stitch
import OAI.Analysis.AsymptoticField.Param
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Film geometry

Periodicity, chart descent, and the geometry of the faces as needed for
gluing, including relative closedness (in the NI sense) by
near-compactness of a fundamental box.
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalLayer

open Set Filter
open Analysis.AsymptoticField
open scoped Topology Matrix

variable [Scale]

open Verify
open scoped FastCol

variable {M : Slab} {s : Spot}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : Spot → E}

namespace Slab

theorem slide {d : Spot} (h₁ : d.1 = 0) (h₂ : d.2 2 = 0)
    (hs : s ∈ M.full) : s + d ∈ M.full :=
  ⟨by simpa [h₁] using hs.1, by simpa [h₂] using hs.2⟩

theorem step [ModelVectorSpace E E₀] (hf : NearlyInternalOn f M.full)
    {d : Spot} (h₁ : d.1 = 0) (h₂ : d.2 2 = 0)
    (hp : ∀ s ∈ M.full, f (s + d) = f s)
    (hs : s ∈ M.full) {k} (hk : k ∈ cInt) :
    f (s + k • d) = f s := by
  have h (t : 𝓡) : s + t • d ∈ M.full := slide (by simp [h₁]) (by simp [h₂]) hs
  have hi : NearlyInternal (fun t : 𝓡 => f (s + t • d)) :=
    hf.comp ((NearlyInternalOn.const s).add
      (NearlyInternalOn.id.smul (NearlyInternalOn.const d))) fun t _ => h t
  have hp' : Function.Periodic (fun t : 𝓡 => f (s + t • d)) 1 := by
    intro t
    change f _ = f _
    rw [add_smul, one_smul, ← add_assoc]
    exact hp _ (h _)
  simpa using periodic_cInt hi hp' hk 0

def chartRead (M : Slab) (f : Spot → E) :=
  f ∘ Function.invFunOn M.place M.full

end Slab

open Slab

theorem along_nhds {F : Spot → AsymptoticVector3} (hf : RegularAt F s) (hd : (jac F s).det ≠ 0) :
    map (along F) (𝓝 s) = 𝓝 (along F s) :=
  (RegularAt.id.fst.prod hf).hasStrictFDerivAt.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (hf.bijective_fderiv_fiber_of_det hd).2)

theorem level_continuous : Continuous (fun z : Spot => z.2 2) :=
  (continuous_apply 2).comp continuous_snd

private theorem level_map (s : Spot) : map (fun z => z.2 2) (𝓝 s) = 𝓝 (s.2 2) :=
  ((isOpenMap_eval 2).comp isOpenMap_snd).map_nhds_eq level_continuous.continuousAt

theorem inside_of_nhds (h : M.film ∈ 𝓝 s) : s ∈ M.inside := by
  have hn : Icc 0 M.top ∈ 𝓝 (s.2 2) := by
    rw [← level_map s, mem_map]
    exact mem_of_superset h fun _ hz => hz.2
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hn
  exact ⟨(mem_of_mem_nhds h).1, hn⟩

namespace Atlas

variable (h : Atlas M)
include h

theorem deck_eq [ModelVectorSpace E E₀] (hf : NearlyInternalOn f M.full) (hp : M.Periodic f)
    {t x y} (hy : (t, y) ∈ M.full) (hd : M.Deck (x - y)) : f (t, x) = f (t, y) := by
  let j := (x 0 - y 0) / M.period
  let k := (x 1 - y 1) / (2 * cpi)
  have he : (t, x) = (t, y) + j • M.dx + k • da := by
    refine Prod.ext (by simp [dx, da]) ?_
    funext i
    fin_cases i <;>
      simp [j, k, dx, da, asymptoticUnitVec, h.period_pos.ne', two_mul_cpi_pos.ne']
    exact sub_eq_zero.mp hd.height
  rw [he, step hf _ _ hp.angle _ (show k ∈ cInt from hd.angle)]
  · exact step hf rfl (by simp [dx, asymptoticUnitVec]) hp.meridian hy hd.meridian
  · rfl
  · simp [da, asymptoticUnitVec]
  · exact slide (by simp [dx]) (by simp [dx, asymptoticUnitVec]) hy

theorem chartRead_eq [ModelVectorSpace E E₀] (hf : RegularOn f M.full) (hp : M.Periodic f)
    (hs : s ∈ M.full) :
    M.chartRead f (M.place s) = f s := by
  unfold chartRead
  rw [Function.comp_apply]
  obtain ⟨hr, he⟩ := Function.invFunOn_pos (s := M.full) (f := M.place) (b := M.place s)
    ⟨s, hs, rfl⟩
  obtain ⟨he₁, he₂⟩ := h.placement hr hs he
  generalize Function.invFunOn M.place M.full (M.place s) = r at *
  rcases s; rcases r; cases he₁
  exact h.deck_eq hf.ni hp hs he₂

theorem reg (hs : s ∈ M.full) : RegularAt M.Y s :=
  h.regular.regAt (h.fullOpen.mem_nhds hs)

theorem placeReg : RegularOn M.place M.full := RegularOn.id.fst.prod h.regular

theorem atPlace (hs : s ∈ M.full) : RegularAt M.place s :=
  RegularAt.id.fst.prod (h.reg hs)

theorem bij (hs : s ∈ M.full) : Function.Bijective (fderiv 𝓡 M.place s) :=
  (h.reg hs).bijective_fderiv_fiber_of_det (h.nonsingular s hs)

theorem image_open {U} (hu : OpenRep U) (hm : U ⊆ M.full) :
    OpenRep (M.place '' U) :=
  OpenRep.image_of_reg hu (h.placeReg.mono hm) (fun _ hz => h.bij (hm hz))

theorem map_place (hs : s ∈ M.full) :
    map M.place (𝓝 s) = 𝓝 (M.place s) :=
  along_nhds (h.reg hs) (h.nonsingular _ hs)

theorem read_reg [ModelVectorSpace E E₀] (hf : RegularOn f M.full) (hp : M.Periodic f)
    {U} (hu : OpenRep U) (hm : U ⊆ M.full) :
    RegularOn (M.chartRead f) (M.place '' U) :=
  (h.placeReg.mono hm).descend
    ((hf.mono hm).congr fun _ hs => h.chartRead_eq hf hp (hm hs))
    hu (fun _ hs => h.bij (hm hs))

theorem read_regularAt [ModelVectorSpace E E₀] (hf : RegularOn f M.full) (hp : M.Periodic f)
    (hs : s ∈ M.full) :
    RegularAt (M.chartRead f) (M.place s) := by
  obtain ⟨_, hr, hsub⟩ := Metric.mem_nhds_iff.mp (h.fullOpen.mem_nhds hs)
  exact (h.read_reg hf hp (.ball _ _) hsub).regAt
    ((h.image_open (.ball _ _) hsub).isOpen.mem_nhds ⟨_, Metric.mem_ball_self hr, rfl⟩)

/-! ### Tangency and density -/

theorem crossed : Crossed (M.place '' M.faces) := by
  refine crossed_along ?_ (fun _ hs => h.reg (h.facesFull hs))
    (fun _ hs => h.bij (h.facesFull hs))
  intro s hs
  refine ⟨asymptoticUnitVec 2, fun v => ?_⟩
  let w := v - v.2 2 • (0, asymptoticUnitVec 2)
  have hw : w.2 2 = 0 := by simp [w, asymptoticUnitVec]
  refine ⟨v.2 2, mem_tangentConeAt_of_add_smul_mem (y := w) tendsto_id ?_⟩
  filter_upwards [(tendsto_line s w).mono_left nhdsWithin_le_nhds
    (h.fullOpen.mem_nhds (h.facesFull hs))] with t ht
  exact ⟨ht.1, by simpa [hw] using hs.2⟩

theorem not_inside (hs : s ∈ M.film) : s ∉ M.inside ↔ s ∈ M.faces := by
  rw [← h.vac_iff (h.filmFull hs), h.seam_iff hs]

theorem inside_frequently (hs : s ∈ M.film) : ∃ᶠ z in 𝓝 s, z ∈ M.inside := by
  have hf : s.2 2 ∈ closure (Ioo 0 M.top) := by rw [closure_Ioo h.top_pos.ne]; exact hs.2
  rw [mem_closure_iff_frequently, ← level_map s, frequently_map] at hf
  exact (hf.and_eventually (h.fullOpen.mem_nhds (h.filmFull hs))).mono fun _ hz =>
    ⟨hz.2.1, hz.1⟩

theorem vac_frequently (hs : s ∈ M.faces) :
    ∃ᶠ z in 𝓝 (M.place s), M.vacuum ∈ 𝓝 z := by
  have hf : s.2 2 ∈ closure (Icc 0 M.top)ᶜ := by
    rw [closure_compl, interior_Icc]
    exact fun e => (h.not_inside (h.facesFilm hs)).mpr hs ⟨hs.1, e⟩
  rw [mem_closure_iff_frequently, ← level_map s, frequently_map] at hf
  rw [← h.map_place (h.facesFull hs), frequently_map]
  refine (hf.and_eventually (h.fullOpen.mem_nhds (h.facesFull hs))).mono fun z hz => ?_
  rw [← h.map_place hz.2, mem_map]
  have hn := level_continuous.continuousAt (x := z)
    (isClosed_Icc.isOpen_compl.mem_nhds hz.1)
  exact mem_of_superset (inter_mem (h.fullOpen.mem_nhds hz.2) hn) fun _ ha =>
    (h.vac_iff ha.1).mpr fun hi => ha.2 (interiorFilm hi).2

end Atlas

/-! ### A compact fundamental box -/

def Slab.box (M : Slab) (D : Set 𝓡) : Set AsymptoticVector3 :=
  {x | x 0 ∈ Icc 0 M.period ∧ x 1 ∈ Icc 0 (2 * cpi) ∧ x 2 ∈ D}

theorem kSet_rect {A B C : Set 𝓡} (ha : KSet A) (hb : KSet B) (hc : KSet C) :
    KSet {x : AsymptoticVector3 | x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ C} := by
  let g (p : 𝓡 × 𝓡 × 𝓡) := ![p.1, p.2.1, p.2.2]
  let S := A ×ˢ B ×ˢ C
  have hs : KSet S := ha.prod (hb.prod hc)
  have hg : NearlyInternalOn g S := by
    apply NearlyInternalOn.pi
    exact cases_fin_three NearlyInternalOn.id.fst
      NearlyInternalOn.id.snd.fst NearlyInternalOn.id.snd.snd
  have he : {x : AsymptoticVector3 | x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ C} = g '' S := by
    apply Subset.antisymm
    · exact fun x hx => ⟨(x 0, x 1, x 2), hx, funext (cases_fin_three rfl rfl rfl)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
  exact he ▸ hs.image hg

theorem Slab.box_kSet (M : Slab) {D} (hk : KSet D) : KSet (M.box D) :=
  kSet_rect kSet_Icc kSet_Icc hk

namespace Atlas

variable (h : Atlas M)
include h

theorem reduce {x : AsymptoticVector3} {D : Set 𝓡} (hx : x 2 ∈ D) :
    ∃ y ∈ M.box D, M.Deck (x - y) := by
  obtain ⟨y, hy, hk⟩ := exists_period_lift h.period_pos (x 0)
  obtain ⟨z, hz, hj⟩ := exists_period_lift two_mul_cpi_pos (x 1)
  exact ⟨![y, z, x 2], ⟨hy, hz, hx⟩, hk, hj, sub_self _⟩

theorem image_slice {t : 𝓡 × 𝓡} (ht : t ∈ M.base) {x : AsymptoticVector3} :
    (t, x) ∈ M.wet ↔
      x ∈ (fun y ↦ M.Y (t, y)) '' M.box (Icc 0 M.top) := by
  rw [mem_wet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hd⟩ := h.reduce hy.2
    exact ⟨z, hz, (h.deck_eq h.regular.ni h.periodic
      (h.filmFull (show (t, z) ∈ M.film from ⟨ht, hz.2.2⟩)) hd).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, ⟨ht, hy.2.2⟩, rfl⟩

theorem slice_kSet {t : 𝓡 × 𝓡} (ht : t ∈ M.base) :
    KSet {x | (t, x) ∈ M.wet} := by
  simp only [h.image_slice ht, ofPred_mem_eq]
  exact (M.box_kSet kSet_Icc).image (h.regular.ni.comp (f := fun x => (t, x))
    ((NearlyInternalOn.const t).prod NearlyInternalOn.id) fun _ hx => h.filmFull ⟨ht, hx.2.2⟩)

end Atlas

/-! ### Splitting -/

namespace Slab

theorem wet_subset : M.wet ⊆ M.world := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨hs.1, trivial⟩

private theorem stripRep (ho : OpenRep M.base) {D} (hd : OpenRep D) :
    OpenRep (M.strip D) :=
  ho.prod (hd.preimage (NearlyInternalOn.id.apply 2))

end Slab

namespace Atlas

variable (h : Atlas M)
include h

theorem levels : ∃ U, OpenRep U ∧ Icc 0 M.top ⊆ U ∧ U ⊆ M.levels := by
  obtain ⟨a, b, ha, hb, hc⟩ := widen_Icc h.levels_open h.top_pos.le h.cover
  exact ⟨_, .Ioo .., fun _ hz => ⟨ha.trans_le hz.1, lt_of_le_of_lt hz.2 hb⟩, hc⟩

variable (ho : OpenRep M.base)
include ho

private theorem cover_left : ∃ U, OpenRep U ∧ U ⊆ M.full ∧ M.film ⊆ U := by
  obtain ⟨_, r, i, j⟩ := h.levels
  exact ⟨_, stripRep ho r, fun _ hs => ⟨hs.1, j hs.2⟩, fun _ hs => ⟨hs.1, i hs.2⟩⟩

theorem past_left [ModelVectorSpace E E₀] (hf : RegularOn f M.full) (hp : M.Periodic f) :
    RegPast (M.chartRead f) M.wet := by
  obtain ⟨_, hu, hm, i⟩ := h.cover_left ho
  exact ⟨_, (h.image_open hu hm).isOpen, image_mono i, h.read_reg hf hp hu hm⟩

theorem outsideRep : OpenRep (M.world \ M.wet) := by
  -- Exclude every point of a fundamental box over the given base point.
  obtain ⟨U, hu, hm, i⟩ := h.cover_left ho
  have he : M.world \ M.wet = M.world ∩
      {s | ∀ x ∈ M.box (Icc 0 M.top), (s.1, x) ∈ U ∧ M.Y (s.1, x) - s.2 ≠ 0} := by
    apply Subset.antisymm
    · exact fun s hs => ⟨hs.1, fun x hx => ⟨i ⟨hs.1.1, hx.2.2⟩, fun e =>
        hs.2 ((h.image_slice hs.1.1).mpr ⟨x, hx, sub_eq_zero.mp e⟩)⟩⟩
    · intro s hs
      refine ⟨hs.1, fun hw => ?_⟩
      obtain ⟨x, hx, e⟩ := (h.image_slice hs.1.1).mp hw
      exact (hs.2 x hx).2 (sub_eq_zero.mpr e)
  rw [he]
  refine (ho.prod .univ).inter (OpenRep.forall_compact (M.box_kSet kSet_Icc) ?_)
  let g (p : Spot × AsymptoticVector3) := (p.1.1, p.2)
  have ig : NearlyInternal g := NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd
  have iy : NearlyInternalOn (M.Y ∘ g) (g ⁻¹' U) :=
    h.regular.ni.comp (ig.mono (subset_univ _)) fun _ hp => hm hp
  exact (hu.preimage ig).inter_preimage (iy.sub NearlyInternalOn.id.fst.snd) (.compl_singleton _)

theorem split : Split M.world M.wet M.vacuum where
  isOpen := h.base_open.prod isOpen_univ
  union := Subset.antisymm (union_subset wet_subset sdiff_subset) fun _ hs =>
    or_iff_not_imp_left.mpr (vacuum_of_outside hs.1)
  left := h.outsideRep ho
  right := by
    have sub : M.place '' M.inside ⊆ M.world :=
      (image_mono interiorFilm).trans wet_subset
    rw [vacuum, sdiff_sdiff_cancel_left sub]
    exact h.image_open (stripRep ho (.Ioo ..)) h.insideFull

end Atlas

end HarmonicTransfer.PhysicalLayer

end

end OAI.MathematicalPhysics.NavierStokes
