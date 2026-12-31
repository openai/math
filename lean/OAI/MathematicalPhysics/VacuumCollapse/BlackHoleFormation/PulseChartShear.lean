module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PulseChartSpec
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsPlots
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Shear coordinates

* `coordinates`: a chart criterion. After any nonlinear flattening, recover
  parameters by linear marker projections, then subtract the marker center.
* `NewsBook.Valid.shear`: a chart on slicing any straight-mode book by y₀ = 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Pulse.Clockwork

open Set Filter SNews
open scoped ContDiff Topology

structure Morph (f : SNews → SNews) (U : Set SNews) : Prop where
  cont : ContinuousOn f U
  plots {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {D : Set X} {n : X → SNews} :
    IsOpen D → PlotOn n D → MapsTo n D U → PlotOn (f ∘ n) D

lemma Morph.id (U : Set SNews) : Morph id U := ⟨continuousOn_id, fun _ h _ => h⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {x : P → SNews} {ℓ : SNews →L[ℝ] P} {a : P}

/-- Quotient dimension from marker projections on a set with interior. -/
lemma codim (hne : (interior K).Nonempty) (h : ∀ z ∈ K, ℓ (x z) = a + z) :
    Nonempty ((SNews ⧸ ℓ.ker) ≃ₗ[ℝ] P) := by
  refine ⟨ℓ.toLinearMap.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_nonempty_interior' _ ?_))⟩
  obtain ⟨z, hz⟩ := hne
  refine ⟨a + z, mem_interior_iff_mem_nhds.mpr ?_⟩
  have tend : Tendsto (fun w => -a + w) (𝓝 (a + z)) (𝓝 z) := by
    simpa using tendsto_const_nhds (x := -a) |>.add (tendsto_id (x := 𝓝 (a + z)))
  filter_upwards [tend (mem_interior_iff_mem_nhds.mp hz)] with w hw
  exact ⟨x _, (h _ hw).trans (add_neg_cancel_left ..)⟩

/-- Recover parameters via a flattening map g and marker ℓ. -/
lemma coordinates {f : SNews × P → SNews} {Y U D : Set SNews} {E : Submodule ℝ SNews}
    {g : SNews → SNews}
    (hU : IsOpen U) (hK : IsOpen K) (hx : PlotOn x univ)
    (proj : ∀ z ∈ K, ℓ (x z) = a + z) (ker : E ≤ ℓ.ker)
    (smooth : NewsMapOn f (U ×ˢ K)) (hg : Morph g univ)
    (hD : IsOpen D)
    (left : ∀ z ∈ K, ∀ h ∈ U ∩ E, f (h, z) ∈ Y ∩ D ∧ g (f (h, z)) = x z + h)
    (right : ∀ v ∈ Y ∩ D, ∀ z ∈ K, ∀ h ∈ U, ℓ h = 0 → g v = x z + h →
      h ∈ E ∧ f (h, z) = v) :
    NewsCoordinates f ((U ∩ E) ×ˢ K) Y := by
  let Z v := -a + ℓ (g v)
  let b v := (g v - x (Z v), Z v)
  have cg := continuousOn_univ.mp hg.cont
  have cz : Continuous Z := continuous_const.add (ℓ.continuous.comp cg)
  have cb : Continuous b :=
    (cg.sub ((continuousOn_univ.mp hx.continuousOn).comp cz)).prodMk cz
  have inv : LeftInvOn b f ((U ∩ E) ×ˢ K) := by
    rintro ⟨h, z⟩ ⟨hh, hz⟩
    dsimp only [b, Z]
    rw [(left _ hz _ hh).2, map_add, proj _ hz, show ℓ h = 0 from ker hh.2,
      add_zero, neg_add_cancel_left, add_sub_cancel_left]
  refine ⟨fun _ h => (left _ h.2 _ h.1).1.1,
    ⟨_, hU.prod hK, prod_mono inter_subset_left Subset.rfl, smooth⟩,
    ⟨b, _, inv, isOpen_univ, mapsTo_univ .., cb.continuousOn, ?_⟩, ?_⟩
  · intro X _ _ _ A n ho hn hm
    have p := hg.plots ho hn hm
    have cd : ContDiffOn ℝ ∞ (Z ∘ n) A := contDiffOn_const.add (p ℓ)
    exact ⟨p.sub (hx.comp cd (mapsTo_univ ..)), cd⟩
  · convert (hD.inter ((hU.prod hK).preimage cb)).preimage continuous_subtype_val using 1
    ext ⟨v, hv⟩
    change v ∈ f '' _ ↔ v ∈ D ∧ b v ∈ U ×ˢ K
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [inv hp]
      exact ⟨(left _ hp.2 _ hp.1).1.2, hp.1.1, hp.2⟩
    · rintro ⟨hd, hu, hk⟩
      have he : ℓ (b v).1 = 0 := by
        change ℓ (g v - x (Z v)) = 0
        rw [map_sub, proj _ hk]
        exact sub_eq_zero.mpr (add_neg_cancel_left ..).symm
      obtain ⟨he', eq⟩ := right v ⟨hv, hd⟩ _ hk _ hu he (add_sub_cancel ..).symm
      exact ⟨b v, ⟨⟨hu, he'⟩, hk⟩, eq⟩

private lemma shear {U : Set SNews} (hU : IsOpen U) (hK : IsOpen K) (hne : K.Nonempty)
    (hx : PlotOn x univ) (proj : ∀ z ∈ K, ℓ (x z) = a + z) :
    ∃ G : Submodule ℝ SNews, IsClosed (G : Set SNews) ∧
      Nonempty ((SNews ⧸ G) ≃ₗ[ℝ] P) ∧
      NewsCoordinates (fun p => x p.2 + p.1) ((U ∩ G) ×ˢ K) univ := by
  refine ⟨ℓ.ker, ℓ.isClosed_ker, codim (by rwa [hK.interior_eq]) proj,
    coordinates hU hK hx proj le_rfl ?_ (Morph.id _) isOpen_univ
      (fun _ _ _ _ => ⟨⟨trivial, trivial⟩, rfl⟩) (fun _ _ _ _ _ _ h h' => ⟨h, h'.symm⟩)⟩
  exact ⟨((continuousOn_univ.mp hx.continuousOn).comp continuous_snd
    |>.add continuous_fst).continuousOn, fun _ hh hz _ =>
      (hx.comp hz (mapsTo_univ ..)).add hh⟩

end Pulse.Clockwork
end

open SmoothBranching SmoothBranching.Extensions
open _root_.Set SNews Pulse
open scoped _root_.ContDiff

/-- Slice coordinates: affine shear charts also using just two y-variables. -/
lemma NewsBook.Valid.shear {C : NewsBook} {q : ℕ} {T : SNews →L[ℝ] V q}
    {l : ℝ} {D : Set (V 3)} {U : Set SNews}
    (h : C.Valid .line T (Ioo l 1 ×ˢ D) U) (hl : l < 1)
    {B : Set (V 2)} (ho : IsOpen B) (hne : B.Nonempty)
    (hm : MapsTo (tx 0) B D) (hu : IsOpen U) :
    ∃ G : Submodule ℝ SNews, IsClosed (G : Set SNews) ∧
      Nonempty ((SNews ⧸ G) ≃ₗ[ℝ] (ℝ × V 2)) ∧
      NewsCoordinates (fun x => C.f x.1 (x.2.1, tx 0 x.2.2))
        ((U ∩ G) ×ˢ (Ioo l 1 ×ˢ B)) univ := by
  let slice (z : ℝ × V 2) : Param := (z.1, tx 0 z.2)
  have cd : ContDiff ℝ ∞ slice := contDiff_fst.prodMk (contDiff_const.tx contDiff_snd)
  let x := (C.f 0) ∘ slice
  have hx : PlotOn x univ :=
    (plotOn (f := C.f 0) h.family isOpen_univ).comp cd.contDiffOn (mapsTo_univ ..)
  obtain ⟨L, a, proj⟩ := (h.line rfl).proj
  let drop := (ContinuousLinearMap.id ℝ ℝ).prodMap (spCLM 2)
  rw [show (fun p : SNews × (ℝ × V 2) => C.f p.1 (slice p.2)) =
    (fun p => x p.2 + p.1) from funext fun p => h.translate rfl p.1 (slice p.2)]
  refine Clockwork.shear hu (isOpen_Ioo.prod ho) ((nonempty_Ioo.mpr hl).prod hne) hx
    (ℓ := drop ∘L L ∘L valL) (a := drop a) fun z hz => ?_
  change drop (L (C.base (slice z))) = _
  rw [proj (slice z) ⟨hz.1, hm hz.2⟩, map_add]
  exact congrArg (drop a + ·) (Prod.ext rfl (sp_tx 0 z.2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
