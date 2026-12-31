module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Test
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Transporting surface germs

Consider a sequence of developments converging locally smoothly to a
development, in coordinates of a splitting of the limit. We transport
a spacelike surface by coordinates. Locally these slices are spacelike
and the data converge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

open SmoothBranching
open SmoothBranching.Lor

/-- A smooth spacelike surface germ. -/
structure Surface (X : Region) (σ : V 3 → X.M) (x : V 3) : Prop where
  cd : CdAt (flat 3) X.M ∞ σ x
  mem : σ x ∈ X.U
  pos : (X.g.first (flat 3) σ x).PosDef

variable {X Y : Region} {σ τ : V 3 → X.M} {x : V 3}

section Basics
variable [SurfaceAPI]

omit [SurfaceAPI] in
lemma surface_of_MG (hX : X.g.MG X.U σ) (x) : Surface X σ x :=
  ⟨hX.cd _ (mem_univ _), hX.mem x, hX.spacelike x⟩

lemma data_eq {M : Mfd 4} (g : Lor M) {σ τ : V 3 → M} (he : σ =ᶠ[𝓝 x] τ) :
    g.data σ x = g.data τ x :=
  congrArg₂ Prod.mk
    (Lor.first_congr (M := flat 3) (g := g) .rfl he)
    (Lor.dataK_congr (M := flat 3) (g := g) .rfl he)

lemma Surface.congr (h : Surface X σ x) (he : τ =ᶠ[𝓝 x] σ) : Surface X τ x where
  cd := h.cd.congr_of_eventuallyEq he
  mem := he.self_of_nhds.symm ▸ h.mem
  pos := (Lor.first_congr .rfl he : X.g.first (flat 3) τ x = _).symm ▸ h.pos

lemma Surface.map (h : Surface X σ x)
    {f : X.M → Y.M} (hf : X.LocalIso Y ∞ f) :
    Surface Y (f ∘ σ) x where
  cd := (hf.cd.cdAt (hf.isOpen.mem_nhds h.mem)).comp (M := flat 3) x h.cd
  mem := hf.mapsTo h.mem
  pos := (hf.first_comp (h.cd.of_le (by decide)) h.mem).symm ▸ h.pos

lemma Surface.data_map (h : Surface X σ x) (hY : Y.Regular ∞)
    {f : X.M → Y.M} (hf : X.LocalIso Y ∞ f) :
    Y.g.data (f ∘ σ) x = X.g.data σ x :=
  congrArg₂ Prod.mk
    (hf.first_comp (h.cd.of_le (by decide)) h.mem)
    ((hf.of_le (by decide)).dataK_comp (hY.of_le (by decide))
      (h.cd.of_le (by decide)) h.mem h.pos)
end Basics

namespace Placements
open SmoothBranching.Extensions

variable {e : V 4 → X.M} {h : V 4 → Mat 4 4}
  {Z : ℕ → Region} {f : (i : ℕ) → V 4 → (Z i).M}
  {k : ℕ → V 4 → Mat 4 4}
  (hp : Placements X e h Z f k)
include hp

lemma patch_near (x : V 4) :
    ∀ᶠ p in atTop ×ˢ 𝓝 x,
      ∃ U, p.2 ∈ U ∧ Patch (Z p.1) (f p.1) (k p.1) U := by
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  filter_upwards [tendsto_fst.eventually (hp.patch K hK),
    tendsto_snd.eventually (eventually_mem_set.mpr hx)]
  rintro p ⟨U, hKU, hU⟩ hx
  exact ⟨_, hKU hx, hU⟩

lemma symm (x : V 4) : ∀ᶠ p in atTop ×ˢ 𝓝 x, (k p.1 p.2).IsSymm := by
  filter_upwards [hp.patch_near x]
  rintro _ ⟨_, hx, hU⟩
  exact (hU.reg.good _ hx).isSymm

lemma cone (x : V 4) :
    Tendsto (fun p => (ofSlice (k p.1)).cone p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 ((ofSlice h).cone x)) :=
  (hp.tends x).tendsto.cone_ofSlice (hp.base.sliced x) (hp.symm x)

private def coord (g : V 4 → Mat 4 4) (U : Set (V 4)) : Region := ⟨_, ofSlice g, U⟩

variable [SurfaceAPI]

lemma transport (hr : X.Regular ∞) (hz : ∀ᶠ i in atTop, (Z i).Regular ∞)
    {a : V 3 → V 4} (ha : ContDiff ℝ ∞ a)
    (he : ∀ x, Surface X (e ∘ a) x)
    {b : (i : ℕ) → V 3 → (Z i).M}
    (hb : ∀ K, IsCompact K → ∀ᶠ i in atTop, EqOn (f i ∘ a) (b i) K) (x : V 3) :
    (∀ᶠ p in atTop ×ˢ 𝓝 x, Surface (Z p.1) (b p.1) p.2) ∧
      TendsCAt ∞ atTop (fun i => (Z i).g.data (b i)) (X.g.data (e ∘ a)) x := by
  have cd (y) : CdAt (flat 3) (flat 4) ∞ a y := cdAt_flat_iff.mpr ha.contDiffAt
  have hs (y) : Surface (coord h univ) a y :=
    ⟨cd y, trivial,
      (hp.base.iso.first_comp ((cd y).of_le (by decide)) trivial) ▸ (he y).pos⟩
  have tc : TendsCAt ∞ atTop (fun i => (ofSlice (k i)).data a) ((ofSlice h).data a) x :=
    TendsCAt.induced_ofSlice (k := ∞) (hp.tends _) ha.contDiffAt.tendsCAt
      (hp.base.sliced _) (.of_forall fun y => (hp.base.sliced y).isSymm)
      (hp.symm _) (hs x).pos
  have ha' : Tendsto (fun p => (p.1, a p.2)) ((atTop : Filter ℕ) ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (a x)) :=
    tendsto_fst.prodMk (ha.continuous.continuousAt.tendsto.comp tendsto_snd)
  have pos : ∀ᶠ p in atTop ×ˢ 𝓝 x, ((ofSlice (k p.1)).first (flat 3) a p.2).PosDef :=
    tc.tendsto.fst_nhds.eventually_posDef (hs x).pos
      ((ha'.eventually (hp.symm _)).mono fun _ h => h.pull _)
  have ev : ∀ᶠ p in atTop ×ˢ 𝓝 x, Surface (Z p.1) (b p.1) p.2 ∧
      (ofSlice (k p.1)).data a p.2 = (Z p.1).g.data (b p.1) p.2 := by
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    filter_upwards [pos, ha'.eventually (hp.patch_near _),
      tendsto_fst.eventually hz, tendsto_fst.eventually (hb K hK),
      tendsto_snd.eventually (eventually_eventually_nhds.mpr hx)]
    rintro p hp' ⟨U, hu, pp⟩ hr' he' hx'
    have hs' : Surface (coord (k p.1) U) a p.2 := ⟨cd _, hu, hp'⟩
    exact ⟨(hs'.map (Y := Z p.1) pp.iso).congr (he'.eventuallyEq_of_mem hx').symm,
      (hs'.data_map hr' pp.iso).symm.trans (data_eq _ (he'.eventuallyEq_of_mem hx'))⟩
  obtain ⟨ev', ev''⟩ := eventually_and.mp ev
  exact ⟨ev', tc.congr ev'' (.of_forall fun y => ((hs y).data_map hr hp.base.iso).symm)⟩

end Placements

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut
