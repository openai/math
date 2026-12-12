import OAI.Geometry.Skein.CollaredCut.CollarLabels
import OAI.Geometry.Skein.FramedFamily.GenericPerturbations
import OAI.Geometry.Skein.SeamGrammar.CollarProfiles

/-!
Restriction to the pieces of a cut recovers a field and its phase from compatible local data. The
description respects families and the operation of gluing.
-/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Skein TangleCategory EnhancedSewing PhasedTangle FramedFamily
open Set Filter Function _root_.Topology

variable {h : PhaseMode} {k m n : ℕ}

namespace UniformEnds

variable {M : Manifold.Collars.CollaredPiece 2} {K : Type} {b : K → Background h M}
  {a s : K → Field (Inner M)}

lemma act {c : Background h M} (x : DecoratedTangle c) (J : Type := Unit) :
    UniformEnds (fun _ : J => c) (fun _ => x.field) :=
  ⟨x.trivialAtInfinity.mono fun _ e _ => e, x.collar.mono fun _ e _ => e⟩

lemma family {P : OpenManifold k} {U : Set P.X}
    {b : P.X → Background h M} {x : ∀ p, DecoratedTangle (b p)}
      (hx : DecoratedTangleFamilyOn P U x) :
    UniformEnds (fun p : U => b p) (fun p => (x p).field) :=
  ⟨hx.trivialAtInfinity.mono fun _ e p => e p p.prop, hx.collar.mono fun _ e p => e p p.prop⟩

lemma agree (ha : UniformEnds b a) (hs : UniformEnds b s) :
    ∀ᶠ x in cocompact M.inside.X, ∀ j, a j x = s j x :=
  off_compact M
    ((ha.small.and hs.small).mono fun _ h j => (h.1 j).trans (h.2 j).symm)
    ((ha.collar.and hs.collar).mono fun _ h j =>
      (gaugePull_cancel (strip_here M _).bij.2).mp ((h.1 j).trans (h.2 j).symm))

lemma mono (hs : UniformEnds b s)
    (e : ∀ᶠ x in cocompact M.inside.X, ∀ j, a j x = s j x) :
    UniformEnds b a :=
  ⟨((e.filter_mono (atInfinity_le M)).and hs.small).mono fun _ h j =>
     (h.1 j).trans (h.2 j),
   (((nearBoundary_tends M).eventually e).and hs.collar).mono fun _ h j =>
     (gaugePull_mono (h.1 j)).trans (h.2 j)⟩

def make (ha : UniformEnds b a) (j)
    (g : CompatibleField h (Inner M) (b j).phases (a j)) : DecoratedTangle (b j) :=
  realize g (ha.small.mono fun _ e => e j) (ha.collar.mono fun _ e => e j)

end UniformEnds

namespace CutCollar

variable (G : CutCollar h)

abbrev inner := Inner G.z.piece

abbrev collarDomain := G.Y.prod openBand

lemma continuous_band : Continuous G.band :=
  continuous_iff_continuousAt.mpr fun x => (G.localDiffeoAt x).continuous

lemma band_emb : IsOpenEmbedding G.band := by
  refine .of_continuous_injective_isOpenMap (continuous_band G) G.inj ?_
  intro s hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [← (G.localDiffeoAt x).map]
  exact image_mem_map (hs.mem_nhds hx)

instance : SecondCountableTopology G.Y.X :=
  (G.band_emb.isEmbedding.comp (isEmbedding_prodMkLeft (0 : Band))).secondCountableTopology

lemma band_compact {K : Set G.z.piece.inside.X} (hk : IsCompact K) (u v : Band) :
    IsCompact (G.band ⁻¹' K ∩ Prod.snd ⁻¹' Icc u v) := by
  rw [G.band_emb.isEmbedding.isCompact_iff, image_preimage_inter]
  exact hk.inter_right (G.proper u v)

lemma tail {J : Type} {a : J → Field G.inner}
    (ha : UniformEnds (fun _ => G.Signature) a) (u v : Band) :
    ∀ᶠ y in cocompact G.Y.X, ∀ t ∈ Icc u v, ∀ j, a j (G.band (y, t)) = 0 := by
  obtain ⟨s, hs, e⟩ := G.exists_zeroOnCollar
  obtain ⟨_, hk, h⟩ := mem_cocompact.mp (ha.agree (hs.pre fun _ => ()))
  refine mem_of_superset (((G.band_compact hk u v).image continuous_fst).compl_mem_cocompact) ?_
  intro y hy t ht j
  exact (h (fun hk => hy ⟨(y, t), ⟨hk, ht⟩, rfl⟩) j).trans (e (y, t))

lemma sliceMap_smooth (t : Band) (y) :
    SmoothAt G.Y G.inner (fun y => G.band (y, t)) y :=
  (G.localDiffeoAt _).smoothAt.comp (smoothAt_id.pair (smoothAt_const _))

lemma bandIcc (a b : Band) : IsCompact (Icc a b) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff,
    show Subtype.val '' Icc a b = Icc a.val b.val from Set.ext fun t =>
      ⟨by rintro ⟨x,h,rfl⟩; exact h,
       fun h => ⟨⟨t, a.2.1.trans_le h.1, h.2.trans_lt b.2.2⟩, h, rfl⟩⟩]
  exact isCompact_Icc

abbrev sliceMap (t : Band) : G.Y.X → G.z.piece.inside.X :=
  fun y => G.band (y, t)

/-- Restrict to a level (pullback). -/
def slice (t : Band) (a : Field G.inner) : Field G.Y :=
  gaugePull G.Y (G.sliceMap t) 1 a

def TransverseAt (a : Field G.inner) (t : Band) (y : G.Y.X) :=
  G.sliceMap t y ∈ TangleCategory.support a.frame → Surjective ((G.slice t a y).frame)

/-- Through-level transverse to the wire. -/
def TransverseToSlice (a : Field G.inner) (t : Band) :=
  ∀ y, G.TransverseAt a t y

lemma slice_tail {J : Type} {a : J → Field G.inner}
    (ha : UniformEnds (fun _ => G.Signature) a) (t : Band) :
    ∀ᶠ y in cocompact G.Y.X, ∀ j, G.slice t (a j) y = 0 :=
  (G.tail ha t t).mono fun _ h j =>
    (gaugePull_mono (c := 0) (h t ⟨le_rfl, le_rfl⟩ j)).trans (congrFun (gaugePull_zero _) _)

lemma exists_pointLabel (x : DecoratedTangle G.Signature) (t : Band)
    (hx : G.TransverseToSlice x.field t) :
    ∃ p : PhasedPoints h G.Y, (boundaryOfBeads p).field = G.slice t x.field := by
  have glow : CompatibleField h G.Y 1 (G.slice t x.field) := fun y =>
    (x.compatible _).pull (G.sliceMap_smooth t y) (.of_forall fun _ => trivial)
      GaugeAt.refl (hx y)
  obtain ⟨_, hk, e⟩ := mem_cocompact.mp (G.slice_tail (UniformEnds.act x) t)
  obtain ⟨p, hp⟩ := mk_spot (fun y => (glow y).regularFrame)
    (hk.of_isClosed_subset (closed_of_regularFrameAt (fun y => (glow y).regularFrame))
      (fun _ hw => by_contradiction fun h => hw (congrArg Fiber.frame (e h ()))))
  refine ⟨⟨p, (G.slice t x.field).phase, ?_, ?_, Classical.propDecidable _⟩, Field.ext hp rfl⟩
  · rw [hp]
    exact (compatibleField_one_iff (fun y => (glow y).regularFrame)).mp glow
  · exact hk.of_isClosed_subset isClosed_closure (closure_minimal
      (fun _ hw => by_contradiction fun h => hw (congrArg Fiber.phase (e h ()))) hk.isClosed)

lemma field_ext {Y : OpenManifold 2} [T2Space Y.X] {p q : PhasedPoints h Y}
    (e : (boundaryOfBeads p).field = (boundaryOfBeads q).field) : p = q :=
  PhasedPoints.ext (spot_ext (congrArg Field.frame e)) (congrArg Field.phase e)

abbrev Spans (x : DecoratedTangle G.Signature) (t : Band) (p : PhasedPoints h G.Y) :=
  G.ConstantNear (fun _ : Unit => x.field) t (fun _ => p)

variable {G}

lemma pullField_comp {A : OpenManifold k} {B : OpenManifold m} {C : OpenManifold n}
    {x : A.X} {f : A.X → B.X} {g : B.X → C.X}
    (hf : SmoothAt A B f x) (hg : SmoothAt B C g (f x)) (a : Field C) :
    gaugePull A f 1 (gaugePull B g 1 a) x = gaugePull A (g ∘ f) 1 a x := by
  rw [gaugePull_comp hf hg]
  change gaugePull _ _ (1 * 1) _ _ = _
  rw [mul_one]

namespace ConstantNear

variable {K : Type} {a : K → Field G.inner} {t : Band}
    {p q : K → PhasedPoints h G.Y}

lemma slice (h : G.ConstantNear a t p) (j : K) :
    G.slice t (a j) = (boundaryOfBeads (p j)).field := by
  funext y
  have hs : SmoothAt G.Y G.collarDomain (fun y => (y, t)) y :=
    smoothAt_id.pair (smoothAt_const _)
  calc
    _ = _ := (pullField_comp hs (G.localDiffeoAt _).smoothAt (a j)).symm
    _ = _ := gaugePull_mono (h.self_of_nhds j y)
    _ = _ := pullField_comp hs smoothAt_fst (boundaryOfBeads (p j)).field
    _ = _ := congrFun (gaugePull_id _) _

lemma uniq (h : G.ConstantNear a t p) (h' : G.ConstantNear a t q) : p = q :=
  funext fun j => field_ext ((h.slice j).symm.trans (h'.slice j))

lemma transverseToSlice (h : G.ConstantNear a t p) (j : K) :
    G.TransverseToSlice (a j) t := by
  intro y hy
  rw [h.slice j]
  apply ((boundaryOfBeads (p j)).compatible y).regularFrame.surjective
  intro he
  refine (G.localDiffeoAt (y, t)).supp_iff.mpr hy ?_
  exact (congrArg Fiber.frame (h.self_of_nhds j y)).trans
    (pullFrame_mono (A := G.collarDomain) (b := (boundaryOfBeads (p j)).field.frame)
      (f := Prod.fst) (x := (y, t)) (b' := 0) he)

lemma pre {J : Type} (h : G.ConstantNear a t p) (f : J → K) :
    G.ConstantNear (a ∘ f) t (p ∘ f) :=
  h.mono fun _ h j => h (f j)

end ConstantNear

variable (G)

/-- Dot variations are free in families that slice transverse wires. -/
lemma sliceMapsFamily {P : OpenManifold k} {s : Set P.X} {x : P.X → DecoratedTangle G.Signature}
    (hx : DecoratedTangleFamilyOn P s x) (t : Band)
    (tr : ∀ j ∈ s, G.TransverseToSlice (x j).field t)
    (p : P.X → PhasedPoints h G.Y)
    (e : ∀ j ∈ s, (boundaryOfBeads (p j)).field = G.slice t (x j).field) :
    BoundaryFamilyOn P s (fun j => boundaryOfBeads (p j)) := by
  refine ⟨RegularBackground.one, ?_, ?_⟩
  · intro y hy
    let F : P.X × G.Y.X → G.z.piece.inside.X := G.sliceMap t ∘ Prod.snd
    have hs : SmoothAt (P.prod G.Y) G.inner F y := (G.sliceMap_smooth t _).comp smoothAt_snd
    refine ((hx.compatible («over» F y) hy).pull (L := 1) (area hy) hs.smoothGermWithin
      self_mem_nhdsWithin GaugeAt.refl (tr _ hy _)).congr
        (area hy) (.refl ..) ?_
    exact eventually_nhdsWithin_iff.mpr (.of_forall fun z hz => congrFun (e _ hz).symm _)
  · exact (G.slice_tail (UniformEnds.family hx) t).mono fun _ h j hj =>
      ⟨rfl, (congrFun (e j hj) _).trans (h ⟨j, hj⟩)⟩

section

lemma transverse_near {P : OpenManifold k} {A : OpenManifold m} {B : OpenManifold n}
    {s : Set P.X} {w : P.X → Frame B}
    {F : P.X × A.X → B.X} {z : P.X × A.X}
    (hz : z.1 ∈ s) (hf : SmoothAt (P.prod A) B F z)
    (hw : RegularFamilyAt P B s w («over» F z))
    (tr : F z ∈ TangleCategory.support (w z.1) → Surjective (pullFamily A B F w z.1 z.2)) :
    ∀ᶠ y in 𝓝 z, y.1 ∈ s → F y ∈ TangleCategory.support (w y.1) →
      Surjective (pullFamily A B F w y.1 y.2) := by
  obtain ⟨g, hg⟩ := hw
  filter_upwards [hf.graph.continuous.eventually hg.near, (hg.pull hz hf tr).near]
  intro y a b hy h
  exact (b.jet hy ((b.test hy).mp ((a.test hy).mpr h))).1

variable {P : OpenManifold k} {s : Set P.X} {x : P.X → DecoratedTangle G.Signature}

lemma transverseAt_near (hx : DecoratedTangleFamilyOn P s x)
    (z : (P.X × Band) × G.Y.X) (hz : z.1.1 ∈ s)
    (tr : G.TransverseAt (x z.1.1).field z.1.2 z.2) :
    ∀ᶠ w in 𝓝 z, w.1.1 ∈ s → G.TransverseAt (x w.1.1).field w.1.2 w.2 := by
  let Q := P.prod openBand
  let U : Set Q.X := Prod.fst ⁻¹' s
  let F : Q.X × G.Y.X → G.inner.X := fun w => G.band (w.2, w.1.2)
  have hf : SmoothAt (Q.prod G.Y) G.inner F z :=
    (G.localDiffeoAt _).smoothAt.comp (smoothAt_snd.pair smoothAt_fst.snd)
  have q : SmoothChangeOn Q P U s Prod.fst :=
    ⟨mapsTo_preimage _ _, fun _ _ => smoothAt_fst.smoothGermWithin⟩
  exact transverse_near hz hf ((hx.reparam q).compatible («over» F z) hz).regularFrame tr

lemma transverseToSlice_family (hx : DecoratedTangleFamilyOn P s x) (z : P.X × Band) (hz : z.1 ∈ s)
    (tr : G.TransverseToSlice (x z.1).field z.2) :
    ∀ᶠ w in 𝓝 z, w.1 ∈ s → G.TransverseToSlice (x w.1).field w.2 := by
  obtain ⟨u, hu⟩ := exists_lt z.2
  obtain ⟨v, hv⟩ := exists_gt z.2
  obtain ⟨K, hk, e⟩ := mem_cocompact.mp (G.tail (UniformEnds.family hx) u v)
  have core : ∀ᶠ w in 𝓝 z, ∀ y ∈ K, w.1 ∈ s → G.TransverseAt (x w.1).field w.2 y :=
    hk.eventually_forall_of_forall_eventually (fun y _ => G.transverseAt_near hx (z, y) hz (tr y))
  filter_upwards [core,
    continuous_snd.continuousAt.eventually (Icc_mem_nhds hu hv)] with w a b hw y
  by_cases hy : y ∈ K
  · exact a y hy hw
  · exact fun h => (h (congrArg Fiber.frame (e hy _ b ⟨_, hw⟩))).elim

end

lemma usual_back {A : OpenManifold m} {B : OpenManifold n} [SecondCountableTopology A.X]
    (F : ℝ × A.X → B.X) {w : Frame B}
    (h : ∀ z, RegularFrameAt B w z) :
    ∀ᶠ r in haarAE ℝ, ∀ y, LocalDiffeoAt (R.prod A) B F (r, y) →
      F (r, y) ∈ TangleCategory.support w → Surjective (pullFrame A (fun x => F (r, x)) w y) := by
  apply haarAE_patch (E := ℝ)
  intro r y no
  push Not at no
  obtain ⟨hf, -⟩ := no
  obtain ⟨g, s, e⟩ := h (F (r, y))
  refine ⟨_, hf.continuous.eventually (s.near.and e), (haarAE_slice (E := ℝ) R.atlas.dim A
        (TangleCategory.Euclidean 2) (g ∘ F) 0).mono ?_⟩
  intro q hq z hzs hz hs
  obtain ⟨sw, dj⟩ := hzs.2.2 hs
  have hfg : SmoothAt (R.prod A) (TangleCategory.Euclidean 2) (g ∘ F) (q, z) :=
    hzs.1.comp hz.smoothAt
  have sur : Surjective (derivAt (R.prod A) (TangleCategory.Euclidean 2) (g ∘ F) (q, z)) := by
    rw [hzs.1.d_comp hz.smoothAt, dj]
    exact sw.comp hz.bij.2
  have hder := hq z (hzs.2.1.mpr hs) hfg sur
  change Surjective (derivAt A (TangleCategory.Euclidean 2) (g ∘ (fun x => F (q, x))) z) at hder
  rw [hzs.1.d_comp hz.smoothAt.slice, dj] at hder
  exact hder

lemma here_band (x : Band) : LocalDiffeoAt openBand R Subtype.val x :=
  localDiffeoAt_val (A := R) ⟨Band, isOpen_Ioo (a := (-1 : ℝ)) (b := 1)⟩ x

private lemma here_swap {A : OpenManifold m} {B : OpenManifold n}
    (z : A.X × B.X) :
    LocalDiffeoAt (A.prod B) (B.prod A) Prod.swap z := by
  apply (smoothAt_snd.pair smoothAt_fst).localDiffeoAt_inj _ (add_comm _ _)
  erw [smoothAt_snd.d_pair smoothAt_fst, d_snd, d_fst]
  exact Prod.swap_injective

/-- Density of transverse levels (Sard). -/
lemma transverseToSlice_often (x : DecoratedTangle G.Signature) (t : Band) :
    ∃ᶠ r in 𝓝 t, G.TransverseToSlice x.field r := by
  let ht := here_band t
  let F : ℝ × G.Y.X → G.inner.X := G.band ∘ Prod.swap ∘ Prod.map ht.inv id
  have good :=
    haarAE_frequently (E := ℝ) (usual_back F (fun z => (x.compatible z).regularFrame)) t.val
  intro no
  obtain ⟨r, h, hc, hn⟩ := (good.and_eventually
    (ht.localDiffeoAt_inv.near.and (ht.tendsto_inv.eventually no))).exists
  apply hn
  intro y
  exact h y ((G.localDiffeoAt _).comp ((here_swap _).comp (hc.prod localDiffeoAt_id)))

end CutCollar

end

end OAI.Geometry.Skein.CollaredCut

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing PhasedTangle FramedFamily
open Set Filter Function _root_.Topology

namespace Pieces

open OAI.Topology.AffinePlot

variable {P : Topology.Prism} {X : Type*}

lemma unify {l : Filter X} {g : X → P → Prop}
    (h : ∀ᶠ s in cover P.s, ∀ᶠ x in l, ∀ p, g x (s.i p)) :
    ∀ᶠ x in l, ∀ p, g x p := by
  obtain ⟨a, ha, k, e⟩ := cover_finite P.cell h
  filter_upwards [(eventually_all_finite ha).mpr k] with x hx p
  obtain ⟨s, hs, hp⟩ := mem_iUnion₂.mp (show p.val ∈ ⋃ s ∈ a, s.v by rw [e]; exact p.prop)
  exact hx s hs ⟨_, hp⟩

variable [TopologicalSpace X]

lemma combine {f : X → P} (hf : Continuous f)
    {g : X → Prop} (x : X)
    (h : ∀ᶠ s in cover P.s, (f x).val ∈ s.v →
      ∀ᶠ y in 𝓝 x, (f y).val ∈ s.v → g y) :
    ∀ᶠ y in 𝓝 x, g y := by
  have : ∀ᶠ y in 𝓝 x, ∀ p, f y = p → g y := by
    apply unify
    filter_upwards [h] with s hs
    by_cases hx : (f x).val ∈ s.v
    · exact (hs hx).mono fun _ h p e => h (e ▸ p.prop)
    · exact ((continuous_subtype_val.comp hf).continuousAt.eventually
        (s.cell.compact.isClosed.isOpen_compl.eventually_mem hx)).mono fun _ h p e =>
          (h (show (f _).val ∈ s.v by rw [e]; exact p.prop)).elim
  exact this.mono fun _ h => h _ rfl

end Pieces

variable {h : PhaseMode} {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2}

open OAI.Topology.AffinePlot

lemma UniformEnds.of_cover {b : P → Background h M} {a : P → Field (Inner M)}
    (h : ∀ᶠ s in cover P.s, UniformEnds (b ∘ s.i) (a ∘ s.i)) :
    UniformEnds b a :=
  ⟨Pieces.unify (h.mono fun _ h => h.small),
   Pieces.unify (h.mono fun _ h => h.collar)⟩

def Pieces.Pull (P : Topology.Prism) (g : (S : Set P.E) → (P.E → P) → Prop) :=
  ∀ᶠ s in cover P.s, ∀ ρ : P.E → s.v, Retracts ρ → g s.v (s.i ∘ ρ)

lemma UniformEnds.of_pull {b : P → Background h M} {a : P → Field (Inner M)}
    (h : Pieces.Pull P fun S f =>
      UniformEnds (fun p : S => b (f p)) (fun p => a (f p))) :
    UniformEnds b a := by
  apply UniformEnds.of_cover
  unfold Pieces.Pull at h
  filter_upwards [h] with s hs
  obtain ⟨ρ, hρ⟩ := exists_retract s.cell.nonempty
  rw [show s.i = fun p : s.v => s.i (ρ p) from
    funext fun p => (congrArg _ (hρ p)).symm]
  exact hs ρ hρ

lemma UniformEnds.piecewiseSmooth {b : P → Background h M} {x : ∀ p, DecoratedTangle (b p)}
    (hx : DecoratedTanglePlot x) : UniformEnds b (fun p => (x p).field) :=
  UniformEnds.of_pull (hx.mono fun _ h ρ hρ => UniformEnds.family (h ρ hρ))

lemma CutCollar.transverseToSlice_piecewiseSmooth (G : CutCollar h)
    {x : P → DecoratedTangle G.Signature} (hx : DecoratedTanglePlot x)
    (z : P × Band) (tr : G.TransverseToSlice (x z.1).field z.2) :
    ∀ᶠ w in 𝓝 z, G.TransverseToSlice (x w.1).field w.2 := by
  apply Pieces.combine continuous_fst z
  refine hx.mono fun s hs hz => ?_
  obtain ⟨ρ, hρ⟩ := exists_retract s.cell.nonempty
  have e (p : P) (hp : p.val ∈ s.v) : s.i (ρ p.val) = p :=
    congrArg _ (hρ ⟨_, hp⟩)
  have ht : Tendsto (fun y : P × Band => (y.1.val, y.2)) (𝓝 z) (𝓝 (z.1.val, z.2)) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
  have k : G.TransverseToSlice (x (s.i (ρ z.1.val))).field z.2 := by rw [e z.1 hz]; exact tr
  filter_upwards [ht.eventually (G.transverseToSlice_family (hs ρ hρ) _ hz k)] with w hw h
  rw [← e _ h]
  exact hw h

lemma CutCollar.sliceMapsPiecewiseSmooth (G : CutCollar h) {x : P → DecoratedTangle G.Signature}
    (hx : DecoratedTanglePlot x)
    (t : Band) (tr : ∀ p, G.TransverseToSlice (x p).field t)
    (d : P → PhasedPoints h G.Y) (e : ∀ p, (boundaryOfBeads (d p)).field = G.slice t (x p).field) :
    BoundaryPlot (fun p => boundaryOfBeads (d p)) :=
  hx.mono fun _ hs ρ hρ =>
    G.sliceMapsFamily (hs ρ hρ) t (fun _ _ => tr _) _ (fun _ _ => e _)

end

end OAI.Geometry.Skein.CollaredCut

namespace OAI.Geometry.Skein.CollaredCut.CutCollar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing PhasedTangle FramedFamily
open Set Filter Function _root_.Topology

variable {h : PhaseMode} {G : CutCollar h} {P : Topology.Prism} {J : Type}

variable (G) in
lemma band_avoids {K : Set G.z.piece.inside.X} (hk : IsCompact K) {t : Band}
    (e : ∀ y, G.band (y, t) ∉ K) :
    ∀ᶠ r in 𝓝 t, ∀ y, G.band (y, r) ∉ K := by
  obtain ⟨u, hu⟩ := exists_lt t
  obtain ⟨v, hv⟩ := exists_gt t
  have n := ((G.band_compact hk u v).image continuous_snd).isClosed.isOpen_compl.eventually_mem
    (x := t) (by rintro ⟨⟨y, _⟩, h, rfl⟩; exact e y h.1)
  filter_upwards [n, Icc_mem_nhds hu hv] with _ a b y h
  exact a ⟨(y, _), ⟨h, b⟩, rfl⟩

section
variable {s : CutScale} {d : s.Pos → J → PhasedPoints h G.Y} {a b : J → Field G.inner}

lemma differs (ha : UniformEnds (fun _ => G.Signature) a)
    (hb : UniformEnds (fun _ => G.Signature) b)
    (e : ∀ i, G.ConstantNear a (s.height i) (d i))
    (f : ∀ i, G.ConstantNear b (s.height i) (d i)) :
    ∃ K, IsCompact K ∧ K ⊆ (G.cutLocus s)ᶜ ∧ ∀ j, EqOn (a j) (b j) Kᶜ := by
  obtain ⟨_, hk, h⟩ := mem_cocompact.mp (ha.agree hb)
  let D := {x | ∀ j, a j x = b j x}
  have m : G.cutLocus s ⊆ interior D := by
    rintro _ ⟨⟨y, t⟩, ⟨i, hi⟩, rfl⟩
    change s.height i = t at hi
    subst t
    rw [mem_interior_iff_mem_nhds, ← (G.localDiffeoAt _).map, mem_map]
    exact (continuous_snd.continuousAt.eventually ((e i).and (f i))).mono
      fun ⟨z, r⟩ he j => (gaugePull_cancel (G.localDiffeoAt (z, r)).bij.2).mp
        ((he.1 j z).trans (he.2 j z).symm)
  refine ⟨_, hk.diff isOpen_interior,
    fun _ hx hw => hx.2 (m hw),
    fun j x hx => ?_⟩
  by_cases h' : x ∈ interior D
  · exact interior_subset h' j
  exact h (fun hx' => hx ⟨hx', h'⟩) j

lemma agrees {K : Set G.z.piece.inside.X}
    (e : ∀ i, G.ConstantNear a (s.height i) (d i))
    (hk : IsCompact K) (k : K ⊆ (G.cutLocus s)ᶜ)
    (h : ∀ j, EqOn (b j) (a j) Kᶜ) :
    ∀ i, G.ConstantNear b (s.height i) (d i) := by
  intro i
  refine ((e i).and (G.band_avoids hk (fun y hw =>
    k hw ⟨(y, _), ⟨i, rfl⟩, rfl⟩))).mono fun r h' j y => ?_
  exact (gaugePull_mono (h j (h'.2 y))).trans (h'.1 j y)

end

private lemma phaseFamily_pullField
    {n m k : ℕ} {A : OpenManifold n} {B : OpenManifold m}
    {Q : OpenManifold k} {S : Set Q.X}
    {b : Q.X → Field B} (hb : CompatibleFamily h Q B S (fun _ => 1) b)
    (f : A.X → B.X) (hf : ∀ x, LocalDiffeoAt A B f x) :
    CompatibleFamily h Q A S (fun _ => 1) (fun q => gaugePull A f 1 (b q)) := by
  intro z hz
  let F : Q.X × A.X → B.X := f ∘ Prod.snd
  have hsmooth : SmoothAt (Q.prod A) B F z := (hf _).smoothAt.comp smoothAt_snd
  exact (hb («over» F z) hz).pull (L := fun _ => 1) (G := fun _ => 1)
    (area hz) hsmooth.smoothGermWithin self_mem_nhdsWithin GaugeAt.refl
    (fun hy => ((hb («over» F z) hz).regularFrame.surjective hz hy).comp (hf _).bij.2)

namespace Cut

variable {l : LabeledScale (G.LabelFamily P)}
    {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2} {b : P → (i : ι) → Background h (M i)}
    {op : (p : P) → Insertion (b p) G.Signature}
    (c : G.Cut l op)

def cutEmbedding (_c : G.Cut l op) (i) := (op P.point).placements i

lemma cutEmbedding_eq (p) (i) : (op p).placements i = c.cutEmbedding i := c.fixed ..

lemma cutEmbedding_apart :
    Pairwise fun i j => Disjoint (range (c.cutEmbedding i).f) (range (c.cutEmbedding j).f) :=
  (op P.point).disjoint_ranges

lemma cutEmbedding_cover {x} : (∃ i y, (c.cutEmbedding i).f y = x) ↔ x ∉ G.cutLocus l.cutScale := by
  change _ ↔ x ∈ (G.cutLocus l.cutScale)ᶜ
  rw [← c.cover P.point, mem_iUnion]
  rfl

lemma cutEmbedding_compact {K : Set G.z.piece.inside.X} (hk : IsCompact K)
    (k : K ⊆ (G.cutLocus l.cutScale)ᶜ) (i) :
    IsCompact ((c.cutEmbedding i).f ⁻¹' K) := by
  let O := ⋃ j, ⋃ (_ : j ≠ i), range (c.cutEmbedding j).f
  have hO : IsOpen O :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => (c.cutEmbedding j).embedding.isOpen_range
  rw [(c.cutEmbedding i).embedding.isEmbedding.isCompact_iff, image_preimage_eq_inter_range,
    show K ∩ range (c.cutEmbedding i).f = K \ O from ?_]
  · exact hk.diff hO
  · ext x
    refine ⟨fun ⟨hx, hy⟩ => ⟨hx, fun h => ?_⟩, fun ⟨hx, hy⟩ => ⟨hx, ?_⟩⟩
    · obtain ⟨j, ne, h⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (c.cutEmbedding_apart ne) h hy
    · obtain ⟨j, h⟩ := c.cutEmbedding_cover.mpr (k hx)
      by_cases hj : j = i
      · exact hj ▸ h
      exact (hy (mem_iUnion₂.mpr ⟨j, hj, h⟩)).elim

def read (i) (a : Field G.inner) : Field (Inner (M i)) :=
  gaugePull (Inner (M i)) (c.cutEmbedding i).f 1 a

lemma read_act (p) (a) (i) :
    c.read i ((op p).insert a).field = (a i).field := by
  have e := (op p).pull_insert a i
  rw [c.gauge, c.cutEmbedding_eq] at e
  exact e

lemma cutEmbedding_here (i) (y) :
    LocalDiffeoAt (Inner (M i)) G.inner (c.cutEmbedding i).f y :=
  (c.cutEmbedding i).preservesOrientation.regular y

lemma read_cancel (i) {a b : Field G.inner} {y}
    (e : c.read i a y = c.read i b y) :
    a ((c.cutEmbedding i).f y) = b ((c.cutEmbedding i).f y) :=
  (gaugePull_cancel (c.cutEmbedding_here i y).bij.2).mp e

lemma read_hasPhase (x : DecoratedTangle G.Signature) (p) (i) :
    CompatibleField h (Inner (M i)) (b p i).phases (c.read i x.field) := by
  rw [c.plain]
  intro y
  have f := c.cutEmbedding_here i y
  exact (x.compatible _).pull f.smoothAt (.of_forall fun _ => trivial) GaugeAt.refl
    (fun hy => ((x.compatible _).regularFrame.surjective hy).comp f.bij.2)

lemma realization' : ∃ s : P → Field G.inner,
    UniformEnds (fun _ => G.Signature) s ∧
    (∀ i, UniformEnds (fun p => b p i) (fun p => c.read i (s p))) ∧
    G.Strict s l ∧
    ∀ p a, EqOn ((op p).insert a).field (s p) (G.cutLocus l.cutScale) := by
  obtain ⟨s, hs, h, e⟩ := c.realization
  exact ⟨s, hs, fun i => by simpa only [read, c.cutEmbedding_eq] using h i, e⟩

include c

lemma cut_act (f : J → P)
    (x : J → DecoratedTangle G.Signature)
    (hx : UniformEnds (fun _ => G.Signature) (fun j => (x j).field))
    (e : ∀ i, G.ConstantNear (fun j => (x j).field) (l.cutScale.height i)
      (fun j => (l.label i).pointLabel (f j))) :
    ∃ a : ∀ j i, DecoratedTangle (b (f j) i),
      (∀ i, UniformEnds (fun j => b (f j) i) (fun j => (a j i).field)) ∧
      ∀ j, (op (f j)).insert (a j) = x j := by
  obtain ⟨s, hs, hr, st, ha⟩ := c.realization'
  obtain ⟨_, hk, k, h⟩ := differs hx (hs.pre f) e (fun i => (st i).pre f)
  have edges (i) : UniformEnds (fun j => b (f j) i)
      (fun j => c.read i (x j).field) :=
    ((hr i).pre f).mono <|
      mem_of_superset ((c.cutEmbedding_compact hk k i).compl_mem_cocompact)
        fun _ hy j => gaugePull_mono (h j hy)
  let a (j) (i) := (edges i).make j (c.read_hasPhase (x j) (f j) i)
  refine ⟨a, edges, fun j => DecoratedTangle.ext (funext fun y => ?_)⟩
  by_cases hw : y ∈ G.cutLocus l.cutScale
  · exact (ha _ _ hw).trans (h j (fun hy => k hy hw)).symm
  · obtain ⟨i, y, rfl⟩ := c.cutEmbedding_cover.mpr hw
    exact c.read_cancel i (congrFun (c.read_act _ (a j) i) y)

lemma joins [Finite ι] (f : J → P) (a : ∀ j i, DecoratedTangle (b (f j) i))
    (ha : ∀ i, UniformEnds (fun j => b (f j) i) (fun j => (a j i).field)) :
    ∀ i, G.ConstantNear (fun j => ((op (f j)).insert (a j)).field)
      (l.cutScale.height i) (fun j => (l.label i).pointLabel (f j)) := by
  obtain ⟨s, -, hr, st, h⟩ := c.realization'
  choose K hk he using fun i => mem_cocompact.mp ((ha i).agree ((hr i).pre f))
  refine agrees (a := s ∘ f) (fun i => (st i).pre f)
    (isCompact_iUnion fun i => (hk i).image (c.cutEmbedding i).embedding.continuous) ?_ ?_
  · exact iUnion_subset fun i _ ⟨_, _, e⟩ => c.cutEmbedding_cover.mp ⟨i, _, e⟩
  · intro j y hy
    by_cases hw : y ∈ G.cutLocus l.cutScale
    · exact h _ _ hw
    obtain ⟨i, y, rfl⟩ := c.cutEmbedding_cover.mpr hw
    exact c.read_cancel i ((congrFun (c.read_act ..) y).trans
      (he i (fun hk => hy (mem_iUnion.mpr ⟨i, y, hk, rfl⟩)) j))

lemma read_phaseFamily {n : ℕ} {Q : OpenManifold n} {S : Set Q.X}
    (x : Q.X → DecoratedTangle G.Signature) (hx : DecoratedTangleFamilyOn Q S x)
    (p : Q.X → P) (i) :
    CompatibleFamily h Q (Inner (M i)) S
      (fun q => (b (p q) i).phases) (fun q => c.read i (x q).field) := by
  simp only [c.plain]
  exact phaseFamily_pullField hx.compatible (c.cutEmbedding i).f (c.cutEmbedding_here i)

/-- Exact image, piecewise families. -/
theorem range_piecewiseSmooth [Finite ι] (hop : InsertionPlot op)
    {x : P → DecoratedTangle G.Signature} (hx : DecoratedTanglePlot x) :
    (∃ a : ∀ p i, DecoratedTangle (b p i),
      (∀ i, DecoratedTanglePlot (fun p => a p i)) ∧ ∀ p, (op p).insert (a p) = x p) ↔
      G.Strict (fun p => (x p).field) l := by
  constructor
  · rintro ⟨a, ha, e⟩
    rw [← funext e]
    exact c.joins id a (fun i => UniformEnds.piecewiseSmooth (ha i))
  intro st
  obtain ⟨a, ha, e⟩ := c.cut_act id x (UniformEnds.piecewiseSmooth hx) st
  refine ⟨a, fun i => ?_, e⟩
  refine (hx.and (hop.dom i)).mono fun q v ρ hρ => ?_
  exact ⟨v.2 ρ hρ,
    (c.read_phaseFamily _ (v.1 ρ hρ) _ i).congr (eqOn_refl _ _) (fun _ _ =>
      (congrArg _ (congrArg DecoratedTangle.field (e _)).symm).trans (c.read_act ..)),
    (ha i).small.mono fun _ h _ _ => h _,
    (ha i).collar.mono fun _ h _ _ => h _⟩

end Cut

end

end OAI.Geometry.Skein.CollaredCut.CutCollar
