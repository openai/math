import OAI.Geometry.Skein.Collar.BoundaryLabels
import OAI.Geometry.Skein.SeamGrammar.CollarProfiles

/-!
Boundary half-collars control the field where a collar meets a boundary face.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily SeamGrammar

variable {n : ℕ} {h : PhaseMode}

structure BoundaryOverlap (W : CollaredRegion) where
  surface : OpenManifold 2

  endSide : Bool
  toBase : surface.X → W.surface.X
  toBoundary : surface.X → W.chamber.bd.X
  localDiffeo_toBase (x) : LocalDiffeoAt surface W.surface toBase x
  localDiffeo_toBoundary (x) : LocalDiffeoAt surface W.chamber.bd toBoundary x
  anchored (x) : W.anchor (toBase x) endSide
  slot (x t) : W.slot (toBase x, t) = W.chamber.body.innerCollar (toBoundary x, deep endSide t)

namespace BoundaryOverlap

variable {W : CollaredRegion} (c : BoundaryOverlap W)

def Match (p : PhasedPoints h W.chamber.bd) (f : Bool → PhasedPoints h W.surface) :=
  gaugePull c.surface c.toBase 1 (labelField (f !c.endSide)) = gaugePull c.surface c.toBoundary 1
    (labelField p)

private theorem localDiffeoDeep (b : Bool) (t : Band) :
    LocalDiffeoAt openBand openUnitInterval (deep b) t := by
  cases b
  · exact positive_deep_false.regular t
  · exact positive_deep_true.regular t

private theorem foldLook {k l m} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
    {f : A.X → B.X} {g : B.X → C.X} {x}
    (hf : SmoothAt A B f x) (hg : SmoothAt B C g (f x)) (p : Field C) :
    pullFiber A f x (gaugePull B g 1 p (f x)) = gaugePull A (g ∘ f) 1 p x :=
  pullFiber_comp hf hg _

theorem strip (p : Field W.chamber.bd) (a : Field (Inner W.chamber)) (x t) :
    MatchesBoundary W.chamber p a (c.toBoundary x, deep c.endSide t) ↔
    gaugePull (c.surface.prod openBand) (W.slot ∘ Prod.map c.toBase id) 1 a (x, t) =
      extendConstant c.surface (x, t) (gaugePull c.surface c.toBoundary 1 p x) := by
  have sq :
      W.slot ∘ Prod.map c.toBase id = W.chamber.body.innerCollar ∘ Prod.map c.toBoundary
        (deep c.endSide) :=
    funext fun _ => c.slot _ _
  have h := (c.localDiffeo_toBoundary x).prod (localDiffeoDeep c.endSide t)
  unfold MatchesBoundary
  rw [sq, ← foldLook h.smoothAt (strip_here W.chamber _).smoothAt]
  rw [← (pullFiber_injective h.bij.2).eq_iff]
  apply iff_of_eq
  apply congrArg (Eq _)
  exact (foldLook h.smoothAt smoothAt_fst p).trans
    (foldLook (A := c.surface.prod openBand) (x := (x, t)) smoothAt_fst (c.localDiffeo_toBoundary x).smoothAt p).symm

theorem step (f : Bool → PhasedPoints h W.surface) (x t) :
    gaugePull (c.surface.prod openBand) (W.slot ∘ Prod.map c.toBase id) 1 (W.baseline f) (x, t) =
      extendConstant c.surface (x, t) (gaugePull c.surface c.toBase 1 (labelField (f (side t)))
          x) := by
  have h := ((c.localDiffeo_toBase x).prod (localDiffeoAt_id (A := openBand) (x := t))).smoothAt
  rw [← foldLook h (W.localDiffeo _).smoothAt, look_apply, CollaredRegion.baseline,
      CollaredRegion.extendByZero_slot, pullFiber_send]
  exact (foldLook h smoothAt_fst (labelField (f (side t)))).trans
    (foldLook (A := c.surface.prod openBand) (x := (x, t)) smoothAt_fst (c.localDiffeo_toBase x).smoothAt _).symm

theorem fromEdge {p : PhasedPoints h W.chamber.bd} {f : Bool → PhasedPoints h W.surface}
    (hm : c.Match p f) (x t) (hs : side t = !c.endSide) :
    MatchesBoundary W.chamber (labelField p) (W.baseline f) (c.toBoundary x, deep c.endSide t) := by
  unfold Match at hm
  rw [c.strip, c.step, hs, hm]

theorem foot_zero {p : PhasedPoints h W.chamber.bd} {f : Bool → PhasedPoints h W.surface}
    (hm : c.Match p f) (x : c.surface.X) (hx : labelField p (c.toBoundary x) = 0) :
    labelField (f !c.endSide) (c.toBase x) = 0 := by
  have h := congrFun hm x
  rw [look_apply, look_apply, hx, pullFiber_zero] at h
  exact pullFiber_injective (c.localDiffeo_toBase x).bij.2 (h.trans pullFiber_zero.symm)

end BoundaryOverlap

variable {W : CollaredRegion}

structure CompatibleEnds (W : CollaredRegion) (p : PhasedPoints h W.chamber.bd)
    (f : Bool → PhasedPoints h W.surface) :
    Prop where
  vanishes_at_anchor (y s) : W.anchor y s → labelField (f s) y = 0
  coversBoundary (x : W.chamber.bd.X) : ∃ c : BoundaryOverlap W, c.Match p f ∧ x ∈ range c.toBoundary
  coversBase (y s) : ¬ W.anchor y s → ∃ c : BoundaryOverlap W, c.Match p f ∧ y ∈ range c.toBase

namespace CompatibleEnds

variable {p : PhasedPoints h W.chamber.bd} {f : Bool → PhasedPoints h W.surface}

theorem collar (a : CompatibleEnds W p f) (x) (d : OpenUnit) (hd : d.val < 3/8) :
    MatchesBoundary W.chamber (labelField p) (W.baseline f) (x, d) := by
  obtain ⟨c, hm, x, rfl⟩ := a.coversBoundary x
  have hi : d ∈ range (deep c.endSide) := by
    rw [range_deep]
    exact hd.trans (by norm_num)
  obtain ⟨t, rfl⟩ := hi
  apply c.fromEdge hm
  generalize c.endSide = b at hd ⊢
  cases b
  · rw [deep_false, contractProfile_apply, halfProfile_apply, endpoint] at hd
    exact decide_eq_true (show 0 ≤ t.val by linarith)
  · rw [deep_true, contractProfile_apply, halfProfile_apply, endpoint] at hd
    exact decide_eq_false (show ¬ 0 ≤ t.val by linarith)

theorem labelField_bound (a : CompatibleEnds W p f) {z}
    (h : ∀ x (d : OpenUnit), d.val < 3/4 → z = W.chamber.body.innerCollar (x, d) → labelField p x =
        0) :
    W.baseline f z = 0 := by
  by_cases hz : z ∈ range W.slot
  · obtain ⟨⟨y, t⟩, rfl⟩ := hz
    have e : labelField (f (side t)) y = 0 := by
      by_cases ha : W.anchor y (side t)
      · exact a.vanishes_at_anchor _ _ ha
      obtain ⟨c, hm, x, rfl⟩ := a.coversBase _ _ ha
      have es : side t ≠ c.endSide := fun e => ha (e.symm ▸ c.anchored x)
      rw [show side t = !c.endSide by revert es; cases side t <;> cases c.endSide <;> simp]
      exact c.foot_zero hm _ (h _ _ (deep_lt ..) (c.slot x t))
    rw [CollaredRegion.baseline, CollaredRegion.extendByZero_slot]
    simp only [e, extendConstant_zero, send_zero]
  · exact CollaredRegion.extendByZero_core _ hz

private theorem boundFar {P : W.chamber.bd.X → Prop}
    (h : ∀ᶠ x in cocompact W.chamber.bd.X, P x) :
    ∀ᶠ z in atInfinity W.chamber, ∀ x (d : OpenUnit), d.val < 3/4 → z = W.chamber.body.innerCollar
      (x, d) → P x := by
  obtain ⟨K, hK, hP⟩ := mem_cocompact.mp h
  have hc : IsCompact {d : Half | d.val ≤ 3/4} := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert isCompact_Icc (a := (0 : ℝ)) (b := 3/4) using 1
    ext x
    constructor
    · rintro ⟨d, h, rfl⟩; exact ⟨d.2.1, h⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx, hy.trans_lt (by norm_num)⟩, hy, rfl⟩
  refine (eventually_atInfinity _ _).mpr ⟨_,
    (hK.prod hc).image W.chamber.body.collar.emb.continuous, ?_⟩
  rintro _ hz x d hd rfl
  exact hP (fun hx => hz ⟨(x, toHalf d), ⟨hx, hd.le⟩,
        (W.chamber.interiorInclusion_innerCollar ..).symm⟩)

local instance bdSep (m : Manifold.Collars.CollaredPiece 2) : T2Space m.bd.X := m.orientedBoundary.hausdorff

def boundaryData (a : CompatibleEnds W p f) : BoundaryData h W where
  ends := p
  sideLabels := f
  vanishes_at_anchor := a.vanishes_at_anchor
  collar := ⟨⟨3/8, by constructor <;> norm_num⟩, fun z h => a.collar _ _ h⟩
  small := by
    have h : ∀ᶠ x in cocompact W.chamber.bd.X, labelField p x = 0 :=
      (boundaryOfBeads p).trivialAtInfinity.mono fun _ h => h.2
    exact (boundFar h).mono fun _ => a.labelField_bound

theorem smoothBoundaryData {P : OpenManifold n} {s : Set P.X}
    {p : P.X → PhasedPoints h W.chamber.bd}
    {f : P.X → Bool → PhasedPoints h W.surface}
    (a : ∀ x, CompatibleEnds W (p x) (f x))
    (hp : BoundaryFamilyOn P s (fun x => boundaryOfBeads (p x)))
    (hf : ∀ b, BoundaryFamilyOn P s (fun x => boundaryOfBeads (f x b))) :
    SmoothBoundaryData P s (fun x => (a x).boundaryData) where
  background := ⟨hp, .one, .of_forall (fun _ _ _ => rfl), .of_forall (fun _ _ _ => rfl)⟩
  feet := hf
  collar := ⟨⟨3/8, by constructor <;> norm_num⟩, fun z h x _ => (a x).collar _ _ h⟩
  small := by
    filter_upwards [boundFar hp.trivialAtInfinity] with z hz x hx
    exact (a x).labelField_bound fun y d hd e => (hz y d hd e x hx).2

end CompatibleEnds

end

end OAI.Geometry.Skein.Collar

/-! ## Panel window on the entire boundary -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily SeamGrammar

variable (M : Manifold.Collars.CollaredPiece 2) (b : M.bd.X → Bool)

def boundaryCollarSlot (z : M.bd.X × Band) : M.inside.X :=
  M.body.innerCollar (z.1, deep (b z.1) z.2)

theorem boundaryCollar_range : range (boundaryCollarSlot M b) = {x | M.interiorDepth x < 3/4} := by
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, rfl⟩
    rw [mem_ofPred, boundaryCollarSlot, M.interiorDepth_innerCollar]
    exact deep_lt ..
  · intro h
    change M.interiorDepth x < 3/4 at h
    obtain ⟨y, t, rfl⟩ := M.interiorDepth_low (h.trans (by norm_num))
    rw [M.interiorDepth_innerCollar] at h
    have hd : t ∈ range (deep (b y)) := by rw [range_deep]; exact h
    obtain ⟨u, rfl⟩ := hd
    exact ⟨(y, u), rfl⟩

theorem freeInterior_boundaryCollar (d : Half) :
    (boundaryCollarSlot M b '' freeInterior (fun x s => s = b x) d)
      = {z | M.interiorDepth z ≤ 3/8 * (1+d.val)} := by
  have eq (x t) :
      (x, t) ∈ freeInterior (fun x s => s = b x) d ↔
      M.interiorDepth (boundaryCollarSlot M b (x, t)) ≤ 3/8 * (1+d.val) := by
    simp only [freeInterior, mem_ofPred, forall_eq, boundaryCollarSlot, M.interiorDepth_innerCollar]
    cases b x
    · rw [deep_false, contractProfile_apply, halfProfile_apply, endpoint]
      change -t.val ≤ _ ↔ _
      constructor <;> intro <;> linarith
    · rw [deep_true, contractProfile_apply, halfProfile_apply, endpoint]
      change t.val ≤ _ ↔ _
      constructor <;> intro <;> linarith
  ext z
  constructor
  · rintro ⟨⟨x, t⟩, h, rfl⟩
    exact (eq x t).mp h
  · intro h
    have hz : z ∈ range (boundaryCollarSlot M b) := by
      rw [boundaryCollar_range]
      simp only [mem_ofPred] at h ⊢
      linarith [d.2.2]
    obtain ⟨⟨x, t⟩, rfl⟩ := hz
    exact ⟨_, (eq x t).mpr h, rfl⟩

def boundaryCollar (hb : Continuous b) : CollaredRegion where
  chamber := M
  surface := M.bd
  slot := boundaryCollarSlot M b
  anchor x s := s = b x
  proper d := by
    rw [freeInterior_boundaryCollar]
    exact isClosed_le M.interiorDepth_continuous continuous_const
  inj := by
    rintro ⟨x, t⟩ ⟨y, u⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj (M.innerCollar_embedding.injective e)
    exact Prod.ext rfl (deep_inj _ e)
  localDiffeo := by
    rintro ⟨x, t⟩
    have ht : LocalDiffeoAt openBand openUnitInterval (deep (b x)) t := by
      cases b x
      · exact positive_deep_false.regular _
      · exact positive_deep_true.regular _
    refine ((strip_here M _).comp ((localDiffeoAt_id (A := M.bd)).prod ht)).congr ?_
    have hl : ∀ᶠ y in 𝓝 (x, t), b y.1 = b x :=
      (show Tendsto (b ∘ Prod.fst) (𝓝 (x, t)) (𝓝 (b x)) from
        (hb.comp continuous_fst).continuousAt).eventually
        (show ∀ᶠ u in 𝓝 (b x), u = b x by simp [nhds_discrete])
    filter_upwards [hl] with y hy
    rw [boundaryCollarSlot, hy]
    rfl
  sep := M.orientedBoundary.hausdorff

def boundaryCollarBoundaryOverlap (hb : Continuous b) (Y : OpenManifold 2)
    (f : Y.X → M.bd.X) (hf : ∀ x, LocalDiffeoAt Y M.bd f x)
    (s : Bool) (hs : ∀ x, b (f x) = s) :
    BoundaryOverlap (boundaryCollar M b hb) where
  surface := Y
  toBase := f
  toBoundary := f
  localDiffeo_toBase := hf
  localDiffeo_toBoundary := hf
  endSide := s
  anchored x := (hs x).symm
  slot x t := by
    change boundaryCollarSlot M b _ = _
    rw [boundaryCollarSlot]
    simp only [hs]
    rfl

end

end OAI.Geometry.Skein.Collar
