import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms
import OAI.Geometry.Manifold.Collars.OpenCollars

/-!
An isotopy of increasing depth profiles extends along an open collar.
-/

/-!
## Ambient motions

`Isotopy A` — smooth family through placements of A into itself, starting at identity.
-/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open Skein.FramedFamily

variable {n m : ℕ}

structure Isotopy (A : OpenManifold n) where
  f : ℝ → A.X → A.X
  start : f 0 = id
  inj : ∀ t, Injective (f t)
  regular : ∀ z, LocalDiffeoAt (R.prod A) (R.prod A) («over» (uncurry f)) z

namespace Isotopy
variable {A : OpenManifold n} {B : OpenManifold m} (p : Isotopy A)

lemma smoothAt (z) : SmoothAt (R.prod A) A (uncurry p.f) z :=
  (p.regular z).smoothAt.snd

lemma sm : (R.prod A).atlas.SmoothMap A.atlas (uncurry p.f) :=
  fun z => (p.smoothAt z).atPoint

lemma localDiffeoAt (t x) : LocalDiffeoAt A A (p.f t) x :=
  localDiffeoAt_slice (p.regular (t, x))

lemma pos (u : Orientation.Field A) (t) : Orientation.PreservesOrientation u u (p.f t) :=
  .along (P := R) p.f (show IsPreconnected (univ : Set ℝ) from isPreconnected_univ)
    (fun _ _ _ => p.sm _) (fun t _ => p.localDiffeoAt t)
    (mem_univ (0 : ℝ)) trivial (by rw [p.start]; exact .identity _)

variable {M N : OrientedManifold n}

def place (p : Isotopy M.toOpenManifold) (t : ℝ) : OrientedEmbedding M M :=
  ⟨p.f t, p.pos M.orientation t, p.inj t⟩

lemma compress (p : Isotopy M.toOpenManifold) (j : OrientedEmbedding N M)
    (maps : ∀ t, MapsTo (p.f t) (range j.f) (range j.f))
    (one : ∀ x, p.f 1 x ∈ range j.f) :
    j.Compresses :=
  ⟨p.place, p.start, p.sm, maps, range_subset_iff.mpr one⟩

def constant (A : OpenManifold n) : Isotopy A :=
  ⟨fun _ => id, rfl, fun _ => injective_id, fun _ => localDiffeoAt_id⟩

def trans (q : Isotopy A) : Isotopy A where
  f t := q.f t ∘ p.f t
  start := by rw [p.start,q.start]; rfl
  inj t := (q.inj t).comp (p.inj t)
  regular _ := (q.regular _).comp (p.regular _)

def prod (q : Isotopy B) : Isotopy (A.prod B) where
  f t := Prod.map (p.f t) (q.f t)
  start := by rw [p.start,q.start]; rfl
  inj t := (p.inj t).prodMap (q.inj t)
  regular := fun ⟨t, x, y⟩ =>
    (((p.smoothAt _).comp (smoothAt_fst.pair smoothAt_snd.fst)).pair
      ((q.smoothAt _).comp (smoothAt_fst.pair smoothAt_snd.snd))).localDiffeoAt_over
      ((p.localDiffeoAt t x).prod (q.localDiffeoAt t y))

def inverse (s : ∀ t, Surjective (p.f t)) : Isotopy A where
  f t := (s t).hasRightInverse.choose
  start := by
    funext x
    have := (s 0).hasRightInverse.choose_spec x
    nth_rw 1 [p.start] at this
    exact this
  inj t := (s t).hasRightInverse.choose_spec.injective
  regular := by
    rintro ⟨t, x⟩
    obtain ⟨x, rfl⟩ := s t x
    apply (p.regular (t, x)).of_left
    exact Eventually.of_forall fun w => Prod.ext rfl
      (p.inj _ ((s w.1).hasRightInverse.choose_spec _))

lemma right (s) (t x) : p.f t ((p.inverse s).f t x) = x :=
  (s t).hasRightInverse.choose_spec x

lemma left (s) (t x) : (p.inverse s).f t (p.f t x) = x :=
  p.inj _ (p.right ..)

section
variable {i : B.X → A.X}

/-- A formula for a restriction of a motion. -/
def via
    (loc : B.atlas.LocalDiffeo A.atlas i) (inj : Injective i)
    (g : ℝ → B.X → B.X) (eqn : ∀ t x, i (g t x) = p.f t (i x)) : Isotopy B where
  f := g
  start := funext fun x => inj ((eqn 0 x).trans (congrFun p.start _))
  inj t := fun _ _ e => inj (p.inj _ (by rw [← eqn, ← eqn, e]))
  regular z := by
    refine SmoothStructure.cancel_left (C := (R.prod A).atlas) ?_ (injective_id.prodMap inj) ?_
    · exact localDiffeoAt_id.prod (loc _)
    have k :=
      (p.regular _).comp (localDiffeoAt_id.prod (show LocalDiffeoAt B A i z.2 from loc _)
          (x := z.1))
    exact k.congr (Eventually.of_forall fun w => Prod.ext rfl (eqn ..).symm)

/-- Restrict to an invariant open. -/
def pull
    (loc : B.atlas.LocalDiffeo A.atlas i) (inj : Injective i)
    (h : ∀ t x, p.f t (i x) ∈ range i) : Isotopy B :=
  p.via loc inj (fun t x => (h t x).choose) (fun t x => (h t x).choose_spec)

lemma via_pull (loc inj h) (t x) :
    i ((p.pull (i := i) loc inj h).f t x) = p.f t (i x) :=
  (h t x).choose_spec

end

variable {i : A.X → B.X}

/-- A criterion for regularity, at points in a chart. -/
lemma at_chart (loc : A.atlas.LocalDiffeo B.atlas i)
    (g : ℝ → B.X → B.X) (eqn : ∀ t x, g t (i x) = i (p.f t x)) (t x) :
    LocalDiffeoAt (R.prod B) (R.prod B) («over» (uncurry g)) (t, i x) := by
  have L : ∀ z, LocalDiffeoAt (R.prod A) (R.prod B) (Prod.map id i) z :=
    fun _ => localDiffeoAt_id.prod (loc _)
  refine SmoothStructure.LocalDiffeoAt.cancel_right (L (t, x)) ?_
  exact ((L _).comp (p.regular _)).congr
    (Eventually.of_forall fun w => Prod.ext rfl (eqn ..).symm)

private def applied (i : A.X → B.X) (t : ℝ) : B.X → B.X :=
  _root_.Function.extend i (i ∘ p.f t) id

private lemma at_in (inj : Injective i) (t x) :
    p.applied i t (i x) = i (p.f t x) :=
  inj.extend_apply ..

private lemma at_outward (t) {y} (hy : y ∉ range i) :
    p.applied i t y = y :=
  dite_eq_right hy

private lemma at_iff (t) {y} :
    p.applied i t y ∈ range i ↔ y ∈ range i := by
  by_cases h : y ∈ range i
  · unfold applied _root_.Function.extend
    rw [dite_eq_left (show ∃ a, i a = y from h)]; exact iff_of_true (mem_range_self _) h
  rw [p.at_outward t h]

/-- Extension by identity, assuming a closed support within the placement. -/
def extend (loc : A.atlas.LocalDiffeo B.atlas i) (inj : Injective i)
    (h : ∃ s, IsClosed (i '' s) ∧ ∀ t x, x ∉ s → p.f t x = x) : Isotopy B where
  f := p.applied i
  start := by
    funext y
    by_cases hy : y ∈ range i
    · obtain ⟨x, rfl⟩ := hy
      rw [p.at_in inj, p.start]; rfl
    exact p.at_outward 0 hy
  inj t := by
    intro x y e
    have q : x ∈ range i ↔ y ∈ range i :=
      (p.at_iff t).symm.trans (e.symm ▸ (p.at_iff t (y := y)))
    by_cases k : x ∈ range i
    · obtain ⟨y, rfl⟩ := q.mp k
      obtain ⟨x, rfl⟩ := k
      rw [p.at_in inj, p.at_in inj] at e
      exact congrArg i (p.inj _ (inj e))
    rwa [p.at_outward t k, p.at_outward t (q.not.mp k)] at e
  regular := by
    obtain ⟨s, c, k⟩ := h
    rintro ⟨t, x⟩
    by_cases hx : x ∈ range i
    · obtain ⟨x, rfl⟩ := hx
      exact p.at_chart loc _ (p.at_in inj) t x
    apply localDiffeoAt_id.congr
    filter_upwards [continuous_snd.continuousAt (c.isOpen_compl.mem_nhds
        (fun h => hx (image_subset_range i s h)))] with z hz
    refine Prod.ext rfl ?_
    by_cases h : z.2 ∈ range i
    · obtain ⟨y, e⟩ := h
      change z.2 = p.applied i _ z.2
      rw [← e, p.at_in inj, k _ y (fun a => hz ⟨_, a, e⟩)]
    exact (p.at_outward _ h).symm

lemma in_extend (loc inj h) (t x) :
    (p.extend (i := i) loc inj h).f t (i x) = i (p.f t x) :=
  p.at_in inj ..

lemma outward_extend (loc inj h) (t) {y} (hy : y ∉ range i) :
    (p.extend (i := i) loc inj h).f t y = y :=
  p.at_outward t hy

lemma onto_extend (loc inj h) (t) (s : Surjective (p.f t)) :
    Surjective ((p.extend (i := i) loc inj h).f t) := by
  intro y
  by_cases hy : y ∈ range i
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := s x
    exact ⟨_, p.in_extend ..⟩
  exact ⟨_, p.outward_extend _ _ _ t hy⟩

end Isotopy

namespace ProfileIsotopy

open Real (smoothTransition)

/-- Start at identity, end at p. -/
def atTime (p : IncreasingDiffeo) (t : ℝ) :=
  IncreasingDiffeo.refl.blend p (smoothTransition t)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable (p : IncreasingDiffeo)

lemma formula (t x) :
    atTime p t x = (1 - smoothTransition t)*x + smoothTransition t*p x := rfl

lemma start (x) : atTime p 0 x = x := by
  rw [formula, Real.smoothTransition.zero]; ring

lemma finish (x) : atTime p 1 x = p x := by
  rw [formula, Real.smoothTransition.one]; ring

lemma fixed (t) {x} (h : p x = x) : atTime p t x = x := by
  rw [formula, h]; ring

lemma convex {s : Set ℝ} (hs : Convex ℝ s) (t)
    {x} (hx : x ∈ s) (hp : p x ∈ s) : atTime p t x ∈ s :=
  hs hx hp (sub_nonneg.mpr (Real.smoothTransition.le_one t))
    (Real.smoothTransition.nonneg _) (by ring)

lemma interval {a b : ℝ} (ha : a ≤ p a) (hb : p b ≤ b)
    (t) {x} (hx : x ∈ Ioo a b) : atTime p t x ∈ Ioo a b :=
  convex p (convex_Ioo a b) t hx ⟨ha.trans_lt (p.strict hx.1),
    (p.strict hx.2).trans_le hb⟩

def isotopy : Isotopy R where
  f t := atTime p t
  start := funext (start p)
  inj t := (atTime p t).inj
  regular := by
    rintro ⟨t, x⟩
    refine SmoothAt.localDiffeoAt_over ?_ ((atTime p t).positive.regular x)
    have tr : SmoothAt (R.prod R) R (fun z => smoothTransition z.1) (t, x) :=
      (smoothAt_of_global (A := R) (B := R) (f := smoothTransition)
        Real.smoothTransition.contDiff.contMDiff _).comp smoothAt_fst
    exact (((smoothAt_const _).sub tr).mul smoothAt_snd).add
      (tr.mul ((smoothAt_of_global (A := R) (B := R) (f := p)
        p.smooth.contMDiff _).comp smoothAt_snd))

def pos (ha : 0 ≤ p 0) (hb : p 1 ≤ 1) : Isotopy openUnitInterval :=
  (isotopy p).via Orientation.positive_pos_val.regular Subtype.val_injective
    (fun t x => ⟨_, interval p ha hb t x.prop⟩) (fun _ _ => rfl)

def band (ha : -1 ≤ p (-1)) (hb : p 1 ≤ 1) : Isotopy openBand :=
  (isotopy p).via Orientation.positive_band_val.regular Subtype.val_injective
    (fun t x => ⟨_, interval p ha hb t x.prop⟩) (fun _ _ => rfl)

end ProfileIsotopy

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

/-!
## Retiming a collar

`OpenCollar.adjust` through any smooth motion of `OpenUnit`, supported on widths bounded
away from 1. `DepthIsotopy` such a motion with support also bounded away from 0. Hence gives
coherent motions on split halls commuting with placements of the two sides.
-/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

section

variable {B : OpenManifold n} {M : OrientedManifold (n+1)} (c : OpenCollar B M)
  (p : Isotopy openUnitInterval) (h : ∃ d : OpenUnit, ∀ t u, d < u → p.f t u = u)

include h in
def OpenCollar.adjust : Isotopy M.toOpenManifold :=
  ((Isotopy.constant B).prod p).extend c.regular c.inj (by
    obtain ⟨d, k⟩ := h
    exact ⟨_, c.proper (toHalf d), fun t x hx =>
      Prod.ext rfl (k t x.2 (lt_of_not_ge hx))⟩)

lemma OpenCollar.in_adjust (t x u) :
    (c.adjust p h).f t (c.innerCollar (x, u)) = c.innerCollar (x, p.f t u) :=
  Isotopy.in_extend ..

lemma OpenCollar.onto_adjust (t) (s : Surjective (p.f t)) :
    Surjective ((c.adjust p h).f t) :=
  Isotopy.onto_extend _ _ _ _ t (surjective_id.prodMap s)

end

/-- A motion of the collar width supported away from both ends. -/
structure DepthIsotopy where
  isotopy : Isotopy openUnitInterval
  lo : OpenUnit
  fixed_below : ∀ t u, u ≤ lo → isotopy.f t u = u
  high : ∃ d : OpenUnit, ∀ t u, d < u → isotopy.f t u = u
  strict : ∀ t, StrictMono (isotopy.f t)
  onto : ∀ t, Surjective (isotopy.f t)

namespace DepthIsotopy

def orderIso (p : DepthIsotopy) (t : ℝ) : OpenUnit ≃o OpenUnit :=
  (p.strict t).orderIsoOfSurjective _ (p.onto t)

lemma exists_depthIsotopy (u v : OpenUnit) : ∃ p : DepthIsotopy, p.orderIso 1 u = v := by
  obtain ⟨l, hl, ll⟩ := exists_between (lt_min u.prop.1 v.prop.1)
  obtain ⟨w, ww, hw⟩ := exists_between (max_lt u.prop.2 v.prop.2)
  obtain ⟨lu, lv⟩ := lt_min_iff.mp ll
  obtain ⟨uw, vw⟩ := max_lt_iff.mp ww
  let t := IncreasingDiffeo.translate (v.val-u.val)
  have eq : t u.val = v.val := add_sub_cancel ..
  obtain ⟨e, k, j⟩ := IncreasingDiffeo.refl.splice' t lu (by rw [eq]; exact lv)
  have eu : e u.val = v.val := (j _ le_rfl).trans eq
  obtain ⟨a, i, y⟩ := e.splice' IncreasingDiffeo.refl uw (by rw [eu]; exact vw)

  have low x (h : x ≤ l) : a x = x :=
    (i x (h.trans lu.le)).trans (k x h)
  have z := low 0 hl.le
  have o : a 1 = 1 := y _ hw.le
  let p : DepthIsotopy := {
    isotopy := ProfileIsotopy.pos a z.ge o.le
    lo := ⟨l, hl, lu.trans u.prop.2⟩
    fixed_below _ _ h := Subtype.ext (ProfileIsotopy.fixed a _ (low _ h))
    high := ⟨⟨w, u.prop.1.trans uw, hw⟩, fun _ _ h =>
      Subtype.ext (ProfileIsotopy.fixed a _ (y _ h.le))⟩
    strict t := fun _ _ h => (ProfileIsotopy.atTime a t).strict h
    onto t := ((ProfileIsotopy.atTime a t).pos (ProfileIsotopy.fixed a _ z) (ProfileIsotopy.fixed a _ o)).surjective
  }
  exact ⟨p, Subtype.ext ((ProfileIsotopy.finish a _).trans ((i _ le_rfl).trans eu))⟩

variable (p : DepthIsotopy)

variable {B : OpenManifold n} {M : OrientedManifold (n+1)}

abbrev compactPiece (c : OrientedBody B) : OrientedManifold (n+1) := (CollaredPiece.mk _ c).inside

def extendToInterior (c : OrientedBody B) : Isotopy (compactPiece c).toOpenManifold :=
  (boundaryCollar (CollaredPiece.mk _ c)).adjust p.isotopy p.high

lemma extend_innerCollar (c : OrientedBody B) (t x u) :
    (p.extendToInterior c).f t (c.manifold.innerCollar (x, u)) = c.manifold.innerCollar
      (x, p.orderIso t u) :=
  OpenCollar.in_adjust ..

lemma extendToInterior_surjective (c : OrientedBody B) (t) :
    Surjective ((p.extendToInterior c).f t) :=
  OpenCollar.onto_adjust _ _ _ t (p.onto t)

private lemma support (c : OrientedBody B)
    (j : c.X → M.X) (cl : IsClosedEmbedding j)
    (f : OrientedEmbedding (compactPiece c) M) (eqn : f.f = j ∘ c.manifold.inner.f) :
    ∃ s, IsClosed (f.f '' s) ∧ ∀ t x, x ∉ s → (p.extendToInterior c).f t x = x := by
  let U := c.manifold.collar.map '' {q | q.2.val < p.lo.val}
  have ou : IsOpen U := c.manifold.collar.emb.isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have sub : Uᶜ ⊆ range c.manifold.inner.f :=
    fun _ hx => (c.manifold.mem_inner_iff _).mpr (by
      rintro ⟨x, rfl⟩; exact hx ⟨(x, 0), p.lo.prop.1, rfl⟩)
  refine ⟨c.manifold.inner.f ⁻¹' Uᶜ, ?_, ?_⟩
  · rw [eqn, image_comp, image_preimage_eq_of_subset sub]
    exact cl.isClosedMap _ ou.isClosed_compl
  · intro t x hx
    have hx : c.manifold.inner.f x ∈ U := not_not.mp hx
    obtain ⟨⟨y, u⟩, hu, e⟩ := hx
    obtain ⟨u, rfl⟩ := Band.exists_toHalf (show u ≠ 0 by
      rintro rfl; exact c.manifold.inner_not_boundary x ⟨y, e⟩)
    rw [← c.manifold.inner.open_emb.injective ((c.manifold.map_innerCollar (y, u)).trans e),
        extend_innerCollar]
    have : p.orderIso t u = u := p.fixed_below t u (show u < p.lo from hu).le
    rw [this]

variable {L R : OrientedBody B} (s : OrientedCut M L R)

private def onLeft : Isotopy M.toOpenManifold :=
  (p.extendToInterior L).extend s.left.preservesOrientation.regular s.left.inj
    (p.support L s.i s.pushout.closed_left s.left s.viaLeft)

private def onRight : Isotopy M.toOpenManifold :=
  (p.extendToInterior R).extend s.right.preservesOrientation.regular s.right.inj
    (p.support R s.j s.pushout.closed_right s.right s.viaRight)

def split : Isotopy M.toOpenManifold :=
  (p.onLeft s).trans (p.onRight s)

lemma ontoSplit (t) : Surjective ((p.split s).f t) :=
  Surjective.comp (g := (p.onRight s).f t)
    (Isotopy.onto_extend _ _ _ _ t (p.extendToInterior_surjective R t))
    (Isotopy.onto_extend _ _ _ _ t (p.extendToInterior_surjective L t))

private lemma ne (x y) : s.left.f x ≠ s.right.f y := by
  rw [s.viaLeft, s.viaRight]
  intro e
  exact L.manifold.inner_not_boundary x ((s.pushout.mem_right_iff _).mp ⟨_, e.symm⟩)

lemma left (t x) :
    (p.split s).f t (s.left.f x) = s.left.f ((p.extendToInterior L).f t x) := by
  unfold split onLeft onRight
  simp only [Isotopy.trans, comp_apply]
  rw [Isotopy.in_extend, Isotopy.outward_extend]
  rintro ⟨y, e⟩; exact ne s _ _ e.symm

lemma right (t x) :
    (p.split s).f t (s.right.f x) = s.right.f ((p.extendToInterior R).f t x) := by
  unfold split onLeft onRight
  simp only [Isotopy.trans, comp_apply]
  have h : s.right.f x ∉ range s.left.f := by
    rintro ⟨y, e⟩; exact ne s _ _ e
  rw [Isotopy.outward_extend _ _ _ _ t h, Isotopy.in_extend]

end DepthIsotopy

end

end OAI.Geometry.Manifold.Collars.InteriorCuts
