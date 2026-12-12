import OAI.Geometry.Skein.BallGerm.GermComposition
import OAI.Geometry.Skein.PrismBoundaryData
import OAI.Geometry.Skein.PrismEvaluation.ArchProfiles
import OAI.Geometry.Skein.SeamNormalization.CylinderInsertion

/-!
A profile deformation in an open chart replaces part of a framed diagram while preserving marks and
the exterior.
-/

/-! ## Local changes through motion in an open chart -/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}

/-- An open chart (map from open domain). -/
structure Patch (A : OpenManifold m) (B : OpenManifold n) (s : Set A.X) (f : A.X → B.X) : Prop where
  domain : IsOpen s
  inj : InjOn f s
  localDiffeoAt (x) : x ∈ s → LocalDiffeoAt A B f x

namespace Patch

variable {s : Set A.X} {f : A.X → B.X}

structure Write (s : Set A.X) (f : A.X → B.X) (base : Field B) (a : Field A) (b : Field B) :
    Prop where
  reads : EqOn (gaugePull A f 1 b) a s
  out : EqOn b base (f '' s)ᶜ

lemma write_exists (p : PrismEvaluation.Patch A B s f) (base : Field B) (a : Field A) :
    ∃ b, Write s f base a b := by
  let g : A.X → Circle := 1
  let k (x : s) := gaugePull B (p.localDiffeoAt x x.property).inv
    (g ∘ (p.localDiffeoAt x x.property).inv)⁻¹ a (f x)
  refine ⟨extend (s.domRestrict f) k base, ?_, ?_⟩

  · intro x hx
    exact (gaugePull_inverse (p.localDiffeoAt x hx) (p.localDiffeoAt x hx).left).mpr
      (p.inj.injective.extend_apply k base ⟨x, hx⟩).symm
  · intro y hy
    exact extend_apply' _ _ _ (by rintro ⟨⟨x, hx⟩, e⟩; exact hy ⟨x, hx, e⟩)

variable {base : Field B} {a a' : Field A} {b b' : Field B}

lemma fixed (p : PrismEvaluation.Patch A B s f)
    (h : Write s f base a b) (j : Write s f base a' b')
    {T : Set A.X} (e : EqOn a a' (s \ T)) :
    EqOn b b' (f '' T)ᶜ := by
  intro y hy
  by_cases h' : y ∈ f '' s
  · obtain ⟨x, hx, rfl⟩ := h'
    exact (gaugePull_cancel (p.localDiffeoAt x hx).bij.2).mp
      ((h.reads hx).trans ((e ⟨hx, fun h => hy ⟨x, h, rfl⟩⟩).trans (j.reads hx).symm))
  exact (h.out h').trans (j.out h').symm

lemma unique (p : PrismEvaluation.Patch A B s f)
    (h : Write s f base a b) (j : Write s f base a b') :
    b = b' := by simpa [eqOn_univ] using p.fixed (T := ∅) h j (fun _ _ => rfl)

lemma compact_image (p : PrismEvaluation.Patch A B s f)
    {T : Set A.X} (hc : IsCompact T) (ht : T ⊆ s) :
    IsCompact (f '' T) :=
  hc.image_of_continuousOn (fun _ hx => (p.localDiffeoAt _ (ht hx)).continuous.continuousWithinAt)

variable {h : PhaseMode} {k : ℕ} {P : OpenManifold k} {u : Set P.X}

lemma regular_on_image (p : PrismEvaluation.Patch A B s f) {a : P.X → Field A} {b : P.X → Field B}
    (g : CompatibleFamily h P A u 1 a)
    (e : ∀ t ∈ u, EqOn (gaugePull A f 1 (b t)) (a t) s)
    (t) (ht : t ∈ u) {y} (hy : y ∈ f '' s) :

    FamilyCompatibleAt h P B u 1 b (Prod.fst ⁻¹' u) (t, y) := by
  obtain ⟨x, hx, rfl⟩ := hy
  have q := p.localDiffeoAt x hx
  have m : FiberwiseDiffeoAt P A B (f ∘ Prod.snd) u (t, x) :=
    ⟨ht, (q.smoothAt.comp (A := P.prod A) (f := Prod.snd) (x := (t, x)) smoothAt_snd).smoothGermWithin, q⟩
  refine compatibleAt_rise (L := 1) (G := 1) m (area ht) m.map .refl ?_
  apply (g (t, x) ht).congr (area ht) .rfl
  filter_upwards [self_mem_nhdsWithin,
    continuous_snd.continuousWithinAt.eventually (p.domain.mem_nhds hx)]
      with z hz hx using (e _ hz hx).symm

variable {W : Manifold.Collars.OrientedManifold 4} {K : BallOperations}

lemma profileDeformation {f : A.X → W.X} (p : PrismEvaluation.Patch A W.toOpenManifold s f)
    {a : ℝ → Field A} {T : Set A.X} (hc : IsCompact T) (ht : T ⊆ s)
    (hg : CompatibleFamily h R A (Icc 0 1 : Set ℝ) 1 a)
    (supported : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (a t) (a 0) (s \ T))
    {b b' : GermDiagram K W} (hb : Admissible h 1 b) (dry : Disjoint b.centers (f '' s))
    {base : Field W.toOpenManifold}
    (r : Write s f base (a 0) b.field) (r' : Write s f base (a 1) b'.field)
    (pins : b.labeledGerms = b'.labeledGerms) :
    Motion h 1 b b' := by
  choose c w using fun t => p.write_exists base (a t)
  have fix (t) (ht : t ∈ Icc (0 : ℝ) 1) : EqOn (c t) b.field (f '' T)ᶜ :=
    p.fixed (w t) r (supported t ht)
  have far (t : ℝ) (y) (hy : y ∉ f '' s) :
      uncurry c =ᶠ[fiberNhds (Icc 0 1 : Set ℝ) (t, y)] b.field ∘ Prod.snd := by
    have ny := (p.compact_image hc ht).isClosed.isOpen_compl.mem_nhds
      (show y ∉ f '' T from fun h => hy (image_mono ht h))

    filter_upwards [self_mem_nhdsWithin,
      continuous_snd.continuousWithinAt.eventually ny] with z hz zo using fix _ hz zo
  refine ⟨fun t => ⟨c t, b.labeledGerms⟩,
    GermDiagram.ext (p.unique (w 0) r) rfl, GermDiagram.ext (p.unique (w 1) r') pins, ?_,
    mem_cocompact.mpr ⟨_, p.compact_image hc ht, fun _ hy _ ht => fix _ ht hy⟩⟩
  have old : DiagramFamily h R (Icc 0 1 : Set ℝ) 1 (fun _ => b) := hb.const
  apply diagramFamily_mk
  · exact old.compatibleGerms.congr (fun t _ y hy => far t y (disjoint_left.mp dry hy))
  intro t hu y hy
  by_cases hr : y ∈ f '' s
  · exact p.regular_on_image hg (fun t _ => (w t).reads) t hu hr
  exact (old.phaseCompatible t hu y hy).congr (area hu) .rfl (far t y hr).symm

end Patch

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm
open CupCap Cylinder

variable {Y : Manifold.Collars.OrientedManifold 2} {K : BallOperations}
  {V W : Manifold.Collars.OrientedManifold 4}
variable {h : PhaseMode} {p q : SurfacePoints h Y}
variable {a : SeamNormalization.CylinderTangle p q} {b b' : XY → ℝ}

abbrev rectangle (Y : Manifold.Collars.OrientedManifold 2) (r : ℝ) : Set (extendedDomain Y).X :=
  {z | z.2 ∈ square r}

abbrev Chart (Y : Manifold.Collars.OrientedManifold 2) (W : Manifold.Collars.OrientedManifold 4)
    (r : ℝ) :=
  PrismEvaluation.Patch (extendedDomain Y) W.toOpenManifold (rectangle Y r)

structure ReplaceProfile (r : ℝ) (f : (extendedDomain Y).X → W.X)
    (a : SeamNormalization.CylinderTangle p q) (b : XY → ℝ) (w v : GermDiagram K W) : Prop where
  reads : EqOn (gaugePull (extendedDomain Y) f 1 v.field) (pullFlow a.flat b) (rectangle Y r)
  eq_off_image : EqOn v.field w.field (f '' rectangle Y r)ᶜ
  marks : v.labeledGerms = w.labeledGerms
  disjoint_marks : Disjoint w.centers (f '' rectangle Y r)

namespace ReplaceProfile

variable {r : ℝ} {f : (extendedDomain Y).X → W.X}
variable {w v v' : GermDiagram K W}

lemma profileDeformation (j : ReplaceProfile r f a b w v) (j' : ReplaceProfile r f a b' w v')
    (swing : CompactDeformation (square r) b b')
    (chart : Chart Y W r f) (hv : Admissible h 1 v) :
    Motion h 1 v v' := by
  obtain ⟨c, hc, sc, t, ht, vt, out, rfl, rfl⟩ := swing
  have hg := pullFlow_phaseFamily (.const a.flat) (smoothly_joint ht) (fun u _ => (vt u).reg)
  obtain ⟨L, hL, h⟩ := mem_cocompact.mp a.flat.small
  have dry : Disjoint v.centers (f '' rectangle Y r) := by
    rw [GermDiagram.centers, j.marks]
    exact j.disjoint_marks
  refine Patch.profileDeformation chart (hL.prod hc) (fun _ hz => sc hz.2) hg ?_ hv dry
    ⟨j.reads, j.eq_off_image⟩ ⟨j'.reads, j'.eq_off_image⟩ (j.marks.trans j'.marks.symm)
  intro u _ z hz
  by_cases hy : z.1 ∈ L
  · have hz : z.2 ∉ c := fun m => hz.2 ⟨hy, m⟩
    apply pullParam_germ
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hz] with x hx using out u hx
  exact (pullParam_blank (h hy _)).trans (pullParam_blank (h hy _)).symm

lemma map_injective {f : V.X → W.X} (hf : Injective f) :
    Injective (LabeledGerm.map (K := K) (U := V) W f) := by
  intro i j e
  have : Nonempty V.X := ⟨i.center⟩
  have c := LabeledGerm.map_comp (K := K) (U := V) (V := W) (W := V) f (invFun f)
  rw [(leftInverse_invFun hf).id, LabeledGerm.map_id] at c
  change id i = id j
  rw [c, comp_apply, comp_apply, e]

lemma pull (j : ReplaceProfile r f a b w v)
    {g : V.X → W.X} {k : (extendedDomain Y).X → V.X}
    (sg : ∀ x, SmoothAt V.toOpenManifold W.toOpenManifold g x) (ig : Injective g)
    (chart : Chart Y V r k)
    (eq : EqOn (g ∘ k) f (rectangle Y r))
    {w' v' : GermDiagram K V} {l r' : List (LabeledGerm K W)}
    (bw : Placed g 1 l r' w' w) (bv : Placed g 1 l r' v' v) :
    ReplaceProfile r k a b w' v' where
  reads := by
    rw [← bv.field]
    intro z hz
    refine (pullField_comp (chart.localDiffeoAt z hz).smoothAt (sg _) _).trans ?_
    exact (gaugePull_germ _ (eventually_of_mem (chart.domain.mem_nhds hz) eq) rfl).trans
      (j.reads hz)
  eq_off_image := by
    rw [← bv.field, ← bw.field]
    intro x hx
    apply gaugePull_mono
    exact j.eq_off_image (fun ⟨y, hy, e⟩ => hx ⟨y, hy, ig ((eq hy).trans e)⟩)
  marks := by
    have e := bv.labeledGerms.symm.trans (j.marks.trans bw.labeledGerms)
    exact (map_injective ig).list_map (List.append_cancel_left (List.append_cancel_right e))
  disjoint_marks := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    apply disjoint_right.mp j.disjoint_marks ⟨y, hy, (eq hy).symm⟩
    rw [GermDiagram.centers, bw.labeledGerms, centers_append, centers_append, centers_map]
    exact .inl (.inr ⟨_, hx, rfl⟩)

lemma eq_of_empty_source [IsEmpty Y.X] (j : ReplaceProfile r f a b w v) : v = w :=
  GermDiagram.ext (funext fun _ => j.eq_off_image (fun ⟨y, _, _⟩ => isEmptyElim y.1)) j.marks

end ReplaceProfile

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CupCap Set Function Filter _root_.Topology

lemma peakProfile_hillProfile (s : SmoothCutoff) (d : SeamNormalization.Depth) :
    PeakProfile d.val (d.hillProfile s) where
  pos := d.pos
  even := d.hillProfile_reflect s
  regularProfile := by
    have h := d.hillProfile_span s
    refine ⟨h.smooth.comp contDiff_fst, fun _ => h.mem _, ?_⟩
    rintro ⟨x, y⟩ hx z
    apply h.sub _ hx
    let proj : ℝ → XY := fun x => (x, y)
    have diff := (h.smooth.comp contDiff_fst).differentiable (by simp) (x, y)
    have der : HasDerivAt proj (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    have hd : HasDerivAt ((d.hillProfile s ∘ Prod.fst) ∘ proj) 0 x := by
      simpa [z] using diff.hasFDerivAt.comp_hasDerivAt x der
    exact hd.deriv
  mono := by
    intro x hx y hy le
    rw [d.hillProfile_east s hx, d.hillProfile_east s hy]
    exact neg_le_neg (s.interval_mono _ le)

  high := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (eventually_le_nhds (show |(0:ℝ)| < d.val/3 by simpa using d.pos))]
      with _ using d.hillProfile_center s
  low := by
    intro x hx
    exact d.hillProfile_out s ((show 2*d.val/3 ≤ x by linarith [d.pos]).trans (le_abs_self _))

lemma zeroLocus_hillProfile {e r : ℝ} {g : ℝ → ℝ} {f : XY → ℝ}
    (hr : 0 < r) (pk : PeakProfile e g) (v : PrismEvaluation.RegularProfile f)
    (mono : ∀ x, Antitone (fun y => f (x, y)))
    (lo : ∀ x, f (x, r) = -1) (hi : ∀ x, f (x, 0) = g x) :
    IsPreconnected (ZeroLocus (box hr) f) := by
  refine isPreconnected_of_fibers v.compact_zeroLocus continuous_fst.continuousOn ?_ ?_
  · have image : Prod.fst '' ZeroLocus (box hr) f = {x | x ∈ Icc (-r) r ∧ 0 ≤ g x} := by
      ext x
      constructor
      · rintro ⟨⟨x, t⟩, ⟨⟨hx, ht⟩, z⟩, rfl⟩
        exact ⟨hx, (show f (x, t) = 0 from z) ▸
          (mono x ht.1).trans_eq (hi x)⟩
      · rintro ⟨hx, h⟩
        obtain ⟨t, ht, z⟩ := intermediate_value_Icc' hr.le
          (v.smooth.continuous.comp (continuous_const (y := x) |>.prodMk continuous_id)).continuousOn
          (show 0 ∈ Icc (f (x, r)) (f (x, 0)) by rw [lo, hi]; exact ⟨by norm_num, h⟩)
        exact ⟨(x, t), ⟨⟨hx, ht⟩, z⟩, rfl⟩
    rw [image]
    apply OrdConnected.isPreconnected
    constructor
    rintro x ⟨hx, gx⟩ y ⟨hy, gy⟩ z ⟨xz, zy⟩
    refine ⟨⟨hx.1.trans xz, zy.trans hy.2⟩, ?_⟩
    rcases le_total 0 z with h|h
    · exact gy.trans (pk.mono h (h.trans zy) zy)
    · have nz := neg_nonneg.mpr h
      have le := neg_le_neg xz
      rw [← pk.even]
      exact (gx.trans_eq (pk.even x).symm).trans (pk.mono nz (nz.trans le) le)
  · intro x _
    let S := {t | (x,t) ∈ ZeroLocus (box hr) f}
    have i : ZeroLocus (box hr) f ∩ Prod.fst ⁻¹' {x} = (x,·) '' S := by
      ext ⟨_, t⟩
      exact ⟨fun ⟨m,h⟩ => by cases (show _ = x from h); exact ⟨t,m,rfl⟩,
        by rintro ⟨t,m,e⟩; cases e; exact ⟨m,rfl⟩⟩
    rw [i]
    refine IsPreconnected.image ?_ _ (continuous_const.prodMk continuous_id).continuousOn
    apply OrdConnected.isPreconnected
    constructor
    rintro t ⟨⟨hx, ht⟩, zt⟩ u ⟨⟨-, hu⟩, zu⟩ l ⟨tl, lu⟩
    exact ⟨⟨hx, ht.1.trans tl, lu.trans hu.2⟩,
      le_antisymm ((mono x tl).trans_eq zt)
        (le_trans (le_of_eq (show f (x, u) = 0 from zu).symm) (mono x lu))⟩

def rescaleTime (k : ℝ) (b : XY → ℝ) (z : XY) :=
  b (z.1, 1-2*z.2/k)

variable {s : SmoothCutoff} {d : SeamNormalization.Depth} {b : XY → ℝ}
variable {k r : ℝ}

lemma bottom_rescaleTime (h : SeamNormalization.SweepLift s d b) (x) :
    rescaleTime k b (x, 0) = d.hillProfile s x := by
  simpa [rescaleTime] using h.high x

lemma top_rescaleTime (h : SeamNormalization.SweepLift s d b) (hk : 0 < k) (x) {y} (hy : k ≤ y) :
    rescaleTime k b (x, y) = -1 := by
  have t : 1-2*y/k ≤ -1 := by
    have : 2 ≤ 2*y/k := (le_div_iff₀ hk).mpr (by linarith)
    linarith
  exact le_antisymm ((h.flow.mono x t).trans_eq (h.low x)) (h.flow.mem _).1

open scoped ContDiff

lemma regularProfile_rescaleTime (h : SeamNormalization.SweepLift s d b) (hk : 0 < k) :
    PrismEvaluation.RegularProfile (rescaleTime k b) := by
  let g : XY → XY := fun z => (z.1, 1-2*z.2/k)
  have g_smooth : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have sm := h.flow.smooth.comp g_smooth
  refine ⟨sm, fun z => h.flow.mem (g z), ?_⟩
  let l : XY → XY := fun z => (z.1, (1-z.2)*k/2)
  have dl : Differentiable ℝ l := by unfold l; fun_prop
  have gl z : g (l z) = z := by
    refine Prod.ext rfl ?_; dsimp [g, l]; field_simp; ring

  have lg z : l (g z) = z := by
    refine Prod.ext rfl ?_; dsimp [g, l]; field_simp; ring
  intro z hz e
  apply h.flow.sub (g z) hz
  have eq : (b ∘ g) ∘ l = b := by ext t; simp [gl]
  conv_lhs => lhs; rw [← eq]
  rw [fderiv_comp _ (sm.differentiable (by simp) _) (dl _), lg]
  change fderiv ℝ (b ∘ g) z = 0 at e
  rw [e]
  rfl

lemma archProfile_rescaleTime (h : SeamNormalization.SweepLift s d b) (hr : 0 < r) (hd : d.val < r)
    (hk : k ∈ Ioo 0 r) : ArchProfile (box hr) (rescaleTime k b) where
  toRegularProfile := regularProfile_rescaleTime h hk.1
  left := ⟨-d.val, neg_lt_neg hd, fun x y hx => h.out
    (by linarith [neg_le_abs x,d.pos]) _⟩
  right := ⟨d.val, hd, fun x y hx => h.out
    (by linarith [le_abs_self x,d.pos]) _⟩
  bottom := by
    obtain ⟨c, lt, C⟩ := h.flow.collar
    refine ⟨(1-c)*k/2, half_pos (mul_pos (sub_pos.mpr lt) hk.1), ?_⟩
    intro x y hy
    have le : 2*y/k ≤ 1-c := (div_le_iff₀ hk.1).mpr (by linarith)
    exact ((C x (1-2*y/k)).2 (by linarith)).trans
      ((h.high _).trans (bottom_rescaleTime h _).symm)
  top := ⟨k, hk.2, fun _ _ => top_rescaleTime h hk.1 _⟩
  exists_zero_bottom := by
    obtain ⟨x, _, hx⟩ := (peakProfile_hillProfile s d).exists_zero
    exact ⟨x, (bottom_rescaleTime h x).trans hx⟩
  zeroLocus := zeroLocus_hillProfile hr (peakProfile_hillProfile s d) (regularProfile_rescaleTime h hk.1)
    (fun x _ _ lt => h.flow.mono x (sub_le_sub_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lt (by norm_num)) hk.1.le) _))
    (fun x => top_rescaleTime h hk.1 x hk.2.le) (bottom_rescaleTime h)

lemma rescaleTime_compactDeformation (h : SeamNormalization.SweepLift s d b) {F : CornerChart}
    (field : F.Field r d.val)
    (hk : k ∈ Ioo 0 r) :
    CompactDeformation (square r) (rescaleTime k b) (F.lift (d.hillProfile s)) :=
  (archProfile_rescaleTime h field.pos (field.le.trans_lt (half_lt_self field.pos))
      hk).compactDeformation
    (CornerChart.archProfile (peakProfile_hillProfile s d) field)
    (fun _ => (bottom_rescaleTime h _).trans
      (F.lift_floor (z := (_, 0)) le_rfl).symm)

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm CylinderMovie
  BoundaryAction
open _root_.OAI.Geometry.Skein.CupCap hiding field
open Cylinder _root_.Manifold
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {p q : SurfacePoints h Y}

variable (a : SeamNormalization.CylinderTangle p q) {b : XY → ℝ}

lemma draw_low (hb : ContDiff ℝ ∞ b) {z : Y.X × XY}
    (hz : b z.2 ≤ -1) :
    pullFlow a.flat b z = gaugePull (extendedDomain Y) Prod.fst 1 (boundaryOfBeads p).field z :=
  pullParam_constantDecoration (smooth_pair hb) (fun _ => a.flat.west _ hz)

lemma SmoothProbe.draw_framePhase {e : PointedManifold} (z : SmoothProbe e (extendedDomain Y))
    (hb : ContDiff ℝ ∞ b) :
    z.pullbackAt (pullFlow a.flat b) =
      (z.via (smoothAt_prodMap_id (smooth_pair hb))).pullbackAt a.flat.field :=
  z.pullbackAt_comp _ _

variable {a}
variable {W : Manifold.Collars.CompactPiece 3}

def seamChart (σ : Seam (boundarySite h W) Y) (z : Y.X × XY) : W.toCollaredPiece.inside.X :=
  W.toCollaredPiece.body.innerCollar (σ.band.f (z.1, PrismEvaluation.toBand z.2.1),
      toOpenTime z.2.2)

variable (σ : Seam (boundarySite h W) Y)

lemma chart_seamChart {r} (hr : r ≤ 1) :
    Chart Y (Interior W) r (seamChart σ) where
  domain := square_open.preimage continuous_snd
  inj := by
    intro x hx y hy e
    have hx := square_mono hr hx
    have hy := square_mono hr hy
    obtain ⟨e, f⟩ := Prod.mk.inj (rise_injective W e)
    obtain ⟨p, q⟩ := Prod.mk.inj (σ.band.inj e)
    exact Prod.ext p (Prod.ext (proj_inj _ hx.1 hy.1 q) (proj_inj _ hx.2 hy.2 f))
  localDiffeoAt z hz := by
    have hz := square_mono hr hz
    have g := (localDiffeoAt_b' hz.1).prod (localDiffeoAt_p' hz.2)
    have i :=
      (localDiffeoAt_id (A := Y.toOpenManifold) (x := z.1)).prod
        (g.comp (localDiffeoAt_flat_prod z.2))
    have j (x) :
        LocalDiffeoAt (Y.toOpenManifold.prod (openBand.prod openUnitInterval))
          ((TangleCategory.cylinder Y).prod openUnitInterval)
        (fun z => ((z.1, z.2.1), z.2.2)) x :=
      localDiffeoAt_diffeo (B := (TangleCategory.cylinder Y).prod openUnitInterval)
        (Diffeomorph.prodAssoc Y.atlas.I bandAtlas.I unitIntervalAtlas.I _ _ _ _).symm x
    have k (x) :
        LocalDiffeoAt ((TangleCategory.cylinder Y).prod openUnitInterval)
          (CollarDomain W.toCollaredPiece)
        (Prod.map σ.band.f id) x := (SeamNormalization.band_here' σ x.1).prod localDiffeoAt_id
    exact (strip_here W.toCollaredPiece _).comp ((k _).comp ((j _).comp i))

lemma high_seamChart (z) :
    W.toCollaredPiece.interiorDepth (seamChart σ z) = (toOpenTime z.2.2).val :=
  W.toCollaredPiece.interiorDepth_innerCollar ..

variable {σ} {r k : OpenUnit}
variable {x y : EnhancedSewing.PhasedTangle (boundarySite h W)} {w : Sheet K x} {v : Sheet K y}

lemma dry_seamChart (σ : Seam (boundarySite h W) Y) (hw : CollaredThrough w r) :
    Disjoint w.val.centers (seamChart σ '' rectangle Y r.val) := by
  apply hw.disj.symm.mono_right
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_wall_iff, high_seamChart, pos_val (square_mono r.2.2.le hz).2]
  exact hz.2.2

namespace SmoothProbe

variable {e : PointedManifold}

abbrev depth (z : SmoothProbe e (extendedDomain Y)) (hz : z.imagePoint.2 ∈ square 1) :=
  z.snd.vertical.via (localDiffeoAt_p' hz.2).smoothAt

abbrev along (z : SmoothProbe e (extendedDomain Y)) (hz : z.imagePoint.2 ∈ square 1) :=
  z.fst.pair (z.snd.horizontal.via (localDiffeoAt_b' hz.1).smoothAt)

abbrev toSeamChart (σ : Seam (boundarySite h W) Y) (z : SmoothProbe e (extendedDomain Y))
    (hz : z.imagePoint.2 ∈ square 1) :=
  z.via ((chart_seamChart σ le_rfl).localDiffeoAt _ hz).smoothAt

lemma framePhase_wallP (hw : CollaredThrough w r) (hx : SeamNormalization.ProductNearSeam σ p r.val
      (decoratedTangle x))
    (z : SmoothProbe e (extendedDomain Y)) (hz : z.imagePoint.2 ∈ square r.val) :
    (z.toSeamChart σ (square_mono r.2.2.le hz)).pullbackAt w.val.field =
      z.fst.pullbackAt (boundaryOfBeads p).field := by

  have h₀ := square_mono r.2.2.le hz
  let U := z.along h₀
  let V : SmoothProbe e (CollarDomain W.toCollaredPiece) :=
    (U.via (SeamNormalization.band_here' σ _).smoothAt).pair (z.depth h₀)
  have hu : |U.imagePoint.2.val| < r.val :=
    (congrArg abs (band_val h₀.1)).trans_lt (abs_lt.mpr hz.1)
  have hd : V.imagePoint.2 < r := (pos_val h₀.2).trans_lt hz.2.2
  exact (V.edge ((hw.get hd.le).1 _)).trans
    (U.across (SeamNormalization.band_here' σ _).smoothAt smoothAt_fst (hx _ hu))

private lemma rescaleTime_tick {k t : OpenUnit} :
    1 - 2 * (CollarContraction.pull k t).val / k.val = bandTime t := by
  have := k.2.1
  dsimp [CollarContraction.pull, bandTime]
  field_simp; ring

private lemma rescaleTime_sm (k : ℝ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (rescaleTime k b) :=
  hb.comp (f := fun z : XY => (z.1, 1-2*z.2/k)) (by fun_prop)

private lemma render_rescaleTime (hb : ContDiff ℝ ∞ b)
    (z : SmoothProbe e (extendedDomain Y)) (hz : z.imagePoint.2 ∈ square 1)
    (T : SmoothProbe e openUnitInterval) (k : OpenUnit)
    (eq : CollarContraction.pull k ∘ T.f =ᶠ[𝓝 e.base] (z.depth hz).f) :
    ((z.along hz).pair T).pullbackAt (SeamNormalization.render a b) = z.pullbackAt
      (pullFlow a.flat (rescaleTime k.val b)) := by
  rw [SeamNormalization.render_eq a hb, SmoothProbe.draw_framePhase a z (rescaleTime_sm _ hb),
    SmoothProbe.pullbackAt_comp _ (SeamNormalization.foldSpace_smoothAt hb)]
  apply germ
  filter_upwards [eq, z.snd.tendsto_base.eventually (square_open.mem_nhds hz)]
    with y eq hy
  refine Prod.ext rfl (congrArg b ?_)
  have e : (CollarContraction.pull k (T.f y)).val = (z.f y).2.2 :=
    (congrArg Subtype.val eq).trans (pos_val hy.2)
  exact Prod.ext (band_val hy.1) ((rescaleTime_tick (k := k)).symm.trans (by rw [e]))

private lemma inside_wall {F : Movie K (decoratedTangle x) (decoratedTangle y)}
    (hb : ContDiff ℝ ∞ b)
    (hr : SeamNormalization.HasProfile σ r.val a b F.val.field)
    (i : Inserted k F w v)
    (z : SmoothProbe e (extendedDomain Y)) (hz : z.imagePoint.2 ∈ square r.val)
    (hk : z.imagePoint.2.2 < k.val) :
    (z.toSeamChart σ (square_mono r.2.2.le hz)).pullbackAt v.val.field =
      z.pullbackAt (pullFlow a.flat (rescaleTime k.val b)) := by
  have h₀ := square_mono r.2.2.le hz
  have hd : (z.depth h₀).imagePoint < k := (pos_val h₀.2).trans_lt hk
  obtain ⟨t, et⟩ := (CollarContraction.range_pull k).ge hd
  obtain ⟨T, -, eq⟩ := (z.depth h₀).lift ((CollarContraction.negative k).regular t) et
  let U := z.along h₀
  let G := U.pair T
  have sm (u) :
      SmoothAt ((TangleCategory.cylinder Y).prod openUnitInterval) (CollarDomain W.toCollaredPiece)
      (Prod.map σ.band.f id) u := ((SeamNormalization.band_here' σ u.1).prod localDiffeoAt_id).smoothAt
  let V := G.via (sm _)
  have hu : |U.imagePoint.2.val| < r.val :=
    (congrArg abs (band_val h₀.1)).trans_lt (abs_lt.mpr hz.1)
  calc
    _ = (V.via (wall_here W k _).smoothAt).pullbackAt v.val.field := by
      apply germ
      filter_upwards [eq] with y e
      exact congrArg W.toCollaredPiece.body.innerCollar (Prod.ext rfl e.symm)

    _ = V.pullbackAt F.val.field :=
      V.read_eq _ (congrFun i.frameData _)
    _ = G.pullbackAt (SeamNormalization.render a b) :=
      G.read_eq (sm _) (hr _ hu _)
    _ = _ := z.render_rescaleTime hb _ _ _ eq

lemma wall_rescaleTime {F : Movie K (decoratedTangle x) (decoratedTangle y)}
    {s : SmoothCutoff} {d : SeamNormalization.Depth}
    (hw : CollaredThrough w r) (hx : SeamNormalization.ProductNearSeam σ p r.val
        (decoratedTangle x))
    (hb : SeamNormalization.SweepLift s d b)
    (hr : SeamNormalization.HasProfile σ r.val a b F.val.field)
    (i : Inserted k F w v)
    (z : SmoothProbe e (extendedDomain Y)) (hz : z.imagePoint.2 ∈ square r.val) :
    (z.toSeamChart σ (square_mono r.2.2.le hz)).pullbackAt v.val.field =
      z.pullbackAt (pullFlow a.flat (rescaleTime k.val b)) := by
  rcases lt_or_ge z.imagePoint.2.2 k.val with hk|hk
  · exact z.inside_wall hb.flow.smooth hr i hz hk
  have h₀ := square_mono r.2.2.le hz
  have ny : seamChart σ z.imagePoint ∉ range (reversedCollar W k) := by
    rw [mem_wall_iff, high_seamChart, pos_val h₀.2]
    exact not_lt_of_ge hk
  rw [(z.toSeamChart σ h₀).change (i.out ny), z.framePhase_wallP hw hx hz]
  exact z.read_eq smoothAt_fst (draw_low a (rescaleTime_sm _ hb.flow.smooth)
    (top_rescaleTime hb k.2.1 _ hk).le).symm

end SmoothProbe

lemma wall_replaceProfile {F : Movie K (decoratedTangle x) (decoratedTangle y)}
    {s : SmoothCutoff} {d : SeamNormalization.Depth}
    (hw : CollaredThrough w r) (hx : SeamNormalization.ProductNearSeam σ p r.val
        (decoratedTangle x))
    (hb : SeamNormalization.SweepLift s d b) (hd : d.val ≤ r.val)
    (hF : SeamNormalization.SeamMovie σ a d b F)
    (hk : k ≤ r)
    (i : Inserted k F w v) :
    ReplaceProfile r.val (seamChart σ) a (rescaleTime k.val b) w.val v.val where
  marks := by rw [i.pins,hF.marks]; rfl
  disjoint_marks := dry_seamChart _ hw
  reads := fun z hz =>
    ((SmoothProbe.self (extendedDomain Y) z).wall_rescaleTime hw hx hb (hF.extend hb hx) i hz).trans
      (SmoothProbe.self_framePhase _ _)
  eq_off_image := by
    intro z nz
    by_cases n : z ∈ range (reversedCollar W k)
    · obtain ⟨⟨z, t⟩, rfl⟩ := n
      apply (cancel (wall_here _ _ _)).mp
      refine (congrFun i.frameData _).trans ((hF.out _ ?_ t).trans
          (congrFun i.collaredThrough.frameData.symm _))
      rintro ⟨⟨y, x⟩, hx, rfl⟩
      let v := CollarContraction.pull k t
      apply nz
      refine ⟨(y, (x.val, v.val)), ⟨abs_lt.mp (lt_of_lt_of_le hx hd),
        v.2.1, show v < r from (CollarContraction.pull_lt ..).trans_le hk⟩, ?_⟩
      have bx : PrismEvaluation.toBand x.val = x := Subtype.ext (band_val x.2)
      have pv : toOpenTime v.val = v := Subtype.ext (pos_val v.2)
      dsimp only [seamChart]
      rw [bx, pv]
      rfl
    exact i.out n

end

end OAI.Geometry.Skein.PrismEvaluation
