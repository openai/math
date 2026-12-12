import OAI.Geometry.Manifold.Collars.IntersectingCuts
import OAI.Geometry.Skein.VacuumPlacement.Categories

/-!
Compressions and disjoint placements give the Beck–Chevalley comparison for flanking embeddings.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open OAI.CategoryTheory.BigradedDG.Morita.Pointed

section algebra
variable {X Y U W M : PointedCategory}

def RestrictedComparison (a : PointedFunctor X Y) (c : PointedFunctor Y W)
    (i : PointedFunctor Y U) (j : PointedFunctor U M) (k : PointedFunctor W M) : Prop :=
  ∀ {B T : PointedCategory} (base : PointedFunctor B Y)
    (p : PointedFunctor T B) (f : PointedFunctor T X),
    base.FullyFaithful → p.EssentiallySurjective → f.Generates → p ≫ᵥ base = f ≫ᵥ a →
    ∀ (A : CategoryTheory.BigradedDG.Morita.DGAlgebra) (free : PointedFunctor (alg A) W),
      free.kernel ≫ᶜ (base ≫ᵥ c).rightAdjoint ≫ᶜ (base ≫ᵥ i).kernel =
        free.kernel ≫ᶜ k.kernel ≫ᶜ j.rightAdjoint

private lemma anchor {T B : PointedCategory} {incl : PointedFunctor X Y} {base : PointedFunctor B Y}
    {p : PointedFunctor T B} {l : PointedFunctor T X}
    (hi : incl.FullyFaithful) (hb : base.FullyFaithful) (hp : p.EssentiallySurjective)
      (hl : l.Generates)
    (e : p ≫ᵥ base = l ≫ᵥ incl) :
    ∃ r : PointedFunctor B X, r.IsMoritaEquivalence ∧ r ≫ᵥ incl = base := by
  have t (b : B) : ∃ x y, incl.Represents x y ∧ base.Represents b y := by
    obtain ⟨t, h⟩ := hp b
    obtain ⟨x, hx⟩ := l.representable t
    obtain ⟨y, hy⟩ := incl.representable x
    exact ⟨x, y, hy, h.compose_iff.mp (by rw [← PointedFunctor.kernel_compose, e]; exact hx.compose hy)⟩
  let r := hi.lift base t
  have sq : r ≫ᵥ incl = base := hi.lift_compose base t
  have cone : p ≫ᵥ r = l := hi.cancel (by rw [PointedFunctor.assoc, sq, e])
  exact ⟨r, ⟨hi.compose_iff.mp (sq.symm ▸ hb), hp.generates.compose_iff.mp (cone.symm ▸ hl)⟩, sq⟩

lemma pull_vac {w : PointedFunctor X Y} (h : w.FullyFaithful)
    {A : CategoryTheory.BigradedDG.Morita.DGAlgebra} (f : PointedFunctor (alg A) Y) :
    ∃ g : PointedFunctor (alg A) X, g ≫ᵥ w = f :=
  ⟨_, h.lift_compose f (fun | () => ⟨X.basepoint, Y.basepoint, w.represents_basepoint, f.represents_basepoint⟩)⟩

/-- Removing both image restrictions. -/
lemma restrictedComparison_restricted {Y' W' : PointedCategory}
    {a : PointedFunctor X Y} {c : PointedFunctor Y W}
    {i : PointedFunctor Y U} {j : PointedFunctor U M} {k : PointedFunctor W M}
    {a' : PointedFunctor X Y'} {y : PointedFunctor Y' Y}
    {c' : PointedFunctor Y' W'} {w : PointedFunctor W' W}
    (ha : a'.Generates) (hy : y.FullyFaithful) (hw : w.FullyFaithful)
    (ea : a' ≫ᵥ y = a)
    (ec : c' ≫ᵥ w = y ≫ᵥ c)
    (bc : c'.rightAdjoint ≫ᶜ (y ≫ᵥ i).kernel =
      (w ≫ᵥ k).kernel ≫ᶜ j.rightAdjoint) :
    RestrictedComparison a c i j k := by
  intro B T base p f hb hp hf cone A free
  obtain ⟨r, h, e⟩ := anchor hy hb hp (hf.compose ha)
    (by rw [PointedFunctor.assoc, ea, cone])
  obtain ⟨g, e'⟩ := pull_vac hw free
  rw [← e', ← e, PointedFunctor.assoc r, ← ec, PointedFunctor.assoc r]
  rw [PointedFunctor.rightAdjoint_compose, PointedFunctor.rightAdjoint_compose,
      PointedFunctor.kernel_compose, PointedFunctor.kernel_compose r]
  simp only [KernelClass.assoc]
  rw [← KernelClass.assoc w.kernel, hw.kernel_rightAdjoint, KernelClass.unit_compose,
      ← KernelClass.assoc r.rightAdjoint, h.rightAdjoint_kernel, KernelClass.unit_compose, bc,
      PointedFunctor.kernel_compose, KernelClass.assoc]

end algebra

open Skein.EnhancedSewing Manifold.Collars.InteriorCuts

variable (R : PhasedCategories) (h : PhaseMode)

/-- Chamber with its vacuum. -/
abbrev pointedCategory (M : Manifold.Collars.CollaredPiece 2) : PointedCategory :=
  atObject (R.emptyBoundaryCategory h M) emptyTangle

def pushforward (M N : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    PointedFunctor (pointedCategory R h M) (pointedCategory R h N) :=
  PointedFunctor.of _ _ (R.unaryPlacementAction h M N p) (R.emptyBoundaryOps.unary_empty ..)

lemma pushforward_sends (M N : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) (x) :
    (pushforward R h M N p).Represents x ((R.emptyBoundaryOps.one h M N p).obj x) :=
  PointedFunctor.represents_of ..

lemma pushforward_onBasepointEnd (M N : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (pushforward R h M N p).onBasepointEnd = (R.post h M N p).algebraClass :=
  PointedFunctor.onBasepointEnd_of ..

def binaryPushforward (M N K : Manifold.Collars.CollaredPiece 2)
    (p : Skein.TangleCategory.SplitPlace M.inside N.inside K.inside) :
    PointedFunctor ((pointedCategory R h M).tensor (pointedCategory R h N))
      (pointedCategory R h K) :=
  PointedFunctor.of _ _ (R.binaryOp (R.emptyBoundaryOps.binaryOp h M N K p))
    (R.emptyBoundaryOps.binary_empty ..)

lemma binaryPushforward_sends (M N K : Manifold.Collars.CollaredPiece 2)
    (p : Skein.TangleCategory.SplitPlace M.inside N.inside K.inside) (x y) :
    (binaryPushforward R h M N K p).Represents (x, y) ((R.emptyBoundaryOps.binaryOp h M N K p).obj x
        y) :=
  PointedFunctor.represents_of ..

structure OverlapLaws : Prop where
  cylinderCover_baseChange (P : Manifold.Collars.OrientedManifold 2) (M : Manifold.Collars.CollaredPiece 2) (L : CylinderCover P M.inside) :
    (pushforward R h L.X.withoutBoundary P.cylinder L.xz).rightAdjoint ≫ᶜ
      (pushforward R h L.X.withoutBoundary P.cylinder L.xu).kernel =
    (pushforward R h P.cylinder M L.zm).kernel ≫ᶜ
      (pushforward R h P.cylinder M L.um).rightAdjoint
  cylinderGluing_comparison {P Y : Manifold.Collars.OrientedManifold 2} {c : OpenCollar Y.toOpenManifold (slab P)} {b : SplitCylinder P Y c}
    (M : Manifold.Collars.CollaredPiece 2) (T : CylinderGluing b M.inside) :
    RestrictedComparison (pushforward R h T.X.withoutBoundary b.R.withoutBoundary T.xr)
      (pushforward R h b.R.withoutBoundary T.V.withoutBoundary T.rv)
      (pushforward R h b.R.withoutBoundary P.cylinder b.into)
      (pushforward R h P.cylinder M T.um)
      (pushforward R h T.V.withoutBoundary M T.vm)

def flanking {Y : Manifold.Collars.OrientedManifold 2} {M U V : Manifold.Collars.OrientedManifold 3}
    (s : SeparatingCut Y M U V)
    (p : Manifold.Collars.OrientedEmbedding (slab Y) U)
    (q : Manifold.Collars.OrientedEmbedding (slab Y) V) : Prop :=
  (∀ y w, ∃ t, p.f (y, w) = s.openCollarW.innerCollar (y, t) ∧ t.val = (1-w.val)/4) ∧
  (∀ y w, ∃ t, q.f (y, w) = s.openCollarE.innerCollar (y, t) ∧ t.val = (1+w.val)/4)

def FlankingBC : Prop :=
  ∀ (Y : Manifold.Collars.OrientedManifold 2) (M U V : Manifold.Collars.CollaredPiece 2)
    (s : SeparatingCut Y M.inside U.inside V.inside)
    (p : Manifold.Collars.OrientedEmbedding (slab Y) U.inside)
      (q : Manifold.Collars.OrientedEmbedding (slab Y) V.inside),
    flanking s p q →
    (pushforward R h Y.cylinder U p).rightAdjoint ≫ᶜ
        (pushforward R h Y.cylinder V q).kernel =
      (pushforward R h U M s.west).kernel ≫ᶜ
        (pushforward R h V M s.east).rightAdjoint

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open Manifold.Gluing Manifold.Cutting
open Set Function
open Manifold.Collars.InteriorCuts Skein.FramedFamily

variable {Y : Manifold.Collars.OrientedManifold 2} {M U V : Manifold.Collars.OrientedManifold 3}

private lemma unaryFamily_profile :
    ∃ a : Manifold.Collars.IncreasingDiffeo, a (-1) = -1 ∧ a 1 = 1 ∧
      (∀ x, 3/4 ≤ |x| → a x = x) ∧
      (∀ x, 0 ≤ x → x ≤ 1/2 → a x = x - 1/2) := by
  obtain ⟨p, l, u⟩ :=
    Manifold.Collars.IncreasingDiffeo.refl.splice' (Manifold.Collars.IncreasingDiffeo.translate
        (-(1/2)))
    (show (-(3/4) : ℝ) < 0 by norm_num)
    (show (-(3/4) : ℝ) < 0 + -(1/2) by norm_num)
  obtain ⟨a, e, t⟩ :=
    p.splice' Manifold.Collars.IncreasingDiffeo.refl (show (1/2 : ℝ) < 3/4 by norm_num)
    (by rw [u _ (by norm_num)]
        exact (show (1/2 : ℝ) + -(1/2) < 3/4 by norm_num))
  have f (x) (h : 3/4 ≤ |x|) : a x = x := by
    rcases le_total 0 x with hx|hx
    · exact t x (by rwa [abs_of_nonneg hx] at h)
    rw [abs_of_nonpos hx] at h
    exact (e x (by linarith)).trans (l x (by linarith))
  exact ⟨a, f _ (by norm_num), f _ (by norm_num), f,
    fun x hx kx => (e x kx).trans (u x hx)⟩

private lemma exists_isotopy_on_band (s : OrientedBicollar Y M) :
    ∃ (d : Isotopy M.toOpenManifold) (g : Band → Band),
      (∀ z, z ∉ range s.band.f → d.f 1 z = z) ∧
      (∀ y t, d.f 1 (s.band.f (y, t)) = s.band.f (y, g t)) ∧
      (∀ t, 0 ≤ t.val → t.val ≤ 1/2 → (g t).val = t.val - 1/2) ∧
      Surjective g ∧
      (∀ t, 0 < t.val ↔ -(1/2) < (g t).val) := by
  obtain ⟨a, l, r, edge, mid⟩ := unaryFamily_profile
  let b := ProfileIsotopy.band a l.ge r.le
  let p := (Isotopy.constant Y.toOpenManifold).prod b
  have support : ∃ m, IsClosed (s.band.f '' m) ∧ ∀ t x, x ∉ m → p.f t x = x :=
    ⟨_, s.proper ⟨3/4, by constructor <;> norm_num⟩, fun t x hx =>
      Prod.ext rfl (Subtype.ext (ProfileIsotopy.fixed _ _ (edge _ (le_of_not_ge hx))))⟩
  let d := p.extend s.band.preservesOrientation.regular s.band.inj support
  have e (w : Band) : (b.f 1 w).val = a w.val := ProfileIsotopy.finish ..
  refine ⟨d, b.f 1, (fun _ k => p.outward_extend _ _ _ 1 k),
    (fun y t => p.in_extend _ _ _ _ (y, t)),
    (fun t u v => (e t).trans (mid _ u v)), ?_, ?_⟩
  · intro w
    obtain ⟨x, hx⟩ := a.onto w.val
    have l' : -1 < x := a.strict.lt_iff_lt.mp (by rw [l, hx]; exact w.2.1)
    have r' : x < 1 := a.strict.lt_iff_lt.mp (by rw [hx, r]; exact w.2.2)
    exact ⟨⟨x, l', r'⟩, Subtype.ext ((e _).trans hx)⟩
  · intro t
    rw [e, ← a.strict.lt_iff_lt (a := (0 : ℝ)), mid 0 le_rfl (by norm_num), zero_sub]

private lemma apron (c : OpenCollar Y.toOpenManifold U) (p : Manifold.Collars.OrientedEmbedding
      (slab Y) U) (b : Bool)
    (slot : ∀ y w, ∃ t, p.f (y, w) = c.innerCollar (y, t) ∧
      t.val = (1 + closedOnSideSign b w.val)/4) :
    ClosedOnSide b p := by
  intro d
  let δ : Half := ⟨(1+d.val)/4, by constructor <;> linarith [d.2.1, d.2.2]⟩
  convert c.proper δ using 1
  ext x
  constructor
  · rintro ⟨⟨y, w⟩, h, rfl⟩
    obtain ⟨t, e, v⟩ := slot y w
    have k : t.val ≤ δ.val := by
      change closedOnSideSign b w.val ≤ d.val at h
      rw [v]
      change _ ≤ (1+d.val)/4
      linarith
    exact ⟨(y, t), k, e.symm⟩
  · rintro ⟨⟨y, t⟩, h, rfl⟩
    change t.val ≤ (1+d.val)/4 at h
    obtain ⟨w, g⟩ : ∃ w : Band, closedOnSideSign b w.val = 4*t.val - 1 := by
      cases b with
      | false =>
        exact ⟨⟨-(4*t.val - 1), by constructor <;> linarith [d.2.2, t.2.1]⟩, neg_neg _⟩
      | true =>
        exact ⟨⟨4*t.val - 1, by constructor <;> linarith [d.2.2, t.2.1]⟩, rfl⟩
    obtain ⟨t', e, v⟩ := slot y w
    obtain rfl : t' = t := Subtype.ext (by linarith)
    exact ⟨(y, w), show closedOnSideSign _ _ ≤ _ from by linarith, e⟩

variable (s : SeparatingCut Y M U V)

private lemma sides_range (y : Y.X) (w : Band) :
    (s.band.f (y, w) ∈ range s.west.f ↔ w.val < 0) ∧
      (s.band.f (y, w) ∈ range s.east.f ↔ 0 < w.val) := by
  rcases lt_trichotomy w.val 0 with h|h|h
  · let t : OpenUnit := ⟨-w.val, by constructor <;> linarith [w.2.1]⟩
    have west : s.band.f (y, w) ∈ range s.west.f :=
      ⟨_, (s.meetW (y, t)).trans (congrArg s.band.f
        (Prod.ext rfl (Subtype.ext (neg_neg _))))⟩
    exact ⟨iff_of_true west h, iff_of_false (disjoint_left.mp s.disj west) (not_lt_of_ge h.le)⟩
  · obtain rfl : w = 0 := Subtype.ext h
    have away : s.band.f (y, 0) ∉ range s.west.f ∪ range s.east.f := by
      rw [s.cover]
      exact fun e => e ⟨y, rfl⟩
    exact ⟨iff_of_false (fun e => away (.inl e)) (lt_irrefl _),
      iff_of_false (fun e => away (.inr e)) (lt_irrefl _)⟩
  · have east : s.band.f (y, w) ∈ range s.east.f :=
      ⟨_, s.meetE (y, ⟨w.val, h, w.2.2⟩)⟩
    exact ⟨iff_of_false (disjoint_left.mp s.disj.symm east) (not_lt_of_ge h.le),
      iff_of_true east h⟩

theorem flanking_overlap (p : Manifold.Collars.OrientedEmbedding (slab Y) U)
    (q : Manifold.Collars.OrientedEmbedding (slab Y) V)
    (h : flanking s p q) :
    ∃ d : Isotopy M.toOpenManifold, Overlap q p (s.east.comp (d.place 1)) s.west := by
  obtain ⟨d, g, off, onBand, mid, surj, pos⟩ := exists_isotopy_on_band s.toOrientedBicollar
  let r := s.east.comp (d.place 1)
  have in_r (z) : d.f 1 z ∈ range r.f ↔ z ∈ range s.east.f :=
    ⟨fun ⟨v, e⟩ => ⟨v, d.inj 1 e⟩, fun ⟨v, e⟩ => ⟨v, congrArg (d.f 1) e⟩⟩
  have center (y w) : s.band.f (y, w) ∈ range r.f ↔ -(1/2) < w.val := by
    obtain ⟨t, rfl⟩ := surj w
    rw [← onBand y t, in_r, (sides_range s y t).2, pos]
  have edge (z) (hz : z ∉ range s.band.f) :
      z ∈ range r.f ↔ z ∈ range s.east.f := by
    have e := in_r z
    rwa [off z hz] at e

  have square : q.comp r = p.comp s.west := by
    apply Manifold.Collars.OrientedEmbedding.ext_fun
    funext ⟨y, w⟩
    obtain ⟨t, e, v⟩ := h.2 y w
    obtain ⟨u, e', v'⟩ := h.1 y w
    change d.f 1 (s.east.f (q.f _)) = s.west.f (p.f _)
    rw [e, e', s.meetE, s.meetW]

    let T : Band := ⟨t.val, by constructor <;> linarith [t.2.1, t.2.2]⟩
    change d.f 1 (s.band.f (y, T)) = _
    rw [onBand]
    apply congrArg s.band.f
    refine Prod.ext rfl (Subtype.ext ?_)
    change (g T).val = -u.val
    have z : T.val = t.val := rfl
    rw [mid T (by linarith [w.2.1]) (by linarith [w.2.2])]
    linarith

  refine ⟨d, square, ?_, ?_, apron s.openCollarE q true h.2, apron s.openCollarW p false h.1⟩
  · apply eq_univ_of_forall
    intro z
    rw [mem_union]
    by_cases hz : z ∈ range s.band.f
    · obtain ⟨⟨y, w⟩, rfl⟩ := hz
      rw [center y w, (sides_range s y w).1]
      exact or_iff_not_imp_right.mpr (by intro; linarith)
    · rw [edge z hz, or_comm, ← mem_union, s.cover]
      exact fun ⟨y, e⟩ => hz ⟨(y, 0), e⟩
  · rw [square]
    rintro z ⟨hr, hw⟩
    by_cases hz : z ∈ range s.band.f
    · obtain ⟨⟨y, u⟩, rfl⟩ := hz
      rw [center y u] at hr
      rw [(sides_range s y u).1] at hw
      let w : Band := ⟨4*u.val+1, by constructor <;> linarith⟩
      obtain ⟨t, e, v⟩ := h.1 y w
      refine ⟨(y, w), ?_⟩

      change s.west.f (p.f _) = _
      rw [e, s.meetW]
      apply congrArg s.band.f
      refine Prod.ext rfl (Subtype.ext ?_)
      change -t.val = u.val
      have g : w.val = 4*u.val+1 := rfl
      linarith
    · exact (disjoint_left.mp s.disj hw ((edge z hz).mp hr)).elim

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open Skein.EnhancedSewing Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.Pointed
  Manifold.Collars.InteriorCuts Set Function Skein.TangleCategory

lemma sends_cross (X Y : PointedCategory) (x y) :
    (PointedFunctor.braid X Y).Represents (x, y) (y, x) :=
  PointedFunctor.represents_marked ..

section

variable {A B C D E : Manifold.Collars.OrientedManifold 3}

lemma pair_eq {i j : SplitPlace A B C}
    (e : i.l = j.l) (f : i.r = j.r) : i = j := by
  cases i; cases j; cases e; cases f; rfl

def prepose (i : Manifold.Collars.OrientedEmbedding A D)
    (j : Manifold.Collars.OrientedEmbedding B E)
    (k : SplitPlace D E C) : SplitPlace A B C :=
  ⟨i.comp k.l, j.comp k.r,
    k.disjointRanges.mono (range_comp_subset_range i.f k.l.f) (range_comp_subset_range j.f k.r.f)⟩

def postpose (k : SplitPlace A B C) (i : Manifold.Collars.OrientedEmbedding C D) :
    SplitPlace A B D where
  l := k.l.comp i
  r := k.r.comp i
  disjointRanges := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact disjoint_left.mp k.disjointRanges ⟨x, rfl⟩ ⟨y, i.inj e⟩)

def transpose (k : SplitPlace A B C) : SplitPlace B A C :=
  ⟨k.r, k.l, k.disjointRanges.symm⟩

end

section

variable {R : PhasedCategories} {h : PhaseMode} (D : CategoryAction R h)
variable (A B C X Y : Manifold.Collars.CollaredPiece 2)

include D

private abbrev unaryInsertion (R : PhasedCategories) (h : PhaseMode) := VacuumData.one R h
local notation "⟦" A "⟧" => unaryInsertion R h A

lemma action_eq_pushforward (i : Manifold.Collars.OrientedEmbedding A.inside B.inside) :
    D.mapPlacement ⟦A⟧ ⟦B⟧ (.one A B i) = pushforward R h A B i :=
  D.one ..

lemma action_eq_binaryPushforward (i : SplitPlace A.inside B.inside C.inside) :
    D.mapPlacement (⟦A⟧.pair ⟦B⟧) ⟦C⟧ (.two A B C i) = binaryPushforward R h A B C i :=
  D.two ..

lemma pushforward_id :
    pushforward R h A A (.refl _) = PointedFunctor.unit _ := by
  erw [← action_eq_pushforward D]; exact D.ident _

lemma pushforward_comp (i : Manifold.Collars.OrientedEmbedding A.inside B.inside)
    (j : Manifold.Collars.OrientedEmbedding B.inside C.inside) :
    pushforward R h A C (i.comp j) =
      pushforward R h A B i ≫ᵥ pushforward R h B C j := by
  erw [← action_eq_pushforward D, ← action_eq_pushforward D, ← action_eq_pushforward D, ← D.seq]
  rfl

lemma pushforward_isotopic {i j : Manifold.Collars.OrientedEmbedding A.inside B.inside}
    (w : Isotopic i j) :
    pushforward R h A B i = pushforward R h A B j := by
  obtain ⟨f, rfl, rfl, s⟩ := w
  erw [← action_eq_pushforward D, ← action_eq_pushforward D]
  exact D.isotopic _ _ _ _
    ⟨fun t => .one A B (f t), rfl, rfl, fun _ => ⟨(), f, fun _ => rfl, s⟩⟩

lemma pushforward_onto {i : Manifold.Collars.OrientedEmbedding A.inside B.inside}
    (s : Surjective i.f) :
    (pushforward R h A B i).IsEquivalence := by
  erw [← action_eq_pushforward D]
  apply D.surjective
  rintro ⟨⟨⟩, x⟩
  obtain ⟨y, rfl⟩ := s x
  exact ⟨⟨(), y⟩, rfl⟩

lemma binaryPushforward_pre (i : Manifold.Collars.OrientedEmbedding A.inside X.inside)
    (j : Manifold.Collars.OrientedEmbedding B.inside Y.inside)
    (k : SplitPlace X.inside Y.inside C.inside) :
    binaryPushforward R h A B C (prepose i j k) =
      (pushforward R h A X i).tensor (pushforward R h B Y j) ≫ᵥ
        binaryPushforward R h X Y C k := by
  erw [← action_eq_binaryPushforward D, ← action_eq_pushforward D, ← action_eq_pushforward D,
      ← action_eq_binaryPushforward D,
       ← D.pair, ← D.seq]
  exact congrArg _ (Placement.ext (fun | .inl _ => rfl | .inr _ => rfl))

lemma binaryPushforward_post (i : SplitPlace A.inside B.inside C.inside)
    (j : Manifold.Collars.OrientedEmbedding C.inside X.inside) :
    binaryPushforward R h A B X (postpose i j) =
      binaryPushforward R h A B C i ≫ᵥ pushforward R h C X j := by
  erw [← action_eq_binaryPushforward D, ← action_eq_binaryPushforward D, ← action_eq_pushforward D, ← D.seq]
  exact congrArg _ (Placement.ext (fun | .inl _ => rfl | .inr _ => rfl))

lemma binaryPushforward_transpose (i : SplitPlace A.inside B.inside C.inside) :
    binaryPushforward R h B A C (transpose i) =
      PointedFunctor.braid _ _ ≫ᵥ binaryPushforward R h A B C i := by
  erw [← action_eq_binaryPushforward D, ← action_eq_binaryPushforward D, ← D.braid ⟦B⟧ ⟦A⟧, ← D.seq]
  exact congrArg _ (Placement.ext (fun | .inl _ => rfl | .inr _ => rfl))

lemma binaryPushforward_snd (i : SplitPlace A.inside B.inside C.inside) :
    PointedFunctor.snd _ _ ≫ᵥ binaryPushforward R h A B C i = pushforward R h B C i.r := by
  erw [← action_eq_binaryPushforward D, ← action_eq_pushforward D, ← D.inr ⟦A⟧ ⟦B⟧, ← D.seq]
  rfl

lemma binaryPushforward_cover (i : SplitPlace A.inside B.inside C.inside)
    (s : range i.l.f ∪ range i.r.f = univ) :
    (binaryPushforward R h A B C i).IsEquivalence := by
  erw [← action_eq_binaryPushforward D]
  apply D.surjective
  rintro ⟨⟨⟩, x⟩
  rcases s.ge (mem_univ x) with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact ⟨⟨.inl (), y⟩, rfl⟩
  · exact ⟨⟨.inr (), y⟩, rfl⟩

end

open Skein.FramedFamily

lemma isotopic_of_ambientIsotopy {n} {A : Manifold.Collars.OrientedManifold n}
    (p : Isotopy A.toOpenManifold) :
    Isotopic (.refl _) (p.place 1) :=
  ⟨p.place, Manifold.Collars.OrientedEmbedding.ext_fun p.start, rfl, p.sm⟩

lemma exists_isotopyInverse_of_compresses {n} {A B : Manifold.Collars.OrientedManifold n}
    (i : Manifold.Collars.OrientedEmbedding A B) (h : i.Compresses) :
    ∃ j : Manifold.Collars.OrientedEmbedding B A, Isotopic (.refl _) (i.comp j) ∧
      Isotopic (.refl _) (j.comp i) := by
  obtain ⟨f, o, w, m, y⟩ := h
  let k x := y (mem_range_self x)
  let j := pull (f 1) i k
  have r x : i.f (j.f x) = (f 1).f x := pull_val ..
  let p : Isotopy B.toOpenManifold := ⟨fun t => (f t).f, o, fun t => (f t).inj, fun z =>
    (smoothAt_of_global w z).localDiffeoAt_over ((f z.1).preservesOrientation.regular z.2)⟩
  let s t x := m t (mem_range_self x)
  let q := p.pull i.preservesOrientation.regular i.inj s
  have e : q.place 1 = i.comp j := Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x =>
    i.inj ((p.via_pull i.preservesOrientation.regular i.inj s 1 x).trans (r _).symm))
  have e' : j.comp i = p.place 1 := Manifold.Collars.OrientedEmbedding.ext_fun (funext r)
  exact ⟨j, e ▸ isotopic_of_ambientIsotopy q, e'.symm ▸ isotopic_of_ambientIsotopy p⟩

lemma pushforward_iso_of_compresses {R : PhasedCategories} {h : PhaseMode} (D : CategoryAction R h)
    (A B : Manifold.Collars.CollaredPiece 2) (i : Manifold.Collars.OrientedEmbedding A.inside
        B.inside) (w : i.Compresses) :
    (pushforward R h A B i).IsEquivalence := by
  obtain ⟨j, s, t⟩ := exists_isotopyInverse_of_compresses i w
  apply PointedFunctor.iso_of_inverse (g := pushforward R h B A j)
  · rw [← pushforward_comp D, ← pushforward_isotopic D _ _ s, pushforward_id D]
  · rw [← pushforward_comp D, ← pushforward_isotopic D _ _ t, pushforward_id D]

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere
