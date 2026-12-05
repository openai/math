module

public import OAI.GeometricTopology.TorusReplacement.ClosedEmbeddings
public import OAI.GeometricTopology.TorusCompression.Control

namespace OAI

@[expose] public section

/-!
A parametrized core determines a shrinkable plug in the model torus.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open TorusSubdivision _root_.OAI.GeometricTopology.Shrinking TorusCompression

def rescaleRectangle (r s : ℝ) : Plane := (4*r-3, s)

/-- The cylinder family filling each weakening's attaching curve. -/
structure CoreParametrization (e : OpenSolidTorus → OpenSolidTorus) where
  tube : ProductThreeSpace → OpenSolidTorus
  cont : ContinuousOn tube (closedUnitBall ProductThreeSpace)
  inj : InjOn tube (closedUnitBall ProductThreeSpace)
  mapsTo_interior : MapsTo tube (closedUnitBall ProductThreeSpace) (interior solid)
  agrees_on_annulus {r s} : r ∈ Icc (1/2 : ℝ) 1 → |s| ≤ 1 → ∀ y : SquareBoundary, tube (r • circlePoint y, s) = e (rescaleRectangle r s, y)

namespace CoreParametrization
variable {e : OpenSolidTorus → OpenSolidTorus} (h : CoreParametrization e)

include h in
theorem of_postcomposition {f g : OpenSolidTorus → OpenSolidTorus}
   (w : ContinuousOn f (interior solid))
   (p : MapsTo f (interior solid) (interior solid))
   (i : InjOn f (interior solid))
   (k : EqOn g (f ∘ e) solid) : Nonempty (CoreParametrization g) :=
  ⟨f ∘ h.tube, w.comp h.cont h.mapsTo_interior, i.comp h.inj h.mapsTo_interior, p.comp h.mapsTo_interior,
   by
    intro r s j l y
    have a : (rescaleRectangle r s, y) ∈ solid := (mem_solid _).mpr (max_le
       (by dsimp only [rescaleRectangle]; rw [Real.norm_eq_abs, abs_le]; constructor<;>linarith [j.1, j.2]) l)
    rw[comp_apply, h.agrees_on_annulus j l y, k a]; rfl⟩

def coreDisk : Set PlaneProduct := {x | ‖x.1‖ ≤ 5/8 ∧ x.2 = 0}
def outerShell : Set PlaneProduct := {x| ‖x.1‖ ∈ Icc (5/8) (7/8) ∧ ‖x.2‖ ≤ 1/2}
def plugRegion : Set (Ball PlaneProduct) := {x|x.val ∈ coreDisk ∪ outerShell}

lemma plug_subset_openBall : coreDisk ∪ outerShell ⊆ ball 0 1 := fun _ u => mem_ball_zero_iff.mpr <|
   match u with
   | Or.inl l => max_lt (lt_of_le_of_lt l.1 (by norm_num)) (by rw [l.2]; simp)
   | Or.inr l => max_lt (lt_of_le_of_lt l.1.2 (by norm_num)) (lt_of_le_of_lt l.2 (by norm_num))

lemma profile : PluggedTorus.Profile plugRegion (5/8) := by
 refine ⟨?_, fun x a => (within_ball x).mpr (mem_ball_zero_iff.mp (plug_subset_openBall a)), fun _ a b => Or.inl ⟨a, b⟩,
   fun _ b n => (b.resolve_left (fun d => n d.2)).1.1,?_⟩
 · have c : IsClosed coreDisk := (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
   have i : IsClosed outerShell := (isClosed_Icc.preimage continuous_fst.norm).inter
         (isClosed_le continuous_snd.norm continuous_const)
   exact ((c.union i).preimage continuous_subtype_val).isCompact
 intro x y b t a d u v

 have s :‖y.val.1‖ ≤‖x.val.1‖ := by
   rw[u, norm_smul_of_nonneg t.prop.1]
   exact mul_le_of_le_one_left (norm_nonneg _) t.prop.2
 have w :‖y.val.2‖ ≤‖x.val.2‖ := by
   rw[v, norm_smul_of_nonneg b.prop.1]
   exact mul_le_of_le_one_left (norm_nonneg _) b.prop.2
 rcases a with x|x
 · exact Or.inl ⟨s.trans x.1, by rw[v, x.2]; simp⟩
 exact Or.inr ⟨⟨d, s.trans x.1.2⟩, w.trans x.2⟩

def heightInterval : HeightInterval := ⟨-(1/2), 1/2, by norm_num⟩

/-- lift tube over an independent height -/
def extendedChart (x : PlaneProduct) : BandSpace := (h.tube (x.1, x.2.1), x.2.2)
lemma projection_mem_ball {x : PlaneProduct} (p : x ∈ closedUnitBall PlaneProduct) :
    (x.1, x.2.1) ∈ closedUnitBall ProductThreeSpace := by
 simp only[mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at p ⊢
 exact ⟨p.1, p.2.1⟩

lemma continuousOn_extendedChart : ContinuousOn h.extendedChart (closedUnitBall PlaneProduct) :=
  (h.cont.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ => projection_mem_ball)).prodMk
     continuous_snd.snd.continuousOn

lemma injOn_extendedChart : InjOn h.extendedChart (closedUnitBall PlaneProduct) := by
 intro x a y b k
 have u := h.inj (projection_mem_ball a) (projection_mem_ball b) (congrArg Prod.fst k)
 have t := congrArg Prod.snd k; rcases Prod.ext_iff.mp u with ⟨a, b⟩; exact Prod.ext a (Prod.ext b t)

def plugChart := (closedUnitBall PlaneProduct).domRestrict h.extendedChart

lemma isEmbedding_plugChart : IsEmbedding h.plugChart :=
  ((continuousOn_iff_continuous_domRestrict.mp h.continuousOn_extendedChart).isClosedEmbedding
      (fun x y u => Subtype.ext (h.injOn_extendedChart x.prop y.prop u))).isEmbedding

lemma isOpen_extendedChart_image : IsOpen (h.plugChart '' (rimᶜ : Set (Ball PlaneProduct))) := by
 convert! isOpen_image_of_injOn (euclideanAt_normedSpace finrank_planeProduct) euclideanAt_bandSpace h.continuousOn_extendedChart h.injOn_extendedChart
   (ball_subset_closedBall (ε := 1)) isOpen_ball using 1
 apply Subset.antisymm
 · rintro _ ⟨x, d, rfl⟩; exact ⟨_, mem_ball_zero_iff.mpr ((within_ball x).mp d), rfl⟩
 rintro _ ⟨x, d, rfl⟩
 exact ⟨⟨x, ball_subset_closedBall d⟩,
    (within_ball _).mpr (mem_ball_zero_iff.mp d), rfl⟩

lemma image_plugChart : h.plugChart '' plugRegion = h.extendedChart '' (coreDisk ∪ outerShell) := by
 exact Subset.antisymm (by rintro _ ⟨x, a, rfl⟩; exact ⟨x.val, a, rfl⟩)
     (by rintro _ ⟨x, a, rfl⟩; exact ⟨⟨x, ball_subset_closedBall (plug_subset_openBall a)⟩, a, rfl⟩)

lemma image_outerShell : h.extendedChart '' outerShell =
    (e '' TorusReplacement.inner) ×ˢ heightInterval.closedInterval := by
 apply Subset.antisymm
 · rintro _ ⟨⟨v, w⟩, d, rfl⟩
   let r :=‖v‖
   have k : r ∈ Icc (5/8 : ℝ) (7/8) := d.1
   have p : 0<r := by linarith[k.1]
   let z : SquareBoundary := boundaryEquivSphere.symm (RadialCoordinates.direction (show v ≠ 0 from norm_pos_iff.mp p))
   have u : v = r • circlePoint z := RadialCoordinates.show_dir (norm_pos_iff.mp p)
   have a :|w.1| ≤ 1/2 ∧ |w.2| ≤ 1/2 := max_le_iff.mp d.2
   change (h.tube (v, w.1), w.2) ∈ _
   refine ⟨?_, abs_le.mp a.2⟩
   rw[u, h.agrees_on_annulus (by exact ⟨by linarith[k.1], by linarith[k.2]⟩) (by linarith [a.1]) z]
   exact ⟨_, (TorusReplacement.mem_inner _).mpr (max_le
    (by rw [rescaleRectangle, Real.norm_eq_abs]; dsimp; rw[abs_le]; constructor<;>linarith [k.1, k.2]) a.1),
    rfl⟩
 rintro ⟨_, t⟩ ⟨⟨⟨⟨a, s⟩, y⟩, i, rfl⟩, v⟩
 have l : |a| ≤ 1/2 ∧ |s| ≤ 1/2 := max_le_iff.mp ((TorusReplacement.mem_inner _).mp i)
 let r := (a+3)/4

 have p : r ∈ Icc (5/8 : ℝ) (7/8) := by
   unfold r; constructor<;>linarith[(abs_le.mp l.1).1, (abs_le.mp l.1).2]
 refine ⟨(r • circlePoint y, s, t), ⟨?_, max_le l.2 (abs_le.mpr v)⟩,?_⟩
 · dsimp
   rwa[norm_smul_of_nonneg (by linarith[p.1]), norm_ring, mul_one]
 unfold extendedChart; dsimp
 rw [h.agrees_on_annulus (by constructor <;> linarith[p.1, p.2]) (by linarith[l.2])]
 unfold rescaleRectangle
 rw [show 4*r-3 = a by unfold r; ring]

variable {ι : Type}[Finite ι]

include h
omit [Finite ι] in
/-- PlugTemplate for any matching torso, e.g. re-coordinated. -/
theorem exists_plugTemplate {C : DisjointTori ι} {i : ι}
    (p : (C.charts i).solidImage = e '' TorusReplacement.inner) : Nonempty (PlugTemplate C i) := by
 have eq : h.plugChart '' plugRegion = h.extendedChart '' coreDisk ∪ ((C.charts i).solidImage ×ˢ heightInterval.closedInterval) := by
    rw[h.image_plugChart, image_union, h.image_outerShell, p]
 refine ⟨heightInterval, plugRegion, 5/8, by norm_num, by norm_num, profile, h.plugChart, h.isEmbedding_plugChart, h.isOpen_extendedChart_image, eq.symm ▸ subset_union_right,?_,?_,?_⟩
 · rw[h.image_plugChart]
   rintro _ ⟨v, a, rfl⟩
   exact ⟨h.mapsTo_interior (projection_mem_ball (ball_subset_closedBall (plug_subset_openBall a))), trivial⟩
 · rw[←(C.charts i).frontier_solidImage]
   obtain ⟨y, q⟩ : (frontier (C.charts i).solidImage).Nonempty := (C.charts i).frontier_solidImage.symm ▸ (boundaryTorus_con.nonempty.image (C.charts i).e :
      (C.charts i).boundaryImage.Nonempty)
   refine ⟨(y, 1/4), ⟨q,?_⟩, subset_closure ?_,?_⟩
   · exact ⟨by change -(1/2 : ℝ)<_; norm_num, by change _<(1/2 : ℝ); norm_num⟩
   · rw[eq]; exact Or.inr ⟨(C.charts i).solidImage_compact.isClosed.frontier_subset q,
        ⟨by change -(1/2 : ℝ) ≤ _; norm_num, by change _ ≤ (1/2 : ℝ); norm_num⟩⟩

   intro u
   rw [eq, mem_interior_iff_mem_nhds] at u
   apply q.2; rw[mem_interior_iff_mem_nhds]
   refine (((Continuous.prodMk_left (1/4 : ℝ)).tendsto y).eventually u).mono ?_
   rintro x (⟨t, d, k⟩|k)
   · have p : (0 : ℝ) = 1/4 := ((congrArg Prod.snd d.2).symm.trans (congrArg Prod.snd k))
     norm_num at p
   exact k.1
 intro j
 refine (finite_singleton (0 : ℝ)).subset ?_
 rintro _ ⟨a, ⟨-, m, n⟩, rfl⟩
 rw [eq] at m
 obtain ⟨t, d, rfl⟩ := m.resolve_right n
 exact congrArg Prod.snd d.2

end CoreParametrization

end GeometricTopology

end

end

end OAI
