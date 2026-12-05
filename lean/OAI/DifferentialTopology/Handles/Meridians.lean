module

public import OAI.DifferentialTopology.Handles.LocalPaths

/-! Propagation of trivial meridian transport along the regular locus. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {A W V : Set complexTwoSpace}

def meridianTrivialLocus (A W : Set complexTwoSpace) : Set complexTwoSpace :=
    {x|HasTrivialMeridian A W x}
lemma hasTrivialMeridian_up (o : IsOpen A) (u : IsOpen (A\W)) (l : W ⊆ A) :
    PropagatesOnSheets W (meridianTrivialLocus A W) := by
 refine ⟨fun _ x => x.1,?_,?_⟩
 · intro x d
   obtain ⟨M, m, w⟩ := RegularSheetPoint.hasLocalComplementChart d (o.mem_nhds (l (regularLocus_sub d)))
   filter_upwards[w.isOpen.eventually_mem m] with y e v
   have f : x ∉ A\W := fun i => i.2 (regularLocus_sub d)
   have g : y ∉ A\W := fun i => i.2 (regularLocus_sub v)
   exact ⟨fun a => ⟨v, l (regularLocus_sub v), fun h => (w.locallyTrivialHolonomy h e g).mpr <|
      (w.locallyTrivialHolonomy h m f).mp (a.2.2 h)⟩,
      fun a => ⟨d, l (regularLocus_sub d), fun h => (w.locallyTrivialHolonomy h m f).mpr <|
        (w.locallyTrivialHolonomy h e g).mp (a.2.2 h)⟩⟩
 intro χ a h
 have n := a.pass (o.mem_nhds (l (a.modelsJunction.self_of_nhds.mpr <| Or.inl rfl))) u h
 exact (frequently_mem_thirdSheet.and_eventually n).mono fun _ i => ⟨i.1, i.2 i.1⟩

namespace TowerFamily
variable {I : Type} {G : TowerFamily I V}

lemma CapCondition.pulls
    (b : CapCondition G W) (o : IsOpen A) (u : IsOpen (A\W)) (l : W ⊆ A)
    (g :∀ i, (meridianTrivialLocus A W ∩ (G i).collar.interiorSupport).Nonempty) :
    LiftsMeridians (A\W) A := by
  have h := b.reach (hasTrivialMeridian_up o u l) g
  refine regularSheetPoint_trivialTransport o u ?_ (fun _ x => h.symm ▸ x.2 : ∀ x ∈ A ∩ Handles.regularLocus W, x ∈ meridianTrivialLocus A W)
  rw[←h]
  exact (b.propagates (hasTrivialMeridian_up o u l) g).subset (sdiff_subset_sdiff_left inter_subset_right)

lemma exists_regular_trivialMeridian_neighborhood {g : FramedCircle}
   (l : BoundaryModel g W {z|1 ≤‖z‖}) (r : g.support ⊆ A)
   (o : IsOpen A) (u : IsOpen (A\W)) :
    ∃t:unitCircle,∀ᶠx in 𝓝 (g.circle t), x∈regularLocus W→HasTrivialMeridian A W x:= by
 let χ := outletCorner ∘ (fun x : complexTwoSpace =>-x)
 have c : LocalDiffeoAt χ 0 := (LocalDiffeoAt.lin (ContinuousLinearEquiv.neg ℝ) (0 : complexTwoSpace)).join
      (show LocalDiffeoAt outletCorner (- (0 : complexTwoSpace)) from by simpa using outletCorner_localDiffeoAt)
 have z : χ 0 = circleInPlane halfTurn := by simp [χ]
 have a : LocalDiffeoAt (g.chart ∘ χ) 0 := c.join (g.diffeoOn.localDiffeoAt _ (z ▸ circleInPlane_attachingCircle _))
 have q:∀ᶠy in 𝓝 0, (g.chart ∘ χ) y∈W ↔ y∈closedTransverseHalfPlane:=by
   have h : ContinuousAt (fun z : complexTwoSpace => 1-(-z).2.re) 0 := by fun_prop
   filter_upwards[c.smoothAt.continuousAt.eventually <| l _ (z ▸ circleInPlane_attachingCircle _),
      h.tendsto (Ioi_mem_nhds (a := 0) (by simp))] with y d t
   rw[comp_apply, d]
   simp only [zeroSlice, mem_prod, χ, comp_apply, mem_ofPred_eq, outletCorner_norm (show 0<1-(-y).2.re from t),
      show (outletCorner (-y)).2 = toComplex (-y).1.im (-y).2.im from rfl]
   simp [closedTransverseHalfPlane, Complex.ext_iff, and_comm, and_assoc]
 have e : (g.chart ∘ χ) 0 = g.circle halfTurn := congr_arg g.chart z
 exact ⟨halfTurn, e ▸ margin_pass u (o.mem_nhds (r (e ▸ g.circle_mem_image halfTurn))) a
   (q.mono fun _ t => t.mpr)
   (q.mono fun _ t n h => (n (t.mp h)).elim)⟩

lemma PairwiseDisjoint.loose [Finite I] (b : G.PairwiseDisjoint) (o : IsOpen A)
    (u : IsOpen (A\G.support)) (v : G.support ⊆ A)
    (l :∀ i, (G i).tower.HasLevels []) :
   LiftsMeridians (A\G.support) A := by
 apply b.propagates.pulls o u v
 intro i
 have h : BoundaryModel (G i).collar.boundary G.support {z|1 ≤‖z‖} := (G i).collar.boundaryModel.coincide fun x m => by
   have t : (G i).tower.support = (G i).collar.boundary.support := calc
       _ = (G i).tower.attachingBoundary.support := by rw[Tower.eq_leaf_of_depth_nil (l i)]; rfl
       _ = _ := (G i).sameBoundary.framedCircle_image_eq
   have r := (b.propagationCover.edge i _ ((G i).collar.containsBoundary m))
   rw[t, union_eq_self_of_subset_right (G i).collar.containsBoundary] at r; exact r
 obtain ⟨t, w⟩ := exists_regular_trivialMeridian_neighborhood h
    (((G i).collar.containsBoundary.trans (G i).collarAgreement |>.trans (G.wall i)).trans v) o u
 obtain ⟨x, m, v⟩ := (((G i).collar.outer t).and_eventually w).exists
 exact ⟨x, v (b.propagates.collar_subset_regularLocus i m), m⟩

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
