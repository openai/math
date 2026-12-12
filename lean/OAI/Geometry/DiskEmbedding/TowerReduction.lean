import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import OAI.Geometry.DiskEmbedding.HandleStages

/-!
A fold decreases the subdivision bound for oscillation along a torus core. Stages of
arbitrarily large height therefore provide small tori and repeatable patches.
-/

namespace OAI.Geometry.DiskEmbedding.TowerReduction

open Function Set Filter _root_.Topology TopologicalSpace Metric HandleStages Replication
  OAI.Topology.Shrinking OAI.Topology.InvarianceOfDomain
open scoped OAI.Topology.InvarianceOfDomain.OnePointInversion Replication

noncomputable section

variable {ι : Type} {κ : ι→Type} [Finite ι] [∀ i, Finite (κ i)]
variable (p : DisjointTori ι) (q : ∀ i, DisjointTori (κ i))

abbrev collarEmbedding (p : TorusEmbedding) (x : CollarChart) : CollarChart := (p.e x.1, x.2)

lemma isOpenEmbedding_collar (p : TorusEmbedding) : IsOpenEmbedding (collarEmbedding p) :=
  p.embeds.prodMap IsOpenEmbedding.id

lemma image_collar_prod {S T} (p : TorusEmbedding) :
    collarEmbedding p '' (S ×ˢ T) = (p.e '' S) ×ˢ T := by
 change Prod.map p.e id '' (_×ˢ _) = _; rw [prodMap_image_prod, image_id]

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma solid_comp (i : ι) (j : κ i) :
    (TorusEmbedding.comp (p.embedding i) ((q i).embedding j)).solid = (p.embedding i).e ''
      ((q i).embedding j).solid :=
  image_comp (p.embedding i).e ((q i).embedding j).e solidTorus

protected def composeTori : DisjointTori (Σ i, κ i) where
 embedding i := (p.embedding i.1).comp ((q i.1).embedding i.2)
 inside i := (subset_of_eq (solid_comp p q i.1 i.2)).trans ((image_mono ((q i.1).inside i.2 |>.trans interior_subset)).trans (p.inside i.1))
 disjoint i j h := by
   rcases i with ⟨i, v⟩; rcases j with ⟨j, w⟩
   change Disjoint (TorusEmbedding.solid _) (TorusEmbedding.solid _)
   rw [solid_comp p q i v, solid_comp p q j w]; by_cases k : i = j
   · subst j; exact disjoint_image_of_injective (p.embedding i).embeds.injective ((q i).disjoint (fun p => h (p ▸ rfl)))
   exact (p.disjoint k).mono (image_mono ((q i).inside v |>.trans interior_subset))
     (image_mono ((q j).inside w |>.trans interior_subset))

namespace Composition

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma solid_eq (i : ι) (j : κ i) :
    ((TowerReduction.composeTori p q).embedding ⟨i, j⟩).solid = (p.embedding i).e ''
      ((q i).embedding j).solid :=
  solid_comp p q i j

abbrev childComplement (i : ι) := (p.embedding i).e '' (q i).complement

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma subset_solid (i : ι) : childComplement p q i ⊆ (p.embedding i).solid :=
  image_mono (q i).complement_subset

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma disjoint : Pairwise (Disjoint on childComplement p q) :=
  fun i j h => (p.disjoint h).mono (subset_solid p q i) (subset_solid p q j)

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma inter_complement (i) : p.complement ∩ childComplement p q i = (p.embedding i).boundary := by
 refine subset_antisymm ((inter_subset_inter_right _ (subset_solid p q i)).trans
     (subset_of_eq (p.inter_solid i)))
   (subset_inter (p.inner_subset _) (image_mono (q i).outer_subset))

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma complement_eq :
    (TowerReduction.composeTori p q).complement = p.complement ∪ ⋃ i, childComplement p q i := by
 ext x; constructor
 · intro h; by_cases H : x ∈ p.complement; exact Or.inl H
   have i := (TowerReduction.composeTori p q).complement_subset h
   obtain ⟨t, t'⟩ :=
     mem_iUnion.mp (show x ∈ ⋃ i, interior (p.embedding i).solid from Classical.byContradiction
         (fun t => H ⟨i, t⟩))
   obtain ⟨m, d, rfl⟩ := interior_subset t'
   refine Or.inr (mem_iUnion.mpr ⟨t, mem_image_of_mem _ (show m ∈ _ from ?_)⟩)
   refine ⟨d, fun u => ?_⟩
   obtain ⟨j, v⟩ := mem_iUnion.mp u; apply h.2; refine mem_iUnion.mpr ⟨⟨t, j⟩, ?_⟩
   rw [solid_eq p q t j, interior_image _ (p.embedding t).embeds]; exact mem_image_of_mem _ v
 rintro (v|v)
 · refine ⟨p.complement_subset v, fun k => ?_⟩; obtain ⟨⟨i, j⟩, K⟩ := mem_iUnion.mp k
   apply v.2; refine mem_iUnion.mpr ⟨i, interior_mono (s := (TowerReduction.composeTori p q).embedding ⟨i, j⟩|>.solid) ?_ K⟩
   rw [solid_eq p q i j]; exact image_mono ((q i).inside j|>.trans interior_subset)
 obtain ⟨i, v⟩ := mem_iUnion.mp v; obtain ⟨y, h, rfl⟩ := v
 have k : (p.embedding i).e y ∈ _ :=
   mem_image_of_mem _ (show y ∈ solidTorus from (q i).complement_subset h)
 refine ⟨interior_subset (p.inside i k), fun b => ?_⟩; obtain ⟨⟨x, j⟩, p0⟩ := mem_iUnion.mp b
 change _ ∈ interior (TorusEmbedding.solid _) at p0; rw [solid_eq p q x j, interior_image _ (p.embedding x).embeds] at p0
 by_cases i' : i = x
 · subst x; exact h.2 (mem_iUnion.mpr ⟨j, (p.embedding i).embeds.injective.mem_set_image.mp p0⟩)
 exact disjoint_left.mp (p.disjoint i') k (image_mono
     ((interior_subset.trans ((q x).inside j)).trans interior_subset) p0)

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma exists_plug (i : ι) (j : κ i) (h : Nonempty (TorusPlug (q i) j)) :
    Nonempty (TorusPlug (TowerReduction.composeTori p q) ⟨i, j⟩) := by
 obtain ⟨k⟩ := h
 let S := TowerReduction.composeTori p q; let e := collarEmbedding (p.embedding i); have s := isOpenEmbedding_collar (p.embedding i)
 let y := e ∘ k.chart
 have B : y '' k.shape = e '' (k.chart '' k.shape) := image_comp ..
 have L :
     e '' (((q i).embedding j).solid ×ˢ k.interval.full) = (S.embedding ⟨i, j⟩).solid×ˢ
       k.interval.full := by
   change collarEmbedding _ ''_ = _; rw [image_collar_prod]; rw [← solid_comp p q i j]; rfl
 have c : y '' k.shape ⊆ (p.embedding i).solid ×ˢ univ := by
   rw [B]; exact (image_mono (k.inside_solid.trans (Set.prod_mono interior_subset Subset.rfl))).trans (subset_of_eq (image_collar_prod (p.embedding i)))
 refine ⟨{interval := k.interval
          shape := k.shape
          radius := k.radius
          pos := k.pos
          lt_one := k.lt_one
          profile := k.profile
          chart := y
          embedding := s.toIsEmbedding.comp k.embedding
          open_interior:= by rw [show y '' _= _ from image_comp ..]; exact s.isOpenMap _ k.open_interior
          contains_core := L ▸ (B.symm ▸ image_mono k.contains_core)
          inside_solid := c.trans (Set.prod_mono (p.inside _) Subset.rfl)
          boundary_contact := ?_
          controls_heights := ?_}⟩
 · obtain ⟨x, d, f⟩ := k.boundary_contact
   refine ⟨e x, ?_, ?_⟩
   · refine ⟨?_, d.2⟩; change _ ∈ TorusEmbedding.boundary ((p.embedding i).comp _); dsimp only [TorusEmbedding.comp, TorusEmbedding.boundary]; rw [image_comp]; exact mem_image_of_mem _ d.1
   have R := k.profile.compact.image k.embedding.continuous
   rw [B, frontier, (R.image s.continuous).isClosed.closure_eq, interior_image _ s]; exact ⟨mem_image_of_mem _ ( R.isClosed.frontier_subset f ),
     fun t => f.2 (s.injective.mem_set_image.mp t)⟩
 · rintro ⟨a, b⟩
   by_cases h : a = i
   · subst a; refine (k.controls_heights b).subset ?_
     rintro _ ⟨x, ⟨w, d⟩, rfl⟩; obtain ⟨t, u, rfl⟩ := B ▸ d.1
     refine ⟨t, ⟨⟨?_, mem_univ _⟩, u, fun p => d.2 (L ▸ mem_image_of_mem _ p)⟩, rfl⟩
     apply (p.embedding i).embeds.injective.mem_set_image.mp; exact (solid_comp p q i b) ▸ w.1
   refine finite_empty.subset ?_
   rintro _ ⟨x, ⟨w, v⟩, rfl⟩; exact disjoint_left.mp (p.disjoint h)
    (image_mono ((q a).inside b|>.trans interior_subset) ((solid_comp p q a b) ▸ w.1)) (c v.1).1 |>.elim

end Composition
end

end OAI.Geometry.DiskEmbedding.TowerReduction

namespace OAI.Geometry.DiskEmbedding.TowerReduction

open Function Set Filter _root_.Topology TopologicalSpace Metric HandleStages Replication
  OAI.Topology.Shrinking OAI.Topology.InvarianceOfDomain
open scoped OAI.Topology.InvarianceOfDomain.OnePointInversion Replication

noncomputable section
variable {ι : Type} [Finite ι] {κ : ι→Type} [∀ i, Finite (κ i)] {q : AttachingChart}

def attachingImage (p : AttachingChart) := p '' HandleStages.attachingRegion 1

structure Stage (q : AttachingChart) (ι : Type) where
 carrier : Set Ambient
 exit : ι→ AttachingChart
 compact : IsCompact carrier
 side : Set Ambient
 side_subset : side ⊆ carrier
 compact_side : IsCompact side
 attaching_subset : attachingImage q ⊆ carrier
 exit_subset i : attachingImage (exit i) ⊆ carrier
 disjoint_attaching i : Disjoint (attachingImage q) (attachingImage (exit i))
 disjoint_exits : Pairwise (Disjoint on attachingImage ∘ exit)

abbrev Children {q} (a : Stage q ι) := ∀ i, Stage (a.exit i) (κ i)

structure Attachable (a : Stage q ι) (b : Children (κ := κ) a) : Prop where
 inter_subset i : a.carrier ∩ (b i).carrier ⊆ attachingImage (a.exit i)
 disjoint_children : Pairwise (Disjoint on fun i => (b i).carrier)

namespace Attachable
variable {a : Stage q ι} {b : Children (κ := κ) a} (r : Attachable a b)
include r
omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma avoids_attaching i : Disjoint (attachingImage q) (b i).carrier :=
  disjoint_left.mpr fun _ u d => disjoint_left.mp
 (a.disjoint_attaching i) u (r.inter_subset i ⟨a.attaching_subset u, d⟩)

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma avoids_exits i j : Disjoint a.carrier (attachingImage ((b i).exit j)) :=
  disjoint_left.mpr fun _ u d => disjoint_left.mp
 ((b i).disjoint_attaching j) (r.inter_subset i ⟨u, (b i).exit_subset j d⟩) d

end Attachable

variable (a : Stage q ι) (b : Children (κ := κ) a) (r : Attachable a b)

def Attachable.attach : Stage q (Σ i, κ i) where
 carrier := a.carrier∪⋃ i, (b i).carrier
 exit i := (b i.1).exit i.2
 compact := a.compact.union (isCompact_iUnion (fun i => (b i).compact))
 side := a.side∪⋃ i, (b i).side
 side_subset := union_subset_union a.side_subset (iUnion_mono (fun i => (b i).side_subset))
 compact_side := a.compact_side.union (isCompact_iUnion (fun i => (b i).compact_side))
 attaching_subset := a.attaching_subset.trans subset_union_left
 exit_subset i := ((b i.1).exit_subset i.2).trans ((subset_iUnion (fun i => (b i).carrier) i.1).trans subset_union_right)
 disjoint_attaching i := (r.avoids_attaching i.1).mono_right ((b i.1).exit_subset i.2)
 disjoint_exits j k v := by
   rcases j with ⟨j, k'⟩; rcases k with ⟨k, v'⟩
   by_cases h : j = k
   · subst k; exact (b j).disjoint_exits (show k' ≠ v' from fun w => v (w ▸ rfl))
   exact (r.disjoint_children h).mono ((b j).exit_subset k') ((b k).exit_subset v')

namespace Stage

abbrev attachingBand (q : AttachingChart) {T : HeightInterval} (d : RadiusParam T) (x : Ambient) :=
  ∃ (θ ψ : Topology.Cell.SquareCircle) (t : ℝ), t ∈ T.full ∧ x = torusPoint q θ ψ (d.r t)

structure TorusModel (C : DisjointTori ι) {T} (d : RadiusParam T) (a : Stage q ι) where
 patch : Set Ambient
 subset : patch ⊆ a.carrier
 graph : Topology.CompactGraph (C.complement×ˢ T.full) patch
 outer_marking x y s (h : s ∈ T.full) : graph.rel ((circleVec x, y), s) (torusPoint q x y (d.r s))
 inner_marking i x y s (h : s ∈ T.full) : graph.rel ((C.embedding i).e (circleVec x, y), s) (torusPoint (a.exit i) x y (d.r s))
 attaching_contact : patch ∩ attachingImage q ⊆ attachingBand q d
 exit_contact i : patch ∩ attachingImage (a.exit i) ⊆ attachingBand (a.exit i) d

def AdmitsModel (A : Stage q ι) (C : DisjointTori ι) : Prop :=
 ∀ V, IsOpen V → A.side ⊆ V → ∀ᶠ ε in 𝓝[<] (1 : ℝ), ∀ T : HeightInterval, ∀ d : RadiusParam T,
   ε < d.r T.left → ∃ x : TorusModel C d A, x.patch ⊆ V

end Stage

end

end OAI.Geometry.DiskEmbedding.TowerReduction

namespace OAI.Geometry.DiskEmbedding.TowerReduction

open Function Set Filter _root_.Topology TopologicalSpace Metric HandleStages Replication
  OAI.Topology.Shrinking OAI.Topology.InvarianceOfDomain Stage
open scoped OAI.Topology.InvarianceOfDomain.OnePointInversion Replication

noncomputable section
variable {ι : Type} [Finite ι] {κ : ι→Type} [∀ i, Finite (κ i)] {q : AttachingChart} {a : Stage q ι}
  {C : DisjointTori ι}
 {b : Children (κ := κ) a} (w : Attachable a b) {D : ∀ i, DisjointTori (κ i)} {T : HeightInterval} {r : RadiusParam T}
 (p : TorusModel C r a) (B : ∀ i, TorusModel (D i) r (b i))
include w
omit [∀ (i : ι), Finite (κ i)] in
private lemma glue_models :
    ∃ h : TorusModel (TowerReduction.composeTori C D) r (w.attach a b), h.patch = p.patch ∪ ⋃ i,
      (B i).patch := by
 let L i := Composition.childComplement C D i ×ˢ T.full
 let R (i : ι) :=
   (Topology.CompactGraph.ofContinuousOn ((D i).compact_complement.prod (isCompact_Icc))
       (collarEmbedding (C.embedding i))
   (isOpenEmbedding_collar _).continuous.continuousOn (image_collar_prod _) (isOpenEmbedding_collar _).injective.injOn : Topology.CompactGraph _ (L i)).symm.trans (B i).graph
 have f i x y (h : (B i).graph.rel x y) : (R i).rel (collarEmbedding (C.embedding i) x) y :=
   ⟨x, ⟨x, (B i).graph.mem_dom h, rfl, rfl⟩, h⟩
 have t : ∀ i j, (R i).Agrees (R j) := fun i j x y x' y' m n => by
   by_cases h : i = j; subst j; exact (R i).eq_iff m n
   refine iff_of_false (fun k => ?_) (fun k => ?_)
   · subst x'; exact disjoint_left.mp (Composition.disjoint C D h) ((R i).mem_dom m).1 ((R j).mem_dom n).1
   subst y'; exact disjoint_left.mp (w.disjoint_children h) ((B i).subset ((R i).mem_ran m)) ((B j).subset ((R j).mem_ran n))
 let v := Topology.CompactGraph.finiteUnion finite_univ R (fun i _ j _ => t i j)
 have V1 : p.graph.Agrees v := by
   rintro x y z w0 m ⟨i, -, n⟩
   constructor
   · rintro rfl
     obtain ⟨⟨a, b⟩, h, e⟩ :=
       (show x.1 ∈ (C.embedding i).boundary from (Composition.inter_complement C D i) ▸
           (show _ ∈ _ ∩ _ from ⟨(p.graph.mem_dom m).1, ((R i).mem_dom n).1⟩))
     let a0 := squareSphereHomeo.symm ⟨a, (show ((a, b) : TorusChart) ∈ Replication.boundaryTorus from h).1⟩; let s := x.2
     have c : x = ((C.embedding i).e (circleVec a0, b), s) := Prod.ext e.symm rfl
     exact (p.graph.right_unique m (c.symm ▸ p.inner_marking i a0 b s (p.graph.mem_dom m).2)).trans
       ((R i).right_unique (c.symm ▸ f i _ _ ((B i).outer_marking a0 b s (p.graph.mem_dom m).2)) n)
   rintro rfl; obtain ⟨a, b0, s, h, rfl⟩ := p.exit_contact i ⟨p.graph.mem_ran m, w.inter_subset i
     ⟨p.subset (p.graph.mem_ran m), (B i).subset ((R i).mem_ran n)⟩⟩; exact
      (p.graph.left_unique m (p.inner_marking i a b0 s h)).trans ((R i).left_unique (f i _ _ ((B i).outer_marking a b0 s h)) n)
 let q' := p.graph.paste v V1
 have H : (C.complement ×ˢ T.full ∪ ⋃ i,⋃ _ : i ∈ (univ : Set ι), L i) =
     (TowerReduction.composeTori C D).complement ×ˢ T.full := by rw [Composition.complement_eq]; simp [union_prod,L]; congr! 1; ext x; simp
 have Y : p.patch ∪ (⋃ i,⋃ _ : i∈(univ:Set ι), (B i).patch)=p.patch ∪ ⋃ i,(B i).patch := by simp
 refine ⟨{
   patch := _
   subset := union_subset_union p.subset (iUnion_mono (fun i => (B i).subset))
   graph := q'.cast H Y
   outer_marking := fun x y r t => Or.inl (p.outer_marking x y r t)
   inner_marking := fun i x y s h => Or.inr ⟨i.1, mem_univ _, f i.1 _ _ ((B i.1).inner_marking i.2 x y s h)⟩
   attaching_contact := ?_
   exit_contact i := ?_ }, rfl⟩
 · intro x u; rcases u with ⟨k, v⟩; apply p.attaching_contact; refine ⟨k.elim id (fun e => ?_), v⟩
   obtain ⟨i, g⟩ := mem_iUnion.mp e; exact (disjoint_left.mp (w.avoids_attaching i) v ((B i).subset g)).elim
 intro x u; rcases u with ⟨h, t⟩; apply (B i.1).exit_contact i.2; refine ⟨?_, t⟩
 rcases h with h|h; · exact (disjoint_left.mp (w.avoids_exits i.1 i.2) (p.subset h) t).elim
 obtain ⟨j, v⟩ := mem_iUnion.mp h; by_cases l : i.1 = j; exact l.symm ▸ v
 exact (disjoint_left.mp (w.disjoint_children l) ((b i.1).exit_subset i.2 t) ((B j).subset v)).elim

omit [∀ (i : ι), Finite (κ i)] in
lemma Stage.AdmitsModel.append (u : a.AdmitsModel C) (d : ∀ i, (b i).AdmitsModel (D i)) :
    (w.attach a b).AdmitsModel (TowerReduction.composeTori C D) := by
 intro V v m; filter_upwards [u _ v (subset_union_left.trans m), eventually_all.mpr (show ∀i, _ from
    fun i => d i _ v ((subset_iUnion (fun i => (b i).side) i).trans (subset_union_right.trans m)))] with x k W
 intro T r c; obtain ⟨p, u⟩ := k T r c; choose b wm using fun i => W i T r c
 obtain ⟨h, v⟩ := glue_models w p b; exact ⟨h, v.symm ▸ union_subset u (iUnion_subset wm)⟩

end

end OAI.Geometry.DiskEmbedding.TowerReduction

namespace OAI.Geometry.DiskEmbedding.TowerReduction

open Function Set Filter _root_.Topology TopologicalSpace Metric Replication HandleStages
  OAI.Topology.InvarianceOfDomain OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion

noncomputable section

abbrev Turn := AddCircle (1 : ℝ)

def turnHomeo : Turn ≃ₜ UnitCircle := AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)

def squareParam (x : ℝ) : Topology.Cell.SquareCircle := squareCircleHomeo.symm (turnHomeo x)

def coreParam (x : ℝ) : TorusChart := (0, squareParam x)

@[fun_prop] theorem continuous_squareParam : Continuous squareParam :=
  squareCircleHomeo.symm.continuous.comp (turnHomeo.continuous.comp (AddCircle.continuous_mk' _))

@[fun_prop] theorem continuous_coreParam : Continuous coreParam :=
  continuous_const.prodMk continuous_squareParam

@[simp] lemma coreParam_mem (x : ℝ) : coreParam x ∈ solidTorus := by simp [coreParam]

lemma periodic_coreParam : Periodic coreParam 1 :=
  fun x => Prod.ext rfl (congrArg (squareCircleHomeo.symm ∘ turnHomeo) (show ((↑(x+1)) : Turn) =
        x from by rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]))

lemma surjOn_squareParam (x : Topology.Cell.SquareCircle) : ∃ r ∈ Icc 0 1, squareParam r = x := by
 let y := turnHomeo.symm (squareCircleHomeo x)
 obtain ⟨r, v, u⟩ := (show y ∈ ((fun x : ℝ => (↑x : Turn)) '' Icc 0 1) from by rw [show Icc (0 : ℝ) 1 = Icc 0 (0+1) from by simp]; exact (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm ▸ (mem_univ y))
 refine ⟨r, v, ?_⟩; unfold squareParam; dsimp only at u; rw [u]; simp [y]

variable {M : Type*} [PseudoMetricSpace M] {h k : ℝ→ M}

abbrev OscillationLE (h : ℝ→M) (ε a b : ℝ) := ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (h x) (h y) ≤ ε

inductive SmallSubdivision (h : ℝ→M) (ε : ℝ) : ℕ→ℝ→ℝ→Prop
 | nil x : SmallSubdivision h ε 0 x x
 | cons {x y z n} : x<y → OscillationLE h ε x y → SmallSubdivision h ε n y z → SmallSubdivision h ε (n+1) x z

namespace SmallSubdivision
variable {x y a b c ε δ : ℝ} {m n : ℕ}

lemma le (p : SmallSubdivision h ε n x y) : x ≤ y := by induction p with
| nil=> exact le_rfl
| cons h _ _ k=> exact le_trans h.le k
lemma lt (p : SmallSubdivision h ε (n+1) x y) : x<y := by cases p with | cons h _ k=> exact lt_of_lt_of_le h k.le

lemma single (p : SmallSubdivision h ε 1 x y) : OscillationLE h ε x y := by cases p with | cons h t k=> cases k; exact t

lemma append (p : SmallSubdivision h ε m a b) (q : SmallSubdivision h ε n b c) :
    SmallSubdivision h ε (m+n) a c := by
 induction p with
 | nil => rw [Nat.zero_add]; exact q
 | cons h s r IH=> rw [Nat.succ_add]; exact .cons h s (IH q)

lemma split (p : SmallSubdivision h ε (m+n) a b) :
    ∃ c, SmallSubdivision h ε m a c ∧ SmallSubdivision h ε n c b := by
 induction m generalizing a
 · exact ⟨a, nil _, by simpa using p⟩
 rename_i k IH; rw [Nat.succ_add] at p; cases p with | cons t s r=> obtain ⟨q,d,u⟩:=IH r; exact ⟨q,cons t s d,u⟩

lemma map_increasing {μ : ℝ→ℝ} (u : StrictMono μ) (p : SmallSubdivision h ε n a b)
  (t : ∀ x y, a ≤ x → x < y → y ≤ b → OscillationLE h ε x y → OscillationLE k δ (μ x) (μ y)) :
    SmallSubdivision k δ n (μ a) (μ b) := by
 induction p with
 | nil=> exact nil _
 | cons x h p R=> exact cons (u x) (t _ _ le_rfl x p.le h) (R (fun _ _ l=> t _ _ (le_trans x.le l)))

lemma map_decreasing {μ : ℝ→ℝ} (u : StrictAnti μ) (p : SmallSubdivision h ε n a b)
  (t : ∀ x y, a ≤ x → x < y → y ≤ b → OscillationLE h ε x y → OscillationLE k δ (μ y) (μ x)) :
    SmallSubdivision k δ n (μ b) (μ a) := by
 induction p with
 | nil=> exact nil _
 | cons x h p R=> exact (R (fun _ _ l=> t _ _ (le_trans x.le l))).append (cons (u x) (t _ _ le_rfl x p.le h) (nil _))

end SmallSubdivision

end

end OAI.Geometry.DiskEmbedding.TowerReduction

namespace OAI.Geometry.DiskEmbedding.TowerReduction

open Function Set Filter _root_.Topology TopologicalSpace Metric Replication HandleStages
  OAI.Topology.InvarianceOfDomain OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion

noncomputable section

variable {M : Type*} [PseudoMetricSpace M] {a b x y ε δ : ℝ} {f g : ℝ→M}

def foldAngle (a b s : ℝ) := a+ (2*(b-a)) * min s (1-s)

private def risingTime (a b x : ℝ) := (x-a)/(2*(b-a))

private def fallingTime (a b x : ℝ) := 1-risingTime a b x

variable (h : a < b)
include h
private theorem strictMono_risingTime : StrictMono (risingTime a b) :=
  fun x y k => by unfold risingTime; gcongr

private theorem strictAnti_fallingTime : StrictAnti (fallingTime a b) :=
  fun _ _ k => sub_lt_sub_left (strictMono_risingTime h k) 1

omit h in
private theorem risingTime_left (_h : a < b) : risingTime a b a = 0 := by simp [risingTime]

private theorem risingTime_right : risingTime a b b = 2⁻¹ := by
  unfold risingTime; field_simp; rw [div_self (by linarith)]

private lemma foldAngle_rising {c d : ℝ} (p : a ≤ c) (q : d ≤ b) :
    ∀ x ∈ Icc (risingTime a b c) (risingTime a b d),
    x ∈ Topology.EmbeddedArc.interval ∧ foldAngle a b x ∈ Icc c d := by
 intro x k; have i : 0 ≤ x := risingTime_left h ▸ le_trans ((strictMono_risingTime h).monotone p) k.1
 have e : x ≤ 2⁻¹ := risingTime_right h ▸ k.2.trans ((strictMono_risingTime h).monotone q)
 refine ⟨⟨i, by linarith⟩, ?_⟩; obtain ⟨l, m⟩ := k
 unfold foldAngle; rw [min_eq_left (by linarith)]
 replace l := (div_le_iff₀ (by linarith : 0 < 2*(b-a))).1 (show risingTime a b c ≤ _ from l)
 replace m := (le_div_iff₀ (by linarith : 0 < 2*(b-a))).1 (show _ ≤ risingTime a b d from m)
 constructor <;> nlinarith

private lemma foldAngle_falling {c d : ℝ} (p : a ≤ c) (q : d ≤ b) :
    ∀ x ∈ Icc (fallingTime a b d) (fallingTime a b c),
    x ∈ Topology.EmbeddedArc.interval ∧ foldAngle a b x ∈ Icc c d := by
 rintro x ⟨l, m⟩; unfold fallingTime at l m
 obtain ⟨⟨i, e⟩, f⟩ := foldAngle_rising h p q (1-x) ⟨by linarith, by linarith⟩
 exact ⟨⟨by linarith, by linarith⟩, (by simpa [foldAngle, min_comm] using f)⟩

private lemma foldAngle_upper {x} (_q : x ≤ b) : ∀ z ∈ Icc (risingTime a b x) (fallingTime a b x),
    z ∈ Icc (risingTime a b x) (risingTime a b b) ∨ z ∈ Icc (fallingTime a b b)
      (fallingTime a b x) := by
 have H : risingTime a b b=fallingTime a b b := by unfold fallingTime; rw [risingTime_right h]; norm_num
 intro z e; exact (le_total z (risingTime a b b)).imp (fun z' => ⟨e.1, z'⟩) (fun z' => ⟨H ▸ z', e.2⟩)

theorem foldAngle_mem {x} (t : x ∈ Topology.EmbeddedArc.interval) : foldAngle a b x ∈ Icc a b := by
 obtain ⟨j, k⟩ := t; refine (foldAngle_upper h (x := a) h.le _ (by rw [fallingTime, risingTime_left h]; simp [j, k])).elim
   (fun v => (foldAngle_rising h le_rfl le_rfl _ v).2) (fun v => (foldAngle_falling h le_rfl le_rfl _ v).2)

private lemma foldAngle_lower {x} (_q : x ≤ b) : ∀ z ∈ Icc (fallingTime a b x) (risingTime a b x+1),
    z ∈ Icc (fallingTime a b x) (fallingTime a b a) ∨ z-1 ∈ Icc (risingTime a b a)
      (risingTime a b x) := by
 rintro z ⟨u,v⟩; rw [show fallingTime a b a=1 from (by rw [fallingTime, risingTime_left h, sub_zero]), risingTime_left h]; rcases le_total z 1 with H|H
 · exact Or.inl ⟨u, H⟩
 exact Or.inr ⟨by linarith, by linarith⟩

/-- Folding gives a subdivision with one fewer piece on each half of the periodic path. -/
theorem SmallSubdivision.mirror_fold {n} (u : SmallSubdivision f ε (n+2) a b) (v : Periodic g 1)
    (w : ∀ l r, OscillationLE f ε l r → ∀ x ∈ Topology.EmbeddedArc.interval, ∀y ∈
        Topology.EmbeddedArc.interval, foldAngle a b x ∈ Icc l r → foldAngle a b y ∈ Icc l r →
        dist (g x) (g y) ≤ δ) :
    ∃ c, SmallSubdivision g δ ((n+1)+(n+1)) c (c+1) := by
 obtain ⟨x, s, p⟩ := (show SmallSubdivision f ε (1+(n+1)) a b by convert u using 1; omega).split
 obtain ⟨y, U, t⟩ := p.split (m := n) (n := 1)
 have F := s.lt; have G := U.le; have E := t.lt
 have S := risingTime_left h; have B := risingTime_right h
 have J l r (d : OscillationLE f ε l r) (K : ℝ→Prop) (L : ∀ z, K z → z ∈
       Topology.EmbeddedArc.interval ∧ foldAngle a b z ∈ Icc l r) :=
   fun x hx y hy => w l r d x (L x hx).1 y (L y hy).1 (L x hx).2 (L y hy).2
 have p1 : SmallSubdivision g δ n (risingTime a b x) (risingTime a b y) :=
   SmallSubdivision.map_increasing (strictMono_risingTime h) U
   (fun l r z _ m u => J l r u _ (foldAngle_rising h (le_trans F.le z) (m.trans E.le)))
 have p2 : SmallSubdivision g δ n (fallingTime a b y) (fallingTime a b x) :=
   SmallSubdivision.map_decreasing (strictAnti_fallingTime h) U
   (fun l r z _ m u => J l r u _ (foldAngle_falling h (le_trans F.le z) (m.trans E.le)))
 have T := strictMono_risingTime h E; have W := strictMono_risingTime h F
 let C := (Icc (fallingTime a b x) (risingTime a b x+1))
 have w0 : ∀ z ∈ C, ∃ t ∈ Topology.EmbeddedArc.interval, g t = g z ∧ foldAngle a b t ∈ Icc a x :=
   fun z k => by
   rcases foldAngle_lower h (G.trans E.le) z k with u|u
   · have U := foldAngle_falling h (a := a) le_rfl (G.trans E.le) z u; exact ⟨_, U.1, rfl, U.2⟩
   have U := foldAngle_rising h le_rfl (G.trans E.le) (z-1) u; exact ⟨_, U.1, v.sub_eq z, U.2⟩
 have p3 : SmallSubdivision g δ 1 (risingTime a b y) (fallingTime a b y) := .cons (by unfold fallingTime; linarith) (J _ _ t.single _
    (fun x e => (foldAngle_upper h E.le x e).elim (foldAngle_rising h (F.le.trans G) le_rfl x) (foldAngle_falling h (F.le.trans G) le_rfl x))) (.nil _)
 have p4 : OscillationLE g δ (fallingTime a b x) (risingTime a b x+1) := fun u m v n => by
   obtain ⟨l, r, z, k⟩ := w0 u m; obtain ⟨L, R, Z, K⟩ := w0 v n
   rw [← z, ← Z]; exact w _ _ s.single _ r _ R k K
 have p4' := SmallSubdivision.cons (by unfold fallingTime; linarith) p4 (.nil _)
 exact ⟨_, (show n+1+n+1 = n+1+(n+1) by omega) ▸ (((p1.append p3).append p2).append p4')⟩

end

end OAI.Geometry.DiskEmbedding.TowerReduction

namespace OAI.Geometry.DiskEmbedding.TowerReduction

open Function Set Filter _root_.Topology TopologicalSpace Metric HandleStages Replication
  OAI.Topology.Shrinking OAI.Topology.InvarianceOfDomain Stage
open scoped OAI.Topology.InvarianceOfDomain.OnePointInversion Replication

noncomputable section
variable {ι : Type} [Finite ι] {p : AttachingChart} {ε δ : ℝ}

abbrev ApproximatesFold (l r δ : ℝ) (q : TorusEmbedding) :=
  ∀ x ∈ solidTorus, ∀ s ∈ Topology.EmbeddedArc.interval, x.2 = squareParam s →
    dist (q.e x) (coreParam (foldAngle l r s)) ≤ δ

def AdmitsFolds (u : Stage p ι) := ∀ a b : ℝ, a < b → b < a+1 → ∀ ε > 0, ∃ C : DisjointTori ι,
     u.AdmitsModel C ∧ (∀i, ApproximatesFold a b ε (C.embedding i) ∨ ApproximatesFold b (a+1) ε
         (C.embedding i))

def AdmitsCoreApprox (u : Stage p ι) := ∀ ε > 0, ∃ C : DisjointTori ι,
     u.AdmitsModel C ∧ (∀i, ∀x ∈ solidTorus, dist ((C.embedding i).e x) (0, x.2) ≤ ε)

def HasPlugs (C : DisjointTori ι) := ∀ i, Nonempty (TorusPlug C i)

variable {M : Type*} [PseudoMetricSpace M] (f : TorusChart→ M)

def SubdivisionBound (f : TorusChart→ M) (ε : ℝ) : ℕ→Prop
| 0=> ∀ x∈solidTorus,∀ y∈solidTorus, dist (f x) (f y) ≤ ε
| n+1=> ∃ a, SmallSubdivision (f ∘ coreParam) ε (n+1+(n+1)) a (a+1)

namespace SubdivisionBound
variable {n : ℕ} {q : Stage p ι} (h : ContinuousOn f solidTorus) (e : ε < δ)

private def OscillationMargin (f : TorusChart→ M) (ε δ t : ℝ) :=
  ∀ x ∈ solidTorus, ∀y ∈ solidTorus, ∀v ∈ solidTorus, ∀w ∈ solidTorus,
  dist x v ≤ t → dist y w ≤ t → dist (f x) (f y) ≤ ε → dist (f v) (f w) ≤ δ
include h e
private lemma exists_margin : ∃ t > 0, OscillationMargin f ε δ t := by
 obtain ⟨t, v, d⟩ :=
   Metric.uniformContinuousOn_iff.mp (compact_solidTorus.uniformContinuousOn_of_continuous h)
     ((δ-ε)/2) (by linarith)
 refine ⟨t/2, half_pos v, fun x x' y y' l l' m m' k s w => ?_⟩
 have H := d x x' l l' (lt_of_le_of_lt k (half_lt_self v))
 have V := d y y' m m' (lt_of_le_of_lt s (half_lt_self v))
 linarith [dist_triangle (f l) (f x) (f y), dist_triangle (f l) (f y) (f m), dist_comm (f l) (f x)]

omit [Finite ι] in
lemma preserve_bound (u : AdmitsCoreApprox q) (p : SubdivisionBound f ε n) :
    ∃ C, q.AdmitsModel C ∧ ∀i, SubdivisionBound (f ∘ (C.embedding i).e) δ n := by
 obtain ⟨t, v, d⟩ := exists_margin f h e
 obtain ⟨C, x, a⟩ := u _ v
 refine ⟨C, x, fun i => ?_⟩; have b : MapsTo (C.embedding i).e solidTorus solidTorus := image_subset_iff.mp ((C.inside i).trans interior_subset)
 cases n with
 | zero=> exact fun x x' y y'=> le_trans (p _ (b x') _ (b y')) e.le
 | succ n=>
   obtain ⟨x, k⟩ := p; refine ⟨x, SmallSubdivision.map_increasing strictMono_id k (fun x y _ _ _ m z u w i' => ?_)⟩
   have l (x) : dist (coreParam x) ((C.embedding i).e (coreParam x))≤t := by rw [dist_comm]; exact a i _ (coreParam_mem _)
   exact d _ (coreParam_mem z) _ (coreParam_mem w) _ (b (coreParam_mem _)) _ (b (coreParam_mem _))
     (l _) (l _) (m _ u _ i')

omit h e in
private theorem reduce_of_fold {c : TorusEmbedding} {v l r : ℝ} (p : l < r)
    (m : SmallSubdivision (f ∘ coreParam) ε (n+1) l r) (c' : c.solid ⊆ interior solidTorus)
    (u : OscillationMargin f ε δ v) (w : ApproximatesFold l r v c) : SubdivisionBound
      (f ∘ c.e) δ n := by
 have b : MapsTo c.e solidTorus solidTorus := image_subset_iff.mp (c'.trans interior_subset)
 have D x (i : x ∈ solidTorus) s (t : s ∈ Topology.EmbeddedArc.interval)
     (v' : x.2 = squareParam s) := w x i s t v'
 have H {A B : ℝ} (g : OscillationLE (f ∘ coreParam) ε A B) x y (x' : x ∈ solidTorus)
     (y' : y ∈ solidTorus) s t (i : s ∈ Topology.EmbeddedArc.interval)
     (j : t ∈ Topology.EmbeddedArc.interval)
    (k : x.2 = squareParam s) (L : y.2 = squareParam t) (w : foldAngle l r s ∈ Icc A B) (m : foldAngle l r t ∈ Icc A B) : dist (f (c.e x)) (f (c.e y)) ≤ δ :=
   u _ (coreParam_mem _) _ (coreParam_mem _) _ (b x') _ (b y') (by rw [dist_comm]; exact D _ x' _ i k) (by rw [dist_comm]; exact D _ y' _ j L) (g _ w _ m)
 cases n with
 | zero=>
   intro x x' y y'; obtain ⟨s, v, w⟩ := surjOn_squareParam x.2; obtain ⟨t, u, w'⟩ := surjOn_squareParam y.2
   exact H m.single _ _ x' y' _ _ v u w.symm w'.symm (foldAngle_mem p v) (foldAngle_mem p u)
 | succ n=> exact SmallSubdivision.mirror_fold p m (fun x=> congrArg (f ∘ c.e) (periodic_coreParam x)) (fun l r v x p y a u m=> H v _ _ (coreParam_mem _) (coreParam_mem _)
    _ _ p a rfl rfl u m)

omit [Finite ι] in
lemma reduce_bound (q' : AdmitsFolds q) (p : SubdivisionBound f ε (n+1)) :
    ∃ C, q.AdmitsModel C ∧ ∀i, SubdivisionBound (f ∘ (C.embedding i).e) δ n := by
 obtain ⟨x, k⟩ := p; obtain ⟨t, b, e⟩ := exists_margin f h e
 obtain ⟨y, A, B⟩ := k.split
 obtain ⟨C, v, m⟩ := q' _ _ A.lt B.lt _ b
 exact ⟨C, v, fun i => (m i).elim (reduce_of_fold f A.lt A (C.inside i) e)
     (reduce_of_fold f B.lt B (C.inside i) e)⟩

end SubdivisionBound

end

end OAI.Geometry.DiskEmbedding.TowerReduction

namespace OAI.Geometry.DiskEmbedding.TowerReduction

open Function Set Filter _root_.Topology TopologicalSpace Metric HandleStages Replication
  OAI.Topology.Shrinking OAI.Topology.InvarianceOfDomain Stage
open scoped OAI.Topology.InvarianceOfDomain.OnePointInversion Replication

noncomputable section

inductive HasHeight : (n : ℕ) → {ι : Type} → [Finite ι] → {s : AttachingChart} → Stage s ι → Prop
 | of_plugs {ι : Type} [Finite ι] {s} {p : Stage s ι} (C : DisjointTori ι) : p.AdmitsModel C → HasPlugs C → HasHeight 0 p
 | extend_core {ι : Type} [Finite ι] {κ : ι→Type} [∀ i,Finite (κ i)] {s n} (a : Stage s ι) (b : Children (κ:=κ) a)
     (w : Attachable a b) : (∀i, HasHeight n (b i)) → AdmitsCoreApprox a → HasHeight n (w.attach a b)
 | extend_fold {ι : Type} [Finite ι] {κ : ι→Type} [∀ i,Finite (κ i)] {s n} (a : Stage s ι) (b : Children (κ:=κ) a)
     (w : Attachable a b) : (∀i, HasHeight n (b i)) → AdmitsFolds a → HasHeight (n+1) (w.attach a b)

namespace HasHeight
variable {ι : Type} [Finite ι] {p : AttachingChart} {a : Stage p ι}
   {M : Type*} [MetricSpace M]

private lemma apply_step (a : Stage p ι) {κ : ι→Type} [∀ i, Finite (κ i)] (b : Children (κ := κ) a)
    (w : Attachable a b)
    (f : TorusChart→ M) (u : ContinuousOn f solidTorus) (C : DisjointTori ι) (c : a.AdmitsModel C)
      {ε δ : ℝ} {n : ℕ}
    (H : ∀ i, SubdivisionBound (f ∘ (C.embedding i).e) ε n) (v : ε < δ)
    (r : ∀ i, ∀ f : TorusChart→M, ∀ ε δ, SubdivisionBound f ε n → ContinuousOn f solidTorus → ε <
        δ → ∃ D, (b i).AdmitsModel D ∧ HasPlugs D ∧ ∀i, SmallImage δ f (D.embedding i).solid) :
    ∃ D, (w.attach a b).AdmitsModel D ∧ HasPlugs D ∧ ∀ i, SmallImage δ f (D.embedding i).solid := by
 choose D p q K using fun i => r i (f ∘ (C.embedding i).e) ε δ (H i) (u.comp (C.embedding i).embeds.continuous.continuousOn
   (fun x y => interior_subset (C.inside i (mem_image_of_mem _ y)))) v
 refine ⟨TowerReduction.composeTori C D, c.append w p, fun ⟨x, t⟩ => Composition.exists_plug C D x t
     (q _ _), fun ⟨i, j⟩ x u z k => ?_⟩
 rw [Composition.solid_eq] at u k; obtain ⟨x, t, rfl⟩ := u; obtain ⟨z, w, rfl⟩ := k; exact K i j x t z w

lemma exists_small_tori {n : ℕ} (t : HasHeight n a) (f : TorusChart→M) (ε δ)
    (p' : SubdivisionBound f ε n) (c : ContinuousOn f solidTorus) (w : ε < δ) :
    ∃ D, a.AdmitsModel D ∧ HasPlugs D ∧ ∀ i, SmallImage δ f (D.embedding i).solid := by

 induction t generalizing f ε δ with
 | of_plugs C h u=> exact ⟨C,h,u,fun i x v y b=> lt_of_le_of_lt (p' x (interior_subset (C.inside i v)) y (interior_subset (C.inside i b))) w⟩
 | extend_core a b j _ h r=>
   obtain ⟨C, v, t⟩ := SubdivisionBound.preserve_bound f c (show ε < (ε+δ)/2 by linarith) h p'; exact apply_step _ _ _ f c C v t (by linarith) r
 | extend_fold a b j _ h r=>
   obtain ⟨C, v, t⟩ := SubdivisionBound.reduce_bound f c (show ε < (ε+δ)/2 by linarith) h p'; exact apply_step _ _ _ f c C v t (by linarith) r

end HasHeight

lemma eventually_subdivisionBound {M} [MetricSpace M] {h : TorusChart→M} (c : Continuous h) {δ : ℝ}
    (d : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, SubdivisionBound h δ n := by
 obtain ⟨ε, s, p⟩ :=
   Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
       (s := Topology.EmbeddedArc.interval) (c.comp continuous_coreParam).continuousOn) δ d
 have l : ∀ᶠ n : ℕ in atTop, (1 : ℝ)/((n : ℝ)+(n : ℝ)) < ε := by
   obtain ⟨n, v⟩ := exists_nat_gt (1/ε)
   filter_upwards [eventually_ge_atTop n] with k b
   have i : 0 < (n : ℝ) := lt_trans (by positivity) v; have q' : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr b
   rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ s] at v; nlinarith
 filter_upwards [l, eventually_gt_atTop 0] with n v z
 cases n with
 | zero => exfalso; omega
 | succ n=>
  let m := n+1+(n+1); have t : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  let y (x : ℕ) : ℝ := x / (m : ℝ)
  have Y : y m=1 := div_self t.ne'; have Y' : y 0=0 := by simp [y]
  have k : StrictMono y := by intro x q w; unfold y; gcongr
  have a (j : ℕ) (t' : j ≤ m) : SmallSubdivision (h ∘ coreParam) δ j 0 (y j) := by
    induction j with
    | zero => rw [Y']; exact SmallSubdivision.nil _
    | succ j IH=>
      have J := Nat.lt_succ_self j; refine (IH (by omega)).append (.cons (k J) ?_ (.nil _))
      have L : Icc (y j) (y (j+1)) ⊆ Topology.EmbeddedArc.interval := Icc_subset_Icc (by unfold y; positivity) (Y ▸ k.monotone t')
      intro x w z q; refine (p x (L w) z (L q) ?_).le
      apply lt_of_le_of_lt _ v; rw [← show (m : ℝ) = _ from Nat.cast_add (n+1) (n+1), Real.dist_eq]
      have D : y (j+1)-y j=1/(m:ℝ) := by unfold y; push_cast; ring
      have b := w.1; have k := w.2; have v := q.1; have V := q.2; apply abs_le.mpr; constructor <;> linarith
  exact ⟨0, by simpa only [Y, zero_add] using a m le_rfl⟩

end

end OAI.Geometry.DiskEmbedding.TowerReduction

namespace OAI.Geometry.DiskEmbedding.TowerReduction

open Function Set Filter _root_.Topology TopologicalSpace Metric HandleStages Replication
  OAI.Topology.Shrinking OAI.Topology.InvarianceOfDomain Stage
open scoped OAI.Topology.InvarianceOfDomain.OnePointInversion Replication

noncomputable section

variable {p : AttachingChart} {H : StageCondition} {δ : ℝ}

structure NestedStage (H : StageCondition) (p : AttachingChart) (U : Set Ambient) (n : ℕ) where
  subregion : Set Ambient
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lo_lt_hi : lo < hi
  hi_le_one : hi ≤ 1
  Index : Type
  [fin : Finite Index]
  stage : Stage (p.scale hi (pos.trans lo_lt_hi) hi_le_one) Index
  outside_subset : stage.carrier \ U ⊆ attachingImage (p.scale hi (pos.trans lo_lt_hi) hi_le_one)
  height : HasHeight n stage
  spine : Index→ Set Ambient
  isStageSpine i : StageSpine stage.carrier U H (stage.exit i) (spine i)
  disjoint : Pairwise (Disjoint on spine)
  inward : (p.scale lo pos (le_trans lo_lt_hi.le hi_le_one)).FacesInward subregion
  subset : subregion ⊆ U
  disjoint_boundary : Disjoint (closure subregion) stage.side
  disjoint_spines : ∀ i, Disjoint subregion (spine i)
  valid : H.holds (p.scale lo pos (lo_lt_hi.le.trans hi_le_one)) subregion

attribute [instance] NestedStage.fin
variable {n : ℕ} {U : Set Ambient} (x : NestedStage H p U n)
include x
private theorem exists_repeatablePatch (δ : ℝ) (w : 0 < δ)
    (h : SubdivisionBound (id : TorusChart→TorusChart) (δ/2) n) :
    Nonempty (RepeatablePatch p U H δ) := by
 let q := x.stage
 have R := x.pos.trans x.lo_lt_hi
 obtain ⟨C, j, k, e⟩ := x.height.exists_small_tori id _ δ h continuousOn_id (half_lt_self w)
 obtain ⟨s, m, v, l⟩ := ((show ∀ᶠ s in 𝓝[<] (1 : ℝ), x.lo/x.hi < s from nhdsWithin_le_nhds
   (Ioi_mem_nhds (by simpa [div_lt_iff₀ R] using x.lo_lt_hi))).and ((j _ (isClosed_closure (s:=x.subregion)).isOpen_compl x.disjoint_boundary.symm.le_compl_right).and self_mem_nhdsWithin)).exists

 obtain ⟨t, h, L⟩ := exists_between (show s < 1 from l)
 obtain ⟨y, a', b⟩ := exists_between L
 let I : HeightInterval := ⟨t, y, a'⟩
 let a : RadiusParam I :=
   { r := id,
     cont := continuousOn_id,
     strictMonoOn := strictMono_id.strictMonoOn _,
     pos := (div_pos x.pos R).trans (m.trans h),
     bound := b }
 obtain ⟨p', g⟩ := v I a h
 have Q z y t : torusPoint (p.scale x.hi R x.hi_le_one) z y (a.r t)=torusPoint p z y ((scaleRadius a x.hi R x.hi_le_one).r t) := by dsimp only [torusPoint,polarPoint,attachingPoint,scaleRadius]; rw [mul_smul]; rfl
 let G : SpinedPatch p U H (scaleRadius a x.hi R x.hi_le_one) δ := {
  Index := x.Index
  tori := C
  carrier := p'.patch
  child := q.exit
  radii := fun _ => a
  patch := {
   graph := p'.graph
   outer_marking := fun w y s z => Q w y s ▸ p'.outer_marking w y s z
   inner_marking := p'.inner_marking
   outside_subset:=by rintro z ⟨f,v⟩; obtain ⟨x,y,s,r',m⟩:=p'.attaching_contact ⟨f,x.outside_subset ⟨p'.subset f,v⟩⟩; exact ⟨x,y,s,r',m.trans (Q _ _ _)⟩ }
  small_tori := e
  plugs := k
  spines := x.spine
  isStageSpine i := { (x.isStageSpine i) with stage_in_nhds S o T := by obtain ⟨A, h, v, t⟩ := (x.isStageSpine i).stage_in_nhds S o T; exact ⟨A, h, v, t.mono_right p'.subset⟩ }
  disjoint_spines := x.disjoint }
 refine ⟨⟨_, _, G, x.lo, x.pos, ?_, _, x.subset, x.inward, ?_, x.valid⟩⟩
 · change x.lo < x.hi*t; exact (div_lt_iff₀ R).mp (m.trans h) |>.trans_le (mul_comm ..).le
 refine disjoint_union_right.mpr ⟨Disjoint.mono subset_closure g disjoint_compl_right,
     disjoint_iUnion_right.mpr x.disjoint_spines⟩

omit x in

def HasArbitraryHeight (H : StageCondition) :=
  ∀ p U, p.FacesInward U → H.holds p U → ∃ᶠ n in atTop, Nonempty (NestedStage H p U n)

omit x in

theorem replicates_of_hasArbitraryHeight (h : HasArbitraryHeight H) : H.Replicates := by
 intro p U s t δ w; obtain ⟨n, H, k⟩ := ((h p U s t).and_eventually (eventually_subdivisionBound (h := id (α := TorusChart)) continuous_id (δ := δ/2) (half_pos w))).exists
 exact H.elim fun H => exists_repeatablePatch H _ w k

end

end OAI.Geometry.DiskEmbedding.TowerReduction
