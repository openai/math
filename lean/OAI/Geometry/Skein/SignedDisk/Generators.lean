import OAI.Geometry.Skein.SignedDisk.Generators.Cones
import OAI.Geometry.Skein.SignedDisk.Generators.DefiningFunction
import OAI.Geometry.Skein.SignedDisk.Generators.MovieSpan
import OAI.Geometry.Skein.SignedDisk.MovieMap.Reframing

/-!
A finite family of tangles generates each sector and actual movie maps span the required hom spaces.
-/

/-! Smooth bounding sheet via freezing the two axial coordinates in a global defining function. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false

structure TransverseExtension (X Y : MovieMap.BasedTangle p q) where
  definingMap : SpaceTime → TransversePlane
  boundaryDefiningFunction : BoundaryDefiningFunction X Y definingMap
  trans : ∀ z, definingMap z = 0 → Surjective (fderiv ℝ definingMap z)
  frameChange : SpaceTime → (TransversePlane →L[ℝ] TransversePlane)
  surj (z) : Surjective (frameChange z)
  pos (z) : 0 < (frameChange z).toLinearMap.det
  exact_side (b t v) : frameChange (t, endpt b, v) = ContinuousLinearMap.id ℝ TransversePlane
  jet : ∀ z ∈ boxBoundary, z ∈ MovieMap.support (boundaryData X Y) →
    fderiv ℝ definingMap z = (frameChange z).comp (boundaryData X Y z)
  cutoff : Cutoff
  preserves : ∀ b, cutoff.Preserves (endTangle X Y b)

lemma transverseExtension (X Y : MovieMap.BasedTangle p q) :
    Nonempty (TransverseExtension X Y) := by
  obtain ⟨k, a⟩ := Cutoff.still X Y
  obtain ⟨G, h, w⟩ := boundaryDefiningFunction_transverse X Y
  let I := ContinuousLinearMap.id ℝ TransversePlane
  have u (z : SpaceTime) :
      ∃ L : TransversePlane →L[ℝ] TransversePlane, Surjective L ∧ 0 < L.toLinearMap.det ∧
      (∀ b, z.2.1 = endpt b → L = I) ∧
      (z ∈ boxBoundary → z ∈ MovieMap.support (boundaryData X Y) → fderiv ℝ G z = L.comp (boundaryData X Y z)) := by
    by_cases m : z ∈ boxBoundary ∧ z ∈ MovieMap.support (boundaryData X Y)
    · obtain ⟨L, p, s, t, d⟩ := h.seam z m.1 m.2
      refine ⟨L, s, p, fun b e => t ?_, fun _ _ => d⟩
      rcases z with ⟨y, x, v⟩
      change x = _ at e
      subst x
      exact edgeTracks_all X Y b (boxNorm_le.mp (le_of_eq m.1)).1 m.2
    · exact ⟨I, surjective_id, by simp [I], fun _ _ => rfl, fun l r => (m ⟨l, r⟩).elim⟩
  choose L s p t d using u
  exact ⟨⟨G, h, w, L, s, p, fun _ _ _ => t _ _ rfl, d, k, a⟩⟩

lemma endpt_exit (b : Bool) : endpt b ∉ basin := by
  cases b
  · exact fun h => lt_irrefl _ h.1
  · exact fun h => lt_irrefl _ h.2

namespace TransverseExtension

variable {X Y : MovieMap.BasedTangle p q} (d : TransverseExtension X Y)

def reparameterized := d.definingMap ∘ d.cutoff.warp

private def endpointMap (z : SpaceTime) := (d.cutoff.reparam z.1, z.2)

lemma warp_mark (z : SpaceTime) :
    d.cutoff.warp z ∈ MovieMap.support (boundaryData X Y) ↔ d.endpointMap z ∈ MovieMap.support (boundaryData X Y) :=
  ((productRegion_holds _ _).mem).trans
    ((d.preserves (sideSign (d.cutoff.reparam z.1)) _ _ 0 0).2.trans
        (productRegion_holds _ _).mem.symm)

private lemma warp_boundaryData (z : SpaceTime) :
    (boundaryData X Y (d.cutoff.warp z)).comp (fderiv ℝ d.cutoff.warp z) =
      boundaryData X Y (d.endpointMap z) := by
  apply ContinuousLinearMap.ext
  rcases z with ⟨t, x, v⟩
  rintro ⟨a, b, w⟩
  rw [ContinuousLinearMap.comp_apply, d.cutoff.warp_d]
  exact (d.preserves _ x v b w).1

lemma reparameterized_cd : ContDiff ℝ ∞ d.reparameterized :=
  d.boundaryDefiningFunction.smooth.comp d.cutoff.warp_cd

lemma reparameterized_deriv (z : SpaceTime) :
    fderiv ℝ d.reparameterized z =
      (fderiv ℝ d.definingMap (d.cutoff.warp z)).comp (fderiv ℝ d.cutoff.warp z) :=
  fderiv_comp z (d.boundaryDefiningFunction.smooth.differentiable (by simp) _)
    (d.cutoff.warp_cd.differentiable (by simp) _)

private lemma derivative {z} (b : d.cutoff.warp z ∈ boxBoundary) :
    (d.reparameterized z = 0 ↔ d.endpointMap z ∈ MovieMap.support (boundaryData X Y)) ∧
    (d.reparameterized z = 0 →
      fderiv ℝ d.reparameterized z = (d.frameChange (d.cutoff.warp z)).comp (boundaryData X Y (d.endpointMap z))) :=
  ⟨(d.boundaryDefiningFunction.mesh _ b).trans (d.warp_mark z), fun m => by
    rw [reparameterized_deriv, d.jet _ b ((d.boundaryDefiningFunction.mesh _ b).mp m),
      ContinuousLinearMap.comp_assoc, warp_boundaryData]⟩

lemma reparameterized_rank {z : SpaceTime} (w : z.2.2 ∈ openDisk) (m : d.reparameterized z = 0) :
    Surjective (fderiv ℝ d.reparameterized z) := by
  have l := (boxNorm_le (z := d.cutoff.warp z)).mpr
    ⟨d.cutoff.banded _, d.cutoff.banded _, (mem_disk_iff_norm_lt_one.mp w).le⟩
  rcases l.lt_or_eq with h|h
  · obtain ⟨i, j, _⟩ := boxNorm_lt.mp h
    rw [reparameterized_deriv]
    exact (d.trans _ m).comp (d.cutoff.warp_surj i j)
  · rw [(d.derivative h).2 m]
    exact (d.surj _).comp (boundaryData_rank X Y ((d.derivative h).1.mp m))

lemma reparameterized_ne_zero_on_boundary {z : SpaceTime} (w : planarNorm z.2.2 = 1) :
    d.reparameterized z ≠ 0 := by
  have j : z.2.2 ∉ openDisk := fun i => (mem_disk_iff_norm_lt_one.mp i).ne w
  have l : d.cutoff.warp z ∈ boxBoundary :=
    on_boxBoundary (d.cutoff.banded _) (d.cutoff.banded _) w.le (.inr (.inr j))
  exact fun m => j (show (d.endpointMap z).2.2 ∈ openDisk from boundaryData_inDisk X Y
      ((d.derivative l).1.mp m))

def sheet : ConormalField SpaceTime :=
  fun z => if z.2.2 ∈ openDisk then zeroSetFrame d.reparameterized z else 0

lemma inDisk : MapsTo (fun z : SpaceTime => z.2.2) (MovieMap.support d.sheet) openDisk :=
  fun _ m => by_contradiction (fun n => m (ite_eq_right n))

lemma regular : RegularField d.sheet := by
  suffices h : ∀ z, Generators.RegularAt d.sheet z from fun i z => h z i
  intro z
  by_cases w : z.2.2 ∈ openDisk
  · have e : ∀ᶠ y in 𝓝 z, y.2.2 ∈ openDisk :=
      continuousAt_snd.snd.eventually (openDisk_open.mem_nhds w)
    have k : Generators.RegularAt (zeroSetFrame d.reparameterized) z := fun i =>
      local_zeroSetFrame i (.of_forall (fun _ => d.reparameterized_cd.contDiffAt))
        (e.mono (fun _ u => d.reparameterized_rank u))
    exact locallyRegular_congr k (e.mono fun _ u => (ite_eq_left u).symm)
  refine locallyRegular_congr (s := 0) (fun i => RegularFamily.zero i z) ?_
  rcases (not_lt.mp (mt mem_disk_iff_norm_lt_one.mpr w)).lt_or_eq with l|l
  · filter_upwards [((planarNorm_ct.comp continuous_snd.snd).continuousAt
      (x := z)).eventually (lt_mem_nhds l)] with y hy
    exact (ite_eq_right (fun m => (mem_disk_iff_norm_lt_one.mp m).not_ge hy.le)).symm
  filter_upwards [d.reparameterized_cd.continuous.continuousAt.eventually_ne
      (d.reparameterized_ne_zero_on_boundary l.symm)]
    with y m
  simp [sheet, zeroSetFrame, m]

private lemma on_box_boundary (t x v)
    (b : d.cutoff.reparam t ∉ basin ∨ d.cutoff.reparam x ∉ basin) :
    d.sheet (t, x, v) = (d.frameChange (d.cutoff.reparam t, d.cutoff.reparam x, v)).comp
      (boundaryData X Y (d.cutoff.reparam t, x, v)) := by
  unfold sheet
  split

  · rename_i w
    have r := d.derivative (z := (t, x, v)) (on_boxBoundary
      (d.cutoff.banded t) (d.cutoff.banded x) (mem_disk_iff_norm_lt_one.mp w).le (b.imp_right Or.inl))
    rw [zeroSetFrame]
    split
    · rename_i m; exact r.2 m
    rename_i m
    have e : boundaryData X Y (d.cutoff.reparam t, x, v) = 0 := off_support.mp (mt r.1.mpr m)
    rw [e, ContinuousLinearMap.comp_zero]
  · rename_i w
    have e : boundaryData X Y (d.cutoff.reparam t, x, v) = 0 :=
      off_support.mp (fun m => w (show (d.cutoff.reparam t, x, v).2.2 ∈ openDisk from boundaryData_inDisk X Y m))
    rw [e, ContinuousLinearMap.comp_zero]

lemma vertical (b) :
    ∀ᶠ x in endFilter b, ∀ t v, d.sheet (t, x, v) = cornerFrame p q b (t, x, v) := by
  filter_upwards [d.cutoff.constantNearEnds b, (boundaryData_extendsCollars X Y).vert b] with x e h
    t v
  rw [on_box_boundary _ _ _ _ (.inr (by rw [e]; exact endpt_exit _)),
    h, e, d.exact_side, ContinuousLinearMap.id_comp]
  rfl

def endFrame (b : Bool) : ConormalField Space :=
  fun w => (d.frameChange (endpt b, d.cutoff.reparam w.1, w.2)).comp ((endTangle X Y b).field w)

lemma endFrame_mark (b) : MovieMap.support (endTangle X Y b).field = MovieMap.support (d.endFrame b) := by
  ext w
  constructor
  · intro m
    have i : Surjective (d.endFrame b w) :=
      (d.surj _).comp ((endTangle X Y b).toTangle.regularFamily.rank m)
    exact surj_ne i
  · intro m e
    apply m
    rw [endFrame, e, ContinuousLinearMap.comp_zero]

lemma horizontal (b) : ∀ᶠ t in endFilter b, IsProductAt d.sheet t (d.endFrame b) := by
  filter_upwards [d.cutoff.constantNearEnds b] with t e
  rintro ⟨x, v⟩
  rw [on_box_boundary _ _ _ _ (.inl (by rw [e]; exact endpt_exit _)),
    e, orderedSlices_here ((boundaryData_extendsCollars X Y).hor b)]
  rfl

lemma endFrame_rod (b) : ∃ Z : MovieMap.BasedTangle p q, Z.field = d.endFrame b := by
  obtain ⟨K, h, s⟩ := exists_compact_superset_openDisk
  have r : BoundedFamily (fun z : SpaceTime => z.2.2) (fun _ : ℝ => d.sheet) :=
    ⟨d.regular, K, h, fun _ _ m => s (d.inDisk m)⟩
  have e := orderedSlices_here (d.horizontal b)
  have i : RegularFamily (fun _ : ℝ => d.endFrame b) := by
    rw [← e.eq]
    exact (BoundedFamily.restrict (view := Prod.snd) r contDiff_const
      (fun _ => e.transverseSlice d.regular)).regularFamily
  have w : MapsTo Prod.snd (MovieMap.support (d.endFrame b)) openDisk := by
    rw [← d.endFrame_mark]; exact (endTangle X Y b).inDisk
  have v (a) : ∀ᶠ x in endFilter a, ∀ _ : ℝ, IsProductAt (d.endFrame b) x (taper p q a) := by
    filter_upwards [d.vertical a] with x hx _ v
    rw [← e.eq, MovieMap.restrict, hx]
    rfl

  obtain ⟨Z, _, k⟩ := fold_rod i (fun _ => w) v
  exact ⟨Z 0, k 0⟩

lemma endFrame_frame {Z : MovieMap.BasedTangle p q} {b} (e : Z.field = d.endFrame b) :
    EquivalentFrame (endTangle X Y b).toTangle Z.toTangle := by
  rw [EquivalentFrame, e]
  exact ⟨d.endFrame_mark b, fun w _ =>
    ⟨_, d.pos (endpt b, d.cutoff.reparam w.1, w.2), fun _ => rfl⟩⟩

lemma spread :
    ∃ X' Y' : MovieMap.BasedTangle p q,
      EquivalentFrame X.toTangle X'.toTangle ∧ EquivalentFrame Y.toTangle Y'.toTangle ∧
        ExtendsCollars X' Y' d.sheet := by
  obtain ⟨X', x⟩ := d.endFrame_rod false
  obtain ⟨Y', y⟩ := d.endFrame_rod true
  refine ⟨X', Y', d.endFrame_frame x, d.endFrame_frame y, ?_, d.vertical⟩
  intro b
  filter_upwards [d.horizontal b] with t h v
  rw [show (endTangle X' Y' b).field = d.endFrame b by cases b; exact x; exact y]
  exact h v

end TransverseExtension

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false

private abbrev inside := core (-1) 1 (-1) 1

private def NoClosedComponents (s : Set SpaceTime) :=
  ∀ f g : SpaceTime → Bool, ContinuousOn f s → ContinuousOn g s →
    EqOn f g (s \ inside) → EqOn f g s

private lemma hasNoClosedComponent_empty : NoClosedComponents ∅ := fun _ _ _ _ _ _ h => h.elim

private lemma hasNoClosedComponent_union {s t} (h : NoClosedComponents s)
    (k : NoClosedComponents t) :
    NoClosedComponents (s ∪ t) := by
  intro f g i j l
  exact (h _ _ (i.mono subset_union_left) (j.mono subset_union_left)
    (fun _ a => l ⟨.inl a.1, a.2⟩)).union
    (k _ _ (i.mono subset_union_right) (j.mono subset_union_right)
      (fun _ a => l ⟨.inr a.1, a.2⟩))

private def Separate (s : Set SpaceTime) :=
  ∃ u v, s = u ∪ v ∧ Disjoint u v ∧ IsCompact u ∧ IsCompact v ∧
    u ⊆ inside ∧ NoClosedComponents v

private lemma separate {s : Set SpaceTime} {n k} (c : Topology.AlexanderSpanier.EulerBound s n k) :
    Separate s := by
  refine Topology.AlexanderSpanier.induction_on_clopen (P := Separate) ?_ ?_ ?_ _ c.compact
    c.finiteBelow
  · exact ⟨∅,∅, by simp, by simp, isCompact_empty, isCompact_empty, empty_subset _, hasNoClosedComponent_empty⟩
  · intro K h _ x b _
    by_cases m : K ⊆ inside
    · exact ⟨K,∅, by simp, by simp, h, isCompact_empty, m, hasNoClosedComponent_empty⟩
    obtain ⟨y, u, v⟩ := not_subset.mp m
    refine ⟨∅, K, by simp, by simp, isCompact_empty, h, empty_subset _, ?_⟩
    have j (f : SpaceTime → Bool) (r : ContinuousOn f K) z (a : z ∈ K) : f z = f y :=
      (b _ r.domRestrict ⟨z, a⟩).trans (b _ r.domRestrict ⟨y, u⟩).symm
    intro f g p q l z a
    rw [j f p z a, j g q z a, l ⟨u, v⟩]
  · rintro _ _ _ _ _ _ d ⟨i, j, rfl, x, h₁, h₂, a, l⟩ ⟨k, r, rfl, y, g₁, g₂, b, t⟩
    refine ⟨i ∪ k,j ∪ r,by ac_rfl,?_,h₁.union g₁,h₂.union g₂,union_subset a b,
      hasNoClosedComponent_union l t⟩
    rw [disjoint_union_right, disjoint_union_left, disjoint_union_left] at d ⊢
    exact ⟨⟨x, d.1.2.symm⟩, d.2.1, y⟩

variable {X Y Z : MovieMap.BasedTangle p q}

private lemma hasNoClosedComponent_iff (m : BasedMovie X Y) :
    m.BoundaryDetermined ↔ NoClosedComponents (MovieMap.support m.field ∩ closedBox) := by
  have e : area m.wall full = MovieMap.support m.field ∩ closedBox :=
    Set.ext fun _ => ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
  unfold Movie.BoundaryDetermined BoundaryDetermined
  rw [e]; rfl

lemma extendsCollars_roll (m : BasedMovie X Y) : ExtendsCollars X Y m.field where
  hor b := by
    have e : restrict m.field (endpt b) = (endTangle X Y b).field := by
      cases b; exact m.bottom; exact m.top_eq
    filter_upwards [m.movieFamily.productEnds.rays b] with t h w
    rw [← e]
    exact h 0 w
  vert b := by
    have e : restrict (transpose m.field) (endpt b) = productRegion (taper p q b) := by
      cases b; exact m.lhs; exact m.rhs
    filter_upwards [m.movieFamily.side.rays b] with x h t v
    apply ContinuousLinearMap.ext
    intro w
    change transpose m.field (x, t, v) (swapTimeSpace w) = _
    have r := h 0
    rw [e] at r
    rw [r.apply]
    rfl

private lemma exists_sharp_connection (m : BasedMovie X Y) (h : X.Sharp) (k : Y.Sharp) :
    ∃ m : BasedMovie X Y, m.BoundaryDetermined := by
  obtain ⟨u, v, e, d, r, s, o, l⟩ : Separate (MovieMap.support m.field ∩ closedBox) := by
    have j : area m.wall full = MovieMap.support m.field ∩ closedBox :=
      Set.ext fun _ => ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
    rw [← j]
    exact separate (count (m.collaredAt.regularWithEnds h k).validDiagram)

  have a : IsClosed (MovieMap.support m.field ∩ uᶜ) := by
    have p : inside ⊆ closedBox := fun _ b =>
      ⟨Ioo_subset_Icc_self b.1, Ioo_subset_Icc_self b.2⟩
    have open_in : IsOpen inside :=
      (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd.fst)
    have z : MovieMap.support m.field ∩ uᶜ = v ∪ (MovieMap.support m.field ∩ insideᶜ) := by
      rw [disjoint_left] at d
      ext x
      constructor
      · rintro ⟨g, b⟩
        by_cases i : x ∈ inside
        · exact .inl ((show x ∈ u ∪ v from e ▸ ⟨g, p i⟩).resolve_left b)
        · exact .inr ⟨g, i⟩
      · rintro (g|⟨g,i⟩)
        · have t : x ∈ MovieMap.support m.field ∩ closedBox := e.symm ▸ Or.inr g
          exact ⟨t.1, fun j => d j g⟩
        · exact ⟨g, fun j => i (o j)⟩
    exact z.symm ▸ s.isClosed.union (m.regularFamily.closed.inter open_in.isClosed_compl)
  let g := uᶜ.indicator m.field
  have reg : RegularField g := regular_closed_cut m.regularFamily a (by
    rw [sdiff_eq, compl_compl]; exact m.regularFamily.closed.inter r.isClosed)
  have fill : SpanningMovie X Y g := by
    refine ⟨fun z _ _ => locallyRegular_regular reg z, ?_, ?_, ?_⟩

    · intro z _ _
      dsimp only [g]; rw [mark_indicator]
      exact fun i => m.inDisk i.1
    · intro b
      have n : endpt b ∉ Prod.fst '' u := by
        rintro ⟨z, i, j⟩
        exact endpt_exit b (j ▸ (o i).1)
      filter_upwards [((extendsCollars_roll m).hor b).filter_mono endpt_orderedSlices,
        (r.image continuous_fst).isClosed.isOpen_compl.mem_nhds n]
        with t h i _ x _ v
      exact (indicator_of_mem (show (t, x, v) ∈ uᶜ from fun j => i ⟨_, j, rfl⟩) m.field).trans (h _)
    · intro b
      have n : endpt b ∉ (fun z : SpaceTime => z.2.1) '' u := by
        rintro ⟨z, i, j⟩
        exact endpt_exit b (j ▸ (o i).2)
      filter_upwards [((extendsCollars_roll m).vert b).filter_mono endpt_orderedSlices,
        (r.image continuous_snd.fst).isClosed.isOpen_compl.mem_nhds n]
        with x h i _ t _ v
      exact (indicator_of_mem (show (t, x, v) ∈ uᶜ from fun j => i ⟨_, j, rfl⟩) m.field).trans
        (h _ _)
  obtain ⟨n, j⟩ := fill.roll
  refine ⟨n, (hasNoClosedComponent_iff n).mpr ?_⟩
  have z : MovieMap.support n.field ∩ closedBox = MovieMap.support g ∩ closedBox := by
    ext x; by_cases i : x ∈ closedBox
    · rw [mem_inter_iff, mem_inter_iff, MovieMap.mem_support, MovieMap.mem_support, j i]
    simp [i]
  dsimp only [g] at z
  have k : v ⊆ uᶜ := fun _ b c => disjoint_left.mp d c b
  rw [z, mark_indicator, inter_right_comm, e, union_inter_distrib_right, inter_compl_self,
    empty_union, inter_eq_self_of_subset_left k]
  exact l

theorem exists_boundary_connection (m : BasedMovie X Y) :
    ∃ n : BasedMovie X Y, n.BoundaryDetermined := by
  obtain ⟨_, h, i⟩ := sharpen_rod X
  obtain ⟨_, k, j⟩ := sharpen_rod Y
  obtain ⟨n, r⟩ :=
    exists_sharp_connection ((i.symm.some.toBasedMovie.cat m .mid).cat j.some.toBasedMovie .mid) h k
  let u := i.some
  let v := j.symm.some
  have e := (u.isotopy.degreeAndBoundary_right (n.toMovie.cat v.isotopy.toMovie .mid) .mid).trans
    (v.isotopy.degreeAndBoundary_left n.toMovie .mid)
  exact ⟨u.toBasedMovie.cat (n.cat v.toBasedMovie .mid) .mid,
    (congrArg Prod.snd e).mpr r⟩

theorem connect (X Y : MovieMap.BasedTangle p q) :
    ∃ (X' Y' : MovieMap.BasedTangle p q) (m : BasedMovie X' Y'),
      EquivalentFrame X.toTangle X'.toTangle ∧ EquivalentFrame Y.toTangle Y'.toTangle ∧
        m.BoundaryDetermined := by
  obtain ⟨d⟩ := transverseExtension X Y
  obtain ⟨_, _, i, j, h⟩ := d.spread
  obtain ⟨n, b⟩ := exists_boundary_connection (h.make d.regular d.inDisk).choose
  exact ⟨_, _, n, i, j, b⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

variable {r s g h : Boundary}
set_option backward.isDefEq.lazyProjDelta false

def generatorData : GeneratorData where
  planar := planar
  draw := draw
  array p q := (generators p q).some
  connect := connect
  all P link stack pearl := induction_on_generators P link stack pearl

variable {X Y : Tangle A B} {x y : Word A B}

lemma EquivalentFrame.mask (h : EquivalentFrame X Y) : ReframedTangle X Y :=
  EquivalentFields.intro h.1 h.2

end

end OAI.Geometry.Skein.SignedDisk.Generators
