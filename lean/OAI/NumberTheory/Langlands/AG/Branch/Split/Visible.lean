module

public import OAI.NumberTheory.Langlands.AG.UnramDiag
public import OAI.NumberTheory.Langlands.AG.Partition
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Separating points of a pair by clopens

A pair is "safe" if on the diagonal or distinguished by a clopen; the map
is "visible" if all pairs are safe. With open diagonal, safety is open, and
is preserved by pullback. Visible affine maps admit a finite clopen partition
into monomorphisms (use compactness on the pair space).

For an integral map with open diagonal, fix a target geometric point t.
Suppose each pair on the fiber is safe already at some affine étale
neighborhood, depending on the pair. Again by compactness, a single
neighborhood suffices. Then the bad locus is closed, hence so is its
projection. Thus the map is visible after pullback to an étale
neighborhood (`near`). Pack finitely many neighborhoods disjointly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Branch.Split

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z T S : Space k} {f : X ⟶ Y}
variable {A B : CommAlgCat.{0} k}

abbrev diagRange (f : X ⟶ Y) := Set.range (ptMap (Space.diagonal f))
abbrev base (f : X ⟶ Y) := pb.fst f f ≫ f

def window (f : X ⟶ Y) (s : Set X.Pt) : Set (pb f f).Pt :=
  ptMap (pb.fst f f) ⁻¹' s ∩ ptMap (pb.snd f f) ⁻¹' sᶜ

lemma window_open (f : X ⟶ Y) {s} (hs : IsClopen s) : IsOpen (window f s) :=
  (hs.isOpen.preimage (continuous_ptMap _)).inter (hs.compl.isOpen.preimage (continuous_ptMap _))

def safe (f : X ⟶ Y) : Set (pb f f).Pt :=
  {p | p ∈ diagRange f ∨ ∃ s, IsClopen s ∧ p ∈ window f s}

lemma safe_open (h : IsOpen (diagRange f)) : IsOpen (safe f) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p (h' | ⟨s, hs, hp⟩)
  · exact ⟨_, fun _ => Or.inl, h, h'⟩
  · exact ⟨_, fun _ hq => .inr ⟨s, hs, hq⟩, window_open f hs, hp⟩

def Visible (f : X ⟶ Y) : Prop := ∀ p, p ∈ safe f

section
variable {a : Z ⟶ X} {b : Z ⟶ T} {c : T ⟶ Y} (q : IsPullback a b f c)
include q

lemma diagRange_base : diagRange b = ptMap (diagMap q.w) ⁻¹' diagRange f :=
  (diag_sq q.w q.app_ext).flip.range_ptMap

lemma diagOpen_base (h : IsOpen (diagRange f)) : IsOpen (diagRange b) :=
  diagRange_base q ▸ h.preimage (continuous_ptMap _)

lemma fst_pair (p) : ptMap (pb.fst f f) (ptMap (diagMap q.w) p) =
    ptMap a (ptMap (pb.fst b b) p) := by
  cases p; rfl

lemma snd_pair (p) : ptMap (pb.snd f f) (ptMap (diagMap q.w) p) =
    ptMap a (ptMap (pb.snd b b) p) := by
  cases p; rfl

lemma safe_base (p) (hp : ptMap (diagMap q.w) p ∈ safe f) : p ∈ safe b := by
  rcases hp with h | ⟨s, hs, hp⟩
  · exact .inl ((diagRange_base q).symm ▸ (Set.mem_preimage.mpr h))
  · refine .inr ⟨_, hs.preimage (continuous_ptMap a), ?_⟩
    simpa only [window, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      fst_pair q, snd_pair q] using hp

lemma sq_pair : IsPullback (diagMap q.w) (base b) (base f) c := by
  refine isPullback_of_app (hom_ext fun _ p => q.w_app p.1.1) ?_ ?_
  · intro A u v he he'
    change b.app u.1.1 = b.app v.1.1 at he'
    exact Subtype.ext (Prod.ext (q.app_ext (congrArg (fun p => p.1.1) he) he')
      (q.app_ext (congrArg (fun p => p.1.2) he) (u.2.symm.trans (he'.trans v.2))))
  · rintro A ⟨⟨x, y⟩, eq⟩ t he
    obtain ⟨u, rfl, hu⟩ := q.exists_app x t he
    obtain ⟨v, rfl, hv⟩ := q.exists_app y t (eq.symm.trans he)
    exact ⟨⟨(u, v), hu.trans hv.symm⟩, rfl, hu⟩

lemma safe_push (hc : OpenImm c) (hc' : IsClosed (Set.range (ptMap c)))
    (p) (hp : p ∈ safe b) : ptMap (diagMap q.w) p ∈ safe f := by
  rcases hp with h | ⟨s, hs, hp⟩
  · exact .inl ((diagRange_base q).subset h)
  · have e := (hc.base q.flip).pt
    have k : Topology.IsClosedEmbedding (ptMap a) :=
      ⟨e.isEmbedding, q.range_ptMap ▸ hc'.preimage (continuous_ptMap _)⟩
    refine .inr ⟨_, ⟨k.isClosedMap _ hs.isClosed, e.isOpenMap _ hs.isOpen⟩, ?_⟩
    simpa only [window, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      fst_pair q, snd_pair q, e.injective.mem_set_image] using hp
end

lemma visible_of_cover
    (cov : ∀ y : Y.Pt, ∃ (T Z : Space k) (c : T ⟶ Y) (a : Z ⟶ X) (b : Z ⟶ T),
      OpenImm c ∧ IsClosed (Set.range (ptMap c)) ∧ y ∈ Set.range (ptMap c) ∧
      IsPullback a b f c ∧ Visible b) :
    Visible f := by
  intro p
  obtain ⟨T, Z, c, a, b, h, h', hp, q, v⟩ := cov (ptMap (base f) p)
  obtain ⟨r, rfl⟩ := (sq_pair q).range_ptMap.symm.subset (Set.mem_preimage.mpr hp)
  exact safe_push q h h' r (v r)

lemma Visible.partition (h : Visible f) (d : OpenImm (Space.diagonal f))
    (hx : IsAffine X) (hy : IsAffine Y) :
    ∃ (ι : Type) (_ : Finite ι) (s : ι → Set X.Pt),
      (∀ x, ∃! i, x ∈ s i) ∧ (∀ i, IsClopen (s i)) ∧
      ∀ i, Mono ((X.onSet (s i)).ι ≫ f) := by
  classical
  have := (IsAffine.of_pullback (pb.isPullback f f) hx hx hy).isQuasiCompact.compact
  let C := {s : Set X.Pt // IsClopen s}
  obtain ⟨t, ht⟩ := d.isOpen.isClosed_compl.isCompact.elim_finite_subcover
    (fun s : C => window f s.1) (fun s => window_open f s.2)
    (fun p hp => by
      obtain ⟨s, hs, w⟩ := (h p).resolve_left hp
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, w⟩)
  let e := (Fintype.equivFin ↥t).symm
  let u (i) := (e i).val.val
  let v (x : X.Pt) i := x ∈ u i
  refine ⟨_, inferInstance, fun j => {x | v x = j}, fun x =>
    ⟨_, rfl, fun _ h => Eq.symm h⟩, ?_, ?_⟩
  · intro j
    dsimp only
    rw [show {x | v x = j} = ⋂ i, if j i then u i else (u i)ᶜ by
      ext x
      simp [funext_iff, v]
      exact forall_congr' fun i => by by_cases h : j i <;> simp [h]]
    exact isClopen_iInter_of_finite fun i => by
      split
      · exact (e i).val.2
      · exact (e i).val.2.compl
  · intro j
    refine (Space.mono_iff_injective _).mpr ?_
    rintro A ⟨x, hx⟩ ⟨y, hy⟩ eq
    have mem (p) : point (X := pb f f) ⟨(x, y), eq⟩ p ∈ diagRange f := by
      by_contra hn
      obtain ⟨s, hs, hsx, hsy⟩ := Set.mem_iUnion₂.mp (ht hn)
      have he : v (point x p) = v (point y p) := (hx p).trans (hy p).symm
      have e' := congrFun he (e.symm ⟨s, hs⟩)
      simp only [v, u, Equiv.apply_symm_apply] at e'
      exact hsy (e'.mp hsx)
    obtain ⟨z, hz⟩ := d.exists_lift_point _ mem
    exact Subtype.ext ((congrArg (fun w => w.1.1) hz).symm.trans
      (congrArg (fun w => w.1.2) hz))

variable (f)

abbrev pull (g : T ⟶ Y) := pb.snd f g
abbrev pairs (g : T ⟶ Y) := pb (pull f g) (pull f g)

variable {g : T ⟶ Y} {i : T ⟶ S} {g' : S ⟶ Y}

def leg (e : i ≫ g' = g) : pb f g ⟶ pb f g' :=
  pb.lift (pb.fst f g) (pb.snd f g ≫ i) (by rw [Category.assoc, e, pb.condition])

lemma sq_leg (e : i ≫ g' = g) : IsPullback (leg f e) (pull f g) (pull f g') i := by
  subst g
  exact IsPullback.of_right (pb.isPullback f (i ≫ g')) rfl (pb.isPullback f g')

def legs (e : i ≫ g' = g) : pairs f g ⟶ pairs f g' :=
  diagMap (sq_leg f e).w

/-- The portion of the pair space visible to a coarser test base. -/
def portion (e : i ≫ g' = g) : Set (pairs f g).Pt :=
  ptMap (legs f e) ⁻¹' safe (pull f g')

lemma portion_mono {g'' : Z ⟶ Y} {a : T ⟶ Z} {b : Z ⟶ S}
    (e : i ≫ g' = g) (e' : a ≫ g'' = g)
    (u : b ≫ g' = g'') (v : a ≫ b = i) :
    portion f e ⊆ portion f e' := by
  subst i
  intro p hp
  apply safe_base (sq_leg f u)
  rw [← ptMap_comp]
  exact hp

lemma portion_open (e : i ≫ g' = g) (d : IsOpen (diagRange f)) :
    IsOpen (portion f e) :=
  (safe_open (diagOpen_base (pb.isPullback _ _) d)).preimage (continuous_ptMap _)

structure Step (g : T ⟶ Y) where
  S : Space k
  aff : IsAffine S
  i : T ⟶ S
  j : S ⟶ Y
  eq : i ≫ j = g
  et : Etale j

variable {f}

def Step.nil (g : T ⟶ Y) (hy : IsAffine Y) : Step g :=
  ⟨Y, hy, g, 𝟙 Y, Category.comp_id _, (OpenImm.of_isIso _).etale⟩

lemma dir (hy : IsAffine Y) : Directed (· ⊆ ·) (fun s : Step g => portion f s.eq) := by
  intro a b
  have sq := pb.isPullback a.j b.j
  let t : Step g := ⟨_, IsAffine.of_pullback sq a.aff b.aff hy,
    pb.lift a.i b.i (a.eq.trans b.eq.symm), pb.snd _ _ ≫ b.j, b.eq,
    (a.et.base sq).comp b.et⟩
  exact ⟨t, portion_mono f _ _ sq.w rfl, portion_mono f _ _ (show pb.snd _ _ ≫ b.j = _ from rfl) rfl⟩

lemma integral_base (g : T ⟶ Y) (hf : IntegralMap f) : IntegralMap (base (pull f g)) :=
  let h := hf.pb_snd g
  (h.pb_fst _).comp h

lemma wide (hy : IsAffine Y) (hf : IntegralMap f) (ht : IsAffine T)
    (d : IsOpen (diagRange f))
    (cov : ∀ p, ∃ s : Step g, p ∈ portion f s.eq) :
    ∃ s : Step g, Set.univ ⊆ portion f s.eq := by
  have := ((integral_base g hf).affine.isAffine ht).isQuasiCompact.compact
  have : Nonempty (Step g) := ⟨.nil g hy⟩
  exact isCompact_univ.elim_directed_cover _ (fun s => portion_open f s.eq d)
    (fun p _ => Set.mem_iUnion.mpr (cov p)) (dir hy)

lemma near (hy : IsAffine Y) (hf : IntegralMap f) (ht : IsAffine T)
    (d : IsOpen (diagRange f)) (cov : ∀ p, ∃ s : Step g, p ∈ portion f s.eq) (t : T.Pt) :
    ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ Y), Etale u ∧ ptMap g t ∈ Set.range (ptMap u) ∧
      Visible (pull f u) := by
  obtain ⟨s, h⟩ := wide hy hf ht d cov
  let bad := ptMap (base (pull f s.j)) '' (safe (pull f s.j))ᶜ
  have hc : IsClosed bad := (integral_base s.j hf).universallyClosed.isClosedMap _
    (safe_open (diagOpen_base (pb.isPullback _ _) d)).isClosed_compl
  have ok : ptMap s.i t ∈ badᶜ := by
    rintro ⟨p, hp, he⟩
    obtain ⟨r, rfl, -⟩ := (sq_pair (sq_leg f s.eq)).exists_pt _ _ he
    exact hp (h (Set.mem_univ r))
  have := s.aff.scheme
  obtain ⟨B, x, hx, hx', hu⟩ := IsScheme.exists_chart_subset hc.isOpen_compl ok
  rw [← range_ptMap_ofPoint] at hx' hu
  obtain ⟨p, he⟩ := hx'
  refine ⟨_, _, hx.etale.comp s.et,
    ⟨p, by rw [ptMap_comp, he, ← ptMap_comp, s.eq]⟩, fun q => ?_⟩
  have sq := sq_leg f (show ofPoint x ≫ s.j = _ from rfl)
  apply safe_base sq
  by_contra hn
  exact hu ⟨_, rfl⟩ ⟨_, hn, (sq_pair sq).pt_comm q⟩

open OpenPartition in
lemma pack (hy : IsAffine Y)
    (cov : ∀ y : Y.Pt, ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ Y),
      Etale u ∧ y ∈ Set.range (ptMap u) ∧ Visible (pull f u)) :
    ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ Y),
      Etale u ∧ Function.Surjective (ptMap u) ∧ Visible (pull f u) := by
  classical
  choose B u et mem vis using cov
  have := hy.isQuasiCompact.compact
  obtain ⟨t, h⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (ptMap (u y)))
    (fun y => ((et y).smooth.flat.isOpenMap
      (et y).smooth.locallyFinitePresentation).isOpen_range)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, mem y⟩)
  let e := (Fintype.equivFin ↥t).symm
  let C i := B (e i)
  have q := specPi C
  have := hy.scheme
  obtain ⟨g, w⟩ := q.exists_desc (fun i => u (e i))
  refine ⟨_, g, .of_local ((IsAffine.spec _).affine hy _).representable ?_, ?_,
    visible_of_cover ?_⟩
  · intro p
    obtain ⟨i, hi⟩ := q.cover p
    exact ⟨_, _, q.openImm i, hi, by rw [w]; exact et _⟩
  · intro y
    obtain ⟨z, hz, hm⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ y))
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    have hm' : y ∈ Set.range (ptMap (u (e i))) := by rw [hi]; exact hm
    obtain ⟨p, hp⟩ := hm'
    exact ⟨ptMap (Spec.map (eval C i)) p, by rw [← ptMap_comp, w, hp]⟩
  · intro p
    obtain ⟨i, hi⟩ := q.cover p
    exact ⟨_, _, _, _, _, q.openImm i,
      ((closedImm_spec _).mpr (eval_surjective C i)).pt.isClosed_range, hi, sq_leg f (w i), vis _⟩

end OAI.NumberTheory.Langlands.AG.Branch.Split
