import OAI.Geometry.Manifold.Collars.OpenCollars

/-!
The two sides of a separating bicollar extend across the midsection and determine compatible
cylinder charts.
-/

/-! ## Separating cuts -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

def pull {L M N : OrientedManifold n} (i : OrientedEmbedding L N) (j : OrientedEmbedding M N)
    (h : ∀ x, ∃ y, j.f y = i.f x) : OrientedEmbedding L M where
  f x := (h x).choose
  inj := by
    intro x y e; apply i.inj
    rw [← (h x).choose_spec, ← (h y).choose_spec]; exact congrArg _ e
  preservesOrientation := j.preservesOrientation.of_comp_left j.inj <| by
    rw [show j.f ∘ (fun x => (h x).choose) = _ from funext fun x => (h x).choose_spec]
    exact i.preservesOrientation

lemma pull_val {L M N : OrientedManifold n} (i : OrientedEmbedding L N) (j : OrientedEmbedding M N)
    (h : ∀ x, ∃ y, j.f y = i.f x) (x) : j.f ((pull i j h).f x) = i.f x :=
  (h x).choose_spec

variable {Y : OrientedManifold n} {M U V : OrientedManifold (n+1)}

namespace OrientedBicollar

variable (s : OrientedBicollar Y M)

def introPart (w : OrientedEmbedding U M) (h : range w.f ⊆ (range s.midsection)ᶜ) :
    OrientedEmbedding U s.complement :=
  pull w s.join (fun x => show w.f x ∈ range s.join.f from s.range_join.symm ▸ h (mem_range_self x))

lemma introPart_val (w : OrientedEmbedding U M) (h : range w.f ⊆ (range s.midsection)ᶜ) (x) :
    s.join.f ((s.introPart w h).f x) = w.f x :=
  pull_val ..

lemma pos_upper :
    Orientation.PreservesOrientation (Orientation.withOpenInterval Y.orientation) M.orientation
      (s.band.f ∘ positiveSide) := by
  have eb :
      Orientation.PreservesOrientation (Orientation.withOpenInterval Y.orientation)
        (Orientation.withBand Y.orientation) positiveSide := by
    rw [Orientation.withBand_eq, Orientation.withOpenInterval_eq]
    exact (Orientation.PreservesOrientation.identity _).prod <| Orientation.positive_band_val.of_comp_left Subtype.val_injective
      Orientation.positive_pos_val
  exact eb.comp s.band.preservesOrientation

lemma pos_lower :
    Orientation.PreservesOrientation (Orientation.withOpenInterval Y.orientation).neg M.orientation
      (s.band.f ∘ negativeSide) := by
  have eb :
      Orientation.PreservesOrientation (Orientation.withOpenInterval Y.orientation).neg
        (Orientation.withBand Y.orientation) negativeSide := by
    rw [Orientation.withBand_eq, Orientation.withOpenInterval_eq,
        ← Orientation.rightFirst_neg_right]
    exact (Orientation.PreservesOrientation.identity _).prod <| Orientation.positive_band_val.of_comp_left Subtype.val_injective
      (Orientation.positive_pos_val.comp (Orientation.negative_real contDiff_neg (by simp))).negL
  exact eb.comp s.band.preservesOrientation

def side
    (w : OrientedEmbedding U M)
    (h : range w.f ⊆ (range s.midsection)ᶜ)
    (g : OpenCollar Y.toOpenManifold s.complement)
    (inside : ∀ x, ∃ y, w.f y = s.join.f (g.innerCollar x)) :
    OpenCollar Y.toOpenManifold U :=
  g.restrict (s.introPart w h) fun x => by
    obtain ⟨y, e⟩ := inside x
    exact ⟨y, s.join.inj ((s.introPart_val _ _ y).trans e)⟩

lemma side_innerCollar (w : OrientedEmbedding U M) (h : range w.f ⊆ (range s.midsection)ᶜ)
    (g : OpenCollar Y.toOpenManifold s.complement)
    (inside : ∀ x, ∃ y, w.f y = s.join.f (g.innerCollar x))
    (x) : w.f ((s.side w h g inside).innerCollar x) = s.join.f (g.innerCollar x) := by
  rw [← s.introPart_val w h]
  conv => lhs; unfold side; rw [OpenCollar.restrict_innerCollar]

end OrientedBicollar

structure SeparatingCut (Y : OrientedManifold n) (M U V : OrientedManifold
      (n+1)) extends OrientedBicollar Y M where
  west : OrientedEmbedding U M
  east : OrientedEmbedding V M
  cover : range west.f ∪ range east.f = (range toOrientedBicollar.midsection)ᶜ
  disj : Disjoint (range west.f) (range east.f)
  openCollarW : OpenCollar Y.toOpenManifold U
  openCollarE : OpenCollar Y.toOpenManifold V
  meetW (x) : west.f (openCollarW.innerCollar x) = band.f (negativeSide x)
  meetE (x) : east.f (openCollarE.innerCollar x) = band.f (positiveSide x)

def OrientedBicollar.separate (s : OrientedBicollar Y M)
    (w : OrientedEmbedding U M) (e : OrientedEmbedding V M)
    (cover : range w.f ∪ range e.f = (range s.midsection)ᶜ)
    (disj : Disjoint (range w.f) (range e.f))
    (lower : ∀ x, s.band.f (negativeSide x) ∈ range w.f)
    (upper : ∀ x, s.band.f (positiveSide x) ∈ range e.f)
    : SeparatingCut Y M U V where
  toOrientedBicollar := s
  west := w
  east := e
  cover := cover
  disj := disj

  openCollarW := s.side w (by rw [← cover]; exact subset_union_left) s.negativeCollar lower
  openCollarE := s.side e (by rw [← cover]; exact subset_union_right) s.positiveCollar upper
  meetW x := s.side_innerCollar ..
  meetE x := s.side_innerCollar ..

namespace SeparatingCut
variable (s : SeparatingCut Y M U V)

lemma positiveWest :
    Orientation.PreservesOrientation (Orientation.withOpenInterval Y.orientation).neg U.orientation
      s.openCollarW.innerCollar := by
  apply s.west.preservesOrientation.of_comp_left s.west.inj
  rw [show s.west.f ∘ s.openCollarW.innerCollar = s.band.f ∘ negativeSide from funext s.meetW]
  exact s.pos_lower

lemma positiveEast :
    Orientation.PreservesOrientation (Orientation.withOpenInterval Y.orientation) V.orientation
      s.openCollarE.innerCollar := by
  apply s.east.preservesOrientation.of_comp_left s.east.inj
  rw [show s.east.f ∘ s.openCollarE.innerCollar = s.band.f ∘ positiveSide from funext s.meetE]
  exact s.pos_upper

end SeparatingCut

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ} {Y : OrientedManifold n} {M U V : OrientedManifold (n+1)}

private def extendToSeam (s : OrientedBicollar Y M) (w : OrientedEmbedding U M)
    (C : OpenCollar Y.toOpenManifold U) :
    C.Space → M.X
  | .interior x => w.f x
  | .boundary x => s.midsection x

private lemma extendToSeam_injective (s : OrientedBicollar Y M) (w : OrientedEmbedding U M)
    (C : OpenCollar Y.toOpenManifold U)
    (h : range w.f ⊆ (range s.midsection)ᶜ) : Injective (extendToSeam s w C) := by
  rintro (x|x) (y|y) e
  · exact congrArg _ (w.inj e)
  · exact (h (mem_range_self x) ⟨y, e.symm⟩).elim
  · exact (h (mem_range_self y) ⟨x, e⟩).elim
  · exact congrArg _ (congrArg Prod.fst (s.band.inj e))

private lemma closed_side {α β γ δ}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ]
    {a : α → β} {b : α → γ} {i : β → δ} {j : γ → δ}
    (aemb : IsClosedEmbedding a) (bemb : IsClosedEmbedding b)
    (meet : ∀ x y, i x = j y ↔ ∃ z, a z = x ∧ b z = y)
    (desc : ∀ t, IsClosed (i ⁻¹' t) → IsClosed (j ⁻¹' t) → IsClosed t)
    (ii : Injective i) : IsClosedMap i := by

  intro t ht; apply desc
  · rwa [preimage_image_eq _ ii]
  convert bemb.isClosedMap _ (ht.preimage aemb.continuous) using 1
  ext y; constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨z, rfl, rfl⟩ := (meet _ _).mp e
    exact ⟨z, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (meet _ _).mpr ⟨_, rfl, rfl⟩⟩

namespace SeparatingCut
variable (s : SeparatingCut Y M U V)

private def extendedWest := extendToSeam s.toOrientedBicollar s.west s.openCollarW

private def extendedEast := extendToSeam s.toOrientedBicollar s.east s.openCollarE

private lemma in_red : s.extendedWest ∘ s.openCollarW.collar = s.band.f ∘ intoL := by
  funext ⟨x, t⟩
  by_cases h : t = 0
  · subst t; rw [comp_apply, OpenCollar.shallow, comp_apply, intoL, Prod.map_apply, Band.neg_zero]
    rfl
  · obtain ⟨t, rfl⟩ := Band.exists_toHalf h
    exact (congrArg s.extendedWest (s.openCollarW.deep (x, t))).trans (s.meetW (x, t))

private lemma in_blue : s.extendedEast ∘ s.openCollarE.collar = s.band.f ∘ intoR := by
  funext ⟨x, t⟩
  by_cases h : t = 0
  · subst t; rw [comp_apply, OpenCollar.shallow]; rfl
  · obtain ⟨t, rfl⟩ := Band.exists_toHalf h
    exact (congrArg s.extendedEast (s.openCollarE.deep (x, t))).trans (s.meetE (x, t))

private lemma red_continuous : Continuous s.extendedWest := continuous_def.mpr fun _ h =>
  s.openCollarW.open_iff.mpr ⟨h.preimage s.west.embedding.continuous,
    h.preimage (show Continuous (s.extendedWest ∘ s.openCollarW.collar) by
      rw [s.in_red]; exact s.band.embedding.continuous.comp bandPushout.closed_left.continuous)⟩

private lemma blue_continuous : Continuous s.extendedEast := continuous_def.mpr fun _ h =>
  s.openCollarE.open_iff.mpr ⟨h.preimage s.east.embedding.continuous,
    h.preimage (show Continuous (s.extendedEast ∘ s.openCollarE.collar) by
      rw [s.in_blue]; exact s.band.embedding.continuous.comp bandPushout.closed_right.continuous)⟩

private lemma overlap (x y) : s.extendedWest x = s.extendedEast y ↔
    ∃ z, s.openCollarW.boundaryInclusion z = x ∧ s.openCollarE.boundaryInclusion z = y := by
  constructor
  · rcases x with x|x <;> rcases y with y|y <;> intro e
    · exact (disjoint_left.mp s.disj (mem_range_self x) ⟨y, e.symm⟩).elim
    · exact (show s.west.f x ∉ range s.midsection by rw [← mem_compl_iff, ← s.cover]; exact .inl ⟨x, rfl⟩) ⟨y, e.symm⟩ |>.elim
    · exact (show s.east.f y ∉ range s.midsection by rw [← mem_compl_iff, ← s.cover]; exact .inr ⟨y, rfl⟩) ⟨x, e⟩ |>.elim
    · exact ⟨_, rfl, congrArg _ (congrArg Prod.fst (s.band.inj e))⟩
  · rintro ⟨z, rfl, rfl⟩; rfl

private lemma desc (t) (h : IsClosed (s.extendedWest ⁻¹' t)) (k : IsClosed (s.extendedEast ⁻¹' t)) :
    IsClosed t := by
  have band : IsClosed (s.band.f ⁻¹' t) := by
    rw [bandPushout.isClosed_iff, ← preimage_comp, ← preimage_comp, ← s.in_red, ← s.in_blue]
    exact ⟨h.preimage s.openCollarW.collar_embedding.continuous,
        k.preimage s.openCollarE.collar_embedding.continuous⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases a : x ∈ range s.midsection
  · obtain ⟨y, rfl⟩ := a
    change _ ∈ 𝓝 (s.band.f (y, 0))
    rw [← s.band.embedding.map_nhds_eq, mem_map]
    exact band.isOpen_compl.mem_nhds hx
  rw [← mem_compl_iff, ← s.cover] at a
  rcases a with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · have o : IsClosed (s.west.f ⁻¹' t) :=
      h.preimage s.openCollarW.interiorInclusion_embedding.continuous
    rw [← s.west.embedding.map_nhds_eq, mem_map]; exact o.isOpen_compl.mem_nhds hx
  · have o : IsClosed (s.east.f ⁻¹' t) :=
      k.preimage s.openCollarE.interiorInclusion_embedding.continuous
    rw [← s.east.embedding.map_nhds_eq, mem_map]; exact o.isOpen_compl.mem_nhds hx

private def glued : CollarGluing s.openCollarW.strap s.openCollarE.strap M.X where
  i := s.extendedWest
  j := s.extendedEast
  pushout := by
    have wir : Injective s.extendedWest := extendToSeam_injective _ _ _ (by rw [← s.cover]; exact subset_union_left)
    have wib : Injective s.extendedEast := extendToSeam_injective _ _ _ (by rw [← s.cover]; exact subset_union_right)
    have er : IsClosedEmbedding s.openCollarW.boundaryInclusion := by rw [← s.openCollarW.boundaryInclusion_eq]; exact s.openCollarW.strap.isClosedEmbedding_boundary
    have eb : IsClosedEmbedding s.openCollarE.boundaryInclusion := by rw [← s.openCollarE.boundaryInclusion_eq]; exact s.openCollarE.strap.isClosedEmbedding_boundary
    constructor
    · exact .of_continuous_injective_isClosedMap s.red_continuous wir
        (closed_side er eb s.overlap s.desc wir)
    · refine .of_continuous_injective_isClosedMap s.blue_continuous wib
        (closed_side eb er ?_ (fun t k h => s.desc t h k) wib)
      intro x y
      rw [eq_comm, s.overlap]; exact exists_congr fun _ => and_comm
    · intro x y
      change _ ↔ ∃ z, s.openCollarW.strap.boundary z = x ∧ s.openCollarE.strap.boundary z = y
      rw [s.openCollarW.boundaryInclusion_eq, s.openCollarE.boundaryInclusion_eq]; exact s.overlap x y
    · intro x
      by_cases a : x ∈ range s.midsection
      · obtain ⟨x, rfl⟩ := a; exact .inl ⟨.boundary x, rfl⟩
      rw [← mem_compl_iff, ← s.cover] at a
      rcases a with ⟨x,rfl⟩ | ⟨x,rfl⟩
      · exact .inl ⟨.interior x, rfl⟩
      · exact .inr ⟨.interior x, rfl⟩

private lemma run_glued : s.glued.tube = s.band.f := by
  funext ⟨x, t⟩
  rcases Band.pos_or_neg t with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · exact (s.glued.tube_pos x u).trans (congrFun s.in_blue (x, u))
  · exact (s.glued.tube_neg x u).trans (congrFun s.in_red (x, u))

def split : OrientedCut M s.openCollarW.cell s.openCollarE.cell where
  toCollarGluing := s.glued
  smoothCut := ⟨s.west.preservesOrientation.regular, s.east.preservesOrientation.regular, by
    change SmoothStructure.LocalDiffeo _ _ s.glued.tube
    rw [s.run_glued]
    exact s.band.preservesOrientation.regular⟩
  left := s.west
  right := s.east
  viaLeft := rfl
  viaRight := rfl

lemma run_split : s.split.tube = s.band.f := s.run_glued

lemma outward_split :
    Orientation.boundary s.openCollarW.cell.toRegionOver s.openCollarW.cell.orientation =
      Y.orientation := by
  have h := s.split.pos_run
  rw [s.run_split] at h
  have e := s.band.preservesOrientation.of_comp_left s.band.inj (f := Prod.map id id)
    (A := Y.toOpenManifold.prod openBand) (B := Y.toOpenManifold.prod openBand) h
  change Orientation.PreservesOrientation _ (Orientation.withBand Y.orientation) _ at e
  rw [Orientation.withBand_eq, Orientation.withBand_eq] at e
  refine (Orientation.positive_of fun x =>
    (e.pointwise (x, 0)).of_prod_left ((Orientation.PreservesOrientation.identity _).pointwise _) (Y.atlas.id_local x)).uniq
       (Orientation.PreservesOrientation.identity _)

end SeparatingCut

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

/-- Reachable via smooth isotopy. -/
def Isotopic {A B : OrientedManifold n} (j k : OrientedEmbedding A B) : Prop :=
  ∃ f : ℝ → OrientedEmbedding A B, (f 0) = j ∧ (f 1) = k ∧
    (realLine.prod A.atlas).SmoothMap B.atlas (fun p => (f p.1).f p.2)

structure Thirds {P : OrientedManifold n} (j k : OrientedEmbedding (slab P) (slab P))
    (g : OrientedEmbedding P P) : Prop where
  left  (p) : (j.f p).1 = p.1 ∧ (j.f p).2.val = (p.2.val - 2)/3
  right (p) : (k.f p).1 = g.f p.1 ∧ (k.f p).2.val = (p.2.val + 2)/3

structure SplitCylinder (P Y : OrientedManifold n) (c : OpenCollar Y.toOpenManifold (slab P)) where
  R : OrientedManifold (n+1)
  Left : OrientedManifold (n+1)
  separatingCut : SeparatingCut Y R Left (slab P)
  openCollar : separatingCut.openCollarE = c
  aLeft : OrientedEmbedding (slab P) Left
  compresses : aLeft.Compresses
  into : OrientedEmbedding R (slab P)
  a : OrientedEmbedding (slab P) R
  b : OrientedEmbedding (slab P) R
  west : aLeft.comp separatingCut.west = a
  thirds : Thirds (a.comp into) (b.comp into) (OrientedEmbedding.refl _)
  inset : OrientedEmbedding (slab P) (slab P)
  east : inset.comp b = separatingCut.east
  isotopic : Isotopic (OrientedEmbedding.refl _) inset

variable {Y : OrientedManifold n} {M M' : OrientedManifold (n+1)}

def OrientedBicollar.Carries (s : OrientedBicollar Y M) (t : OrientedBicollar Y M')
    (j : OrientedEmbedding M M') :
    Prop :=
  s.band.comp j = t.band

/-- Package maps for all pieces of a separating change of seam. -/
structure SeparatingCut.Covers {U V U' V'}
    (s : SeparatingCut Y M U V) (t : SeparatingCut Y M' U' V') (j : OrientedEmbedding M M')
    (i : OrientedEmbedding U U') (k : OrientedEmbedding V V') : Prop where
  band : s.toOrientedBicollar.Carries t.toOrientedBicollar j
  west : i.comp t.west = s.west.comp j
  east : k.comp t.east = s.east.comp j

/-- Two independent changes across the same cutting collar. -/
structure CutSquare {U Z X : OrientedManifold (n+1)}
    (xu : OrientedEmbedding X U) (xz : OrientedEmbedding X Z) (um : OrientedEmbedding U M)
      (zm : OrientedEmbedding Z M) where
  F : OrientedManifold n
  A : OrientedManifold (n+1)
  B : OrientedManifold (n+1)
  C : OrientedManifold (n+1)
  D : OrientedManifold (n+1)
  x : SeparatingCut F X A B
  u : SeparatingCut F U A C
  z : SeparatingCut F Z D B
  m : SeparatingCut F M D C
  ad : OrientedEmbedding A D
  bc : OrientedEmbedding B C
  via_xu : x.Covers u xu (OrientedEmbedding.refl A) bc
  via_xz : x.Covers z xz ad (OrientedEmbedding.refl B)
  via_zm : z.Covers m zm (OrientedEmbedding.refl D) bc
  via_um : u.Covers m um ad (OrientedEmbedding.refl C)
  westX_compresses : x.west.Compresses
  bx : x.east.Compresses
  eastU_compresses : u.east.Compresses
  westZ_compresses : z.west.Compresses

/-- A square modeled by cutting source and target (with map on cut complements then implicit). -/
structure ComplementCompression {X Z R V : OrientedManifold (n+1)}
    (xr : OrientedEmbedding X R) (rv : OrientedEmbedding R V) (zv : OrientedEmbedding Z V) where
  F : OrientedManifold n
  r : OrientedBicollar F R
  v : OrientedBicollar F V
  band : r.Carries v rv
  x : OrientedEmbedding X r.complement
  left_eq : x.comp r.join = xr
  left_compresses : x.Compresses
  z : OrientedEmbedding Z v.complement
  right_eq : z.comp v.join = zv
  right_compresses : z.Compresses

structure CylinderGluing {P : OrientedManifold n} {c : OpenCollar Y.toOpenManifold (slab P)}
    (b : SplitCylinder P Y c) (M : OrientedManifold (n+1)) where
  X : OrientedManifold (n+1)
  V : OrientedManifold (n+1)
  xr : OrientedEmbedding X b.R
  xz : OrientedEmbedding X (slab P)
  rv : OrientedEmbedding b.R V
  zv : OrientedEmbedding (slab P) V
  um : OrientedEmbedding (slab P) M
  vm : OrientedEmbedding V M
  upper_comm : xr.comp rv = xz.comp zv
  lower_comm : rv.comp vm = b.into.comp um
  cutSquare : CutSquare (xr.comp b.into) xz um (zv.comp vm)
  complementCompression : ComplementCompression xr rv zv

  ax : OrientedEmbedding (slab P) X
  bx : OrientedEmbedding (slab P) X
  cover : range ax.f ∪ range bx.f = univ
  disj : Disjoint (range ax.f) (range bx.f)
  left_comm : ax.comp xr = b.a
  right_comm : bx.comp xr = b.b
  monodromy : OrientedEmbedding P P
  deckSurjective : Surjective monodromy.f
  thirds : Thirds (bx.comp xz) (ax.comp xz) monodromy
  W : OrientedManifold (n+1)
  separatingCut : SeparatingCut Y V W (slab P)
  openCollar : separatingCut.openCollarE = c
  leftInset_comm : (b.inset.comp b.a).comp rv = (ax.comp xz).comp separatingCut.east
  rightInset_comm : (b.inset.comp b.b).comp rv = (bx.comp xz).comp separatingCut.east

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

/-! `CylinderCover` is the outer overlap data, without any inner cuts. -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

structure CylinderCover (P : OrientedManifold n) (M : OrientedManifold (n+1)) where
  X : OrientedManifold (n+1)
  xu : OrientedEmbedding X (slab P)
  xz : OrientedEmbedding X (slab P)
  um : OrientedEmbedding (slab P) M
  zm : OrientedEmbedding (slab P) M
  comm : xu.comp um = xz.comp zm
  cutSquare : CutSquare xu xz um zm
  ax : OrientedEmbedding (slab P) X
  bx : OrientedEmbedding (slab P) X
  cover : range ax.f ∪ range bx.f = univ
  disj : Disjoint (range ax.f) (range bx.f)
  monodromy : OrientedEmbedding P P
  deckSurjective : Surjective monodromy.f
  uthirds : Thirds (ax.comp xu) (bx.comp xu) (OrientedEmbedding.refl _)
  zthirds : Thirds (bx.comp xz) (ax.comp xz) monodromy

def CylinderGluing.cylinderCover {P Y : OrientedManifold n}
    {c : OpenCollar Y.toOpenManifold (slab P)}
    {b : SplitCylinder P Y c} {M : OrientedManifold (n+1)} (t : CylinderGluing b M) :
    CylinderCover P M where
  X := t.X
  xu := t.xr.comp b.into
  xz := t.xz
  um := t.um
  zm := t.zv.comp t.vm
  comm := calc
    _ = t.xr.comp (t.rv.comp t.vm) := by rw [t.lower_comm]; rfl
    _ = (t.xz.comp t.zv).comp t.vm := by rw [← t.upper_comm]; rfl
    _ = _ := rfl
  cutSquare := t.cutSquare
  ax := t.ax
  bx := t.bx
  cover := t.cover
  disj := t.disj
  monodromy := t.monodromy
  deckSurjective := t.deckSurjective
  uthirds := by
    have h := b.thirds
    rw [← t.left_comm, ← t.right_comm] at h
    exact h
  zthirds := t.thirds

end

end OAI.Geometry.Manifold.Collars.InteriorCuts
