import OAI.Geometry.Manifold.Collars.DepthIsotopies
import OAI.Geometry.Manifold.Collars.SeparatingBicollars

/-!
A cover whose overlap is a seam band gives a commutative square of cuts and embeddings.
-/

/-! ## Overlap at a seam -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ} {Y : OrientedManifold n} {U Z M : OrientedManifold (n+1)}

lemma pull_then {A B C : OrientedManifold n} (i : OrientedEmbedding A C) (j : OrientedEmbedding B C)
    (h) :
    (pull i j h).comp j = i :=
  OrientedEmbedding.ext_fun (funext (pull_val i j h))

abbrev closedOnSideSign (b : Bool) (t : ℝ) := if b then t else -t

/-- Proper at the negative (true) or positive (false) end. -/
def ClosedOnSide (b : Bool) (x : OrientedEmbedding (slab Y) U) : Prop :=
  ∀ d : Half, IsClosed (x.f '' {p | closedOnSideSign b p.2.val ≤ d.val})

namespace ClosedOnSide

variable {b : Bool} {x : OrientedEmbedding (slab Y) U} (h : ClosedOnSide b x)

def orientedBicollar : OrientedBicollar Y U where
  band := x
  proper d := by
    have c : IsClosed {p : (slab Y).X | |p.2.val| ≤ d.val} :=
      isClosed_le (continuous_subtype_val.comp continuous_snd).abs continuous_const
    obtain ⟨T, ct, e⟩ := x.embedding.isInducing.isClosed_iff.mp c
    rw [← e, ← inter_eq_self_of_subset_right
      (show x.f ⁻¹' T ⊆ {p | closedOnSideSign b p.2.val ≤ d.val} from by
        rw [e]
        intro p hp
        have k : closedOnSideSign b p.2.val ≤ |p.2.val| := by
          cases b; exact neg_le_abs _
          exact le_abs_self _
        exact k.trans hp),
      image_inter_preimage]
    exact (h d).inter ct

def rest : TopologicalSpace.Opens U.X :=
  ⟨_, (h 0).isOpen_compl⟩

abbrev keep := openPart U h.rest

abbrev inKeep := openInclusion U h.rest

lemma band (p) : x.f p ∈ range h.inKeep.f ↔ 0 < closedOnSideSign b p.2.val := by
  erw [Subtype.range_val]
  exact (not_congr x.inj.mem_set_image).trans (not_le (a := closedOnSideSign b p.2.val) (b := 0))

lemma off {y} (hy : y ∉ range x.f) : y ∈ range h.inKeep.f :=
  ⟨⟨_, fun a => hy (image_subset_range _ _ a)⟩, rfl⟩

private lemma stretch (b : Bool) :
    ∃ p : IncreasingDiffeo, -1 ≤ p (-1) ∧ p 1 ≤ 1 ∧
      (∀ r, 1/2 ≤ closedOnSideSign b r → p r = r) ∧
      (∀ r ∈ Ioo (-1 : ℝ) 1, 0 < closedOnSideSign b (p r)) := by
  cases b with
  | true =>
    obtain ⟨p, u, v⟩ := (IncreasingDiffeo.translate 1).splice' IncreasingDiffeo.refl
      (show (-1 : ℝ) < 1/2 by norm_num) (show -1+1 < (1 : ℝ)/2 by norm_num)
    have z : p (-1) = 0 := (u _ le_rfl).trans (neg_add_cancel _)
    exact ⟨p,by rw [z]; norm_num,(v 1 (by norm_num)).le,v,fun r hr =>
      z ▸ (show p (-1) < p r from p.strict hr.1)⟩
  | false =>
    obtain ⟨p, u, v⟩ := IncreasingDiffeo.refl.splice' (IncreasingDiffeo.translate (-1))
      (show -(1/2 : ℝ) < 1 by norm_num) (show -(1/2 : ℝ) < 1 + -1 by norm_num)
    have z : p 1 = 0 := (v _ le_rfl).trans (add_neg_cancel _)
    exact ⟨p,(u (-1) (by norm_num)).ge,by rw [z]; norm_num,
      fun r h => u _ (by change (1 : ℝ)/2 ≤ -r at h; linarith),
      fun r hr => neg_pos.mpr ((p.strict hr.2).trans_le z.le)⟩

lemma compress : h.inKeep.Compresses := by
  obtain ⟨p, l, u, e, k⟩ := stretch b
  let q := (Isotopy.constant Y.toOpenManifold).prod (ProfileIsotopy.band p l u)
  have support : ∃ s, IsClosed (x.f '' s) ∧ ∀ t a, a ∉ s → q.f t a = a :=
    ⟨_, h ⟨1/2, by constructor <;> norm_num⟩, fun t a ha =>
      Prod.ext rfl (Subtype.ext (ProfileIsotopy.fixed _ _ (e _ (le_of_not_ge ha))))⟩
  apply (q.extend x.preservesOrientation.regular x.inj support).compress
  · intro t y hy
    by_cases d : y ∈ range x.f
    · obtain ⟨a, rfl⟩ := d
      rw [Isotopy.in_extend, h.band]
      have c : Convex ℝ {w | 0 < closedOnSideSign b w} := by
        cases b
        · change Convex ℝ {w | 0 < -w}
          simp only [neg_pos]; exact convex_Iio _
        exact convex_Ioi _
      exact ProfileIsotopy.convex p c t ((h.band _).mp hy) (k _ a.2.prop)
    rwa [Isotopy.outward_extend _ _ _ _ _ d]
  · intro y
    by_cases d : y ∈ range x.f
    · obtain ⟨a, rfl⟩ := d
      rw [Isotopy.in_extend, h.band]
      change 0 < closedOnSideSign b (ProfileIsotopy.atTime p 1 a.2.val)
      rw [ProfileIsotopy.finish]
      exact k _ a.2.prop
    rw [Isotopy.outward_extend _ _ _ _ _ d]
    exact h.off d

lemma refl (Y : OrientedManifold n) (b) : ClosedOnSide b (OrientedEmbedding.refl (slab Y)) := by
  intro d
  rw [show (OrientedEmbedding.refl (slab Y)).f = id from rfl, image_id]
  apply isClosed_le _ continuous_const
  cases b
  · exact (continuous_subtype_val.comp continuous_snd).neg
  exact continuous_subtype_val.comp continuous_snd

lemma into (p) : x.f ((refl Y b).inKeep.f p) ∈ range h.inKeep.f :=
  (h.band _).mpr (((refl Y b).band _).mp (mem_range_self p))

end ClosedOnSide

/-- Separate by range checks on and off the band. -/
def OrientedBicollar.byBand (s : OrientedBicollar Y M)
    (w : OrientedEmbedding U M) (e : OrientedEmbedding Z M)
    (W : ∀ p, s.band.f p ∈ range w.f ↔ p.2.val < 0)
    (E : ∀ p, s.band.f p ∈ range e.f ↔ 0 < p.2.val)
    (off : ∀ y, y ∉ range s.band.f → (y ∈ range w.f ↔ y ∉ range e.f)) :
    SeparatingCut Y M U Z := s.separate w e
  (by
    ext y
    rw [mem_union]
    by_cases d : y ∈ range s.band.f
    · obtain ⟨p, rfl⟩ := d
      rw [W, E, ← ne_iff_lt_or_gt]
      exact (not_congr Subtype.val_injective.eq_iff).trans
        (s.openComplement_band p.1 p.2).symm
    exact iff_of_true (by rw [off _ d]; exact or_iff_not_imp_right.mpr id)
      (fun ⟨_, eq⟩ => d ⟨_, eq⟩))
  (disjoint_left.mpr (by
    intro y u z
    by_cases d : y ∈ range s.band.f
    · obtain ⟨p, rfl⟩ := d
      exact lt_asymm ((W p).mp u) ((E p).mp z)
    exact (off _ d).mp u z))
  (fun p => (W _).mpr (neg_neg_of_pos p.2.prop.1))
  (fun p => (E _).mpr p.2.prop.1)

private lemma chain {A : OrientedManifold (n+1)}
    (i : OrientedEmbedding A U) (j : OrientedEmbedding U M) (y) :
    j.f y ∈ range (i.comp j).f ↔ y ∈ range i.f := by
  unfold OrientedEmbedding.comp
  simp only [range_comp, j.inj.mem_set_image]

private lemma sub {A : OrientedManifold (n+1)}
    (i : OrientedEmbedding A U) (j : OrientedEmbedding U M) : range (i.comp j).f ⊆ range j.f :=
  range_comp_subset_range i.f j.f

structure Overlap
    (xu : OrientedEmbedding (slab Y) U) (xz : OrientedEmbedding (slab Y) Z)
    (um : OrientedEmbedding U M) (zm : OrientedEmbedding Z M) : Prop where
  comm : xu.comp um = xz.comp zm
  cover : range um.f ∪ range zm.f = univ
  intersection : range um.f ∩ range zm.f ⊆ range (xu.comp um).f
  low : ClosedOnSide true xu
  high : ClosedOnSide false xz

namespace Overlap

variable {xu : OrientedEmbedding (slab Y) U} {xz : OrientedEmbedding (slab Y) Z}
    {um : OrientedEmbedding U M} {zm : OrientedEmbedding Z M}
    (h : Overlap xu xz um zm)

private def world : OrientedBicollar Y M where
  band := xu.comp um
  proper d := by
    let T := {p : (slab Y).X | |p.2.val| ≤ d.val}
    have a : IsClosed (um.f ⁻¹' ((xu.comp um).f '' T)) := by
      simp only [OrientedEmbedding.comp, image_comp, preimage_image_eq _ um.inj]
      exact h.low.orientedBicollar.proper d
    have b : IsClosed (zm.f ⁻¹' ((xu.comp um).f '' T)) := by
      rw [h.comm]
      simp only [OrientedEmbedding.comp, image_comp, preimage_image_eq _ zm.inj]
      exact h.high.orientedBicollar.proper d
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    rcases h.cover.symm ▸ mem_univ y with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [← um.embedding.map_nhds_eq, mem_map]
      exact a.isOpen_compl.mem_nhds hy
    · rw [← zm.embedding.map_nhds_eq, mem_map]
      exact b.isOpen_compl.mem_nhds hy

private def total : SeparatingCut Y M h.high.keep h.low.keep :=
  h.world.byBand (h.high.inKeep.comp zm) (h.low.inKeep.comp um)
    (by
      intro p
      change (xu.comp um).f p ∈ _ ↔ _
      rw [h.comm]
      exact (chain ..).trans ((h.high.band p).trans neg_pos))
    (fun p => (chain ..).trans (h.low.band p))
    (by
      intro y hy
      constructor
      · exact fun a b => hy (h.intersection ⟨sub _ _ b, sub _ _ a⟩)
      intro a
      change y ∉ range (xu.comp um).f at hy
      rcases h.cover.symm ▸ mem_univ y with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact (a ((chain ..).mpr (h.low.off ((chain ..).not.mp hy)))).elim
      rw [h.comm] at hy
      exact (chain ..).mpr (h.high.off ((chain ..).not.mp hy)))

open ClosedOnSide

private def xcut (Y : OrientedManifold n) :
    SeparatingCut Y (slab Y) (refl Y false).keep (refl Y true).keep :=
  (refl Y true).orientedBicollar.byBand (refl Y false).inKeep (refl Y true).inKeep
    (fun p => ((refl Y false).band p).trans neg_pos)
    (refl Y true).band
    (fun y hy => (hy ⟨y, rfl⟩).elim)

private def ucut : SeparatingCut Y U (refl Y false).keep h.low.keep :=
  h.low.orientedBicollar.byBand ((refl Y false).inKeep.comp xu) h.low.inKeep
    (fun p => (chain ..).trans (((refl Y false).band p).trans neg_pos))
    h.low.band
    (fun _ hy => iff_of_false (fun a => hy (sub _ _ a))
      (fun b => b (h.low.off hy)))

private def zcut : SeparatingCut Y Z h.high.keep (refl Y true).keep :=
  h.high.orientedBicollar.byBand h.high.inKeep ((refl Y true).inKeep.comp xz)
    (fun p => (h.high.band p).trans neg_pos)
    (fun p => (chain ..).trans ((refl Y true).band p))
    (fun _ hy => iff_of_true (h.high.off hy) (fun b => hy (sub _ _ b)))

private def ad : OrientedEmbedding (refl Y false).keep h.high.keep :=
  pull ((refl Y false).inKeep.comp xz) h.high.inKeep h.high.into

private def bc : OrientedEmbedding (refl Y true).keep h.low.keep :=
  pull ((refl Y true).inKeep.comp xu) h.low.inKeep h.low.into

private lemma adeq :
    h.ad.comp h.high.inKeep = (refl Y false).inKeep.comp xz :=
  pull_then ..

private lemma bceq :
    h.bc.comp h.low.inKeep = (refl Y true).inKeep.comp xu :=
  pull_then ..

def cutSquare : CutSquare xu xz um zm where
  F := Y
  A := (refl Y false).keep
  B := (refl Y true).keep
  C := h.low.keep
  D := h.high.keep
  x := xcut Y
  u := h.ucut
  z := h.zcut
  m := h.total
  ad := h.ad
  bc := h.bc
  via_xu := ⟨rfl, rfl, h.bceq⟩
  via_xz := ⟨rfl, h.adeq, rfl⟩
  via_zm := ⟨h.comm.symm, rfl, by
    change (h.bc.comp h.low.inKeep).comp um = _
    rw [h.bceq]
    exact congrArg ((refl Y true).inKeep.comp) h.comm⟩
  via_um := ⟨rfl, by
    change (h.ad.comp h.high.inKeep).comp zm = _
    rw [h.adeq]
    exact congrArg ((refl Y false).inKeep.comp) h.comm.symm, rfl⟩
  westX_compresses := (refl Y false).compress
  bx := (refl Y true).compress
  eastU_compresses := h.low.compress
  westZ_compresses := h.high.compress

end Overlap

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

/-! ## Crossing -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

namespace Crossing

section
variable (P : OrientedManifold n)

private lemma spanOrientation :
    ∃ w : Orientation.Field (P.toOpenManifold.sum P.toOpenManifold),
      Orientation.PreservesOrientation P.orientation w Sum.inl ∧
        Orientation.PreservesOrientation P.orientation.neg w Sum.inr := by
  let f : Bool → P.X → (P.toOpenManifold.sum P.toOpenManifold).X :=
    fun | false => Sum.inl | true => Sum.inr
  let u : Bool → Orientation.Field P.toOpenManifold :=
    fun | false => P.orientation | true => P.orientation.neg
  have h : ∀ i, P.atlas.LocalDiffeo (P.toOpenManifold.sum P.toOpenManifold).atlas (f i)
    | false => P.atlas.localDiffeo_inl P.atlas
    | true => P.atlas.localDiffeo_inr P.atlas
  have cover : ∀ y, ∃ i, ∃ x, f i x = y := by
    rintro (x|x)
    · exact ⟨false, x, rfl⟩
    exact ⟨true, x, rfl⟩
  obtain ⟨w, k⟩ :=
    Orientation.descendOrientation (C := fun _ => P.toOpenManifold)
      (B := P.toOpenManifold.sum P.toOpenManifold)
    f h u cover (by rintro (_|_) (_|_) x z e <;> cases e <;> rfl)
  exact ⟨w, k false, k true⟩

def span : OrientedManifold n where
  toOpenManifold := P.toOpenManifold.sum P.toOpenManifold
  orientation := (spanOrientation P).choose
  hausdorff := inferInstanceAs (T2Space (P.X ⊕ P.X))
  secondCountable := inferInstanceAs (SecondCountableTopology (P.X ⊕ P.X))

abbrev pair := slab (span P)

private lemma sdir : (slab P).orientation = Orientation.rightFirst P.orientation Orientation.bandOrientation :=
  Orientation.withBand_eq _

def ax : OrientedEmbedding (slab P) (pair P) where
  f := Prod.map Sum.inl id
  inj := Sum.inl_injective.prodMap injective_id
  preservesOrientation := by
    rw [sdir, sdir]
    exact (spanOrientation P).choose_spec.1.prod (.identity _)

def bx : OrientedEmbedding (slab P) (pair P) where
  f := Prod.map Sum.inr Band.reflect
  inj := Sum.inr_injective.prodMap Band.reflect.injective
  preservesOrientation := by
    have s :
        Orientation.PreservesOrientation Orientation.bandOrientation.neg Orientation.bandOrientation
          Band.reflect :=
      Orientation.positive_band_val.of_comp_left Subtype.val_injective
        ((Orientation.positive_band_val.comp (Orientation.negative_real contDiff_neg (by simp))).negL)
    have k := (spanOrientation P).choose_spec.2.prod s
    rw [Orientation.rightFirst_neg_left, Orientation.rightFirst_neg_right,
        TangentOrientation.AtlasOrientation.neg_neg] at k
    rw [sdir, sdir]
    exact k

lemma cover : range (ax P).f ∪ range (bx P).f = univ := by
  apply eq_univ_of_forall
  rintro ⟨x|x,t⟩
  · exact .inl ⟨(x, t), rfl⟩
  obtain ⟨t, rfl⟩ := Band.reflect.surjective t
  exact .inr ⟨(x, t), rfl⟩

lemma disj : Disjoint (range (ax P).f) (range (bx P).f) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  cases congrArg Prod.fst h

end

variable {P : OrientedManifold n}

lemma cases_pair (x : (pair P).X) :
    (∃ y, (ax P).f y = x) ∨ ∃ y, (bx P).f y = x :=
  show x ∈ range (ax P).f ∪ range (bx P).f from (cover P).symm ▸ mem_univ _

section
variable {M : OrientedManifold (n+1)} (a b : OrientedEmbedding (slab P) M)

private def comb (x : (pair P).X) : M.X :=
  match x.1 with
  | .inl y => a.f (y,x.2)
  | .inr y => b.f (y,Band.reflect.symm x.2)

private lemma ba (y) : comb a b ((ax P).f y) = a.f y := rfl

private lemma bb (y) : comb a b ((bx P).f y) = b.f y :=
  congrArg b.f (Prod.ext rfl (Band.reflect.symm_apply_apply _))

def cross (d : Disjoint (range a.f) (range b.f)) : OrientedEmbedding (pair P) M where
  f := comb a b
  inj := by
    intro x y
    rcases cases_pair x with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
      rcases cases_pair y with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;> simp only [ba,bb]
    · exact fun h => congrArg _ (a.inj h)
    · exact fun h => (disjoint_left.mp d (mem_range_self x) ⟨_, h.symm⟩).elim
    · exact fun h => (disjoint_left.mp d (mem_range_self y) ⟨_, h⟩).elim
    · exact fun h => congrArg _ (b.inj h)
  preservesOrientation := Orientation.positive_of fun x => by
    rcases cases_pair x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact ((ax P).preservesOrientation.pointwise y).of_comp_right
        (a.preservesOrientation.pointwise y)
    · exact ((bx P).preservesOrientation.pointwise y).of_comp_right
        ((b.preservesOrientation.pointwise y).germ (Eventually.of_forall fun _ => (bb ..).symm))

lemma cross_b (d y) :
    (cross a b d).f ((bx P).f y) = b.f y := bb a b _

end

def lo (t : Band) : Band :=
  ⟨(t.val - 2)/3, by constructor <;> linarith [t.prop.1, t.prop.2]⟩

def hi (t : Band) : Band :=
  ⟨(t.val + 2)/3, by constructor <;> linarith [t.prop.1, t.prop.2]⟩

def west (P : OrientedManifold n) : OrientedEmbedding (slab P) (slab P) where
  f := Prod.map id lo
  preservesOrientation := by
    rw [sdir]
    exact (Orientation.PreservesOrientation.identity _).prod
      (Orientation.positive_band_val.of_comp_left Subtype.val_injective
      (Orientation.positive_band_val.comp (Orientation.positive_real (f := fun t => (t-2)/3)
        (by fun_prop) (by intro t; norm_num))))
  inj := injective_id.prodMap (by
    intro t u e
    have h := congrArg Subtype.val e
    simp only [lo] at h
    exact Subtype.ext (by linarith))

def east (g : OrientedEmbedding P P) : OrientedEmbedding (slab P) (slab P) where
  f := Prod.map g.f hi
  preservesOrientation := by
    rw [sdir]
    exact g.preservesOrientation.prod (Orientation.positive_band_val.of_comp_left
        Subtype.val_injective
      (Orientation.positive_band_val.comp (Orientation.positive_real (f := fun t => (t+2)/3)
        (by fun_prop) (by intro t; norm_num))))
  inj := g.inj.prodMap (by
    intro t u e
    have h := congrArg Subtype.val e
    simp only [hi] at h
    exact Subtype.ext (by linarith))

lemma lo_lt (t) : (lo t).val < -(1/3) := by
  simp only [lo]; linarith [t.prop.2]

lemma hi_gt (t) : 1/3 < (hi t).val := by
  simp only [hi]; linarith [t.prop.1]

lemma west_iff (x : (slab P).X) :
    x ∈ range (west P).f ↔ x.2.val < -(1/3) := by
  constructor
  · rintro ⟨x, rfl⟩; exact lo_lt x.2
  intro h
  refine ⟨(x.1, ⟨3*x.2.val + 2, by constructor <;> linarith [x.2.prop.1]⟩),
    Prod.ext rfl (Subtype.ext ?_)⟩
  simp only [west, Prod.map_snd, lo]; ring

lemma east_iff (g : OrientedEmbedding P P) (s : Surjective g.f) (x) :
    x ∈ range (east g).f ↔ 1/3 < x.2.val := by
  constructor
  · rintro ⟨x, rfl⟩; exact hi_gt x.2
  intro h
  obtain ⟨y, e⟩ := s x.1
  refine ⟨(y, ⟨3*x.2.val - 2, by constructor <;> linarith [x.2.prop.2]⟩),
    Prod.ext e (Subtype.ext ?_)⟩
  simp only [east, Prod.map_snd, hi]; ring

lemma disjoint_west_east (g : OrientedEmbedding P P) :
    Disjoint (range (west P).f) (range (east g).f) := by
  rw [disjoint_left]
  rintro _ h ⟨x, rfl⟩
  have k : (hi x.2).val < -(1/3) := (west_iff _).mp h
  linarith [hi_gt x.2]

def xu (P : OrientedManifold n) : OrientedEmbedding (pair P) (slab P) :=
  cross (west P) (east (OrientedEmbedding.refl _)) (disjoint_west_east _)

def xz (g : OrientedEmbedding P P) : OrientedEmbedding (pair P) (slab P) :=
  cross (east g) (west P) (disjoint_west_east g).symm

lemma ua (x) : (xu P).f ((ax P).f x) = (west P).f x := rfl

lemma ub (x) : (xu P).f ((bx P).f x) = (east (OrientedEmbedding.refl P)).f x :=
  cross_b (west P) _ _ x

lemma za (g : OrientedEmbedding P P) (x) : (xz g).f ((ax P).f x) = (east g).f x := rfl

lemma zb (g : OrientedEmbedding P P) (x) : (xz g).f ((bx P).f x) = (west P).f x :=
  cross_b (east g) _ _ x

lemma uthirds (P : OrientedManifold n) :
    Thirds ((ax P).comp (xu P)) ((bx P).comp (xu P)) (OrientedEmbedding.refl _) where
  left _ := ⟨rfl, rfl⟩
  right _ := by simp only [OrientedEmbedding.comp,comp_apply,ub]; exact ⟨rfl,rfl⟩

lemma zthirds (g : OrientedEmbedding P P) :
    Thirds ((bx P).comp (xz g)) ((ax P).comp (xz g)) g where
  left _ := by simp only [OrientedEmbedding.comp,comp_apply,zb]; exact ⟨rfl,rfl⟩
  right _ := ⟨rfl, rfl⟩

lemma thirds_or (t : ℝ) : 1/3 < |t| ↔ 1/3 < t ∨ t < -(1/3) := by
  rw [← not_le, abs_le, not_and_or, not_le, not_le, or_comm]

lemma xu_iff (x : (slab P).X) :
    x ∈ range (xu P).f ↔ 1/3 < |x.2.val| := by
  rw [thirds_or, ← west_iff, ← east_iff (OrientedEmbedding.refl P) surjective_id]
  constructor
  · rintro ⟨x, rfl⟩
    rcases cases_pair x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact .inr ⟨y, rfl⟩
    · exact .inl ⟨_, (ub y).symm⟩
  · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
    · exact ⟨_, ub y⟩
    · exact ⟨_, ua y⟩

lemma xz_iff (g : OrientedEmbedding P P) (s : Surjective g.f) (x) :
    x ∈ range (xz g).f ↔ 1/3 < |x.2.val| := by
  rw [thirds_or, ← west_iff, ← east_iff g s]
  constructor
  · rintro ⟨x, rfl⟩
    rcases cases_pair x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact .inl ⟨y, rfl⟩
    · exact .inr ⟨_, (zb g y).symm⟩
  · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
    · exact ⟨_, za g y⟩
    · exact ⟨_, zb g y⟩

private lemma closedOnSide {b} {f : OrientedEmbedding (pair P) (slab P)}
    (r : ∀ x, x ∈ range f.f ↔ 1/3 < |x.2.val|)
    (e : ∀ p, |(f.f p).2.val| = (2 - closedOnSideSign b p.2.val)/3) :
    ClosedOnSide b f := by
  intro d
  have c : IsClosed {x : (slab P).X | (2-d.val)/3 ≤ |x.2.val|} :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).abs
  convert c using 1
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨p, h, rfl⟩; rw [e]; linarith
  intro h
  obtain ⟨p, rfl⟩ := (r x).mpr (by linarith [d.prop.2])
  rw [e] at h
  exact ⟨p, by linarith, rfl⟩

lemma low (P : OrientedManifold n) : ClosedOnSide true (xu P) := by
  refine closedOnSide xu_iff (fun p => ?_)
  rcases cases_pair p with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · change |(lo y.2).val| = (2-y.2.val)/3
    rw [abs_of_neg (by linarith [lo_lt y.2])]
    simp only [lo]; ring
  · rw [ub]
    change |(hi y.2).val| = (2 - -y.2.val)/3
    rw [abs_of_pos (by linarith [hi_gt y.2])]
    simp only [hi]; ring

lemma high (g : OrientedEmbedding P P) (s : Surjective g.f) : ClosedOnSide false (xz g) := by
  refine closedOnSide (xz_iff g s) (fun p => ?_)
  rcases cases_pair p with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · change |(hi y.2).val| = (2 - -y.2.val)/3
    rw [abs_of_pos (by linarith [hi_gt y.2])]
    simp only [hi]; ring
  · rw [zb]
    change |(lo y.2).val| = (2 - - -y.2.val)/3
    rw [abs_of_neg (by linarith [lo_lt y.2])]
    simp only [lo]; ring

end Crossing

end

end OAI.Geometry.Manifold.Collars.InteriorCuts
