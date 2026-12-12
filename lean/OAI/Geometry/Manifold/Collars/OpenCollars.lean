import OAI.Geometry.Manifold.CylinderOrientations

/-!
Proper collars give boundary compactifications. An oriented bicollar specifies the two sides of its
midsection.
-/

/-!
## Compactifying a Hall along a proper collar

Glue on a boundary component from a prescribed collar.
-/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

/-- A collar identifying `b` as a boundary to add to `M`. -/
structure OpenCollar (b : OpenManifold n) (M : OrientedManifold (n+1)) where
  innerCollar : b.X × OpenUnit → M.X
  inj : Injective innerCollar
  regular : (b.atlas.prod unitIntervalAtlas).LocalDiffeo M.atlas innerCollar
  proper (d : Half) : IsClosed (innerCollar '' {q | q.2.val ≤ d.val})

namespace OpenCollar

variable {b : OpenManifold n} {M : OrientedManifold (n+1)} (c : OpenCollar b M)

lemma embedding : IsOpenEmbedding c.innerCollar :=
  .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.mpr
    fun x => (c.regular x).contMDiffAt.continuousAt) c.inj c.regular.isOpenMap

/-- Add the boundary to the interior. -/
inductive Space (c : OpenCollar b M) where
  | interior (x : M.X)
  | boundary (y : b.X)

abbrev interiorInclusion : M.X → c.Space := Space.interior

abbrev boundaryInclusion : b.X → c.Space := Space.boundary

def collar (x : b.X × Half) : c.Space :=
  if h : x.2 = 0 then .boundary x.1 else
   .interior (c.innerCollar (x.1, ⟨x.2.val, Half.coe_gt_of_ne_zero h, x.2.property.2⟩))

lemma shallow (x : b.X) : c.collar (x, 0) = c.boundaryInclusion x := dite_eq_left rfl

abbrev inc {α : Type} := Prod.map (id (α := α)) toHalf

lemma deep (x : b.X × OpenUnit) : c.collar (inc x) = c.interiorInclusion (c.innerCollar x) :=
  dite_eq_right (toHalf_ne_zero x.2)

lemma collar_injective : Injective c.collar := by
  rintro ⟨x, s⟩ ⟨y, t⟩ e
  dsimp [collar] at e
  split at e <;> split at e
  · cases e; congr 1; exact ‹s = 0›.trans ‹t = 0›.symm
  · contradiction
  · contradiction
  · exact congrArg inc (c.inj (Space.interior.inj e))

lemma meet {x y} : c.collar x = c.interiorInclusion y ↔
    ∃ t, x = inc t ∧ y = c.innerCollar t := by
  constructor
  · unfold collar
    split
    · intro e; contradiction
    · intro e; exact ⟨_, rfl, (Space.interior.inj e).symm⟩
  · rintro ⟨t, rfl, rfl⟩; exact c.deep t

lemma pull_collar (u : Set M.X) :
    c.collar ⁻¹' (c.interiorInclusion '' u) = inc '' (c.innerCollar ⁻¹' u) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨t, rfl, rfl⟩ := c.meet.mp e.symm
    exact ⟨t, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, (c.deep x).symm⟩

lemma pull_interiorInclusion (u : Set (b.X × Half)) :
    c.interiorInclusion ⁻¹' (c.collar '' u) = c.innerCollar '' (inc ⁻¹' u) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨t, rfl, rfl⟩ := c.meet.mp e
    exact ⟨t, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, c.deep x⟩

instance : TopologicalSpace c.Space :=
  TopologicalSpace.coinduced c.interiorInclusion inferInstance ⊔
    TopologicalSpace.coinduced c.collar inferInstance

lemma open_iff {u : Set c.Space} :
    IsOpen u ↔ IsOpen (c.interiorInclusion ⁻¹' u) ∧ IsOpen (c.collar ⁻¹' u) :=
  Iff.rfl

lemma closed_iff {u : Set c.Space} :
    IsClosed u ↔ IsClosed (c.interiorInclusion ⁻¹' u) ∧ IsClosed (c.collar ⁻¹' u) := by
  simp only [← isOpen_compl_iff, c.open_iff, preimage_compl]

private lemma incOpen {α : Type} [TopologicalSpace α] :
    IsOpenEmbedding (@inc α) := IsOpenEmbedding.id.prodMap isOpenEmbedding_toHalf

lemma interiorInclusion_embedding : IsOpenEmbedding c.interiorInclusion := by
  have inj : Injective c.interiorInclusion := fun _ _ => Space.interior.inj
  refine .of_continuous_injective_isOpenMap (continuous_def.mpr ?_) inj ?_
  · exact fun _ h => (c.open_iff.mp h).1
  · intro u hu
    rw [c.open_iff, preimage_image_eq _ inj, c.pull_collar]
    exact ⟨hu, incOpen.isOpenMap _ (hu.preimage c.embedding.continuous)⟩

lemma collar_embedding : IsOpenEmbedding c.collar := by
  refine .of_continuous_injective_isOpenMap (continuous_def.mpr ?_) c.collar_injective ?_
  · exact fun _ h => (c.open_iff.mp h).2
  · intro u hu
    rw [c.open_iff, preimage_image_eq _ c.collar_injective, c.pull_interiorInclusion]
    exact ⟨c.embedding.isOpenMap _ (hu.preimage incOpen.continuous), hu⟩

lemma collar_proper : ClosedSubcollars c.collar := by
  intro d
  rw [c.closed_iff, preimage_image_eq _ c.collar_injective, c.pull_interiorInclusion]
  exact ⟨c.proper d,
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const⟩

private lemma slotEnd_aux : IsEmbedding (fun y : b.X => c.innerCollar
    (y, ⟨1/2, by constructor <;> norm_num⟩)) :=
  c.embedding.isEmbedding.comp (isEmbedding_prodMkLeft _)

instance : SecondCountableTopology c.Space := by
  have := c.slotEnd_aux.secondCountableTopology
  have o := c.interiorInclusion_embedding.isOpenMap.sumElim c.collar_embedding.isOpenMap
  refine _root_.Topology.IsOpenQuotientMap.secondCountableTopology
    (π := Sum.elim c.interiorInclusion c.collar) ⟨?_, c.interiorInclusion_embedding.continuous.sumElim c.collar_embedding.continuous, o⟩
  rintro (x|x)
  · exact ⟨.inl x, rfl⟩
  · exact ⟨.inr (x, 0), c.shallow x⟩

private def Separated (x y : c.Space) : Prop :=
    ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v

private lemma separation_map {X} [TopologicalSpace X] [T2Space X]
    {f : X → c.Space} (e : IsOpenEmbedding f) {x y}
    (h : f x ≠ f y) : c.Separated (f x) (f y) := by
  obtain ⟨u, v, ou, ov, hx, hy, d⟩ := t2_separation (show x ≠ y from fun a => h (congrArg _ a))
  refine ⟨_, _, e.isOpenMap _ ou, e.isOpenMap _ ov, ⟨_, hx, rfl⟩, ⟨_, hy, rfl⟩,
      disjoint_left.mpr ?_⟩
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, a⟩
  exact disjoint_left.mp d hz (e.injective a ▸ hw)

private lemma separation_boundaryInclusion {x y} (h : c.boundaryInclusion x ≠ y) :
    c.Separated (c.boundaryInclusion x) y := by
  rw [← c.shallow] at *
  by_cases hy : y ∈ range c.collar
  · have := c.slotEnd_aux.t2Space
    obtain ⟨y, rfl⟩ := hy
    exact c.separation_map c.collar_embedding h
  let d : Half := ⟨1/2, by constructor <;> norm_num⟩
  have o : IsOpen {q : b.X × Half | q.2.val < d.val} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  refine ⟨_, _, c.collar_embedding.isOpenMap _ o, (c.collar_proper d).isOpen_compl,
    ⟨_, show (0 : ℝ) < 1/2 by norm_num, rfl⟩,
    fun ⟨q, _, e⟩ => hy ⟨q, e⟩, disjoint_left.mpr ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hh; exact hh ⟨q, (show q.2.val < d.val from hq).le, rfl⟩

instance : T2Space c.Space := by
  rw [t2Space_iff]
  rintro (x|x) y h
  · rcases y with (y|y)
    · exact c.separation_map c.interiorInclusion_embedding h
    · obtain ⟨u, v, ou, ov, hu, hv, d⟩ := c.separation_boundaryInclusion h.symm
      exact ⟨v, u, ov, ou, hv, hu, d.symm⟩
  · exact c.separation_boundaryInclusion h

lemma boundaryInclusion_range : range c.boundaryInclusion = (range c.interiorInclusion)ᶜ := by
  ext x
  constructor
  · rintro ⟨_, rfl⟩ ⟨_, h⟩; contradiction
  · cases x with
    | interior x => exact fun h => (h ⟨x,rfl⟩).elim
    | boundary x => exact fun _ => ⟨x,rfl⟩

def strap : Collar b.X c.Space where
  map := c.collar
  emb := c.collar_embedding
  closed := by
    rw [show c.collar ∘ zeroSection = c.boundaryInclusion from funext c.shallow,
        c.boundaryInclusion_range]
    exact c.interiorInclusion_embedding.isOpen_range.isClosed_compl

lemma boundaryInclusion_eq : c.strap.boundary = c.boundaryInclusion := funext c.shallow

def patch : Patch c.Space (n+1) where
  domain := M.toOpenManifold
  f := c.interiorInclusion
  open_emb := c.interiorInclusion_embedding

private lemma pull_eq_rise (h) : c.patch.pull c.strap.inside h = c.innerCollar := by
  funext x; apply c.interiorInclusion_embedding.injective
  exact (c.patch.map_pull h x).trans (c.deep x)

def cell : OrientedBody b where
  X := c.Space
  manifold := {
    collar := c.strap
    inner := c.patch
    mem_inner_iff := by
      intro x; rw [c.boundaryInclusion_eq, c.boundaryInclusion_range, mem_compl_iff, not_not]; rfl
    collar_local := by rw [c.pull_eq_rise]; exact c.regular
  }
  proper := c.collar_proper
  orientation := M.orientation

abbrev collaredPiece : CollaredPiece n := ⟨_, c.cell⟩

lemma innerCollar_cell : c.cell.manifold.innerCollar = c.innerCollar := c.pull_eq_rise _

end OpenCollar

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

/-!
## A seam, at hall level

The complement of the center splits with `OpenCollar` collars.
-/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

/-- Signed slab (time then Y). -/
def slab (Y : OrientedManifold n) : OrientedManifold (n+1) where
  toOpenManifold := Y.toOpenManifold.prod openBand
  orientation := Orientation.withBand Y.orientation
  hausdorff := inferInstanceAs (T2Space (Y.X × Band))
  secondCountable := inferInstanceAs (SecondCountableTopology (Y.X × Band))

/-- Seam in an open chamber (ignoring ends). -/
structure OrientedBicollar (Y : OrientedManifold n) (M : OrientedManifold (n+1)) where
  band : OrientedEmbedding (slab Y) M
  proper (d : Half) :
    IsClosed (band.f '' {a | |a.2.val| ≤ d.val})

structure InteriorBicollar (Y : OrientedManifold n)
    (M : CollaredPiece n) extends OrientedBicollar Y M.inside where
  away : Disjoint (range band.f) (range M.body.innerCollar)

def openPart (M : OrientedManifold n) (U : TopologicalSpace.Opens M.X) : OrientedManifold n where
  toOpenManifold := M.toOpenManifold.restrict U
  orientation := Orientation.pullOrientation (SmoothStructure.localDiffeoAt_inclusion U) M.orientation
  hausdorff := inferInstanceAs (T2Space U)
  secondCountable := inferInstanceAs (SecondCountableTopology U)

def openInclusion (M : OrientedManifold n) (U : TopologicalSpace.Opens M.X) :
    OrientedEmbedding (openPart M U) M where
  f := Subtype.val
  inj := Subtype.val_injective
  preservesOrientation := Orientation.positive_pullOrientation ..

variable {Y : OrientedManifold n} {M : OrientedManifold (n+1)}

namespace OrientedBicollar
variable (s : OrientedBicollar Y M)

def midsection (y : Y.X) := s.band.f (y, 0)

lemma closed_midsection : IsClosed (range s.midsection) := by
  rw [show range s.midsection = s.band.f '' {a | |a.2.val| ≤ (0:Half).val} from ?_]
  · exact s.proper _
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨(y,0),show |(0:ℝ)| ≤ 0 from abs_zero.le,rfl⟩
  · rintro ⟨⟨y, t⟩, h, rfl⟩
    obtain rfl : t = 0 := Subtype.ext (abs_nonpos_iff.mp h)
    exact ⟨_, rfl⟩

def openComplement : TopologicalSpace.Opens M.X :=
  ⟨_, s.closed_midsection.isOpen_compl⟩

/-- Interior of cutting along the seam, no faces. -/
abbrev complement := openPart M s.openComplement

abbrev join := openInclusion M s.openComplement

lemma range_join : range s.join.f = (range s.midsection)ᶜ := Subtype.range_val

lemma openComplement_band (x) (t) :
    s.band.f (x, t) ∈ s.openComplement ↔ t ≠ 0 := by
  constructor
  · rintro h rfl; exact h ⟨_, rfl⟩
  · rintro h ⟨y, e⟩; exact h (congrArg Prod.snd (s.band.inj e).symm)

lemma closed_band_part (d : Half)
    (S : Set (slab Y).X) (hc : IsClosed S)
    (h : ∀ a ∈ S, |a.2.val| ≤ d.val) : IsClosed (s.band.f '' S) := by
  obtain ⟨T, hT, rfl⟩ := s.band.embedding.isInducing.isClosed_iff.mp hc

  rw [← inter_eq_self_of_subset_right
    (show s.band.f ⁻¹' T ⊆ {a | |a.2.val| ≤ d.val} from h)]
  rw [image_inter_preimage]; exact (s.proper d).inter hT

/-- Two sides as `OpenCollar` collars, positive side first. -/
def positiveCollar : OpenCollar Y.toOpenManifold s.complement where
  innerCollar x := ⟨s.band.f (positiveSide x), (s.openComplement_band _ _).mpr fun e =>
    x.2.property.1.ne' (congrArg Subtype.val e)⟩
  inj := fun _ _ h => isOpenEmbedding_positiveSide.injective (s.band.inj (congrArg Subtype.val h))
  regular x := SmoothStructure.cancel_left (s.join.preservesOrientation.regular _) s.join.inj
    (((localDiffeo_positiveSide Y.atlas).comp s.band.preservesOrientation.regular) x)
  proper d := by
    let S : Set (slab Y).X := {a | a.2.val ∈ Icc 0 d.val}
    have hc : IsClosed (s.band.f '' S) := s.closed_band_part d S
      (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd))
      (fun a h => by rw [abs_of_nonneg h.1]; exact h.2)
    convert hc.preimage s.join.embedding.continuous using 1
    ext x; constructor
    · rintro ⟨⟨y, t⟩, h, rfl⟩; exact ⟨positiveSide (y, t), ⟨t.property.1.le, h⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, h, e⟩
      have nz := (s.openComplement_band _ _).mp (show s.band.f (y, t) ∈ s.openComplement from
        e.symm ▸ x.property)
      exact ⟨(y, ⟨t.1, h.1.lt_of_ne (fun e => nz (Subtype.ext e.symm)), t.property.2⟩),
        h.2, Subtype.ext e⟩

def negativeCollar : OpenCollar Y.toOpenManifold s.complement where
  innerCollar x := ⟨s.band.f (negativeSide x), (s.openComplement_band _ _).mpr fun e =>
    x.2.property.1.ne' (neg_eq_zero.mp (congrArg Subtype.val e))⟩
  inj := fun _ _ h => isOpenEmbedding_negativeSide.injective (s.band.inj (congrArg Subtype.val h))
  regular x := SmoothStructure.cancel_left (s.join.preservesOrientation.regular _) s.join.inj
    (((localDiffeo_negativeSide Y.atlas).comp s.band.preservesOrientation.regular) x)
  proper d := by
    let S : Set (slab Y).X := {a | -a.2.val ∈ Icc 0 d.val}
    have hc : IsClosed (s.band.f '' S) := s.closed_band_part d S
      (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd).neg)
      (fun a h => by rw [abs_of_nonpos (neg_nonneg.mp h.1)]; exact h.2)
    convert hc.preimage s.join.embedding.continuous using 1
    ext x; constructor
    · rintro ⟨⟨y, t⟩, h, rfl⟩; refine ⟨negativeSide (y, t), ?_, rfl⟩
      change - -t.val ∈ Icc 0 d.val; rw [neg_neg]; exact ⟨t.property.1.le, h⟩
    · rintro ⟨⟨y, t⟩, h, e⟩
      have nz := (s.openComplement_band _ _).mp (show s.band.f (y, t) ∈ s.openComplement from
        e.symm ▸ x.property)
      let u : OpenUnit := ⟨-t.1, h.1.lt_of_ne (fun e => nz
        (Subtype.ext (neg_eq_zero.mp e.symm))), by simpa using neg_lt_neg t.property.1⟩

      exact ⟨(y, u), h.2, Subtype.ext ((congrArg s.band.f
        (show negativeSide (y, u) = (y, t) from Prod.ext rfl (Subtype.ext (neg_neg _)))).trans e)⟩

lemma disjoint :
    Disjoint (range s.positiveCollar.innerCollar) (range s.negativeCollar.innerCollar) := by
  rw [disjoint_left]
  rintro _ ⟨⟨x, t⟩, rfl⟩ ⟨⟨y, u⟩, e⟩
  have k : -u.1 = t.1 := congrArg (fun p => p.2.val) (s.band.inj (congrArg s.join.f e))
  exact (neg_neg_of_pos u.property.1).not_gt (k.symm ▸ t.property.1)

end OrientedBicollar

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

variable {n : ℕ}

namespace OpenCollar

variable {b : OpenManifold n} {M N : OrientedManifold (n+1)}

def restrict (c : OpenCollar b M) (j : OrientedEmbedding N M)
    (h : ∀ x, ∃ y, j.f y = c.innerCollar x) : OpenCollar b N where
  innerCollar x := (h x).choose
  inj := by
    intro x y e; apply c.inj
    rw [← (h x).choose_spec, ← (h y).choose_spec]; exact congrArg _ e
  regular := by
    intro x; apply SmoothStructure.cancel_left (j.preservesOrientation.regular _) j.inj
    rw [show j.f ∘ (fun x => (h x).choose) = _ from funext fun x => (h x).choose_spec]
    exact c.regular x
  proper d := by
    convert (c.proper d).preimage j.embedding.continuous using 1
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, (h x).choose_spec.symm⟩
    · rintro ⟨x, hx, e⟩; exact ⟨_, hx, j.inj ((h x).choose_spec.trans e)⟩

lemma restrict_innerCollar (c : OpenCollar b M) (j : OrientedEmbedding N M)
    (h : ∀ x, ∃ y, j.f y = c.innerCollar x) (x) :
    j.f ((c.restrict j h).innerCollar x) = c.innerCollar x :=
  (h x).choose_spec

variable {b' : OpenManifold n} (c : OpenCollar b M) (c' : OpenCollar b' M)
  (h : Disjoint (range c.innerCollar) (range c'.innerCollar))

include h in

def add : OpenCollar (b.sum b') M where
  innerCollar p := Sum.elim (fun x => c.innerCollar (x, p.2)) (fun x => c'.innerCollar (x, p.2)) p.1
  inj := by
    rintro ⟨x|x,t⟩ ⟨y|y,u⟩ e
    · exact congrArg (Prod.map Sum.inl id) (c.inj e)
    · exact (disjoint_left.mp h (mem_range_self (x, t)) ⟨_, e.symm⟩).elim
    · exact (disjoint_left.mp h (mem_range_self (y, u)) ⟨_, e⟩).elim
    · exact congrArg (Prod.map Sum.inr id) (c'.inj e)
  regular := SmoothStructure.localDiffeo_of_sum_prod _ _ _ _ c.regular c'.regular
  proper d := by
    convert (c.proper d).union (c'.proper d) using 1
    ext x; constructor
    · rintro ⟨⟨y|y,t⟩,hy,rfl⟩
      · exact .inl ⟨(y, t), hy, rfl⟩
      · exact .inr ⟨(y, t), hy, rfl⟩
    · rintro (⟨⟨y,t⟩,hy,rfl⟩ | ⟨⟨y,t⟩,hy,rfl⟩)
      · exact ⟨(.inl y, t), hy, rfl⟩
      · exact ⟨(.inr y, t), hy, rfl⟩

end OpenCollar

def boundaryCollar (M : CollaredPiece n) : OpenCollar M.bd M.inside where
  innerCollar := M.body.innerCollar
  inj := by
    intro x y e
    exact M.body.collar.inner_emb.injective
      ((M.body.map_innerCollar x).symm.trans ((congrArg M.interiorInclusion e).trans (M.body.map_innerCollar y)))
  regular := M.body.innerCollar_local
  proper d := by
    convert (M.cell.proper d).preimage M.body.inner.open_emb.continuous using 1
    ext x; constructor
    · rintro ⟨⟨y, t⟩, hy, rfl⟩
      exact ⟨(y, toHalf t), hy, (M.body.map_innerCollar (y, t)).symm⟩
    · rintro ⟨⟨y, t⟩, hy, e⟩
      have hz : t ≠ 0 := by
        rintro rfl; exact M.body.inner_not_boundary x ⟨_, e⟩
      obtain ⟨t, rfl⟩ := Band.exists_toHalf hz
      exact ⟨(y, t), hy, M.body.inner.open_emb.injective ((M.body.map_innerCollar _).trans e)⟩

variable {Y : OrientedManifold n}

/-- `OpenCollar` collar made from the two sides of the seam. -/
def OrientedBicollar.both {M} (s : OrientedBicollar Y M) :
    OpenCollar (Y.toOpenManifold.sum Y.toOpenManifold) s.complement :=
  s.positiveCollar.add s.negativeCollar s.disjoint

namespace InteriorBicollar
variable {M} (s : InteriorBicollar Y M)

def outer : OpenCollar M.bd s.complement :=
  (boundaryCollar M).restrict s.join <| by
    intro x
    change M.body.innerCollar x ∈ range s.join.f
    rw [s.range_join]; rintro ⟨y, e⟩
    exact disjoint_left.mp s.away ⟨(y, 0), e⟩ (mem_range_self x)

lemma join_outer x :
    s.join.f (s.outer.innerCollar x) = M.body.innerCollar x :=
  (boundaryCollar M).restrict_innerCollar ..

lemma separate : Disjoint (range s.both.innerCollar) (range s.outer.innerCollar) := by
  rw [disjoint_left]; rintro _ ⟨⟨x|x,t⟩,rfl⟩ ⟨y,e⟩
  · exact disjoint_right.mp s.away ⟨y, (s.join_outer y).symm.trans (congrArg s.join.f e)⟩
      (mem_range_self (positiveSide (x, t)))
  · exact disjoint_right.mp s.away ⟨y, (s.join_outer y).symm.trans (congrArg s.join.f e)⟩
      (mem_range_self (negativeSide (x, t)))

def cut : OpenCollar ((Y.toOpenManifold.sum Y.toOpenManifold).sum M.bd) s.complement :=
  s.both.add s.outer s.separate

end InteriorBicollar

end

end OAI.Geometry.Manifold.Collars.InteriorCuts
