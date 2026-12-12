import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Manifold.Gluing.TransverseCut

/-!
A bicollar of a separating hypersurface determines an oriented cut and its restrictions.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter _root_.Topology

variable {n : ℕ} {B : OpenManifold n} {M : OrientedManifold (n+1)}

/-- Bicollar in an oriented manifold. -/
structure Bicollar (B : OpenManifold n) (M : OrientedManifold (n+1)) where
  run : B.X × Band → M.X
  localDiffeo : (B.atlas.prod bandAtlas).LocalDiffeo M.atlas run
  inj : Injective run
  properPos : ClosedSubcollars (run ∘ Prod.map id Band.pos)
  properNeg : ClosedSubcollars (run ∘ Prod.map id Band.neg)

namespace Bicollar

variable (s : Bicollar B M)

lemma embedding : IsOpenEmbedding s.run :=
  .of_continuous_injective_isOpenMap s.localDiffeo.contMDiff.continuous s.inj
    s.localDiffeo.isOpenMap

def reverse : Bicollar B M where
  run := s.run ∘ Prod.map id Band.reflect
  localDiffeo := (B.atlas.id_local.prod reflection.isLocalDiffeomorph).comp s.localDiffeo
  inj := s.inj.comp (injective_id.prodMap Band.reflect.injective)
  properPos := s.properNeg
  properNeg := by
    have h : Prod.map (id (α := B.X)) Band.reflect ∘ Prod.map id Band.neg = Prod.map id Band.pos :=
      funext fun x => Prod.ext rfl (Subtype.ext (_root_.neg_neg _))
    rw [Function.comp_assoc, h]
    exact s.properPos

abbrev wall (x : B.X) := s.run (x, 0)

lemma reverse_wall (x) : s.reverse.wall x = s.wall x :=
  congrArg s.run (Prod.ext rfl (Subtype.ext (neg_zero (G := ℝ))))

structure PositiveRegion where
  set : Set M.X
  closed : IsClosed set
  opens : IsOpen (set \ range s.wall)
  side : ∀ x t, s.run (x, t) ∈ set ↔ 0 ≤ t.val

structure PositiveBody where
  cell : OrientedBody B
  j : cell.X → M.X
  embedding : IsClosedEmbedding j
  pos : Orientation.PreservesOrientation cell.orientation M.orientation (j ∘ cell.manifold.inner.f)
  collar : ∀ x t, j (cell.manifold.collar.map (x, t)) = s.run (x, Band.pos t)
  avoid : ∀ x t, t.val < 0 → s.run (x, t) ∉ range j

variable {s}

namespace PositiveRegion
variable (p : s.PositiveRegion)

lemma on_wall (x) : s.wall x ∈ p.set := (p.side _ _).mpr le_rfl

def fence : OneSidedRegion B.X p.set where
  tube := s.run
  open_emb := s.embedding
  mem_iff := p.side
  isOpen_inside := p.opens

def cell : OrientedBody B where
  X := p.set
  manifold := OneSidedRegion.manifold p.fence M.atlas s.localDiffeo
  proper := by
    intro d
    exact p.closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr (by
      rw [← image_comp]
      exact s.properPos d)
  orientation := Orientation.pullOrientation (SmoothStructure.localDiffeoAt_inclusion p.fence.inside) M.orientation

def model : s.PositiveBody where
  cell := p.cell
  j := Subtype.val
  embedding := p.closed.isClosedEmbedding_subtypeVal
  pos := Orientation.positive_pullOrientation (SmoothStructure.localDiffeoAt_inclusion p.fence.inside) M.orientation
  collar := fun _ _ => rfl
  avoid x t h := by
    rw [Subtype.range_coe, p.side]
    exact not_le.mpr h

def reverse : s.reverse.PositiveRegion where
  set := (p.set \ range s.wall)ᶜ
  closed := p.opens.isClosed_compl
  opens := by
    rw [funext s.reverse_wall]
    convert p.closed.isOpen_compl using 1
    have : range s.wall ⊆ p.set := range_subset_iff.mpr p.on_wall
    grind
  side x t := by
    change s.run (x, Band.reflect t) ∉ p.set \ range s.wall ↔ _
    rw [Set.mem_sdiff, p.side]
    change ¬ (0 ≤ - t.val ∧ _) ↔ _
    constructor
    · intro h; by_contra! k
      have m : 0 < (Band.reflect t).val := neg_pos.mpr k
      apply h
      refine ⟨m.le, ?_⟩
      rintro ⟨y, e⟩
      exact m.ne (congrArg (fun a => a.2.val) (s.inj e))
    · rintro h ⟨k, c⟩
      apply c
      exact ⟨x, congrArg s.run (Prod.ext rfl (Subtype.ext (show (0 : ℝ) = - t.val by linarith)))⟩

end PositiveRegion

namespace PositiveBody
variable (r : s.PositiveBody)

abbrev collaredPiece : CollaredPiece n := ⟨_, r.cell⟩

def place : OrientedEmbedding r.collaredPiece.inside M where
  f := r.j ∘ r.cell.manifold.inner.f
  preservesOrientation := r.pos
  inj := r.embedding.injective.comp r.cell.manifold.inner.open_emb.injective

lemma boundary_eq_midsection (x) : r.j (r.cell.manifold.collar.boundary x) = s.wall x :=
  r.collar x 0

lemma place_range : range r.place.f = range r.j \ range s.wall := by
  ext x; constructor
  · rintro ⟨y, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro ⟨u, e⟩
    exact r.cell.manifold.inner_not_boundary y ⟨u, r.embedding.injective
        ((r.boundary_eq_midsection u).trans e)⟩
  rintro ⟨⟨y, rfl⟩, h⟩
  have : y ∈ range r.cell.manifold.inner.f := by
    rw [r.cell.manifold.mem_inner_iff]
    rintro ⟨u, rfl⟩
    exact h ⟨u, (r.boundary_eq_midsection u).symm⟩
  obtain ⟨z, rfl⟩ := this
  exact ⟨_, rfl⟩

def positiveRegion : s.PositiveRegion where
  set := range r.j
  closed := r.embedding.isClosed_range
  opens := r.place_range ▸ r.place.embedding.isOpen_range
  side x t := by
    constructor
    · exact fun h => le_of_not_gt fun ht => r.avoid x t ht h
    exact fun h => ⟨_, r.collar x ⟨t.val, h, t.prop.2⟩⟩

def left : s.reverse.PositiveBody := r.positiveRegion.reverse.model

lemma left_set : r.positiveRegion.reverse.set = (range r.place.f)ᶜ :=
  congrArg compl r.place_range.symm

lemma left_range : range r.left.j = (range r.place.f)ᶜ :=
  Subtype.range_coe.trans r.left_set

section
variable (l : s.reverse.PositiveBody) (h : range l.j = (range r.place.f)ᶜ)

include h

def slit : CollarGluing l.cell.manifold.collar r.cell.manifold.collar M.X where
  i := l.j
  j := r.j
  pushout := by
    constructor
    · exact l.embedding
    · exact r.embedding
    · intro x y
      constructor
      · intro e
        have k : r.j y ∈ range l.j := ⟨_, e⟩
        rw [h, r.place_range] at k
        obtain ⟨u, hu⟩ : r.j y ∈ range s.wall := by
          by_contra q
          exact k ⟨⟨_, rfl⟩, q⟩
        exact ⟨u, l.embedding.injective (((l.boundary_eq_midsection u).trans
                (s.reverse_wall u)).trans (hu.trans e.symm)),
          r.embedding.injective ((r.boundary_eq_midsection u).trans hu)⟩
      rintro ⟨u, rfl, rfl⟩
      exact ((l.boundary_eq_midsection u).trans (s.reverse_wall u)).trans
        (r.boundary_eq_midsection u).symm
    · intro x
      by_cases k : x ∈ range r.j
      · exact Or.inr k
      · left
        rw [h, r.place_range]
        exact fun q => k q.1

lemma running : (r.slit l h).tube = s.run := by
  funext ⟨x, t⟩
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [CollarGluing.tube_pos]; exact r.collar ..
  rw [CollarGluing.tube_neg]; exact l.collar ..

def joint : OrientedCut M l.cell r.cell where
  toCollarGluing := r.slit l h
  smoothCut := ⟨l.pos.regular, r.pos.regular, by rw [running]; exact s.localDiffeo⟩
  left := l.place
  right := r.place
  viaLeft := rfl
  viaRight := rfl

end

def split : OrientedCut M r.left.cell r.cell :=
  r.joint r.left r.left_range

end PositiveBody

namespace PositiveRegion
variable (p : s.PositiveRegion)

lemma joint : range p.reverse.model.j = (range p.model.place.f)ᶜ :=
  Subtype.range_coe.trans (congrArg compl Subtype.range_coe.symm)

def split : OrientedCut M p.reverse.cell p.cell :=
  p.model.joint p.reverse.model p.joint

lemma split_run : p.split.tube = s.run :=
  p.model.running _ p.joint

end PositiveRegion
end Bicollar

lemma proper_of_compact {A C : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace C] [T2Space C] {f : A × Half → C}
    (hf : Continuous f) : ClosedSubcollars f := by
  intro d
  apply IsCompact.isClosed
  apply IsCompact.image _ hf
  rw [show {q : A × Half | q.2.val ≤ d.val} =
      univ ×ˢ Icc (0 : Half) d from by
    ext q; exact ⟨fun h => ⟨trivial, q.2.2.1, h⟩, fun h => h.2.2⟩]
  apply isCompact_univ.prod
  apply IsEmbedding.subtypeVal.isCompact_iff.2
  rw [show Subtype.val '' Icc (0 : Half) d = Icc (0 : ℝ) d.val by
    ext y; exact ⟨fun ⟨x, h, e⟩ => e ▸ (show x.val ∈ _ from h),
      fun h => ⟨⟨y, h.1, lt_of_le_of_lt h.2 d.2.2⟩, h, rfl⟩⟩]
  exact isCompact_Icc

def Bicollar.ofCompact [CompactSpace B.X] (f : B.X × Band → M.X)
    (loc : (B.atlas.prod bandAtlas).LocalDiffeo M.atlas f) (inj : Injective f) : Bicollar B M where
  run := f
  localDiffeo := loc
  inj := inj
  properPos := proper_of_compact (loc.contMDiff.continuous.comp
    (continuous_id.prodMap (continuous_subtype_val.subtype_mk _)))
  properNeg := proper_of_compact (loc.contMDiff.continuous.comp
    (continuous_id.prodMap (continuous_subtype_val.neg.subtype_mk _)))

namespace OrientedCut
variable {L R : OrientedBody B} (s : OrientedCut M L R)

def reverse : OrientedCut M R L where
  toCollarGluing := s.swap
  smoothCut := s.smoothCut.flip
  left := s.right
  right := s.left
  viaLeft := s.viaRight
  viaRight := s.viaLeft

lemma left_range : range s.left.f = (range s.j)ᶜ := by
  rw [s.viaLeft]
  ext x; constructor
  · rintro ⟨y, rfl⟩ h
    exact L.manifold.inner_not_boundary y ((s.pushout.mem_right_iff _).mp h)
  intro h
  obtain ⟨y, rfl⟩ := (s.pushout.onto x).resolve_right h
  obtain ⟨z, rfl⟩ :=
    (L.manifold.mem_inner_iff y).mpr (fun hy => h ((s.pushout.mem_right_iff _).mpr hy))
  exact ⟨_, rfl⟩

lemma right_range : range s.right.f = (range s.i)ᶜ :=
  s.reverse.left_range

lemma run_i (x t) : s.tube (x, t) ∈ range s.i ↔ t.val ≤ 0 := by
  constructor
  · rintro ⟨y, e⟩
    obtain ⟨⟨x', t'⟩, rfl⟩ := (s.mem_tube_left y).mp ⟨_, e.symm⟩
    have k := s.isOpenEmbedding_tube.injective ((s.tube_neg x' t').trans e)
    cases k
    exact neg_nonpos.mpr t'.prop.1
  intro h
  let u : Half := ⟨_, neg_nonneg.mpr h, neg_lt.mp t.prop.1⟩
  rw [show t = Band.neg u from Subtype.ext (neg_neg _).symm, s.tube_neg]
  exact mem_range_self _

lemma run_j (x t) : s.tube (x, t) ∈ range s.j ↔ 0 ≤ t.val := by
  rw [← s.tube_swap_reflect]
  exact (s.reverse.run_i ..).trans neg_nonpos

lemma run_left (x t) : s.tube (x, t) ∈ range s.left.f ↔ t.val < 0 := by
  rw [s.left_range, mem_compl_iff, s.run_j, not_le]

lemma run_right (x t) : s.tube (x, t) ∈ range s.right.f ↔ 0 < t.val := by
  rw [s.right_range, mem_compl_iff, s.run_i, not_le]

def bicollar : Bicollar B M where
  run := s.tube
  localDiffeo := s.smoothCut.tube_local
  inj := s.isOpenEmbedding_tube.injective
  properPos := by
    rw [show s.tube ∘ Prod.map id Band.pos = s.j ∘ R.manifold.collar.map from
      funext fun _ => s.tube_pos ..]
    intro d
    rw [image_comp]
    exact s.pushout.closed_right.isClosedMap _ (R.proper d)
  properNeg := by
    rw [show s.tube ∘ Prod.map id Band.neg = s.i ∘ L.manifold.collar.map from
      funext fun _ => s.tube_neg ..]
    intro d
    rw [image_comp]
    exact s.pushout.closed_left.isClosedMap _ (L.proper d)

end OrientedCut

namespace OrientedEmbedding
variable {A B C : OrientedManifold n}

def factorIn (g : OrientedEmbedding B C) (f : OrientedEmbedding A C) (h : range f.f ⊆ range g.f) :
    OrientedEmbedding A B :=
  let k := fun x => (h (mem_range_self (f := f.f) x)).choose
  have e : g.f ∘ k = f.f := funext fun x => (h (mem_range_self (f := f.f) x)).choose_spec
  ⟨k, g.preservesOrientation.of_comp_left g.inj (e.symm ▸ f.preservesOrientation),
      Injective.of_comp (e.symm ▸ f.inj)⟩

lemma factorIn_f (g : OrientedEmbedding B C) (f : OrientedEmbedding A C) (h) (x) :
    g.f ((g.factorIn f h).f x) = f.f x :=
  (h (mem_range_self (f := f.f) x)).choose_spec

end OrientedEmbedding

/-! ## Restricting a `OrientedCut` to open subsets -/

namespace OrientedCut
variable {L R : OrientedBody B} (s : OrientedCut M L R)

structure Restriction {M' : OrientedManifold (n+1)} (j : OrientedEmbedding M' M)
    {A : OpenManifold n} (f : A.X → B.X) where
  L : OrientedBody A
  R : OrientedBody A
  split : OrientedCut M' L R
  localDiffeo : A.atlas.LocalDiffeo B.atlas f
  run : ∀ x t, j.f (split.tube (x, t)) = s.tube (f x, t)
  left : ∀ x, j.f x ∈ range s.i ↔ x ∈ range split.i
  right : ∀ x, j.f x ∈ range s.j ↔ x ∈ range split.j

def restrictionId : s.Restriction (.refl M) (A := B) id where
  L := L
  R := R
  split := s
  localDiffeo := B.atlas.id_local
  run := fun _ _ => rfl
  left := fun _ => Iff.rfl
  right := fun _ => Iff.rfl

variable {s} {M' : OrientedManifold (n+1)} {j : OrientedEmbedding M' M} {A : OpenManifold n}
  {f : A.X → B.X}

namespace Restriction
variable (z : s.Restriction j f)

def turn : s.reverse.Restriction j f where
  L := z.R
  R := z.L
  split := z.split.reverse
  localDiffeo := z.localDiffeo
  run x t := by change j.f (z.split.swap.tube _) = s.swap.tube _; rw [z.split.tube_swap,s.tube_swap,z.run]
  left := z.right
  right := z.left

lemma left_iff (x) : j.f x ∈ range s.left.f ↔ x ∈ range z.split.left.f := by
  rw [s.left_range, z.split.left_range]
  exact not_congr (z.right x)

def viaL : OrientedEmbedding (CollaredPiece.inside ⟨_, z.L⟩) (CollaredPiece.inside ⟨_, L⟩) :=
  s.left.factorIn (z.split.left.comp j) <| by
    rintro x ⟨y, rfl⟩
    exact (z.left_iff _).mpr (mem_range_self _)

def viaR :
    OrientedEmbedding (CollaredPiece.inside ⟨_, z.R⟩) (CollaredPiece.inside ⟨_, R⟩) := z.turn.viaL

lemma viaL_f x : s.left.f (z.viaL.f x) = j.f (z.split.left.f x) :=
  s.left.factorIn_f ..

lemma viaR_f x : s.right.f (z.viaR.f x) = j.f (z.split.right.f x) :=
  z.turn.viaL_f x

lemma viaL_iff x : x ∈ range z.viaL.f ↔ s.left.f x ∈ range j.f := by
  constructor
  · rintro ⟨y, rfl⟩; rw [viaL_f]; exact mem_range_self _
  rintro ⟨y, e⟩
  obtain ⟨y, rfl⟩ := (z.left_iff y).mp ⟨x, e.symm⟩
  exact ⟨y, s.left.inj ((z.viaL_f y).trans e)⟩

lemma viaR_iff x : x ∈ range z.viaR.f ↔ s.right.f x ∈ range j.f :=
  z.turn.viaL_iff x

end Restriction
variable (s)

lemma left_innerCollar x t :
    s.left.f (L.manifold.innerCollar (x, t)) = s.tube (x, Band.neg (toHalf t)) := by
  rw [viaLeft, s.tube_neg, comp_apply, L.manifold.map_innerCollar]
  rfl

lemma right_innerCollar x t :
    s.right.f (R.manifold.innerCollar (x, t)) = s.tube (x, Band.pos (toHalf t)) := by
  rw [viaRight, s.tube_pos, comp_apply, R.manifold.map_innerCollar]
  rfl

variable {s}
namespace Restriction
variable (z : s.Restriction j f)

lemma viaL_innerCollar x t :
    z.viaL.f (z.L.manifold.innerCollar (x, t)) = L.manifold.innerCollar (f x, t) := by
  apply s.left.inj
  rw [viaL_f, left_innerCollar, left_innerCollar, z.run]

def ledge :
    OrientedEmbedding (CollaredPiece.orientedBoundary ⟨_, z.L⟩) (CollaredPiece.orientedBoundary
        ⟨_, L⟩) where
  f := f
  preservesOrientation := by
    let t : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
    exact Orientation.positive_of fun x => Orientation.positiveAt_boundary _ _ (t := t)
      (z.localDiffeo x) (z.viaL.preservesOrientation.pointwise _) (Eventually.of_forall fun _ => z.viaL_innerCollar ..)
  inj x y e := by
    have h : (x, (0 : Band)) = (y, (0 : Band)) := by
      apply z.split.isOpenEmbedding_tube.injective
      apply j.inj
      rw [z.run, z.run, e]
    exact congrArg Prod.fst h

end Restriction

variable (s j f)

def restrict [CompactSpace A.X]
    (loc : A.atlas.LocalDiffeo B.atlas f) (inj : Injective f)
    (near : ∀ x t, s.tube (f x, t) ∈ range j.f)
    (all : ∀ y, s.tube (y, 0) ∈ range j.f → y ∈ range f) :
    s.Restriction j f := by
  let g := s.tube ∘ Prod.map f id
  let r := fun x : A.X × Band => (near x.1 x.2).choose
  have he : ∀ x, j.f (r x) = g x := fun x => (near x.1 x.2).choose_spec
  have pr : (A.atlas.prod bandAtlas).LocalDiffeo M'.atlas r := by
    intro x
    apply SmoothStructure.cancel_left (j.preservesOrientation.regular _) j.inj
    rw [show j.f ∘ r = g from funext he]
    exact ((loc.prod bandAtlas.id_local).comp s.smoothCut.tube_local) x
  have ir : Injective r := by
    apply Injective.of_comp (f := j.f)
    rw [show j.f ∘ r = g from funext he]
    exact s.isOpenEmbedding_tube.injective.comp (inj.prodMap injective_id)
  let k : Bicollar A M' := .ofCompact r pr ir
  have meet : j.f ⁻¹' range s.j \ range k.wall = j.f ⁻¹' (range s.i)ᶜ := by
    ext x; constructor
    · rintro ⟨⟨b, hb⟩, q⟩ ⟨a, ha⟩
      obtain ⟨y, rfl, rfl⟩ := (s.pushout.eq_iff _ _).mp (ha.trans hb.symm)
      have hy := (s.tube_zero y).trans ha
      obtain ⟨u, rfl⟩ := all y ⟨x, hy.symm⟩
      exact q ⟨u, j.inj ((he (u, 0)).trans hy)⟩
    · intro h
      refine ⟨(s.pushout.onto _).resolve_left h, ?_⟩
      rintro ⟨u, rfl⟩
      exact h ⟨_, ((he (u, 0)).trans (s.tube_zero (f u))).symm⟩
  let p : k.PositiveRegion := {
    set := j.f ⁻¹' range s.j
    closed := s.pushout.closed_right.isClosed_range.preimage j.embedding.continuous
    opens := by rw [meet]; exact s.pushout.closed_left.isClosed_range.isOpen_compl.preimage j.embedding.continuous
    side x t := by
      change j.f (r (x, t)) ∈ range s.j ↔ _
      rw [he]; exact s.run_j ..
  }
  exact {
    L := p.reverse.cell
    R := p.cell
    split := p.split
    localDiffeo := loc
    run x t := by rw [p.split_run]; exact he _
    right x := (show x ∈ p.set ↔ x ∈ range ((↑) : p.set → _) by rw [Subtype.range_coe])
    left x := by
      rw [show range p.split.i = p.reverse.set from Subtype.range_coe]
      change _ ↔ x ∉ j.f ⁻¹' range s.j \ range k.wall
      rw [meet]
      exact not_not.symm
  }

end OrientedCut

end

end OAI.Geometry.Manifold.Collars
