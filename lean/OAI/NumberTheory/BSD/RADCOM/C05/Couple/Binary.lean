module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Factors
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Tests
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Freeze
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Rich
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Join

/-!
# Binary splitting

Two consequences of rectangle splitting with padding:
* the `SplitTheory` service;
* the binary multiplication needed to collapse empty sections.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Couple
open scoped Classical

variable {k : Kinds} {L R : Slot k} {s t : Shape k}
  {T : Tower} {C : Sheet} {W X Y : Grid T C} {m : ℝ}
  {μ : Face → Face → HMat ℕ → HMat ℕ → C.Arr}
  {A B H : HMat ℕ} {P Q : Face}

namespace Grid

variable [Ambient C] [T.Laws] [HMat.RegionTheory] [SectionsTheory]

namespace Runs

local notation "Z" => Grid.sections (W.after L) R.shape
local notation "V" => W.sections (Slot.shape (L+R))

variable (g : W.Runs (L+R)) (z : L.pair = 0)
include g z

theorem iso_after :
    ∃ f, (f :ₒ (V).X ∅ (L+R).width ⟶ (Z).X ∅ R.width) ∧ f.Iso ∧
      ∀ ⦃Q⦄, R.shape.Point Q →
        (Z).res ∅ Q R.width ⊚ f = (V).res ∅ (L.anchor ∪ Q) (L+R).width := by
  obtain ⟨f,on,e⟩ := g.bar.to_freeze g.ind.left.point L.valid_width (L+R).shape.face_empty
    R.shape.face_empty (Face.refines_empty _) R.valid_width
  refine ⟨_,on,?_, fun Q q => e q.node (Face.refines_empty _)⟩
  have h := g.eval_mono g.ind
  rw [evalAt, Slot.anchor_add, Slot.width_add, ← e g.ind.right.node (Face.refines_empty _)] at h
  apply h.of_comp.iso_of_le
  rw [on.src,on.tgt]
  have le := g.split_lower
  rw [response, g.flip.after.dens_full z, add_comm, add_sub_cancel_right,
    response, dens, dens, massAt_after, div_le_div_iff_of_pos_right g.pos] at le
  exact le

end Runs

namespace Factors

local notation "U" => X.sections L.shape
local notation "V" => W.sections (Slot.shape (L+R))

variable (g : W.Factors X Y L R μ)
include g

/-! Restriction to a moving left point. -/

theorem anchor_mul [VolumeTheory] :
    ∃ f, (f :ₒ (U).X ∅ L.width * Y.X ∅ R.width ⟶ (V).X ∅ (L+R).width) ∧ f.Iso ∧
      ∀ ⦃P⦄, L.shape.Point P →
        (V).res ∅ (P ∪ R.anchor) (L+R).width ⊚ f =
          μ P R.anchor L.width R.width ⊚ (U).res ∅ P L.width * Y.res ∅ R.anchor R.width := by
  obtain ⟨r,on,iso,e⟩ := g.total.flip.iso_after g.pair
  rw [add_comm R L] at on e
  have i := g.total.ind.right
  have y := g.laws.eval_on i.point.face R.valid_width
  have id (M : C.Ob) : M.id :ₒ M ⟶ M := ⟨rfl,rfl⟩
  have a := (id ((U).X ∅ L.width)).mul y
  have h := (g.right i.point R.valid_width).sections_tensorRight g.first.toIsGrid
    g.total.flip.after.toIsGrid
  have b := h.on L.shape.face_empty L.valid_width
  have ri : r.inv :ₒ ((W.after R).sections L.shape).X ∅ L.width ⟶ (V).X ∅ (L+R).width :=
    ⟨by rw [Arr.src_inv, on.tgt], by rw [Arr.tgt_inv, on.src]⟩
  refine ⟨_, ri.comp (b.comp a), ?_, fun P p => ?_⟩
  · exact iso.inv.comp ((h.iso L.shape.face_empty L.valid_width).comp
      ((Ob.iso_id _).mul (g.second.choose_spec.res_iso i.critical R.valid_width))
      (a.tgt.trans b.src.symm))
      ((b.comp a).tgt.trans ri.src.symm)
  · have m := h.res L.shape.face_empty p.face (Face.refines_empty _) L.valid_width
    rw [liftSections_node _ _ _ p.node,tensorRight_res] at m
    have x := g.first.point_on p L.valid_width
    rw [Finset.union_comm, ← e p, Arr.comp_assoc, ← Arr.comp_assoc r, iso.comp_inv,
      Arr.id_comp ((b.comp a).tgt.trans on.tgt.symm),
      ← Arr.comp_assoc, after, ← m, Arr.comp_assoc,
      ← Arr.comp_mul_comp x.src.symm y.tgt, Arr.comp_id x.src, Arr.id_comp y.tgt]

/-- With left point fixed, canonical evaluation of a pair in
sections of the right slot. -/
theorem eval_right (p : L.shape.Point P) :
    ∃ k', (k' :ₒ (U).X ∅ L.width * Y.X ∅ R.width ⟶
        ((W.freeze P L.width).sections R.shape).X ∅ R.width) ∧
      ∀ ⦃Q⦄, R.shape.Point Q →
        ((W.freeze P L.width).sections R.shape).res ∅ Q R.width ⊚ k' =
          μ P Q L.width R.width ⊚ (U).res ∅ P L.width * Y.res ∅ Q R.width := by
  have h := (g.left p L.valid_width).liftSections
    (g.laws.tensorLeft (R.shape.all_closed false) _) (g.total.bar.grid_freeze p L.valid_width)
  have x := g.first.point_on p L.valid_width
  have id (M : C.Ob) : M.id :ₒ M ⟶ M := ⟨rfl,rfl⟩
  refine ⟨_, (h.on R.shape.face_empty R.valid_width).comp (x.mul (id _)), fun Q q => ?_⟩
  have y := g.laws.eval_on q.face R.valid_width
  rw [← Arr.comp_assoc, ← h.res R.shape.face_empty q.face (Face.refines_empty _) R.valid_width,
    liftSections_node _ _ _ q.node, tensorLeft_res, Arr.comp_assoc,
    ← Arr.comp_mul_comp x.tgt y.src.symm, Arr.id_comp x.tgt, Arr.comp_id y.src]

variable [VolumeTheory]

theorem ref_acts :
    ∃ f, W.Acts X Y L.shape R.shape μ L.width R.width f := by
  obtain ⟨f,on,iso,e⟩ := g.anchor_mul
  refine ⟨f,on,iso,?_⟩
  intro P Q p q
  obtain ⟨k',kn,ky⟩ := g.eval_right p
  obtain ⟨r,rn,ry⟩ := g.total.bar.to_freeze p L.valid_width
    (L+R).shape.face_empty R.shape.face_empty (Face.refines_empty _) R.valid_width
  rw [← Slot.width_add] at ry
  have m := g.total.bar.grid_freeze p L.valid_width
  have i := g.total.ind.right
  have atR := m.point_on i.point R.valid_width
  have kr : r ⊚ f = k' := by
    have mono := m.eval_mono i
    rw [evalAt] at mono
    apply mono.cancel ((rn.comp on).tgt.trans atR.src.symm) (kn.tgt.trans atR.src.symm)
    rw [← Arr.comp_assoc, ry i.node (Face.refines_empty _), ky i.point, e p]
  rw [← ky q, ← kr, ← Arr.comp_assoc, ry q.node (Face.refines_empty _)]
  rfl

theorem acts (a : L.shape.Valid false A) (b : R.shape.Valid false B) :
    ∃ f, W.Acts X Y L.shape R.shape μ A B f :=
  g.lift_reference a b (fun _ _ h => h.ref_acts)

end Factors

/-! ## The response properties -/

private theorem responses (W : Grid T C) (k : Kinds) :
    Response (fun L : Slot k => W.Runs L) (fun L R => W.response L R) where
  independent g := g.ind
  change g := g.change
  bounds {L R} g := by
    have z := g.flip.after
    refine ⟨response_nonneg .., (div_le_one z.pos).mpr ?_⟩
    simpa only [Slot.width,L.shape.cap_empty_self,mul_one] using
      z.vol_le L.shape.face_empty L.valid_width
  full g := g.flip.after.dens_full
  spectator g := g.bar.spectator
  mono g := g.flip.after.dens_mono g.ind.left
  deficit g := g.flip.after.deficit_dens g.ind.left
  cofinal g := g.flip.after.exists_dens
  split_upper {L M R} g := by
    rw [response, response, add_comm M R, ← after_after]
    have z := g.flip.after.flip.bar.dens_after
    rwa [add_comm M L] at z
  split_lower {L M R} g := by
    rw [add_comm M R, add_comm L R, ← response_after, ← response_after]
    exact g.flip.after.split_lower

end Grid

namespace PadGrid
open Grid
variable {M N : PadGrid T C} {a b p : Finset ℕ}

variable [Ambient C] [T.Laws] [HMat.RegionTheory] [SectionsTheory]

theorem Sound.after (g : M.Sound p N (L+R)) : (M.after L).Sound p N R where
  trail := g.trail
  ind := g.ind.right
  apart := g.apart.smaller_left (Shape.fits_add_right ..)
  toSplit := g.toSplit.freeze g.ind.apart g.apart g.ind.left.point
    (L.valid_width.mono (Shape.fits_add_left ..))
  good {a} ha := by
    have z := g.level ha
    have m := g.mass_level ha
    rw [add_assoc] at z m
    rw [ground_after, massAt_after, ← m, ← massAt_after]
    simpa [grid_after] using z.after.toGood

/-! Density agreement under padding. -/

private theorem Sound.padding [VolumeTheory] (g : M.Sound p N L) (ha : a ⊆ p) :
    (M.grid a).response L (Slot.bare (k.coord a)) = M.ground.dens L := by
  let R := Slot.bare (k.coord a)
  have z : (M.grid a).Sound (L+R) := g.level ha
  have t : R.shape = k.coord a := Slot.shape_bare _
  have i := g.right (Finset.empty_subset p) ha (Finset.disjoint_empty_left a)
    (t ▸ z.ind.right.point) (t ▸ R.valid_width)
  rw [Kinds.coord_empty, add_zero, Finset.empty_union] at i
  have y : ((N.grid a).X R.anchor R.width).rk = 1 :=
    (show (N.grid a).IsGrid R.shape false 1 from t.symm ▸ g.trail.isGrid ha).massAt z.ind.right
  have w := g.ground.toIsGrid
  rw [response, dens, massAt_after, add_comm, g.mass_level ha, Grid.after,
    ← i.vol_eq (w.tensorRight _) z.flip.after.toIsGrid L.shape.face_empty L.valid_width,
    w.vol_tensorRight _ L.shape.face_empty L.valid_width, y, mul_one, dens]

/-! Split one padding level. -/

omit [T.Laws] [SectionsTheory] in
theorem Runs.joined (g : M.Runs p N L)
    (ha : a ⊆ p) (hb : b ⊆ p) (d : Disjoint a b) :
    (M.grid (a ∪ b)).Runs (L + Slot.bare (k.coord a) + Slot.bare (k.coord b)) := by
  have i := g.ind_level ha
  have ap := g.apart.padding ha hb d
  apply Grid.Good.runs (m := M.ground.massAt L) _ (Slot.independent_add_bare i
    (by simpa using ap)) g.pos
  simpa [k.coord_union d, ← add_assoc] using g.good (Finset.union_subset ha hb)

omit [T.Laws] [SectionsTheory] in
theorem Runs.factors (g : M.Runs p N L)
    (ha : a ⊆ p) (hb : b ⊆ p) (d : Disjoint a b)
    (y : (N.grid b).IsAllGrid (k.coord b) false 1) :
    (M.grid (a ∪ b)).Factors (M.grid a) (N.grid b)
      (L + Slot.bare (k.coord a)) (Slot.bare (k.coord b)) (M.mul a b) where
  total := g.joined ha hb d
  first := g.level ha
  second := ⟨_, by rwa [Slot.shape_bare]⟩
  pair := Slot.pair_bare _
  left := by simp only [Slot.shape_add, Slot.shape_bare]; exact g.left ha hb d
  right := by simp only [Slot.shape_add, Slot.shape_bare]; exact g.right ha hb d

end PadGrid

namespace Couple
open Grid

theorem split_service [HMat.RegionTheory] [SectionsTheory] [VolumeTheory] : SplitTheory where
  response := responses
  grid_after := Sound.after
  pad_after := PadGrid.Sound.after
  padding g _ := g.padding
  vol_zero g _ a z := g.vol_eq_zero (Shape.face_empty _) a z

end Couple
end OAI.NumberTheory.BSD.RADCOM.C05
