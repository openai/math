module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Incidence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.Slices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain

/-!
# Product with a spectator

Arithmetic tensor product and the incidence restrictions along it.
Ply fixes a shot (left and total blanks); Rim the spectator blank and
mode of combination.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4 SharedCat

variable {s : Setting} {X Z : Scene s} {Y : Ground s}
variable {q r : Motif}

abbrev Ground.stone (Y : Ground s) (r : Motif) : TCell :=
  ⟨s.word r,Y.cuts.map s.stroke,s.nominal⟩

/-- A spectator blank. The scene on that side could be empty. -/
structure Ware (Y : Ground s) (r : Motif) where
  fits : r.Fits Y.face
  dress : Dress s.C
  valid : dress.Valid
  support : dress.support = Y.face
  cell : dress.cell = Y.stone r

@[instance_reducible] def Blank.ware (A : Blank X q) : Ware X.toGround q :=
  ⟨A.fits,A.dress,A.valid,A.support,A.cell⟩

lemma Ware.exists (h : r.Fits Y.face) : Nonempty (Ware Y r) := by
  by_cases n : Y.face.Nonempty
  · exact ⟨((Y.scene n).pick r h).ware⟩
  have e := Finset.not_nonempty_iff_eq_empty.mp n
  cases r with
  | stripe =>
    refine ⟨⟨h,s.C.bare,s.C.bare_valid,?_,?_⟩⟩
    · simp [s.C.bare_support,e]
    · rw [s.C.bare_cell,Ground.stone,Y.planted.cuts_nil n]; rfl
  | lead => exact (n ⟨_,h⟩).elim

/-- Spectator to add to pattern q giving r. Left: coefficient
(if any) in q. Right: in spectator. -/
inductive Rim (Y : Ground s) : Motif → Motif → Type _
  | left {q : Motif} (B : Ware Y .stripe) : Rim Y q q
  | right {r : Motif} (B : Ware Y r) : Rim Y .stripe r

lemma Ware.over (B : Ware Y r) : B.dress.raw.over (s.ring Y.face) := by
  simpa only [B.support] using B.valid.over

namespace Rim

variable (B : Rim Y q r)

@[instance_reducible] def dress : Dress s.C :=
  match B with
  | .left b => b.dress
  | .right b => b.dress

abbrev raw := B.dress.raw

lemma over : B.raw.over (s.ring Y.face) := by
  cases B with
  | left b => exact b.over
  | right b => exact b.over

include B in
lemma fits (e : X.Joint Y Z) (A : Blank X q) :
    r.Fits Z.face := by
  cases B with
  | left => exact A.fits.mono e.left
  | right b => exact b.fits.mono e.right

@[instance_reducible] def weave (A C : Dress s.C) : Log.Knot A.raw B.raw C.raw :=
  match B with
  | .left b => A.peel b.dress C
  | .right b => (b.dress.peel A C).swapSides

end Rim

namespace Scene.Joint

lemma peel (e : X.Joint Y Z) (A : Blank X q) (B : Ware Y .stripe) (C : Blank Z q) :
    A.dress.Peel B.dress C.dress where
  x := A.valid
  y := B.valid
  z := C.valid
  disjoint := by simpa [A.support,B.support] using e.disjoint
  scalar := by rw [B.cell]; rfl
  cell := by
    rw [C.cell,A.cell,B.cell]
    refine TCell.ext rfl ?_ (LegTwist.boxplus_base ..).symm
    exact Multiset.coe_eq_coe.mpr ((e.cuts.map _).trans (by rw [List.map_append]))

lemma peel_right (e : X.Joint Y Z) (A : Blank X .stripe) (B : Ware Y r) (C : Blank Z r) :
    B.dress.Peel A.dress C.dress where
  x := B.valid
  y := A.valid
  z := C.valid
  disjoint := by simpa [A.support,B.support] using e.disjoint.symm
  scalar := by rw [A.cell]; rfl
  cell := by
    rw [C.cell,A.cell,B.cell]
    refine TCell.ext rfl ?_ (LegTwist.boxplus_base ..).symm
    apply Multiset.coe_eq_coe.mpr
    exact (e.cuts.map _).trans (by rw [List.map_append]; exact List.perm_append_comm)

lemma cross (e : X.Joint Y Z) :
    Log.Cross (s.ring X.face) (s.ring Y.face) (s.ring Z.face) := by
  simpa only [e.face,Setting.ring,Finset.coe_union] using
    X.block.cross Y.block (by simpa using e.disjoint)

lemma both (e : X.Joint Y Z) :
    s.ring X.face ≤ s.ring Z.face ∧ s.ring Y.face ≤ s.ring Z.face :=
  ⟨s.C.inBlock_mono e.left,s.C.inBlock_mono e.right⟩

lemma face_eq {X' Z' : Scene s} (e : X.Joint Y Z) (d : X'.Joint Y Z') (h : X.face = X'.face) :
    Z.face = Z'.face := by rw [e.face,d.face,h]

end Scene.Joint

/-- A shot at the spectator B. -/
structure Ply (B : Rim Y q r) where
  X : Scene s
  Z : Scene s
  joint : X.Joint Y Z
  A : Blank X q
  C : Blank Z r

namespace Ply

variable {B : Rim Y q r} (t u v : Ply B)

abbrev knot := B.weave t.A.dress t.C.dress

lemma tight : t.knot.Tight := by
  cases B with
  | left b => exact (t.joint.peel _ b _).tight
  | right b =>
    exact (t.joint.peel_right _ b _).tight.swapSides t.joint.cross.swap b.over t.A.over

lemma over : t.knot.Over (s.ring t.Z.face) := by
  have a : t.A.dress.support ⊆ t.Z.face := t.A.support.le.trans t.joint.left
  cases B with
  | left b =>
    exact (t.joint.peel ..).over_of a (b.support.le.trans t.joint.right) t.C.support.le
  | right b =>
    exact ((t.joint.peel_right ..).over_of (b.support.le.trans t.joint.right) a
      t.C.support.le).swapSides

abbrev ink := t.knot.ink
abbrev blot := t.knot.blot

lemma here : t.A.raw.over (s.ring t.Z.face) := fun i j => t.joint.both.1 (t.A.over i j)
lemma there : B.raw.over (s.ring t.Z.face) := fun i j => t.joint.both.2 (B.over i j)

lemma ink_over (j) : s.Over t.Z.face (t.ink j) :=
  t.over.ink t.here t.there j

lemma blot_over (j) : s.Over t.Z.face (t.blot j) :=
  t.over.blot t.here t.there j

lemma total : (∑ j, t.blot j ≫ t.ink j) = 𝟙 _ :=
  t.tight.sum_blot_ink t.joint.cross t.A.over B.over

def map (f : t.A.raw ⟶ u.A.raw) : t.C.raw ⟶ u.C.raw :=
  t.knot.map u.knot f (𝟙 _)

lemma map_over {f} (h : t.Z.face = u.Z.face) (hf : s.Over u.X.face f) :
    s.Over u.Z.face (t.map u f) :=
  (show t.knot.Over (s.ring u.Z.face) by rw [← h]; exact t.over).map u.over
    (hf.mono u.joint.left) u.there.id

lemma map_zero : t.map u 0 = 0 := by simp [map]

lemma map_add (f g) : t.map u (f + g) = t.map u f + t.map u g := by simp [map]

lemma map_sub (f g) : t.map u (f - g) = t.map u f - t.map u g := by
  rw [eq_sub_iff_add_eq,← map_add,sub_add_cancel]

lemma map_id : t.map t (𝟙 _) = 𝟙 _ := t.tight.map_id

lemma comp {f} (hf : s.Over u.X.face f) (g) :
    t.map u f ≫ u.map v g = t.map v (f ≫ g) := by
  rw [map,map,u.tight.map_comp _ _ u.joint.cross u.A.over hf B.over.id,Category.id_comp]
  rfl

@[reassoc]
lemma map_blot {f} (hf : s.Over t.X.face f) (j) :
    t.map u f ≫ u.blot j = t.blot j ≫ f :=
  u.tight.map_blot t.joint.cross t.A.over B.over _ hf _

lemma map_slices {f} (hf : s.Over t.X.face f) :
    t.map u f = ∑ j, t.blot j ≫ f ≫ u.ink j := by
  conv_lhs => rw [← Category.comp_id (t.map u f),← u.total,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => t.map_blot_assoc u hf j _

lemma res (e : t.X.Inc u.X) (ref : t.A.dress.cell.Refines u.A.dress.cell) :
    t.C.res u.C = t.map u (t.A.res u.A) := by
  cases B with
  | left b =>
    exact (t.joint.peel _ b _).res_left (u.joint.peel _ b _) ref
  | right b =>
    exact ((t.joint.peel_right _ b _).res_right (u.joint.peel_right _ b _) ref).trans
      (Log.Knot.swapSides_map _ _ u.joint.cross.swap b.over.id (e.over t.A u.A))

end Ply

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
