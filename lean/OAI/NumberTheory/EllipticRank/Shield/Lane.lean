module

public import OAI.NumberTheory.EllipticRank.Shield.API
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Density

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

structure Thin {plain : Bool} (z : Plates plain) : Prop where
  mod : z.G.Mod (hlog (hcard z.L))
  test : Testable z.L

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev Y (s : Slot) (m : Mode) := z.Y s t.p m
abbrev vv (s : Slot) (m : Mode) (A : z.mat) : (t.Y s m).End := z.verY s t.p m m A

abbrev lane (s : Slot) (m : Mode) (A : zMat z.L) : (t.Y s m).End :=
  t.vv s m (z.front A)

abbrev proj (s : Slot) (m : Mode) (c : Swatch z.L) := t.lane s m (zMask c)

@[legal] lemma legal_y : Legal t.Y := by unfold Y; legal
@[legal] lemma legal_vv : Legal t.vv := by unfold vv; legal
@[legal] lemma legal_lane : Legal t.lane := by unfold lane; legal
@[legal] lemma legal_proj : Legal t.proj := by unfold proj; legal

section
variable (z)
open Classical

omit [HIdx z.L] in
lemma front_zero : z.front 0 = 0 := by
  standardize; simp

omit [HIdx z.L] in
lemma front_add (A B : zMat z.L) : z.front (A+B) = z.front A + z.front B := by
  standardize; ext; simp

lemma front_one : z.front 1 = 1 := by
  standardize; ext; simp [Matrix.one_apply]

lemma front_mul (A B : zMat z.L) : z.front (A*B) = z.front A * z.front B := by
  standardize; ext; simp [Matrix.mul_apply]; congr!

end

variable [Pages z] {s : Slot} {m : Mode} (hs : z.Live s) (hm : z.Valid m)

lemma flies (s : Slot) (m : Mode) (A : zMat z.L) :
    z.FliesV s t.p m m (z.front A) := (z.ok_fromInt _).flies ..

include hs hm

lemma lane_zero : t.lane s m 0 = 0 := by
  rw [lane, vv, front_zero, z.verY_zero hs t.has hm hm]

lemma lane_add (A B : zMat z.L) :
    t.lane s m (A+B) = t.lane s m A + t.lane s m B := by
  rw [lane, front_add]
  exact z.verY_add hs t.has hm hm (t.flies ..) (t.flies ..)

lemma lane_one : t.lane s m 1 = 1 := by
  rw [lane, front_one]
  exact z.verY_one hs t.has hm

lemma lane_mul (A B : zMat z.L) :
    t.lane s m (A*B) = (t.lane s m A).comp (t.lane s m B) := by
  rw [lane, front_mul]
  exact z.verY_mul hs t.has hm hm hm (t.flies ..) (t.flies ..)

open Classical

def board (hs : z.Live s) (hm : z.Valid m) : Board z.L (t.Y s m) where
  seat := t.lane s m
  mount A B := ⟨t.lane s m (if A * B = 1 ∧ B * A = 1 then A else 1), by
    split
    · rename_i h
      exact Hom.bijective_of_inverse (t.lane s m B)
        (fun x => by rw [← Hom.comp_apply, ← t.lane_mul hs hm, h.2, t.lane_one hs hm]; simp)
        (fun x => by rw [← Hom.comp_apply, ← t.lane_mul hs hm, h.1, t.lane_one hs hm]; simp)
    · rw [t.lane_one hs hm]
      exact (1 : (t.Y s m).Aut).bijective⟩
  seat_legal := by legal
  mount_legal := by legal

lemma covers : (t.board hs hm).Covers fun _ => True where
  cheap _ := trivial
  add _ _ := t.lane_add hs hm ..
  mul _ _ := t.lane_mul hs hm ..
  one := t.lane_one hs hm
  mount _ _ h k := by simp only [board, ite_eq_left (And.intro h k)]

lemma proj_idem (c) : (t.proj s m c).comp (t.proj s m c) = t.proj s m c :=
  (t.covers hs hm).mask_idem c

lemma proj_rank (hz : Thin z) (c) :
    (t.proj s m c).rank = (t.Y s m).dim * z.G.res (density c) :=
  have := hz.test
  (t.covers hs hm).rank_mask hz.mod c

lemma proj_rank_comp (hz : Thin z) (f : (t.Y s m).End)
    (cross : ∀ A, (t.lane s m A).comp f = f.comp (t.lane s m A)) (c) :
    ((t.proj s m c).comp f).rank = f.rank * z.G.res (density c) := by
  have := hz.test
  rw [Hom.rank, (t.covers hs hm).pack_sub hz.mod
    (U := fun d => ((t.proj s m d).comp f).range) (by legal) _ c, ← density_rexpect_mul]
  · apply congrArg
    funext i
    rw [← Hom.rank]
    obtain e|e : c i = std true ∨ c i = std false := by standardize; simp
    · rw [ite_eq_left e, e, show t.proj s m _ = Hom.id _ from (t.covers hs hm).mask_true, Hom.id_comp]
    · rw [e,ite_eq_right (by standardize; decide),
        show t.proj s m _ = 0 from (t.covers hs hm).mask_false, show (0 : (t.Y s m).End).comp f = 0 by ext; simp, end_rank_zero]
  · intro A c d _ fits
    have slide : (t.lane s m A).comp (t.proj s m c) = (t.proj s m d).comp (t.lane s m A) :=
      (t.covers hs hm).slide_mask trivial fits
    change (t.lane s m A).image _ ≤ _
    rw [Hom.range, ← Hom.image_comp, ← Hom.comp_assoc, slide, Hom.comp_assoc, cross,
      ← Hom.comp_assoc, Hom.image_comp]
    exact Hom.image_le_range ..
