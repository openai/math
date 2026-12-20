module
public import OAI.NumberTheory.EllipticRank.Oscillator.Kiln.Foil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt HChannel

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
    {I J B C D P : Obj.{0}}

theorem joint_left (x : P ⟶ᵢ B) (y : P ⟶ᵢ C) : hFactors x (joint x y) := by
  standardize; exact fun _ _ e => (Prod.mk.inj e).1
theorem joint_right (x : P ⟶ᵢ B) (y : P ⟶ᵢ C) : hFactors y (joint x y) := by
  standardize; exact fun _ _ e => (Prod.mk.inj e).2

theorem factors_face (z : P ⟶ᵢ I ⟶ᵢ B) (s : IPred I) : hFactors (face z s) z := by
  standardize; exact fun _ _ e => funext fun _ => congrFun e _

theorem indep_assoc [f : HFinite P] [n : Nonempty P]
    {x : P ⟶ᵢ B} {y : P ⟶ᵢ C} {z : P ⟶ᵢ D}
    (h : hIndep x (joint y z)) (a : hIndep y z) : hIndep (joint x y) z := by
  have w := h.of (.refl _) (joint_left y z)
  standardize with f n h a w
  unfold Indep at *
  change (law (fun p => (x p,y p,z p))).map (fun r => ((r.1,r.2.1),r.2.2)) = _
  rw [h,a,w]; rfl

theorem same_splice (x : P ⟶ᵢ I ⟶ᵢ B) (y : P ⟶ᵢ J ⟶ᵢ B) :
    hSame (splice x y) (joint x y) := by

  standardize
  constructor <;> intro _ _ e
  · beta_reduce; rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  · exact Prod.ext (funext fun i => congrFun e (.inl i)) (funext fun j => congrFun e (.inr j))

theorem splice_face (x : P ⟶ᵢ I ⟶ᵢ B) (y : P ⟶ᵢ J ⟶ᵢ B)
    (f : I ⟶ᵢ ℝˢ) (g : J ⟶ᵢ ℝˢ) (j) :
    hSame (face (splice x y) (screen (spliceVal f g) j))
      (joint (face x (screen f j)) (face y (screen g j))) := by
  standardize; constructor <;> intro _ _ e
  · funext ⟨i,h⟩
    cases i with
    | inl k => exact congrFun (Prod.mk.inj e).1 ⟨k,h⟩
    | inr k => exact congrFun (Prod.mk.inj e).2 ⟨k,h⟩
  · exact Prod.ext (funext fun i => congrFun e ⟨.inl _,i.prop⟩)
      (funext fun i => congrFun e ⟨.inr _,i.prop⟩)

variable [fi : HFinite I] [fj : HFinite J] [HFinite B] [Nonempty B]

variable {x : Packet E ⟶ᵢ I ⟶ᵢ B} {y : Packet E ⟶ᵢ J ⟶ᵢ B}
    {f : I ⟶ᵢ ℝˢ} {g : J ⟶ᵢ ℝˢ}

theorem Ferric.splice (l : Ferric x) (r : Ferric y) (ind : hIndep x y) :
    Ferric (splice x y) where
  count := by
    have a : (hcard (zipIndex I J) : ℝˢ) = (hcard I : ℝˢ) + hcard J := by
      standardize with fi fj; simp
    trop [l.count,r.count]
  idx := by brief [l.idx,r.idx]
  alpha := l.alpha
  wire := by brief [l.idx,r.idx,l.alpha,l.wire,r.wire]
  uniform := splice_uniform l.uniform r.uniform ind

theorem Ferric.wide_face (l : Ferric x) (s : IPred I) : WideArrow (face x s) := by
  have : Broad s := by
    apply broad_info (by brief [l.idx])
    rw [info_array]
    have : info (fixed Prop) = hlog 2 := by standardize; simp
    trop [l.count,hlog_two]
  brief [l.idx,l.alpha,l.wide]

namespace Console

variable {c : Console E V}

variable {k l : Keys E}

theorem fuzzy_chain {X Y Z : V.Pt}
    (a : (X.d Y).val ≺ U^519) (b : (Y.d Z).val ≺ U^519) : (X.d Z).val ≺ U^519 := by
  rtrop [d_triangle X Y Z,d_nonneg X Z]

theorem fuzzy_add {X Y : V.Pt} (a : (X.d Y).val ≺ U^519) (W : V.Pt) :
    ((X+W).d (Y+W)).val ≺ U^519 := by
  rtrop [d_nonneg (X+W) (Y+W),d_add_right X Y W]

theorem fuzzy_near {X Y : V.Pt} (a : X.Near sampleS Y) :
    (X.d Y).val ≺ U^519 := by rtrop

variable [Oven V]

theorem Foil.joint (r : c.Foil x f k) (s : c.Foil y g l) (ind : hIndep x y) :
    c.Foil (splice x y) (spliceVal f g) (jointKeys k l) := by
  obtain ⟨_,m⟩ := (hSame_iff ..).mp (same_splice x y)
  refine ⟨r.ferric.splice s.ferric ind,
    ⟨r.tunes.1.joint s.tunes.1,(r.tunes.2.of ((joint_left x y).trans m)).joint
      (s.tunes.2.of ((joint_right x y).trans m))⟩, ?_⟩
  intro C z K a i t h j hj
  have u := r.tunes.1.ok j hj
  have v := s.tunes.1.ok j hj
  rw [jointKeys_val]
  refine fuzzy_chain (fuzzy_near (c.leaf_near (t.prod (u.prod v)) ((t.prod u).prod v)
    (by trop [(t.prod (u.prod v)).gentle]) (by trop) le_rfl (assoc ..).symm)) ?_

  have k' := i.of m (.refl _)
  have g' := (indep_assoc k'.symm ind).symm
  have h' : WideArrow (Leaf.joint z x) := by brief [r.ferric.wide]
  refine fuzzy_chain (s.cover h' g' (t.prod u) ((h.of (joint_left z x)).prod
    ((r.tunes.2 j hj).of (joint_right z x))) hj) ?_

  have xx := factors_face x (screen f j)
  have yy := factors_face y (screen g j)
  have wx := r.ferric.wide_face (screen f j)
  have wy := s.ferric.wide_face (screen g j)
  obtain ⟨_,_,p⟩ := c.beam_span (g'.of yy (.refl _)) wy h'
  rw [c.beam_same (splice_face ..),c.beam_joint (ind.of xx yy) wx wy,
    (p _ (c.warm_leaf t (h.of (joint_left z x)))).1.assoc
      (p _ ((c.beam_warm wx).mono (xx.trans (joint_right z x)))).1]
  exact fuzzy_add (r.cover a (k'.of (joint_left x y) (.refl _)) t h hj) _
