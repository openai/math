module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixRebase

/-!
# Tracking operators from sections to scalar units

Variant of `wideIso` oriented to a common global twist.
Passage along a comparison is computed by the scalar operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2
open SharedCat Log

universe coeff
variable {A I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {P S : Type*} {R R' : Type coeff} [Ring R] [Ring R']
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
  [AtlasOf P] [SeamSite S]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable {L' : Plot R'} {M' : Support A R'}
variable {B : AxBlock A I} {C : AxBlock A J} {D : AxBlock A K}
  {x x' : Twist I P S} {y : Twist J P S} {d e f : Twist A P S}

structure Located (r : P) (B : AxBlock A I) (x : Twist I P S) (d : Twist A P S) : Prop where
  wide : x.Wide
  eq : x.inflate r B.k = d

omit [LinearOrder I] [IsOrderedAddMonoid P] [Apart P] [ControlsMass P] [ControlsMass S]
  [ControlsFlip S] [AtlasOf P] [SeamSite S] in
theorem Located.on (p : Located r B x d) (hr : 0 ≤ mass r) :
    (WideLayout A S hr).On B.s d :=
  p.eq ▸ p.wide.on B hr

namespace ScalarCore

variable (W : ScalarCore (WideLayout A S hr) L M) [W.Framed]

def atIso (p : Located r B x d) :
    (Γ (W.mat B)).obj x ≅ (reps _).obj (W.here (p.on hr)) := by
  rcases p with ⟨wx,rfl⟩
  exact W.wideIso B wx

omit [LinearOrder I] in
theorem atMono (p : Located r B x d) (q : Located r B x' e)
    (h : x ≤ x') (le : d ≤ e) :
    (Γ (W.mat B)).map (homOfLE h) ≫ (W.atIso q).hom =
      (W.atIso p).hom ≫ (reps _).map (W.hereMap (p.on hr) (q.on hr) le) := by
  rcases p with ⟨wx,rfl⟩
  rcases q with ⟨wx',rfl⟩
  exact W.wideIso_naturality B wx wx' h

omit [LinearOrder I] in
theorem atMove (p : Located r B x d) (q : Located r B x e) (le : d ≤ e) :
    (W.atIso q).hom =
      (W.atIso p).hom ≫ (reps _).map (W.hereMap (p.on hr) (q.on hr) le) := by
  simpa using W.atMono p q le_rfl le

section Grow

variable (a : I ↪ J) (h : B.Sub a C)
  (p : Located r B x d) (q : Located r C (x.inflate r a) d)

local notation "F" => RawOver.enlarge (M.mono h.subset)

theorem atGrow :
    ((W.grow a h).app x).hom ≫ (W.atIso q).hom =
      (Obj.change F).map (W.atIso p).hom := by
  rcases q with ⟨w,rfl⟩
  rw [W.atMove ⟨p.wide,rfl⟩ p p.eq.le, Functor.map_comp]
  exact (W.growMove a h).txn_iso p.wide

/-- Window enlargement at a passive twist preserves the literal matrix. -/
theorem emit_grow
    (u : End ((Γ (W.mat B)).obj x)) (v : End ((Γ (W.mat C)).obj (x.inflate r a)))
    (hab : (Obj.change F).map u.coeHom ≫ ((W.grow a h).app x).hom =
      ((W.grow a h).app x).hom ≫ v.coeHom) :
    (emit (W.atIso p) u).coeHom.raw = (emit (W.atIso q) v).coeHom.raw := by
  have t := emit_change (W.atIso p) (W.atIso q) F _ (𝟙 _) (by
    erw [(reps _).map_id]
    exact (W.atGrow a h p q).trans (Category.comp_id _).symm) u v hab
  erw [Category.comp_id, Category.id_comp] at t
  exact congrArg (fun z => z.raw) t

end Grow
end ScalarCore

namespace Scalar

variable (W : Scalar (WideLayout A S hr) L M) [W.Framed]
section Stack
variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)
local notation "ν" => M.kron (h.fork k hd)
local notation "z" => Twist.joinMap r a b x y

theorem emit_stack
    (p : Located r B x d) (q : Located r C y e)
    (s : Located r D z f) (le : d.boxplus r e ≤ f)
    (u : End ((Γ (W.mat B)).obj x)) (v : End ((Γ (W.mat C)).obj y))
    (w : End ((Γ (W.mat D)).obj z))
    (eq : (ν).biAdd.day.map u.coeHom v.coeHom ≫ ((W.stack a b h k hd).app x y).hom =
      ((W.stack a b h k hd).app x y).hom ≫ w.coeHom) :
    let t := W.hereMul (h.fork k hd) (p.on hr) (q.on hr) (s.on hr) le
    (ν).map (emit (W.atIso p) u).coeHom (emit (W.atIso q) v).coeHom ≫ t =
      t ≫ (emit (W.atIso s) w).coeHom := by
  intro t
  exact emit_day _ _ _ (ν).biAdd _ t (by
    unfold t
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    rcases s with ⟨_,rfl⟩
    exact (W.combine a b h k hd).stack_iso p q) u v w eq

end Stack

variable {W} {V : Scalar (WideLayout A S hr) L' M'} [V.Framed]

theorem Rebase.emit_sent
    (g : W.Rebase V) (p : Located r B x d)
    (u : End ((Γ (W.mat B)).obj x)) (v : End ((Γ (V.mat B)).obj x))
    (hab : (Obj.change (g.over B.s)).map u.coeHom ≫ ((g.txn B).app x).hom =
      ((g.txn B).app x).hom ≫ v.coeHom) :
    Raw.Sent g.F.f (emit (W.atIso p) u).coeHom.raw (emit (V.atIso p) v).coeHom.raw := by
  rcases g with ⟨F,h,rfl⟩
  let g : W.Rebase (W.baseChange F h) := ⟨F,h,rfl⟩
  have t := emit_change (W.atIso p) ((W.baseChange F h).atIso p) (g.over B.s)
    _ (𝟙 _) (by
      rcases p with ⟨p,rfl⟩
      exact (g.move B).txn_iso p) u v hab
  erw [Category.comp_id, Category.id_comp] at t
  erw [← t]
  exact Raw.Sent.graph _ _

end Scalar
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
