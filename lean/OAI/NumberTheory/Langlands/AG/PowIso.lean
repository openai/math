module

public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.QC.Line.PowIso

import OAI.NumberTheory.Langlands.AG.QC.LocalTest

/-! # Frame action and powering isomorphisms -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
    {A : CommAlgCat.{0} k} {x y : X A} {a : G.arr A}

namespace EQC

lemma act_hom_local (M N : EQC G) (f : M.val ⟶ N.val)
    (e : ∀ {B : CommAlgCat.{0} k} [IsLocalRing B] {x y : X B} {a} (h : G.Edge a x y) (m),
      f.app y (M.act h m) = N.act h (f.app x m))
    (h : G.Edge a x y) (m) : f.app y (M.act h m) = N.act h (f.app x m) := by
  refine QC.eq_of_map_local _ _ fun B _ φ => ?_
  rw [← f.naturality, M.map_act φ h (h.map φ) rfl rfl rfl,
    N.map_act φ h (h.map φ) rfl rfl rfl, e, f.naturality]

lemma act_sec_local (M : EQC G) (s : M.val.Sec)
    (e : ∀ {B : CommAlgCat.{0} k} [IsLocalRing B] {x y : X B} {a} (h : G.Edge a x y),
      M.act h (s.eval x) = s.eval y)
    (h : G.Edge a x y) : M.act h (s.eval x) = s.eval y := by
  refine QC.eq_of_map_local _ _ fun B _ φ => ?_
  rw [M.map_act φ h (h.map φ) rfl rfl rfl,s.naturality,s.naturality,e]

end EQC

namespace ELine

open QC.Line

def Moves (L : ELine G) (h : G.Edge a x y) (e : L.val.Frame x) (f : L.val.Frame y) : Prop :=
  L.sheaf.act h e.vec = f.vec

def shiftFrame (L : ELine G) (h : G.Edge a x y) (e : L.val.Frame x) : L.val.Frame y :=
  ⟨(L.sheaf.actEquiv h).symm.trans e.coeffL⟩

lemma moves_shiftFrame (L : ELine G) (h : G.Edge a x y) (e : L.val.Frame x) :
    L.Moves h e (L.shiftFrame h e) := rfl

variable {L K : ELine G} {h : G.Edge a x y} {e : L.val.Frame x} {f : L.val.Frame y}

lemma Moves.vec (m : L.Moves h e f) : L.sheaf.act h e.vec = f.vec := m

lemma Moves.coeff (m : L.Moves h e f) (v) : f.coeff (L.sheaf.act h v) = e.coeff v := by
  rw [← e.coeff_smul_vec v, map_smul, m.vec]
  erw [Frame.coeff_smul, Frame.coeff_smul, Frame.coeff_vec, Frame.coeff_vec]

lemma Moves.dual (m : L.Moves h e f) :
    L.dual.Moves h e.dual f.dual := by
  apply f.dual.coeff_injective
  rw [f.dual.coeff_vec, Frame.coeff_dual, ← m.vec]
  exact (EQC.happ_act L.bund (EQC.unit G) h _ _).trans e.dual.coeff_vec

lemma Moves.mul (m : L.Moves h e f) {e' f'} (m' : K.Moves h e' f') :
    (L.mul K).Moves h (e.mul e') (f.mul f') := by
  unfold Moves
  rw [Frame.vec_mul, Frame.vec_mul, ← m.vec, ← m'.vec]
  rfl

lemma Moves.pow (m : L.Moves h e f) (n : ℤ) :
    (L.pow n).Moves h (e.pow n) (f.pow n) := by
  induction n using QC.Line.powRec with
  | zero => rfl
  | one => exact m
  | neg => exact m.dual
  | succ n ih => have hm := ih.mul m; exact hm
  | pred n ih => have hm := ih.mul m.dual; exact hm

lemma Moves.square_iff {e' f'} {u : L.val.sheaf ⟶ K.val.sheaf}
    (m : L.Moves h e f) (hx : e.To (M := K.val) e' u) (hy : f.To (M := K.val) f' u) :
    K.Moves h e' f' ↔ ∀ v, u.app y (L.sheaf.act h v) = K.sheaf.act h (u.app x v) := by
  constructor
  · intro a v
    refine Frame.coeff_injective f' ?_
    rw [hy.coeff,a.coeff,hx.coeff,m.coeff]
  · intro b
    unfold Moves
    rw [← hx.vec, ← b, m.vec, hy.vec]

def powIso (L K : ELine G) (u : L.sheaf ≅ K.sheaf) (n : ℤ) :
    (L.pow n).sheaf ≅ (K.pow n).sheaf :=
  EQC.mkIso (L.val.powIso K.val ((EQC.forget G).mapIso u) n) (by
    intro A x y a h v
    refine EQC.act_hom_local _ _ _ ?_ h v
    intro B _ x y a h
    obtain ⟨e⟩ := Frame.nonempty L.val x
    have m := L.moves_shiftFrame h e
    have tx := Frame.To.transport (M := K.val) e ((EQC.forget G).mapIso u)
    have ty := Frame.To.transport (M := K.val) (L.shiftFrame h e) ((EQC.forget G).mapIso u)
    have w := (Moves.square_iff (K := K) m tx ty).mpr (u.hom.app_act h)
    exact (Moves.square_iff (K := K.pow n) (m.pow n) (tx.pow n) (ty.pow n)).mp (w.pow n))

end ELine
end OAI.NumberTheory.Langlands.AG
