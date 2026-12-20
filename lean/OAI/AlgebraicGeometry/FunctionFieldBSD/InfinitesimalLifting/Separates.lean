module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Slice

/-! # Polarization sensitivity to p-torsion. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {k : Type} [Field k] {A D : AGp (Sp k)}
  {p : ℕ} {X : Scheme.{0}} {s : X ⟶ Sp k}

def delta (x y : Sec A s) : A.alg.X.Pic →+ X.Pic :=
  (x + y).hom.picMap - x.hom.picMap

def Separates (p : ℕ) (A : AGp (Sp k)) (L : A.alg.X.Pic) : Prop :=
  ∀ ⦃T : Scheme⦄ ⦃t : T ⟶ Sp k⦄ (z : Sec A t), p • z = 0 →
    (∀ {X : Scheme} {s : X ⟶ Sp k} (f : X ⟶ T) (e : f ≫ t = s) (x y : Sec A s),
     delta x (Sec.pull f e z) L = delta y (Sec.pull f e z) L) → z = 0

namespace Separates

lemma delta_map (b : D ⟶ A) (L : A.alg.X.Pic) (x y : Sec D s) :
    delta x y (b.alg.hom.picMap L) = delta (Sec.map b x) (Sec.map b y) L := by
  simp only [delta, AddMonoidHom.sub_apply, Scheme.Hom.picMap_picMap, ← map_add, Sec.map_hom]


lemma iso {L : A.alg.X.Pic} (h : Separates p A L) (i : D ≅ A) :
    Separates p D (i.hom.alg.hom.picMap L) := by
  intro T t z hz he
  suffices e : Sec.map i.hom z = 0 by
    rw [← Sec.map_id z, ← i.hom_inv_id, Sec.map_comp, e, map_zero]
  apply h _ (by rw [← map_nsmul,hz,map_zero])
  intro X s f e x y
  have := he f e (Sec.map i.inv x) (Sec.map i.inv y)
  simpa only [delta_map, ← Sec.map_comp, i.inv_hom_id, Sec.map_id, ← Sec.pull_map] using this

lemma of_cart {S : Scheme} {u : Sp k ⟶ S} {G : AGp S} {L : G.alg.X.Pic}
    (a : Cart u A G) (d : Cart u D G)
    (h : Separates p A (a.alg.hom.picMap L)) :
    Separates p D (d.alg.hom.picMap L) := by
  have := h.iso (d.iso a)
  rw [Scheme.Hom.picMap_picMap,d.comm_iso a] at this
  simpa using this

variable [DualTheory]

private lemma faithful {P : Bi A D} (h : IsDual A D P) : P.Faithful := by
  intro T u y z e
  let a := A.cart u
  let d := D.cart u
  let w := Category.id_comp u
  obtain ⟨y,rfl⟩ := (Sec.cart d w).surjective y
  obtain ⟨z,rfl⟩ := (Sec.cart d w).surjective z
  exact congrArg _ (h.base_row_injective a d
    ((Bi.sameRow_row ..).mp ((Bi.sameRow_base ..).mpr e)))

lemma dual {P : Bi A D} (h : IsDual A D P) : Separates p (A.prod D) P := by
  intro T t z _ e
  have eval (X : Scheme) (s : X ⟶ Sp k) (a : Sec (A.prod D) s) :
      a.hom.picMap P = P.eval (Sec.map (fst A D) a) (Sec.map (snd A D) a) := by
    rw [Bi.eval, Sec.tup_fst_snd]
  have rel (X : Scheme) (s : X ⟶ Sp k) (f : X ⟶ T) (w : f ≫ t = s)
      (x : Sec A s) (y : Sec D s) :
      P.eval x (Sec.pull f w (Sec.map (snd A D) z)) +
        P.eval (Sec.pull f w (Sec.map (fst A D) z)) y = 0 := by
    have g := e f w (Sec.tup x y) 0
    simp only [delta, AddMonoidHom.sub_apply, zero_add, eval, map_add, map_zero,
      Sec.map_fst_tup, Sec.map_snd_tup, h.bi.zero_left, ← Sec.pull_map,
      h.bi.add_left, h.bi.add_right] at g
    linear_combination (norm := abel) g
  apply Sec.prod_ext
  · apply faithful h.swap
    intro X s f w y
    simpa only [Bi.eval_swap,map_zero,h.bi.zero_left,zero_add] using rel _ _ f w 0 y
  · apply faithful h
    intro X s f w x
    simpa only [map_zero,h.bi.zero_right,add_zero] using rel _ _ f w x 0

lemma twist {L : A.alg.X.Pic} (h : Separates p A L) (av : A.AbVar)
    (H : A.alg.X.Pic) : Separates p A (L + p • H) := by
  obtain ⟨B,P,d⟩ := DualTheory.exists_dual av
  obtain ⟨g,hg⟩ := d.polar H
  intro T t z hz e
  apply h z hz
  intro X s f w x y
  let b := Sec.pull f w z
  have gb : p • Sec.map g b = 0 := by
    rw [← map_nsmul, ← map_nsmul, hz, map_zero, map_zero]
  have eq (a : Sec A s) : delta a b (p • H) = p • b.hom.picMap H := by
    rw [map_nsmul, ← sub_eq_zero, ← smul_sub, delta, AddMonoidHom.sub_apply,
      ← hg a b, ← d.bi.nsmul_right, gb, d.bi.zero_right]
  have := e f w x y
  rw [map_add, map_add, eq, eq] at this
  exact add_right_cancel this

end Separates
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
