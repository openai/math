module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymDyadic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Page.CardIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.SymBasic

/-!
# Twists and tensor interchange
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

namespace Assay

namespace Page

section
variable (x : s.Page p A) (y : s.Page p D)

lemma braid4 :
    ∃ (e : ((A*D)*(A*D)).Iso ((A*A)*(D*D))), ∃ c,
      ((x.mul y).mul (x.mul y)).Match e.hom ((x.mul x).mul (y.mul y)) c ∧
      ∀ K i, let j := c K i
             j.2.1.2.1 = i.2.1.2.1 ∧ j.2.2.2.1 = i.2.1.2.2 ∧
             j.2.1.2.2 = i.2.2.2.1 ∧ j.2.2.2.2 = i.2.2.2.2 := by
  have f := ((y.assocMatch x y).symm.trans ((y.swapMatch x).mul (.refl y))).trans
    (x.assocMatch y y)
  let e := ((Row.Iso.mulAssoc D A D).symm.trans ((Row.Iso.mulComm ..).mul (.refl D))).trans
    (.mulAssoc ..)
  exact ⟨((Row.Iso.mulAssoc ..).trans ((Row.Iso.refl A).mul e)).trans
      (Row.Iso.mulAssoc ..).symm, _,
    ((x.assocMatch y _).trans ((Match.refl x).mul f)).trans (x.assocMatch x _).symm,
    fun _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩

end

variable {x : s.Page p A} {y : s.Page p D}

def Color.west (χ : Color x) (y : s.Page p D) : Color (x.mul y) :=
  ⟨fun K i => χ.ink K i.2.1, fun _ _ => χ.bit ..⟩

def Color.east (χ : Color y) (x : s.Page p A) : Color (x.mul y) :=
  ⟨fun K i => χ.ink K i.2.2, fun _ _ => χ.bit ..⟩

lemma sq_product (x : s.Page p A) (y : s.Page p D) (k) :
    ∃ (e : ((A*D).sq k).Iso (A.sq k * D.sq k)), ∃ c,
      ((x.mul y).sq k).Match e.hom ((x.sq k).mul (y.sq k)) c ∧
      (∀ χ : Color x, ∀ K i, (χ.west y).tot k K i = χ.tot k K (c K i).2.1) ∧
      (∀ χ : Color y, ∀ K i, (χ.east x).tot k K i = χ.tot k K (c K i).2.2) := by
  induction k with
  | zero =>
    exact ⟨.refl _, _, Match.refl (x.mul y), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨e,c,m,l,r⟩ := ih
    obtain ⟨f,d,h,g⟩ := braid4 (x.sq k) (y.sq k)
    let a (K) := (mixCast m.same m.same).prodCongr ((c K).prodCongr (c K))
    refine ⟨(e.mul e).trans f,fun K => (a K).trans (d K),(m.mul m).trans h,?_,?_⟩
    · intro χ K i
      change (χ.west y).tot k K i.2.1 + (χ.west y).tot k K i.2.2 =
        χ.tot k K (d K (a K i)).2.1.2.1 + χ.tot k K (d K (a K i)).2.1.2.2
      rw [l,l,(g K _).1,(g K _).2.2.1]
      rfl
    · intro χ K i
      change (χ.east x).tot k K i.2.1 + (χ.east x).tot k K i.2.2 =
        χ.tot k K (d K (a K i)).2.2.2.1 + χ.tot k K (d K (a K i)).2.2.2.2
      rw [r,r,(g K _).2.1,(g K _).2.2.2]
      rfl


def joinColors {n : ℕ} (χ : Color x) (ψ : Fin n → Color y) :
    Fin (n+1) → Color (x.mul y) :=
  Fin.cons (χ.west y) (fun i => (ψ i).east x)

lemma dye_join (H : S.Sym s p) {n} (χ : Color x) (ψ : Fin n → Color y) (k) (f) :
    H.val (dye (joinColors χ ψ) k f) =
      H.val (χ.tint k (f 0)) + H.val (dye ψ k (fun i => f i.succ)) := by
  obtain ⟨e,c,m,l,r⟩ := sq_product x y k
  rw [← H.mul]
  refine H.iso (e := e) (Match.iso (c := c) (x := dye (joinColors χ ψ) k f)
    (y := (χ.tint k (f 0)).mul (dye ψ k (fun i => f i.succ))) ⟨m.same,m.eq,?_⟩)
  intro K i
  change ((x.mul y).sq k).score K i + ∑ j, f j ((joinColors χ ψ j).tot k K i) =
    ((x.sq k).score K (c K i).2.1 + f 0 (χ.tot k K (c K i).2.1)) +
    ((y.sq k).score K (c K i).2.2 + ∑ j, f j.succ ((ψ j).tot k K (c K i).2.2))
  rw [Fin.sum_univ_succ,m.scores]
  simp [joinColors,l,r]
  exact add_add_add_comm ((x.sq k).score K (c K i).2.1) _ _ _

lemma dye_empty (H : S.Sym s p) (χ : Fin 0 → Color x) (k f) :
    H.val (dye χ k f) = 2^k * H.val x := by
  have m : (dye χ k f).Match (aid _) (x.sq k) (fun _ => .refl _) := by
    refine ⟨.rfl,(Match.refl (x.sq k)).eq,fun K i => ?_⟩
    change (x.sq k).score K i + ∑ j, f j ((χ j).tot k K i) = (x.sq k).score K i
    simp
  rw [H.iso (e := .refl _) m.iso,H.val_sq]

lemma dye_pile (H : S.Sym s p) (χ : Color x) (z : s.Page p D) (k n) :
    ∃ ψ : Fin n → Color (x.pile z n).2,
      ∀ f, H.val (dye ψ k f) =
        (∑ i, H.val (χ.tint k (f i))) + 2^k * H.val z := by
  induction n with
  | zero =>
    rw [pile]
    exact ⟨Fin.elim0,fun f => by simp [dye_empty]⟩
  | succ n ih =>
    obtain ⟨ψ,h⟩ := ih
    rw [pile]
    refine ⟨joinColors χ ψ, fun f => ?_⟩
    rw [dye_join,h,Fin.sum_univ_succ,add_assoc]

/-- Transfer raw multi-color subgradients to one-color subgradients for
the calibrated volume by attaching an optimal catalyst. -/
theorem tint_pg [CharZero F] (H : S.Sym s p) (χ : Color x)
    (P : S.Palette p) (ta : H.Against P.vol) (pg : ∀ K, (P.ink K).HasPG) (k) :
    PGSingle (2^k) (fun f => H.val (χ.tint k f) - 2^k * H.val x) := by
  apply PGSingle.of_approx
  intro ε he
  have pos : 0 < (2:ℝ)^k := by positivity
  obtain ⟨n,hn,D,z,low⟩ := ta.optimal x (div_pos he pos)
  obtain ⟨ψ,price⟩ := dye_pile H χ z k n
  have : NeZero n := ⟨hn.ne'⟩
  refine (pg_multi ψ P pg k).single ?_
  intro f
  refine (sub_le_sub (ta.dominates _) (mul_le_mul_of_nonneg_left low pos.le)).trans ?_
  rw [price,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

end Page
end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
