module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Distance

/-!
# Coupons for cutoff operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log
namespace Station

variable {I α : Type}
variable {x y z v u w : α → Wrd I}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Insert a focus at the cutoff. -/
abbrev atRate (v : WW Unit) (j : I) (c : α → ℝ) : α → Wrd I :=
  fun i => v.focus j (c i)

/-- Change the cutoff on a unary word. -/
def pace (v : WW Unit) (j : I) (c d : α → ℝ) :
    Crosswalk (atRate v j c) (atRate v j d) :=
  ⟨fun _ => .refl _⟩

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T}

variable {j : I} {c d : α → ℝ}

section Cancel

variable {S : Station R B D} [S.Standard] {ps : List (Cut T)} {q : Toll b}

private lemma pair_line [S.Basic] (lc : Lin b.u c)
    (l : WW Unit) [Unique l.ι]
    (hl : S.Valid (atRate l j c)) (hd : S.Valid (atRate l.dual j c)) :
    ∃ k : Crosswalk (atRate l j c * atRate l.dual j c) 1,
      S.Cross k ∧ S.Cross k.symm := by
  let : Unique (l.ι × l.ι) := ⟨⟨(default,default)⟩,fun _ => Subsingleton.elim ..⟩
  let p : Crosswalk (atRate l.dual j c * atRate l j c) 1 :=
    ⟨fun _ => @Equiv.ofUnique (l.ι × l.ι) Unit _ _⟩

  let k := (Crosswalk.ofWeave (fun i => .swap _ _)).trans p
  have u := S.valid_mul hl hd
  have v := S.valid_mul hd hl
  refine ⟨k, (Cross.ofWeave u v _).trans ?_, ?_⟩
  · unfold Cross
    have e : p.mat = fun _ => Matrix.evalMat ℤ l.ι := by
      ext i a z
      rw [Crosswalk.mat_apply]
      rw [Matrix.evalMat_apply,ite_eq_left (by rfl),ite_eq_left (Subsingleton.elim ..)]
    rw [e]
    exact Basic.geo (l.dual*l) 1 j lc l.evCoeff.geo v (S.valid_one hl)
  · unfold Cross
    have e : k.symm.mat = fun _ => Matrix.coevalMat ℤ l.ι := by
      ext i z a
      rw [Crosswalk.mat_apply]
      have he : z = k.symm.e i a := @Subsingleton.elim (l.ι × l.ι) _ _ _
      rw [Matrix.coevalMat_apply,ite_eq_left he,ite_eq_left (Subsingleton.elim ..)]
    rw [e]
    exact Basic.geo 1 (l*l.dual) j lc l.coevCoeff.geo (S.valid_one hl) u

lemma Coupon.exchange [S.Basic] (lc : Lin b.u c)
    {p l : WW Unit} [Unique l.ι]
    (backing : S.Coupon ps q (pace l j d c))
    (fwd : S.Cross (pace p j c d))
    (back : S.Cross (pace (p*l) j d c))
    (hd : S.Valid (atRate l.dual j c))
    (nz : ∀ i, q.val i ≠ 0)
    (slot : ∀ {v}, S.Valid v → S.Slot ps v) :
    S.Coupon ps q (pace p j c d) := by
  obtain ⟨_,h,g⟩ := pair_line lc l backing.path.tgt hd
  exact backing.transfer fwd back h g hd nz slot

lemma Coupon.pace_mul {r : Toll b} {p l : WW Unit}
    (u : S.Coupon ps q (pace p j c d))
    (v : S.Coupon ps r (pace l j c d)) :
    S.Coupon ps (q*r) (pace (p*l) j c d) :=
  u.prod v

lemma Coupon.pace_repeated {p : WW Unit} (u : S.Coupon ps q (pace p j c d)) (n : ℕ) :
    S.Coupon ps (q ^ n) (pace (p.repeated n) j c d) := by
  induction n with
  | zero => rw [pow_zero]; exact Coupon.refl (S.valid_one u.path.src)
  | succ n ih => rw [pow_succ']; exact u.pace_mul ih

end Cancel

variable {S : Station R B D} {ps : List (Cut T)} {q : Toll b}

private lemma won_iff {f : ∀ i, WOp (x i) (y i)}
    (h : S.Has [] 0 f) (k : Crosswalk x y)
    (e : QSlot.map ps (S.evalX0 f) = S.cross ps k) :
    S.Won ps q k ↔ S.Repays ps q f := by
  constructor
  · rintro ⟨i⟩
    rw [← e] at i
    exact ⟨h,i⟩
  · intro r
    constructor
    rw [← e]
    exact r.inv

variable {a : WW Unit}
variable [S.Standard]
variable (cut : S.Works .glob 0 (fun i => WOp.crosscut a j (c i) (d i)))
include cut

private lemma price (ps : List (Cut T)) (hw : S.Valid w) :
    QSlot.map ps (S.evalX0 (fun i => (WOp.crosscut a j (c i) (d i)).right (w i))) =
      S.cross ps ((pace a j c d).right w) := by
  unfold cross
  apply congrArg (QSlot.map ps)
  apply (cut.right hw).ofMatrix
  intro i p
  rw [WOp.mat_right,WOp.mat_crosscut,Matrix.one_kronecker_one]
  exact (Matrix.castInt_one ..).symm

lemma coupon_iff :
    S.Coupon ps q (pace a j c d) ↔
      ∀ {w}, S.Valid w → S.Repays ps q
        (fun i => (WOp.crosscut a j (c i) (d i)).right (w i)) := by
  have main {w} (hw : S.Valid w) := won_iff (q := q) (cut.right hw).has _ (price cut ps hw)
  exact ⟨fun k _ hw => (main hw).mp (k.rightWin hw),
    fun k => ⟨cut,fun hw => (main hw).mpr (k hw)⟩⟩

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
