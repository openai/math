import OAI.CategoryTheory.DGCat.TwistedExtension

/-!
Removing the last summand expresses a triangular twist as an iterated extension of shifts.
-/

namespace OAI.CategoryTheory.DGCat.TwistedComplex

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

variable (A : DGCategory)

structure ShiftIso (X Y : A.Obj) (s : Degree) where
 hom : A.homComplex X Y
 inv : A.homComplex Y X
 hom_degree : hom ∈ (A.homComplex X Y).G s
 inv_degree : inv ∈ (A.homComplex Y X).G (-s)
 hom_closed : (A.homComplex X Y).d hom = 0
 inv_closed : (A.homComplex Y X).d inv = 0
 hom_inv : (A.comp X Y X).e inv hom = A.unit X
 inv_hom : (A.comp Y X Y).e hom inv = A.unit Y

namespace ShiftIso
variable {x : Twist A} {y : A.Obj} {s : Degree} (u : ShiftIso A x.obj y s)
local notation "R" => u.hom
local notation "L" => u.inv

@[simp] lemma conjugate_comp (g : A.homComplex x.obj x.obj) :
 (A.comp x.obj y y).e ((A.comp y x.obj y).e R ((A.comp y x.obj x.obj).e g L)) R =
   (A.comp x.obj x.obj y).e R g := by
   rw [← A.assoc', ← A.assoc', u.hom_inv, A.id_comp]

def signedTwist : A.homComplex y y :=
  sign ℂ s • ((A.comp y x.obj y).e R ((A.comp y x.obj x.obj).e x.twist L))

lemma signedTwist_degree : signedTwist A u ∈ (A.homComplex y y).G step := by
  have h := (A.comp y x.obj y).deg u.hom_degree ((A.comp y x.obj x.obj).deg x.degree u.inv_degree)
  rw [show s + (step + -s) = step by abel] at h
  exact ((A.homComplex y y).G step).smul_mem _ h

lemma maurer_cartan :
    (A.homComplex y y).d (signedTwist A u) + (A.comp y y y).e (signedTwist A u) (signedTwist A u) =
      0 := by
 unfold signedTwist
 simp only [map_smul, (A.comp y x.obj y).diff u.hom_degree, (A.comp y x.obj x.obj).diff x.degree,
             u.hom_closed, u.inv_closed, map_zero, LinearMap.zero_apply, zero_add, smul_zero, add_zero,
             LinearMap.smul_apply, smul_smul, sign_sq, one_smul]

 rw [show (A.comp y y y).e ((A.comp y x.obj y).e R ((A.comp y x.obj x.obj).e x.twist L))
        ((A.comp y x.obj y).e R ((A.comp y x.obj x.obj).e x.twist L))
     = _ from @A.assoc' _ _ _ _ _ _ _, conjugate_comp]
 rw [← A.assoc', A.assoc' (b := x.obj)]
 simp only [A.assoc', show (A.homComplex x.obj x.obj).d x.twist =
     _ from (eq_neg_of_add_eq_zero_left x.maurer_cartan), map_neg, LinearMap.neg_apply,
     neg_add_cancel]

def transportTwist : Twist A :=
 { obj := y, twist := signedTwist A u, degree := signedTwist_degree A u, maurer_cartan := maurer_cartan A u }

def liftTwist : ShiftIso (twistCategory A) x (u.transportTwist A) s := {
 hom := u.hom
 inv := u.inv
 hom_degree := u.hom_degree
 inv_degree := u.inv_degree
 hom_closed := by
   erw [show ((twistCategory A).homComplex x (u.transportTwist A)).d R =
       _ from (show ((twistCategory A).homComplex x (u.transportTwist A)).d R =
         Twist.differential A x (u.transportTwist A) R from rfl),
       Twist.differential_homogeneous' A _ _ u.hom_degree]
   change (A.homComplex x.obj y).d R + (A.comp x.obj y y).e (signedTwist A u) R - _ = 0
   rw [u.hom_closed, zero_add, signedTwist, map_smul, LinearMap.smul_apply, conjugate_comp]; exact sub_self _
 inv_closed := by
   change Twist.differential A (u.transportTwist A) x L = 0
   erw [Twist.differential_homogeneous' A _ _ u.inv_degree]
   change (A.homComplex y x.obj).d L + _ - sign ℂ (-s) • (A.comp y y x.obj).e L (signedTwist A u) =
     0
   erw [u.inv_closed, zero_add, signedTwist, map_smul, A.assoc', u.hom_inv, A.comp_id, sign_neg,
       smul_smul, sign_sq, one_smul]
   exact sub_self _
 hom_inv := u.hom_inv
 inv_hom := u.inv_hom
 }

end ShiftIso

namespace ShiftedObj
variable (x y : ShiftedObj A)

protected def shift (s : Degree) : ShiftedObj A := ⟨x.obj, s+x.degree⟩

def shiftIso (s : Degree) : ShiftIso (shiftClosure A) x (x.shift A s) s := {
 hom := A.unit x.obj
 inv := A.unit x.obj
 hom_degree := by
   change _ ∈ (A.homComplex x.obj x.obj).G (s-(s+x.degree-x.degree))
   rw [add_sub_cancel_right, sub_self]; exact A.unit_deg
 inv_degree := by
   change _ ∈ (A.homComplex x.obj x.obj).G (-s-(x.degree-(s+x.degree)))
   rw [show -s-(x.degree-(s+x.degree)) = 0 by abel]; exact A.unit_deg
 hom_closed := by
   change sign ℂ (s+x.degree) • (A.homComplex x.obj x.obj).d (A.unit x.obj) = 0
   rw [A.unit_closed, smul_zero]
 inv_closed := by
   change sign ℂ x.degree • (A.homComplex x.obj x.obj).d (A.unit x.obj) = 0
   rw [A.unit_closed, smul_zero]
 hom_inv := A.comp_id (A.unit x.obj)
 inv_hom := A.comp_id (A.unit x.obj) }

end ShiftedObj
namespace FiniteFamily
variable {A}
variable (x : FiniteFamily A) (s : Degree) (g : ShiftedObj A)

variable (v : FiniteFamily (shiftClosure A)) (s : Degree)

def shift : FiniteFamily (shiftClosure A) :=
  ⟨v.count, fun i => ((v.obj i) : ShiftedObj A).shift A s⟩

abbrev entryShiftIso (i) : ShiftIso (shiftClosure A) (v.obj i) ((shift v s).obj i) s :=
  ShiftedObj.shiftIso ..

private def shiftHom : v.homMatrix (shiftClosure A) (shift v s) :=
  fun (i : Fin v.count × Fin v.count) =>
   if h : i.2 = i.1 then Eq.rec (motive := fun b _ => ((shiftClosure A).homComplex (v.obj i.2)
         ((shift v s).obj b)).V) ((entryShiftIso v s i.2).hom) h else 0

set_option backward.isDefEq.respectTransparency false in
private def shiftInv : (shift v s).homMatrix (shiftClosure A) v := fun i =>
   if h : i.2 = i.1 then Eq.rec (motive := fun b _ => ((shiftClosure A).homComplex
         ((shift v s).obj i.2) (v.obj b)).V) ((entryShiftIso v s i.2).inv) h else 0

@[simp] private lemma shiftHom_diag (i) : shiftHom v s (i, i) = (entryShiftIso v s i).hom := by
  unfold shiftHom; erw [dite_eq_left (show _ from rfl)]

lemma shiftHom_offDiag {i j} (h : i ≠ j) : shiftHom v s (i, j) = 0 := dite_eq_right (Ne.symm h)

@[simp] private lemma shiftInv_diag (i) : shiftInv v s (i, i) = (entryShiftIso v s i).inv := by
  unfold shiftInv; erw [dite_eq_left (show _ from rfl)]

lemma shiftInv_offDiag {i j} (h : i ≠ j) : shiftInv v s (i, j) = 0 := dite_eq_right (Ne.symm h)

private lemma shiftHom_inv :
    compLinear (shiftClosure A) v (shift v s) v (shiftInv v s) (shiftHom v s) =
      diagonal (shiftClosure A) v := by
 apply funext; rintro ⟨i, j⟩
 rw (transparency := .default) [compLinear_apply, Finset.sum_eq_single i]
 · by_cases h : j = i
   · subst j; rw (transparency := .default) [diag_same, shiftHom_diag, shiftInv_diag]; exact (entryShiftIso v s i).hom_inv
   rw [shiftHom_offDiag _ _ (Ne.symm h), map_zero, diag_ne _ _ (Ne.symm h)]
 · intro k _ n; rw [shiftInv_offDiag _ _ (Ne.symm n), map_zero]; rfl
 intro h; exact (h (Finset.mem_univ _)).elim

private lemma shiftInv_hom :
    compLinear (shiftClosure A) (shift v s) v (shift v s) (shiftHom v s) (shiftInv v s) =
      diagonal (shiftClosure A) _ := by
 apply funext; rintro ⟨i, j⟩
 rw (transparency := .default) [compLinear_apply, Finset.sum_eq_single i]
 · by_cases h : j = i
   · subst j; rw (transparency := .default) [diag_same, shiftHom_diag, shiftInv_diag]; exact (entryShiftIso v s i).inv_hom
   rw (transparency := .default) [shiftInv_offDiag v s (Ne.symm h), map_zero,
       diag_ne _ _ (Ne.symm h)]
 · intro k _ n; rw [shiftHom_offDiag _ _ (Ne.symm n), map_zero]; rfl
 intro h; exact (h (Finset.mem_univ _)).elim

private lemma shiftHom_degree : shiftHom v s ∈ (v.homMatrix (shiftClosure A) _).G s := by
 apply (ProductComplex.mem_grade _).mpr; rintro ⟨i, j⟩
 by_cases h : i = j
 · subst j; rw [shiftHom_diag]; exact (entryShiftIso v s i).hom_degree
 rw [shiftHom_offDiag _ _ h]; exact Submodule.zero_mem _

private lemma shiftInv_degree :
    shiftInv v s ∈ ((shift v s).homMatrix (shiftClosure A) v).G (-s) := by
 apply (ProductComplex.mem_grade _).mpr; rintro ⟨i, j⟩
 by_cases h : i = j
 · subst j; rw [shiftInv_diag]; exact (entryShiftIso v s i).inv_degree
 rw [shiftInv_offDiag _ _ h]; exact Submodule.zero_mem _

private lemma d_shiftHom : (v.homMatrix (shiftClosure A) (shift v s)).d (shiftHom v s) = 0 := by
 apply funext; rintro ⟨i, j⟩
 rw [d_apply]; by_cases e : i = j
 · subst j; rw (transparency := .default) [shiftHom_diag]; exact (entryShiftIso v s i).hom_closed
 rw (transparency := .default) [shiftHom_offDiag _ _ e, map_zero]; rfl

private lemma d_shiftInv : ((shift v s).homMatrix (shiftClosure A) v).d (shiftInv v s) = 0 := by
 apply funext; rintro ⟨i, j⟩
 rw [d_apply]; by_cases e : i = j
 · subst j; rw (transparency := .default) [shiftInv_diag]; exact (entryShiftIso v s i).inv_closed
 rw (transparency := .default) [shiftInv_offDiag _ _ e, map_zero]; rfl

def shiftIso : ShiftIso (additiveHull (shiftClosure A)) v (shift v s) s where
 hom := shiftHom v s
 inv := shiftInv v s
 hom_degree := shiftHom_degree ..
 inv_degree := shiftInv_degree ..
 hom_closed := d_shiftHom ..
 inv_closed := d_shiftInv ..
 hom_inv := shiftHom_inv ..
 inv_hom := shiftInv_hom ..

end FiniteFamily

namespace TriangularTwist
open FiniteFamily
variable {A}

def shift (x : TriangularTwist (shiftClosure A)) (s : Degree) :
    TriangularTwist (shiftClosure A) where
  toTwist := ShiftIso.transportTwist _ (x := x.toTwist) (FiniteFamily.shiftIso x.obj s)
  triangular i j h := by
    change sign ℂ s • ((compLinear (shiftClosure A) (FiniteFamily.shift x.obj s) x.obj
          (FiniteFamily.shift x.obj s) _ (compLinear (shiftClosure A) (FiniteFamily.shift x.obj s)
            x.obj x.obj x.twist _)) (i, j)) = _
    rw (transparency := .default) [FiniteFamily.compLinear_apply]

    refine smul_eq_zero.mpr (Or.inr ?_)
    apply Finset.sum_eq_zero; intro k _
    by_cases e : i = k
    · erw [FiniteFamily.compLinear_apply, map_sum]; apply Finset.sum_eq_zero; intro w _; by_cases e' : w = j
      · rw (transparency := .default) [show x.twist (k, w) = 0 from x.triangular _ _
            (e ▸ (e'.symm ▸ h)), map_zero, LinearMap.zero_apply, map_zero]
      rw (transparency := .default) [show (shiftIso x.obj s).inv (w, j) =
          0 from shiftInv_offDiag x.obj s e', map_zero, map_zero]
    rw (transparency := .default) [show (shiftIso x.obj s).hom (i, k) = 0 from shiftHom_offDiag x.obj s e, map_zero]; rfl

end TriangularTwist
namespace hull
variable {A}

def shift (x : (hull A).Obj) (s : Degree) : (hull A).Obj := TriangularTwist.shift x s
 def shiftIso (x : (hull A).Obj) (s : Degree) : ShiftIso (hull A) x (shift x s) s := by
   let X : TriangularTwist (shiftClosure A) := x
   let r :=
     ShiftIso.liftTwist (additiveHull (shiftClosure A)) (x := X.toTwist)
       (FiniteFamily.shiftIso X.obj s)
   exact ⟨r.hom, r.inv, r.hom_degree, r.inv_degree, r.hom_closed, r.inv_closed, r.hom_inv,
       r.inv_hom⟩

end hull

end

end OAI.CategoryTheory.DGCat.TwistedComplex

/-! ## Decomposition at the last summand -/

namespace OAI.CategoryTheory.DGCat.TwistedComplex

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

variable (A : DGCategory)
namespace BiproductData
open LinearMap
variable {z : Twist A} {x y : A.Obj} (u : BiproductData A x y z.obj)
local notation "LL" => u.inl
local notation "RR" => u.inr
local notation "X" => z.twist
local notation "l" => u.fst
local notation "r" => u.snd

def KillsRight : Prop := (A.comp y z.obj z.obj).e X RR = 0

abbrev leftTwist : A.homComplex x x := (A.comp x z.obj x).e l ((A.comp x z.obj z.obj).e X LL)

def offDiagonal : A.homComplex x y := (A.comp x z.obj y).e r ((A.comp x z.obj z.obj).e X LL)
include u
lemma decompose_left : (A.comp x x z.obj).e LL (leftTwist A u) +
   (A.comp x y z.obj).e RR (offDiagonal A u) =
   (A.comp x z.obj z.obj).e X LL := by
 unfold leftTwist offDiagonal
 rw [A.assoc', @A.assoc' x z.obj y z.obj RR r ((A.comp x z.obj z.obj).e X LL), ← add_apply, ← map_add (A.comp ..).e, u.total]; exact A.comp_id _

lemma leftTwist_degree : leftTwist A u ∈ (A.homComplex x x).G step := by
 have ip := (A.comp x z.obj x).deg u.fst_degree ((A.comp x z.obj z.obj).deg z.degree u.inl_degree)
 simpa only [step, add_zero, zero_add] using ip

lemma offDiagonal_degree : offDiagonal A u ∈ (A.homComplex x y).G step := by
 have iq := (A.comp x z.obj y).deg u.snd_degree ((A.comp x z.obj z.obj).deg z.degree u.inl_degree)
 simpa only [offDiagonal, step, add_zero, zero_add] using iq

lemma leftTwist_fst (h : KillsRight A u) :
   (A.comp z.obj x x).e (leftTwist A u) l = (A.comp z.obj z.obj x).e l X := by
 change (A.comp y z.obj z.obj).e X RR = 0 at h

 calc
  _ = (A.comp z.obj z.obj x).e l ((A.comp z.obj z.obj z.obj).e X
          (((A.comp z.obj x z.obj).e LL l)+((A.comp z.obj y z.obj).e RR r))) := by
             unfold leftTwist
             rw [map_add ((A.comp z.obj z.obj z.obj).e X), @A.assoc' z.obj y z.obj z.obj X RR r, h,
                 map_zero, LinearMap.zero_apply, add_zero]
             simp only [A.assoc']
  _ = _ := by rw [u.total,A.id_comp]

lemma leftTwist_maurer_cartan (h : KillsRight A u) :
      (A.homComplex x x).d (leftTwist A u) + (A.comp x x x).e (leftTwist A u) (leftTwist A u) =
        0 := by
  have hfp :=
    congrArg ((A.comp x z.obj x).e l ∘ fun v => (A.comp x z.obj z.obj).e v LL) z.maurer_cartan
  change (A.comp x z.obj x).e l ((A.comp x z.obj z.obj).e ((A.homComplex z.obj z.obj).d X +
        (A.comp z.obj z.obj z.obj).e X X) LL) = _ at hfp
  rw [Function.comp_apply, map_add, LinearMap.add_apply, map_add, map_zero, LinearMap.zero_apply,
      map_zero] at hfp
  rw [show (A.homComplex x x).d (leftTwist A u) = (A.comp x z.obj x).e l
      ((A.comp x z.obj z.obj).e ((A.homComplex z.obj z.obj).d X) LL) from ?_,
      show (A.comp x x x).e (leftTwist A u) (leftTwist A u) =
           (A.comp x z.obj x).e l ((A.comp x z.obj z.obj).e ((A.comp z.obj z.obj z.obj).e X X) LL) from ?_, hfp]
  · conv_lhs => rhs; rw [leftTwist]
    rw [A.assoc', u.leftTwist_fst A h]
    simp only [A.assoc']
  unfold leftTwist
  rw [(A.comp ..).diff u.fst_degree, (A.comp ..).diff z.degree, u.fst_closed, u.inl_closed]; simp

def restrictTwist (h : KillsRight A u) : Twist A :=
  ⟨x, leftTwist A u, u.leftTwist_degree A, u.leftTwist_maurer_cartan A h⟩

private lemma offDiagonal_closed {h} :
 Twist.differential A (u.restrictTwist A h) (⟨y, 0, ((A.homComplex y y).G step).zero_mem, by simp⟩ :
     Twist A) (offDiagonal A u) = 0 := by
 have g :=
   Twist.differential_homogeneous' A (u.restrictTwist A h)
     (⟨y, 0, ((A.homComplex y y).G step).zero_mem, by simp⟩ : Twist A) (u.offDiagonal_degree A)
 have iq :=
   congrArg ((A.comp x z.obj y).e r ∘ fun v => (A.comp x z.obj z.obj).e v LL) z.maurer_cartan
 rw (transparency := .default) [g]
 change (A.homComplex x y).d (offDiagonal A u) + (A.comp x y y).e 0 _ - sign ℂ step •
   (A.comp x x y).e (offDiagonal A u) (leftTwist A u) = _
 rw [map_zero, LinearMap.zero_apply, add_zero, sign_step, neg_smul, one_smul, sub_neg_eq_add]
 unfold offDiagonal
 rw [(A.comp ..).diff u.snd_degree, (A.comp ..).diff z.degree, u.snd_closed, u.inl_closed]; simp only [map_zero, LinearMap.zero_apply, sign_zero, one_smul, smul_zero, zero_add, add_zero]
 change (A.comp y z.obj z.obj).e X RR = 0 at h
 rw [← A.assoc', ← @A.assoc' x x z.obj z.obj X LL (leftTwist A u), show (A.comp x x z.obj).e LL
     (leftTwist A u) =
   (A.comp x z.obj z.obj).e X LL - (A.comp x y z.obj).e RR (u.offDiagonal A) from eq_sub_of_add_eq (decompose_left A u), map_sub,
   @A.assoc' x y z.obj z.obj X RR _, h, map_zero, LinearMap.zero_apply, sub_zero, A.assoc' (a := _) ]
 rw [Function.comp_apply, map_add, LinearMap.add_apply, map_add, Function.comp_apply, map_zero,
     LinearMap.zero_apply, map_zero] at iq
 simp only [A.assoc'] at *
 exact iq

def extensionOfKillsRight (h : KillsRight A u) :
  let Y : Twist A := ⟨y, 0, ((A.homComplex y y).G step).zero_mem, by simp⟩
  ExtensionData (twistCategory A) (u.restrictTwist A h) Y z (u.offDiagonal A) := by
  intro Y
  let K :=
    u.extensionData (x := u.restrictTwist A h) (y := Y) A (u.offDiagonal_degree A)
      (offDiagonal_closed A u)
  have e : u.blockTwist A (x := u.restrictTwist A h) (y := Y) (u.offDiagonal A) = X := by
    apply sub_eq_zero.mp
    apply columns_unique A (x := u.restrictTwist A h) (y := Y) u
    · erw [map_sub, LinearMap.sub_apply, blockTwist_inl]
      rw (transparency := .default) [decompose_left]; exact sub_self _
    erw [map_sub, LinearMap.sub_apply, blockTwist_inr]
    change (A.comp y y _).e RR 0 - _ = _
    rw [map_zero, show (A.comp y z.obj z.obj).e X RR = 0 from h, sub_self]
  have Eqr :
      u.extension A (x := u.restrictTwist A h) (y := Y) (u.offDiagonal_degree A)
        (offDiagonal_closed A u) = z := by
    cases z
    dsimp [extension]
    congr 1
  exact Eq.mp (congrArg (fun z' => ExtensionData (twistCategory A) (u.restrictTwist A h) Y z'
        (u.offDiagonal A)) Eqr) K

end BiproductData

end

end OAI.CategoryTheory.DGCat.TwistedComplex

namespace OAI.CategoryTheory.DGCat.TwistedComplex

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

variable {A : DGCategory}
namespace FiniteFamily

private lemma exists_append_singleton {n} (f : Fin (n+1)→A.Obj) :
 ∃ (x : FiniteFamily A) (ℓ : A.Obj), x.count = n ∧
        FiniteFamily.mk (n+1) f = append x (additiveHull.singleton A ℓ) := by
 let x : FiniteFamily A := ⟨n, fun i => f i.castSucc⟩
 refine ⟨x, f (Fin.last n), rfl, ?_⟩
 change FiniteFamily.mk .. = { count := n+1, obj := _ }
 congr 1
 funext i
 rcases i.eq_castSucc_or_eq_last with ⟨a,rfl⟩|rfl
 · change _ = Sum.elim _ _ (finSumFinEquiv.symm (Fin.castSucc a))
   rw [finSumFinEquiv_symm_apply_castSucc]; rfl
 change _ = Sum.elim _ _ (finSumFinEquiv.symm (Fin.last n))
 rw [finSumFinEquiv_symm_last]; rfl

namespace Embedding
variable {x y : FiniteFamily A} (f : x.Embedding y) (ℙ : FiniteFamily.homMatrix A y y)

lemma restrict_eq_zero {i j} (h : ℙ (f.map i, f.map j) = 0) :
    compLinear A x y x f.pr (compLinear A x y y ℙ f.inc) (i, j) = 0 := by
 rw [compLinear_apply]
 apply Finset.sum_eq_zero
 intro k _; by_cases e : k = f.map i
 · rw [compLinear_apply, map_sum]; apply Finset.sum_eq_zero; intro g _
   by_cases v : g = f.map j
   · subst k;subst g; rw [h, map_zero, LinearMap.zero_apply, map_zero]
   rw [inc, dite_eq_right ?_]
   · rw [map_zero, map_zero]
   exact v
 rw [off_pr _ e, map_zero]; rfl

end Embedding
end FiniteFamily
namespace TriangularTwist
open FiniteFamily
variable (x : FiniteFamily A) (ℓ : A.Obj)
variable (W : homMatrix A (append x (additiveHull.singleton A ℓ))
    (append x (additiveHull.singleton A ℓ)))
variable (q : W ∈ (FiniteFamily.homMatrix A (append x (additiveHull.singleton A ℓ))
      (append x (additiveHull.singleton A ℓ))).G step)
  (d : (FiniteFamily.homMatrix A (append x (additiveHull.singleton A ℓ))
      (append x (additiveHull.singleton A ℓ))).d W + compLinear A
    (append x (additiveHull.singleton A ℓ)) (append x (additiveHull.singleton A ℓ))
    (append x (additiveHull.singleton A ℓ)) W W = 0)
variable (hu : ∀ i j : Fin (x.count+1), i ≤ j → W (i, j) = 0)

def appendTwist (w : homMatrix A (append x (additiveHull.singleton A ℓ))
      (append x (additiveHull.singleton A ℓ)))
    (q : w ∈ (FiniteFamily.homMatrix A (append x (additiveHull.singleton A ℓ))
        (append x (additiveHull.singleton A ℓ))).G step)
    (d : (FiniteFamily.homMatrix A (append x (additiveHull.singleton A ℓ))
        (append x (additiveHull.singleton A ℓ))).d w + compLinear A
      (append x (additiveHull.singleton A ℓ)) (append x (additiveHull.singleton A ℓ))
      (append x (additiveHull.singleton A ℓ)) w w = 0) (hu : ∀ i j : Fin (x.count+1),
      i ≤ j → w (i, j) = 0) :
    TriangularTwist A where
  obj := append x (additiveHull.singleton A ℓ)
  twist := w
  degree := q
  maurer_cartan := d
  triangular := hu

private lemma kills_last :
    (biproductData x (additiveHull.singleton A ℓ)).KillsRight (additiveHull A)
      (z := (appendTwist x ℓ W q d hu).toTwist) := by
 change compLinear A _ _ _ W _ = 0
 apply funext; rintro ⟨a, b⟩
 erw [compLinear_apply]
 apply Finset.sum_eq_zero
 intro i _; by_cases e : i = (right x (additiveHull.singleton A ℓ)).map b
 · rw [show W (a, i) = 0 from hu a i ?_]
   · rw [map_zero]; rfl
   change a ≤ i
   rw [e]; change a ≤ Fin.natAdd x.count b

   apply Fin.le_def.mpr
   change a.val ≤ x.count + b.val
   have t : b.val < 1 := b.prop
   have r : a.val < x.count+1 := a.prop
   omega
 rw (transparency := .default) [show (biproductData x (additiveHull.singleton A ℓ)).inr (i, b) =
     0 from (right x (additiveHull.singleton A ℓ)).off_inc e, map_zero]

private lemma restricted_triangular {i j} (le : i ≤ j) :
 (((biproductData x (additiveHull.singleton A ℓ)).leftTwist
       (z := (appendTwist x ℓ W q d hu).toTwist) (additiveHull A)) (i, j)) = 0 :=
 (left x (additiveHull.singleton A ℓ)).restrict_eq_zero W
   (hu _ _ (show ((left x (additiveHull.singleton A ℓ)).map i).val ≤
       ((left x (additiveHull.singleton A ℓ)).map j).val from le))

def truncation (W : homMatrix A (append x (additiveHull.singleton A ℓ))
      (append x (additiveHull.singleton A ℓ)))
    (q : W ∈ (FiniteFamily.homMatrix A (append x (additiveHull.singleton A ℓ))
        (append x (additiveHull.singleton A ℓ))).G step)
    (d : (FiniteFamily.homMatrix A (append x (additiveHull.singleton A ℓ))
        (append x (additiveHull.singleton A ℓ))).d W + compLinear A
      (append x (additiveHull.singleton A ℓ)) (append x (additiveHull.singleton A ℓ))
      (append x (additiveHull.singleton A ℓ)) W W = 0) (hu : ∀ i j : Fin (x.count+1),
      i ≤ j → W (i, j) = 0) :
    TriangularTwist A where
  toTwist := (biproductData x (additiveHull.singleton A ℓ)).restrictTwist (additiveHull A) (z := (appendTwist x ℓ W q d hu).toTwist) (kills_last x ℓ W q d hu)
  triangular _i _j e := restricted_triangular x ℓ W q d hu e

end TriangularTwist
namespace hull
open TriangularTwist FiniteFamily

namespace Generation
variable {a b : A.Obj} {g : Degree}

private def mapShiftIso {B : DGCategory} (F : DGFunctor A B) {a b} {s} (u : ShiftIso A a b s) :
  ShiftIso B (F.obj a) (F.obj b) s where
  hom := F.map a b u.hom
  inv := (F.map b a).map u.inv
  hom_degree := (F.map ..).preservesDegree u.hom_degree
  inv_degree := (F.map ..).preservesDegree u.inv_degree
  hom_closed := map_closed _ u.hom_closed
  inv_closed := map_closed _ u.inv_closed
  hom_inv := (F.map_comp u.inv u.hom).symm.trans (by rw [u.hom_inv, F.map_unit])
  inv_hom := (F.map_comp u.hom u.inv).symm.trans (by rw [u.inv_hom, F.map_unit])

def shiftedGenerator (x : (shiftClosure A).Obj) :=
  (ofFamilies A).obj (additiveHull.singleton (shiftClosure A) x)

lemma generator_shift (x : ShiftedObj A) :
    let v : A.Obj := x.obj
    Nonempty (ShiftIso (hull A) ((ι A).obj v) (shiftedGenerator x) x.degree) := by
   cases x with
   | mk i s =>
    simp only
    let u := ShiftedObj.shiftIso A (ShiftedObj.mk i 0) s
    refine ⟨mapShiftIso ((ofFamilies A).comp (additiveHull.single _)) ?_⟩
    have e : ShiftedObj.shift A (ShiftedObj.mk i 0) s = ShiftedObj.mk i s := by simp [ShiftedObj.shift]
    rw [e] at u; exact u

section freight
open FiniteFamily
variable (x : FiniteFamily (shiftClosure A)) (ℓ : (shiftClosure A).Obj)

private def appendSingleton (x : FiniteFamily (shiftClosure A)) (ℓ : (shiftClosure A).Obj) :=
  FiniteFamily.append x (additiveHull.singleton (shiftClosure A) ℓ)

variable (W : homMatrix (shiftClosure A) (appendSingleton x ℓ) (appendSingleton x ℓ))
variable (q : W ∈ (FiniteFamily.homMatrix (shiftClosure A) (appendSingleton x ℓ)
      (appendSingleton x ℓ)).G step)
variable (d : (FiniteFamily.homMatrix (shiftClosure A) (appendSingleton x ℓ)
      (appendSingleton x ℓ)).d W + compLinear (shiftClosure A) (appendSingleton x ℓ)
    (appendSingleton x ℓ) (appendSingleton x ℓ) W W = 0) (hu : ∀ i j : Fin (x.count+1),
    i ≤ j→ W (i, j) = 0)
include W q d hu
lemma extension_append :
 ∃ f : (hull A).homComplex (TriangularTwist.truncation x ℓ W q d hu) (shiftedGenerator ℓ),
    Nonempty (ExtensionData (hull A) (TriangularTwist.truncation x ℓ W q d hu) (shiftedGenerator ℓ)
       (TriangularTwist.appendTwist x ℓ W q d hu) f) := by
  let z := TriangularTwist.appendTwist x ℓ W q d hu
  let u := FiniteFamily.biproductData x (additiveHull.singleton (shiftClosure A) ℓ)
  let p := @TriangularTwist.kills_last (shiftClosure A) x ℓ W q d hu
  let F := BiproductData.offDiagonal (additiveHull (shiftClosure A)) u (z := z.toTwist)
  let o := u.extensionOfKillsRight (additiveHull (shiftClosure A)) (z := z.toTwist) p
  exact ⟨F, ⟨⟨o.degree, o.cocycle, o.inl, o.inr, o.fst, o.snd, o.inl_degree, o.inr_degree,
          o.fst_degree, o.snd_degree,
      o.d_inl, o.d_inr, o.d_fst, o.d_snd, o.inl_fst, o.inr_snd, o.inl_snd, o.inr_fst, o.total⟩⟩⟩

end freight

private abbrev HullObj (A : DGCategory) := TriangularTwist (shiftClosure A)

private lemma exists_shorter_extension (z : HullObj A) (e : z.obj.count ≠ 0) :
 ∃ (x : HullObj A) (k : (shiftClosure A).Obj) (f : (hull A).homComplex x (shiftedGenerator k)),
   x.obj.count < z.obj.count ∧ Nonempty (ExtensionData (hull A) x (shiftedGenerator k) z f) := by
  suffices open' : ∀ (Z : FiniteFamily (shiftClosure A)) (e : Z.count ≠ 0)
        (W : homMatrix (shiftClosure A) Z Z)
        (q : W ∈ (homMatrix (shiftClosure A) Z Z).G step) (d : (homMatrix (shiftClosure A) Z Z).d W + FiniteFamily.compLinear (shiftClosure A) Z Z Z W W = 0)
        (h : ∀ i j : Fin Z.count, i ≤ j→ W (i, j) = 0),
    ∃ (x : HullObj A) (k : (shiftClosure A).Obj) (f : (hull A).homComplex x (shiftedGenerator k)),
     x.obj.count < Z.count ∧ Nonempty (ExtensionData (hull A) x (shiftedGenerator k) (show TriangularTwist (shiftClosure A) from ⟨⟨Z, W, q, d⟩, h⟩) f) from
   open' z.obj e z.twist z.degree z.maurer_cartan z.triangular
  intro t n

  obtain ⟨x, k, i⟩ : ∃ x k, t = FiniteFamily.append x (additiveHull.singleton _ k) := by
    rcases t with ⟨f, w⟩; cases f
    · contradiction
    · obtain ⟨x, k, -, e⟩ := FiniteFamily.exists_append_singleton w; exact ⟨_, _, e⟩
  subst t; intro W q d hu
  obtain ⟨f, v⟩ := extension_append x k W q d hu
  exact ⟨TriangularTwist.truncation x k W q d hu, k, f, by exact x.count.lt_add_one, v⟩

private theorem unit_eq_zero_of_empty {x : HullObj A} (h : x.obj.count = 0) :
    (hull A).unit x = 0 := by
 apply funext; rintro ⟨i, -⟩; exact Fin.elim0 (h ▸ i)

theorem induction (P : (hull A).Obj → Prop)
    (seed : ∀ a, P ((ι A).obj a))
    (empty : ∀ x, (hull A).unit x = 0 → P x)
    (step1 : ∀ x k z f, ExtensionData (hull A) x k z f → P x → P k → P z)
    (echo : ∀ x y d, ShiftIso (hull A) x y d → P x → P y)
    (x : (hull A).Obj) : P x := by
  suffices enough :
      ∀ (n : ℕ) (x : TriangularTwist (shiftClosure A)), x.obj.count = n→P x from enough _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z e
    by_cases h : z.obj.count = 0; exact empty z (unit_eq_zero_of_empty h)
    obtain ⟨x, k, f, m, ⟨W⟩⟩ := exists_shorter_extension z h
    obtain ⟨K⟩ := generator_shift (show ShiftedObj A from k)
    exact step1 x (shiftedGenerator k) z f W (ih _ (lt_of_lt_of_eq m e) _ rfl)
      (echo _ (shiftedGenerator k) _ K (seed _))

end Generation

end hull

end

end OAI.CategoryTheory.DGCat.TwistedComplex
