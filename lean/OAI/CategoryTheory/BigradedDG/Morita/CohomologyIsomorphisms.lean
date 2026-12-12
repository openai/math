import OAI.CategoryTheory.DG.DGCat.Limits
import OAI.CategoryTheory.DGCat.PerfectHull

/-!
Isomorphisms in degree zero transport morphisms and module actions in all degrees.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open DGCat.TwistedComplex.CountableHull

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f : I → J} {i j k : I}
variable {S T : BundledCategory} {x y z : S} {d e : Degree}

namespace CohomologyIso

def refl (A : IndexedCategory I) (i) : CohomologyIso A i i :=
  ⟨_, A.one_degree i, _, A.one_degree i, id_cohomComp _, id_cohomComp _⟩

def symm (p : CohomologyIso A i j) : CohomologyIso A j i :=
  ⟨_, p.inv_degree, _, p.degree, p.inverse_laws.2, p.inverse_laws.1⟩

def trans (p : CohomologyIso A i j) (q : CohomologyIso A j k) : CohomologyIso A i k :=
  ⟨_, zero_add (0 : Degree) ▸ q.degree.mul p.degree, _, zero_add (0 : Degree) ▸ p.inv_degree.mul
      q.inv_degree,
    by rw [cohomComp_assoc, ← cohomComp_assoc p.val, p.inverse_laws.1, id_cohomComp, q.inverse_laws.1],
    by rw [cohomComp_assoc, ← cohomComp_assoc q.inv, q.inverse_laws.2, id_cohomComp, p.inverse_laws.2]⟩

def map (F : QuasiFunctor A B f) (p : CohomologyIso A i j) : CohomologyIso B (f i) (f j) :=
  ⟨_, F.mapCohomology.map_degree p.degree, _, F.mapCohomology.map_degree p.inv_degree, by rw [←F.mapCohomology_mul,p.inverse_laws.1,F.mapCohomology_one],
    by rw [←F.mapCohomology_mul,p.inverse_laws.2,F.mapCohomology_one]⟩

def lift {F : QuasiFunctor A B f} (ff : F.FullyFaithful) (p : CohomologyIso B (f i) (f j)) :
    CohomologyIso A i j :=
  ⟨_, (F.mapCohomology.inv (ff i j)).map_degree p.degree, _,
      (F.mapCohomology.inv (ff j i)).map_degree p.inv_degree,
    (ff j j).1
      (by rw [F.mapCohomology_mul, F.mapCohomology_one, CohomologyMap.apply_inv, CohomologyMap.apply_inv, p.inverse_laws.1]),
    (ff i i).1 (by rw [F.mapCohomology_mul,F.mapCohomology_one,CohomologyMap.apply_inv,CohomologyMap.apply_inv,p.inverse_laws.2])⟩

def change (p : CohomologyIso A i j) : A.bundled.ShiftedIso i j 0 :=
  ⟨_, p.inv, p.degree, neg_zero (G := Degree) ▸ p.inv_degree, p.inverse_laws⟩

def retract (p : CohomologyIso A i j) : A.bundled.Retract i j :=
  ⟨_, _, p.degree, p.inv_degree, p.inverse_laws.2⟩

theorem isIsomorphic (p : CohomologyIso A i j) : A.bundled.Isomorphic i j := ⟨p⟩

end CohomologyIso

namespace BundledCategory
namespace Isomorphic

lemma refl (S : BundledCategory) (x) : S.Isomorphic x x := ⟨CohomologyIso.refl _ _⟩

lemma symm (h : S.Isomorphic x y) : S.Isomorphic y x := ⟨h.some.symm⟩

lemma trans (h : S.Isomorphic x y) (k : S.Isomorphic y z) : S.Isomorphic x z :=
  ⟨h.some.trans k.some⟩

lemma map (F : S ⥤ₕ T) (h : S.Isomorphic x y) : T.Isomorphic (F.obj x) (F.obj y) :=
  ⟨h.some.map F.underlying⟩

lemma lift {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful)
    (h : T.Isomorphic (F.obj x) (F.obj y)) : S.Isomorphic x y :=
  ⟨h.some.lift ff⟩

end Isomorphic
namespace ShiftedIso

def refl (S : BundledCategory) (x) : S.ShiftedIso x x 0 := (CohomologyIso.refl _ x).change

def iso (p : S.ShiftedIso x y 0) : S.Iso x y :=
  ⟨_, p.gr, p.inv, by simpa using p.grInv, p.cancel⟩

def symm (p : S.ShiftedIso x y d) : S.ShiftedIso y x (-d) :=
  ⟨_, p.val, p.grInv, by simpa using p.gr, p.cancel.2, p.cancel.1⟩

def trans (p : S.ShiftedIso x y d) (q : S.ShiftedIso y z e) : S.ShiftedIso x z (e+d) :=
  ⟨_, p.inv ⋄ q.inv, q.gr.mul p.gr,
    by rw [neg_add_rev]; exact p.grInv.mul q.grInv,
    by rw [cohomComp_assoc, ← cohomComp_assoc p.val, p.cancel.1, id_cohomComp, q.cancel.1],
    by rw [cohomComp_assoc, ← cohomComp_assoc q.inv, q.cancel.2, id_cohomComp, p.cancel.2]⟩

def compare (p : S.ShiftedIso x y d) (q : S.ShiftedIso x z d) : S.Iso y z :=
  iso (add_neg_cancel d ▸ p.symm.trans q)

def map (F : S ⥤ₕ T) (p : S.ShiftedIso x y d) : T.ShiftedIso (F.obj x) (F.obj y) d :=
  ⟨_, _, F.underlying.mapCohomology.map_degree p.gr, F.underlying.mapCohomology.map_degree p.grInv,
    by rw [←F.underlying.mapCohomology_mul,p.cancel.1,F.underlying.mapCohomology_one],
    by rw [←F.underlying.mapCohomology_mul,p.cancel.2,F.underlying.mapCohomology_one]⟩

def lift {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful) (p : T.ShiftedIso (F.obj x) (F.obj y) d) :
    S.ShiftedIso x y d :=
  ⟨_, _, (F.underlying.mapCohomology.inv (ff x y)).map_degree p.gr,
      (F.underlying.mapCohomology.inv (ff y x)).map_degree p.grInv,
    (ff y y).1
      (by rw [F.underlying.mapCohomology_mul, F.underlying.mapCohomology_one, CohomologyMap.apply_inv, CohomologyMap.apply_inv, p.cancel.1]),
    (ff x x).1 (by rw [F.underlying.mapCohomology_mul,F.underlying.mapCohomology_one,CohomologyMap.apply_inv,CohomologyMap.apply_inv,p.cancel.2])⟩

end ShiftedIso
namespace Retract

def refl (S : BundledCategory) (x) : S.Retract x x := (CohomologyIso.refl _ x).retract

def trans (p : S.Retract x y) (q : S.Retract y z) : S.Retract x z :=
  ⟨q.inl ⋄ p.inl, p.out ⋄ q.out,
    by simpa using q.deg_inl.mul p.deg_inl, by simpa using p.deg_out.mul q.deg_out,
    by rw [cohomComp_assoc, ← cohomComp_assoc q.out, q.id, id_cohomComp, p.id]⟩

def map (F : S ⥤ₕ T) (p : S.Retract x y) : T.Retract (F.obj x) (F.obj y) :=
  ⟨_, _, F.underlying.mapCohomology.map_degree p.deg_inl, F.underlying.mapCohomology.map_degree
      p.deg_out, by rw [←F.underlying.mapCohomology_mul, p.id, F.underlying.mapCohomology_one]⟩

def lift {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful) (p : T.Retract (F.obj x) (F.obj y)) :
    S.Retract x y :=
  ⟨_, _, (F.underlying.mapCohomology.inv (ff x y)).map_degree p.deg_inl,
      (F.underlying.mapCohomology.inv (ff y x)).map_degree p.deg_out,
    (ff x x).1 (by rw [F.underlying.mapCohomology_mul,F.underlying.mapCohomology_one,CohomologyMap.apply_inv,CohomologyMap.apply_inv,p.id])⟩

def idem (p : S.Retract x y) : S.cohomology y y := p.inl ⋄ p.out

theorem gr_idem (p : S.Retract x y) : Homogeneous 0 p.idem := by
  simpa [idem] using p.deg_inl.mul p.deg_out

theorem mul_idem (p : S.Retract x y) : p.idem ⋄ p.idem = p.idem := by
  rw [idem, cohomComp_assoc, ← cohomComp_assoc p.out, p.id, id_cohomComp]

def compare (p : S.Retract x y) (q : S.Retract z y) (h : p.idem = q.idem) : S.Iso x z :=
  ⟨q.out ⋄ p.inl, by simpa using q.deg_out.mul p.deg_inl, p.out ⋄ q.inl,
    by simpa using p.deg_out.mul q.deg_inl,
    by
      unfold idem at h
      rw [cohomComp_assoc, ← cohomComp_assoc p.inl, h, cohomComp_assoc q.inl, q.id, cohomComp_id,
          q.id],
    by
      unfold idem at h
      rw [cohomComp_assoc, ← cohomComp_assoc q.inl, ← h, cohomComp_assoc p.inl, p.id, cohomComp_id, p.id]⟩

end Retract

def zeroIso (hx : S.one x = 0) (hy : S.one y = 0) : S.Iso x y :=
  ⟨0, .zero, 0, .zero, by rw [map_zero]; exact hy.symm, by rw [map_zero]; exact hx.symm⟩

theorem QuasiFunctor.zero (F : S ⥤ₕ T) (hx : S.one x = 0) : T.one (F.obj x) = 0 :=
  (F.underlying.mapCohomology_one x).symm.trans <| (congrArg F.mapCohomology hx).trans (map_zero _)

/-- Closure under shifts, retracts and cones. -/
inductive Thick (S : BundledCategory) (P : S → Prop) : S → Prop
| of {x : S} : P x → Thick S P x
| zero {x : S} : S.one x = 0 → Thick S P x
| shift {x y : S} {d : Degree} : S.ShiftedIso x y d → Thick S P x → Thick S P y
| retract {x y : S} : S.Retract x y → Thick S P y → Thick S P x
| cone {x y z : S} : S.FormsTriangle x y z → Thick S P x → Thick S P y → Thick S P z

lemma Thick.isomorphic {P} (h : S.Thick P x) (e : S.Isomorphic x y) : S.Thick P y :=
  .retract e.symm.some.retract h

lemma Thick.bind {P Q} (h : S.Thick P x) (f : ∀ x, P x → S.Thick Q x) : S.Thick Q x := by
  induction h with
  | of h => exact f _ h
  | zero h => exact .zero h
  | shift c _ ih => exact .shift c ih
  | retract c _ ih => exact .retract c ih
  | cone t _ _ ih jh => exact .cone t ih jh

def perf (S : BundledCategory) : BundledCategory := (perfectHull S.dgCategory).bundled

/-- Forward injection, as a strict dg functor. -/
def inject (S : BundledCategory) : S ⥤₀ S.perf := perfectHull.inclusion S.dgCategory

end BundledCategory

variable (F : DGFunctor A B)

theorem toQuasiFunctor_fullyFaithful_iff :
    (toQuasiFunctor F).FullyFaithful ↔ ∀ i j, (F.map i j).QuasiIso := by
  unfold QuasiFunctor.FullyFaithful
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  rw [quasi_iff_total, ← funext (toQuasiFunctor_cohomology F i j)]

open Function

def chainIsoOfBijective {X Y : Cochain} (p : Hom X Y) (h : Bijective p) : Iso X.cx Y.cx := by
 let e := LinearEquiv.ofBijective p.map h
 have l : ∀ x, p (e.symm x) = x := e.apply_symm_apply
 refine ⟨p, {
   map := e.symm
   preservesDegree := ?_
   comm := ?_ }, e.symm_apply_apply, e.apply_symm_apply⟩
 · intro i x hx
   change e.symm x ∈ _
   apply X.cx.mem_component.mpr
   apply h.injective
   have ki : ∀ r i, p (X.cx.proj i r) = Y.cx.proj i (p r) :=
     fun _ _ => X.cx.map_proj _ _ (fun _ _ w => p.preservesDegree w) _ _
   rw [ki, l, Y.cx.mem_component.mp hx]
 · intro x
   apply h.injective
   change p (e.symm (Y.d x)) = p (X.d (e.symm x))
   rw [l, CochainMap.commute_d, l]

lemma bijective_quasi {X Y : Cochain} (p : Hom X Y) (h : Bijective p) : p.QuasiIso :=
 (chainIsoOfBijective p h).quasiIso

lemma BundledCategory.inject_fullyFaithful (S : BundledCategory) :
    (toQuasiFunctor S.inject).FullyFaithful :=
  (toQuasiFunctor_fullyFaithful_iff _).mpr fun i j =>
    bijective_quasi _ (perfectHull.fullyFaithful_inclusion S.dgCategory i j)

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! Groupoid calculations with `CohomologyIso` and squares of arrows. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
variable {x x' x'' y y' y'' z z' w : I}

section groupoid

variable (p : CohomologyIso A x y) (q : CohomologyIso A y z) (r : CohomologyIso A z w)

lemma refl_val (A : IndexedCategory I) (x) : (refl A x).val = A.one x := rfl

lemma symm_val : p.symm.val = p.inv := rfl

lemma trans_val : (p.trans q).val = q.val ⋄ p.val := rfl

lemma val_inv : p.val ⋄ p.inv = A.one _ := p.inverse_laws.1

lemma inv_val : p.inv ⋄ p.val = A.one _ := p.inverse_laws.2

lemma val_inv_mul (a : A.cohomHom z y) : p.val ⋄ p.inv ⋄ a = a := by
  rw [← cohomComp_assoc, val_inv, id_cohomComp]

lemma inv_val_mul (a : A.cohomHom z x) : p.inv ⋄ p.val ⋄ a = a := by
  rw [← cohomComp_assoc, inv_val, id_cohomComp]

lemma cancel_val_left (a b : A.cohomHom z x) :
    p.val ⋄ a = p.val ⋄ b ↔ a = b :=
  (show LeftInverse (fun u => p.inv ⋄ u) (fun v => p.val ⋄ v) from
    p.inv_val_mul).injective.eq_iff

lemma cancel_val_right (a b : A.cohomHom y z) :
    a ⋄ p.val = b ⋄ p.val ↔ a = b := by
  have h : LeftInverse (fun u => u ⋄ p.inv) (fun v : A.cohomHom y z => v ⋄ p.val) :=
    fun _ => by dsimp only; rw [cohomComp_assoc,val_inv,cohomComp_id]
  exact h.injective.eq_iff

lemma unique {p q : CohomologyIso A x y} (h : p.val = q.val) : p = q := by
  have e : p.inv = q.inv := (p.cancel_val_left ..).mp (by rw [val_inv, h, val_inv])
  cases p
  cases q
  cases h
  cases e
  rfl

lemma val_inj {p q : CohomologyIso A x y} : p.val = q.val ↔ p = q :=
  ⟨unique, congrArg _⟩

lemma refl_trans : (refl A x).trans p = p := unique (cohomComp_id _)

lemma trans_refl : p.trans (refl A y) = p := unique (id_cohomComp _)

lemma trans_symm : p.trans p.symm = refl A x := unique p.inv_val

lemma symm_trans : p.symm.trans p = refl A y := unique p.val_inv

lemma symm_refl (A : IndexedCategory I) (x) : (refl A x).symm = refl A x := rfl

lemma symm_trans_pair : (p.trans q).symm = q.symm.trans p.symm := rfl

lemma assoc : (p.trans q).trans r = p.trans (q.trans r) :=
  unique (cohomComp_assoc ..).symm

lemma trans_symm_trans (s : CohomologyIso A x z) : p.trans (p.symm.trans s) = s := by
  rw [← assoc, trans_symm, refl_trans]

lemma symm_trans_trans : p.symm.trans (p.trans q) = q := by
  rw [← assoc, symm_trans, refl_trans]

lemma cancel_left (a b : CohomologyIso A y z) : p.trans a = p.trans b ↔ a = b := by
  rw [← val_inj, trans_val, trans_val, cancel_val_right, val_inj]

lemma cancel_right (a b : CohomologyIso A z x) : a.trans p = b.trans p ↔ a = b := by
  rw [← val_inj, trans_val, trans_val, cancel_val_left, val_inj]

end groupoid

/-- Total H arrows commute with isos p,q. -/
def Square (p : CohomologyIso A x x') (q : CohomologyIso A y y')
    (a : A.cohomHom x y) (b : A.cohomHom x' y') :=
  q.val ⋄ a = b ⋄ p.val

namespace Square
variable {p : CohomologyIso A x x'} {q : CohomologyIso A y y'}
variable {a : A.cohomHom x y} {b : A.cohomHom x' y'}

lemma eqn (h : Square p q a b) : q.val ⋄ a = b ⋄ p.val := h

lemma refl (a : A.cohomHom x y) : Square (.refl A x) (.refl A y) a a := by
  rw [Square, refl_val, refl_val, id_cohomComp, cohomComp_id]

lemma symm (h : Square p q a b) : Square p.symm q.symm b a := by
  rw [Square, symm_val, symm_val, ← q.cancel_val_left, val_inv_mul,
    ← cohomComp_assoc, h.eqn, cohomComp_assoc, val_inv, cohomComp_id]

lemma trans {p' : CohomologyIso A x' x''} {q' : CohomologyIso A y' y''} {c}
    (h : Square p q a b) (k : Square p' q' b c) :
    Square (p.trans p') (q.trans q') a c := by
  rw [Square, trans_val, trans_val, cohomComp_assoc, h.eqn, ← cohomComp_assoc, k.eqn,
      cohomComp_assoc]

lemma mul {r : CohomologyIso A z z'} {c d} (k : Square q r c d) (h : Square p q a b) :
    Square p r (c ⋄ a) (d ⋄ b) := by
  rw [Square, ← cohomComp_assoc, k.eqn, cohomComp_assoc, h.eqn, cohomComp_assoc]

lemma one (p : CohomologyIso A x x') : Square p p (A.one x) (A.one x') := by
  rw [Square, cohomComp_id, id_cohomComp]

lemma unique {c} (h : Square p q a b) (k : Square p q a c) : b = c :=
  (p.cancel_val_right ..).mp (h.eqn.symm.trans k.eqn)

end Square

/-- Criterion for square on iso arrows. -/
lemma square_val (p : CohomologyIso A x x') (q : CohomologyIso A y y')
    (a : CohomologyIso A x y) (b : CohomologyIso A x' y') :
    Square p q a.val b.val ↔ a.trans q = p.trans b :=
  val_inj (p := a.trans q) (q := p.trans b)

lemma square_refl (a b : A.cohomHom x y) :
    Square (.refl A x) (.refl A y) a b ↔ a = b := by
  rw [Square, refl_val, refl_val, id_cohomComp, cohomComp_id]

section twist
variable (p : CohomologyIso A x x') (q : CohomologyIso A y y')

def transportHom : CohomologyMap (A.homComplex x y) (A.homComplex x' y') :=
  .comp (.atLeft (A.compPair ..) q.degree) (.atRight (A.compPair ..) p.inv_degree)

lemma transportHom_apply (a) : p.transportHom q a = q.val ⋄ a ⋄ p.inv := rfl

lemma transportHom_square (a) : Square p q a (p.transportHom q a) := by
  rw [Square, transportHom_apply, cohomComp_assoc, cohomComp_assoc, inv_val, cohomComp_id]

lemma transportHom_eq (a b) : p.transportHom q a = b ↔ Square p q a b :=
  ⟨fun h => h ▸ transportHom_square .., (transportHom_square ..).unique⟩

lemma transportHom_mul (r : CohomologyIso A z z') (b a) :
    p.transportHom r (b ⋄ a) = q.transportHom r b ⋄ p.transportHom q a :=
  (transportHom_eq ..).mpr ((transportHom_square ..).mul (transportHom_square ..))

lemma transportHom_one : p.transportHom p (A.one x) = A.one x' :=
  (transportHom_eq ..).mpr (.one _)

lemma transportHom_bijective : Bijective (p.transportHom q) := by
  rw [bijective_iff_has_inverse]
  exact ⟨p.symm.transportHom q.symm,
    fun _ => (transportHom_eq ..).mpr (transportHom_square ..).symm,
    fun _ => (transportHom_eq ..).mpr (transportHom_square p.symm q.symm _).symm⟩

variable {p q} {a : A.cohomHom x y} {b : A.cohomHom x' y'}

lemma Square.transportHom (h : Square p q a b) : p.transportHom q a = b :=
  (transportHom_eq ..).mpr h

lemma Square.degree (h : Square p q a b) {d} (ha : Homogeneous d a) : Homogeneous d b := by
  rw [← h.transportHom]
  exact (p.transportHom q).map_degree ha

lemma Square.zero_iff (h : Square p q a b) : a = 0 ↔ b = 0 := by
  rw [← h.transportHom, ← (p.transportHom_bijective q).injective.eq_iff, map_zero]

end twist

section map
variable {f : I → J} (F : QuasiFunctor A B f)

lemma map_val (p : CohomologyIso A x y) : (p.map F).val = F.mapCohomology p.val := rfl

lemma Square.map {p : CohomologyIso A x x'} {q : CohomologyIso A y y'} {a b}
    (h : Square p q a b) :
    Square (p.map F) (q.map F) (F.mapCohomology a) (F.mapCohomology b) := by
  rw [Square, map_val, map_val, ← F.mapCohomology_mul, h.eqn, F.mapCohomology_mul]

end map

section Outer

private lemma tensor_move {X Y Z W X' Y' : Cochain}
    (p : Pairing X Z X') (q : Pairing Y W Y') (x y z w)
    (gr : Homogeneous 0 y ∨ Homogeneous 0 z) :
    (Tensor.pair p q).H.e (crossProduct x y) (crossProduct z w) =
      crossProduct (p.H.e x z) (q.H.e y w) := by
  obtain ⟨a, _, rfl⟩ := X.surj x
  obtain ⟨d, _, rfl⟩ := W.surj w
  rcases gr with gy|gz
  · obtain ⟨c, hc, rfl⟩ := Z.surj z
    rw [← gy.representative.class_eq]
    simp only [crossProduct, Pairing.H_cl]
    apply Cochain.cl_congr
    clear hc; induction c using Z.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [Tensor.pair_eq _ _ gy.representative.degree h, zero_koszulSign, one_smul]
  · obtain ⟨b, hc, rfl⟩ := Y.surj y
    rw [← gz.representative.class_eq]
    simp only [crossProduct, Pairing.H_cl]
    apply Cochain.cl_congr
    clear hc; induction b using Y.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [Tensor.pair_eq _ _ h gz.representative.degree, koszulSign_zero, one_smul]

variable {i i' j j' k : J}

lemma tensor_mul (a : A.cohomHom y z) (b : B.cohomHom j k) (c : A.cohomHom x y) (d : B.cohomHom i j)
    (h : Homogeneous 0 b ∨ Homogeneous 0 c) :
    ((A ⊠ B).mul (i := (x, i)) (j := (y, j)) (k := (z, k)))
      (crossProduct a b) (crossProduct c d) = crossProduct (a ⋄ c) (b ⋄ d) :=
  tensor_move (A.compPair ..) (B.compPair ..) _ _ _ _ h

lemma tensor_one (x i) : crossProduct (A.one x) (B.one i) = (A ⊠ B).one (x, i) := rfl

def tensor (p : CohomologyIso A x y) (q : CohomologyIso B i j) :
    CohomologyIso (A ⊠ B) (x, i) (y, j) where
  val := crossProduct p.val q.val
  degree := p.degree.crossProduct_zero q.degree
  inv := crossProduct p.inv q.inv
  inv_degree := p.inv_degree.crossProduct_zero q.inv_degree
  inverse_laws := ⟨by rw [tensor_mul _ _ _ _ (.inl q.degree),val_inv,val_inv,tensor_one],
    by rw [tensor_mul _ _ _ _ (.inl q.inv_degree),inv_val,inv_val,tensor_one]⟩

variable (p : CohomologyIso A x y) (q : CohomologyIso B i j)

lemma tensor_val : (p.tensor q).val = crossProduct p.val q.val := rfl

lemma tensor_refl (x i) : (refl A x).tensor (refl B i) = .refl (A ⊠ B) (x, i) := rfl

lemma tensor_trans (p' : CohomologyIso A y z) (q' : CohomologyIso B j k) :
    (p.trans p').tensor (q.trans q') = (p.tensor q).trans (p'.tensor q') :=
  unique (tensor_mul p'.val q'.val p.val q.val (.inl q'.degree)).symm

set_option backward.isDefEq.respectTransparency false in
lemma Square.tensor {r : CohomologyIso A x x'} {s : CohomologyIso A y y'}
    {u : CohomologyIso B i i'} {v : CohomologyIso B j j'} {a b c d}
    (h : Square r s a c) (k : Square u v b d) :
    Square (r.tensor u) (s.tensor v) (crossProduct a b) (crossProduct c d) := by
  rw [Square, tensor_val, tensor_val, tensor_mul _ _ _ _ (.inl v.degree),
      tensor_mul _ _ _ _ (.inr r.degree), h.eqn, k.eqn]

end Outer

open BundledCategory.StrictFunctor
variable {S T U : BundledCategory} {i j k i' j' : S}

section rigid
variable (F : S ⥤₀ T)

lemma mapFunctor_cohomology (a : S.cohomology i j) :
    (Morita.toQuasiFunctor F).mapCohomology a = mapCohomology F a :=
  toQuasiFunctor_cohomology ..

lemma mapFunctor_one (i) : mapCohomology F (S.one i) = T.one (F.obj i) := by
  rw [← mapFunctor_cohomology, QuasiFunctor.mapCohomology_one]

lemma mapFunctor_mul (a : S.cohomology j k) (b : S.cohomology i j) :
    mapCohomology F (a ⋄ b) = mapCohomology F a ⋄ mapCohomology F b := by
  rw [← mapFunctor_cohomology, QuasiFunctor.mapCohomology_mul, mapFunctor_cohomology,
      mapFunctor_cohomology]

def mapFunctor (p : S.Iso i j) : T.Iso (F.obj i) (F.obj j) where
  val := mapCohomology F p.val
  inv := mapCohomology F p.inv
  degree := (mapCohomology F).map_degree p.degree
  inv_degree := (mapCohomology F).map_degree p.inv_degree
  inverse_laws :=
    ⟨by rw [← mapFunctor_mul,val_inv]; exact mapFunctor_one ..,
     by rw [← mapFunctor_mul,inv_val]; exact mapFunctor_one ..⟩

variable (p : S.Iso i j)

lemma mapFunctor_val : (p.mapFunctor F).val = mapCohomology F p.val := rfl

lemma mapFunctor_refl (i) : (refl S.underlying i).mapFunctor F = .refl T.underlying (F.obj i) :=
  unique (mapFunctor_one ..)

lemma mapFunctor_trans (q : S.Iso j k) :
    (p.trans q).mapFunctor F = (p.mapFunctor F).trans (q.mapFunctor F) :=
  unique (mapFunctor_mul ..)

lemma Square.mapFunctor {r : S.Iso i i'} {s : S.Iso j j'} {a b}
    (e : Square r s a b) :
    Square (r.mapFunctor F) (s.mapFunctor F) (mapCohomology F a) (mapCohomology F b) := by
  rw [Square, mapFunctor_val, mapFunctor_val, ← mapFunctor_mul, e.eqn, mapFunctor_mul]

end rigid

variable (F : S.tensorProduct T ⥤₀ U)
variable {l m n l' m' : T}
variable (p : S.Iso i j) (q : T.Iso l m)

def onPair : U.Iso (F.obj (i, l)) (F.obj (j, m)) :=
  (p.tensor q).mapFunctor F

lemma onPair_refl (i l) :
    onPair F (.refl S.underlying i) (.refl T.underlying l) = .refl U.underlying (F.obj (i, l)) :=
  mapFunctor_refl ..

lemma onPair_trans (p' : S.Iso j k) (q' : T.Iso m n) :
    onPair F (p.trans p') (q.trans q') =
      (onPair F p q).trans (onPair F p' q') := by
  unfold onPair
  rw [tensor_trans, mapFunctor_trans]

lemma Square.onPair {r : S.Iso i i'} {s : S.Iso j j'}
    {u : T.Iso l l'} {v : T.Iso m m'} {a b c d}
    (h : Square r s a c) (k : Square u v b d) :
    Square (onPair F r u) (onPair F s v) (mapCohomology₂ F a b) (mapCohomology₂ F c d) :=
  (h.tensor k).mapFunctor F

end

end OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-- Package endpoints with a morphism. -/
structure BundledHom (S : BundledCategory) where
  src : S
  tgt : S
  val : S.cohomology src tgt

variable {S T U : BundledCategory}

namespace BundledHom

abbrev ofHom {x y : S} (f : S.cohomology x y) : BundledHom S := ⟨x, y, f⟩

def id (x : S) : BundledHom S := ofHom (S.one x)

lemma ofHom_inj {x y : S} {f g : S.cohomology x y}
    (e : ofHom f = ofHom g) : f = g := by cases e; rfl

end BundledHom

namespace QuasiFunctor

/-- Action on lines. -/
def mapBundledHom (F : S ⥤ₕ T) (x : BundledHom S) : BundledHom T :=
  BundledHom.ofHom (F.mapCohomology x.val)

lemma mapBundledHom_id (F : S ⥤ₕ T) (x : S) :
    F.mapBundledHom (BundledHom.id x) = BundledHom.id (F.obj x) :=
  congrArg BundledHom.ofHom (F.underlying.mapCohomology_one _)

end QuasiFunctor

structure Binary (S T U : BundledCategory) where
  obj : S → T → U
  arrow : Morita.QuasiFunctor (S.underlying ⊠ T.underlying) U.underlying (Function.uncurry obj)

abbrev QuasiFunctor.binary (f : S.tensorProduct T ⥤ₕ U) : Binary S T U :=
  ⟨fun x y => f.obj (x, y), f.underlying⟩

namespace Binary

instance : CoeFun (Binary S T U) (fun _ => S → T → U) := ⟨obj⟩

variable (b : Binary S T U)

abbrev op : S.tensorProduct T ⥤ₕ U := ⟨_, b.arrow⟩

variable {x x' x'' : S} {y y' y'' : T}

def map (f : S.cohomology x x') (g : T.cohomology y y') :
    U.cohomology (b x y) (b x' y') := b.arrow.mapCohomology₂ f g

def mapBundledHom (f : BundledHom S) (g : BundledHom T) : BundledHom U :=
  BundledHom.ofHom (b.map f.val g.val)

lemma map_one (x : S) (y : T) :
    b.map (S.one x) (T.one y) = U.one _ :=
  b.arrow.mapCohomology_one (x, y)

lemma mapBundledHom_id (x : S) (y : T) :
    b.mapBundledHom (BundledHom.id x) (BundledHom.id y) = BundledHom.id (b x y) :=
  congrArg BundledHom.ofHom (b.map_one x y)

lemma map_comp (f : S.cohomology x' x'') (f' : S.cohomology x x')
    (g : T.cohomology y' y'') (g' : T.cohomology y y') (mid : Homogeneous 0 g ∨ Homogeneous 0 f') :
    b.map (f ⋄ f') (g ⋄ g') = b.map f g ⋄ b.map f' g' := by
  exact (congrArg (b.arrow.mapCohomology (i := (x, y)) (i' := (x'', y'')))
    (CohomologyIso.tensor_mul f g f' g' mid).symm).trans
    (b.arrow.mapCohomology_mul (i := (x, y)) (i' := (x', y')) (i'' := (x'', y''))
      (crossProduct f g) (crossProduct f' g'))

lemma gr {i j} {f : S.cohomology x x'} {g : T.cohomology y y'}
    (p : Homogeneous i f) (q : Homogeneous j g) : Homogeneous (i+j) (b.map f g) :=
  b.arrow.mapCohomology.map_degree (p.crossProduct q)

lemma gr₀ {f : S.cohomology x x'} {g : T.cohomology y y'}
    (p : Homogeneous 0 f) (q : Homogeneous 0 g) : Homogeneous 0 (b.map f g) :=
  zero_add (0 : Degree) ▸ b.gr p q

def iso (f : S.Iso x x') (g : T.Iso y y') : U.Iso (b x y) (b x' y') :=
  (f.tensor g).map b.arrow

lemma isomorphic (f : S.Isomorphic x x') (g : T.Isomorphic y y') :
    U.Isomorphic (b x y) (b x' y') := ⟨b.iso f.some g.some⟩

def retract (f : S.Retract x x') (g : T.Retract y y') :
    U.Retract (b x y) (b x' y') where
  inl := b.map f.inl g.inl
  out := b.map f.out g.out
  deg_inl := b.gr₀ f.deg_inl g.deg_inl
  deg_out := b.gr₀ f.deg_out g.deg_out
  id := by rw [← b.map_comp _ _ _ _ (.inl g.deg_out), f.id, g.id, b.map_one]

open DGCat

/-- The unary operation b(x,-), induced by precomposing with a strict inclusion in the external
product. -/
def fixLeft (x : S) : T ⥤₀ S.tensorProduct T :=
  ((S.underlying.scalar x).tensor (.id _)).comp (.leftUnitorInv T.dgCategory)

def fixRight (y : T) : S ⥤₀ S.tensorProduct T :=
  ((DGFunctor.id S.dgCategory).tensor (T.underlying.scalar y)).comp (.rightUnitorInv S.dgCategory)

def left (x : S) : T ⥤ₕ U := ⟨b x, (toQuasiFunctor (fixLeft x)).compose b.arrow⟩

def right (y : T) : S ⥤ₕ U := ⟨fun x => b x y, (toQuasiFunctor (fixRight y)).compose b.arrow⟩

open DGCat.TensorUnit

lemma fixRight_arrow_h (y : T) (f : S.cohomology x x') :
    (toQuasiFunctor (fixRight y)).mapCohomology f = crossProduct f (T.one y) := by
  rw [toQuasiFunctor_cohomology]
  obtain ⟨z, hz, rfl⟩ := (S.homComplex x x').surj f
  apply Cochain.cl_congr
  change (((DGFunctor.id S.dgCategory).tensor (T.underlying.scalar y)).map (x, ()) (x', ()))
    ((rightUnitorIso _).inv z) = _
  rw [rightUnitor_inv]
  exact (DGFunctor.tensor_apply (DGFunctor.id S.dgCategory) (T.underlying.scalar y) (x, ()) (x', ())
    z (scalarAlgebra.id ())).trans (congrArg
      (fun q => (product (S.homComplex x x') (T.homComplex y y)).e z q) ((T.underlying.scalar y).map_unit ()))

lemma right_h (y : T) (f : S.cohomology x x') :
    (b.right y).mapCohomology f = b.map f (T.one y) :=
  (QuasiFunctor.compose_h _ _ _).trans (congrArg _ (fixRight_arrow_h y f))

variable {V : BundledCategory}

def thenOp (k : U ⥤ₕ V) : Binary S T V where
  obj x y := k.obj (b x y)
  arrow := b.arrow.compose k.underlying

lemma thenOp_map (k : U ⥤ₕ V) (f : S.cohomology x x') (g : T.cohomology y y') :
    (b.thenOp k).map f g = k.mapCohomology (b.map f g) :=
  b.arrow.compose_h _ (i := (x, y)) (i' := (x', y')) (crossProduct f g)

lemma thenOp_mapBundledHom (k : U ⥤ₕ V) (f : BundledHom S) (g : BundledHom T) :
    (b.thenOp k).mapBundledHom f g = k.mapBundledHom (b.mapBundledHom f g) :=
  congrArg BundledHom.ofHom (b.thenOp_map k f.val g.val)

end Binary

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
