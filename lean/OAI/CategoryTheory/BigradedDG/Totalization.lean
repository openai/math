import OAI.CategoryTheory.BigradedDG.DirectSum
import OAI.CategoryTheory.BigradedDG.LayerFiltration

/-!
Totalize an ℕ-indexed family of cochain complexes with a differential lowering the index. The
resulting length filtration controls quasi-isomorphisms and interchange of two totalizations.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

/-- Levels numbered from zero, horizontal differential chain map. -/
structure DoubleComplex where
  lv : ℕ → Cochain
  bd : (n : ℕ) → Hom (lv (n+1)) (lv n)
  bd_bd : ∀ n x, bd n (bd (n+1) x) = 0

namespace DoubleComplex
variable (D : DoubleComplex)
open DirectSumComplex

def degreeShift (n : ℕ) : Degree := (-(n : ℤ), 0)

@[simp] lemma degreeShift_zero : degreeShift 0 = 0 := rfl

lemma degreeShift_succ (n) : degreeShift (n+1) = degreeShift n - step := by
  simp [degreeShift]; abel

def down : (n : ℕ) → D.lv n →ₗ[ℂ] Total D.lv
  | 0 => 0
  | n+1 => (put D.lv n).comp (D.bd n).map

@[simp] private lemma down_zero (x) : D.down 0 x = 0 := rfl

lemma down_succ (n x) : D.down (n+1) x = put D.lv n (D.bd n x) := rfl

def delta : Total D.lv →ₗ[ℂ] Total D.lv :=
  cases (fun n => D.down n + (-1 : ℂ)^n • (put D.lv n).comp (D.lv n).d)

lemma delta_put (n x) : D.delta (put D.lv n x) =
    D.down n x + (-1:ℂ)^n • put D.lv n ((D.lv n).d x) := by rw [delta,cases_put]; rfl

@[simp] lemma down_bd (n x) : D.down n (D.bd n x) = 0 := by
  cases n
  · rfl
  rw [down_succ, D.bd_bd, map_zero]

lemma delta_delta (t) : D.delta (D.delta t) = 0 := by
  induction t using DirectSumComplex.induction with
  | _zero => simp
  | _add => simp [*]
  | _put n x =>
    cases n with
    | zero => simp [D.delta_put]
    | succ =>
      rw [D.delta_put, D.down_succ, map_add, map_smul, D.delta_put, D.delta_put, D.down_succ]
      simp [CochainMap.commute_d, pow_succ]

def cx : Complex ℂ (Total D.lv) where
  toGrading := (design D.lv degreeShift).grading
  d := D.delta
  d_sq := D.delta_delta
  d_mem := by
    intro i x h
    let G := (design D.lv degreeShift).grading.component (i+step)
    refine DirectSumComplex.part _ _ (fun x => D.delta x ∈ G) (by simp)
      ?_ (fun _ _ hx hy => by rw [map_add]; exact G.add_mem hx hy) h
    intro n y hy
    rw [D.delta_put]
    refine G.add_mem ?_ (G.smul_mem _ ?_)
    · cases n with
      | zero => exact G.zero_mem
      | succ n =>
        have e := degree D.lv degreeShift ((D.bd n).preservesDegree hy)
        rw [degreeShift_succ, show i-(degreeShift n-step)+degreeShift n = i+step by abel] at e; exact e
    · have e := degree D.lv degreeShift ((D.lv n).cx.d_mem hy)
      rw [add_right_comm, sub_add_cancel] at e; exact e

def tot : Cochain := Cochain.bundle D.cx
/-- Inclusion of a length. -/
def inc (n) : D.lv n →ₗ[ℂ] D.tot := put D.lv n

lemma inc_G {i n x} (h : x ∈ (D.lv n).G i) : D.inc n x ∈ D.tot.G (i+degreeShift n) :=
  degree D.lv degreeShift h

lemma d_base (x) : D.tot.d (D.inc 0 x) = D.inc 0 ((D.lv 0).d x) := by
  change D.delta _ = DirectSumComplex.put _ _ _
  unfold inc
  exact (D.delta_put 0 x).trans (by simp)

lemma d_succ (n x) : D.tot.d (D.inc (n+1) x) =
    D.inc n (D.bd n x) + (-1 : ℂ)^(n+1) • D.inc (n+1) ((D.lv (n+1)).d x) :=
  D.delta_put ..

def base : Hom (D.lv 0) D.tot where
  map := D.inc 0
  preservesDegree i x h := by have e := D.inc_G h; rw [degreeShift_zero,add_zero] at e; exact e
  comm x := (D.d_base x).symm

@[simp] lemma base_apply (x) : D.base x = D.inc 0 x := rfl

lemma induction (p : D.tot → Prop) (_zero : p 0) (_inc : ∀ i x, p (D.inc i x))
    (_add : ∀ x y, p x → p y → p (x+y)) (x) : p x :=
  DirectSumComplex.induction p _zero _inc _add x

def caseL {R : Type} [AddCommGroup R] [Module ℂ R] (f : ∀ i, D.lv i →ₗ[ℂ] R) :
    D.tot →ₗ[ℂ] R := cases f

@[simp] lemma caseL_inc {R : Type} [AddCommGroup R] [Module ℂ R] (f : ∀ i, D.lv i →ₗ[ℂ] R)
    (n x) : D.caseL f (D.inc n x) = f n x := DirectSumComplex.cases_put ..

lemma hom_ext {W : Cochain} {f g : Hom D.tot W} (h : ∀ n x, f (D.inc n x) = g (D.inc n x)) :
    f = g := by
  apply CochainMap.eq_of_apply_eq; intro x
  induction x using D.induction with
  | _zero => simp
  | _inc => apply h
  | _add => simp [*]

lemma part {d} (p : D.tot → Prop) (z : p 0)
    (g : ∀ n x, x ∈ (D.lv n).G (d-degreeShift n) → p (D.inc n x)) (a : ∀ x y, p x → p y → p (x+y))
    {x} (h : x ∈ D.tot.G d) : p x :=
  DirectSumComplex.part D.lv degreeShift p z g a h

end DoubleComplex

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace DoubleComplex
variable (D : DoubleComplex) {X : Cochain}

def outer (f : ∀ n, D.lv n →ₗ[ℂ] X)
    (grade : ∀ n, ∀ ⦃i x⦄, x ∈ (D.lv n).G i → f n x ∈ X.G (i+degreeShift n))
    (base : ∀ x, X.d (f 0 x) = f 0 ((D.lv 0).d x))
    (step : ∀ n x, X.d (f (n+1) x) =
      f n (D.bd n x) + (-1 : ℂ)^(n+1) • f (n+1) ((D.lv (n+1)).d x)) :
    Hom D.tot X where
  map := D.caseL f
  preservesDegree i x h := D.part (d := i) (fun x => D.caseL f x ∈ X.G i) (by simp)
    (fun n _ hy => by
      rw [D.caseL_inc]
      have hh := grade n hy; rw [sub_add_cancel] at hh; exact hh)
    (fun _ _ a b => by rw [map_add]; exact (X.G _).add_mem a b) h
  comm x := by
    change D.caseL f (D.tot.d x) = X.d _
    induction x using D.induction with
    | _zero => simp
    | _add => simp [*]
    | _inc n x =>
      cases n with
      | zero => rw [D.d_base,D.caseL_inc,D.caseL_inc,base]
      | succ => rw [D.d_succ,map_add,map_smul,D.caseL_inc,D.caseL_inc,D.caseL_inc,step]

@[simp] lemma outer_inc (f : ∀ n, D.lv n →ₗ[ℂ] X) (grade base step n x) :
    D.outer f grade base step (D.inc n x) = f n x := D.caseL_inc _ _ _

structure Arrow (E : DoubleComplex) where
  f : ∀ n, Hom (D.lv n) (E.lv n)
  down : ∀ n x, E.bd n (f (n+1) x) = f n (D.bd n x)

namespace Arrow
variable {D E : DoubleComplex} (p : Arrow D E)

def onTot : Hom D.tot E.tot :=
  D.outer (fun n => (E.inc n).comp (p.f n).map)
    (@fun n _ _ h => E.inc_G ((p.f _).preservesDegree h))
    (fun
        x => by simp only [LinearMap.comp_apply, CochainMap.map_coe, E.d_base, CochainMap.commute_d])
    (fun n x => by simp only [LinearMap.comp_apply, CochainMap.map_coe, E.d_succ, p.down, CochainMap.commute_d])

@[simp] lemma onTot_inc (n x) : p.onTot (D.inc n x) = E.inc n (p.f n x) := by
  rw [onTot, outer_inc]; rfl

end Arrow

/-- Ignore positive lengths when horizontal boundaries map to zero. -/
def augmentL (f : Hom (D.lv 0) X) : ∀ n, D.lv n →ₗ[ℂ] X
  | 0 => f.map
  | _+1 => 0

@[simp] lemma aug_zero (f : Hom (D.lv 0) X) (x) : D.augmentL f 0 x = f x := rfl

@[simp] private lemma aug_succ (f : Hom (D.lv 0) X) (n x) : D.augmentL f (n+1) x = 0 := rfl

def augment (f : Hom (D.lv 0) X) (k : ∀ t, f (D.bd 0 t) = 0) : Hom D.tot X :=
  D.outer (D.augmentL f)
    (@fun n i y h => by
      cases n with
      | zero => rw [D.aug_zero,degreeShift_zero,add_zero]; exact f.preservesDegree h
      | succ => simp)
    (fun x => (f.comm _).symm)
    (fun n x => by cases n <;> simp [k])

lemma augment_inc (f : Hom (D.lv 0) X) (k n x) :
    D.augment f k (D.inc n x) = D.augmentL f n x := D.outer_inc ..

end DoubleComplex

end

end OAI.CategoryTheory.BigradedDG

/-! ## Exhaustive length filtration comparison -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable (D E : DoubleComplex)
namespace DoubleComplex

namespace Aux
variable {ι : Type} (A : ι → Cochain)

def atLevel (i : ι) : DirectSumComplex.Total A →ₗ[ℂ] A i :=
  DirectSum.component ℂ _ _ i

open scoped Classical in
lemma at_self (i x) : atLevel A i (DirectSumComplex.put A i x) = x :=
  DirectSum.component.lof_self (M := fun i => (A i).V) ℂ i x

open scoped Classical in
lemma at_else (i j x) (h : i ≠ j) : atLevel A i (DirectSumComplex.put A j x) = 0 :=
  DirectSum.of_eq_of_ne _ _ _ h

end Aux

def get (n) : D.tot →ₗ[ℂ] D.lv n := Aux.atLevel _ _

lemma get_same (n x) : D.get n (D.inc n x) = x := Aux.at_self _ _ _

lemma get_else (n m x) (h : n ≠ m) : D.get n (D.inc m x) = 0 := Aux.at_else _ _ _ _ h

private abbrev LayerPair (n : ℕ) : Type := (D.lv n).V × (E.lv n).V

private abbrev TotalPair : Type := D.tot.V × E.tot.V

private def includePair (n) : LayerPair D E n →ₗ[ℂ] TotalPair D E :=
  ((-1 : ℂ)^n • (D.inc n)).prodMap (E.inc n)

private lemma projectPair_includePair (n x) :
    (((-1 : ℂ)^n • D.get n).prodMap (E.get n)) (includePair D E n x) = x := by
  change ((-1 : ℂ)^n • D.get n ((-1 : ℂ)^n • D.inc n x.1), E.get n (E.inc n x.2)) = x
  rw [map_smul, get_same, get_same, smul_smul, ← mul_pow]; simp

private lemma projectPair_ne (n m x) (h : n ≠ m) :
    (((-1 : ℂ)^n • D.get n).prodMap (E.get n)) (includePair D E m x) = 0 := by
  change ((-1 : ℂ)^n • D.get n ((-1 : ℂ)^m • D.inc m x.1), E.get n (E.inc m x.2)) = 0
  rw [map_smul, get_else, get_else, smul_zero, smul_zero]
  · rfl
  all_goals exact h

variable {D E} (f : Arrow D E)

private lemma d_includePair_zero (x) :
    f.onTot.cone.d (includePair D E 0 x) = includePair D E 0 ((f.f 0).cone.d x) := by
  simp only [includePair, LinearMap.prodMap_apply, pow_zero, one_smul, CochainMap.cone_d_apply]
  simp only [d_base, Arrow.onTot_inc, map_neg, map_add]

private lemma d_includePair (n) (x : LayerPair D E (n+1)) :
    f.onTot.cone.d (includePair D E (n+1) x) =
      includePair D E n (D.bd n x.1, E.bd n x.2) +
      includePair D E (n+1) ((-1 : ℂ)^(n+1) • (f.f _).cone.d x) := by
  rw [map_smul]
  simp only [includePair, LinearMap.prodMap_apply, LinearMap.smul_apply, CochainMap.cone_d_apply]
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_smul, d_succ, CochainMap.map_smul, Arrow.onTot_inc, map_neg, map_add]
  simp only [smul_add, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_add, neg_neg, Cochain.d]
  refine ⟨True.intro, ?_⟩; abel

private def filtered :
    LayerFiltration (fun n => Cochain.bundle (f.f n).cone) (Cochain.bundle f.onTot.cone) where
  put := includePair D E
  out n := ((-1 : ℂ)^n • D.get n).prodMap (E.get n)
  take := projectPair_includePair D E
  drop n m h x := projectPair_ne D E m n x h.ne.symm
  base := d_includePair_zero f
  succ n x := ⟨_, d_includePair f n x⟩

private lemma finite_left (x : D.tot) : (filtered f).Finite (x, 0) := by
  induction x using D.induction with
  | _zero => exact ⟨_,(filtered f).zero_below 0⟩
  | _add x y hx hy =>
    have e : ((x+y, 0) : TotalPair D E) = (x, 0) + (y, 0) := Prod.ext rfl (add_zero _).symm
    exact e ▸ LayerFiltration.Finite.add _ hx hy
  | _inc n x =>
    have s : (filtered f).put n ((-1 : ℂ)^n • x, 0) = (D.inc n x, 0) := by
      change ((-1 : ℂ)^n • D.inc n ((-1 : ℂ)^n • x), E.inc n 0) = _
      simp [smul_smul, ← mul_pow]
    rw [← s]
    exact ⟨_, (filtered f).put_below ..⟩

private lemma finite_right (x : E.tot) : (filtered f).Finite (0, x) := by
  induction x using E.induction with
  | _zero => exact ⟨_,(filtered f).zero_below 0⟩
  | _add x y hx hy =>
    have e : ((0, x+y) : TotalPair D E) = (0, x) + (0, y) := Prod.ext (add_zero _).symm rfl
    exact e ▸ LayerFiltration.Finite.add _ hx hy
  | _inc n x =>
    have s : (filtered f).put n (0, x) = (0, E.inc n x) := by
      change ((-1 : ℂ)^n • D.inc n 0, E.inc n x) = (0, E.inc n x)
      simp
    rw [← s]
    exact ⟨_, (filtered f).put_below ..⟩

theorem Arrow.quasi (h : ∀ n, (f.f n).QuasiIso) : f.onTot.QuasiIso :=
  f.onTot.quasiIso_iff_acyclic_cone.mpr <| (filtered f).acyclic
    (fun x =>
      have e : x = ((x.1, 0) : TotalPair D E) + (0, x.2) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      e ▸ LayerFiltration.Finite.add _ (finite_left f x.1) (finite_right f x.2))
    (fun n => (f.f n).quasiIso_iff_acyclic_cone.mp (h n))

end DoubleComplex

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace DoubleComplex

/-- Sign for moving degree i on the left across shift of n. -/
def braid (i : Degree) (n : ℕ) : ℂ := (sign ℂ i)^n

@[simp] lemma braid_zero (i : Degree) : braid i 0 = 1 := pow_zero _

lemma braid_succ (i n) : braid i (n+1) = braid i n * sign ℂ i := pow_succ _ _

@[simp] lemma zero_braid (n) : braid 0 n = 1 := by simp [braid]

lemma braid_add (i j n) : braid (i+j) n = braid i n * braid j n :=
  by simp [braid,sign_add,mul_pow]

lemma braid_raise (i n) : braid (i+step) n = braid i n * (-1 : ℂ)^n :=
  by rw [braid_add]; unfold braid; rw [sign_step]

@[simp] lemma braid_sq (i n) : braid i n * braid i n = 1 :=
  by rw [braid,← mul_pow,sign_sq,one_pow]

variable (A : Cochain) (D E : DoubleComplex)

structure Act where
  p : ∀ n, Pairing A (D.lv n) (E.lv n)
  horz : ∀ n x y, E.bd n ((p (n+1)).e x y) = (p n).e x (D.bd n y)

namespace Act
variable {A D E} (u : Act A D E)

def aux (n) (i : Degree) : D.lv n →ₗ[ℂ] A →ₗ[ℂ] E.tot :=
  braid i n • (u.p n).e.flip.compr₂ (E.inc n)

private def join : A →ₗ[ℂ] D.tot →ₗ[ℂ] E.tot :=
  A.cx.sumMaps (fun i => (D.caseL (fun n => u.aux n i)).flip)

private lemma use {x i} (hx : x ∈ A.G i) (n y) :
    u.join x (D.inc n y) = braid i n • E.inc n ((u.p n).e x y) := by
  rw [join, A.cx.sumMaps_apply hx, LinearMap.flip_apply, D.caseL_inc]; rfl

/-- The Koszul sign from moving the argument across the length shift is built in. -/
def total : Pairing A D.tot E.tot where
  e := u.join
  deg i j _ _ hx hy := D.part (fun y => u.join _ y ∈ E.tot.G (i+j)) (by simp)
    (fun n x h => by
      rw [u.use hx]
      have e := E.inc_G ((u.p _).deg hx h)
      rw [add_assoc, sub_add_cancel] at e
      exact (E.tot.G _).smul_mem _ e)
    (fun _ _ a b => by rw [map_add]; exact (E.tot.G _).add_mem a b) hy
  diff i x hx y := by
    induction y using D.induction with
    | _zero => simp
    | _add => simp only [map_add, *,smul_add]; abel
    | _inc n y =>
      cases n with
      | zero =>
        rw [u.use hx, u.use (A.cx.d_mem hx), D.d_base, u.use hx, braid_zero, braid_zero,
          one_smul, E.d_base, (u.p 0).diff hx]
        simp
      | succ n =>
        rw [u.use hx, u.use (A.cx.d_mem hx), D.d_succ, map_add, map_smul (u.join _), u.use hx,
            u.use hx,
          map_smul, E.d_succ, u.horz, (u.p (n+1)).diff hx, map_add, map_smul, braid_raise,
          smul_add, smul_add, smul_add, smul_add]
        simp only [smul_smul, braid_succ, Cochain.d]
        rw [add_left_comm]
        congr 1
        ac_rfl

lemma use_total {x i} (hx : x ∈ A.G i) (n y) :
    u.total.e x (D.inc n y) = braid i n • E.inc n ((u.p n).e x y) := u.use hx ..

@[simp] lemma use_zero (x y) : u.total.e x (D.inc 0 y) = E.inc 0 ((u.p 0).e x y) := by
  induction x using A.cx.toGrading.induction with
  | H i x hx => simp [u.use_total hx]
  | A => simp [*]

/-- Successive left actions. -/
lemma compose {B C : Cochain} {F : DoubleComplex}
    (v : Act B E F) (r : Act C D F)
    (p : Pairing B A C)
    (h : ∀ n x y z, (v.p n).e x ((u.p n).e y z) = (r.p n).e (p.e x y) z)
    (x y t) : v.total.e x (u.total.e y t) = r.total.e (p.e x y) t := by
  induction t using D.induction with
  | _zero => simp
  | _add => simp [*]
  | _inc n z =>
    induction x using B.cx.toGrading.induction with
    | A => simp [*]
    | H i x hx =>
      induction y using A.cx.toGrading.induction with
      | A => simp [*]
      | H j y hy =>
        rw [u.use_total hy, map_smul, v.use_total hx, r.use_total (p.deg hx hy),
          smul_smul, h, braid_add, mul_comm]

end Act
end DoubleComplex

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

/-- Data of a chain map with a candidate inverse linear map, for construction using universal
properties of bar representatives. -/
structure InverseMaps (A B : Cochain) where
  f : Hom A B
  g : B →ₗ[ℂ] A
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x

namespace InverseMaps
variable {A B : Cochain} (q : InverseMaps A B)

private lemma project (x : A) (i) : q.f (A.cx.proj i x) = B.cx.proj i (q.f x) := by
  induction x using A.cx.toGrading.induction with
  | H j x h=>
    by_cases k : i = j
    · subst j; rw [A.cx.mem_component.mp h]; exact (B.cx.mem_component.mp (q.f.preservesDegree h)).symm
    rw [A.cx.proj_eq_zero_of_ne k h, CochainMap.map_zero]; exact (B.cx.proj_eq_zero_of_ne k (show q.f x ∈ B.G j from q.f.preservesDegree h)).symm
  | A x y h k=> simp only [map_add, CochainMap.map_add, h, k]

lemma inj : Function.Injective q.f := fun x y e => by rw [← q.gf x, e, q.gf y]

def iso : Iso A.cx B.cx where
 hom := q.f
 inv := {
   map := q.g
   preservesDegree := @fun i x h => A.cx.mem_component.mpr (q.inj (by rw [q.project, q.fg, B.cx.mem_component.mp h]))
   comm := fun x=> q.inj (by rw [q.fg,q.f.commute_d,q.fg]) }
 inv_hom_apply := q.gf
 hom_inv_apply := q.fg

end InverseMaps

structure DoubleComplex.Iso (A B : DoubleComplex) where
  f : A.Arrow B
  inv : ∀ n, B.lv n →ₗ[ℂ] A.lv n
  right : ∀ n x, (f.f n) (inv n x) = x
  left : ∀ n x, inv n ((f.f n) x) = x

namespace DoubleComplex.Iso
variable {A B : DoubleComplex} (p : A.Iso B)

def iso : Algebra.BigradedComplex.Iso A.tot.cx B.tot.cx := InverseMaps.iso {
 f := p.f.onTot
 g := B.caseL (fun i => A.inc i ∘ₗ p.inv i)
 gf := by intro x; induction x using DoubleComplex.induction with
     | _zero => simp
     | _add => simp [*]
     | _inc => rw [Arrow.onTot_inc, DoubleComplex.caseL_inc, LinearMap.comp_apply,p.left]
 fg := by intro x; induction x using DoubleComplex.induction with
     | _zero => simp
     | _add => simp [*]
     | _inc => rw [DoubleComplex.caseL_inc,LinearMap.comp_apply,Arrow.onTot_inc,p.right] }

@[simp] lemma forward (n x) : p.iso.hom (A.inc n x) = B.inc n (p.f.f n x) := p.f.onTot_inc ..

@[simp] lemma reverse (n x) : p.iso.inv (B.inc n x) = A.inc n (p.inv n x) :=
  DoubleComplex.caseL_inc B (fun i => A.inc i ∘ₗ p.inv i) n x

end DoubleComplex.Iso

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG.DoubleComplex

open Function LinearMap Submodule OAI.Algebra.BigradedComplex
noncomputable section

namespace EdgeMap
variable (D : DoubleComplex)

def IsExact (D : DoubleComplex) :=
  ∀ n, LinearMap.ker ((mapH (D.bd n)).map) ≤ LinearMap.range ((mapH (D.bd (n+1))).map)

lemma get_d (t : D.tot) (n : ℕ) :
    D.get n (D.tot.d t) = D.bd n (D.get (n+1) t) + (-1 : ℂ)^n • (D.lv n).d (D.get n t) := by
 induction t using D.induction with
 | _zero=>simp
 | _add x y h k=> simp only [map_add,h,k,CochainMap.map_add,smul_add]; abel
 | _inc i a=>
   cases i with
   | zero=>
     rw[D.d_base, D.get_else (n+1) 0 a (by omega)]
     cases n with
     | zero=> simp [D.get_same]
     | succ n=> simp [D.get_else]
   | succ i=>
     rw [D.d_succ, map_add, map_smul]
     rcases eq_or_ne n i with l|l
     · subst i
       simp [D.get_same, D.get_else _ _ _ (by omega : n ≠ n+1)]
     rw [D.get_else n i _ l, D.get_else (n+1) (i+1) a (by omega)]
     rcases eq_or_ne n (i+1) with r|r
     · subst n; simp [D.get_same]
     rw [D.get_else n (i+1) a r, D.get_else n (i+1) _ r]; simp

private def BoundedAbove (n) (t : D.tot) := ∀ i : ℕ, n < i → D.get i t = 0

private lemma boundedAbove_mono {n} {t : D.tot} (h : BoundedAbove D n t) {i} (e : i ≥ n) :
    BoundedAbove D i t :=
  fun _ k => h _ (lt_of_le_of_lt e k)

private lemma boundedAbove_inc (i x) : BoundedAbove D i (D.inc i x) :=
  fun _ e => D.get_else _ i x (by omega)

private lemma boundedAbove_add {i a b} (h : BoundedAbove D i a) (k : BoundedAbove D i b) :
    BoundedAbove D i (a+b) :=
  fun n e => by rw [map_add, h n e, k n e, add_zero]

private lemma boundedAbove (x : D.tot) : ∃ i, BoundedAbove D i x := by
 induction x using D.induction with
 | _zero=> exact ⟨0,by simp [BoundedAbove]⟩
 | _inc i x=> exact ⟨i, boundedAbove_inc D i x⟩
 | _add x y f g=>
   obtain ⟨i, f⟩ := f
   obtain ⟨j, g⟩ := g
   exact ⟨i+j, boundedAbove_add D (boundedAbove_mono D f (by omega))
       (boundedAbove_mono D g (by omega))⟩

private lemma top_closed (n) (v : D.lv (n+1)) (t : D.tot) (h : BoundedAbove D (n+1) t)
    (k : D.get (n+1) t = v) (j : D.get (n+1) (D.tot.d t) = 0) : (D.lv (n+1)).d v = 0 := by
 rw [get_d, h _ (by omega), k] at j
 simpa using j

private lemma lower_bound (e : IsExact D) {n : ℕ} {t} (u : BoundedAbove D (n+1) t)
    (j : D.get (n+1) (D.tot.d t) = 0)
    (k : D.get n (D.tot.d t) = 0) : ∃ q : D.tot, BoundedAbove D n (t - D.tot.d q) := by
 let v := D.get (n+1) t
 have h : (D.lv (n+1)).d v = 0 := top_closed D _ _ t u rfl j
 have K : mapH (D.bd n) ((D.lv (n+1)).cl v h) = 0 := by
    rw [mapH_cl]; apply ((D.lv n).cl_eq0 _).2
    refine ⟨(-(-1 : ℂ)^n) • D.get n t, ?_⟩
    rw [get_d] at k
    rw [map_smul, neg_smul]
    exact (eq_neg_of_add_eq_zero_left k).symm
 replace K := e n K
 obtain ⟨y, ky⟩ := K
 obtain ⟨x, b, rfl⟩ := (D.lv _).surj y
 obtain ⟨z, kz⟩ := ((D.lv _).cl_eq _ _).1 (mapH_cl (D.bd (n+1)) b ▸ ky)
 let q := D.inc (n+2) x - (-1 : ℂ)^(n+1) • D.inc (n+1) z
 refine ⟨q, fun i hi => ?_⟩
 rcases eq_or_lt_of_le (show n+1≤i by omega) with r|r
 · subst i
   unfold q
   rw [map_sub, map_sub D.tot.d, map_smul, D.d_succ, D.d_succ, b, map_zero, smul_zero, add_zero,
       map_sub, map_smul, map_add, D.get_else _ n _ (by omega), map_smul, D.get_same, D.get_same,
       zero_add, smul_smul, ← mul_pow]
   simp [kz, v]
 · unfold q
   rw [map_sub, map_sub D.tot.d, map_smul, D.d_succ, D.d_succ, b, map_zero, smul_zero, add_zero]
   simp only [map_sub, map_smul, map_add, D.get_else i n _ (by omega), D.get_else i (n+1) _
       (by omega), u _ r]
   simp

private lemma eq_inc_zero (t : D.tot) (j : BoundedAbove D 0 t) : t = D.inc 0 (D.get 0 t) := by
 refine show (show DirectSumComplex.Total D.lv from t) = _ from ?_

 apply DirectSum.ext_component ℂ
 intro i
 change D.get i t = D.get i _
 cases i with
 | zero=> rw [D.get_same]
 | succ n=> rw [j _ (by omega), D.get_else (n+1) 0 _ (by omega)]

private lemma exists_preimage_zero (t : D.tot) (e : D.tot.d t = 0) (j : BoundedAbove D 0 t) :
    ∃ v, mapH D.base v = D.tot.cl t e := by
 have a := eq_inc_zero D t j
 have b : (D.lv 0).d (D.get 0 t) = 0 := by
    have h := get_d D t 0
    rw [e, map_zero, j _ (by omega)] at h; simpa using h.symm
 refine ⟨(D.lv 0).cl _ b, ?_⟩
 rw [mapH_cl]; exact D.tot.cl_congr a.symm

theorem surjective (e : IsExact D) : Function.Surjective (mapH D.base) := by
 intro y
 obtain ⟨t, k, rfl⟩ := D.tot.surj y
 obtain ⟨n, v⟩ := boundedAbove D t
 induction n generalizing t with
 | zero=> exact exists_preimage_zero D t k v
 | succ n ih=>
   obtain ⟨q, h⟩ := lower_bound D e v (by rw [k, map_zero]) (by rw [k, map_zero])
   have b : D.tot.d (t-D.tot.d q)=0 := by rw [map_sub,k,D.tot.dd,sub_self]
   have eq : D.tot.cl t k = D.tot.cl _ b := (D.tot.cl_eq k b).2 ⟨q, (sub_sub_cancel t _).symm⟩
   rw [eq]; exact ih _ b h

end EdgeMap

end

end OAI.CategoryTheory.BigradedDG.DoubleComplex

/-! Only **strict** commuting squares are assumed. -/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

namespace DoubleBar

structure Double where
  xy : ℕ → ℕ → Cochain
  x : ∀ i j, Hom (xy (i+1) j) (xy i j)
  y : ∀ i j, Hom (xy i (j+1)) (xy i j)
  x_x : ∀ i j t, x i j (x (i+1) j t) = 0
  y_y : ∀ i j t, y i j (y i (j+1) t) = 0
  comm : ∀ i j t, x i j (y (i+1) j t) = y i j (x i (j+1) t)

namespace Double
variable (B : Double)

abbrev row (i : ℕ) : DoubleComplex where
 lv := B.xy i
 bd := B.y i
 bd_bd := B.y_y i

def rowBoundary (i : ℕ) : DoubleComplex.Arrow (B.row (i+1)) (B.row i) where
 f := B.x i
 down n t := (B.comm i n t).symm

abbrev totalRows : DoubleComplex where
 lv i := (B.row i).tot
 bd i := (B.rowBoundary i).onTot
 bd_bd i t := by
   induction t using (B.row _).induction with
   | _zero => simp
   | _add => simp [*]
   | _inc n t => rw [DoubleComplex.Arrow.onTot_inc,DoubleComplex.Arrow.onTot_inc]; change (B.row i).inc n (B.x i n (B.x (i+1) n t))=0; rw [B.x_x,map_zero]

abbrev total := B.totalRows.tot

abbrev op : Double where
 xy i j := B.xy j i
 x i j := B.y j i
 y i j := B.x j i
 x_x i j := B.y_y j i
 y_y i j := B.x_x j i
 comm i j t := (B.comm j i t).symm

abbrev includeCell (i j) : B.xy i j →ₗ[ℂ] B.total := (B.totalRows.inc i).comp ((B.row i).inc j)

lemma includeCell_G {i j k x} (e : x ∈ (B.xy i j).G k) :
    B.includeCell i j x ∈ B.total.G (k + DoubleComplex.degreeShift j +
        DoubleComplex.degreeShift i) :=
  B.totalRows.inc_G ((B.row i).inc_G e)

@[elab_as_elim]
lemma induction {motive : B.total → Prop} (t : B.total) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y)) (atom : ∀ i j x,
        motive (B.includeCell i j x)) : motive t := by
 induction t using B.totalRows.induction with
 | _zero => exact zero
 | _add _ _ a b => exact add _ _ a b
 | _inc i x =>
    induction x using (B.row i).induction with
    | _zero => rw [map_zero]; exact zero
    | _add x y a b => rw [map_add]; exact add _ _ a b
    | _inc => apply atom

lemma d_zero_zero (x) : B.total.d (B.includeCell 0 0 x) = B.includeCell 0 0 ((B.xy 0 0).d x) := by
 rw [LinearMap.comp_apply, B.totalRows.d_base, (B.row 0).d_base]; rfl

lemma d_zero_succ (j x) :
    B.total.d (B.includeCell 0 (j+1) x) = B.includeCell 0 j (B.y 0 j x) +
      (-1 : ℂ)^(j+1) • B.includeCell 0 (j+1) ((B.xy 0 (j+1)).d x) := by
 rw [LinearMap.comp_apply, B.totalRows.d_base, (B.row 0).d_succ, map_add, map_smul]; rfl

lemma d_succ_zero (i x) :
    B.total.d (B.includeCell (i+1) 0 x) = B.includeCell i 0 (B.x i 0 x) +
      (-1 : ℂ)^(i+1) • B.includeCell (i+1) 0 ((B.xy (i+1) 0).d x) := by
 have t : B.totalRows.bd i ((B.row (i+1)).inc 0 x) = (B.row i).inc 0 (B.x i 0 x) :=
   DoubleComplex.Arrow.onTot_inc ..
 rw [LinearMap.comp_apply, B.totalRows.d_succ, t, (B.row _).d_base]; rfl

lemma d_succ_succ (i j x) :
    B.total.d (B.includeCell (i+1) (j+1) x) = B.includeCell i (j+1) (B.x i (j+1) x) +
   (-1 : ℂ)^(i+1) • B.includeCell (i+1) j (B.y (i+1) j x) +
   (-1 : ℂ)^(i+1) • (-1 : ℂ)^(j+1) • B.includeCell (i+1) (j+1) ((B.xy (i+1) (j+1)).d x) := by
 have t : B.totalRows.bd i ((B.row (i+1)).inc (j+1) x) = (B.row i).inc (j+1) (B.x i (j+1) x) :=
   DoubleComplex.Arrow.onTot_inc ..
 rw [LinearMap.comp_apply, B.totalRows.d_succ, t, (B.row _).d_succ, map_add, map_smul, smul_add, ← add_assoc]; rfl

def twist (i j : ℕ) := (-1 : ℂ)^(i*j)

lemma twist_x (i j) : twist (i+1) j = twist i j * (-1 : ℂ)^j := by
  rw [twist, add_mul, one_mul, pow_add]; rfl

lemma twist_y (i j) : twist i (j+1) = twist i j * (-1 : ℂ)^i := by
  rw [twist, mul_add, mul_one, pow_add]; rfl

lemma twist_comm (i j) : twist i j = twist j i := by rw [twist, mul_comm]; rfl

private lemma sign_sq (i) : (-1:ℂ)^i * (-1:ℂ)^i = 1 := by rw [← mul_pow, show ((-1:ℂ)* -1)=1 by norm_num,one_pow]

/-- Unbounded direct-sum switch (so no product convergence hypotheses). -/
def swapLinear : B.total →ₗ[ℂ] B.op.total :=
 B.totalRows.caseL fun i => (B.row i).caseL fun j => twist i j • B.op.includeCell j i

@[simp] lemma swapLinear_includeCell (i j x) :
    B.swapLinear (B.includeCell i j x) = twist i j • B.op.includeCell j i x := by
 rw [LinearMap.comp_apply, swapLinear, DoubleComplex.caseL_inc, DoubleComplex.caseL_inc]; rfl

private lemma twist_mul_sign_sq (i j) : twist i j * (-1 : ℂ)^j * (-1 : ℂ)^j = twist i j := by
  rw [mul_assoc, Double.sign_sq, mul_one]

def swapMap : Hom B.total B.op.total where
 map := B.swapLinear
 preservesDegree k x e := by
   refine B.totalRows.part (fun x => B.swapLinear x ∈ B.op.total.G k) ?_ ?_ ?_ e
   · simp
   · intro i x h
     refine (B.row i).part (fun x => B.swapLinear (B.totalRows.inc i x) ∈ _) ?_ ?_ ?_ h
     · simp
     · intro j x h
       change B.swapLinear (B.includeCell i j x) ∈ _
       rw [swapLinear_includeCell]; apply (B.op.total.G _).smul_mem
       have p := B.op.includeCell_G h
       simpa [show k-DoubleComplex.degreeShift i-DoubleComplex.degreeShift
           j +DoubleComplex.degreeShift i+DoubleComplex.degreeShift j = k from by abel] using p
     · intro x y; rw [map_add, map_add]; exact (B.op.total.G _).add_mem
   intro x y; rw [map_add]; exact (B.op.total.G _).add_mem
 comm x := by
   change B.swapLinear (B.total.d x) = B.op.total.d _
   induction x using Double.induction B with
   | zero => simp
   | add _ _ a b => simp only [map_add,a,b]
   | atom i j x =>
     cases i <;> cases j
     case zero.zero => simp only [B.d_zero_zero,swapLinear_includeCell,map_smul,B.op.d_zero_zero]
     case zero.succ j =>
       simp only [B.d_zero_succ, map_add, map_smul, swapLinear_includeCell, B.op.d_succ_zero]; simp only [twist, Nat.zero_mul, pow_zero, one_smul]
     case succ.zero i =>
       simp only [B.d_succ_zero, map_add, map_smul, swapLinear_includeCell, B.op.d_zero_succ]; simp only [twist, Nat.mul_zero, pow_zero, one_smul]
     case succ.succ i j =>
       simp only [B.d_succ_succ, map_add, map_smul, swapLinear_includeCell, B.op.d_succ_succ,
           smul_add]
       simp only [smul_smul]
       rw [show (-1 : ℂ)^(i+1)*twist (i+1) j = twist (i+1) (j+1) from by rw [twist_y, mul_comm]]
       rw [show twist (i+1) (j+1)*(-1 : ℂ)^(j+1) = twist i (j+1) from by rw [twist_x]; exact twist_mul_sign_sq _ _]
       rw [show (-1 : ℂ)^(i+1)*((-1 : ℂ)^(j+1)*twist (i+1) (j+1)) = twist (i+1)
           (j+1)*((-1 : ℂ)^(j+1)*(-1 : ℂ)^(i+1)) from by ring]
       rw [add_comm (twist _ _ • _)]

@[simp] lemma swapMap_includeCell (i j x) :
    B.swapMap (B.includeCell i j x) = twist i j • B.op.includeCell j i x :=
  swapLinear_includeCell ..

@[simp] lemma swap_twice (x) : B.op.swapMap (B.swapMap x) = x := by
 induction x using Double.induction B with
 | zero => simp
 | add => simp [*]
 | atom i j x =>
   rw [B.swapMap_includeCell, CochainMap.map_smul, B.op.swapMap_includeCell, twist_comm j i,
       smul_smul, show twist i j * twist i j = (1 : ℂ) from Double.sign_sq _, one_smul]

/-- Strict exchange of double layers. -/
def swapTot : Iso B.total.cx B.op.total.cx :=
  ⟨B.swapMap, B.op.swapMap, B.swap_twice, B.op.swap_twice⟩

variable {A C : Double}
/-- Morphism of double layers (commuting squares, no reindex). -/
structure Map (A C : Double) where
 f : ∀ i j, Hom (A.xy i j) (C.xy i j)
 comm_x : ∀ i j t, f i j (A.x i j t) = C.x i j (f (i+1) j t)
 comm_y : ∀ i j t, f i j (A.y i j t) = C.y i j (f i (j+1) t)

namespace Map
variable (G : Map A C)

def onRow (i : ℕ) : DoubleComplex.Arrow (A.row i) (C.row i) where
 f := G.f i
 down _j _t := (G.comm_y ..).symm

def onTotalRows : DoubleComplex.Arrow A.totalRows C.totalRows where
 f i := (G.onRow i).onTot
 down i t := by
    induction t using (A.row (i+1)).induction with
    | _zero => simp
    | _add => simp [*]
    | _inc j x =>
       change (C.rowBoundary i).onTot ((G.onRow _).onTot _) = (G.onRow i).onTot
         ((A.rowBoundary i).onTot _)
       rw [(G.onRow (i+1)).onTot_inc j x, (A.rowBoundary i).onTot_inc j x,
           (C.rowBoundary i).onTot_inc, (G.onRow i).onTot_inc]
       exact congrArg ((C.row i).inc j) (G.comm_x i j x).symm

abbrev onTot : Hom A.total C.total := G.onTotalRows.onTot

@[simp] lemma onTot_includeCell (i j x) :
    G.onTot (A.includeCell i j x) = C.includeCell i j (G.f i j x) := by
 rw [LinearMap.comp_apply, onTot, G.onTotalRows.onTot_inc]; exact (G.onRow i).onTot_inc j x |> congrArg ((C.totalRows.inc i) ·)

end Map
end Double
end DoubleBar

end

end OAI.CategoryTheory.BigradedDG
