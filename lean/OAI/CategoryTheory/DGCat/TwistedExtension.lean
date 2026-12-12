import OAI.CategoryTheory.DGCat.TwistedComplex

/-!
A closed morphism of degree one defines an extension by an off-diagonal entry in a twisting matrix.
-/

/-! ## Selecting summands -/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG Function
open scoped BigOperators
noncomputable section

variable (A : DGCategory)
namespace DGCategory
variable {a b c : A.Obj}

def eqToHom (e : a = b) : A.homComplex a b := e ▸ A.unit a

lemma eqToHom_degree (e : a = b) : A.eqToHom e ∈ (A.homComplex a b).G 0 := by
  subst b; exact A.unit_deg

lemma eqToHom_closed (e : a = b) : (A.homComplex a b).d (A.eqToHom e) = 0 := by
  subst b; exact A.unit_closed _

lemma eqToHom_refl (a : A.Obj) : A.eqToHom (rfl : a = a) = A.unit a := rfl

lemma eqToHom_trans (e : a = b) (h : b = c) :
 ((A.comp a b c).e (A.eqToHom h) (A.eqToHom e)) = A.eqToHom (e.trans h) := by
  subst b; subst c; simp [eqToHom_refl]

end DGCategory
namespace TwistedComplex
namespace FiniteFamily
variable {A} (x y z : FiniteFamily A)

structure Embedding where
  map : Fin x.count ↪ Fin y.count
  obj_eq : ∀ i, y.obj (map i) = x.obj i

namespace Embedding
variable {x y z}
variable (f : x.Embedding y) (g : y.Embedding z)

def inc : FiniteFamily.homMatrix A x y :=
  fun i => if h : i.1 = f.map i.2 then A.eqToHom (a := x.obj i.2) (b := y.obj i.1)
    ((congrArg y.obj h).trans (f.obj_eq i.2)).symm else 0

def pr : FiniteFamily.homMatrix A y x :=
  fun i => if h : i.2 = f.map i.1 then A.eqToHom (a := y.obj i.2) (b := x.obj i.1)
    ((congrArg y.obj h).trans (f.obj_eq i.1)) else 0

@[simp] lemma value_inc (i) : f.inc (f.map i, i) = A.eqToHom (f.obj_eq i).symm := by
 unfold inc; rw [dite_eq_left (show (f.map i, i).1 = f.map (f.map i, i).2 from rfl)]

@[simp] lemma value_pr (i) : f.pr (i, f.map i) = A.eqToHom (f.obj_eq i) := by
 unfold pr; rw [dite_eq_left (show (i, f.map i).2 = f.map (i, f.map i).1 from rfl)]

lemma off_inc {i j} (h : i ≠ f.map j) : f.inc (i, j) = 0 := dite_eq_right h

lemma off_pr {i j} (h : j ≠ f.map i) : f.pr (i, j) = 0 := dite_eq_right h

@[simp] lemma inc_pr : FiniteFamily.compLinear A x y x f.pr f.inc = FiniteFamily.diagonal A x := by
 apply funext; rintro ⟨i, j⟩
 rw [FiniteFamily.compLinear_apply, Finset.sum_eq_single (f.map i)]
 · by_cases h : i = j
   · subst j; rw [value_inc, value_pr, DGCategory.eqToHom_trans, FiniteFamily.diag_same]; rfl
   rw [off_inc _ (f.map.injective.ne h), FiniteFamily.diag_ne _ _ h, map_zero]
 · intro a _ n; rw [off_pr _ n, map_zero]; rfl
 simp

lemma entry_diagonal {i} {a : Fin y.count} (e : a = f.map i) :
 ((FiniteFamily.compLinear A y x y f.inc f.pr) (a, a)) = A.unit (y.obj a) := by
 subst a; rw [FiniteFamily.compLinear_apply, Finset.sum_eq_single i]
 · rw [value_inc, value_pr, DGCategory.eqToHom_trans]; rfl
 · intro b _ n
   rw [off_pr _ (j := f.map i) (i := b) (f.map.injective.ne (Ne.symm n)), map_zero]
 simp

lemma entry_absent {a} (e : a ∉ Set.range f.map) (b) :
    FiniteFamily.compLinear A y x y f.inc f.pr (a, b) = 0 := by
 rw [FiniteFamily.compLinear_apply]; apply Finset.sum_eq_zero
 intro j _; rw [off_inc _ (fun i => e ⟨j, i.symm⟩), map_zero]; rfl

lemma entry_off {a b} (h : a ≠ b) :
    FiniteFamily.compLinear A y x y f.inc f.pr (a, b) = 0 := by
 rw [FiniteFamily.compLinear_apply]; apply Finset.sum_eq_zero
 intro j _; by_cases e : a = f.map j
 · rw [off_pr _ (fun g => h (e.trans g.symm)), map_zero]
 rw [off_inc _ e, map_zero]; rfl

@[simp] lemma d_inc : (FiniteFamily.homMatrix A x y).d f.inc = 0 := by
 apply funext; rintro ⟨i, j⟩; rw [FiniteFamily.d_apply]
 by_cases e : i = f.map j
 · subst i; rw (transparency := .default) [value_inc, A.eqToHom_closed]; rfl
 rw (transparency := .default) [off_inc _ e, map_zero]; rfl

@[simp] lemma d_pr : (FiniteFamily.homMatrix A y x).d f.pr = 0 := by
 apply funext; rintro ⟨i, j⟩; rw [FiniteFamily.d_apply]
 by_cases e : j = f.map i
 · subst j; rw (transparency := .default) [value_pr, A.eqToHom_closed]; rfl
 rw (transparency := .default) [off_pr _ e, map_zero]; rfl

@[simp] lemma deg_inc : f.inc ∈ (FiniteFamily.homMatrix A x y).G 0 := by
 apply (ProductComplex.mem_grade _).mpr; rintro ⟨a, b⟩
 by_cases h : a = f.map b
 · subst a; rw [value_inc]; exact A.eqToHom_degree _
 rw [off_inc _ h]; apply Submodule.zero_mem

@[simp] lemma deg_pr : f.pr ∈ (FiniteFamily.homMatrix A y x).G 0 := by
 apply (ProductComplex.mem_grade _).mpr; rintro ⟨a, b⟩
 by_cases h : b = f.map a
 · subst b; rw [value_pr]; exact A.eqToHom_degree _
 rw [off_pr _ h]; apply Submodule.zero_mem

lemma pr_inc_of_disjoint (u : x.Embedding z) (v : y.Embedding z) (h : ∀ i j, u.map i ≠ v.map j) :
 FiniteFamily.compLinear A x z y v.pr u.inc = 0 := by
 apply funext; rintro ⟨a, b⟩; rw [FiniteFamily.compLinear_apply]
 apply Finset.sum_eq_zero; intro i _
 by_cases e : i = u.map b
 · rw [off_pr _ (fun g => (h b a) (e.symm.trans g)), map_zero]; rfl
 rw [off_inc _ e, map_zero]

end Embedding

def append (x y : FiniteFamily A) : FiniteFamily A where
 count := x.count+y.count
 obj i := Sum.elim x.obj y.obj (finSumFinEquiv.symm i)

def left : x.Embedding (append x y) where
 map := Function.Embedding.trans Function.Embedding.inl finSumFinEquiv.toEmbedding
 obj_eq i := by
   change Sum.elim x.obj y.obj (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = x.obj i
   rw [Equiv.symm_apply_apply]; rfl

def right : y.Embedding (append x y) where
 map := Function.Embedding.trans Function.Embedding.inr finSumFinEquiv.toEmbedding
 obj_eq i := by
   change Sum.elim x.obj y.obj (finSumFinEquiv.symm (finSumFinEquiv (.inr i))) = y.obj i
   rw [Equiv.symm_apply_apply]; rfl

lemma left_ne_right (i j) : (left x y).map i ≠ (right x y).map j :=
  Ne.intro fun v => (Sum.inl_ne_inr (finSumFinEquiv.injective v))

lemma left_or_right (i : Index A (append x y)) :
    (∃ j, (left x y).map j = i) ∨ (∃ j, (right x y).map j = i) := by
 obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := x.count) (n := y.count)).surjective i
 rcases j with j|j
 · exact Or.inl ⟨_, rfl⟩
 exact Or.inr ⟨_, rfl⟩

@[simp] lemma inl_snd :
    FiniteFamily.compLinear A x (append x y) y (right x y).pr (left x y).inc = 0 :=
  Embedding.pr_inc_of_disjoint _ _ (left_ne_right x y)

@[simp] lemma inr_fst :
    FiniteFamily.compLinear A y (append x y) x (left x y).pr (right x y).inc = 0 :=
  Embedding.pr_inc_of_disjoint _ _ (fun _ _ => (left_ne_right x y _ _).symm)

lemma sum_projections :
    FiniteFamily.compLinear A (append x y) x (append x y) (left x y).inc (left x y).pr
          + FiniteFamily.compLinear A (append x y) y (append x y) (right x y).inc (right x y).pr =
            FiniteFamily.diagonal A _ := by
 apply funext; rintro ⟨i, j⟩
 change FiniteFamily.compLinear A _ x _ _ _ (i, j)+FiniteFamily.compLinear A _ y _ _ _ (i, j) = _
 by_cases e : i = j
 · subst j; rw [diag_same]; rcases left_or_right x y i with ⟨k,rfl⟩|⟨k,rfl⟩
   · rw [(left x y).entry_diagonal rfl, (right x y).entry_absent
         (fun ⟨j, e⟩ => left_ne_right x y _ _ e.symm), add_zero]
   rw [(right x y).entry_diagonal rfl, (left x y).entry_absent
       (fun ⟨j, e⟩ => left_ne_right x y _ _ e), zero_add]
 rw [(left x y).entry_off e, (right x y).entry_off e, diag_ne _ _ e, zero_add]

end FiniteFamily

/-- A strict biproduct in a differential graded category. -/
structure BiproductData (x y z : A.Obj) where
  inl : A.homComplex x z
  inr : A.homComplex y z
  fst : A.homComplex z x
  snd : A.homComplex z y
  inl_degree : inl ∈ (A.homComplex x z).G 0
  inr_degree : inr ∈ (A.homComplex y z).G 0
  fst_degree : fst ∈ (A.homComplex z x).G 0
  snd_degree : snd ∈ (A.homComplex z y).G 0
  inl_closed : (A.homComplex x z).d inl = 0
  inr_closed : (A.homComplex y z).d inr = 0
  fst_closed : (A.homComplex z x).d fst = 0
  snd_closed : (A.homComplex z y).d snd = 0
  inl_fst : (A.comp x z x).e fst inl = A.unit x
  inr_snd : (A.comp y z y).e snd inr = A.unit y
  inl_snd : (A.comp x z y).e snd inl = 0
  inr_fst : (A.comp y z x).e fst inr = 0
  total : (A.comp z x z).e inl fst + (A.comp z y z).e inr snd = A.unit z

variable {A}
namespace FiniteFamily

def biproductData (x y : FiniteFamily A) :
    BiproductData (A := additiveHull A) x y (append x y) where
  inl := (left x y).inc
  inr := (right x y).inc
  fst := (left x y).pr
  snd := (right x y).pr
  inl_degree := Embedding.deg_inc _
  inr_degree := Embedding.deg_inc _
  fst_degree := Embedding.deg_pr _
  snd_degree := Embedding.deg_pr _
  inl_closed := Embedding.d_inc _
  inr_closed := Embedding.d_inc _
  fst_closed := Embedding.d_pr _
  snd_closed := Embedding.d_pr _
  inl_fst := Embedding.inc_pr _
  inr_snd := Embedding.inc_pr _
  inl_snd := inl_snd _ _
  inr_fst := inr_fst _ _
  total := sum_projections _ _

end FiniteFamily
end TwistedComplex

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat.TwistedComplex

open OAI.Algebra.BigradedComplex BigradedDG
open scoped BigOperators
noncomputable section

variable (A : DGCategory)
namespace BiproductData
open LinearMap
variable {x y : Twist A} {z : A.Obj} (u : BiproductData (A := A) x.obj y.obj z)
local notation "L" => u.inl
local notation "E" => u.inr
local notation "l" => u.fst
local notation "r" => u.snd
local notation "W" => x.twist
local notation "V" => y.twist

def blockTwist (f : A.homComplex x.obj y.obj) : A.homComplex z z :=
 (A.comp z x.obj z).e L ((A.comp z x.obj x.obj).e W l) + (A.comp z y.obj z).e E
   ((A.comp z y.obj y.obj).e V r) +
 (A.comp z y.obj z).e E ((A.comp z x.obj y.obj).e f l)

attribute [local simp] add_assoc
set_option maxHeartbeats 1000000
lemma blockTwist_degree {f : A.homComplex x.obj y.obj} (q : f ∈ (A.homComplex x.obj y.obj).G step) :
    u.blockTwist A f ∈ (A.homComplex z z).G step := by
  unfold blockTwist
  apply Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have ip :=
      (A.comp z x.obj z).deg u.inl_degree ((A.comp z x.obj x.obj).deg x.degree u.fst_degree)
    simpa using ip
  · simpa using (A.comp z y.obj z).deg u.inr_degree ((A.comp z y.obj y.obj).deg y.degree
        u.snd_degree)
  simpa using (A.comp z y.obj z).deg u.inr_degree ((A.comp z x.obj y.obj).deg q u.fst_degree)

section
include u
lemma columns_unique (a : A.Obj) (t : A.homComplex z a)
  (hl : (A.comp x.obj z a).e t L = 0) (hr : (A.comp y.obj z a).e t E = 0) : t = 0 := by
  calc
    t = (A.comp z z a).e t (A.unit z) := (A.id_comp ..).symm
    _ = _ := by rw [← u.total,map_add, A.assoc', A.assoc',hl,hr,map_zero,map_zero,zero_apply,zero_apply,add_zero]

end

lemma blockTwist_inl (f : A.homComplex x.obj y.obj) :
    (A.comp x.obj z z).e (u.blockTwist A f) L =
      (A.comp x.obj x.obj z).e L W + (A.comp x.obj y.obj z).e E f := by
  unfold blockTwist

  simp only [map_add, add_apply, ← A.assoc', u.inl_fst, u.inl_snd, A.id_comp, map_zero, add_zero]

lemma blockTwist_inr (f : A.homComplex x.obj y.obj) :
    (A.comp y.obj z z).e (u.blockTwist A f) E =
      (A.comp y.obj y.obj z).e E V := by
  unfold blockTwist
  simp only [map_add, add_apply, ← A.assoc', u.inr_snd, u.inr_fst, A.id_comp, map_zero, zero_add,
      add_zero]

lemma fst_blockTwist (f : A.homComplex x.obj y.obj) :
  (A.comp z z x.obj).e l (u.blockTwist A f) = (A.comp z x.obj x.obj).e W l := by
 unfold blockTwist
 simp only [map_add, A.assoc', u.inl_fst, u.inr_fst, A.comp_id, map_zero, LinearMap.zero_apply,
     add_zero]

lemma snd_blockTwist (f : A.homComplex x.obj y.obj) :
  (A.comp z z y.obj).e r (u.blockTwist A f) =
    (A.comp z y.obj y.obj).e V r + (A.comp z x.obj y.obj).e f l := by
 unfold blockTwist
 simp only [map_add, A.assoc', u.inr_snd, u.inl_snd, A.comp_id, map_zero, LinearMap.zero_apply,
     zero_add]

lemma blockTwist_maurer_cartan {f : A.homComplex x.obj y.obj}
    (q : f ∈ (A.homComplex x.obj y.obj).G step)
   (d : Twist.differential A x y f = 0) :
      (A.homComplex z z).d (u.blockTwist A f) + (A.comp z z z).e (u.blockTwist A f)
        (u.blockTwist A f) = 0 := by
 let X : A.homComplex z z := u.blockTwist A f
 have gl := u.blockTwist_degree A q
 have Df : (A.homComplex x.obj y.obj).d f + (A.comp x.obj y.obj y.obj).e V f +
   (A.comp x.obj x.obj y.obj).e f W = 0 := by
    rw [Twist.differential_homogeneous' A x y q] at d
    simpa using d

 apply u.columns_unique A
 · have h := (A.comp x.obj z z).diff gl L
   rw [u.blockTwist_inl, map_add, (A.comp x.obj x.obj z).diff u.inl_degree,
       (A.comp x.obj y.obj z).diff u.inr_degree] at h
   simp only [u.inl_closed, u.inr_closed, map_zero, LinearMap.zero_apply, sign_zero, sign_step,
       one_smul, smul_zero, zero_add, add_zero] at h
   rw [map_add, LinearMap.add_apply, ← h, ← A.assoc', u.blockTwist_inl, map_add, A.assoc', A.assoc']
   rw [u.blockTwist_inl, u.blockTwist_inr]
   simp only [map_add, add_apply, ← A.assoc']

   have hX := congrArg ((A.comp x.obj x.obj z).e L) x.maurer_cartan; simp only [map_add, map_zero] at hX
   have hY := congrArg ((A.comp x.obj y.obj z).e E) Df; simp only [map_add, map_zero] at hY
   have α {M : Type} [AddCommGroup M] (a b c d e : M) (hc : a+c = 0)(he : b+d+e = 0) :
       a+b+(c+e+d) = 0 := by
     rw [show a+b+(c+e+d) = a+c+(b+d+e) by abel]; simp only [hc, he, add_zero]
   exact α _ _ _ _ _ hX hY
 · have h := (A.comp y.obj z z).diff gl E
   rw [u.blockTwist_inr, (A.comp y.obj y.obj z).diff u.inr_degree] at h
   simp only [u.inr_closed, map_zero, LinearMap.zero_apply, sign_zero, sign_step, one_smul,
       smul_zero, zero_add, add_zero] at h
   rw [map_add, LinearMap.add_apply, ← h, ← A.assoc', u.blockTwist_inr, A.assoc', u.blockTwist_inr,
       ← A.assoc']
   rw [← map_add ((A.comp y.obj y.obj z).e E), y.maurer_cartan, map_zero]

def extension {f : A.homComplex x.obj y.obj} (q : f ∈ (A.homComplex x.obj y.obj).G step)
    (d : Twist.differential A x y f = 0) :
    Twist A where
 obj := z; twist := u.blockTwist A f; degree := u.blockTwist_degree A q; maurer_cartan := u.blockTwist_maurer_cartan A q d

lemma d_inl {f : A.homComplex x.obj y.obj} {q d} :
 Twist.differential A x (u.extension A (f := f) q d) L = (A.comp x.obj y.obj z).e E f := by
 erw [Twist.differential_homogeneous' _ _ _ u.inl_degree]
 change (A.homComplex x.obj z).d L + (A.comp x.obj z z).e (u.blockTwist A f) L -
   sign ℂ 0 • (A.comp x.obj x.obj z).e L W = _
 rw [u.inl_closed, zero_add, u.blockTwist_inl, sign_zero, one_smul]; abel

lemma d_inr {f : A.homComplex x.obj y.obj} {q d} :
 Twist.differential A y (u.extension A (f := f) q d) E = 0 := by
 erw [Twist.differential_homogeneous' _ _ _ u.inr_degree]
 change (A.homComplex y.obj z).d E + (A.comp y.obj z z).e (u.blockTwist A f) E -
   sign ℂ 0 • (A.comp y.obj y.obj z).e E V = 0
 rw [u.inr_closed, zero_add, u.blockTwist_inr, sign_zero, one_smul]; abel

lemma d_fst {f : A.homComplex x.obj y.obj} {q d} :
 Twist.differential A (u.extension A (f := f) q d) x l = 0 := by
 erw [Twist.differential_homogeneous' _ _ _ u.fst_degree]
 change (A.homComplex z x.obj).d l + (A.comp z x.obj x.obj).e W l -
   sign ℂ 0 • (A.comp z z x.obj).e l (u.blockTwist A f) = 0
 rw [u.fst_closed, zero_add, u.fst_blockTwist, sign_zero, one_smul]; abel

lemma d_snd {f : A.homComplex x.obj y.obj} {q d} :
 Twist.differential A (u.extension A (f := f) q d) y r = - (A.comp z x.obj y.obj).e f l := by
 erw [Twist.differential_homogeneous' _ _ _ u.snd_degree]
 change (A.homComplex z y.obj).d r + (A.comp z y.obj y.obj).e V r -
   sign ℂ 0 • (A.comp z z y.obj).e r (u.blockTwist A f) = _
 rw [u.snd_closed, zero_add, u.snd_blockTwist, sign_zero, one_smul]; abel

end BiproductData

structure ExtensionData (x y z : A.Obj) (f : A.homComplex x y) where
  degree : f ∈ (A.homComplex x y).G step
  cocycle : (A.homComplex x y).d f = 0
  inl : A.homComplex x z
  inr : A.homComplex y z
  fst : A.homComplex z x
  snd : A.homComplex z y
  inl_degree : inl ∈ (A.homComplex x z).G 0
  inr_degree : inr ∈ (A.homComplex y z).G 0
  fst_degree : fst ∈ (A.homComplex z x).G 0
  snd_degree : snd ∈ (A.homComplex z y).G 0
  d_inl : (A.homComplex x z).d inl = (A.comp x y z).e inr f
  d_inr : (A.homComplex y z).d inr = 0
  d_fst : (A.homComplex z x).d fst = 0
  d_snd : (A.homComplex z y).d snd = - (A.comp z x y).e f fst
  inl_fst : (A.comp x z x).e fst inl = A.unit x
  inr_snd : (A.comp y z y).e snd inr = A.unit y
  inl_snd : (A.comp x z y).e snd inl = 0
  inr_fst : (A.comp y z x).e fst inr = 0
  total : (A.comp z x z).e inl fst + (A.comp z y z).e inr snd = A.unit z

namespace BiproductData

def extensionData {x y : Twist A} {z : A.Obj} (u : BiproductData (A := A) x.obj y.obj z)
    {f : A.homComplex x.obj y.obj} (q : f ∈ (A.homComplex x.obj y.obj).G step)
      (d : Twist.differential A x y f = 0) :
    ExtensionData (twistCategory A) x y (u.extension A q d) f where
 degree := q; cocycle := d
 inl := u.inl; inr := u.inr; fst := u.fst; snd := u.snd
 inl_degree := u.inl_degree; inr_degree := u.inr_degree; fst_degree := u.fst_degree; snd_degree := u.snd_degree
 d_inl := u.d_inl A
 d_inr := u.d_inr A
 d_fst := u.d_fst A
 d_snd := u.d_snd A
 inl_fst := u.inl_fst; inr_snd := u.inr_snd; inl_snd := u.inl_snd; inr_fst := u.inr_fst; total := u.total

end BiproductData

end

end OAI.CategoryTheory.DGCat.TwistedComplex

namespace OAI.CategoryTheory.DGCat.TwistedComplex

open OAI.Algebra.BigradedComplex BigradedDG
open scoped BigOperators
noncomputable section

variable {A : DGCategory}
namespace FiniteFamily.Embedding
variable {x y z : FiniteFamily A}

lemma extend_eq_zero (X : x.Embedding z) (Y : y.Embedding z) (f : FiniteFamily.homMatrix A x y)
    (i j) (h : ∀ (a b), i = Y.map b → j = X.map a → f (b, a) = 0) :
    FiniteFamily.compLinear A z y z Y.inc (FiniteFamily.compLinear A z x y f X.pr) (i, j) = 0 := by
 rw [FiniteFamily.compLinear_apply]
 apply Finset.sum_eq_zero
 intro b _
 by_cases k : i = Y.map b
 · rw [FiniteFamily.compLinear_apply, map_sum]
   apply Finset.sum_eq_zero; intro a _
   by_cases v : j = X.map a
   · rw [h a b k v, map_zero, LinearMap.zero_apply, map_zero]
   rw [off_pr _ v, map_zero, map_zero]
 rw [off_inc _ k, map_zero]; rfl

end FiniteFamily.Embedding

namespace TriangularTwist
open FiniteFamily
variable (x y : TriangularTwist A)

abbrev sumObj : (additiveHull A).Obj := append x.obj y.obj

def blockExtension {f : FiniteFamily.homMatrix A x.obj y.obj}
    (d : f ∈ (Twist.homComplex (additiveHull A) x.toTwist y.toTwist).G step)
   (q : (Twist.homComplex (additiveHull A) x.toTwist y.toTwist).d f = 0) : TriangularTwist A where
 toTwist := (FiniteFamily.biproductData x.obj y.obj).extension _ (f := f) d q
 triangular i j h := by
   change FiniteFamily.compLinear A (sumObj x y) _ _ _ _ (i, j)+ FiniteFamily.compLinear A
     (sumObj x y) _ _ _ _ (i, j)
      + FiniteFamily.compLinear A (sumObj x y) _ _ _ _ (i, j) = 0
   have e := Embedding.extend_eq_zero (left x.obj y.obj) (left x.obj y.obj) x.twist i j (by
     intro a b v w; subst i;subst j
     apply x.triangular
     change b.val ≤ a.val at h
     exact h)
   have g := Embedding.extend_eq_zero (right x.obj y.obj) (right x.obj y.obj) y.twist i j (by
     intro a b v w; subst i;subst j
     apply y.triangular
     change x.obj.count+b.val ≤ x.obj.count+a.val at h; exact (le_of_add_le_add_left h : b.val ≤ a.val))
   have m := Embedding.extend_eq_zero (left x.obj y.obj) (right x.obj y.obj) f i j (by
     intro a b v w; subst i; subst j
     change x.obj.count+b.val ≤ a.val at h
     exact False.elim (by omega))

   rw (transparency := .default) [e, g, m, add_zero, add_zero]; rfl

end TriangularTwist

namespace hull

/-- A degree-one cocycle determines a triangular twist. -/
def extension {x y : (hull A).Obj} {f : (hull A).homComplex x y}
    (hf : f ∈ ((hull A).homComplex x y).G step)
    (df : ((hull A).homComplex x y).d f = 0) : (hull A).Obj :=
      TriangularTwist.blockExtension x y hf df

def extensionData {x y : (hull A).Obj} {f : (hull A).homComplex x y}
    (hf : f ∈ ((hull A).homComplex x y).G step)
    (df : ((hull A).homComplex x y).d f = 0) : ExtensionData (hull A) x y (extension hf df) f := by
 let X :=
   FiniteFamily.biproductData (A := shiftClosure A) (show TriangularTwist
       (shiftClosure A) from x).obj (show TriangularTwist (shiftClosure A) from y).obj
 let U := BiproductData.extensionData (additiveHull (shiftClosure A)) X hf df
 exact ⟨U.degree, U.cocycle, U.inl, U.inr, U.fst, U.snd, U.inl_degree, U.inr_degree, U.fst_degree,
     U.snd_degree, U.d_inl, U.d_inr, U.d_fst, U.d_snd, U.inl_fst, U.inr_snd, U.inl_snd, U.inr_fst,
     U.total⟩

end hull

namespace ExtensionData

def biproductOfZero {x y z : A.Obj} (p : ExtensionData A x y z 0) : BiproductData A x y z where
 inl := p.inl;inr := p.inr;fst := p.fst;snd := p.snd;inl_degree := p.inl_degree;inr_degree := p.inr_degree;fst_degree := p.fst_degree;snd_degree := p.snd_degree
 inl_closed := by rw [p.d_inl,map_zero]
 inr_closed := p.d_inr; fst_closed := p.d_fst
 snd_closed := by rw [p.d_snd,map_zero,LinearMap.zero_apply,neg_zero]
 inl_fst := p.inl_fst; inr_snd := p.inr_snd; inl_snd := p.inl_snd; inr_fst := p.inr_fst; total := p.total

end ExtensionData

namespace hull

def biproduct (x y : (hull A).Obj) : (hull A).Obj :=
 extension (f := 0) (((hull A).homComplex x y).G step |>.zero_mem) (map_zero _)

def biproductData (x y : (hull A).Obj) : BiproductData (hull A) x y (biproduct x y) :=
 (extensionData (f := 0) (((hull A).homComplex x y).G step |>.zero_mem)
     (map_zero _)).biproductOfZero

end hull

end

end OAI.CategoryTheory.DGCat.TwistedComplex
