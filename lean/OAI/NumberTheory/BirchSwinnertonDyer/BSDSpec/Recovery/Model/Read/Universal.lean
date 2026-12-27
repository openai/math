module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Spelling
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Enumerating universal truths

Equations/non-equations over rings, over fields, and over fields
of characteristic zero. Semidecision of **universal validity**,
by polynomial identity certificates. No time bounds.

* `E`: polynomial expressions.
* `Cube`: conjunction of vanishing / non-vanishing constraints.
* `Form`: disjunction of cubes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read
open Data FP

/-! ## Expressions -/

abbrev Sym := ℕ × ℕ
abbrev E := Terms ℤ Sym
abbrev Free := MvPolynomial Sym ℤ

def parse : E → Free := spell id id

variable {A : Type} [CommRing A] (w : Sym → A)

def val (e : E) : A := evalTerms (fun a : ℤ => (a:A)) w e

def subst : Free →+* A := MvPolynomial.eval₂Hom (algebraMap ℤ A) w

@[simp] lemma subst_parse (e) : subst w (parse e) = val w e := by
  rw [subst,parse,eval_spell]; rfl

@[simp] lemma val_free (e) : val MvPolynomial.X e = parse e := by
  simp [val,parse,spell,evalTerms]

def const (a : ℤ) : E := [(a,[])]
def num (n : ℕ) : E := const n
def sym (p : Sym) : E := [(1,[p])]

def add (a b : E) : E := a ++ b

def mul (a b : E) : E :=
  a.flatMap fun s => b.map fun t => (s.1*t.1,s.2 ++ t.2)

def sub (a b : E) : E := add a (mul (const (-1)) b)
def sum (l : List E) := l.foldr add (const 0)
def prod (l : List E) := l.foldr mul (const 1)
def pow (a : E) (n : ℕ) := prod (List.replicate n a)

@[simp] lemma val_const (a) : val w (const a) = a := by simp [val,const,evalTerms]
@[simp] lemma val_num (n) : val w (num n) = n := by simp [num]
@[simp] lemma val_sym (p) : val w (sym p) = w p := by simp [val,sym,evalTerms]
@[simp] lemma val_add (a b) : val w (add a b) = val w a + val w b := by simp [add,val,evalTerms]

@[simp] lemma val_mul (a b) : val w (mul a b) = val w a * val w b := by
  have aux (s : ℤ × List Sym) :
      val w (b.map fun t => (s.1*t.1,s.2 ++ t.2)) = val w [s] * val w b := by
    simp only [val,evalTerms,List.map_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,Function.comp_def,List.map_append,List.prod_append,Int.cast_mul]
    induction b <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, *,mul_zero]
    ring
  induction a with
  | nil => simp [mul,val,evalTerms]
  | cons s a ih =>
    change val w (add _ (mul a b)) = val w (add [s] a) * _
    rw [val_add,val_add,aux,ih,add_mul]

@[simp] lemma val_sub (a b) : val w (sub a b) = val w a - val w b := by
  simp [sub,sub_eq_add_neg]

@[simp] lemma val_sum (l) : val w (sum l) = (l.map (val w)).sum := by
  unfold sum; induction l <;> simp_all

@[simp] lemma val_prod (l) : val w (prod l) = (l.map (val w)).prod := by
  unfold prod; induction l <;> simp_all

@[simp] lemma val_pow (a n) : val w (pow a n) = val w a ^ n := by simp [pow]

lemma val_map (f : Free →+* A) (e) :
    val (f ∘ MvPolynomial.X) e = f (parse e) := by
  rw [← val_free]
  simp [val,evalTerms,map_list_sum,map_list_prod,Function.comp_def]

@[fun_prop] lemma r_const : R const := by
  unfold const; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_num : R num := by
  unfold num; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_sym : R sym := by
  unfold sym; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_add : R (fun x : E × E => add x.1 x.2) := by
  unfold add; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_mul : R (fun x : E × E => mul x.1 x.2) := by
  unfold mul; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_sub : R (fun x : E × E => sub x.1 x.2) := by
  unfold sub; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_sum : R sum := by
  unfold sum; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_prod : R prod := by
  unfold prod; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_pow : R (fun x : E × ℕ => pow x.1 x.2) := by
  unfold pow; with_reducible_and_instances fun_prop


/-! ## Polynomial identity -/

def same (l k : List Sym) : Prop := Data.powers id l = Data.powers id k

@[fun_prop] lemma r_same : R (fun x : List Sym × List Sym => same x.1 x.2) := by
  unfold same
  apply R.congr (f := fun x => AllIn (x.1 ++ x.2) fun i =>
    x.1.countP (fun j => j=i) = x.2.countP (fun j => j=i))
  · with_reducible_and_instances fun_prop
  · intro x
    rw [eq_iff_iff,Finsupp.ext_iff]
    simp only [powers_apply,id_eq]
    constructor
    · intro h i
      by_cases hi : i ∈ x.1 ++ x.2
      · exact h i hi
      · apply Eq.trans (b := 0)
        · rw [List.countP_eq_zero]; simp at *; grind
        · symm; rw [List.countP_eq_zero]; simp at *; grind
    · exact fun h i _ => h i

open MvPolynomial in
lemma coeff_parse (e : E) (l : List Sym) [DecidableRel same] :
    (parse e).coeff (Data.powers id l) =
    (e.map fun t => if same t.2 l then t.1 else 0).sum := by
  induction e with
  | nil => simp [parse,spell_nil]
  | cons t e ih =>
    rw [List.map_cons,List.sum_cons,← ih,parse,spell_cons id id t.1 t.2]
    simp [coeff_monomial, same]

def ZeroId (e : E) : Prop := parse e = 0

@[fun_prop] lemma r_ZeroId : R ZeroId := by
  classical
  apply R.congr (f := fun e =>
    AllIn e fun t => (e.map fun s => if same s.2 t.2 then s.1 else 0).sum = 0)
  · with_reducible_and_instances fun_prop
  · intro e
    rw [eq_iff_iff]
    simp only [ZeroId,← coeff_parse]
    constructor
    · intro h
      ext m
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra ne
      obtain ⟨a,l,hl,rfl⟩ := support_spell id id (MvPolynomial.mem_support_iff.mpr ne)
      exact ne (h _ hl)
    · intro h t _
      simp [h]

/-! ## Ideal membership -/

def ideal (es : List E) := Ideal.span (parse '' {e | e ∈ es})

def Mem (es : List E) (e : E) : Prop := parse e ∈ ideal es

def blend (l : List (E × E)) : E := sum (l.map fun p => mul p.2 p.1)

@[simp] lemma blend_cons (t l) :
    parse (blend (t :: l)) = parse t.2 * parse t.1 + parse (blend l) := by
  simp only [← val_free,blend,val_sum,List.map_cons,List.sum_cons,val_mul]

lemma mem_iff (es : List E) (x) :
    x ∈ ideal es ↔ ∃ l, es = l.map Prod.fst ∧ x = parse (blend l) := by
  induction es generalizing x with
  | nil =>
    have : parse (blend []) = 0 := by rw [← val_free]; simp [blend]
    simp [ideal,eq_comm (a := []),this]
  | cons e es ih =>
    rw [ideal, show {x | x ∈ e :: es} = insert e {x | x ∈ es} by ext; simp,
      Set.image_insert_eq,Ideal.mem_span_insert]
    constructor
    · rintro ⟨a,z,hz,rfl⟩
      obtain ⟨l,rfl,rfl⟩ := (ih z).mp hz
      obtain ⟨b,hb,_⟩ := exists_spell Function.surjective_id Function.surjective_id a
      exact ⟨(e,b)::l,rfl,by rw [blend_cons,← hb]; rfl⟩
    · rintro ⟨_|⟨t,l⟩,hs,rfl⟩
      · cases hs
      · obtain ⟨rfl,rfl⟩ := List.cons.inj hs
        exact ⟨_,_,(ih _).mpr ⟨l,rfl,rfl⟩,blend_cons ..⟩

@[fun_prop] lemma re_Mem : RE (fun x : List E × E => Mem x.1 x.2) := by
  apply RE.congr (p := fun x => ∃ l, x.1 = l.map Prod.fst ∧ ZeroId (sub x.2 (blend l)))
  · apply RE.ex
    apply R.re
    unfold blend
    with_reducible_and_instances fun_prop
  · intro; simp only [ZeroId,Mem,mem_iff,← val_free,val_sub,sub_eq_zero]

lemma mem_base {e : E} {es} (h : e ∈ es) : Mem es e :=
  Ideal.subset_span ⟨_,h,rfl⟩

lemma vanish {es} (h : ∀ e ∈ es, val w e = 0) {e} (he : Mem es e) : val w e = 0 := by
  have : ideal es ≤ RingHom.ker (subst w) :=
    Ideal.span_le.mpr <| by rintro _ ⟨u,hu,rfl⟩; simp [h u hu]
  simpa using this he

/-! ## Impossible cubes -/

abbrev Cube := List E × List E

def Sat (c : Cube) : Prop :=
  (∀ e ∈ c.1, val w e = 0) ∧ ∀ e ∈ c.2, val w e ≠ 0

def NoRing (c : Cube) : Prop :=
  ∀ (B : Type) [CommRing B] (v : Sym → B), ¬Sat v c

@[fun_prop] theorem re_NoRing : RE NoRing := by
  apply RE.congr (p := fun c => ExIn c.2 (Mem c.1))
  · with_reducible_and_instances fun_prop
  · intro c
    constructor
    · rintro ⟨e,he,hm⟩ B _ v ⟨h,g⟩
      exact g e he (vanish v h hm)
    · intro hn
      by_contra h
      apply hn _ (Ideal.Quotient.mk (ideal c.1) ∘ MvPolynomial.X)
      simp only [Sat,val_map,ne_eq,Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun _ he => mem_base he, fun e he hm => h ⟨e,he,hm⟩⟩

lemma prod_ne {B : Type} [Field B] (v : Sym → B) (l) :
    val v (prod l) ≠ 0 ↔ ∀ e ∈ l, val v e ≠ 0 := by
  simp [List.prod_eq_zero_iff]

/-- Set Z=True to require characteristic zero. -/
def NoField (Z : Prop) (c : Cube) : Prop :=
  ∀ (B : Type) [Field B], (Z → CharZero B) → ∀ v : Sym → B, ¬Sat v c

def monoid (Z : Prop) (g : Free) : Submonoid Free where
  carrier := {x | ∃ n d : ℕ, d ≠ 0 ∧ (d=1 ∨ Z) ∧ x = g^n * d}
  one_mem' := ⟨0,1,by decide,Or.inl rfl,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨n,d,d0,dZ,rfl⟩ ⟨m,e,e0,eZ,rfl⟩
    exact ⟨n+m,d*e,mul_ne_zero d0 e0, by grind, by rw [pow_add,Nat.cast_mul,mul_mul_mul_comm]⟩

lemma NoField.intersects {Z c} (h : NoField Z c) :
    ¬Disjoint (ideal c.1 : Set Free) (monoid Z (parse (prod c.2))) := by
  intro hn
  obtain ⟨p,hp,hI,hd⟩ := Ideal.exists_le_prime_disjoint _ _ hn
  let f := algebraMap Free p.ResidueField
  apply h _ _ (f ∘ MvPolynomial.X)
  · refine ⟨fun e he => ?_, (prod_ne ..).mp ?_⟩
    · rw [val_map]
      exact Ideal.algebraMap_residueField_eq_zero.mpr (hI (mem_base he))
    · rw [val_map]
      intro hz
      exact Set.disjoint_left.mp hd (Ideal.algebraMap_residueField_eq_zero.mp hz)
        ⟨1,1,by decide,Or.inl rfl,by simp⟩
  · intro z
    apply charZero_of_inj_zero
    intro d h0
    by_contra ne
    rw [← map_natCast f] at h0
    exact Set.disjoint_left.mp hd (Ideal.algebraMap_residueField_eq_zero.mp h0)
      ⟨0,d,ne,Or.inr z,by simp⟩

@[fun_prop] theorem re_NoField : RE (fun x : Prop × Cube => NoField x.1 x.2) := by
  apply RE.congr (p := fun x => ∃ n d : ℕ, d ≠ 0 ∧ (d=1 ∨ x.1) ∧
    Mem x.2.1 (mul (pow (prod x.2.2) n) (num d)))
  · with_reducible_and_instances fun_prop
  · rintro ⟨Z,c⟩
    constructor
    · rintro ⟨n,d,ne,hd,hm⟩ B _ hz v ⟨h,g⟩
      have : (d:B) ≠ 0 := by
        rcases hd with rfl | z
        · simp
        · have := hz z; exact Nat.cast_ne_zero.mpr ne
      have e := vanish v h hm
      rw [val_mul,val_pow,val_num] at e
      exact mul_ne_zero (pow_ne_zero _ ((prod_ne ..).mpr g)) this e
    · intro h
      obtain ⟨x,hx,n,d,ne,hd,rfl⟩ := Set.not_disjoint_iff.mp h.intersects
      refine ⟨n,d,ne,hd,?_⟩
      rwa [Mem,← val_free,val_mul,val_pow,val_num,val_free]

/-! ## Formulas in disjunctive normal form -/

abbrev Form := List Cube

def Yes (p : Form) : Prop := ∃ c ∈ p, Sat w c

def zero (a : E) : Form := [([a],[])]
def eqn (a b : E) := zero (sub a b)

def both (p q : Form) : Form :=
  p.flatMap fun c => q.map fun d => (c.1 ++ d.1, c.2 ++ d.2)

def every (ps : List Form) : Form := ps.foldr both [([],[])]
def someOf (ps : List Form) : Form := ps.flatten

def deny (c : Cube) : Form :=
  (c.1.map fun e => ([],[e])) ++ (c.2.map fun e => ([e],[]))

def neg (p : Form) := every (p.map deny)
def imp (p q : Form) := neg (both p (neg q))

@[simp] lemma yes_zero (a) : Yes w (zero a) ↔ val w a = 0 := by
  simp [zero,Yes,Sat]

@[simp] lemma yes_eqn (a b) : Yes w (eqn a b) ↔ val w a = val w b := by
  simp [eqn,sub_eq_zero]

@[simp] lemma yes_both (p q) : Yes w (both p q) ↔ Yes w p ∧ Yes w q := by
  simp only [Yes,both,List.mem_flatMap,List.mem_map]
  have hc (c d : Cube) :
      Sat w (c.1 ++ d.1, c.2 ++ d.2) ↔ Sat w c ∧ Sat w d := by
    simp [Sat,or_imp,forall_and]; tauto
  constructor
  · rintro ⟨_,⟨c,hc',d,hd,rfl⟩,h⟩
    exact ⟨⟨_,hc',((hc ..).mp h).1⟩,⟨_,hd,((hc ..).mp h).2⟩⟩
  · rintro ⟨⟨c,hc',sc⟩,⟨d,hd,sd⟩⟩
    exact ⟨_,⟨_,hc',_,hd,rfl⟩,(hc ..).mpr ⟨sc,sd⟩⟩

lemma yes_every (ps) : Yes w (every ps) ↔ ∀ p ∈ ps, Yes w p := by
  unfold every
  induction ps with
  | nil => simp [Yes,Sat]
  | cons _ _ ih => simp [ih]

lemma yes_someOf (ps) : Yes w (someOf ps) ↔ ∃ p ∈ ps, Yes w p := by
  simp only [Yes,someOf,List.mem_flatten]
  exact ⟨fun ⟨_,⟨_,h,g⟩,s⟩ => ⟨_,h,_,g,s⟩, fun ⟨_,h,_,g,s⟩ => ⟨_,⟨_,h,g⟩,s⟩⟩

@[simp] lemma yes_all {α : Type} (s : List α) (f : α → Form) :
    Yes w (every (s.map f)) ↔ ∀ a ∈ s, Yes w (f a) := by
  simp only [yes_every,List.mem_map,forall_exists_index,and_imp]
  exact ⟨fun h _ ha => h _ _ ha rfl, fun h _ _ ha e => e ▸ h _ ha⟩

@[simp] lemma yes_any {α : Type} (s : List α) (f : α → Form) :
    Yes w (someOf (s.map f)) ↔ ∃ a ∈ s, Yes w (f a) := by simp [yes_someOf]

lemma yes_deny (c) : Yes w (deny c) ↔ ¬ Sat w c := by
  rw [Sat,not_and_or,Yes,deny]
  simp [or_and_right,exists_or,Sat,-Prod.exists]

@[simp] lemma yes_neg (p) : Yes w (neg p) ↔ ¬ Yes w p := by
  rw [neg,yes_all]
  simp only [yes_deny]
  rw [Yes]
  simp only [not_exists,not_and]

@[simp] lemma yes_imp (p q) : Yes w (imp p q) ↔ (Yes w p → Yes w q) := by simp [imp]

@[fun_prop] lemma r_zero : R zero := by
  unfold zero; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_eqn : R (fun x : E × E => eqn x.1 x.2) := by
  unfold eqn; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_both : R (fun x : Form × Form => both x.1 x.2) := by
  unfold both; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_every : R every := by
  unfold every; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_someOf : R someOf := by
  unfold someOf; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_deny : R deny := by
  unfold deny; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_neg : R neg := by
  unfold neg; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_imp : R (fun x : Form × Form => imp x.1 x.2) := by
  unfold imp; with_reducible_and_instances fun_prop


/-! ## Universal validity -/

def Rings (p : Form) : Prop :=
  ∀ (B : Type) [CommRing B] (v : Sym → B), Yes v p

def Fields (p : Form) : Prop :=
  ∀ (B : Type) [Field B] (v : Sym → B), Yes v p

def Char0 (p : Form) : Prop :=
  ∀ (B : Type) [Field B] [CharZero B] (v : Sym → B), Yes v p

lemma yes_iff (p) : Yes w p ↔ ∀ c ∈ neg p, ¬ Sat w c := by
  rw [← not_not (a := Yes _ _), ← yes_neg, Yes]
  simp only [not_exists,not_and]

@[fun_prop] theorem re_Rings : RE Rings := by
  apply RE.congr (p := fun p => AllIn (neg p) NoRing)
  · with_reducible_and_instances fun_prop
  · exact fun p =>
      ⟨fun h _ _ v => (yes_iff _ _).mpr (fun _ hc => h _ hc _ v),
       fun h _ hc _ _ v => (yes_iff _ _).mp (h _ v) _ hc⟩

@[fun_prop] theorem re_Fields : RE Fields := by
  apply RE.congr (p := fun p => AllIn (neg p) (NoField False))
  · with_reducible_and_instances fun_prop
  · exact fun p =>
      ⟨fun h _ _ v => (yes_iff _ _).mpr (fun _ hc => h _ hc _ False.elim v),
       fun h _ hc _ _ _ v => (yes_iff _ _).mp (h _ v) _ hc⟩

@[fun_prop] theorem re_Char0 : RE Char0 := by
  apply RE.congr (p := fun p => AllIn (neg p) (NoField True))
  · with_reducible_and_instances fun_prop
  · exact fun p =>
      ⟨fun h _ _ hz v => (yes_iff _ _).mpr (fun _ hc => h _ hc _ (fun _ => hz) v),
       fun h _ hc _ _ hz v => (yes_iff _ _).mp (@h _ _ (hz trivial) v) _ hc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read
