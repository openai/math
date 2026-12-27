module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint.Dot

/-!
# Lower rank test: a finite calculation of division points
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint
open FP Elliptic
open scoped Classical

def digit (l j i : ℕ) := j / l^i % l

def pick (xs : List Dot) (i : ℕ) := xs.getD i blank

section
variable (d : Stamp) (w : Coeffs)

def times (n : ℕ) (a : Dot) := (plus d w a)^[n] blank

def target (l n j : ℕ) (xs : List Dot) :=
  (List.range n).foldl
    (fun b i => plus d w b (times d w (digit l j i) (pick xs i))) blank

/-- Check a fiber of l-multiplication, allowing a rational point only as
the identity for zero coefficient tuple. -/
def clean (l n j : ℕ) (xs ys : List Dot) : Prop :=
  AllLt (l^2) fun i =>
    alike d w (times d w l (pick ys i)) (target d w l n j xs) ∧
    (AllLt (l^2) fun k => Imp (alike d w (pick ys i) (pick ys k)) (i = k)) ∧
    Imp (rational d w (pick ys i))
      ((AllLt n fun k => digit l j k = 0) ∧ alike d w (pick ys i) blank)

end

def passes (w : Coeffs) (n l : ℕ) : Prop :=
  ∃ d xs, sound d ∧
    (AllLt n fun i => rational d w (pick xs i)) ∧
    AllLt (l^n) fun j => ∃ ys, clean d w l n j xs ys

section
variable {α : Type} [Code α]
variable {l n j k : α → ℕ}
variable {d : α → Stamp}
variable {w : α → Coeffs}
variable {a : α → Dot}
variable {xs ys : α → List Dot}

@[fun_prop] lemma r_digit (hl : R l) (hj : R j) (hk : R k) :
    R (fun i => digit (l i) (j i) (k i)) := by
  unfold digit
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_pick (hxs : R xs) (hk : R k) :
    R (fun i => pick (xs i) (k i)) := by
  unfold pick
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_times (hd : R d) (hw : R w) (hn : R n) (ha : R a) :
    R (fun i => times (d i) (w i) (n i) (a i)) := by
  unfold times
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_target (hd : R d) (hw : R w) (hl : R l) (hn : R n) (hj : R j) (hxs : R xs) :
    R (fun i => target (d i) (w i) (l i) (n i) (j i) (xs i)) := by
  unfold target
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_clean (hd : R d) (hw : R w) (hl : R l) (hn : R n) (hj : R j) (hxs : R xs)
    (hys : R ys) :
    R (fun i => clean (d i) (w i) (l i) (n i) (j i) (xs i) (ys i)) := by
  unfold clean
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_passes (hw : R w) (hn : R n) (hl : R l) :
    RE (fun i => passes (w i) (n i) (l i)) := by
  unfold passes
  with_reducible_and_instances fun_prop

end

variable {d : Stamp} {w : Coeffs} {n l : ℕ}

lemma allLt {P : ℕ → Prop} : AllLt n P ↔ ∀ i : Fin n, P i :=
  ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

variable (w) [(equation w).IsElliptic] (p : Palette d)

lemma Palette.read_times (n a) :
    p.read w (times d w n a) = n • p.read w a := by
  unfold times
  induction n with
  | zero => simpa using p.read_blank w
  | succ n ih => rw [Function.iterate_succ_apply',p.read_plus,ih,succ_nsmul']

lemma Palette.read_target (l n j xs) :
    p.read w (target d w l n j xs) =
      ∑ i : Fin n, digit l j i • p.read w (pick xs i) := by
  unfold target
  induction n with
  | zero => simpa using p.read_blank w
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,p.read_plus,ih,
      p.read_times w,Fin.sum_univ_castSucc]
    rfl

variable {w}

def lin (l j : ℕ) (x : Fin n → MW (equation w)) :=
  ∑ i : Fin n, digit l j i • x i

lemma cleaned {xs : List Dot} {x : Fin n → MW (equation w)}
    (hx : ∀ i, p.read w (pick xs i.val) = embed w (x i))
    (l j : ℕ) (ys : List Dot) :
    clean d w l n j xs ys ↔
      ∀ i : Fin (l^2),
        l • p.read w (pick ys i) = embed w (lin l j x) ∧
        (∀ k : Fin (l^2), p.read w (pick ys i) = p.read w (pick ys k) → i.val = k.val) ∧
        (p.read w (pick ys i) ∈ Set.range (embed w) →
         (∀ k : Fin n, digit l j k = 0) ∧ p.read w (pick ys i) = 0) := by
  simp only [clean,allLt,Imp,p.alike_iff,p.rational_iff w,p.read_blank,p.read_times w,
    p.read_target w,hx,lin,map_sum,map_nsmul]

def Honest (l : ℕ) (x : Fin n → MW (equation w)) : Prop :=
  ∀ j : Fin (l^n), ∀ y : MW (equation w), l • y = lin l j x →
    (∀ k : Fin n, digit l j k = 0) ∧ y = 0

abbrev Fiber (l : ℕ) (z : Geo w) := {y // l • y = z}

variable (boxes : ∀ z : Geo w, Fin (l^2) ≃ Fiber l z)
include boxes

lemma pass_sound (h : passes w n l) : ∃ x : Fin n → MW (equation w), Honest l x := by
  obtain ⟨d,xs,g,r,h⟩ := h
  obtain ⟨p⟩ := palette g
  simp only [allLt,p.rational_iff w,Set.mem_range] at r
  choose x hx using r
  refine ⟨x,?_⟩
  intro j y e
  obtain ⟨ys,hy⟩ := allLt.mp h j
  replace hy := (cleaned p (fun i => (hx i).symm) ..).mp hy
  let z := embed w (lin l j x)
  let f : Fin (l^2) → Fiber l z := fun i => ⟨_,(hy i).1⟩
  have inj : Function.Injective f :=
    fun i k a => Fin.ext ((hy i).2.1 k (congrArg Subtype.val a))
  have sur : Function.Surjective f := (Finite.injective_iff_surjective_of_equiv (boxes z)).mp inj
  obtain ⟨i,hi⟩ := sur ⟨embed w y, by rw [← map_nsmul,e]⟩
  obtain ⟨a,b⟩ := (hy i).2.2 ⟨y,congrArg Subtype.val hi.symm⟩
  exact ⟨a,injective w ((congrArg Subtype.val hi.symm).trans b)⟩

omit boxes in
lemma listDots (z : Fin n → Geo w) (hz : ∀ i, z i ∈ Set.range (p.read w)) :
    ∃ xs, ∀ i, p.read w (pick xs i.val) = z i := by
  choose u hu using hz
  exact ⟨List.ofFn u,fun i => by simp [pick,hu]⟩

lemma pass_full (x : Fin n → MW (equation w)) (h : Honest l x) : passes w n l := by
  let e := fun j : Fin (l^n) => boxes (embed w (lin l j x))
  obtain ⟨d,p,hp⟩ := coverDots w _
    ((Set.finite_range (fun i => embed w (x i))).union
      (Set.finite_range (Function.uncurry (fun j i => (e j i).val))))
  obtain ⟨xs,hx⟩ := listDots p (fun i => embed w (x i)) fun i => hp (Or.inl ⟨i,rfl⟩)
  refine ⟨d,xs,p.ok, allLt.mpr ?_, allLt.mpr fun j => ?_⟩
  · intro i
    exact (p.rational_iff ..).mpr ⟨_,(hx i).symm⟩
  obtain ⟨ys,hy⟩ := listDots p (fun i => (e j i).val) fun i => hp (Or.inr ⟨(j,i),rfl⟩)
  refine ⟨ys,(cleaned p hx ..).mpr ?_⟩
  simp only [hy]
  intro i
  refine ⟨(e j i).2,fun k eq => congrArg _ ((e j).injective (Subtype.ext eq)),?_⟩
  rintro ⟨y,r⟩
  obtain ⟨a,b⟩ := h j y (injective w (by rw [map_nsmul,r]; exact (e j i).2))
  exact ⟨a,by rw [← r,b,map_zero]⟩

omit boxes [(equation w).IsElliptic] in
lemma honest_iff (ℓ : Nat.Primes) (x : Fin n → MW (equation w)) :
    Honest ℓ x ↔ Test (equation w) x ℓ := by
  constructor
  · intro h
    constructor
    · intro y e
      let j : Fin (ℓ.val^n) := ⟨0,pow_pos ℓ.prop.pos _⟩
      exact (h j y (by simp [lin,j,e,digit])).2
    · intro c y e
      obtain ⟨j,rfl⟩ := finFunctionFinEquiv.symm.surjective c
      exact (h j y e.symm).1
  · rintro ⟨u,v⟩ j y e
    have z : ∀ i : Fin n, digit ℓ j i = 0 :=
      v (finFunctionFinEquiv.symm j) y e.symm
    exact ⟨z,u y (by simp [e,lin,z])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint
