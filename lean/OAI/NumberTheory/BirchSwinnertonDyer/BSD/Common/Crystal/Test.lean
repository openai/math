module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Values
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Crystalline tests

A test consists of a ring R (p-torsionfree) and a surjection R → S, where p=0 on
S and kernel J has a PD structure at p, in the simple sense x∈J ⇒ x^p∈pJ.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

variable {p : Nat.Primes}

structure Test (p : Nat.Primes) where
  R : Type
  S : Type
  [ringR : CommRing R]
  [ringS : CommRing S]
  [regular : Regular p R]
  red : R →+* S
  surj : Function.Surjective red
  p_zero : (p : S) = 0
  dp {x} : red x = 0 → ∃ y, red y = 0 ∧ x^p.val = p*y

attribute [instance] Test.ringR Test.ringS Test.regular

namespace Test

variable {A B C : Test p}

abbrev J (A : Test p) := RingHom.ker A.red

lemma red_p (A : Test p) : A.red p = 0 := by rw [map_natCast,A.p_zero]

structure Hom (A B : Test p) where
  r : A.R →+* B.R
  s : A.S →+* B.S
  comm (x) : B.red (r x) = s (A.red x)

lemma Hom.map_J (i : Hom A B) {x} (hx : x ∈ A.J) : i.r x ∈ B.J :=
  (i.comm x).trans (by rw [show A.red x = 0 from hx,map_zero])

@[ext (iff := false)] lemma Hom.ext {i j : Hom A B} (h : i.r = j.r) : i = j := by
  have h' : i.s = j.s := by
    ext y
    obtain ⟨x,rfl⟩ := A.surj y
    rw [← i.comm,← j.comm,h]
  cases i; cases j
  congr

@[instance_reducible] def id (A : Test p) : A.Hom A :=
  ⟨.id _, .id _, fun _ => rfl⟩

@[instance_reducible] def Hom.trans (i : A.Hom B) (j : B.Hom C) : A.Hom C :=
  ⟨j.r.comp i.r, j.s.comp i.s,
    fun x => (j.comm _).trans (congrArg j.s (i.comm x))⟩

@[instance_reducible] def ofRing (r : A.R →+* B.R)
    (h : ∀ x ∈ A.J, r x ∈ B.J) : A.Hom B where
  r := r
  s := RingHom.liftOfSurjective A.red A.surj ⟨B.red.comp r,fun x => h x⟩
  comm x := by rw [RingHom.liftOfSurjective_comp_apply]; rfl

end Test

variable {R S : Type} [CommRing R] [CommRing S]

lemma Regular.flat [Regular p R] [Algebra R S] [Module.Flat R S] :
    Regular p S := by
  constructor
  have hl : IsLeftRegular (p : S) := by
    intro x y h
    apply (Regular.isRegular p R).isSMulRegular
    simpa only [Algebra.smul_def,map_natCast]
  exact ⟨hl,fun _ _ h => hl ((mul_comm ..).trans (h.trans (mul_comm ..)))⟩

/-- The subideal of elements satisfying the divided-power condition. -/
def pdIdeal (p : Nat.Primes) (I : Ideal R) : Ideal R where
  carrier := {x | x ∈ I ∧ ∃ y ∈ I, x ^ p.val = p * y}
  zero_mem' := ⟨I.zero_mem,0,I.zero_mem,by rw [zero_pow p.2.ne_zero,mul_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,a,ha,ea⟩ ⟨hy,b,hb,eb⟩
    obtain ⟨c,hc⟩ := exists_add_pow_prime_eq p.2 x y
    refine ⟨I.add_mem hx hy,a+b+x*(y*c),
      I.add_mem (I.add_mem ha hb) (I.mul_mem_right _ hx), ?_⟩
    rw [hc,ea,eb]; ring
  smul_mem' := by
    rintro r x ⟨hx,a,ha,ea⟩
    refine ⟨I.mul_mem_left r hx,r^p.val*a,I.mul_mem_left _ ha,?_⟩
    rw [smul_eq_mul, mul_pow, ea, mul_left_comm]

lemma p_mem_pdIdeal {I : Ideal R} (hp : (p:R) ∈ I) :
    (p:R) ∈ pdIdeal p I := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le p.2.two_le
  exact ⟨hp,p*((p:R)^n),I.mul_mem_right _ hp,by rw [hn,pow_add,sq,mul_assoc]⟩

lemma Test.le_pd_map (A : Test p) (r : A.R →+* R)
    {I : Ideal R} (h : A.J.map r ≤ I) : A.J.map r ≤ pdIdeal p I :=
  Ideal.map_le_iff_le_comap.mpr fun {x} hx =>
    let ⟨y,hy,e⟩ := A.dp hx
    ⟨h (Ideal.mem_map_of_mem r hx),r y,h (Ideal.mem_map_of_mem r hy),
      by rw [← map_pow,e,map_mul,map_natCast]⟩

namespace Test

@[instance_reducible]
def viaIdeal (I : Ideal R) (reg : Regular p R) (hp : (p:R) ∈ I) (h : I ≤ pdIdeal p I) :
    Test p where
  R := R
  S := R ⧸ I
  red := Ideal.Quotient.mk I
  surj := Ideal.Quotient.mk_surjective
  p_zero := by rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]; exact hp
  dp {x} hx := by
    obtain ⟨y,hy,e⟩ := (h (Ideal.Quotient.eq_zero_iff_mem.mp hx)).2
    exact ⟨y,Ideal.Quotient.eq_zero_iff_mem.mpr hy,e⟩

variable {A B C : Test p}

def Flat (i : A.Hom B) : Prop :=
  letI := i.r.toAlgebra
  Module.Flat A.R B.R

def Linear (i : A.Hom B) (l : B.R →+ A.R) : Prop :=
  ∀ r x, l (i.r r * x) = r * l x

structure Cover (i : A.Hom B) : Prop where
  flat : Flat i
  split : ∃ l, Linear i l ∧ l 1 = 1

lemma Cover.inj {i : A.Hom B} (h : Cover i) :
    Function.Injective (Val.map p i.r) := by
  obtain ⟨l,hl,h1⟩ := h.split
  apply Function.LeftInverse.injective (g := Val.map p l)
  intro x
  obtain ⟨n,x,rfl⟩ := Val.exists_cls p x
  rw [Val.map_cls,Val.map_cls, ← mul_one (i.r x),hl,h1,mul_one]

lemma cover_of_free [Algebra A.R B.R] [Module.Free A.R B.R]
    (hinj : Function.Injective (algebraMap A.R B.R))
    (i : A.Hom B) (h : i.r = algebraMap A.R B.R) : Cover i := by
  constructor
  · unfold Flat
    rw [h,toAlgebra_algebraMap]
    exact inferInstanceAs (Module.Flat A.R B.R)
  · rcases subsingleton_or_nontrivial A.R with _ | _
    · exact ⟨0,fun _ _ => Subsingleton.elim ..,Subsingleton.elim ..⟩
    have : Nontrivial B.R := hinj.nontrivial
    let b := Module.Free.chooseBasis A.R B.R
    let j := Classical.choice b.index_nonempty
    let l := b.coord j ∘ₗ LinearMap.mulLeft A.R (b j)
    refine ⟨l.toAddMonoidHom, fun r x => ?_, ?_⟩
    · rw [h, ← Algebra.smul_def]
      exact l.map_smul ..
    · simp [l]

instance (A : Test p) : Algebra A.R A.S := A.red.toAlgebra

open scoped TensorProduct

/-- A free faithful extension gives a covering test lifting points. -/
lemma cover_extend (A : Test p) [Algebra A.R S] [Module.Free A.R S]
    (hinj : Function.Injective (algebraMap A.R S)) :
    ∃ (B : Test p) (i : A.Hom B), Cover i ∧
      ∃ f : A.S ⊗[A.R] S →+* B.S, ∀ x : A.S, f (x ⊗ₜ 1) = i.s x := by
  let I := A.J.map (algebraMap _ S)
  have hp : (p : S) ∈ I := by
    rw [← map_natCast (algebraMap A.R S)]
    exact Ideal.mem_map_of_mem _ A.red_p
  let B := viaIdeal I (Regular.flat (R := A.R)) hp (A.le_pd_map _ le_rfl)
  let i : A.Hom B := ofRing (algebraMap _ S) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  refine ⟨B,i,cover_of_free hinj i rfl,?_⟩
  let := (B.red.comp (algebraMap A.R S)).toAlgebra
  let f : A.S →ₐ[A.R] B.S := ⟨i.s,fun x => (i.comm x).symm⟩
  let g : S →ₐ[A.R] B.S := ⟨B.red,fun _ => rfl⟩
  exact ⟨(Algebra.TensorProduct.productMap f g).toRingHom, fun x => by simp [f]⟩

structure Square (i : A.Hom B) (j : A.Hom C) where
  out : Test p
  left : B.Hom out
  right : C.Hom out
  flat : Flat left
  comm : i.trans left = j.trans right
  ind {P : out.R → Prop} (x : out.R) (pure : ∀ y z, P (left.r y * right.r z))
    (add : ∀ y z, P y → P z → P (y+z)) : P x
  coeff (l : C.R →+ A.R) (hl : Linear j l) :
    ∃ m : out.R →+ B.R, ∀ y z, m (left.r y * right.r z) = y * i.r (l z)
  descend {Y : Test p} (f : B.Hom Y) (g : C.Hom Y) (h : i.trans f = j.trans g) :
    ∃ k : out.Hom Y, left.trans k = f ∧ right.trans k = g

private theorem square_exists (i : A.Hom B) (j : A.Hom C) (h : Flat j) :
    Nonempty (Square i j) := by
  let := i.r.toAlgebra
  let := j.r.toAlgebra
  have : Module.Flat A.R C.R := h
  let T := B.R ⊗[A.R] C.R
  let l : B.R →+* T := (Algebra.TensorProduct.includeLeft (R := A.R) (S := A.R)).toRingHom
  let r : C.R →+* T := (Algebra.TensorProduct.includeRight (R := A.R)).toRingHom
  have tm (y z) : l y * r z = y ⊗ₜ z := by simp [l,r,T,Algebra.TensorProduct.tmul_mul_tmul]
  let I := B.J.map l ⊔ C.J.map r
  have hp : (p:T) ∈ I := by
    rw [← map_natCast l]
    exact (le_sup_left : B.J.map l ≤ I) (Ideal.mem_map_of_mem _ B.red_p)
  let X := viaIdeal I (Regular.flat (R := B.R)) hp
    (sup_le (B.le_pd_map l le_sup_left) (C.le_pd_map r le_sup_right))
  let L : B.Hom X := ofRing l fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
    ((le_sup_left : B.J.map l ≤ I) (Ideal.mem_map_of_mem _ hx))
  let R : C.Hom X := ofRing r fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
    ((le_sup_right : C.J.map r ≤ I) (Ideal.mem_map_of_mem _ hx))
  refine ⟨X,L,R,?_, ?_,?_,?_,?_⟩
  · unfold Flat
    erw [show L.r.toAlgebra = (algebraMap B.R T).toAlgebra from rfl,
      toAlgebra_algebraMap (R := B.R) (S := T)]
    exact inferInstanceAs (Module.Flat B.R T)
  · ext x
    change algebraMap B.R T (algebraMap A.R B.R x) = r (algebraMap A.R C.R x)
    rw [← IsScalarTower.algebraMap_apply]
    exact (Algebra.TensorProduct.includeRight (R := A.R)).commutes x |>.symm
  · intro P x pure add
    have h' y z : P (y ⊗ₜ z) := tm y z ▸ pure y z
    exact TensorProduct.inductionOn x h' add
  · intro e he
    let f : C.R →ₗ[A.R] A.R := { e with map_smul' := he }
    refine ⟨((TensorProduct.rid A.R B.R).toLinearMap ∘ₗ f.lTensor B.R).toAddMonoidHom,
      fun y z => ?_⟩
    change (TensorProduct.rid A.R B.R) (f.lTensor B.R (l y * r z)) = _
    rw [tm,LinearMap.lTensor_tmul,TensorProduct.rid_tmul,Algebra.smul_def,mul_comm]
    rfl
  · intro Y f g e
    let := (i.trans f).r.toAlgebra
    let f' : B.R →ₐ[A.R] Y.R := ⟨f.r,fun _ => rfl⟩
    let g' : C.R →ₐ[A.R] Y.R := ⟨g.r,fun x => congr($(e.symm).r x)⟩
    let u := (Algebra.TensorProduct.productMap f' g').toRingHom
    have hl : u.comp l = f.r := by ext; simp [u,l,f']
    have hr : u.comp r = g.r := by ext; simp [u,r,g']
    have hu : I ≤ Y.J.comap u := by
      rw [sup_le_iff,Ideal.map_le_iff_le_comap,Ideal.map_le_iff_le_comap,
        Ideal.comap_comap,Ideal.comap_comap,hl,hr]
      exact ⟨fun _ => f.map_J,fun _ => g.map_J⟩
    exact ⟨ofRing u (fun _ hx => hu (Ideal.Quotient.eq_zero_iff_mem.mp hx)),
      Hom.ext hl, Hom.ext hr⟩

@[no_expose] def square (i : A.Hom B) (j : A.Hom C) (h : Flat j) : Square i j :=
  (square_exists i j h).some

namespace Square

variable {i : A.Hom B} {j : A.Hom C} (q : Square i j) {l : C.R →+ A.R}

def π (hl : Linear j l) : q.out.R →+ B.R := (q.coeff l hl).choose

lemma π_mul (hl : Linear j l) (y z) :
    q.π hl (q.left.r y * q.right.r z) = y * i.r (l z) :=
  (q.coeff l hl).choose_spec ..

lemma π_linear (hl : Linear j l) : Linear q.left (q.π hl) := by
  intro r x
  refine q.ind (P := fun x => q.π hl (q.left.r r * x) = r * q.π hl x) x (fun y z => ?_) (fun y z hy hz => ?_)
  · rw [← mul_assoc, ← map_mul, π_mul, π_mul, mul_assoc]
  · rw [map_add, mul_add, map_add, hy,hz,mul_add]

lemma π_left (hl : Linear j l) (y) :
    q.π hl (q.left.r y) = y * i.r (l 1) := by simpa using q.π_mul hl y 1

lemma π_right (hl : Linear j l) (z) :
    q.π hl (q.right.r z) = i.r (l z) := by simpa using q.π_mul hl 1 z

lemma val_descend (y : Val p B.R) (z : Val p C.R)
    (h : Val.map p q.left.r y = Val.map p q.right.r z)
    (hl : Linear j l) (h1 : l 1 = 1) :
    Val.map p i.r (Val.map p l z) = y := by
  have := congrArg (Val.map p (q.π hl)) h
  obtain ⟨_,_,rfl⟩ := Val.exists_cls p y
  obtain ⟨_,_,rfl⟩ := Val.exists_cls p z
  simpa [π_left,π_right,h1] using this.symm

end Square

end Test

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
