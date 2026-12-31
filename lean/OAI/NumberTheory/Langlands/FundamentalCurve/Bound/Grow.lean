module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Inclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Stretch

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
Find stretches above a bounded prescription. A Skolem hull argument,
closing under countable-arity operations which copy countable diagrams.
-/

open Function Filter

namespace Grow

inductive Tree (X I : Type)
  | leaf (x : X)
  | node (i : I) (children : ℕ → Tree X I)

variable {X I A : Type}

def read : Tree X I → List ℕ → X ⊕ I
  | .leaf x, _ => .inl x
  | .node i _, [] => .inr i
  | .node _ c, n :: p => read (c n) p

lemma read_inj : Function.Injective (read (X := X) (I := I)) := by
  intro a b h
  induction a generalizing b with
  | leaf x =>
    cases b <;> simpa [read] using congrFun h []
  | node i c ih =>
    cases b with
    | leaf x => simpa [read] using congrFun h []
    | node j d =>
      congr
      · simpa [read] using congrFun h []
      · exact funext fun n => ih n (funext fun p => by simpa [read] using congrFun h (n :: p))

def eval (f : X → A) (g : I → (ℕ → A) → A) : Tree X I → A
  | .leaf x => f x
  | .node i c => g i (fun n => eval f g (c n))

lemma close {s : Size} (f : X → A) (hx : s.fits X)
    (g : I → (ℕ → A) → A) (hi : s.fits I) :
    ∃ S : Set A, s.fits S ∧ (∀ x, f x ∈ S) ∧
      ∀ i a, (∀ n, a n ∈ S) → g i a ∈ S := by
  have e : s.fits (Tree X I) :=
    (s.arrow (s.countable _) (s.sum hx hi)).inj read_inj
  refine ⟨_, e.range (eval f g), fun x => ⟨.leaf x, by simp [eval]⟩, ?_⟩
  intro i a h
  choose t ht using h
  exact ⟨.node i t, by rw [eval,funext ht]⟩

variable [CommRing A]

abbrev Tri := ℕ × ℕ × ℕ
abbrev Table := Set Tri × Set Tri × Set ℕ

def table (x : ℕ → A) : Table :=
  ( {p | x p.1 + x p.2.1 = x p.2.2},
    {p | x p.1 * x p.2.1 = x p.2.2},
    {n | x n = 0})

def Valid (t : Table) (P : Set ℕ) (pins x : ℕ → A) : Prop :=
  table x = t ∧ ∀ n ∈ P, x n = pins n

abbrev Ops := Table × Set ℕ × ℕ

def op (i : Ops) (pins : ℕ → A) : A := by
  classical
  exact if h : ∃ x, Valid i.1 i.2.1 pins x then h.choose i.2.2 else 0

/-- Copy a countable set into S preserving its addition and multiplication
tables, nonzero elements, and any entries already in S. -/
def Copies (S : Set A) : Prop :=
  ∀ (U : Set A), U.Countable → ∃ f : A → S,
    (∀ x ∈ U, x ∈ S → (f x).val = x) ∧
    (∀ x ∈ U, x ≠ 0 → (f x).val ≠ 0) ∧
    (∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → (f x).val + (f y).val = (f (x+y)).val) ∧
    (∀ x ∈ U, ∀ y ∈ U, x * y ∈ U → (f x).val * (f y).val = (f (x*y)).val)

lemma copies (S : Set A) (z : (0:A) ∈ S)
    (g : ∀ i a, (∀ n, a n ∈ S) → op i a ∈ S) : Copies S := by
  classical
  intro U hu
  obtain ⟨x,e⟩ := (hu.insert 0).exists_eq_range (Set.insert_nonempty ..)
  let idx := invFun x
  have id (a) (h : a ∈ U) : x (idx a) = a :=
    invFun_eq (by change a ∈ Set.range x; rw [← e]; exact Set.mem_insert_of_mem _ h)
  let P := {n | x n ∈ S}
  let pins n := if n ∈ P then x n else 0
  have hp (n) : pins n ∈ S := by unfold pins; split; assumption; exact z
  have w : ∃ y, Valid (table x) P pins y := ⟨x,rfl,fun n h => by simp [pins,h]⟩
  let y := w.choose
  have hy (n) : y n ∈ S := by
    have h := g (table x,P,n) pins hp
    rw [op,dite_eq_left w] at h
    exact h
  obtain ⟨eq,p⟩ : Valid (table x) P pins y := w.choose_spec
  simp only [table,Prod.mk.injEq,Set.ext_iff,Set.mem_ofPred_eq] at eq
  refine ⟨fun a => ⟨_,hy (idx a)⟩, fun a h ha => ?_, fun a h hn z' => ?_,
    fun a ha b hb h => (eq.1 (idx a,idx b,idx (a+b))).mpr ?_,
    fun a ha b hb h => (eq.2.1 (idx a,idx b,idx (a*b))).mpr ?_⟩
  · have hn : idx a ∈ P := by simpa [P,id a h]
    change y (idx a) = a
    rw [p _ hn]
    simp [pins,hn,id a h]
  · exact hn ((id a h).symm.trans ((eq.2.2 _).mp z'))
  · simp [id _ ha,id _ hb,id _ h]
  · simp [id _ ha,id _ hb,id _ h]

variable {k : Type} [CommRing k] [Algebra k A]

lemma hull {s : Size} (hk : s.fits k) (f : X → A) (h : s.fits X) :
    ∃ B : Subalgebra k A, s.fits B ∧ (∀ x, f x ∈ B) ∧ Copies (B : Set A) := by
  have ok : s.fits Ops := by
    have t := s.pow (s.countable Tri)
    exact s.prod (s.prod t (s.prod t (s.pow s.nat))) (s.prod (s.pow s.nat) s.nat)
  obtain ⟨S,hs,i,c⟩ := close (Sum.elim f (algebraMap k A)) (s.sum h hk) op ok
  have alg (r) : algebraMap k A r ∈ S := i (.inr r)
  have cp := copies S (by simpa using alg 0) c
  refine ⟨{
    carrier := S
    zero_mem' := by simpa using alg 0
    one_mem' := by simpa using alg 1
    algebraMap_mem' := alg
    add_mem' := ?_
    mul_mem' := ?_
  }, hs, fun x => i (.inl x), cp⟩
  swap
  · intro a b ha hb
    obtain ⟨g,j,_,w,_⟩ := cp {a,b,a+b} (by simp)
    have e := w a (by simp) b (by simp) (by simp)
    rw [j a (by simp) ha,j b (by simp) hb] at e
    rw [e]; exact (g _).property
  · intro a b ha hb
    obtain ⟨g,j,_,_,w⟩ := cp {a,b,a*b} (by simp)
    have e := w a (by simp) b (by simp) (by simp)
    rw [j a (by simp) ha,j b (by simp) hb] at e
    rw [e]; exact (g _).property

lemma stretch (B : Subalgebra k A) (cp : Copies (B : Set A)) :
    Stretch (CommAlgCat.ofHom B.val).op := by
  let U := {s : Set A // s.Countable}
  have : Nonempty U := ⟨⟨_,Set.countable_empty⟩⟩
  have : IsDirectedOrder U := ⟨fun s t => ⟨⟨_,s.property.union t.property⟩,
    Set.subset_union_left,Set.subset_union_right⟩⟩
  have cnt : CountableInterFilter (atTop : Filter U) := by
    constructor
    intro S hs h
    have := hs.to_subtype
    choose b hb using fun s : S => mem_atTop_sets.mp (h _ s.property)
    refine mem_atTop_sets.mpr ⟨⟨_,Set.countable_iUnion (fun s => (b s).property)⟩,
      fun t ht s h => hb ⟨s,h⟩ _ ?_⟩
    exact fun _ x => ht (Set.mem_iUnion.mpr ⟨_,x⟩)
  choose f eq nz add mul using fun s : U => cp s.val s.property
  let g (x : A) : U → B := fun s => f s x
  have ev (x) : ∀ᶠ s : U in atTop, x ∈ s.val :=
    (eventually_ge_atTop (⟨_,Set.countable_singleton x⟩ : U)).mono fun _ h => h rfl
  have diag (x : B) : (g x : Germ (atTop : Filter U) B) = (x : Germ (atTop : Filter U) B) :=
    Germ.coe_eq.mpr ((ev _).mono fun s h => Subtype.ext (eq s _ h x.property))
  let e : A →+* Germ (atTop : Filter U) B := {
    toFun x := g x
    map_one' := diag 1
    map_zero' := diag 0
    map_add' x y := Germ.coe_eq.mpr
      ((((ev x).and (ev y)).and (ev _)).mono fun s h =>
        Subtype.ext (add s _ h.1.1 _ h.1.2 h.2).symm)
    map_mul' x y := Germ.coe_eq.mpr
      ((((ev x).and (ev y)).and (ev _)).mono fun s h =>
        Subtype.ext (mul s _ h.1.1 _ h.1.2 h.2).symm)
  }
  exact ⟨U,_,cnt,inferInstance,e,diag, fun x hx =>
    (ev x).mono fun s h w => nz s x h hx (congrArg Subtype.val w)⟩

theorem grow {s : Size} (hk : s.fits k) (f : X → A) (h : s.fits X) :
    ∃ B : Subalgebra k A, s.fits B ∧ (∀ x, f x ∈ B) ∧
      Stretch (CommAlgCat.ofHom B.val).op := by
  obtain ⟨B,h,i,c⟩ := hull hk f h
  exact ⟨B,h,i,stretch B c⟩

end Grow
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite
variable {k : Type} [CommRing k] {s : Size}

lemma grow (hk : s.fits k) {T A B : Aff k} (a : T ⟶ A) (b : T ⟶ B)
    (ha : s.ok A) (hb : s.ok B) :
    ∃ (C : Aff k) (c : T ⟶ C) (p : C ⟶ A) (q : C ⟶ B),
      s.ok C ∧ Stretch c ∧ c ≫ p = a ∧ c ≫ q = b := by
  obtain ⟨S,h,m,st⟩ := Grow.grow hk (Sum.elim a.unop.hom b.unop.hom) (s.sum ha hb)
  exact ⟨_,_, (CommAlgCat.ofHom (a.unop.hom.codRestrict S (fun i => m (.inl i)))).op,
    (CommAlgCat.ofHom (b.unop.hom.codRestrict S (fun i => m (.inr i)))).op,
    h,st,rfl,rfl⟩

lemma Stretch.epi {A B : Aff k} {c : A ⟶ B} (h : Stretch c) : Epi c := Size.epi h.injective
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
