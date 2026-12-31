module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Inclusion
import Mathlib.Algebra.Colimit.DirectLimit

/-!
Here an Album is a category identified as "the bounded algebras".
It determines the category of *all* algebras via restricted Yoneda
(nerve): this is fully faithful, with essential image characterized by
the Sheet condition. Used to reduce rigidity to ordinary full affines.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite Function

variable {C : Type 1} [Category.{0} C]
variable {k : Type} [Field k] {s : Size}

lemma Size.poly (h : s.fits k) : s.fits (Polynomial k) :=
  (s.arrow s.nat h).inj (f := fun p n => p.coeff n) (by intro _ _ e; exact Polynomial.ext (congrFun e))

/-- A category identified as the bounded algebras. -/
structure Album (s : Size) (C : Type 1) [Category.{0} C] (k : Type) [Field k] where
  i : C ⥤ CommAlgCat.{0} k
  [full : i.Full]
  [faithful : i.Faithful]
  fits (X) : s.fits (i.obj X)
  field : s.fits k
  hit (A : CommAlgCat.{0} k) : s.fits A → i.essImage A

attribute [instance] Album.full Album.faithful

namespace Album

variable (L : Album s C k)

abbrev nerve : CommAlgCat.{0} k ⥤ Cᵒᵖ ⥤ Type :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj L.i.op

structure Pen where
  X : C
  x : L.i.obj X
  bij (A : CommAlgCat.{0} k) : Bijective (fun f : L.i.obj X ⟶ A => f x)

open Polynomial in
lemma pen : Nonempty L.Pen := by
  let A := CommAlgCat.of k (Polynomial k)
  obtain ⟨Y,⟨e⟩⟩ := L.hit A (Size.poly L.field)
  refine ⟨Y,e.inv X,fun B => ⟨fun f g h => (cancel_epi e.inv).mp ?_, fun b => ?_⟩⟩
  · suffices (e.inv ≫ f).hom = (e.inv ≫ g).hom by
      exact ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun this)
    exact Polynomial.algHom_ext h
  · refine ⟨e.hom ≫ CommAlgCat.ofHom (aeval b),?_⟩
    have w : e.hom (e.inv X) = X := ConcreteCategory.congr_hom e.inv_hom_id _
    change aeval b (e.hom (e.inv X)) = b
    rw [w,aeval_X]

variable {A B : CommAlgCat.{0} k} {X Y : C}

lemma both (x y : A) :
    ∃ (X : C) (f : L.i.obj X ⟶ A), x ∈ Set.range f.hom ∧ y ∈ Set.range f.hom := by
  let S := Algebra.adjoin k {x,y}
  obtain ⟨X,⟨e⟩⟩ := L.hit (.of k S)
    (s.adjoin L.field (s.countable ({x,y} : Set (↑A))))
  have h (z : A) (hz : z ∈ S) : z ∈ Set.range (e.hom ≫ CommAlgCat.ofHom S.val).hom :=
    ⟨e.inv ⟨z,hz⟩,congrArg S.val (ConcreteCategory.congr_hom e.inv_hom_id _)⟩
  exact ⟨X,_,h _ (Algebra.subset_adjoin (by simp)),h _ (Algebra.subset_adjoin (by simp))⟩

lemma point (p : L.Pen) (x : L.i.obj X) : ∃ f : p.X ⟶ X, L.i.map f p.x = x := by
  obtain ⟨a,h⟩ := (p.bij _).2 x
  obtain ⟨f,rfl⟩ := L.i.map_surjective a
  exact ⟨f,h⟩

instance : L.nerve.Faithful where
  map_injective {A B} f g e := by
    obtain ⟨p⟩ := L.pen
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    obtain ⟨u,rfl⟩ := (p.bij _).2 x
    have h : u ≫ f = u ≫ g :=
      ConcreteCategory.congr_hom (congr_app e (op p.X)) u
    exact ConcreteCategory.congr_hom h p.x

instance : L.nerve.Full where
  map_surjective {A B} η := by
    obtain ⟨p⟩ := L.pen
    choose t ht using (p.bij A).2
    let g {X} (a : L.i.obj X ⟶ A) : L.i.obj X ⟶ B := η.app (op X) a
    let f (x : A) := g (t x) p.x
    have gf {X} (a : L.i.obj X ⟶ A) (x : L.i.obj X) :
        f (a.hom x) = (g a).hom x := by
      obtain ⟨u,rfl⟩ := L.point p x
      have e : t (a.hom (L.i.map u p.x)) = L.i.map u ≫ a :=
        (p.bij _).1 (ht _)
      have w : g (L.i.map u ≫ a) = L.i.map u ≫ g a :=
        NatTrans.naturality_apply η u.op a
      unfold f
      rw [e,w]
      rfl
    have alg (c : k) : f (algebraMap _ _ c) = algebraMap _ _ c := by
      simpa only [AlgHom.commutes] using gf (t 0) (algebraMap _ _ c)
    let hom : A →ₐ[k] B := {
      toFun := f
      commutes' := alg
      map_zero' := by simpa using alg 0
      map_one' := by simpa using alg 1
      map_add' x y := by
        obtain ⟨_,a,⟨x,rfl⟩,y,rfl⟩ := L.both x y
        rw [← map_add,gf,gf,gf,map_add]
      map_mul' x y := by
        obtain ⟨_,a,⟨x,rfl⟩,y,rfl⟩ := L.both x y
        rw [← map_mul,gf,gf,gf,map_mul]
    }
    refine ⟨CommAlgCat.ofHom hom,?_⟩
    refine NatTrans.ext (funext (fun X => ConcreteCategory.hom_ext _ _ fun a => ?_))
    exact ConcreteCategory.hom_ext _ _ (gf a)

include L in
lemma measure (ι : Type) :
    s.fits ι ↔ ∃ X Y : C, Nonempty (ι ↪ (X ⟶ Y)) := by
  classical
  constructor
  · intro h
    obtain ⟨p⟩ := L.pen
    obtain ⟨Y,⟨e⟩⟩ := L.hit (.of k (ι → k)) (s.arrow h L.field)
    let x (i j : ι) : k := if i = j then 1 else 0
    choose f hf using fun i => L.point p (e.inv (x i))
    refine ⟨p.X,Y,⟨f,fun i j w => ?_⟩⟩
    have m : Injective (ConcreteCategory.hom e.inv) := LeftInverse.injective
      (g := e.hom) (ConcreteCategory.congr_hom e.inv_hom_id)
    have eq : x i = x j := m (by rw [← hf,← hf,w])
    by_contra n
    simpa [x,n] using congrFun eq j
  · rintro ⟨X,Y,⟨a⟩⟩
    refine (s.arrow (L.fits X) (L.fits Y)).inj (f := fun i => L.i.map (a i)) ?_
    exact fun _ _ e => a.injective (L.i.map_injective (ConcreteCategory.hom_ext _ _ (congrFun e)))

end Album

variable {P : Cᵒᵖ ⥤ Type}

/-- Directed union of representables. Furthermore at any X boundedly many
elements are simultaneously captured in a single piece. -/
structure Sheet (s : Size) (P : Cᵒᵖ ⥤ Type) where
  I : Type
  d : I → C
  z i : P.obj (op (d i))
  inj i X : Injective (fun f : X ⟶ d i => P.map f.op (z i))
  pair i j : ∃ h, (∃ f, P.map (Quiver.Hom.op f) (z h) = z i) ∧ (∃ f, P.map (Quiver.Hom.op f) (z h) = z j)
  capture {ι : Type} (h : s.fits ι) {X} (x : ι → P.obj (op X)) :
    ∃ i, ∀ j, ∃ f : X ⟶ d i, P.map f.op (z i) = x j

namespace Album

lemma write (L : Album s C k) (A) : Nonempty (Sheet s (L.nerve.obj A)) := by
  let I := {S : Subalgebra k A // s.fits S}
  choose d h using fun i : I => L.hit (.of k i.val) i.property
  let e i := (h i).some
  let z i := (e i).hom ≫ CommAlgCat.ofHom i.val.val
  have sub i x : z i x ∈ i.val := ((e i).hom x).property
  have factor {X} (a : L.i.obj X ⟶ A) (i : I) (g : ∀ x, a x ∈ i.val) :
      ∃ f : X ⟶ d i, L.i.map f ≫ z i = a := by
    obtain ⟨f,w⟩ := L.i.map_surjective
      (CommAlgCat.ofHom (a.hom.codRestrict i.val g) ≫ (e i).inv)
    exact ⟨f, by rw [w,Category.assoc]; unfold z; rw [Iso.inv_hom_id_assoc]; rfl⟩
  refine ⟨I,d,z,?_,?_,?_⟩
  · intro i X f g p
    apply L.i.map_injective
    rw [← cancel_mono (e i).hom]
    exact ConcreteCategory.hom_ext _ _ (fun x =>
      Subtype.ext (ConcreteCategory.congr_hom (f := L.i.map f ≫ z i)
        (g := L.i.map g ≫ z i) p x))
  · intro i j
    let r : Set A := ↑i.val ∪ ↑j.val
    let t : I := ⟨Algebra.adjoin k r,
      s.adjoin L.field (s.union i.property j.property)⟩
    exact ⟨t,
      factor (z i) t (fun x => Algebra.subset_adjoin (s := r) (.inl (sub i x))),
      factor (z j) t (fun x => Algebra.subset_adjoin (s := r) (.inr (sub j x)))⟩
  · intro ι b X x
    change ι → (L.i.obj X ⟶ A) at x
    let g (p : ι × (L.i.obj X)) := x p.1 p.2
    let t : I := ⟨_,s.adjoin L.field ((s.prod b (L.fits X)).range g)⟩
    exact ⟨t, fun j => factor (x j) t (fun y =>
      Algebra.subset_adjoin (s := Set.range g) ⟨(j,y),rfl⟩)⟩

end Album
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite Function

variable {C : Type 1} [Category.{0} C]
variable {k : Type} [Field k] {s : Size}

lemma unionAlg {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (A : ι → CommAlgCat.{0} k)
    (g : ∀ ⦃i j⦄, i ≤ j → (A i ⟶ A j))
    (r : ∀ i, g (le_refl i) = 𝟙 _)
    (t : ∀ ⦃i j k⦄ (p : i ≤ j) (q : j ≤ k), g p ≫ g q = g (p.trans q))
    (m : ∀ ⦃i j⦄ (p : i ≤ j), Injective (g p).hom) :
    ∃ (B : CommAlgCat.{0} k) (b : ∀ i, A i ⟶ B),
      (∀ ⦃i j⦄ (p : i ≤ j), g p ≫ b j = b i) ∧
      (∀ i, Injective (b i).hom) ∧ (∀ x : B, ∃ i, x ∈ Set.range (b i).hom) := by
  let F := fun i => ↥(A i)
  let f i j (p : i ≤ j) := (g p).hom
  have : DirectedSystem F (fun i j p => f i j p) :=
    ⟨fun _ => ConcreteCategory.congr_hom (r _),
      fun _ _ _ p q => ConcreteCategory.congr_hom (t p q)⟩
  refine ⟨.of k (DirectLimit F f),fun i => CommAlgCat.ofHom (DirectLimit.Algebra.of F f i),
    fun _ _ p => ConcreteCategory.hom_ext _ _
      (DirectLimit.Algebra.of_f (G := F) (R := k) (f := f) p),?_,?_⟩
  · intro i x y e
    obtain ⟨_,p,q,h⟩ := Quotient.eq.mp e
    exact m p h
  · intro x
    obtain ⟨⟨i,y⟩,e⟩ := Quotient.exists_rep x
    exact ⟨i,y,e⟩

lemma algFactor {A B T : CommAlgCat.{0} k} (b : B ⟶ T)
    (h : Injective b.hom) (a : A ⟶ T) (g : ∀ x, a x ∈ Set.range b.hom) :
    ∃ f, f ≫ b = a := by
  let e := AlgEquiv.ofInjective b.hom h
  let r := a.hom.codRestrict b.hom.range g
  refine ⟨CommAlgCat.ofHom (e.symm.toAlgHom.comp r),?_⟩
  exact ConcreteCategory.hom_ext _ _ fun x =>
    congrArg Subtype.val (e.apply_symm_apply (r x))

namespace Sheet

variable {P : Cᵒᵖ ⥤ Type} (L : Album s C k) (S : Sheet s P)

structure Read where
  B : CommAlgCat.{0} k
  b (j) : L.i.obj (S.d j) ⟶ B
  inj j : Injective (b j).hom
  all (x : B) : ∃ j, x ∈ Set.range (b j).hom
  comm {i j} (f : S.d i ⟶ S.d j) :
    P.map f.op (S.z j) = S.z i → L.i.map f ≫ b j = b i

lemma compose {X} {i j} (f : S.d i ⟶ S.d j) (h : P.map f.op (S.z j) = S.z i)
    (g : X ⟶ S.d i) :
    P.map (g ≫ f).op (S.z j) = P.map g.op (S.z i) := by
  rw [op_comp,Functor.map_comp_apply,h]

lemma map_inj {i j} (f : S.d i ⟶ S.d j) (h : P.map f.op (S.z j) = S.z i) :
    Injective (L.i.map f).hom := by
  obtain ⟨p⟩ := L.pen
  intro x y e
  obtain ⟨a,rfl⟩ := L.point p x
  obtain ⟨b,rfl⟩ := L.point p y
  have w : a ≫ f = b ≫ f :=
    L.i.map_injective (by rw [Functor.map_comp,Functor.map_comp]; exact (p.bij _).1 e)
  have u : a = b := S.inj i _ ((S.compose f h a).symm.trans (by
    rw [w]
    exact S.compose f h b))
  rw [u]

lemma read : Nonempty (S.Read L) := by
  let : Preorder S.I := {
    le i j := ∃ f : S.d i ⟶ S.d j, P.map f.op (S.z j) = S.z i
    le_refl i := ⟨𝟙 _,by simp⟩
    le_trans _ _ _ := by
      rintro ⟨f,h⟩ ⟨g,q⟩
      exact ⟨_,(S.compose g q f).trans h⟩
  }
  have : Nonempty S.I := by
    obtain ⟨p⟩ := L.pen
    obtain ⟨i,_⟩ := S.capture (s.countable Empty) (X := p.X) Empty.elim
    exact ⟨i⟩
  have : IsDirectedOrder S.I := ⟨S.pair⟩
  choose g hg using show ∀ ⦃i j : S.I⦄, i ≤ j →
      ∃ f : S.d i ⟶ S.d j, P.map f.op (S.z j) = S.z i from fun _ _ e => e
  have eq {i j} (f : S.d i ⟶ S.d j) (h : P.map f.op (S.z j) = S.z i) :
      g (show i ≤ j from ⟨f,h⟩) = f := S.inj j _ ((hg ⟨f,h⟩).trans h.symm)
  obtain ⟨B,b,c,m,v⟩ := unionAlg (fun i => L.i.obj (S.d i))
    (fun _ _ p => L.i.map (g p))
    (fun i => by rw [eq (𝟙 (S.d i)) (by simp),L.i.map_id])
    (fun _ _ _ p q => by rw [← Functor.map_comp, eq _ ((S.compose _ (hg q) _).trans (hg p))])
    (fun _ _ p => S.map_inj L _ (hg p))
  exact ⟨B,b,m,v,fun f h => by rw [← eq f h]; exact c _⟩

lemma piece {X} (x : P.obj (op X)) : ∃ i, ∃ f : X ⟶ S.d i, P.map f.op (S.z i) = x := by
  obtain ⟨i,w⟩ := S.capture s.nat (fun _ => x)
  exact ⟨i,w 0⟩

namespace Read

variable {L S} (R : S.Read L)

lemma iff {X i j} (f : X ⟶ S.d i) (g : X ⟶ S.d j) :
    P.map f.op (S.z i) = P.map g.op (S.z j) ↔
      L.i.map f ≫ R.b i = L.i.map g ≫ R.b j := by
  obtain ⟨n,⟨a,h⟩,b,w⟩ := S.pair i j
  rw [← S.compose _ h f, ← S.compose _ w g, ← R.comm _ h, ← R.comm _ w,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  refine (S.inj n _).eq_iff.trans ⟨fun e => by rw [e], fun e => ?_⟩
  exact L.i.map_injective (ConcreteCategory.hom_ext _ _ fun x =>
    R.inj _ (ConcreteCategory.congr_hom e x))

lemma functions :
    ∃ φ : ∀ X, P.obj (op X) → (L.i.obj X ⟶ R.B),
      ∀ {i X} (f : X ⟶ S.d i), φ _ (P.map f.op (S.z i)) = L.i.map f ≫ R.b i := by
  choose i g w using @piece _ _ _ _ S
  exact ⟨fun X x => L.i.map (g x) ≫ R.b (i x),
    fun f => (R.iff _ f).mp (w _)⟩

lemma represented : Nonempty (P ≅ L.nerve.obj R.B) := by
  obtain ⟨φ,h⟩ := R.functions
  let c : P ⟶ L.nerve.obj R.B := {
    app X := ↾(φ X.unop)
    naturality := by
      rintro ⟨X⟩ ⟨Y⟩ g
      apply ConcreteCategory.hom_ext
      intro x
      change φ Y (P.map g x) = L.i.map g.unop ≫ φ X x
      obtain ⟨i,f,rfl⟩ := S.piece x
      rw [h,← Category.assoc, ← Functor.map_comp, ← h, op_comp,
        Functor.map_comp_apply]
      rfl
  }
  suffices IsIso c from ⟨asIso c⟩
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨X⟩
  rw [isIso_iff_bijective]
  change Bijective (φ X)
  constructor
  · intro x y e
    obtain ⟨i,f,rfl⟩ := S.piece x
    obtain ⟨j,g,rfl⟩ := S.piece y
    rw [h,h] at e
    exact (R.iff _ _).mpr e
  · intro a
    obtain ⟨p⟩ := L.pen
    have surj (x : L.i.obj X) : ∃ y, φ p.X y p.x = a x := by
      obtain ⟨j,b,e⟩ := R.all (a x)
      obtain ⟨f,rfl⟩ := L.point p b
      exact ⟨P.map f.op (S.z j),by rw [h]; exact e⟩
    choose y hy using surj
    obtain ⟨i,w⟩ := S.capture (L.fits X) y
    have bound x : a x ∈ Set.range (R.b i).hom := by
      obtain ⟨f,hf⟩ := w x
      rw [← hy x,← hf,h]
      exact ⟨_,rfl⟩
    obtain ⟨f,e⟩ := algFactor (R.b i) (R.inj _) a bound
    obtain ⟨f,rfl⟩ := L.i.map_surjective f
    exact ⟨_, (h f).trans e⟩

end Read

include S in
lemma represent : L.nerve.essImage P := by
  obtain ⟨R⟩ := S.read L
  obtain ⟨c⟩ := R.represented
  exact ⟨_,⟨c.symm⟩⟩

end Sheet
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
