module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Upper

/-!
# Hulls of local data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


variable {p : Primes} {T R : Type} [CommRing T] [Algebra ℤ_[p] T] [TopologicalSpace T]
    [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]

structure Hull (X : Start p) (S : Finset Primes) (c : (q : Primes) → Mode p q)
    (e : ℕ) (k : Residue p T) where
  residue : k.Local
  y (q : S) : GRep (Gq q) T
  lift (q : S) : Lift k (X.r.loc q.val) (y q)
  allows (q : S) : q.val ≠ p → (c q).Allows (y q)
  x : Fin e → T
  gen : Generated p y x
  van (i) : k (x i) = 0

namespace Hull

variable {X : Start p} {S Q : Finset Primes} {c : (q : Primes) → Mode p q}
    {e : ℕ} {k : Residue p T} (h : Hull X S c e k)

include h in
theorem cover [IsTopologicalRing T] [T2Space T] [ContinuousSMul ℤ_[p] T] [Module.Finite ℤ_[p] T]
    (bg : Budget X S Q e) (hp : p ∈ S) (valid : ∀ q ∈ S, q ≠ p → (c q).Valid (X.r.loc q)) :
    ∃ (P : Plan k) (C : Cover P.w (Q.card+2)), C.Full := by
  refine local_cover hp h.y h.x h.gen.detect
    (here X.odd X.two_ne h.residue (h.lift ⟨p,hp⟩)) ?_ (by rw [bg.eq];omega)
  exact fun P q hq => Away.mode X.two_ne hq (h.lift q) P
    (valid q q.prop hq) (h.allows q hq)


section Family

variable {k' : Residue p R} (h' : Hull X S c e k')
    {A : Type} [CommRing A] [TopologicalSpace A] [Algebra ℤ_[p] A]
    (y : (q : S) → GRep (Gq q) A) (x : Fin e → A)
    (f : A →ₐ[ℤ_[p]] T) (g : A →ₐ[ℤ_[p]] R)
    (yf : ∀ q, Along (y q) (h.y q) f) (yg : ∀ q, Along (y q) (h'.y q) g)
    (xf : ∀ i, f (x i) = h.x i) (xg : ∀ i, g (x i) = h'.x i)

include yf xf in
lemma onto : Function.Surjective f := by
  apply f.range_eq_top.mp
  exact h.gen _ (fun q a i j => ⟨_,congrArg (fun z : Mat T => z i j) (yf q a)⟩)
    (fun i => ⟨_,xf i⟩)

variable (gen : Generated p y x)
    (sep : ∀ a b, f a = f b → g a = g b → a = b)
    (unit : ∀ a, IsUnit (f a) → IsUnit (g a) → IsUnit a)

include yf yg xf xg gen in
lemma common : k.comp f = k'.comp g := by
  have : (k.comp f).equalizer (k'.comp g) = ⊤ := by
    refine gen _ (fun q a i j => ?_) (fun i => ?_)
    · have l := (yf q).trans (h.lift q).red
      have r := (yg q).trans (h'.lift q).red
      exact congrArg (fun z : Mat _ => z i j) ((l a).trans (r a).symm)
    · change k (f _) = k' (g _)
      rw [xf,xg,h.van,h'.van]
  exact DFunLike.ext _ _ fun a => show a ∈ (k.comp f).equalizer (k'.comp g) by rw [this]; trivial

include yf yg xf xg gen sep unit

lemma create :
    ∃ H : Hull X S c e (k.comp f),
      Function.Surjective f ∧ (∀ q, Along (H.y q) (h.y q) f) ∧
      (∀ q, Along (H.y q) (h'.y q) g) := by
  have res : Residue.Local (k.comp f) := by
    intro a ha
    apply unit a (h.residue ha)
    rw [common h h' y x f g yf yg xf xg gen] at ha
    exact h'.residue ha
  have lift (q : S) : Lift (k.comp f) (X.r.loc q.val) (y q) := by
    refine ⟨fun a => sep _ _ ?_ ?_,(yf q).trans (h.lift q).red⟩
    · rw [AlgHom.map_det,yf q a,(h.lift q).cyclo,AlgHom.commutes]
    · rw [AlgHom.map_det,yg q a,(h'.lift q).cyclo,AlgHom.commutes]
  have allows (q : S) (hq : q.val ≠ p) : (c q).Allows (y q) :=
    allows_of_family (fun _ _ he => sep _ _
      (he _ f (yf q) (h.allows q hq)) (he _ g (yg q) (h'.allows q hq)))
  have van i : k (f (x i)) = 0 := by rw [xf,h.van]
  exact ⟨⟨res,y,lift,allows,x,gen,van⟩,onto h y x f yf xf,yf,yg⟩

end Family

private lemma span (y : (q : S) → GRep (Gq q) T) (x : Fin e → T) :
    ∃ (A : Subalgebra ℤ_[p] T)
      (z : (q : S) → GRep (Gq q) A) (w : Fin e → A),
      Generated p z w ∧ (∀ q, Along (z q) (y q) A.val) ∧ ∀ i, A.val (w i) = x i := by
  let s : Set T := Set.range x ∪ {a | ∃ q g i j, y q g i j = a}
  let A := Algebra.adjoin ℤ_[p] s
  let w i : A := ⟨x i,Algebra.subset_adjoin (.inl ⟨i,rfl⟩)⟩
  let z q := sub (y q) A (fun g i j => Algebra.subset_adjoin (.inr ⟨q,g,i,j,rfl⟩))
  refine ⟨A,z,w,fun B hy hx => top_unique ?_,fun q g => rfl,fun i => rfl⟩
  have e : A ≤ B.map A.val := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨q,g,i,j,rfl⟩)
    · exact ⟨_,hx i,rfl⟩
    · exact ⟨_,hy q g i j,rfl⟩
  intro a _
  obtain ⟨b,hb,eq⟩ := e a.prop
  exact (show b = a from Subtype.ext eq) ▸ hb

private lemma fst {G : Type} [TopologicalSpace G] [Monoid G] (ρ : GRep G T) (σ : GRep G R) :
    Along (p:=p) (R:=T × R) (B.product (G:=G) (R:=T) (T:=R) ρ σ) ρ (AlgHom.fst ℤ_[p] _ _) := fun _ => rfl

private lemma snd {G : Type} [TopologicalSpace G] [Monoid G] (ρ : GRep G T) (σ : GRep G R) :
    Along (p:=p) (R:=T × R) (B.product (G:=G) (R:=T) (T:=R) ρ σ) σ (AlgHom.snd ℤ_[p] _ _) := fun _ => rfl

/-- Form the hull of two local tuples. -/
theorem join [IsTopologicalRing T] [T2Space T] [ContinuousSMul ℤ_[p] T] [Module.Finite ℤ_[p] T]
    [IsTopologicalRing R] [T2Space R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R]
    {k' : Residue p R} (h' : Hull X S c e k') {P : Prop}
    (cont : ∀ {A : Type} [CommRing A] [TopologicalSpace A] [Algebra ℤ_[p] A]
      [IsTopologicalRing A] [T2Space A] [ContinuousSMul ℤ_[p] A] [Module.Finite ℤ_[p] A]
      {kA : Residue p A} (H : Hull X S c e kA)
      (f : A →ₐ[ℤ_[p]] T) (g : A →ₐ[ℤ_[p]] R),
      Function.Surjective f → (∀ q, Along (H.y q) (h.y q) f) →
        (∀ q, Along (H.y q) (h'.y q) g) → P) : P := by
  obtain ⟨A,y,x,gen,hy,hx⟩ := span (p:=p) (S:=S) (T:=T × R) (fun q => B.product (R:=T) (T:=R) (h.y q) (h'.y q))
    (fun i => (h.x i,h'.x i))
  let f := (AlgHom.fst ..).comp A.val
  let g := (AlgHom.snd ..).comp A.val
  obtain ⟨H,onto,l,r⟩ := create h h' y x f g
    (fun q => (hy q).trans (fst _ _))
    (fun q => (hy q).trans (snd _ _))
    (fun i => congrArg Prod.fst (hx i)) (fun i => congrArg Prod.snd (hx i))
    gen (fun _ _ l r => Subtype.ext (Prod.ext l r))
    (fun a l r => Residue.isUnit_sub (Prod.isUnit_iff.mpr ⟨l,r⟩))
  have : IsTopologicalRing A := A.toSubring.instIsTopologicalRing
  have : Module.Finite ℤ_[p] A := Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  exact cont H f g onto l r

def ground
    (y : (q : S) → GRep (Gq q) ℤ_[p]) (hy : ∀ q : S, LocalRestore (X.r.loc q) (y q))
    (hc : ∀ q : S, q.val ≠ p → (c q).Allows (y q)) :
    Hull X S c e (Algebra.ofId ℤ_[p] (ZMod p)) where
  residue := by
    intro x hx
    rw [PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt ((red_eq_zero x).mpr) hx))
  y := y
  lift q := ⟨(hy q).cyclo,fun g => by rw [← (hy q).red];rfl⟩
  allows := hc
  x _ := 0
  gen A _ _ := top_unique (fun z _ => A.algebraMap_mem z)
  van _ := map_zero _

end Hull
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
