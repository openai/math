module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Group
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Flat

/-!
# Points of relative Frobenius

Lifting and descent on Frobenius fibers, phrased as criteria on
ordinary points. The base need not have characteristic p.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.Scheme
namespace Hom

variable {X S Y : Scheme.{0}} {R B : Type} [CommRing R] [CommRing B]
  (f : X ⟶ S) (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- Lift along Frobenius over a faithfully flat extension. -/
lemma frob_lift [Smooth f] (h : (p : R) = 0) (s : S.pt R) (y : X.pt R)
    (hy : f.pt y = s.map (powMapChar R p h n)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Module.FaithfullyFlat R B)
      (h' : (p : B) = 0) (x : X.pt B),
      f.pt x = s.map (algebraMap R B) ∧
      x.map (powMapChar B p h' n) = y.map (algebraMap R B) := by
  let sqX := IsPullback.of_hasPullback f s.hom
  let j := Limits.pullback.fst f s.hom
  let g := Limits.pullback.snd f s.hom
  let sq := IsPullback.of_hasPullback g ((Sp R).iterateFrobenius p (natCast_zero_Sp p h) n)

  let outer := sq.paste_horiz sqX
  let w : y.hom ≫ f = 𝟙 (Sp R) ≫
      ((Sp R).iterateFrobenius p (natCast_zero_Sp p h) n) ≫ s.hom := by
    rw [Category.id_comp, iterateFrobenius_Sp' p h]
    exact congrArg Scheme.pt.hom hy
  obtain ⟨B, _, _, _, x, hx⟩ := sq.relFrob.exists_pt_faithfullyFlat
    (R := R) ⟨outer.lift y.hom (𝟙 _) w⟩
  have hx' : x.hom ≫ sq.relFrob =
      Sp.map (algebraMap R B) ≫ outer.lift y.hom (𝟙 _) w := congrArg Scheme.pt.hom hx
  have h' : (p : B) = 0 := by rw [← map_natCast (algebraMap R B), h, map_zero]
  refine ⟨B, inferInstance, inferInstance, inferInstance, h', j.pt x, ?_, ?_⟩
  · refine Scheme.pt.ext ?_
    change (x.hom ≫ Limits.pullback.fst f s.hom) ≫ f = Sp.map _ ≫ s.hom
    rw [Category.assoc, sqX.w]
    have hxg : x.hom ≫ g = Sp.map (algebraMap R B) := by
      rw [← sq.relFrob_snd, ← Category.assoc, hx', Category.assoc, outer.lift_snd, Category.comp_id]
    rw [← Category.assoc, hxg]
  · rw [← Scheme.pt.pt_map, ← iterateFrobenius_pt' _ _ (g.natCast_zero p (natCast_zero_Sp p h)) _ h', ← sq.relFrob_fst,
      Scheme.pt.pt_comp, hx, Scheme.pt.pt_map, Scheme.pt.pt_map]
    congr 1
    rw [← Scheme.pt.pt_comp]
    exact Scheme.pt.ext (outer.lift_fst ..)


/-- Invariant under pairs coinciding after Frobenius. -/
def FrInvariant (g : X ⟶ Y) : Prop :=
  ∀ {A : Type} [CommRing A] (h : (p : A) = 0) (x x' : X.pt A),
    f.pt x = f.pt x' →
    x.map (powMapChar A p h n) = x'.map (powMapChar A p h n) →
    g.pt x = g.pt x'

open Algebra.TensorProduct
open scoped TensorProduct

/-- Pointwise descent through Frobenius. -/
lemma frob_desc [Smooth f] (g : X ⟶ Y) (hg : f.FrInvariant p n g)
    (h : (p : R) = 0) (s : S.pt R) (y : X.pt R) (hy : f.pt y = s.map (powMapChar R p h n)) :
    ∃ z : Y.pt R, ∀ {A : Type} [CommRing A] (hA : (p : A) = 0)
      (φ : R →+* A) (x : X.pt A),
      f.pt x = s.map φ → x.map (powMapChar A p hA n) = y.map φ → z.map φ = g.pt x := by
  have compat {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
      [Algebra R A] [Algebra R B] [Algebra R C]
      (hA : (p : A) = 0) (hB : (p : B) = 0)
      (a : X.pt A) (b : X.pt B)
      (ha : f.pt a = s.map (algebraMap R A))
      (hb : f.pt b = s.map (algebraMap R B))
      (ha' : a.map (powMapChar A p hA n) = y.map (algebraMap R A))
      (hb' : b.map (powMapChar B p hB n) = y.map (algebraMap R B))
      (i : A →ₐ[R] C) (j : B →ₐ[R] C) :
      (g.pt a).map i.toRingHom = (g.pt b).map j.toRingHom := by
    have hC : (p : C) = 0 := by rw [← map_natCast (algebraMap R C), h, map_zero]
    rw [← Scheme.pt.pt_map, ← Scheme.pt.pt_map]
    apply hg hC
    · rw [Scheme.pt.pt_map, Scheme.pt.pt_map, ha, hb, Scheme.pt.map_map, Scheme.pt.map_map]
      exact congrArg s.map (RingHom.ext fun x => (i.commutes x).trans (j.commutes x).symm)
    · rw [Scheme.pt.map_powMapChar p n hA, Scheme.pt.map_powMapChar p n hB hC j.toRingHom,
        ha', hb', Scheme.pt.map_map, Scheme.pt.map_map]
      exact congrArg y.map (RingHom.ext fun x => (i.commutes x).trans (j.commutes x).symm)
  obtain ⟨B, _, _, _, hB, b, hb, hb'⟩ := f.frob_lift p n h s y hy
  obtain ⟨z, hz⟩ := Scheme.pt.faithfullyFlat_desc R (g.pt b)
    (compat (C := B ⊗[R] B) hB hB b b hb hb hb' hb' includeLeft includeRight)
  refine ⟨z, ?_⟩
  intro A _ hA φ a ha ha'
  let := φ.toAlgebra
  apply Scheme.pt.faithfullyFlat_injective A (A ⊗[R] B)
  let i : A →ₐ[R] A ⊗[R] B := includeLeft
  let j : B →ₐ[R] A ⊗[R] B := includeRight
  change (z.map φ).map i.toRingHom = (g.pt a).map i.toRingHom
  rw [compat hA hB a b ha hb ha' hb' i j, ← hz, Scheme.pt.map_map, Scheme.pt.map_map]
  exact congrArg z.map (RingHom.ext fun x => (i.commutes x).trans (j.commutes x).symm)


end Hom
end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.AGp
open _root_.AlgebraicGeometry.Scheme (powMapChar)

variable {R R' : Type} [CommRing R] [CommRing R'] {S : Scheme.{0}}
  (G : AGp S) (p : ℕ) [Fact p.Prime] (n : ℕ) {s t : S.pt R} {s' t' : S.pt R'}

lemma ff_inj (R B : Type) [CommRing R] [CommRing B]
    [Algebra R B] [Module.FaithfullyFlat R B]
    {s : S.pt R} {s' : S.pt B} (e : s.map (algebraMap R B) = s') :
    Function.Injective (G.map _ e) :=
  fun _ _ h => pt.ext (Scheme.pt.faithfullyFlat_injective R B (congrArg pt.val h))

lemma fr_eq_map (h : (p : R) = 0) (h' : (p : R') = 0)
    (e : s.map (powMapChar R p h n) = t) (φ : R →+* R') :
    (s.map φ).map (powMapChar R' p h' n) = t.map φ :=
  (Scheme.pt.map_powMapChar p n h h' φ s).trans (by rw [e])

lemma fr_map (h : (p : R) = 0) (h' : (p : R') = 0)
    (e : s.map (powMapChar R p h n) = t) (e' : s'.map (powMapChar R' p h' n) = t')
    (φ : R →+* R') (hs : s.map φ = s') (ht : t.map φ = t') (x : G.pt s) :
    G.map _ e' (G.map φ hs x) = G.map φ ht (G.map _ e x) := by
  rw [map_map, map_map]
  exact DFunLike.congr_fun (map_congr (Scheme.powMapChar_comp p n h h' φ)) x


lemma fr_lift [Smooth G.alg.π]
    (h : (p : R) = 0) (e : s.map (powMapChar R p h n) = t) (y : G.pt t) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Module.FaithfullyFlat R B)
      (h' : (p : B) = 0) (x : G.pt (s.map (algebraMap R B))),
      G.map _ (fr_eq_map p n h h' e (algebraMap R B)) x = G.map (algebraMap R B) rfl y := by
  obtain ⟨B, _, _, _, h', x, hx, hx'⟩ := G.alg.π.frob_lift p n h s y.val (y.property.trans e.symm)
  exact ⟨B, _, _, ‹_›, h', G.mkPt x hx, pt.ext hx'⟩

end OAI.NumberTheory.Transcendence.AGp
