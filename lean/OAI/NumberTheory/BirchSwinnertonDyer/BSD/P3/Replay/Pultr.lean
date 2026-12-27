module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Quizzes.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Recover

/-!
# Pultr rigidity

Wire isomorphism of finite-term bicomplexes implies isomorphism, provided
the (additive left exact) wire detects cardinality on finite modules, and
the coefficient ring is approximable by integer scalars.

Proof for all diagrams at once. Package two finite modules and wire
isomorphism into a `Link`. Apply the diagram
counting method (Quizzes) to the whole quiver of links: the diagrams
of left and right modules of links have isomorphic wires, thus
they have matching counts, so are additively isomorphic. By density
of integer scalars this even gives linear isomorphisms.
This gives `Pultr.transport`, hence `Counts.rigid`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common
variable {R : Type} [CommRing R]
  {D : Type*} [Category* D] [Abelian D]

def Counts (W : Modules R ⥤ D) : Prop :=
  ∀ (M N : Modules R), Finite M → Finite N → (W.obj M ≅ W.obj N) → Nat.card M = Nat.card N

namespace Pultr

structure Link (W : Modules R ⥤ D) where
  A : Modules R
  B : Modules R
  finA : Finite A
  finB : Finite B
  e : W.obj A ≅ W.obj B

attribute [instance] Link.finA Link.finB

variable {W : Modules R ⥤ D}

structure Hom (X Y : Link W) where
  a : X.A ⟶ Y.A
  b : X.B ⟶ Y.B
  natural : W.map a ≫ Y.e.hom = X.e.hom ≫ W.map b

end Pultr

def Approx (R : Type) [CommRing R] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ r : R, ∃ z : ℤ, (n:R) ∣ (r - z)

lemma Approx.int : Approx ℤ := fun _ _ r ↦ ⟨r, by simp⟩

lemma Approx.zmod (d : ℕ) : Approx (ZMod d) := by
  intro n _ r
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective r
  exact ⟨z, by simp⟩

/-- Finite-source additive maps are linear over an approximable ring. -/
lemma Approx.smul (h : Approx R) {A B : Modules R} [Finite A] (f : A →+ B)
    (r : R) (x : A) : f (r • x) = r • f x := by
  obtain ⟨z,s,e⟩ := h (Nat.card A) Nat.card_pos r
  rw [mul_comm] at e
  rw [sub_eq_iff_eq_add.mp e, add_smul, add_smul, map_add, mul_smul, mul_smul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, card_nsmul_eq_zero',
    Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, smul_zero, map_zero, smul_zero]


variable {W : Modules R ⥤ D} [W.Additive] [PreservesFiniteLimits W]

namespace Pultr

/-- Pultr argument in general link form. -/
lemma transport (h : Approx R) (counts : Counts W) :
    ∃ e : (X : Link W) → (X.A ≅ X.B),
      ∀ (X Y : Link W) (f : X.A ⟶ Y.A) (g : X.B ⟶ Y.B),
        W.map f ≫ Y.e.hom = X.e.hom ≫ W.map g →
        f ≫ (e Y).hom = (e X).hom ≫ g := by
  let U : Quizzes.Graph (Hom (W:=W)) (Modules R) := ⟨Link.A, fun f => f.a⟩
  let V : Quizzes.Graph (Hom (W:=W)) (Modules R) := ⟨Link.B, fun f => f.b⟩
  let i : (U.push W).Iso (V.push W) := ⟨Link.e,fun f => f.natural⟩
  obtain ⟨_,meter⟩ := Quizzes.exists_meter W counts
  have m : Quizzes.Match U V := fun q =>
    (Quizzes.read_count meter U Link.finA i q).trans
      (Quizzes.read_count meter V Link.finB (.refl _) q).symm
  obtain ⟨e,n⟩ := m.align Link.finA Link.finB
  let a (X : Link W) : X.A →+ X.B := (e X).toAddMonoidHom
  let l (X : Link W) : X.A →ₗ[R] X.B := ⟨a X,h.smul (a X)⟩
  refine ⟨fun X ↦ (LinearEquiv.ofBijective (l X) (e X).bijective).toModuleIso, ?_⟩
  intro X Y f g h
  ext x
  exact n (i := X) (j := Y) ⟨f,g,h⟩ x

end Pultr


/-- Rigidity on diagram bicomplexes. -/
theorem Counts.rigid (counts : Counts W) (h : Approx R)
    (J : Type*) [Category* J] : Rigid W J := by
  obtain ⟨e,n⟩ := Pultr.transport h counts
  intro X Y hx hy g
  let V (i k : ℤ) (j : J) : Pultr.Link W := {
    A := ((X.X i).X k).obj j
    B := ((Y.X i).X k).obj j
    finA := hx ..
    finB := hy ..
    e := (ev D j).mapIso ((eval _ _ k).mapIso ((eval _ _ i).mapIso g))
  }
  let t (i k : ℤ) : (X.X i).X k ≅ (Y.X i).X k :=
    NatIso.ofComponents (fun j ↦ e (V i k j))
      (fun {j j'} f ↦ n (V i k j) (V i k j') _ _ (((g.hom.f i).f k).naturality f))
  let c (i : ℤ) : X.X i ≅ Y.X i :=
    Hom.isoOfComponents (t i) (fun k k' _ ↦ NatTrans.ext (funext fun j ↦
      (n (V i k j) (V i k' j) _ _
        (NatTrans.congr_app ((g.hom.f i).comm k k').symm j)).symm))
  refine ⟨Hom.isoOfComponents c (fun i i' _ ↦ ?_)⟩
  ext k j : 3
  exact (n (V i k j) (V i' k j) _ _
    (NatTrans.congr_app (congr_hom (g.hom.comm i i').symm k) j)).symm

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
