module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Weak
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bounds
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HS
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSLES
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSSetup
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.TameExact
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Setup
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Sequence
import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FiniteGroups

/-!
Weak Mordell–Weil on the Laurent line, by Kummer and finite cohomology.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open La Sel Sea

variable {p ℓ : ℕ} [Fact p.Prime]

public lemma LisseMod.of_killed {S : Site} {A : AbSh S} (a : A.Lisse)
    (k : ℓ • AbSh.Hom.id A = 0) : LisseMod ℓ A :=
  ⟨a, fun x y => congrArg (fun f => f.app x y) k⟩

public lemma Tame.lisseMod {A : AGp (Sp (G p))} (h : Tame A ℓ) :
    LisseMod ℓ (ℓ • AbSh.Hom.id A.pocket.U).kernel :=
  .of_killed h.lisse (AbSh.torsion_killed _ _)

public lemma Bounds.finite_arithmetic [HS.{0}] (b : Bounds p ℓ)
    {A : SystemCoeff p} (h : LisseMod ℓ A) (i : ℤ) : Finite (A.H i) := by
  have fin := b.finite 1 (A := base A) (by rw [pow_one]; exact h.pull _)
  have hs := HS.qiso ((setupG p).valid_pull A) (fun x => by
    have := h.lisse.finite x
    exact isAddTorsion_of_finite)
  exact OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.fin_exact ((((setupG p).pull A).les hs).left (sub_add_cancel i 1))

private lemma finite_mod {M N T : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup T] [Finite T] (e : M ≃+ N) {δ : N →+ T}
    (h : Function.Exact (nsmulAddMonoidHom ℓ) δ) :
    Finite (M ⧸ (nsmulAddMonoidHom (α := M) ℓ).range) := by
  have eq : (nsmulAddMonoidHom ℓ).range = (δ.comp e.toAddMonoidHom).ker := by
    ext x
    change (∃ y, ℓ • y = x) ↔ δ (e x) = 0
    rw [h]
    change _ ↔ ∃ y, ℓ • y = e x
    rw [e.surjective.exists]
    exact exists_congr fun y => by rw [← map_nsmul]; exact e.injective.eq_iff.symm
  rw [eq]
  exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange _).symm.toEquiv

public instance [HS.{0}] [BoundsTheory] [TameTheory] : WeakMW where
  finite p _ A h := by
    obtain ⟨ℓ, hlt, hl⟩ := Nat.exists_infinite_primes (p+1)
    have : Fact ℓ.Prime := ⟨hl⟩
    refine ⟨ℓ, hl.two_le, ?_⟩
    have ne : p ≠ ℓ := Nat.ne_of_lt hlt
    have t := TameTheory.abVar h ((Nat.coprime_primes Fact.out hl).mpr ne)
    have := (BoundsTheory.bounds ne.symm).finite_arithmetic t.lisseMod 1
    have exact_seq := (t.exact_et (𝟙 _)).les.right (show (0 : ℤ)+1=1 from rfl)
    let id := AbSh.Hom.id (A.et (𝟙 _))
    have eq : (ℓ • id).H 0 = ℓ • (AbSh.Hom.id _).H 0 :=
      map_nsmul (AbSh.Hom.HAdd 0) ℓ id
    rw [AbSh.Hom.id_H] at eq
    rw [eq] at exact_seq
    exact finite_mod A.globalClass exact_seq

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
