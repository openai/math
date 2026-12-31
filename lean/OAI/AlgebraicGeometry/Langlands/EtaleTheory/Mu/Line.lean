module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Vanishing
public import OAI.NumberTheory.Langlands.AG.LineFacts
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.IrredCech
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-! # H¹ vanishing on the line -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space
open scoped Polynomial

variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} [NeZero n]

lemma free_pid {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type) [AddCommGroup M] [Module R M] (h : HasRank R M 1) :
    Nonempty (M ≃ₗ[R] R) := by
  have := h.finite
  have := h.projective
  have e := h.finrank
  exact ⟨(Module.finBasisOfFinrankEq _ _ e).equivFun.trans (.funUnique ..)⟩

lemma of_iso {X Y : Spc} (f : Y ⟶ X) [IsIso f]
    (h : Subsingleton ((Mu Y n).H 1)) : Subsingleton ((Mu X n).H 1) := by
  constructor
  intro x y
  have e : (Mu X n).pullH f 1 x = (Mu X n).pullH f 1 y := h.allEq _ _
  have t := congrArg (((Mu X n).pull f).pullH (inv f) 1) e
  rw [Sh.pullH_pullH, Sh.pullH_pullH, IsIso.inv_hom_id, Sh.pullH_id, Sh.pullH_id] at t
  exact t

variable [Concrete] [PicDescent]

lemma spec_pid (A : CommAlgCat.{0} ℤ) [IsDomain A] [IsPrincipalIdealRing A]
    (hn : InvertibleOn (Spec A) n)
    (root : ∀ r : Aˣ, ∃ s, s ^ n = (r : A)) :
    Subsingleton ((Mu (Spec A) n).H 1) := by
  cases A using affCases
  exact vanish_spec hn root free_pid

public lemma vanish_bar (hn : (n : K) ≠ 0) :
    Subsingleton ((Mu (Bar (spec K)) n).H 1) := by
  obtain ⟨ζ,hζ⟩ := primitive_exists n hn
  apply of_iso (Bar.ofSpec (aff K))
  let : IsDomain (Bar.Poly (aff K)) := inferInstanceAs (IsDomain K[X])
  let : IsPrincipalIdealRing (Bar.Poly (aff K)) := inferInstanceAs (IsPrincipalIdealRing K[X])
  apply spec_pid _ ((Basis.ofRoot ζ hζ).inv.pull (Bar.ofSpec (aff K) ≫ Bar.π _))
  change ∀ r : K[X]ˣ, ∃ s, s ^ n = (r : K[X])
  intro r
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp r.isUnit
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (NeZero.pos n)
  exact ⟨Polynomial.C b, by rw [← map_pow, hb, ha]⟩

variable [LynFacts]

omit [Concrete] [PicDescent] [LynFacts] in
lemma chart_join (X : Spc) (i j : Fin 2) :
    Bar.lift (𝟙 X) 1 ≫ Lyn.chart X i = Bar.lift (𝟙 X) 1 ≫ Lyn.chart X j := by
  by_cases h : i = j
  · rw [h]
  ext A x : 1
  exact (Lyn.chart_overlap h _ _).mpr ⟨rfl, one_mul _⟩

lemma lyn_residue (hn : (n : K) ≠ 0) :
    Subsingleton ((Sh.residue etale (Lyn (spec K)) n).H 1) := by
  obtain ⟨ζ,hζ⟩ := primitive_exists n hn
  let X := spec K
  let p : etale.Pt X := ⟨GeoFld.of K, 𝟙 _⟩
  have q₀ : Nonempty X.Pt ∧ Subsingleton X.Pt := Site.probe_point p.probe
  have : IrreducibleSpace X.Pt := by
    obtain ⟨_,_⟩ := q₀
    exact { toNonempty := ‹_› }
  have := (Lyn.facts X).irreducible inferInstance inferInstance
  let P : EtaleTheory.Family (Lyn X) := ⟨ULift (Fin 2), fun _ => Bar X, fun i => Lyn.chart X i.down⟩
  have op : ∀ i, OpenImm (P.u i) := fun _ => (Lyn.facts X).chart_open _
  have h : P.Cover etale := by
    refine ⟨fun i => Gm.zarEt.chart (zarChart (op i)), fun q x => ?_⟩
    obtain ⟨⟨a⟩,u⟩ := Site.probe_point q
    obtain ⟨i,h⟩ := (Lyn.facts X).cover (ptMap x a)
    refine ⟨⟨i⟩, (op _).exists_lift x ?_⟩
    rintro _ ⟨b,rfl⟩
    rw [u.allEq b a]
    exact h
  constructor
  intro a b
  apply sub_eq_zero.mp
  apply IrredCech.zero (Ab.residue n) op h ⟨0⟩ _ (fun _ => ⟨_, chart_join X _ 0⟩) p
  intro i
  exact (vanish_residue ((Basis.ofRoot ζ hζ).pull (Bar.π _)) (vanish_bar hn)).allEq _ _

public lemma vanish_lyn (hn : (n : K) ≠ 0) :
    Subsingleton ((Mu (Lyn (spec K)) n).H 1) := by
  obtain ⟨ζ,hζ⟩ := primitive_exists n hn
  exact ⟨fun _ _ => (((Basis.ofRoot ζ hζ).pull (Lyn.π _)).bijective_to.H 1).injective
    ((lyn_residue hn).allEq ..)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
