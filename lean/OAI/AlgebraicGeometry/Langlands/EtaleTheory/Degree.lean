module

public import Mathlib.Data.ZMod.Basic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Values
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.Finite.Extension
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClockFace

/-!
# Degree-mod-m characters
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable {R L : Type} [Field R] [Field L]

private abbrev read (u : spec L ⟶ spec R) : R →+* L :=
  (u.app (𝟙 _)).hom.toRingHom

private lemma read_ext {u v : spec L ⟶ spec R}
    (e : ∀ x, read u x = read v x) : u = v :=
  ext_spec (ConcreteCategory.hom_ext (u.app (𝟙 _)) _ e)

private lemma read_comp {K : Type} [Field K] (u : spec L ⟶ spec R)
    (v : spec K ⟶ spec L) (x) :
    read (v ≫ u) x = read v (read u x) :=
  congrArg (fun y => y.hom x) (u.naturality (v.app (𝟙 _)) (𝟙 _))

variable (R L) [Fintype R] [Finite L] [Algebra R L]

private lemma cover : etale.Chart (sp (algebraMap R L)) :=
  etChart (locally_spec.mpr (RingHom.etale_algebraMap.mpr (show Algebra.Etale R L from
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable _ _
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance })))

private lemma lifts :
    Function.Surjective (Pt.map (S := etale) · (sp (algebraMap R L))) := by
  rintro ⟨F,x⟩
  let := (read x).toAlgebra
  let i : L →ₐ[R] F := IsAlgClosed.lift
  exact ⟨⟨F,sp i.toRingHom⟩, congrArg (Pt.mk F)
    (show sp i.toRingHom ≫ sp (algebraMap R L) = x from read_ext i.commutes)⟩

private abbrev fr : L ≃ₐ[R] L :=
  FiniteField.frobeniusAlgEquivOfAlgebraic R L

private lemma conj {K : Type} [Field K] (x y : L →+* K)
    (h : ∀ a : R, x (algebraMap R L a) = y (algebraMap R L a)) :
    ∃ n : ℕ, ∀ a, x ((fr R L ^ n) a) = y a := by
  let := (x.comp (algebraMap R L)).toAlgebra
  let i : L →ₐ[R] K := { x with commutes' := fun _ => rfl }
  let j : L →ₐ[R] K := { y with commutes' := fun a => (h a).symm }
  have inj : Function.Injective (fun g : L ≃ₐ[R] L => i.comp g.toAlgHom) :=
    fun _ _ e => AlgEquiv.ext (fun a => i.injective (DFunLike.congr_fun e a))
  obtain ⟨g,e⟩ := (inj.bijective_of_nat_card_le (by
    rw [IsGalois.card_aut_eq_finrank]; exact card_algHom_le_finrank ..)).2 j
  obtain ⟨n,rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow R L).2 g
  exact ⟨n,DFunLike.congr_fun e⟩

private lemma face {m : ℕ} (h : Module.finrank R L = m) :
    ∃ c : ClockFace etale (sp (algebraMap R L)) m, ∀ p,
      c.val (Pt.map p (sp (fr R L).toRingEquiv.toRingHom)) - c.val p = 1 := by
  refine (ClockFace.cyclic (m := m) (cover R L) (lifts R L)
    (fun n => sp ((fr R L)^n).toRingEquiv.toRingHom) ?_ ?_ ?_ ?_).imp fun c hc p => by
      simpa using hc 1 p
  · intro a b
    rw [pow_add]
    rfl
  · intro a
    exact read_ext ((fr R L ^ a).commutes)
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain ⟨rfl,e⟩ := Pt.mk.inj e
    obtain ⟨n,t⟩ := conj R L (read x) (read y)
      (congrArg (fun u => ⇑(read u)) (eq_of_heq e) |> congrFun)
    exact ⟨n,congrArg (Pt.mk i) (read_ext t)⟩
  · rintro ⟨i,x⟩ a b e
    have w := eq_of_heq (Pt.mk.inj e).2
    have g : fr R L ^ a = fr R L ^ b := AlgEquiv.ext fun z =>
      (read x).injective (congrArg (fun u => read u z) w)
    rwa [ZMod.natCast_eq_natCast_iff,← h,
      ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,pow_eq_pow_iff_modEq.symm]

private lemma withExtension {m : ℕ} [NeZero m] (h : Module.finrank R L = m)
    (b : etale.Pt (spec R)) (s : Pt.Step b b)
    (hs : ∀ x, s.geoMap x ^ Nat.card R = x) :
    ∃ π : Loop b → ZMod m, π s.journey = 1 ∧
      (∀ a d, π (a*d) = π a + π d) ∧ IsOpen {g | π g = 0} := by
  obtain ⟨c,hc⟩ := face R L h
  obtain ⟨p,rfl⟩ := lifts R L b
  refine ⟨fun a => -c.delta a, ?_, by intros; dsimp only; rw [c.delta_mul, neg_add], ?_⟩
  · dsimp only
    rw [c.delta_lift p s,neg_sub]
    have hq : (s.σ ≫ p.x) ≫ sp (fr R L).toRingEquiv.toRingHom = p.x := by
      refine read_ext (fun x => ?_)
      change read (s.σ ≫ p.x) (x ^ Fintype.card R) = _
      erw [map_pow,read_comp,Fintype.card_eq_nat_card]
      exact hs _
    have t := hc ⟨_,s.σ ≫ p.x⟩
    rw [show Pt.map ⟨_,s.σ ≫ p.x⟩ _ = p from congrArg (Pt.mk _) hq] at t
    exact t
  · exact isOpen_iff_mem_nhds.mpr (fun g e => (c.delta_local g).mono fun _ t =>
      (congrArg Neg.neg t).trans e)

/-- Relative degree modulo m, sending geometric Frobenius at a finite-field
base point to one. -/
public theorem degree_exists (k : Type) [Field k] [Finite k]
    (b : etale.Pt (spec k)) (s : Pt.Step b b)
    (hs : ∀ x, s.geoMap x ^ Nat.card k = x)
    (m : ℕ) [NeZero m] :
    ∃ π : Loop b → ZMod m, π s.journey = 1 ∧
      (∀ a d, π (a*d) = π a + π d) ∧ IsOpen {g | π g = 0} := by
  let := Fintype.ofFinite k
  obtain ⟨p,h⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  exact withExtension k _ (FiniteField.finrank_extension k p m) b s hs

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
