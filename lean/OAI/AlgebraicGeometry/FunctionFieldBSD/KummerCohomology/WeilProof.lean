module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.ArithCore
public import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.EtAbsolute

/-!
# Weil: final assembly
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

section

variable {k : Type} [Field k] {X : SchFT k} {d : ℕ}


lemma ArithResults.extend [EtProperBaseChange.{0}]
    {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {Y : SchFT K} {Z : SchFT L} [IsProper Y.π]
    {f : Y.X ⟶ Y.X} {g : Z.X ⟶ Z.X} {ℓ : ℕ} [Fact ℓ.Prime]
    (h : ArithResults X d Y f ℓ)
    {j : Z.X ⟶ Y.X} {b : Sp L ⟶ Sp K} (pb : IsPullback j Z.π Y.π b)
    (comm : j ≫ f = g ≫ j) : ArithResults X d Z g ℓ := by
  let e (i) := LinearEquiv.ofBijective (Et.pullQ ℓ i j)
    ((Et.pullTower ℓ i j).rat_bijective fun n =>
      EtProperBaseChange.qiso (A := ZMod (ℓ^n)) pb (isStrictCenter_field default)
        (isStrictCenter_field default) (Subsingleton.elim ..) isOfFinAddOrder_of_finite i)
  have cong i : Et.pullQ ℓ i g = (e i).conj (Et.pullQ ℓ i f) := by
    refine LinearMap.ext ((e i).surjective.forall.mpr (fun x => ?_))
    change _ = Et.pullQ ℓ i j (Et.pullQ ℓ i f ((e i).symm (e i x)))
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← etQ_comp, comm, etQ_comp]; rfl
  constructor
  · simp_rw [cong, LinearMap.trace_conj']
    exact h.trace
  · intro i _ τ x hx
    have := Module.Finite.equiv (e i).symm
    rw [cong, LinearEquiv.charpoly_conj] at hx
    exact h.weight i τ hx

end

public instance instWeil [EtaleOrientation] [CycleThm.{1}] [FixedPointThm.{1}] [Purity]
    [EtProperBaseChange.{0}] : Weil where
  high {k} _ _ X _ {d} hd {_} _ hℓ {_} hi := by
    obtain ⟨z⟩ := EtBasis.nonempty hℓ
    exact (etaleQ.strong z).toTheory.high
      ⟨SmoothOfRelativeDimension.smooth d X.π, inferInstance⟩ hd hi
  semi {k} _ _ X _ {_} hd p _ _ {_} hn σ hσ f hf {_} _ hℓ := semi_trace X p hd hn σ hσ f hf hℓ
  arith {k} _ _ X _ {d} hd {Ω} _ _ {u} {Y} c σ hσ f h₁ h₂ {ℓ} _ hℓ := by
    let K := AlgebraicClosure k
    have : FFAlg K := ⟨k,_,inferInstance,_,inferInstance⟩
    let := u.toAlgebra
    let v : K →ₐ[k] Ω := IsAlgClosed.lift
    let b := Sp.map v.toRingHom
    let a := Sp.map (algebraMap k K)
    have ha : b ≫ a = Sp.map u := by
      unfold b a; rw [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext v.commutes)

    let := Fintype.ofFinite k
    let τ : K →+* K := FiniteField.frobeniusAlgEquivOfAlgebraic k K
    have hτ x : τ x = x ^ Nat.card k := by rw [Nat.card_eq_fintype_card]; rfl
    have hτ₀ : Sp.map τ ≫ a = a := by
      unfold a; rw [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext (FiniteField.frobeniusAlgEquivOfAlgebraic k K).commutes)
    have w : b ≫ Sp.map τ = Sp.map σ ≫ b := by
      unfold b; rw [← Sp.map_comp, ← Sp.map_comp]
      refine congrArg Sp.map (RingHom.ext fun x => ?_)
      change v (τ x) = σ (v x)
      rw [hτ,hσ,map_pow]
    let Z := X.baseChange a
    let c₀ : SFT.Cart a Z X := X.cart a
    let cτ := c₀.act _ hτ₀
    have one : cτ.hom ≫ c₀.hom = c₀.hom := c₀.act_hom ..
    have h := arith_core X hd c₀ τ hτ cτ.hom one cτ.over hℓ

    let j : Y.X ⟶ Z.X :=
      c₀.pb.lift c.hom (Y.π ≫ b) (by rw [Category.assoc, ha, c.over])
    have ja : j ≫ c₀.hom = c.hom := c₀.pb.lift_fst ..
    have jb : j ≫ Z.π = Y.π ≫ b := c₀.pb.lift_snd ..
    have pb : IsPullback j Y.π Z.π b :=
      IsPullback.of_right (by rw [ja, ha]; exact c.pb) jb c₀.pb
    have : IsProper Z.π :=
      MorphismProperty.of_isPullback c₀.pb (IsProjective.isProper X.π)
    refine h.extend pb (c₀.pb.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, one, ja, h₁]
    · rw [Category.assoc, Category.assoc, cτ.over, ← Category.assoc, jb,
        Category.assoc, w, ← Category.assoc, ← h₂, Category.assoc]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
