module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Semilinear
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lefschetz
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic.Laws
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PowerH

/-!
# Semilinear Lefschetz by composing with absolute Frobenius
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open CategoryTheory NumberTheory.Langlands.AG Space Filter

set_option autoImplicit false

attribute [local instance] etaleCohomology

open HTheory

lemma map_power (l : ℕ) [Fact l.Prime] (i : ℕ) {X : Spc} (p n : ℕ)
    [Fact p.Prime] (h : InChar p X) :
    (H l i).map (h.power n).op = 𝟙 _ := by
  have t : (Adic.unit l etale X).pullH (h.power n) i = Tower.id _ := by
    ext k x
    exact Sh.const_pullH_power h n etale _ i x
  apply ModuleCat.hom_ext
  change ((Adic.unit l etale X).pullH _ _).Q = LinearMap.id
  erw [t, Tower.id_Q]

variable {Ω : Type} [Field Ω]

lemma linearize (p n : ℕ) [Fact p.Prime] [hp : CharP Ω p]
    (σ : Ω →+* Ω) (hσ : ∀ x, (σ x) ^ (p^n) = x)
    (X : Var Ω) (h : X.obj.left ⟶ X.obj.left)
    (over : h ≫ X.obj.hom = X.obj.hom ≫ sp σ) :
    ∃ (hx : InChar p X.obj.left) (g : X.obj ⟶ X.obj),
      g.left = hx.power n ≫ h ∧ Nonempty (FixedPts g ≃ X.Semifixed σ h) := by
  have cp := CharP.cast_eq_zero Ω p
  have c : InChar p (spec Ω) := inChar_spec.mpr cp
  have hx := c.pull X.obj.hom

  have e : c.power n ≫ sp σ = 𝟙 _ := by
    rw [InChar.power_spec]
    change sp ((InChar.ringPow cp n).comp σ) = _
    rw [RingHom.ext (f := (InChar.ringPow cp n).comp σ) (g := RingHom.id Ω) hσ, sp_id]
  have e' : sp σ ≫ c.power n = 𝟙 _ := by
    rw [← c.natural c, e]
  let g : X.obj ⟶ X.obj := Over.homMk (hx.power n ≫ h) (by
    rw [Category.assoc, over, ← Category.assoc, hx.natural c, Category.assoc, e, Category.comp_id])
  have w (x : basePt Ω ⟶ X.obj) :
      x ≫ g = x ↔ x.left ≫ h = sp σ ≫ x.left := by
    constructor
    · intro a
      have t := congrArg (fun y => y.left) a
      change x.left ≫ hx.power n ≫ h = x.left at t
      erw [← Category.assoc, ← c.natural hx, Category.assoc] at t
      calc
        _ = sp σ ≫ c.power n ≫ x.left ≫ h := by erw [← Category.assoc, e', Category.id_comp]
        _ = _ := by erw [t]
    · intro b
      apply Over.OverMorphism.ext
      change x.left ≫ hx.power n ≫ h = x.left
      erw [← Category.assoc, ← c.natural hx, Category.assoc, b, ← Category.assoc, e, Category.id_comp]
  exact ⟨hx, g, rfl, ⟨{
    toFun x := ⟨x.1.left, Over.w _, (w x.1).mp x.2⟩
    invFun x := ⟨Over.homMk x.1 x.2.1, (w _).mpr x.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }⟩⟩

variable [LefschetzAPI] [DR.API] [RAdic.ExistsLaws]

private lemma exists_lefschetz [IsAlgClosed Ω]
    (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)] (X : Var Ω) :
    ∃ c : RAdic.Chern Ω l, (RAdic.theory c).Lefschetz X.obj := by
  obtain ⟨c,h⟩ := RAdic.ExistsLaws.laws (NeZero.ne (l : Ω))
  exact ⟨c, LefschetzAPI.lefschetz h (DR.API.resolutions Ω) (sp_var X)⟩

theorem finiteDimensionality : FiniteDimensionality where
  finite l _ i R _ X K _ _ _ _ := by
    obtain ⟨c,h⟩ := exists_lefschetz l (X.change (algebraMap R K))
    exact h.finite i

theorem semilinearLefschetz : SemilinearLefschetz where
  eventually_enough l _ _ X := by
    obtain ⟨c,h⟩ := exists_lefschetz l X
    obtain ⟨t,ht⟩ := h.bounded
    filter_upwards [eventually_ge_atTop t] with s hs i hi
    exact ht i (fun ha => hi (hs ha))
  formula {K} _ _ l _ _ p n _ _ hn σ hσ X h over := by
    obtain ⟨hx,g,eq,⟨e⟩⟩ := linearize p n σ hσ X h over
    obtain ⟨c,hc⟩ := exists_lefschetz l X
    let T := RAdic.theory c
    have ng := hc.formula hx hn g h eq
    have pe (i) : ((H l i).map h.op).hom = T.pull g i := by
      change _ = ((H l i).map g.left.op).hom
      rw [eq,op_comp,Functor.map_comp,map_power,Category.comp_id]
    have := ng.finite
    refine ⟨Finite.of_equiv _ e, ?_, ?_⟩
    · intro s hs
      simp_rw [pe, ← Nat.card_congr e]
      exact ng.eq hs
    · intro hh L _ _ i z hz
      rw [pe] at hz
      obtain ⟨d,j,w,hj,hw,eq'⟩ := hc.reciprocal hx hn g h eq hz
      rw [Nat.cast_pow] at eq'
      exact ⟨d,j,w,hj,by rw [pe]; exact hw,eq'⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
