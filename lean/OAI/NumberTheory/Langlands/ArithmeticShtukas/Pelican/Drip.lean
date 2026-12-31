module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row
public import OAI.NumberTheory.Langlands.Mask.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Turning on individual taps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open CategoryTheory LatticeModifications.Cache

variable {M C D : Type} [SmallCategory C] [SmallCategory D]

/-- A target endomorphism is determined on the contributions. -/
def Thorough (r : Row M C) : Prop :=
  ∀ f g : r.tgt ⟶ r.tgt, (∀ a, r.cash a ≫ f = r.cash a ≫ g) → f = g

variable [GeneralizedBooleanAlgebra M]

def Drip (r : Row M C) (b : M) (f : r.tgt ⟶ r.tgt) : Prop :=
  ∀ a, r.cash a ≫ f = r.cash (a ⊓ b)

lemma Drip.map {r : Row M C} {b f} (h : Drip r b f) (F : C ⥤ D) :
    Drip (r.map F) b (F.map f) :=
  fun a => (F.map_comp _ _).symm.trans (congrArg _ (h a))

lemma Thorough.transport {r s : Row M C} (u : Thorough s) (e : r ≅ s)
    {b f g} (h : Drip r b f) (k : Drip s b g) :
    f ≫ e.hom.tgt = e.hom.tgt ≫ g := by
  have p : e.inv.tgt ≫ f ≫ e.hom.tgt = g := by
    refine u _ _ fun a => ?_
    rw [← Category.assoc,e.inv.comm,Category.assoc,← Category.assoc (r.cash a),
      h,e.hom.comm,← Category.assoc,k]
    rw [← Row.comp_src,e.inv_hom_id]; simp
  rw [←p,← Category.assoc,← Row.comp_tgt,e.hom_inv_id]; simp


variable [Preadditive C] [Preadditive D]

structure Taps (Ω : M) (r : Row M C) (t : M → (r.tgt ⟶ r.tgt)) : Prop where
  drip (b) : Drip r b (t b)
  add : Mask.Add t
  top : t Ω = 𝟙 _
  mul (a b) : t a ≫ t b = t (a ⊓ b)

variable {r : Row M C} {Ω : M}

lemma Thorough.taps (u : Thorough r) (c : Mask.Add r.cash)
    (s : ∀ a, r.cash (a ⊓ Ω) = r.cash a)
    {t} (h : ∀ b, Drip r b (t b)) :
    Taps Ω r t where
  drip := h
  top := u _ _ fun a => by rw [h,s,Category.comp_id]
  mul a b := u _ _ fun x => by rw [← Category.assoc,h,h,h,inf_assoc]
  add :=
    ⟨u _ _ fun a => by rw [h,inf_bot_eq,c.bot,Limits.comp_zero],
      fun {x y} d => u _ _ fun a => by
        rw [h,Preadditive.comp_add,h,h]
        exact (c.inf a).add d⟩

namespace Taps

lemma map {t} (h : Taps Ω r t) (F : C ⥤ D) [F.Additive] :
    Taps Ω (r.map F) (F.map ∘ t) where
  drip b := (h.drip b).map F
  add := h.add.comp F.mapAddHom
  top := by rw [Function.comp_apply,h.top,F.map_id]
  mul a b := (F.map_comp ..).symm.trans (congrArg _ (h.mul a b))


lemma exists_preimage (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    (k : ∃ t, Taps Ω (r.map F) t) :
    ∃ t, Taps Ω r t := by
  obtain ⟨t,h⟩ := k
  refine ⟨fun b => F.preimage (t b), ?_, ?_, ?_, ?_⟩
  · intro b a
    apply F.map_injective
    rw [F.map_comp,F.map_preimage]
    exact h.drip b a
  · refine ⟨F.map_injective ?_,fun {x y} d => F.map_injective ?_⟩
    · rw [F.map_preimage,F.map_zero]
      exact h.add.bot
    rw [F.map_add,F.map_preimage,F.map_preimage,F.map_preimage]
    exact h.add.add d
  · apply F.map_injective
    rw [F.map_id,F.map_preimage]
    exact h.top
  · intro a b
    apply F.map_injective
    rw [F.map_comp,F.map_preimage,F.map_preimage,F.map_preimage]
    exact h.mul _ _


lemma cash {t} (h : Taps Ω r t) (a : M) :
    r.cash Ω ≫ t a = r.cash a := by
  rw [h.drip,inf_comm, ← show r.cash a ≫ t Ω = r.cash (a ⊓ Ω) from h.drip Ω a,
    h.top,Category.comp_id]

end Taps
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
