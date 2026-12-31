module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spinning
public import OAI.NumberTheory.Langlands.ChargePull

/-!
Repetition criterion, enhanced spinning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open CategoryTheory DG

/-- The acc square, where spin really acts through enhanced maps.
No condition about moving movements. -/
def SpinLaw (g : Config F) (U : UFrame I)
    {B : DGCat.{0}} (Y : B.Obj → ℂ) (act : (g.d.High → TimeGroup K) → (B ⟶ B)) : Prop :=
  ∃ (spin : (I → g.d.High → TimeGroup K) → (B ⟶ B))
    (acc : B.Obj → I → B.Obj),
    (∀ h, g.Fixes h → spin (fun _ => h) = act h) ∧
    ∀ x (a : I → I → g.d.High → TimeGroup K) b h,
      (∀ i j, g.Fixes (a i j)) →
      (∀ i, Tendsto (a i) U.f (𝓝 (b i))) →
      Tendsto b U.f (𝓝 h) →
      Tendsto (fun i => (spin (a i)).pull Y (acc x i)) U.f (𝓝 ((spin b).pull Y x))

namespace SpinLaw

variable {A B : DGCat.{0}} {Y : B.Obj → ℂ} {act : (g.d.High → TimeGroup K) → (B ⟶ B)}
omit [Evaluators K]

lemma spinning (h : SpinLaw g U Y act) :
    ∃ acc, Spinning g U Y (fun x z => (act z).h.obj x) acc :=
  let ⟨s, acc, e, t⟩ := h
  ⟨acc, fun x z => (s z).h.obj x, fun _ _ f => by beta_reduce; rw [e _ f], t⟩

lemma conj [Stable B] (h : SpinLaw g U Y act)
    (charge : IsCharge (C := B.triCat) Y) (f : A ⟶ B) [IsIso f] :
    SpinLaw g U (f.pull Y) (fun z => f ≫ act z ≫ inv f) := by
  obtain ⟨s, acc, e, t⟩ := h
  refine ⟨fun a => f ≫ s a ≫ inv f,
    fun x i => (inv f).h.obj (acc (f.h.obj x) i),
    fun z hz => by beta_reduce; rw [e z hz], ?_⟩
  intro x a b z ha l r
  have eq c : DMap.pull (f ≫ s c ≫ inv f) (f.pull Y) = f.pull ((s c).pull Y) := by
    rw [← charge.pull_comp, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, charge.pull_comp]
  rw [eq]
  refine (t (f.h.obj x) a b z ha l r).congr fun i => ?_
  rw [eq]
  exact congrFun ((charge.pull (s (a i))).inv_pull f).symm _

end SpinLaw
end OAI.NumberTheory.Langlands.ArithmeticShtukas
