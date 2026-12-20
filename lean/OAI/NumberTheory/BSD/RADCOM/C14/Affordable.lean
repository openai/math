module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh}

/-- Regular dual cut of minimum slope at least -t in dual convention. -/
structure Affordable (W : Coh) (A : W.C.Ob) (t : ℝ) (X : W.G.Back.Cut) : Prop
    extends W.Regular A X where
  diff {Y} : W.Regular A Y → Y ≤ X →
    W.cost A X - W.cost A Y ≤ t * (len X - len Y)

theorem Affordable.weaken {A : W.C.Ob} {X : W.G.Back.Cut} {t u : ℝ}
    (h : W.Affordable A t X) (hle : t ≤ u) :
    W.Affordable A u X := ⟨h.toRegular, fun hy hxy =>
  (h.diff hy hxy).trans (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (len_mono hxy)))⟩

/-- Basic affordable cut rules on one arithmetic system. Generally available
through service `Affordable.API`. -/
class Affordable.Rules (W : Coh) [W.Metric] : Prop where
  cost_bound {A X t} : W.Affordable A t X → W.cost A X ≤ t * len X
  slope {A X t} : W.Regular A X →
    (W.Affordable A t X ↔ (W.D (W.bpre A X)).H t = 0)
  semi {A t} : W.Semi A t → W.Affordable A t (W.H A).full
  free {A X} : W.Free A X → W.Affordable A 0 X
  map {A B X t} {f : W.C.Back.Arr} :
    W.Affordable A t X → W.Bundle B → f :ₒ A.back ⟶ B.back →
    W.Affordable B t ((W.Harr f).map X)
  mul {A B X Y t u} : W.Affordable A t X → W.Affordable B u Y →
    W.Affordable (A*B) (t+u) (X*Y)
  sup {A X Y t} : W.Affordable A t X → W.Affordable A t Y →
    W.Affordable A t (X ⊔ Y)
  join {A t} (s : Set W.G.Back.Cut) :
    W.Bundle A → (∀ X ∈ s, W.Affordable A t X) →
    W.Affordable A t (sSup s)

namespace Affordable

class API : Prop where
  rules {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] : Rules W

attribute [instance] API.rules

variable [W.Metric] [Rules W]

export Rules (cost_bound slope semi free map mul sup join)

theorem iSup {A : W.C.Ob} {t : ℝ}
    {ι : Sort*} {f : ι → W.G.Back.Cut} (ha : W.Bundle A)
    (h : ∀ i, W.Affordable A t (f i)) : W.Affordable A t (⨆ i, f i) :=
  join (Set.range f) ha (by rintro _ ⟨i, rfl⟩; exact h i)

theorem bot {A : W.C.Ob} (ha : W.Bundle A) (t : ℝ) : W.Affordable A t ⊥ := by
  have h := join (t := t) ∅ ha (by simp)
  rwa [show sSup (∅ : Set W.G.Back.Cut) = ⊥ from
    le_antisymm ((Cut.isLUB_sSup_bdd (by simp)).2 (by simp)) bot_le] at h

theorem finset_sup {ι : Type*} {A : W.C.Ob} (ha : W.Bundle A) (s : Finset ι)
    {t : ℝ} {f : ι → W.G.Back.Cut} (hf : ∀ i ∈ s, W.Affordable A t (f i)) :
    W.Affordable A t (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact bot ha _
  | @insert i s h ih =>
    rw [Finset.sup_insert]
    exact sup (hf _ (Finset.mem_insert_self ..))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Affordable

end OAI.NumberTheory.BSD.RADCOM.Coh
