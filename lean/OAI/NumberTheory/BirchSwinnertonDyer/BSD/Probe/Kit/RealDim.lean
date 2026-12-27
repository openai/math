module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Logic
import Mathlib.Tactic.Linarith


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.Probe.Kit

universe u
variable {C : Type u} [SmallCategory C] (K : Kit C) {A X Y Z : C}

@[simp] theorem silent_pair_iff (f : A ⟶ X) (g : A ⟶ Y) :
    K.silent (K.pair f g) ↔ K.silent f ∧ K.silent g :=
  ⟨fun h => ⟨by simpa using K.silent_post K.fst h, by simpa using K.silent_post K.snd h⟩,
    fun h => K.silent_pair h.1 h.2⟩

theorem quiet_fiber (f : X ⟶ Y) (h : ∀ {A} (a : A ⟶ X), K.silent (a ≫ f) → K.silent a) :
    K.quiet (K.fiber f) :=
  (K.silent_comp_ι_iff ..).mp (by simpa using h _ (K.silent_fiber _))

namespace RealDim

variable {K} (D : K.RealDim)

theorem δ_le (f : X ⟶ Y) (h : ∀ {A} (a : A ⟶ X), K.silent (a ≫ f) → K.silent a) :
    D.δ X ≤ D.δ Y := by
  simpa [D.quiet (K.quiet_fiber f h)] using D.fiber f


theorem δ_fiber_le (f : X ⟶ Y) : D.δ (K.fiber f) ≤ D.δ X :=
  D.δ_le (K.ι f) fun a => (K.silent_comp_ι_iff _ a).mp

theorem δ_le_fiber (f : X ⟶ Y) (g : Z ⟶ X) (hg : K.silent (g ≫ f))
    (h : ∀ {A} (a : A ⟶ Z), K.silent (a ≫ g) → K.silent a) :
    D.δ Z ≤ D.δ (K.fiber f) := by
  refine D.δ_le (K.lift f g hg) fun a ha => h a ?_
  simpa using K.silent_post (K.ι f) ha

theorem δ_fiber_silent (f : X ⟶ Y) (hf : K.silent f) :
    D.δ (K.fiber f) = D.δ X :=
  le_antisymm (D.δ_fiber_le _) (D.δ_le_fiber _ (𝟙 X) (by simpa using hf) (by simp))

theorem δ_fiber_pair (f : X ⟶ Y) (g : X ⟶ Z) :
    D.δ (K.fiber (K.pair f g)) = D.δ (K.fiber (K.ι f ≫ g)) := by
  apply le_antisymm
  · have h := K.silent_fiber (K.pair f g)
    rw [K.comp_pair,K.silent_pair_iff] at h
    refine D.δ_le_fiber _ (K.lift _ _ h.1) ?_ ?_
    · rw [← Category.assoc,K.lift_ι]; exact h.2
    · intro A a ha
      have := K.silent_post (K.ι f) ha
      rwa [Category.assoc,K.lift_ι,K.silent_comp_ι_iff] at this
  · refine D.δ_le_fiber _ (K.ι _ ≫ K.ι f) ?_ ?_
    · rw [K.comp_pair,K.silent_pair_iff,Category.assoc,Category.assoc]
      exact ⟨K.silent_pre _ (K.silent_fiber _),K.silent_fiber _⟩
    · intro A a
      rw [←Category.assoc,K.silent_comp_ι_iff,K.silent_comp_ι_iff]
      exact id

theorem δ_fiber_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.δ (K.fiber (f ≫ g)) ≤ D.δ (K.fiber g) + D.δ (K.fiber f) := by
  let b := K.lift g (K.ι (f ≫ g) ≫ f) (by rw [Category.assoc]; exact K.silent_fiber _)
  refine (D.fiber b).trans (add_le_add le_rfl (D.δ_le_fiber f (K.ι b ≫ K.ι (f ≫ g)) ?_ ?_))
  · simpa [b] using K.silent_post (K.ι g) (K.silent_fiber b)
  · intro A a
    rw [←Category.assoc,K.silent_comp_ι_iff,K.silent_comp_ι_iff]
    exact id

def loss (f : X ⟶ Y) : ℝ :=
  D.δ Y - D.δ X + D.δ (K.fiber f)

theorem loss_nonneg (f : X ⟶ Y) : 0 ≤ D.loss f := by
  unfold loss
  linarith [D.fiber f]

theorem loss_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.loss (f ≫ g) ≤ D.loss f + D.loss g := by
  unfold loss
  linarith [D.δ_fiber_comp_le f g]


theorem loss_pair (f : X ⟶ Y) (g : X ⟶ Z) :
    D.loss (K.pair f g) = D.loss f + D.loss (K.ι f ≫ g) := by
  unfold loss
  rw [D.prod,D.δ_fiber_pair]
  abel

theorem loss_iso (e : X ≅ Y) : D.loss e.hom = 0 := by
  have h : K.quiet (K.fiber e.hom) :=
    K.quiet_fiber _ fun _ a => by simpa using K.silent_post e.inv a
  simp [loss, D.iso e,D.quiet h]

theorem loss_silent (f : X ⟶ Y) (hf : K.silent f) : D.loss f = D.δ Y := by
  simp [loss,D.δ_fiber_silent f hf]

theorem loss_ι (f : X ⟶ Y) : D.loss (K.ι f) = D.δ X - D.δ (K.fiber f) := by
  have h : K.quiet (K.fiber (K.ι f)) :=
    K.quiet_fiber _ fun _ => (K.silent_comp_ι_iff ..).mp
  simp [loss,D.quiet h]

@[instance_reducible] def probe : Probe where
  C := C
  k := K
  loss f := ENNReal.ofReal (D.loss f)
  loss_iso e := by rw [D.loss_iso]; simp
  loss_comp f g := by
    rw [← ENNReal.ofReal_add (D.loss_nonneg _) (D.loss_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (D.loss_comp ..)
  loss_pair f g := by
    rw [D.loss_pair, ENNReal.ofReal_add (D.loss_nonneg _) (D.loss_nonneg _)]

theorem probe_loss (f : X ⟶ Y) : D.probe.loss f = ENNReal.ofReal (D.loss f) := rfl


theorem cost_silent_comp (f : X ⟶ Y) :
    cost (P := D.probe) (U := X) (fun a => K.silent (a ≫ f)) =
      ENNReal.ofReal (D.δ X - D.δ (K.fiber f)) := by
  apply le_antisymm
  · rw [← D.loss_ι, ← D.probe_loss]
    exact cost_le _ (K.silent_fiber f)
  · apply le_cost
    intro A a ha
    have h := D.loss_comp a f
    rw [D.loss_silent _ ha, show D.loss f = D.δ Y - D.δ X + D.δ (K.fiber f) from rfl] at h
    rw [D.probe_loss]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem cost_silent (X : C) :
    cost (P := D.probe) (U := X) (fun a => K.silent a) = ENNReal.ofReal (D.δ X) := by
  simpa [D.quiet (show K.quiet _ from K.quiet_unitFiber X)] using D.cost_silent_comp (𝟙 X)

end RealDim
end BSD.Probe.Kit

end OAI.NumberTheory.BirchSwinnertonDyer
