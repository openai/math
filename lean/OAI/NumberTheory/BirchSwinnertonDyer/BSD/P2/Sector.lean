module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.LabelLab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Local profiles

Locally constant profiles on sectors at `v` correspond to poles supported over `v`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open TopologicalSpace

namespace PlaceOver

variable {v : Place ℚ}

private theorem compactSpace_aux : CompactSpace (PlaceOver v) := by
  infer_instance

/-- Factorization through some finite level. -/
theorem exists_factors {α : Type*} (f : PlaceOver v → α) (hf : IsLocallyConstant f) :
    ∃ F : Level, ∀ x y : PlaceOver v, x.1.res F = y.1.res F → f x = f y := by
  have : CompactSpace (PlaceOver v) := compactSpace_aux
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  have hc : IsCompact {z : PlaceOver v × PlaceOver v | f z.1 ≠ f z.2} :=
    ((isClosed_discrete {w : α × α | w.1 ≠ w.2}).preimage
      (hf.continuous.prodMap hf.continuous)).isCompact
  let U (F : Level) := {z : PlaceOver v × PlaceOver v | z.1.1.res F ≠ z.2.1.res F}
  have op (F) : IsOpen (U F) := isOpen_ne_fun
    ((AbsPlace.continuous_res F).comp (continuous_subtype_val.comp continuous_fst))
    ((AbsPlace.continuous_res F).comp (continuous_subtype_val.comp continuous_snd))
  have mono : Monotone U := by
    intro F G h z hz e
    exact hz (by simpa using congrArg (Level.below h) e)
  obtain ⟨F,hF⟩ := hc.elim_directed_cover U op (by
    intro z hz
    rw [Set.mem_iUnion]
    by_contra! h
    have e : z.1 = z.2 := Subtype.ext (AbsPlace.ext fun F => not_not.mp (h F))
    exact hz (congrArg f e)) mono.directed_le
  exact ⟨F, fun x y h => by by_contra ne; exact hF (a := (x,y)) ne h⟩

end PlaceOver

namespace Pole

variable {v : Place ℚ}

lemma locallyConstant_lab (p : Pole) (v : Place ℚ) :
    IsLocallyConstant (fun x : PlaceOver v => p x.lab) := by
  obtain ⟨F,h⟩ := p.exists_atLevel
  have hg : IsLocallyConstant (p.down F) := fun _ => isOpen_discrete _
  have e : (fun x : PlaceOver v => p x.lab) =
      p.down F ∘ (fun x => x.1.res F) := funext fun x => (h.down_res _).symm
  rw [e]
  exact hg.comp_continuous ((AbsPlace.continuous_res F).comp continuous_subtype_val)

private theorem realize (f : PlaceOver v → ℝ) (hf : IsLocallyConstant f) :
    ∃ p : Pole, (∀ x : PlaceOver v, p x.lab = f x) ∧
      (∀ x ∉ Label.baseSet v, p x = 0) := by
  classical
  obtain ⟨F,h⟩ := PlaceOver.exists_factors f hf
  let g (u : Place F) := if e : (F.above u).base = v then f ⟨_,e⟩ else 0
  have gs : (Function.support g).Finite :=
    (F.finite_base v).subset (fun u hu => by
      have hu : g u ≠ 0 := hu
      by_contra he
      exact hu (_root_.dite_eq_right (by simpa using he)))
  refine ⟨ofPlaces F (Finsupp.ofSupportFinite g gs), ?_, ?_⟩
  · intro x
    rw [PlaceOver.lab, ofPlaces_inl]
    show g _ = f x
    unfold g
    rw [_root_.dite_eq_left (by simp [x.property])]
    exact h _ _ (by simp)
  · rintro (x|x) hx
    · rw [ofPlaces_inl]
      exact _root_.dite_eq_right (by simpa using hx)
    · simp

/-- Zero extension from the sectors at one place. -/
def extendPlace (f : LocallyConstant (PlaceOver v) ℝ) : Pole :=
  Classical.epsilon fun p =>
    (∀ x : PlaceOver v, p x.lab = f x) ∧ ∀ x ∉ Label.baseSet v, p x = 0

@[simp] lemma extendPlace_lab (f : LocallyConstant (PlaceOver v) ℝ) (x : PlaceOver v) :
    extendPlace f x.lab = f x :=
  (Classical.epsilon_spec (realize f f.isLocallyConstant)).1 x

lemma extendPlace_off (f : LocallyConstant (PlaceOver v) ℝ)
    {x} (h : x ∉ Label.baseSet v) : extendPlace f x = 0 :=
  (Classical.epsilon_spec (realize f f.isLocallyConstant)).2 x h

/-- Unit mask of a clopen. -/
def sector (v : Place ℚ) (U : Clopens (PlaceOver v)) : Pole :=
  extendPlace ((LocallyConstant.const _ (1:ℝ)).indicator U.isClopen)

variable (v) (U : Clopens (PlaceOver v))

open Classical in
lemma sector_lab (x : PlaceOver v) :
    sector v U x.lab = if x ∈ U then 1 else 0 := by
  rw [sector, extendPlace_lab, LocallyConstant.indicator_apply_eq_if]
  by_cases h : x ∈ U <;> simp [h]

lemma sector_off {x} (h : x ∉ Label.baseSet v) : sector v U x = 0 :=
  extendPlace_off _ h

lemma sector_nonneg : 0 ≤ sector v U := by
  intro x
  induction x using PlaceOver.lab_cases v with
  | onLab x => rw [sector_lab]; split <;> simp
  | off x h => rw [sector_off _ _ h]; simp

lemma sector_le : sector v U ≤ atBase v := by
  intro x
  induction x using PlaceOver.lab_cases v with
  | onLab x => rw [sector_lab]; split <;> simp
  | off x h => rw [sector_off _ _ h]; exact atBase_nonneg v x

@[simp] lemma sector_top : sector v ⊤ = atBase v := by
  ext x
  induction x using PlaceOver.lab_cases v with
  | onLab x => simp [sector_lab]; trivial
  | off x h => simp [sector_off _ _ h, atBase_apply, h]

@[simp] lemma sector_bot : sector v ⊥ = 0 := by
  ext x
  induction x using PlaceOver.lab_cases v with
  | onLab x => simp [sector_lab]; exact id
  | off x h => simp [sector_off _ _ h]

end Pole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
