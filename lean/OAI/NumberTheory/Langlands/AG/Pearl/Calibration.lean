module

public import OAI.NumberTheory.Langlands.AG.Calibration
public import OAI.NumberTheory.Langlands.AG.SupCharge

/-!
# Passage of calibration along presentations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

open SupOp
variable {X Y : Space k} {s : Set X.Pt} {t : Set Y.Pt}

/-- Nonequivariant calibration. -/
structure Gold (s : Set X.Pt) : Prop where
  fin (a : SupOp s) : ∃ b : Finset ℤ, ∀ i ∉ b, a.part i = 0
  bij : Function.Bijective (ch s)

lemma bij_iff {A B C D : Type*} {u : A → B} {v : C → D} {f : A → C} {g : B → D}
    (hu : Function.Bijective u) (hv : Function.Bijective v) (h : ∀ x, v (f x) = g (u x)) :
    Function.Bijective f ↔ Function.Bijective g := by
  rw [← Function.Bijective.of_comp_iff' hv, show v ∘ f = g ∘ u from funext h,
    Function.Bijective.of_comp_iff _ hu]

variable [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k]

lemma Gold.of_pull {f : Y ⟶ X} (hs : IsClosed s) (e : ptMap f ⁻¹' s = t)
    (h : Function.Bijective (pull f e)) (g : Function.Bijective (WK.pull f e.subset))
    (a : Gold t) : Gold s := by
  refine ⟨fun b => ?_,(bij_iff g h (pull_ch hs f e)).mpr a.bij⟩
  obtain ⟨c,hc⟩ := a.fin (pull f e b)
  refine ⟨c,fun i hi => h.injective ?_⟩
  rw [map_zero]
  exact (Op.part_base _ (Carries.of_closed hs).rep _ _).trans (hc i hi)

variable [WK.StackAPI k]

lemma Gold.discrete [Zariski X] (hs : IsClosed s) (a : Gold s) :
    EO.Calibrated (GD.discrete X) s := by
  have g : Function.Bijective (WK.forget (G := GD.discrete X) (s := s)) :=
    WK.discrete.bijective
  refine ⟨fun b => ?_,(bij_iff g EO.bijective_op_discrete (EO.op_charge hs)).mpr a.bij⟩
  obtain ⟨c,hc⟩ := a.fin (EO.op b)
  refine ⟨c,fun i hi => EO.bijective_op_discrete.injective ?_⟩
  rw [map_zero]
  exact (EO.eval_part hs _ _ _).trans (hc i hi)

lemma Gold.present [Zariski X] (hs : IsClosed s) (a : Gold s)
    {G : GD Y} {f : Y ⟶ X} (b : GD.Map G (GD.discrete X) f)
    (hf : ZarSurj f) (sq : IsPullback G.src G.tgt f f) (e : ptMap f ⁻¹' s = t) :
    EO.Calibrated G t := by
  have h := EO.pull_kernel b hf sq e
  have g := WK.pullG_kernel b hf.fpqc sq e
  have c := a.discrete hs
  refine ⟨fun d => ?_, (bij_iff g h (EO.pull_charge hs b e)).mp c.bijective⟩
  obtain ⟨x,rfl⟩ := h.surjective d
  exact (c.finiteParts x).pull b hs e

end Pearl
end OAI.NumberTheory.Langlands.AG
