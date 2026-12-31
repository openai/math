module

public import OAI.NumberTheory.Langlands.EN.Joint
public import OAI.NumberTheory.Langlands.EN.EmitterHeat

import OAI.NumberTheory.Langlands.EN.World.CostGrade
import OAI.NumberTheory.Langlands.EN.World.SplitCost

/-!
# Proof of joint grading for emitters

Following P7 wave-entropy EN7. Cost comparison on split references and the
heating lemma for references in `World.CostGrade`; apply at the exact
splitting time from emitter heating, and use continuity on reference
completions. In the optimizer inequality the weak norm estimate on grades
suffices.
-/

public section
namespace OAI.NumberTheory.Langlands.EN

open _root_.Filter ALab
open scoped Topology

variable {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]
variable (S : RefSpec V) (h : S.Valid W.wt)
variable {A L Q : ALab K}


private theorem tadd {f g : ℕ → EReal} {a b : EReal}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (h : a ≠ ⊤ ∨ b ≠ ⊥) (h' : a ≠ ⊥ ∨ b ≠ ⊤) :
    Tendsto (fun n => f n + g n) atTop (𝓝 (a + b)) :=
  Tendsto.comp (EReal.continuousAt_add (p := (a,b)) h h') (hf.prodMk_nhds hg)

private theorem tcost {A : Lab K} (x : State W.gen A)
    {z : W.Refs S A} {u : ℕ → W.Refs S A}
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => W.cost S (u n) x) atTop (𝓝 (W.cost S z x)) := by
  simp only [World.cost_def, sub_eq_add_neg, ← EReal.coe_neg]
  refine tadd tendsto_const_nhds
    ((continuous_coe_real_ereal.tendsto _).comp (Tendsto.neg (tendsto_finsetSum _ ?_)))
    (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  intro i _
  exact tendsto_const_nhds.mul (((Solar.continuous_J _ continuous_const
    continuous_id').tendsto _).comp (hu i))

omit [GoodWorld W] in
private theorem approxRefs {z : W.Refs S A.lab} (hz : W.ClosedRefs S A z) :
    ∃ u : ℕ → W.EmRefs S A, ∀ i, Tendsto (fun n => (u n i).state) atTop (𝓝 (z i)) := by
  choose f hf hf' using fun i => mem_closure_iff_seq_limit.mp (hz i)
  choose u hu using hf
  exact ⟨fun n i => u i n, by simpa only [hu]⟩

include h in
private theorem emin (z : W.EmRefs S A) :
    ∃ x : Em W.gen A, x.state = W.minimizer S (fun i => (z i).state) :=
  ⟨⟨_, W.capped_minimizer h A _ (fun i => (z i).capped),
    W.emit_minimizer h A _ _ _ (fun i => (z i).emits)⟩, rfl⟩

variable [EmHeatTheorem]

include h in
private theorem jointGrade (p : Flag A L Q)
    {z : W.Refs S L.lab} (hz : W.ClosedRefs S L z)
    (x : State W.gen L.lab) :
    W.cost S (W.refQuot S p z) (p.quot x) + W.cost S (W.refKer S p z) (p.ker x) ≤ W.cost S z x := by
  obtain ⟨u, hu⟩ := approxRefs W S hz
  let v (n : ℕ) : W.Refs S L.lab := fun i => (u n i).state
  refine le_of_tendsto_of_tendsto' (tadd
      (tcost W S _ (u := fun n => W.refQuot S p (v n))
        (fun i => (p.continuous_quot.tendsto _).comp (hu i)))
      (tcost W S _ (u := fun n => W.refKer S p (v n))
        (fun i => (p.continuous_ker.tendsto _).comp (hu i)))
      (.inr ((W.good_cost h _).ne_bot _)) (.inl ((W.good_cost h _).ne_bot _)))
    (tcost W S x (u := v) hu) (fun n => W.cost_flag_of_heat h p _ _ _ ?_ x)
  intro i
  obtain ⟨a, b, hab⟩ := (u n i).capped
  exact ⟨_, sub_nonneg.mpr hab.1, Em.heat_split p hab le_rfl⟩

theorem emJointProof : EmJointTheorem where
  em_min := emin
  em_min_closed W _ S h _ _ hz := by
    obtain ⟨u, hu⟩ := approxRefs W S hz
    refine isClosed_closure.mem_of_tendsto
      (W.tendsto_minimizer h (z := fun n i => (u n i).state) hu)
      (.of_forall fun n => subset_closure (emin W S h (u n)))
  quot_closed p _ hx := by
    refine Set.MapsTo.closure ?_ p.continuous_quot hx
    rintro _ ⟨x,rfl⟩
    exact ⟨x.quot p, rfl⟩
  ker_closed p _ hx := by
    refine Set.MapsTo.closure ?_ p.continuous_ker hx
    rintro _ ⟨x,rfl⟩
    exact ⟨x.ker p, rfl⟩
  cost_grade_joint W _ S h _ _ _ p := jointGrade W S h p
  min_grade_joint W _ S h _ _ _ p _ hz := by
    intro m q k
    have g := jointGrade W S h p hz m
    have g' : -pairing (p.quot m) q - pairing (p.ker m) k ≤ -dist m 0 ^ 2 := by
      rw [← EReal.coe_le_coe_iff, sub_eq_add_neg, EReal.coe_add, ← (W.isHN h _).value]
      exact (add_le_add ((W.isHN h _).support _) ((W.isHN h _).support _)).trans g
    unfold pairing at g'
    linarith only [p.norm_sq_grades m, g']

end OAI.NumberTheory.Langlands.EN
