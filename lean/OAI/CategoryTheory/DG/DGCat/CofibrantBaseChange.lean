import OAI.CategoryTheory.DG.BaseChange.Mates
import OAI.CategoryTheory.DG.DGCat.OppositeEquivalences
import OAI.CategoryTheory.DG.SurjectionFamily

/-!
Along a cofibration, restriction preserves projectively cofibrant modules and extension preserves
quasi-isomorphisms.
-/

/-! Restriction along a cofibration preserves `ProjectivelyCofibrant` modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open DGModule MorphismProperty

set_option backward.isDefEq.respectTransparency false

variable {A B : DG.DGCat} {f : A ⟶ B}

lemma SurjectionFamily.trivialFib_snd (c : SurjectionFamily) (hq : Function.Surjective c.q)
    (hp : ∀ j, (c.p j).QuasiIso) : trivialFib DG.DGCat c.snd := by
  refine ⟨hq, fun i j => (Chains.trivialFib_iff _).mpr ?_⟩
  exact ⟨(Chains.epi_iff _).mpr (c.surj_snd _ _), c.quasi_snd _ _ (hp _)⟩

/-- Strict lift of a thin surjection of modules. -/
lemma DGCat.lift_trivialFib (hf : cof DG.DGCat f)
    {M : DGModule A} {N : DGModule B} (g : M ⟶ restrict f N) (hg : TrivialFibration g) :
    ∃ (Q : DGModule B) (p : Q ⟶ N) (e : restrict f Q = M),
      (pull f).map p = eqToHom e ≫ g ∧ TrivialFibration p := by
  let u : SurjectionFamily.Input f M N := ⟨g, fun a => (hg a).1⟩
  have we : WeakEq u.g := fun a => (hg a).2
  have :=
    hf _ (u.surjectionFamily.trivialFib_snd u.surjectionFamily_q_surj
        (u.surjectionFamily_p_weakEq we))
  have sq : CommSq u.start f u.surjectionFamily.snd u.bottom := ⟨u.start_snd⟩
  obtain ⟨Q, p, e, h, s, w⟩ := u.extension sq.lift sq.fac_left sq.fac_right
  exact ⟨Q, p, e, h, fun b => ⟨s b, w we b⟩⟩

lemma split_over_cof (hf : cof DG.DGCat f)
    {M : DGModule A} {N : DGModule B} (hn : ProjectivelyCofibrant N)
    (g : M ⟶ restrict f N) (hg : TrivialFibration g) :
    ∃ s, s ≫ g = 𝟙 _ := by
  obtain ⟨Q, p, e, h, hp⟩ := DGCat.lift_trivialFib hf g hg
  obtain ⟨t, ht⟩ := hn p hp (𝟙 _)
  refine ⟨(pull f).map t ≫ eqToHom e, ?_⟩
  erw [Category.assoc, ← h, ← Functor.map_comp, ht]
  rfl

lemma DGModule.projCof_restrict (hf : cof DG.DGCat f) {N : DGModule B}
    (hn : ProjectivelyCofibrant N) :
    ProjectivelyCofibrant (restrict f N) := by
  obtain ⟨Q, i, p, e, hi, hp⟩ :=
    factorizationData (cof _) (trivialFib _) (initial.to (restrict f N))
  obtain ⟨s, hs⟩ := split_over_cof hf hn p ((trivialFib_iff p).mp hp)
  have hq : ProjectivelyCofibrant Q :=
    (free_iff Q).mp (by unfold Cofibrant; rw [initial.hom_ext (initial.to Q) i]; exact hi)
  intro X Y g hg h
  obtain ⟨k, hk⟩ := hq g hg (p ≫ h)
  exact ⟨s ≫ k, by rw [Category.assoc, hk, ← Category.assoc, hs, Category.id_comp]⟩

lemma DGCat.cof_inj_map (hf : cof DG.DGCat f) (a b : A.Obj) :
    Function.Injective (f.map a b) := by
  let N := corep (f.obj a)
  obtain ⟨M, i, g, _, hi, hg⟩ :=
    factorizationData (cof _) (trivialFib _) (0 : corep a ⟶ restrict f N)
  obtain ⟨Q, p, rfl, _, _⟩ := DGCat.lift_trivialFib hf g ((DGModule.trivialFib_iff _).mp hg)
  intro x z h
  apply (DGModule.mono_iff _).mp (mono_cof hi) b
  erw [yonedaEval_app i _ x, yonedaEval_app i _ z]
  exact congrArg (fun r => (Q.act (f.obj a) (f.obj b)).e r (yonedaEval (M := restrict f Q) i)) h

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open DGModule

set_option backward.isDefEq.respectTransparency false

lemma projCof_graph_row {A B : DG.DGCat} {f : A ⟶ B} (hf : cof DG.DGCat f) (b : B.Obj) :
    ProjectivelyCofibrant ((graph f).row b) :=
  ProjectivelyCofibrant.transfer (BaseChange.repIso f b).symm
    (projCof_restrict ((cof_opp f).mpr hf) (projCof_corep (A := opp.obj B) b))

lemma homotopical_push_cof {A B : DG.DGCat} {f : A ⟶ B} (hf : cof DG.DGCat f) :
    Homotopical (push f) := by
  intro _ _ _ w b
  exact balancedTensor.weakEq_left (projCof_graph_row hf b) w

end

end OAI.CategoryTheory.DG.DGCat
