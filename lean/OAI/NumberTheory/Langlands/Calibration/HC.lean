module

public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.CategoryTheory.Langlands.BoxAc.ModuleBox
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.Law.Step
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.LawObservations

/-!
# Calibration's horizontal hypothesis

Here is the formulation with actual step representations and
matrices in our diagram convention of additive (`QLinear`) shapes.
We use that convention also for `calibration:horizontal`'s quivers.

In `ByDiagrams`:
* Premise: two ways with horizontal then neutral coefficients
  give the same external laws jointly. See `twoWays_iff`
  (`Law.TwoWays`) for the equivalence.
* Conclusion: *one* representation recovering all ranks in horizontal.
  Agreement is matrix-wise by our paired-test convention; see
  `BoxAc.observe_eq_iff` reformatting on additive hull arrows.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open scoped Ac
open Law

public theorem q_of_action {A C : Ac} [Tensor A] [QLinear A] (S : ActionA C A) :
    QLinear C := by
  constructor
  intro X n pos
  let f := S.left X
  let e : IsoA (f (tUnit A)) X := S.unit X
  have eq (k : ℕ) : k • aid X = e.inv ≫ₐ f.map (k • aid (tUnit A)) ≫ₐ e.hom := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul, f.map_add, f.map_aid, Mor.add_seq, Mor.seq_add,
        Mor.aid_seq, e.inv_hom, ih]
  rw [eq]
  exact e.inv_isIso.seq ((f.map_isIso (QLinear.isIso_nsmul_aid _ _ pos)).seq e.hom_isIso)

open CategoryTheory.Langlands.BoxAc

private def emb (B H : Ac.{0}) [Tensor H] := (box B H).right (tUnit H)

private def iso (B H : Ac.{0}) [Tensor H] :
    BiAI ((action B H).pre (emb B H) (.id H)) (box B H) where
  app X h := (box B H).iso (.refl X) (tLUnit h)
  natural {X X' h h'} f g := by
    change (action B H).map ((box B H).map f (aid _)) g ≫ₐ
      (box B H).map (aid X') (tLUnit h').hom =
      (box B H).map (aid X) (tLUnit h).hom ≫ₐ _
    erw [action_map_box, ← (box B H).map_seq, ← (box B H).map_seq, tLUnit_nat,
      Mor.aid_seq, Mor.seq_aid]

variable [Serre.Available.{0}] {A H : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor H] [Abel H] [Measured H] [TensorMeasured H]

@[expose] public def ByDiagrams (j : TFun A H) : Prop :=
  ∀ (B : Ac.{0}) [QLinear B] {I : Type} {U : UFrame I} (F : AF (cat B H) (Step U A)),
    IsBalanced ((action B H).restrict j) (observe F (U.rankedDiag A)) →
    ∃ (J : Type) (V : UFrame J) (R : AF B (Step V H)),
      observe R (V.rankedDiag H) = observeBi ((box B H).post F)

omit [Abel H] [Measured H] [TensorMeasured H] in
private theorem obs {C : Ac.{0}} (S : ActionA C H) {I : Type} {U : UFrame I}
    (F : AF C (Step U A)) :
    internal S (observe F (U.rankedDiag A)).rk = observeBi (S.post F) := by
  funext t
  erw [internal, observe_rk F (U.rankedDiagT A), Test.pair, Fmt.map_pair]
  rfl

public theorem hc_iff [QLinear H] (j : TFun A H) : j.HC ↔ ByDiagrams j := by
  constructor
  · intro hc B _ I U F h
    obtain ⟨J, V, G, _, eq⟩ := (hc ⟨step_realizable F, h⟩).realizable.step
    refine ⟨J,V,(emb B H).seq G,?_⟩
    rw [← observe_pull, eq, obs]
    exact observeBi_iso ((iso B H).post F)
  · intro cmp C S L h
    obtain ⟨I, U, F, _, rfl⟩ := h.realizable.step
    have split : RespectsSplit (observe F (U.rankedDiag A)).rk := by
      have eq : @TLaw.rk _ _ _ (observe F (U.rankedDiag A)) =
          (fun {_ _} f => (len _).rk (F.map f)) := by
        funext x y f
        exact observe_rk F (U.rankedDiagT A) f
      rw [eq]; exact (len _).respectsSplit.map F
    refine ⟨?_, split.balanced_internal S⟩
    have := q_of_action S
    let π := eval S (.id C)
    have bal : IsBalanced ((action C H).restrict j) (observe (π.seq F) (U.rankedDiag A)) :=
      h.balanced.pull split π (BiAI.pre (evalMove S (.id C)) (.id _) j.toAF)
    obtain ⟨J,V,R,eq⟩ := cmp C _ bal
    rw [obs]
    change observe R (V.rankedDiag H) = observeBi (S.post F) at eq
    rw [← eq]
    exact step_realizable R

end OAI.NumberTheory.Langlands.Calibration
