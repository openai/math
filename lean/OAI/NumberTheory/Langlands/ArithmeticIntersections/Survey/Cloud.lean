module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Climate
public import OAI.NumberTheory.Langlands.Search.Output
public import OAI.NumberTheory.Langlands.Search.LowerResults.LowerApi

/-! # Search through a survey -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
open First Pave Bench Search _root_.Filter

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {F : GField}
    {m : o.Axes} {W : o.Width} {g : ℕ} (P : Survey M F m W g)

local notation "w" => W.w * (F.d : ℝ)
local notation "D" => fuel g

variable {S : (fuel g).Ω → Type} [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)]
    (H : ∀ i : (fuel g).Ω, Score (P i.2).L → Score (S i))
    (h : ∀ i, S i → EReal)

variable {P H h} [Theory]

namespace Climate
variable (t : P.Climate H h)
include t

private lemma path [PNT.Chebotarev] :
    ∃ f V, Witness (L := fun n => (P n).L) D H h P.rack f V := by
  let d : Block := ⟨0,1/2,w⟩
  let s := d.h / F.d * (1 - Real.exp (-d.ℓ)) / W.w
  have hd : d.Good w := ⟨by dsimp [d];norm_num,t.pos,by dsimp [d];norm_num,by
    dsimp [d]; linarith [t.pos]⟩
  have hF : (0:ℝ) < F.d := by exact_mod_cast F.d_pos
  have hs : 0 < s := div_pos (mul_pos (div_pos hd.h_pos hF)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd.ℓ_pos)))) t.width
  let V : Ax g → ℝ := fun _ => s
  refine ⟨fun n => (P n).simplex 1 d ((P n).b 1).opp (slope V), V,
    t.witness (c := 1) hd (slope_ok (V := V) (fun _ => hs)) ?_ (fun _ => hs) le_rfl rfl⟩
  exact .of_forall (fun _ => ⟨_,rfl⟩)

variable [∀ i, CutOK (S i)] [LowerResults]

private lemma lower :
    Lower (L := fun n => (P n).L) D H (fun i => (P.rack i).exact (H i)) := by
  refine LowerResults.lower (L := fun n => (P n).L) D H
    (fun n => ((P n).b 1).geo w 1) (fun i => (P.rack i).spike)
    ?_ t.lift ?_ ?_
  · filter_upwards [t.valid.plot, small] with n hp hs
    exact (hp.bench 1).geo hs
  · filter_upwards [t.tuple] with i hi
    rw [T_eq,N_eq, ← pow_mul, ← pow_mul]
    exact hi _
  · filter_upwards [t.seasons, (D).snd.tendsto.eventually small] with i hi hs
    exact hi.rootFits hs

public lemma output [PNT.Chebotarev] [UpperResults] :
    SearchOutput (L := fun n => (P n).L) D H h P.rack := by
  refine UpperResults.search (L := fun n => (P n).L) D H h P.rack
    ⟨t.lower,t.lift,t.budget,?_,t.path⟩
  filter_upwards [t.seasons, (D).snd.tendsto.eventually
    ((T_large g).eventually (eventually_ge_atTop (2 * W.w)))] with i hi ht
  exact hi.cheap ht

end Climate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
