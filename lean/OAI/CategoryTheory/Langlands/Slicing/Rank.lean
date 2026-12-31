module

public import OAI.CategoryTheory.Langlands.Slicing.Sharp
public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.CategoryTheory.Langlands.Slicing.Cast
import OAI.CategoryTheory.Langlands.Slicing.Gram
import OAI.CategoryTheory.Langlands.Slicing.Selector
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# P1 calculus:splitting: rank case
-/

noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {u : UFrame I} {C : Ac.{0}} [Abel C] [Tensor C]
  [Measured C] [TensorMeasured C] [Serre.Available.{0}]

local notation "P" => UFrame.ranked u (fun _ => C)

omit [Tensor C] [TensorMeasured C] in
public lemma size_diagRank (X : C) : len (P).cat (u.rankedDiag C X) = len C X :=
  tendsto_nhds_unique (u.ranked_transfers _ (u.rankedDiag C X)) tendsto_const_nhds

omit [TensorMeasured C] [Serre.Available] in
public lemma tensor_measured [TensorExact C]
    (mul : ∀ A B, len C (A ⊗ₒ B) = len C A * len C B)
    {X : C} (hx : 0 < len C X) :
    TensorMeasured C where
  len_tObj := mul
  len_tUnit' := by
    apply mul_right_cancel₀ hx.ne'
    rw [← mul, one_mul, (len C).iso (tLUnit _)]

omit [Tensor C] [TensorMeasured C] in
public lemma diag_size {X : C} (U : Sb X) :
    (len (P).cat).sb ((u.rankedDiag C).sub U) = (len C).sb U := by
  rw [UFrame.rankedDiag_sub]
  exact tendsto_nhds_unique ((u.ranked_transfers _).sb _ _) tendsto_const_nhds

lemma sub_cyl (X : C) (A : (P).cat) (s : I → Sb X) :
    (P).sub (u.rankedDiag C X ⊗ₒ A) (fun i => (s i).tensor ⊤) =
      ((P).sub (u.rankedDiag C X) s).tensor ⊤ := by
  let D := (P).obj (fun i => (s i).obj) ⟨len C X, .of_forall fun i => (len C).sb_le _⟩
  let f : ∀ i : I, Mor (D.rep i) X := fun i => (s i).incl
  have e : (P).sub (u.rankedDiag C X) s = ((P).map D (u.rankedDiag C X) f).range := by
    rw [← (P).sub_range]
    exact (P).sub_congr _ (fun i => (Sb.range_incl (s i)).symm)
  have b : (⊤ : Sb A) = ((P).map A A (fun _ => aid _)).range := by simp
  rw [e, b, ← Mor.range_tensor, ← (P).map_tensor, ← (P).sub_range]
  refine (P).sub_congr _ (fun i => ?_)
  change (s i).tensor ⊤ = ((s i).incl ⊗ₐ aid (A.rep i)).range
  rw [Mor.range_tensor, Sb.range_incl, Mor.range_aid]

open Transverse Selector

omit [TensorMeasured C] [Serre.Available] in
open scoped Classical in
lemma sharp_select {g : Grid} {X : C} (p : Splinter X g.val) (V : Sb X)
    (h : ∀ J, Sharp J (len C X) ((len C).sb V)
      ((len C).sb ((p.row J).push (V.tensor ⊤))))
    (s : Set g.Cell) :
    OnTape (len C X) g s ((len C).sb V) ((len C).sb ((select p s).push (V.tensor ⊤))) := by
  have hb : (back p s.toFinset).Monic := back_monic p _ (.id _)
  rw [select, Mor.seq_push, Length.sb_push_monic _ hb]
  exact onTape (h _)

public theorem splitting_rank [u.CI] [QLinear C]
    (sizes : ∀ a : ℝ, 0 < a → ∃ N, len C N = a)
    {X : C} (hx : 0 < len C X) :
    ∃ A : (P).cat, len (P).cat A = 1 ∧
      ∃ p : Prism (u.rankedDiag C X ⊗ₒ A), Effective (fun V => V.tensor ⊤) p := by
  obtain ⟨d⟩ := gram u
  choose b hb _ sharp using fun i =>
    transverse_rank (len C) len_tObj sizes hx (d.g i).2

  let A : (P).cat := (P).obj (fun i => (b i).C) ⟨1, .of_forall fun i => (hb i).le⟩
  let X₀ := u.rankedDiag C X
  let Y := X₀ ⊗ₒ A
  refine ⟨A, tendsto_nhds_unique (u.ranked_transfers _ A)
    (tendsto_const_nhds.congr (fun i => (hb i).symm)), ?_⟩
  suffices Nonempty (Cast d.deck Y (.id _) (fun V : Sb X₀ => V.tensor (⊤ : Sb A))) from
    ⟨_, this.some.effective⟩
  refine ⟨{
    faithful := fun _ _ e => e
    map := fun s => (P).map Y Y (fun i => select (b i) (s i))
    full := ?_
    compl := fun s => ?_
    inf := fun s t => ?_
    pos := hx.trans_eq (size_diagRank X).symm
    top := Sb.top_tensor_top ..
    mono := fun _ _ h => Sb.tensor_mono h le_rfl
    test := ?_
  }⟩
  · rw [← (P).map_aid]
    exact (P).map_congr Y Y fun i => select_top (b i)
  · rw [← (P).map_aid, ← (P).map_sub]
    exact (P).map_congr Y Y fun i => select_compl (b i) (s i)
  · rw [← (P).map_seq]
    exact (P).map_congr Y Y fun i => select_inf (b i) (s i) (t i)
  · intro s z h U
    obtain ⟨v,rfl⟩ := (P).sub_surjective X₀ U
    change (len _).sb (((P).map Y Y _).push _) = min _ (z * len _ (u.rankedDiag C X))
    rw [size_diagRank, ← sub_cyl, ← (P).sub_push]
    exact to_limit hx d.fine (s := s) h
      ((u.ranked_transfers _).sb X₀ v)
      ((u.ranked_transfers _).sb Y _)
      (fun i => sharp_select (b i) (v i) (fun J => sharp i J _) (s i))

end OAI.CategoryTheory.Langlands.Slicing
