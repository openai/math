module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Warm
public import OAI.NumberTheory.Langlands.Cyc.Calibration
import OAI.NumberTheory.Langlands.Cyc.Branches
import OAI.NumberTheory.Langlands.Cyc.CycloBasic
import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-! # Peak estimate for passive slot overlap -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South

open CategoryTheory.Langlands

open Cyc Filter Topology
variable {N : Ac.{0}} [Tensor N]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
  {f : Film p S F} {X : N}

def lint (d : ℝ) {A : FB C} (s t : Sb (gen C A)) :=
  len C (win d A) - rk (genRed d s ⊔ genRed d t)

private theorem rotate {y : S.pred X} (h : f.Jump y)
    {d : ℝ} (hd : 0 < d) (z : Pt p) (u) :
    f.cut (Cyc.rotate u z) d y = f.cut z d y := by
  rw [← dist_le_zero]
  apply le_of_forall_pos_le_add
  intro ε pe
  obtain ⟨_, _, j⟩ := h (ε/d) (by positivity)
  simpa [hd.ne'] using j (Cyc.rotate u z).property z.property hd
    (contact_pow z.property.disk u _)

private theorem mild (hf : f.Warm) (y : S.pred X) (s : Sb (gen C (F X)))
    {d} (hd : 0 < d) :
    Pt.wpsh (-(fun z : Pt p => lint d s (f.genCut z y))) := by
  let b := rk (genRed d s) + d * rk y - len C (win d (F X))
  refine ((BLine.wpshOn_const b).add
    (hf.wpsh y s (isOpen_punct _) le_rfl (BLine.harmOn_const d) (fun _ _ => hd.le))).congr ?_
  intro x hx
  filter_upwards [(BLine.tendsto_pt_cn x) ((isOpen_punct _).mem_nhds hx)] with z hz
  change b + - rk (genRed d (f.genCut z y) ⊓ genRed d s) =
    - lint d s (f.genCut (Pt.at z) y)
  rw [Pt.val_at (pt_mem_punct.mp hz), inf_comm]
  have a : rk (f.genCut z y) = rk y := (f.view z).rk_app _
  have e : rk (genRed d s ⊔ genRed d (f.genCut z y)) + rk (genRed d s ⊓ genRed d (f.genCut z y))
       = rk (genRed d s) + rk (genRed d (f.genCut z y)) := Length.modular ..
  rw [rk_genRed _ (f.genCut z y), a, max_eq_left hd.le] at e
  unfold b lint
  linarith

theorem peak (hf : f.Warm) {y : S.pred X} (j : f.Jump y) (s : Sb (gen C (F X)))
    {d} (hd : 0 < d)
    {a : K p} {q} (V : Vertex a q) {z : Pt p} (hz : v a < v z.val)
    {b} (low : lint d s (f.genCut z y) ≤ b * v a) :
    ∃ l, Tendsto (fun z : Pt p => lint d s (f.genCut z y)) (Pt.fog a V.r).f (𝓝 l) ∧
      l ≤ b*q := by
  refine V.upper _ ?_ (mild hf y s hd) ?_ ?_ hz low
  · apply continuous_const.sub
    exact continuous_rk.comp (lipschitz_rk_sup.continuous.comp
      ((continuous_const (y := genRed d s)).prodMk (hf.cont y d).domRestrict))
  · intro z
    unfold lint
    rw [sub_nonneg, ← Length.sb_top]
    exact (len C).sb_mono le_top
  · intro z u
    change len C _ - rk (genRed d s ⊔ f.cut (Cyc.rotate u z) d y) = _
    rw [rotate j hd]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
