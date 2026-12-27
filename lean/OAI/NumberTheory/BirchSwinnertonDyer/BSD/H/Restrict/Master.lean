module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Prox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Lamp

/-!
# Cut inequalities from the AR objective
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

variable [CompleteSpace X]

open MeasureTheory in
private theorem degree_cut {p : Score X} (hp : p.L1) (y) (t) :
    p.deg (y ⊔ p.level t) - p.deg (p.level t) =
      (p ⊓ Score.const t).deg y - t * size (y ⊓ p.level t) := by
  have hk : (Score.const t : Score X).L1 := by simp
  rw [← Score.deg_const, Score.deg_layer hp, Score.deg_layer hp, Score.deg_layer (hp.inf hk),
    Score.deg_layer hk,
    ← integral_sub (hp.integrable_deg_layer _) (hp.integrable_deg_layer _),
    ← integral_sub ((hp.inf hk).integrable_deg_layer _) (hk.integrable_deg_layer _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [Score.level_inf, Score.level_const]
  have h := size_inf_add_size_sup y (p.level t)
  by_cases hs : s ≤ t
  · have hs' := p.antitone hs
    rw [_root_.ite_eq_left hs, inf_top_eq,top_inf_eq,inf_eq_right.mpr hs']
    have ha := size_inf_add_size_sup (p.level s) (y ⊔ p.level t)
    rw [← sup_assoc, sup_eq_left.mpr (hs'.trans le_sup_left)] at ha
    have hb := size_inf_add_size_sup (p.level s) y
    split <;> linarith only [h,ha,hb]
  · have hs' := p.antitone (not_le.mp hs).le
    rw [_root_.ite_eq_right hs, inf_bot_eq,bot_inf_eq,bot_inf_eq,inf_eq_left.mpr hs',
      inf_eq_left.mpr (hs'.trans le_sup_right)]
    split <;> linarith only [h]

variable (S : Finset V)

/-- Score of the sector minimizer, given a generic reference and
a reference to specialize. -/
def solve (f z : Score X) : Score X :=
  A.score (A.mini S (A.point f) (A.point z))

@[simp] theorem solve_l2 (f z) : (A.solve S f z).L2 := A.score_l2 _
@[simp] theorem solve_l1 (f z) : (A.solve S f z).L1 := A.score_l1 _

variable {f z : Score X}
local notation "p" => A.solve S f z
local notation "q" x:max => f.deg x + A.charge S x z
local notation "g" => expense wt A.R A.h S (fun v => A.R v (A.point z)) (A.point f)

theorem solve_trace (hf : f.L2) (hz : z.L2) :
    (p).trace = f.trace + (∑ v ∈ S, wt v) * z.trace := by
  rw [solve, A.trace_score, mini,
    (A.ar.isExpense_expense S _ _).vol_prox]
  simp only [Solar.vol_map,A.vol_point hf,A.vol_point hz, ← Finset.sum_mul]
  ring

private theorem g_χ (hf : f.L2) (x) :
    g (A.χ x) = A.cost x + ↑(-(q x)) := by
  rw [expense,aug,pair_comm, ← A.deg_score,A.score_point hf, add_comm (f.deg x),
    neg_add,WithTop.coe_add, ← add_assoc]; rfl

private theorem g_eq (t : ℝ) :
    g (A.χ ((p).level t)) = ↑(-(p).deg ((p).level t)) := by
  rw [solve,A.deg_score,A.χ_level,pair_comm]
  exact (A.ar.isExpense_expense S _ _).support_ind t

private theorem g_ge (x) :
    ↑(-(p).deg x) ≤ g (A.χ x) := by
  rw [solve,A.deg_score,pair_comm]
  exact (A.ar.isExpense_expense S _ _).cone.support _

private theorem level_le (hf : f.L2) (t) :
    (p).deg ((p).level t) ≤ q ((p).level t) := by
  have hr := g_eq (f:=f) (z:=z) A S t
  rw [A.g_χ S hf] at hr
  rw [← neg_le_neg_iff, ← WithTop.coe_le_coe, ← hr]
  exact le_add_of_nonneg_left (A.cost_nonneg _)

/-- The master cut inequality. -/
theorem master (hf : f.L2) (t : ℝ) (y : X) :
    let x := y ⊓ (p).level t
    A.cost x ≤ A.cost y +
      ↑((q x) - (q y) - t * size x + (p ⊓ Score.const t).deg y) := by
  let l := (p).level t
  let x := y ⊓ l
  let u := y ⊔ l
  have h : (A.cost x + ↑(-(q x))) + ↑(-(p).deg u) ≤
      (A.cost y + ↑(-(q y))) + ↑(-(p).deg l) := by
    rw [← A.g_χ S hf, ← A.g_χ S hf, ← g_eq A S t]
    refine (add_le_add le_rfl (g_ge A S u)).trans ?_
    unfold u x
    rw [A.χ_inf,A.χ_sup]
    exact (A.ar.isExpense_expense S _ _).submod _ _
  rw [add_assoc,add_assoc (A.cost y), ← WithTop.coe_add, ← WithTop.coe_add] at h
  dsimp only
  refine (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp (h.trans ?_)
  rw [add_assoc, ← WithTop.coe_add]
  apply add_le_add le_rfl
  rw [WithTop.coe_le_coe]
  unfold x u l
  linarith only [degree_cut (A.solve_l1 S f z) y t]

/-- Preservation of bounds for nonnegative specialized reference. -/
theorem solve_bounds {a b B : ℝ} (hB : 0 ≤ B)
    (hf₀ : Score.const a ≤ f) (hf₁ : f ≤ Score.const b)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ Score.const B) :
    Score.const a ≤ p ∧
      p ≤ Score.const (b + (∑ v ∈ S, wt v) * B) := by
  have hf : f.L2 := Score.Bounded.l2 ⟨_,_,hf₀,hf₁⟩
  have hz : z.L2 := Score.Bounded.l2 ⟨_,_,hz₀,hz₁⟩
  constructor
  · rw [Score.const_le_iff,(p).left]
    refine top_unique (le_iInf₂ fun t ht => ?_)
    by_contra! h
    let x := (p).level t
    have hs : size x < size (⊤ : X) := size_strictMono (lt_of_le_not_ge le_top h)
    have h₁ := Score.deg_shift_max (A.solve_l1 S f z) t ⊤
    rw [Score.deg_top,A.solve_trace S hf hz, ← A.charge_top S hz, ← Score.deg_top] at h₁
    have h₂ := Score.deg_delta_mono (by simp) hf.l1 hf₀ (le_top (a := x))
    rw [Score.deg_const,Score.deg_const] at h₂
    linarith only [h₁, h₂, level_le (z:=z) A S hf t,
      A.charge_mono S hB hz₀ hz₁ (le_top (a := x)),
      mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)]
  · intro t
    rw [Score.level_const]
    split
    · exact le_top
    rename_i ht

    by_contra! h
    let x := (p).level t
    have hs : 0 < size x :=
      (size_bot (X := X)).symm.trans_lt (size_strictMono (lt_of_le_not_ge bot_le h))
    have h₁ := Score.deg_shift_max (A.solve_l1 S f z) t ⊥
    rw [size_bot,Score.deg_bot] at h₁
    have h₂ := Score.deg_mono hf.l1 (by simp) hf₁ x
    rw [Score.deg_const] at h₂
    linarith only [h₁,h₂,level_le (z:=z) A S hf t,
      A.charge_le S hB hz₀ hz₁ x,
      mul_lt_mul_of_pos_right (not_le.mp ht) hs]

end BSD.H.Restrict.Body

namespace BSD.H.Restrict.Twin
open P2 SharedCat
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V : Type} {wt : V → ℝ} {A : Body X wt} {B : Body Y wt}
variable (T : Twin A B) (S : Finset V)

theorem solve_G {f z : Score X} (hf : f.Bounded) (hz : z.Bounded) :
    B.solve S (T.G f) (T.G z) = T.G (A.solve S f z) := by
  rw [Body.solve,Body.solve,T.point_G,T.point_G,T.G_score,
    T.prox S (A.bound_point hf) (A.bound_point hz)]

end BSD.H.Restrict.Twin

end OAI.NumberTheory.BirchSwinnertonDyer
