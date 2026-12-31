module

public import OAI.NumberTheory.Langlands.AR.TraceRow
public import OAI.NumberTheory.Langlands.UFrame.Scale
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Sequences of arithmetic systems

Admissible rows form a full additive subcategory of the product row category.
Their realizations land in the scaled limit categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open Filter
open scoped Ac Topology

variable {I J : Type} {n : I → ℝ}

structure Series {I : Type} (n : I → ℝ) (J : Type) where
  U : UFrame J
  k : J → ℝ
  pos : ∀ i, 0 < k i
  R : J → AR n

namespace Series

variable (s : Series n J)

def Nonpos : Prop := ∀ i X U, (s.R i).d X U ≤ 0

abbrev Admit (X : ∀ i, (s.R i).C) : Prop :=
  Admissible s.U s.k s.R X

theorem admit_zero : s.Admit (fun _ => 0) := by
  have hl (R : AR n) : len R.G (R.gen 0) = 0 :=
    (len_faithful _).eq_zero.mpr (R.gen.map_isZero (.zero _))
  have hd (R : AR n) : R.d 0 ⊤ = 0 := by
    have : (⊤ : Sb (R.gen 0)) = ⊥ := (len_faithful _).sb_eq_zero.mp (by simp [hl])
    rw [this, d_bot]
  exact ⟨⟨0, by simp [hl]⟩, by simp [hd]⟩

theorem admit_bip {X Y} (hx : s.Admit X) (hy : s.Admit Y) :
    s.Admit (fun i => bip (X i) (Y i)) := by
  constructor
  · obtain ⟨a, ha⟩ := hx.bound
    obtain ⟨b, hb⟩ := hy.bound
    refine ⟨a + b, ?_⟩
    filter_upwards [ha, hb] with i hi hj
    rw [Length.iso _ ((s.R i).gen.bipIso _ _), Length.bip, mul_add]
    exact add_le_add hi hj
  · have hd (R : AR n) (x y : R.C) :
        R.d (bip x y) ⊤ = R.d x ⊤ + R.d y ⊤ := by
      rw [← d_bip, Sb.prod_top_top, Mor.push_top,
        (R.gen.bipIso x y).inv_epic.range]
    simp only [hd, EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (s.pos _).le) (EReal.coe_ne_top _)]
    have h := (EReal.continuousAt_add (p := (0,0)) (by simp) (by simp)).tendsto.comp
      (hx.top.prodMk_nhds hy.top)
    simpa [Function.comp_def] using h

@[instance_reducible]
def rows : FullSub (Ac.pi (fun i => (s.R i).C)) where
  mem X := s.Admit (fun i => X i)
  zero := s.admit_zero
  add := s.admit_bip

@[instance_reducible]
def row (X) (h : s.Admit X) : s.rows.cat :=
  ⟨Ac.piObj X, h⟩

@[instance_reducible]
def eval (i : J) : AF s.rows.cat (s.R i).C :=
  s.rows.incl.seq (Ac.eval _ i)

@[simp] theorem eval_row (X) (h : s.Admit X) (i : J) :
    s.eval i (s.row X h) = X i := rfl

theorem admit (X : s.rows.cat) : s.Admit (fun i => s.eval i X) :=
  X.2

theorem ext_eval {X Y : s.rows.cat} {f g : Mor X Y}
    (h : ∀ i, (s.eval i).map f = (s.eval i).map g) : f = g :=
  s.rows.incl_faithful (Mor.pi_ext h)

@[instance_reducible]
def arrow (X Y : s.rows.cat) (f : ∀ i, Mor (s.eval i X) (s.eval i Y)) : Mor X Y :=
  s.rows.liftMor (Ac.piMor f)

@[simp] theorem eval_arrow (X Y : s.rows.cat)
    (f : ∀ i, Mor (s.eval i X) (s.eval i Y)) (i : J) :
    (s.eval i).map (s.arrow X Y f) = f i := rfl

abbrev genPlan := s.U.rankScale s.k s.pos (fun i => (s.R i).G)

abbrev locPlan (v : I) := s.U.rankScale s.k s.pos (fun i => (s.R i).L v)

theorem gen_ok (X : s.rows.cat) : s.genPlan.ok (fun i => (s.R i).gen (s.eval i X)) :=
  (s.admit X).bound

theorem loc_ok (X : s.rows.cat) (v : I) (a b : ℝ) :
    (s.locPlan v).ok (fun i => (s.R i).win v (s.eval i X) a b) := by
  obtain ⟨m, hm⟩ := (s.admit X).bound
  refine ⟨max (b - a) 0 * m, hm.mono fun i hi => ?_⟩
  change s.k i * len _ _ ≤ _
  rw [len_win, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi (le_max_right _ _)

end Series

end OAI.NumberTheory.Langlands.AR
