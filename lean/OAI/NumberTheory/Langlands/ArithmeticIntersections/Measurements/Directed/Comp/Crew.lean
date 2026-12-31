module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.AtDeck
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-! Gathering issued deck prices: system, agreement, domination. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp

open Filter
open scoped Ac NNReal
open Tensor (Format)

open Arith MeasureTheory

variable {R : Arith} [SlopeTensor R] {W : Set R.Place} [BandAPI R]
  [∀ v : W, v.val.Central]

variable {I N : Type}

/-- Hypotheses for comparison across deck prices. -/
structure Crew (p : Mix W I N) where
  t : Timer I
  law : p.Law t
  ledger : Ledger I (RayStar N)
  certified : ledger.Certified t
  gen : Price (R.boundCat W) (RayStar N)
  loc (v : W) : p.world v → Price v.val.L (RayStar N)
  gen_issued : Issuance ledger (genKit W) p.gen gen
  loc_issued (v : W) (w : p.world v) : Issuance ledger (localKit v.val) (p.loc v w) (loc v w)

namespace Crew

variable {p : Mix W I N} (c : Crew p) (v : W) (w : p.world v)

abbrev system : System W N where
  world := p.world
  gen := c.gen.score
  loc v w := (c.loc v w).score

omit [SlopeTensor R] in
theorem good_eq (W : Set R.Place) : (genKit W).good = Bundle.BoundedSlopes :=
  funext fun X => propext <| genKit_good X

theorem local_eq : (localKit v.val).good = Bundle.BoundedSlopes :=
  funext fun X => propext <| localKit_good v.val X

theorem gen_law : c.system.gen.Law Bundle.BoundedSlopes := by
  rw [← good_eq W]
  exact c.gen_issued.score.law

theorem loc_law : (c.system.loc v w).Law Bundle.BoundedSlopes := by
  rw [← local_eq v]
  exact (c.loc_issued v w).score.law

variable [BatchAPI]

theorem regular : Price.Regular (c.system.loc v) Bundle.BoundedSlopes := by
  rw [← local_eq v]
  exact Comp.regular c.certified (c.loc_issued v) (c.law.continuous v)

variable {A B : Ports (R.boundCat W)}
  {S L : Type} [Finite L]
  {f : L → Mor A.obj B.obj} {σ : L → ℝ}

section

variable {F : Format S L}
  {s : Seating A.pos B.pos S (RayStar N)}
  {check : Set (Seating A.pos B.pos S (RayStar N))}
  {u : Ticket (R.boundCat W) I A.pos B.pos S L}
  {z : ℝ}

theorem capture_loc
    (ha : A.Good (genKit W).good) (hb : B.Good (genKit W).good)
    (hf : s.Runs (C := v.val.L) A B (fun l => atPlace v (f l))) (hσ : F.LocalSum σ)
    (hz : ↑z < value (c.loc v w) A B F (fun l => atPlace v (f l)) s σ)
    (hc : check.Finite) :
    ∃ u, Ticket.Valid c.ledger c.t (genKit W) A B F f check u ∧
      0 < (p.loc v w).park u.src u.tgt (fun i => atPlace v (u.run i))
        s.paint s.across (u.quote 1 z σ s.times) := by
  let : QLinear (stampAt v).cat := inferInstanceAs (QLinear v.val.L)
  exact capture_shift c.certified (shift v) (c.loc_issued v w) ha hb hf hσ hz hc zero_lt_one

theorem pay_loc (hu : u.Valid c.ledger c.t (genKit W) A B F f check)
    (ha : A.Good (genKit W).good) (hb : B.Good (genKit W).good)
    (hs : s ∈ check)
    (hf : s.Runs (C := v.val.L) A B (fun l => atPlace v (f l))) (hσ : F.LocalSum σ)
    (hz : value (c.loc v w) A B F (fun l => atPlace v (f l)) s σ ≤ ↑z) :
    (p.loc v w).park u.src u.tgt (fun i => atPlace v (u.run i))
      s.paint s.across (u.quote 1 z σ s.times) = 0 := by
  let : QLinear (stampAt v).cat := inferInstanceAs (QLinear v.val.L)
  exact hu.pay_shift (shift v) (c.loc_issued v w) ha hb hs hf hσ hz

theorem agree_value [IsEmpty A.pos] [IsEmpty B.pos]
    (ha : A.Good (genKit W).good) (hb : B.Good (genKit W).good)
    (hpaint : s.paint = id) (hf : s.Runs A B f) (hσ : F.LocalSum σ)
    (hfree : ∀ l, (genKit W).Free (f l)) :
    value (c.loc v w) A B F (fun l => atPlace v (f l)) s σ =
      value c.gen A B F f s σ := by
  have hm : s.Runs (C := v.val.L) A B (fun l => atPlace v (f l)) := fun l => (hf l).specialize v
  have turn (u : Ticket _ I _ _ _ _)
      (hu : u.Valid c.ledger c.t (genKit W) A B F f {s}) y :
      p.gen.park u.src u.tgt u.run s.paint s.across y = 0 ↔
        (p.loc v w).park u.src u.tgt (fun i => atPlace v (u.run i)) s.paint s.across y = 0 := by
    rw [hpaint]
    exact c.law.agree hu.safe hu.bare.1 hu.bare.2 (hu.eventually_free hfree) v w s.across y
  apply eq_test
  intro z
  constructor
  · intro hz; by_contra! he
    obtain ⟨u, hu, low⟩ := capture c.certified c.gen_issued ha hb hf hσ he
      (Set.finite_singleton s) zero_lt_one
    exact low.ne' ((turn u hu _).mpr (c.pay_loc v w hu ha hb (s := s) rfl hm hσ hz))
  · intro hz; by_contra! he
    obtain ⟨u, hu, low⟩ := c.capture_loc v w ha hb hm hσ he (Set.finite_singleton s)
    exact low.ne' ((turn u hu _).mp (hu.pay c.gen_issued ha hb (s := s) rfl hf hσ hz))

end

variable {F : Format (Book N) L}

theorem agree_one {f : L → Mor (tUnit (R.boundCat W)) (tUnit (R.boundCat W))}
    (hσ : F.LocalSum σ)
    (hfree : ∀ l, (genKit W).Free (f l)) :
    (c.system.loc v w).val .one .one F σ (fun l => atPlace v (f l)) =
      c.system.gen.val .one .one F σ f := by
  have r (l) : Runs .one .one (f l) := .forward (fun i => nomatch i)
  have h := c.agree_value v w (A := .one) (B := .one) .one .one (by rfl)
    (home_runs _ r id) hσ hfree
  erw [value_home, value_home] at h
  exact h

theorem agree (f : L → Mor (tUnit R.B) (tUnit R.B))
    (hσ : F.LocalSum σ) :
    (c.system.loc v w).val .one .one F σ (fun i => v.val.atL.map (f i)) =
      c.system.gen.val .one .one F σ (fun i => (R.bound W).incl.map (f i)) := by
  erw [← c.agree_one v w hσ (fun i => genKit_free.mpr ⟨_, rfl⟩)]
  congr 1
  exact funext (fun i => (atPlace_incl v (f i)).symm)

theorem width : (c.system.loc v w).width = c.system.gen.width := by
  funext s
  rcases s.eq_empty_or_nonempty with rfl|h
  · rw [(c.loc_law v w).width_empty, c.gen_law.width_empty]
  have e := c.agree_one v w (F := .diag s h)
    (f := fun _ : Bool => aid _) (.const 0) (fun _ => (genKit W).free_id _)
  erw [atPlace_id v (tUnit _)] at e
  erw [(c.loc_law v w).diag, c.gen_law.diag] at e
  exact mul_right_cancel₀ (Real.log_pos (by simp [Nat.card_eq_fintype_card])).ne'
    (WithBot.coe_eq_coe.mp e)

theorem dom (hf : Allowed (C := R.boundCat W) Bundle.BoundedSlopes A B F σ f)
    (hd : ∀ l, v.val.HasBound (atPlace v (f l)) 0) :
    (c.system.loc v w).val A B F σ (fun l => atPlace v (f l)) ≤
      c.system.gen.val (A.paint 0) (B.paint 0) F σ f := by
  erw [← value_home (c.loc v w), ← value_paint c.gen]
  apply le_test
  intro z hz; by_contra! he
  rw [← good_eq W] at hf
  let s := home (RayStar N) A B (fun _ => 0)
  let s' := home (RayStar N) A B id
  have hm : s'.Runs (C := v.val.L) A B (fun l => atPlace v (f l)) :=
    fun l => (hf.runs l).specialize v
  obtain ⟨u, hu, low⟩ := c.capture_loc v w hf.source hf.target hm hf.scores he (Set.finite_singleton s)
  exact low.ne' (c.law.dom hu.safe v (hu.eventually_bounded v hd) w s'.across _
    (hu.pay c.gen_issued hf.source hf.target (s := s) rfl (home_runs _ hf.runs _) hf.scores hz))

end Crew
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp
