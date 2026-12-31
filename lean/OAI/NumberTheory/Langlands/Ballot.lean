module

public import OAI.NumberTheory.Langlands.Base.VoteAPI.Vote
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintPlace

/-! Wedge of actual places on any clopen of evaluations, when unit
lattices can be freely specified. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
open MeasureTheory Set Filter
open scoped Ac

variable {R : Arith} {v : Place R}

/-- Unit lattices classified by continuous functions. -/
structure Ballot (v : Place R) : Prop where
  le {x y : v.Lat R.unit} : (∀ e : v.Eval, e.value x ≤ e.value y) → x ≤ y
  lift {f : v.Eval → ℝ} : Continuous f → ∃ x : v.Lat R.unit, ∀ e, e.value x = f e

  ae_lift {f : v.Eval → ℝ} : AEMeasurable f v.law →
    (∃ C, ∀ᵐ e ∂v.law, |f e| ≤ C) →
    ∃ x : v.Lat R.unit, ∀ᵐ e ∂v.law, e.value x = f e
  sup (x y : v.Lat R.unit) (e : v.Eval) : e.value (x ⊔ y) = max (e.value x) (e.value y)
  inf (x y : v.Lat R.unit) (e : v.Eval) : e.value (x ⊓ y) = min (e.value x) (e.value y)

theorem value_plus (x y : v.Lat R.unit) :
    ∃ z : v.Lat R.unit,
      z.form = (x.form.tensor y.form).reframe (tLUnit _) ∧
      ∀ e : v.Eval, e.value z = e.value x + e.value y := by
  have p : ((R.unit.tensor R.unit).form).reframe (tLUnit _) = R.unit.form := by
    rw [← Bundle.tensor_form, Form.reframe_tLUnit]
  have h : v.Near R.unit.form (((R.unit.tensor R.unit).form).reframe (tLUnit _)) := by
    rw [p]; exact Near.refl ..
  have c : Lat.changeBase _ h (0 : v.Lat (R.unit.tensor R.unit)) = (0 : v.Lat R.unit) :=
    Lat.ext p
  refine ⟨Lat.changeBase _ h (x.tensor y),rfl,fun e => ?_⟩
  have a := e.isState.value_changeBase _ h (x.tensor y)
  rw [c,stateValue_zero,zero_add,e.isState.value_tensor,
    show R.unit.rank = 1 from R.rank_unit,mul_one,one_mul,add_comm] at a
  exact a

structure Bloc (s : Set v.Eval) (w : Place R) : Prop where
  under : w.Under v
  weight : w.weight = v.weight * v.law.real s
  form (a : ℝ) : ∃ x : v.Lat R.unit, w.path a = x.form ∧
    ∀ e, e.value x = s.indicator (fun _ => a) e

theorem Ballot.bloc (b : v.Ballot) {s : Set v.Eval} (h : IsClopen s) (p : 0 < v.law.real s) :
    ∃ w : Place R, Bloc s w := by
  classical
  choose x g using fun a : ℝ => b.lift (f := s.indicator (fun _ => a))
    (continuous_const.indicator (by simp [h.frontier_eq]))
  have n : x 0 = 0 := by
    apply le_antisymm <;> apply b.le <;> intro e <;> simp [g,indicator]
  let w : Place R :=
    { path := fun a => (x a).form
      weight := _
      weight_pos := mul_pos v.weight_pos p
      path_zero := by rw [n]; rfl
      path_mono := fun a d i => Lat.form_le_form.mpr (b.le (fun e => by
        rw [g,g]; simp only [indicator]; split; exact i; exact le_rfl))
      path_add := fun a d => by
        obtain ⟨z,f,k⟩ := value_plus (x a) (x d)
        refine Eq.trans ?_ f
        apply congrArg
        apply le_antisymm <;> apply b.le <;> intro e <;>
          rw [k,g,g,g] <;> simp only [indicator] <;> split <;> simp
      path_deg := fun a => by
        have u := integral_value (x a)
        rw [Lat.rank_eq,show R.unit.deg = 0 from R.deg_unit,sub_zero,
          eq_div_iff v.weight_pos.ne',funext (g a),integral_indicator h.isClosed.measurableSet,
          setIntegral_const, smul_eq_mul] at u
        rw [← u]; ring }
  refine ⟨w,?_,rfl,fun a => ⟨_,rfl,g a⟩⟩
  intro a t
  have k : x a ≤ v.scalarLat R.unit a := b.le (fun e => by
    rw [g,e.value_scalar,show R.unit.rank = 1 from R.rank_unit,one_mul]
    simp only [indicator]; split; exact le_rfl; exact t)
  have kk := Lat.form_le_form.mpr k
  rw [form_scalarLat,Form.shift] at kk
  change _ ≤ v.path a + 0 at kk
  rwa [add_zero] at kk

theorem Bloc.picks {s : Set v.Eval} {w} (h : Bloc s w) (e : v.Eval) :
    e.Picks w ↔ e ∈ s := by
  obtain ⟨x,f,g⟩ := h.form 1
  have edge := Form.Edge.of_short (w.lineBundle 0) (w.lineBundle 1) (.refl _)
    (w.windowProj_short zero_le_one) (w.map_step zero_le_one)
  rw [Form.reframe_refl,form_lineBundle,form_lineBundle,w.path_zero,f] at edge
  have k := e.value_sub (show Lat.Edge 0 x _ from edge)
  rw [Eval.Picks,← k,e.value_zero,sub_zero,g]
  by_cases m : e ∈ s <;> simp [m]

theorem Ballot.apart (b : v.Ballot) {s t : Set v.Eval} {w w'}
    (h : Bloc s w) (k : Bloc t w') (d : Disjoint s t) :
    w.Coprime w' := by
  classical
  rw [Tint.coprime_iff]
  intro a c ha hc
  obtain ⟨x,f,g⟩ := h.form a
  obtain ⟨y,u,z⟩ := k.form c
  have n : x ⊔ y = 0 := by
    refine le_antisymm (sup_le (b.le ?_) (b.le ?_)) (b.le ?_)
    · intro e; rw [g,e.value_zero]; unfold indicator; split; exact ha; exact le_rfl
    · intro e; rw [z,e.value_zero]; unfold indicator; split; exact hc; exact le_rfl
    intro e
    rw [e.value_zero]
    by_cases i : e ∈ s
    · exact le_trans (by simp [z,Set.disjoint_left.mp d i]) (e.value_mono le_sup_right)
    exact le_trans (by simp [g,i]) (e.value_mono le_sup_left)
  rw [f,u]
  have l := Lat.isLUB_form x y
  rw [n] at l
  exact l

theorem vote_of_ballot
    (b : ∀ B : Base, B.Valid → ∀ v : B.R.Place, v.Ballot) : Base.VoteAPI := by
  constructor
  intro B vb v _ _ _ _ _ s c p
  have h := b B vb v
  let S := fun i => {e | s e = i}
  have k (i) : IsClopen (S i) :=
    (show IsClopen {i} from ⟨isClosed_discrete _,isOpen_discrete _⟩).preimage c
  have d : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun _ _ n => Set.disjoint_left.mpr (fun e (x : s e = _) y => n (x.symm.trans y))
  choose w g using fun i => h.bloc (k i) (p i)
  refine ⟨w, ⟨inferInstance, fun i => (g i).under, fun _ _ n => h.apart (g _) (g _) (d n), ?_⟩,
    fun i => (g i).picks⟩
  intro _
  simp only [(g _).weight, ← Finset.mul_sum]
  rw [← measureReal_biUnion_finset (fun _ _ _ _ n => d n)
    (fun i _ => (k i).isClosed.measurableSet)]
  have e : (⋃ i, S i) = Set.univ := by ext; simp [S]
  simp [e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

class BallotAPI : Prop where
  ballot {B : Base} [B.Valid] (v : B.R.Place) : v.Ballot

theorem BallotAPI.vote [BallotAPI] : VoteAPI :=
  Arith.Place.vote_of_ballot (fun _ _ => ballot)

end OAI.NumberTheory.Langlands.Base
