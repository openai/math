module

public import OAI.NumberTheory.BSD.C02.Compare.Signal
public import OAI.NumberTheory.BSD.C02.LA.Repeat
public import OAI.NumberTheory.BSD.C02.Shear.FmtPrice
import OAI.NumberTheory.BSD.C02.Spray.Weather
import OAI.NumberTheory.BSD.C02.Mark.Motion

/-!
# Prices on wisps

Diagonal prices; local coefficient changes uniformly in other inputs.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal.Wisp
open HeckeWeil.T
open scoped Classical SprayWeather

variable {K : Type} [Field K] {d : Tariff K} (P : Price Arena2 d)

def cost (x : Wisp K) : WithBot ℝ :=
  x.repr.fmt.cost P x.repr.val

@[expose] def real (x : Wisp K) : ℝ :=
  (x.cost P).unbotD 0

class Dry (d : Tariff K) : Prop where
  hna : ¬ d.arch

section
variable [Dry d]

theorem dry (d : Tariff K) [Dry d] : ¬ d.arch := Dry.hna

scoped instance : d.Full := d.full_of_nonarch (dry d)

theorem cost_mk (x : Silk Arena2 K) :
    (mk x).cost P = x.fmt.cost P x.val := by
  obtain ⟨e,h,g,v⟩ := mk_eq_iff.mp (mk_repr (mk x))
  exact Format.Match.cost_eq P ⟨_, id, e, h, fun i _ => ⟨i,rfl⟩, fun i _ => e.surjective i, g, v⟩

theorem real_mk (x : Silk Arena2 K) :
    (mk x).real P = P.scoreReal x.fmt.view x.fmt.score x.val := by
  rw [real, cost_mk]; rfl

theorem live_iff (x : Wisp K) : x.Live ↔ x.cost P ≠ ⊥ := by
  cases x
  rw [live_mk, cost_mk, Ne, Ne, Format.cost_bot]

theorem Live.coe {x : Wisp K} (hx : x.Live) : (x.real P : WithBot ℝ) = x.cost P := by
  cases x
  rename_i x
  rw [real_mk, cost_mk]
  exact P.scoreReal_mk x.fmt.sep _ ((live_mk _).mp hx)

omit [Dry d] in
theorem real_eq {x : Wisp K} {r : ℝ} (hx : x.cost P = ↑r) : x.real P = r := by
  rw [real, hx]; rfl

theorem live_of_cost {x : Wisp K} {r : ℝ} (hx : x.cost P = ↑r) : x.Live := by
  rw [live_iff P, hx]; exact WithBot.coe_ne_bot

theorem cost_one : (1 : Wisp K).cost P = 0 := by
  rw [one_mk, cost_mk]; exact Format.cost_unit P

theorem cost_mul (x y : Wisp K) : (x * y).cost P = x.cost P + y.cost P := by
  cases x; cases y
  rw [mul_mk, cost_mk, cost_mk, cost_mk]
  rename_i x y
  exact Format.cost_mul P x.fmt y.fmt _ _

theorem cost_prod {ι : Type*} (s : Finset ι) (x : ι → Wisp K) :
    (∏ i ∈ s, x i).cost P = ∑ i ∈ s, (x i).cost P := by
  induction s using Finset.induction_on <;> simp [*, cost_one, cost_mul]

theorem cost_bonus (x : Wisp K) (c : ℝ) :
    (x.bonus c).cost P = x.cost P + ↑c := by
  cases x
  rw [bonus_mk, cost_mk, cost_mk]
  rename_i x
  exact Format.cost_shift P x.fmt c _

/-! ## Copies -/

variable (A : Slot) (s t : Arena2)

/-- Two-leg wire with score on the first leg. -/
@[expose] def wire (K : Type) [Field K] (A : Slot) (s t : Arena2) (w : A → ℝ) : Wisp K :=
  mk ((Silk.atom s w id).join (.atom t 0 id) fun i j => if i = j then 1 else 0)

theorem cost_wire (w : A → ℝ) :
    (wire K A s t w).cost P = ExtendedRiemannHypothesis.soft (dist s t) (fun i => ↑(w i)) := by
  rw [wire, cost_mk]
  have h : ({s,t} : Finset _).Nonempty := by simp
  trans (Format.shared _ h A w).cost P (fun _ => 1)
  · refine Format.Match.cost_eq P
      ⟨A, fun i => (i,i), id, fun a i j => ?_, ?_, fun i _ => ⟨i,rfl⟩,
        fun i => add_zero _, fun i => ite_eq_left rfl⟩
    · change ((a = s → i = j) ∧ (a = t → i = j)) ↔
        (a ∈ ({s,t} : Finset _) → i = j)
      simp [or_imp]
    · rintro ⟨i,j⟩ (hne : (if i = j then (1:K) else 0) ≠ 0)
      by_cases e : i = j
      · subst j; exact ⟨i,rfl⟩
      · exact False.elim (hne (ite_eq_right e))
  · rw [Format.cost_shared P (dry d), width_pair]; simp

theorem cost_cap_record :
    (record K s A).cap.cost P = ↑(‖s‖ * Real.log (Fintype.card A)) := by
  have he : (record K s A).cap = wire K A s 0 0 := by
    rw [cap, record, record, atom, atom, mul_mk, trace, map_mk, wire]
    refine mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl) (fun ⟨i,j⟩ => ?_)
    change (∑ᶠ a, (if i = a then (1:K) else 0) * (if j = a then 1 else 0)) =
      (if i = j then 1 else 0)
    simp [finsum_eq_sum_of_fintype]
  rw [he, cost_wire]
  simp [ExtendedRiemannHypothesis.soft_const]

theorem cost_cap_records :
    (record K s A * record K t A).cap.cost P =
      ↑(width {s,t,(0:Arena2)} * Real.log (Fintype.card A)) := by
  rw [cap, trace]
  simp only [record, atom, mul_mk, map_mk, cost_mk]
  have ev (i j k : A) :
      (∑ᶠ a, (if i = a then (1:K) else 0) * (if j = a then 1 else 0) *
        (if k = a then 1 else 0)) = if i = k ∧ j = k then 1 else 0 := by
    by_cases e : i = k <;> simp [finsum_eq_sum_of_fintype, e]
  rw [← Format.cost_shared_ones P (dry d) (by simp)]
  refine Format.Match.cost_eq P
    ⟨A, fun i => ((i,i),i), id, fun a i j => ?_, ?_, fun i _ => ⟨i,rfl⟩, ?_,
      fun i => (ev i i i).trans (ite_eq_left ⟨rfl,rfl⟩)⟩
  · change (((a = s → i = j) ∧ (a = t → i = j)) ∧ (a = 0 → i = j)) ↔
      (a ∈ ({s,t,(0:Arena2)} : Finset _) → i = j)
    simp [or_imp, and_assoc]
  · rintro ⟨⟨i,j⟩,k⟩ hne
    by_cases e : i = k ∧ j = k
    · obtain ⟨rfl,rfl⟩ := e; exact ⟨_,rfl⟩
    · exact False.elim (hne ((ev i j k).trans (ite_eq_right e)))
  · intro; change (0:ℝ) + 0 + 0 = 0; simp

end

/-! ## Contextual comparison -/

variable {α β : Type}

/-- Cost at most, plus allowance `b`, in any product-then-trace context. -/
@[expose] def Cheap (b : ℝ) (x y : Signal K α) : Prop :=
  ∀ z, (x * z).trace.cost P ≤ (y * z).trace.cost P + ↑b

structure Near (b : ℝ) (x y : Signal K α) : Prop where
  le : Cheap P b x y
  ge : Cheap P b y x

variable {P} {x y : Signal K α} {b c : ℝ}

theorem Cheap.mul_right (h : Cheap P b x y) (u) :
    Cheap P b (x * u) (y * u) := by
  intro z
  rw [mul_assoc, mul_assoc]
  exact h _

theorem Cheap.mul_left (h : Cheap P b x y) (u) :
    Cheap P b (u * x) (u * y) := by
  rw [mul_comm u, mul_comm u]; exact h.mul_right _

theorem Cheap.mul (h : Cheap P b x y) {u v} (h' : Cheap P c u v) :
    Cheap P (b+c) (x * u) (y * v) := by
  intro z
  rw [add_comm b, WithBot.coe_add, ← add_assoc]
  exact (h.mul_right u z).trans (add_le_add (h'.mul_left y z) le_rfl)

theorem Cheap.pull [Finite α] [Finite β] (h : Cheap P b x y) (f : β → α) :
    Cheap P b (x.pull f) (y.pull f) := by
  intro z
  simpa only [mul_comm _ z, trace_projection, mul_comm (z.push f)] using h (z.push f)

theorem Cheap.push [Finite α] [Finite β] (h : Cheap P b x y) (f : α → β) :
    Cheap P b (x.push f) (y.push f) := by
  intro z
  simpa only [trace_projection] using h (z.pull f)

namespace Near

theorem refl (x : Signal K α) : Near P 0 x x := by
  constructor <;> simp [Cheap]

theorem mul (h : Near P b x y) {u v} (h' : Near P c u v) :
    Near P (b+c) (x * u) (y * v) := ⟨h.le.mul h'.le, h.ge.mul h'.ge⟩

theorem mul_right (h : Near P b x y) (u) : Near P b (x * u) (y * u) :=
  ⟨h.le.mul_right _, h.ge.mul_right _⟩

theorem mul_left (h : Near P b x y) (u) : Near P b (u * x) (u * y) :=
  ⟨h.le.mul_left _, h.ge.mul_left _⟩

theorem prod {ι : Type*} {s : Finset ι} {x y : ι → Signal K α} {b : ι → ℝ}
    (h : ∀ i, Near P (b i) (x i) (y i)) :
    Near P (∑ i ∈ s, b i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simp [refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

theorem pull [Finite α] [Finite β] (h : Near P b x y) (f : β → α) :
    Near P b (x.pull f) (y.pull f) :=
  ⟨h.le.pull _, h.ge.pull _⟩

theorem push [Finite α] [Finite β] (h : Near P b x y) (f : α → β) :
    Near P b (x.push f) (y.push f) :=
  ⟨h.le.push _, h.ge.push _⟩

theorem close [Finite α] [Finite β] {x y : Signal K (α × β)}
    (h : Near P b x y) : Near P b x.close y.close := by
  rw [close_eq, close_eq]; exact h.push _

theorem trace_eq (h : Near P 0 x y) : x.trace.cost P = y.trace.cost P :=
  le_antisymm (by simpa using h.le 1) (by simpa using h.ge 1)

theorem bound [Dry d] (h : Near P b x y) {v : ℝ} (hval : y.trace.cost P = ↑v) :
    x.trace.Live ∧ |x.trace.real P - v| ≤ b := by
  have hi := h.le 1
  have lo := h.ge 1
  rw [mul_one, mul_one, hval] at hi lo
  have live : x.trace.Live := (live_iff P _).mpr (by intro he; simp [he] at lo)
  rw [←live.coe P, ← WithBot.coe_add, WithBot.coe_le_coe] at hi lo
  exact ⟨live, abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hi, sub_le_iff_le_add'.mpr lo⟩⟩

end Near

theorem cheap_atom (P : Price Arena2 d) [Dry d] [Finite α]
    (s : Arena2) {A B : Slot} (u : A → ℝ) (v : B → ℝ)
    {f : A → α → K} {g : B → α → K} (M : Matrix B A K)
    (hm : Ticket d.scalar u v M b)
    (hg : ∀ j a, g j a = ∑ i, M j i * f i a) :
    Cheap P b (atom s B v g) (atom s A u f) := by
  intro z; cases z using Wisp.induction
  rename_i z
  simp only [atom, trace, mul_mk, map_mk, cost_mk]
  refine Format.cost_op (H := z.fmt) (F := .atom s A u) (G := .atom s B v)
    P (Format.isBox_atom _ _ _) (Format.isBox_atom _ _ _) (dry d)
    (Format.isLocal_atom _ _ _ _ _ M) hm (fun j k => ?_)
  let := Fintype.ofFinite α
  change (∑ᶠ a, g j a * z.val k a) = ∑ i : A, M j i * ∑ᶠ a, f i a * z.val k a
  simp only [finsum_eq_sum_of_fintype, hg, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end OAI.NumberTheory.BSD.C02.Rehearsal.Wisp
