module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Ticket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-! Repackaging configurations as seatings, and static seatings. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp

open Analysis.Langlands

open Filter
open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]
  {I P Q S L H N : Type}

section Home

variable (H)

/-- Stay at the same sites and times, but possibly recolor. -/
abbrev home {V : Type} (A B : Ports V) (φ : ℝ≥0 → ℝ≥0) :
    Seating A.pos B.pos (H × ℝ) H :=
  ⟨(A.time, B.time, Prod.snd), Prod.fst, φ⟩

theorem home_runs {A B : Ports C} {f : L → Mor A.obj B.obj}
    (hf : ∀ l, Runs A B (f l)) (φ) :
    (home H A B φ).Runs A B f := fun l => (hf l).recolor _ _

variable {H} [Finite L] (p : Price C H) (A B : Ports C) (F : Format (H × ℝ) L)
  (f : L → Mor A.obj B.obj)

theorem value_home (σ) :
    value p A B F f (home H A B id) σ = p.score.val A B F σ f := by
  change p.score.val A B (F.map id) _ _ = _
  rw [Format.map_id]

theorem value_paint (σ c) :
    value p A B F f (home H A B (fun _ => c)) σ = p.score.val (A.paint c) (B.paint c) F σ f := by
  change p.score.val _ _ (F.map id) _ _ = p.score.val (A.recolor _) (B.recolor _) _ _ _
  rw [Format.map_id, Ports.vectors_eq, Ports.vectors_eq]
  rfl

end Home

section Config

abbrev Layout (P Q S : Type) := (P → ℝ) × (Q → ℝ) × (S → Plane)

def layout : Config P Q S L →ₗ[ℝ] Layout P Q S where
  toFun := Config.layout
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def horiz : Layout P Q S →ₗ[ℝ] (S → ℝ) where
  toFun x i := (x.2.2 i).re
  map_add' _ _ := rfl
  map_smul' r x := by ext i; exact Complex.smul_re r _

def times : Layout P Q S →ₗ[ℝ] Schedule P Q S where
  toFun x := (x.1, x.2.1, fun i => (x.2.2 i).im)
  map_add' _ _ := rfl
  map_smul' r x := Prod.ext rfl (Prod.ext rfl (funext fun i => Complex.smul_im r  (x.2.2 i)))

def scores : Config P Q S L →ₗ[ℝ] (L → ℝ) where
  toFun := Config.score
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Seating at a layout, allowing a palette change. -/
abbrev seat (a : S → Apt N) (φ : ℝ≥0 → ℝ≥0) (x : Config P Q S L) : Seating P Q S (RayStar N) :=
  ⟨times x.layout, fun i => (a i).star (horiz x.layout i), φ⟩

theorem seat_runs (a : S → Apt N) {A B : Ports C} {f : L → Mor A.obj B.obj}
    {x : Config A.pos B.pos S L} (hf : x.Runs A B f) (φ) :
    (seat a φ x).Runs A B f :=
  fun l => (hf l).recolor _ _

variable [Finite L] (p : Price C (RayStar N)) (A B : Ports C) (F : Format S L)
  (a : S → Apt N) (f : L → Mor A.obj B.obj) (x : Config A.pos B.pos S L)

theorem value_seat :
    value p A B F f (seat a id x) x.score = p.score.placed A B F a f x := rfl

theorem value_seat_paint (c) :
    value p A B F f (seat a (fun _ => c) x) x.score =
      p.score.placed (A.paint c) (B.paint c) F a f x := by
  unfold Ports.paint Ports.mapColor
  rw [Ports.vectors_eq, Ports.vectors_eq]
  rfl

end Config

theorem safe_place {t : Timer I} {k : Kit C} {A B : Rack I C S} {f : Arr A.obj B.obj}
    (h : Safe t k A B f) (φ) (x : S → H) :
    Safe t k (A.place φ x) (B.place φ x) f := ⟨h.src, h.tgt, h.balance, h.temp⟩

/-! ## Bounded above and lsc -/

variable {t : Timer I} {k : Kit C} [QLinear C] [BatchAPI]
  {R : Ledger I (RayStar N)}

variable {Ω : Type} [TopologicalSpace Ω] {b : Ω → Deck I C (RayStar N)}
  {p : Ω → Price C (RayStar N)}

theorem regular (hR : R.Certified t) (hp : ∀ w, Issuance R k (b w) (p w))
    (hc : ∀ A B f, Safe t k A B f → ∀ z, Continuous (fun w => (b w).call A B f z)) :
    Price.Regular (fun w => (p w).score) k.good where
  bounded {A B L} _ {F σ f} hf := by
    obtain ⟨z, hz⟩ := hR.bounded F hf.source hf.target hf.runs
    have ha : Allowed k.good A B F 0 f := { hf with scores := .const _ }
    obtain ⟨m, hm⟩ := (Set.finite_range σ).bddAbove
    use z + m
    intro w
    have h := (hp w).score.law.erase ha some
      (Erasure.total (q := id) fun _ _ _ _ _ => id) hf.scores m
      (by rintro i _ _ ⟨⟩; simpa using hm (Set.mem_range_self i))
    rw [eraseSum_id, (hp w).score.unscored ha] at h
    rw [WithBot.coe_add]
    exact h.trans (add_le_add (hz (hp w).cert) le_rfl)
  lsc {A B L} _ {F σ f} hf := by
    have eq (u) := congrArg wExtend (value_home (p u) A B F f σ)
    rw [← funext eq]
    intro w q hq
    obtain ⟨z, hqz, hz⟩ := EReal.exists_between_coe_real hq
    have hz' : ↑z < value (p w) A B F f (home _ A B id) σ := wExtend_lt.mp hz
    have hr := home_runs (RayStar N) hf.runs id
    obtain ⟨v, hv, low⟩ := capture hR (hp w) hf.source hf.target hr hf.scores hz'
      (Set.finite_singleton (home _ A B id)) zero_lt_one
    filter_upwards [(hc _ _ _ (safe_place hv.safe _ _) _).continuousAt.eventually
      (lt_mem_nhds low)] with u hu
    apply lt_trans hqz
    apply (wExtend_lt (x := ↑z)).mpr
    exact lt_of_not_ge fun he => hu.ne' (hv.pay (hp u) hf.source hf.target rfl hr hf.scores he)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp
