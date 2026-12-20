module
public import OAI.NumberTheory.EllipticRank.Flux.Game
public import OAI.NumberTheory.EllipticRank.Flux.Yield

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Mix
variable {t : Template m.C}

/-- Histogram code (not necessarily valid). -/
abbrev File (p : Job m) := p.tests ⟶ᵢ HFin (EjN 19 + 1)
/-- One menu for each file. -/
abbrev Deck (p : Job m) := File p ⟶ᵢ Page ⟶ᵢ p.tests

/-- Approachability property of a deck (`Game.strategy`). -/
def Strategy (d : Deck p) :=
  ∀ (u : File p ⟶ᵢ p.tests ⟶ᵢ ℝˢ) (R : ℝˢ),
    (∀ c j, |u c j| ≤ R) →
    (∀ c, hsum (fun i => u c (d c i)) ≤ -(hcard p.tests * R)) →
    ∃ c : Round ⟶ᵢ File p, ∀ j, (max (hsum (fun i => u (c i) j)) 0)^2 ≤
      (EjN 10 : ℝˢ) * (hcard p.tests * R^2)

theorem strategy (p : Job m) : ∃ d : Deck p, Strategy d := by
  have ne := p.ok.exists_test
  have fi := z.G.small_hFinite p.tests
  have pos : 0 < EjN 19 := by exact_mod_cast (show (0 : ℝˢ) < EjN 19 by trop)
  unfold Strategy
  unfold Deck File Page Round
  generalize p.toRequest.tests = X at *
  standardize with ne fi pos
  obtain ⟨d,e⟩ := Game.strategy (X := X) pos
  simp only [FMeasure.eval_count, ← finsum_eq_sum_of_fintype]
  exact ⟨d,fun u R => e u R _⟩

instance (p : Job m) : HFinite (File p) := by
  have fi := z.G.small_hFinite p.tests
  unfold File
  standardize with fi
  infer_instance

/-- Few enough files for simultaneous choice (bound log-cardinality). -/
theorem few (p : Job m) : hcard (File p) ≤ tinyHorizon := by
  apply tiny_of_cloud
  -- double page size log controls
  have b : (hcard p.tests : ℝˢ) * (2 * hlog (Ej 19)) ≤ Slack 2 := by trop
  have fi := z.G.small_hFinite p.tests
  have bp := Ej_two_le 19
  unfold Ej at b bp
  unfold File Cloud
  generalize EjN 19 = N at *
  standardize with fi b bp
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow]
  push_cast at *
  have e : ((N:ℝ)+1) ≤ (N:ℝ)^2 := by nlinarith only [bp]
  calc
    _ ≤ ((N:ℝ)^2) ^ _ := pow_le_pow_left₀ (by positivity) e _
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
        Real.log_pow,Real.log_pow,Real.log_exp]
      simpa using b

instance (p : Job m) : Testable (File p) := testable_of_tiny inferInstance (few p)

/-- Legal slip table for a deck: use Browsable choice against `loss`. -/
theorem sessions (g : ∀ d : Menu p, d.Delivery t) (d : Deck p) :
    ∃ x : File p → p.Slip t Pad, Legal x ∧ ∀ c, Fair (d c) (x c) := by
  obtain ⟨x,l,h⟩ := Browsable.choose (Slip.browsable (p:=p) (t:=t) (I:=Pad))
    inferInstance (few p) (fun c => loss (d c)) (fun c => yields (d c) (g (d c)))
    (ε:=1/tier z 9) (by xrtrop)
  exact ⟨x,l,fun c => fair (d c) _ (by legal) (h c)⟩

/-- Approachability applied on representative pay table; cumulative pay
  per test low compared to width guaranteed across the rounds. -/
theorem rounds {d : Deck p} (h : Strategy d) {x : File p → p.Slip t Pad}
    (l : Legal x) (g : ∀ c, Fair (d c) (x c)) :
    ∃ c : Round ⟶ᵢ File p, ∀ j, Scale.sum (fun i => (x (c i)).pay j) ≤
      tier z 10 / tier z 9 := by
  obtain ⟨u,lu,a⟩ := Legal.approxRes2 (f := fun c j => (x c).pay j) (by legal) (by legal)
  obtain ⟨u,rfl⟩ := lu.internal
  have k c j : |u c j| ≤ Ej 8 := by xrtrop only [a c j,(g c).small j]
  have v c : hsum (fun i => u c (d c i)) ≤ -(hcard p.tests * Ej 8) := by
    have e : hsum (fun i => u c (d c i)) =ₐ[z.G.v] (sales (d c) (x c)).val :=
      Scale.sum_approx (by legal) (fun i => a c (d c i))
    xrtrop only [e,(g c).cash]
  obtain ⟨c,e⟩ := h u _ k v
  refine ⟨c,fun j => ?_⟩
  have b : hsum (fun i => u (c i) j) =ₐ[z.G.v]
      (Scale.sum (fun i => (x (c i)).pay j)).val :=
    Scale.sum_approx (by legal) (fun i => a (c i) j)
  xrtrop only [b,e j]
