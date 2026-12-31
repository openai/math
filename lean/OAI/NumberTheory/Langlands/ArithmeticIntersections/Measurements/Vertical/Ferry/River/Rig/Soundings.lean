module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Spine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.River
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Focus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Carries.Proper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.River.Distances

/-!
# A narrow family from literal sales at a river
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

open Filter Narrow

namespace River

variable {Ω : Type} {I : Type*} {f : Frame s} (R : River Ω I f p N)
variable {Ls : Ω → Type} (S : (ω : Ω) → I → Sale o s p N (Ls ω))

structure Rig where
  rank : Ω → ℕ
  tail : Tendsto rank R.U atTop
  spine : ∀ ω, Spine (S ω)

namespace Rig

variable {R S}
variable [Nonempty I] [∀ ω, Finite (Ls ω)] [Finite L]
variable (D : R.Rig S) (κ : Casting Ls L)

def fleet : Family p N κ where
  U := R.U
  rank := D.rank
  tail := D.tail
  s _ := s
  frame _ := f
  group _ := Set.range R.scene
  nonempty _ := Set.range_nonempty _
  policy ω d := tributary d.val R.scene (S ω)
  pins ω := (D.spine ω).pins

def root : (D.fleet κ).World where
  k ω := (D.spine ω).page.kit f
  good := Eventually.of_forall fun ω => (D.spine ω).good.kit _
  safe := Eventually.of_forall fun _ => .rfl

def member (ω : Ω) (i : I) : (D.fleet κ).group ω :=
  ⟨R.scene i, i, rfl⟩

def rows (y : (D.fleet κ).Cargo) : R.Grid Ls :=
  fun ω i => y ω (D.member κ ω i)

/-- Passive purchase in narrow pricing at this root. -/
theorem allows_iff (y : (D.fleet κ).Cargo) :
    (D.root κ).Allows y ↔ R.Free S (D.rows κ y) := by
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  exact eventually_congr (Eventually.of_forall fun ω =>
    funds_all_iff R.scene (D.spine ω) (fun d => (y ω d).val) b)

/-- Reading band prices sample-by-sample (used even beyond root). -/
theorem bands (ω : Ω) {K J : Kit s p N (Ls ω)} {a b : ℝ} :
    (∀ d, Band ((D.fleet κ).policy ω d) ((D.fleet κ).pins ω) K J a b) ↔
      ∀ i, Band ((S ω i).literal (R.c i)) (S ω i).pins K J a b := by
  refine Subtype.forall.trans ?_
  refine (bands_all_iff R.scene _).trans (forall_congr' fun i => ?_)
  rw [← (D.spine ω).pins_eq i]
  rfl

variable [Process] [Helpers] {x : R.Grid Ls}

/-- Criterion even if the state being addressed varies with sample,
not determined by the scene. -/
theorem allows_iff_gap (h : R.Addresses S x) (y : (D.fleet κ).Cargo) :
    (D.root κ).Allows y ↔ R.Gap x (D.rows κ y) :=
  (D.allows_iff κ y).trans h.free_iff

theorem pointed (h : R.Addresses S x) {l : L}
    (hl : ∀ᶠ ω in R.U, l ∈ Set.range (κ ω)) :
    (D.root κ).Pointed l := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply ((h 1 one_pos).and hl).mono
  rintro ω ⟨hω, a, ha⟩
  obtain ⟨d, hd, hg, r, hr⟩ := (hω i).finite_test a
  refine ⟨D.member κ ω i, d, ?_, ?_, ?_, ?_⟩
  · exact (tests_tributary (R.scene i) ..).mpr
      ⟨i, rfl, ((D.spine ω).tests (c := R.c i) i).mpr hd⟩
  · exact hr.symm ▸ EReal.coe_ne_bot _
  · exact hr.symm ▸ EReal.coe_ne_top _
  · exact fun k => (congrArg _ (hg k)).trans ha

end Rig

end River

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
