module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Policy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Sector

/-!
# Skeleton and policy for a scene family's root sales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

variable {I : Type*}

/-- Choose a common skeleton among possibly sample-varying sales.
E.g., just omit the demands (when sales have common oscillator and
record data). -/
structure Spine (S : I → Sale o s p N L) where
  page : Page s p N L
  good : page.Good
  sub (i : I) : page.Sub (S i).page
  osc (i : I) : page.osc = (S i).page.osc
  recs (i : I) : page.recs = (S i).page.recs

namespace Spine

def chop (S : I → Sale o s p N L) (i : I)
    (ho : ∀ j, (S i).page.osc = (S j).page.osc)
    (hr : ∀ j, (S i).page.recs = (S j).page.recs) :
    Spine S where
  page := { (S i).page with wants := [] }
  good := ⟨(S i).good.valid, by simp⟩
  sub j := ⟨by rw [← ho j], by rw [← hr j], List.nil_prefix⟩
  osc := ho
  recs := hr

def uniform (S : Sale o s p N L) : Spine (fun _ : I => S) :=
  ⟨S.page, S.good, fun _ => .refl, fun _ => rfl, fun _ => rfl⟩

open Narrow

abbrev pins {S : I → Sale o s p N L} (P : Spine S) : Set Var :=
  P.page.osc.dom

lemma pins_eq {S : I → Sale o s p N L} (P : Spine S) (i : I) : P.pins = (S i).pins := by
  simp only [pins, Sale.pins, P.osc i]

/-- Merging a page with root does not change which records are literally held. -/
lemma merged_agree {S : I → Sale o s p N L} (P : Spine S) (i : I)
    {Q : Page s p N L} (h : P.page.Sub Q) :
    Agree ((S i).page.append Q).recs = Agree Q.recs := by
  change Agree ((S i).page.recs ++ Q.recs) = _
  have e (r : Icon N L) : r ∈ (S i).page.recs ++ Q.recs ↔ r ∈ Q.recs := by
    rw [← P.recs, List.mem_append]
    exact or_iff_right_of_imp (fun hr => h.recs.subset hr)
  funext x l k
  simp only [Agree, e]

variable {c : LocalScene p N} {S : I → Sale o c.s p N L} (P : Spine S)

theorem tests (i : I) {d : Desk c L} :
    d.Tests ((S i).literal c) P.pins (P.page.kit c.frame) ↔
      d.Tests ((S i).literal c) (S i).pins ((S i).kit c.frame) := by
  rw [P.pins_eq i]
  exact Sector.through ((P.sub i).kit _)

theorem fund [Finite L] (i : I) {x : Probe c.D.data L} {b : ℝ} :
    Fund ((S i).literal c) P.pins (P.page.kit c.frame) x b ↔
      Absorbs c (S i) x b := by
  simp only [absorbs_iff_fund, Fund, P.tests]

end Spine

open Narrow

variable {f : Frame s} (c : FixedScene f p N)
variable (σ : I → FixedScene f p N) (S : I → Sale o s p N L)

local notation "cl" => c.toLocalScene

/-- Literal policy: at a scene test with the root sale from
*each* sample giving that scene. -/
def tributary : Policy cl L where
  allows g bg H T := ∃ i, σ i = c ∧ ((S i).literal cl).allows g bg H T
  closed := by
    rintro _ _ _ _ _ _ _ hg hl hs hj he ⟨i, hi, ha⟩
    exact ⟨i, hi, ((S i).literal cl).closed hg hl hs hj he ha⟩

theorem tests_tributary {d : Desk cl L} {B K} :
    d.Tests (tributary c σ S) B K ↔
      ∃ i, σ i = c ∧ d.Tests ((S i).literal cl) B K := by
  constructor
  · intro h
    obtain ⟨i, hi, ha⟩ := h.allows
    exact ⟨i, hi, { h with allows := ha }⟩
  · rintro ⟨i, hi, h⟩
    exact { h with allows := ⟨i, hi, h.allows⟩ }

theorem fund_tributary [Finite L] {B K} {x : Probe c.D.data L} {b : ℝ} :
    Fund (tributary c σ S) B K x b ↔
      ∀ i, σ i = c → Fund ((S i).literal cl) B K x b := by
  simp only [Fund, tests_tributary]
  constructor
  · exact fun h i hi d hd => h d ⟨i, hi, hd⟩
  · rintro h d ⟨i, hi, hd⟩
    exact h i hi d hd

theorem band_tributary {B K J} {a b : ℝ} (hc : c ∈ Set.range σ) :
    Band (tributary c σ S) B K J a b ↔
      ∀ i, σ i = c → Band ((S i).literal cl) B K J a b := by
  constructor
  · intro h i hi
    refine { h with bounds := ?_ }
    intro d hd
    exact h.bounds ((tests_tributary ..).mpr ⟨i, hi, hd⟩)
  · intro h
    obtain ⟨i, hi⟩ := hc
    refine { h i hi with bounds := ?_ }
    intro d hd
    obtain ⟨j, hj, hd⟩ := (tests_tributary ..).mp hd
    exact (h j hj).bounds hd

theorem funds_all_iff [Finite L] {S : I → Sale o s p N L} (P : Spine S)
    (x : (d : Set.range σ) → Probe d.val.D.data L) (b : ℝ) :
    (∀ d : Set.range σ,
      Fund (tributary d.val σ S) P.pins (P.page.kit f) (x d) b) ↔
      ∀ i, Absorbs (σ i).toLocalScene (S i) (x ⟨σ i, i, rfl⟩) b := by
  simp only [fund_tributary]
  constructor
  · intro h i
    exact P.fund _ |>.mp (h ⟨σ i, i, rfl⟩ i rfl)
  · rintro h ⟨_, _⟩ i rfl
    exact P.fund _ |>.mpr (h i)

theorem bands_all_iff {B : Set Var} {K J : Kit s p N L} {a b : ℝ} :
    (∀ c' ∈ Set.range σ, Band (tributary c' σ S) B K J a b) ↔
      ∀ i, Band ((S i).literal (σ i).toLocalScene) B K J a b := by
  constructor
  · intro h i
    have hi : σ i ∈ Set.range σ := ⟨i, rfl⟩
    exact (band_tributary _ _ _ hi).mp (h _ hi) i rfl
  · intro h c' hc
    refine (band_tributary _ _ _ hc).mpr ?_
    rintro i rfl
    exact h i

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
