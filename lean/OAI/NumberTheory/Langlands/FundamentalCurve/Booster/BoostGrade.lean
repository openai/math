module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointBoost
import Mathlib.Tactic.Linarith

/-!
# Grade responses

We axiomatize the support property required for test amplification through
grades (Paper 2, fc:orb:amplification). A grade has an additional response `c`
which goes high if point responses are high on its support; and the requirement
of making it go low can be included in separations as long as we would like low
point response throughout its support. We give a construction principle based on
thin refinement.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Booster

open Set

variable {T X : Type} [TopologicalSpace X] {r : T → X → ℝ}
variable (b : Booster r)

/-- A supported response. -/
structure Supported (c : T → ℝ) (B : Set X) : Prop where
  high (t : T) (l : ℝ) : (∀ x ∈ B, l ≤ r t x) → l ≤ c t
  low (A : Set X) (δ : ℝ) (hd : 0 < δ) (t : T)
      (hi : ∀ x ∈ A, 1/2 ≤ r t x) (lo : ∀ x ∈ B, r t x ≤ δ/4) :
    Boost r A (fun s => c s ≤ δ)
  left (s t : T) : c (b.meet s t) ≤ c s
  right (s t : T) : c (b.meet s t) ≤ c t

/-- Cost properties required of a positive grade or a leaf in a refinement. -/
structure GoodCost (c : T → ℝ) : Prop where
  nonneg (s) : 0 ≤ c s
  polar (s) : c (b.meet s s) + c (b.join s s) ≤ c s + c s
  left (s t : T) : c (b.meet s t) ≤ c s
  right (s t : T) : c (b.meet s t) ≤ c t

/-- Positive-branch split: combine the costs `d`, `e` by an extension (either order). -/
structure Merge (c d e : T → ℝ) : Prop where
  lower (s) : min (d s) (e s) ≤ c s
  upper (s t) : c (b.meet s t) ≤ max (d s) (e t)

/-- Each individual test admits a finite binary refinement on which all leaf responses
are close to point responses. -/
def Refines (c : T → ℝ) (B : Set X) : Prop :=
  ∀ (t : T) (ε : ℝ) (_ : 0 < ε) (P : (T → ℝ) → Prop),
    (∀ d, b.GoodCost d → (∃ x ∈ B, |d t - r t x| ≤ ε) → P d) →
    (∀ c d e, b.Merge c d e → P d → P e → P c) → P c

variable {b} {B B' : Set X} {c d e : T → ℝ}

theorem Supported.mono (h : b.Supported c B) (sub : B ⊆ B') : b.Supported c B' where
  high t l g := h.high t l (fun x hx => g x (sub hx))
  low A δ hd t hi lo := h.low A δ hd t hi (fun x hx => lo x (sub hx))
  left := h.left
  right := h.right

/-- Criterion for supported response using finite refinements. -/
theorem Refines.supported (h : b.Refines c B) (hc : b.GoodCost c) :
    b.Supported c B := by
  refine ⟨?_,?_,hc.left,hc.right⟩
  · intro t l hi
    refine le_of_forall_pos_le_add fun ε he => ?_
    rw [← sub_le_iff_le_add]
    refine h t ε he (fun d => l - ε ≤ d t) ?_ ?_
    · rintro d - ⟨x,hx,g⟩
      linarith only [hi x hx, (abs_le.mp g).1]
    · intro f d e m hd he
      exact (le_min hd he).trans (m.lower t)
  · intro A δ hd t hi lo
    refine h t (δ/8) (by linarith) (fun d => Boost r A (fun s => d s ≤ δ)) ?_ ?_
    · rintro d g ⟨x,hx,u⟩
      refine b.polar_cost d g.nonneg g.polar hd.le (p := 1/2)
        ⟨by norm_num, by norm_num⟩ t hi ?_
      linarith only [hd,lo x hx,(abs_le.mp u).2]
    · intro f d e m u v
      refine b.combine u v (fun s t hs ht => ?_)
      exact (m.upper s t).trans (max_le hs ht)

/-- Point responses are supported on the singleton. -/
theorem supported_point (b : Booster r) (x : X) :
    b.Supported (fun t => r t x) {x} := by
  have g : b.GoodCost (fun t => r t x) := by
    refine ⟨fun _ => b.nonneg .., ?_, ?_, ?_⟩
    · intro s; rw [b.mul,b.union]; linarith
    · intro s t; rw [b.mul]; exact mul_le_of_le_one_right (b.nonneg ..) (b.le_one ..)
    · intro s t; rw [b.mul]; exact mul_le_of_le_one_left (b.nonneg ..) (b.le_one ..)
  refine Refines.supported ?_ g
  intro t ε he P leaf _
  exact leaf _ g ⟨x, rfl, by simpa using he.le⟩

/-- Merging supported responses. -/
theorem Merge.supported (m : b.Merge c d e) (hc : b.GoodCost c)
    (h : b.Supported d B) (h' : b.Supported e B) :
    b.Supported c B := by
  refine ⟨?_,?_,hc.left,hc.right⟩
  · intro t l hi
    exact (le_min (h.high t l hi) (h'.high t l hi)).trans (m.lower t)
  · intro A δ hd t hi lo
    refine b.combine (h.low A δ hd t hi lo) (h'.low A δ hd t hi lo)
      (fun s t hs ht => ?_)
    exact (m.upper s t).trans (max_le hs ht)

/-- Simultaneously separate compact sets by point responses and make finitely many
responses supported on the low set go low. -/
theorem separate_grades (b : Booster r) {A B : Set X} (ha : IsCompact A) (hb : IsCompact B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∃ t, r t y < r t x)
    {C : Set (T → ℝ)} (hfin : C.Finite) (hc : ∀ c ∈ C, b.Supported c B)
    {δ : ℝ} (hd : 0 < δ) :
    Boost r A (fun t => (∀ x ∈ B, r t x ≤ δ) ∧ ∀ c ∈ C, c t ≤ δ) := by
  classical
  have base := b.separate ha hb h
  obtain ⟨s,hs,ls⟩ := base (δ/4) (by linarith) (1/2) (by norm_num)
  have hs' (x) (hx : x ∈ A) : 1/2 ≤ r s x := by linarith only [hs x hx]
  induction C, hfin using Set.Finite.induction_on with
  | empty => simpa using base δ hd
  | @insert c C _ _ ih =>
    have hC : ∀ d ∈ C, b.Supported d B := fun d hd => hc _ (.inr hd)
    have g := hc c (mem_insert ..)
    refine b.combine (g.low _ δ hd s hs' ls) (ih hC) ?_
    rintro t u lt ⟨lu,hu⟩
    constructor
    · intro x hx
      exact ((b.supported_point x).right t u).trans (lu x hx)
    · rintro d (rfl | hmem)
      · exact (g.left ..).trans lt
      · exact ((hC d hmem).right ..).trans (hu d hmem)

/-- Case of a single low grade. -/
theorem Supported.separate (g : b.Supported c B) {A : Set X} (ha : IsCompact A)
    (hb : IsCompact B) (h : ∀ x ∈ A, ∀ y ∈ B, ∃ t, r t y < r t x)
    {δ : ℝ} (hd : 0 < δ) :
    Boost r A (fun t => c t ≤ δ) :=
  (b.separate_grades ha hb h (finite_singleton c) (by simpa using g) hd).mono
    fun _ h => h.2 c rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Booster
