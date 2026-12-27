module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Cover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Univariate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-!
# Exhausting the tests

An agenda for preparation fixes a finite list of tests. Sufficiency
of doing preparation eventually for each such agenda is a diagonal
argument here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

structure Agenda (p : Problem ι) where
  k : ℕ
  r : Option Level → ℝ
  tariff : 0 ≤ r
  C : ι → ℝ
  cpos (i) : 0 < C i
  full (i) : (p.P i).IsFull
  L : Level
  table (i) : (p.P i).AtLevel L
  mux : ∀ F ≥ L, ∀ S, Nonempty (Mux p C F S)
  tests (i : ι) : Finset (p.P i).Point
  tester (i) : (tests i).Nonempty
  based (i) : ∀ x ∈ tests i, (p.P i).Based x L
  tints : Finset Tint
  good : ∀ t ∈ tints, t.Good L
  star : Tint.single L 1 ∈ tints
  all : Tint.all ∈ tints

/-- Price polynomial exponent in m (the low point root order). -/
def priceExp (ι : Type) [Fintype ι] (k : ℕ) := Fintype.card ι * k

def power (d : ℕ) : ℝ := 1/(8*(d+1))

def save (ι : Type) [Fintype ι] (k : ℕ) : ℝ := power (priceExp ι k) / 4

variable {p : Problem ι} [LinearOrder ι]

def Agenda.Works (A : Agenda p) (N : ℕ) :=
  ∃ D : Prep p A.C, D.Ready A.r A.k N (save ι A.k) ∧ A.L ≤ D.F ∧
    (∀ i, ∀ x ∈ A.tests i, D.Tests i x) ∧ (∀ t ∈ A.tints, D.TestsTint t)

private lemma diagonal {I X : Type} [SemilatticeSup I] [Nonempty I] [Countable I]
    (P : ℕ → I → X → Prop) (h : ∀ i, ∀ᶠ n in atTop, ∃ x, P n i x) :
    ∃ (i : ℕ → I) (x : ℕ → X), Tendsto i atTop atTop ∧ ∀ᶠ n in atTop, P n (i n) (x n) := by
  obtain ⟨a,ha⟩ := exists_seq_tendsto (atTop : Filter I)
  let g n := Nat.findGreatest (fun j ↦ ∃ x, P n (a j) x) n
  have hg : Tendsto g atTop atTop := tendsto_atTop.2 fun j ↦
    ((eventually_ge_atTop j).and (h (a j))).mono fun _ h' ↦ Nat.le_findGreatest h'.1 h'.2
  have ev : ∀ᶠ n in atTop, ∃ x, P n (a (g n)) x :=
    (h (a 0)).mono fun n hn ↦ Nat.findGreatest_spec (P := fun j ↦ ∃ x, P n (a j) x) (Nat.zero_le n) hn
  have : Nonempty X := by obtain ⟨_,x,_⟩ := ev.exists; exact ⟨x⟩
  exact ⟨a ∘ g,fun n ↦ Classical.epsilon (P n (a (g n))),ha.comp hg,
    ev.mono fun _ e ↦ Classical.epsilon_spec e⟩

private lemma tint_countable : Countable Tint := by
  let f : Option ((F : Level) × F.G) → Tint
    | none => .all
    | some ⟨F,g⟩ => .single F g
  apply Function.Surjective.countable (f := f)
  intro t
  cases t with
  | all => exact ⟨none,rfl⟩
  | single F g => exact ⟨some ⟨F,g⟩,rfl⟩


lemma sufficient (full : ∀ i, (p.P i).IsFull)
    (works : ∀ A : Agenda p, ∀ᶠ n in atTop, A.Works n)
    (r : Option Level → ℝ) (hr : 0 ≤ r) (k : ℕ) : Preparation p r k := by
  obtain ⟨C,c,m⟩ := muxed p full
  obtain ⟨F,m⟩ := eventually_atTop.mp m
  let I := Level × (∀ i, Finset (p.P i).Point) × Finset Tint
  have := tint_countable
  let P n (b : I) (D : Prep p C) := D.Ready r k n (save ι k) ∧ b.1 ≤ D.F ∧
    (∀ i, ∀ x ∈ b.2.1 i, D.Tests i x) ∧ (∀ t ∈ b.2.2, D.TestsTint t)
  have ev (b) : ∀ᶠ n in atTop, ∃ D, P n b D := by
    let X i := insert Classical.ofNonempty (b.2.1 i)
    have based i : ∀ᶠ L in atTop, ∀ x ∈ X i, (p.P i).Based x L :=
      (X i).eventually_all.mpr fun x _ ↦ (p.P i).eventually_based x
    obtain ⟨L,ge,f,t,ch,good⟩ := Eventually.exists <|
      (eventually_ge_atTop b.1).and <| (eventually_ge_atTop F).and <|
      (eventually_all.mpr (fun i ↦ (p.P i).eventually_atLevel)).and <|
      (eventually_all.mpr based).and <| b.2.2.eventually_all.mpr fun t _ ↦ t.good_eventually
    let A : Agenda p :=
      ⟨k,r,hr,C,c,full,L,t,fun G h ↦ m G (f.trans h),X,fun i ↦ insert_nonempty ..,ch,
        insert (.single L 1) (insert .all b.2.2), fun z hz ↦ by
          rcases mem_insert.mp hz with rfl|hz
          · exact le_refl L
          rcases mem_insert.mp hz with rfl|hz
          · trivial
          exact good z hz,
        mem_insert_self .., by simp⟩
    filter_upwards [works A] with n hn
    obtain ⟨D,g,h,pts,tt⟩ := hn
    exact ⟨D,g,ge.trans h,fun i x hx ↦ pts i x (mem_insert_of_mem hx),
      fun z hz ↦ tt z (mem_insert_of_mem (mem_insert_of_mem hz))⟩
  obtain ⟨b,D,hb,h⟩ := diagonal P ev
  refine ⟨C,D,save ι k,⟨tendsto_atTop.2 (fun E ↦ ?_),fun i x ↦ ?_,fun t ↦ ?_⟩,
    by unfold save power; positivity,h.mono fun _ hn ↦ hn.1⟩
  · filter_upwards [h,tendsto_atTop.1 hb (E,(fun _ ↦ ∅),∅)] with n hn m
    exact m.1.trans hn.2.1
  · filter_upwards [h,tendsto_atTop.1 hb (F,Function.update (fun _ ↦ ∅) i {x},∅)] with n hn m
    exact hn.2.2.1 i x (m.2.1 i (by simp))
  · filter_upwards [h,tendsto_atTop.1 hb (F,(fun _ ↦ ∅),{t})] with n hn m
    exact hn.2.2.2 t (m.2.2 (mem_singleton_self t))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
