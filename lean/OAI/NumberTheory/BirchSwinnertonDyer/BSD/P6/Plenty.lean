module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Aim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Walks
import Mathlib.Order.Zorn


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory P3.Vol Motion Detector.Model

section
variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}
variable {k : ℤ}

/-- Test specifying the edge kits against which a detector family has to
be equivariant. -/
abbrev WalkTest (W : C) := ∀ t : ℝ, EdgeKit W (Cab t) → Prop

/-- A moving detector family supported (along with certificates) as requested. -/
structure Pack (X : Aim W k) (A B : Set (End W)) (test : WalkTest W)
    (c : Motion.Place → End W) where
  q : Motion.Place → Detector W
  model : ∀ p, (q p).Model
  walks : ∀ (t : ℝ) (G : EdgeKit W (Cab t)), test t G →
    Walks G (Tall model) (hall model) (fun p => (q p).p)
  carrier : ∀ p, (q p).p = c p
  supported : ∀ p, (q p).Supported A
  fine : ∀ p, (q p).Fine
  cert : ∀ p, ∃ c : Recovery (q p) X, c.Supported B

end

open Set P4

variable {C : Context} {k : ℤ}

/-- Family of detectors on one finite block (in context `C`, which has
its concrete collection of live axes). The target is on `s`; this pack
is on `a`. -/
abbrev Block (C : Context) (s : Finset ℝ) (X : Aim C.R.W.arch k) (a : Finset ℝ) :=
  Pack X (C.RS a) (C.RS (s ∪ a)) (tasks C.R a) (fun p => C.p a p.dock)

/-- The target is supported on block `s`. We have uncountably
many detector families, on mutually disjoint finite blocks disjoint
from `s`, with the concrete carriers for interval placements and
satisfying the motion tests. Each detector on such an auxiliary block
comes with a certificate using only that block and the target block.

Supports are as in `RS`: use the enlargement assigned by the model to
these live axes and take corresponding physical axes. -/
structure Plenty (C : Context) (s : Finset ℝ) (X : Aim C.R.W.arch k) where
  home : C.Zone s
  imp : X.Supported (C.RS s)
  F : Set (Finset ℝ)
  many : ¬ F.Countable
  apart : F.PairwiseDisjoint id
  zone (a : F) : C.Zone a.1
  off (a : F) : Disjoint a.1 s
  size (a : F) : 2 ≤ a.1.card
  batch (a : F) : Block C s X a.1

variable {s : Finset ℝ} {X : Aim C.R.W.arch k}

theorem Plenty.of_fresh (hs : C.Zone s) (hx : X.Supported (C.RS s))
    (h : ∀ t : Set ℝ, t.Countable → ∃ a : Finset ℝ, C.Zone a ∧ Disjoint a s ∧
      Disjoint (a : Set ℝ) t ∧ 2 ≤ a.card ∧ Nonempty (Block C s X a)) :
    Nonempty (Plenty C s X) := by
  let pool : Set (Finset ℝ) :=
    {a | C.Zone a ∧ Disjoint a s ∧ 2 ≤ a.card ∧ Nonempty (Block C s X a)}
  obtain ⟨F,⟨hp,hd⟩,hm⟩ := zorn_subset {F | F ⊆ pool ∧ F.PairwiseDisjoint id} (fun c hc ht =>
    ⟨⋃₀ c, ⟨sUnion_subset (fun _ ha => (hc ha).1),
      (pairwiseDisjoint_sUnion ht.directedOn).mpr fun _ ha => (hc ha).2⟩,
      fun _ ha => subset_sUnion_of_mem ha⟩)
  choose z l m b using fun a : F => hp a.2
  refine ⟨hs,hx,F,fun hc => ?_,hd,z,l,m,fun a => (b a).some⟩
  obtain ⟨a,za,sa,ha,c,p⟩ := h _ (hc.biUnion (fun t _ => t.finite_toSet.countable))
  have d b (hb : b ∈ F) : Disjoint a b := Finset.disjoint_coe.mp
    (ha.mono_right (subset_biUnion_of_mem hb))
  have w : a ∉ F := fun h => (Finset.card_pos.mp (Nat.zero_lt_of_lt c)).ne_empty
    (by simpa using d a h)
  exact w (hm ⟨insert_subset ⟨za,sa,c,p⟩ hp,
    (pairwiseDisjoint_insert_of_notMem w).mpr ⟨hd,d⟩⟩ (subset_insert a F) (mem_insert _ _))

namespace Plenty

variable (p : Plenty C s X)

abbrev Slot := Σ _ : p.F, Motion.Place
def q (i : p.Slot) : Detector C.R.W.arch := (p.batch i.1).q i.2

lemma pos (i : p.Slot) : (p.q i).p ≠ 0 := by
  rw [q,(p.batch _).carrier]
  exact (p.zone i.1).p_ne_zero _

lemma full (a : p.F) : (p.q ⟨a,.full⟩).p = 1 := by
  rw [q,(p.batch _).carrier]
  exact (p.zone a).p_full

end Plenty

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
