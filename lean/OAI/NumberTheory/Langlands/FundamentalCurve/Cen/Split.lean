module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Shuttle

/-!
# Splitting a chamber along its challenges

A defect on chambers can be controlled above using subadditivity for joins of
systems.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

variable {T : Room R}

namespace Chamber

open Classical in
def merge (C D : Chamber s T) : Chamber s T :=
  ⟨C.y.merge D.y, C.x.merge D.x, C.E ∪ D.E⟩

private lemma braid {α : Type*} [SemilatticeInf α] (a b c d p u v : α) :
    a ⊓ c ⊓ (b ⊓ d) ⊓ (p ⊓ (u ⊓ v)) =
      (a ⊓ b ⊓ (p ⊓ u)) ⊓ (c ⊓ d ⊓ (p ⊓ v)) := by
  rw [inf_inf_inf_comm a, inf_inf_inf_comm (a ⊓ b) _ (c ⊓ d) (p ⊓ v),
    inf_inf_inf_comm p u, inf_idem]

private lemma tie {α : Type*} [SemilatticeInf α] (a b c : α) :
    a ⊓ b ⊓ c = (a ⊓ c) ⊓ (b ⊓ c) := by
  rw [inf_inf_inf_comm a c, inf_idem]

lemma opp_merge (C D : Chamber s T) (x : Slot s) (P : LProfile G) (z : TimeGroup G) :
    (C.merge D).opp x P z = C.opp x P z ⊓ D.opp x P z := by
  simp only [merge, opp, core, Wing.opp_merge, cyl_inf, Wing.cut, Wing.eval_merge,
    Finset.inf_union]
  exact braid ..

lemma tandem_merge [T2Space G] [SecondCountableTopology G] [KernelAPI]
    (C D : Chamber s T) (x u : Slot s) (P : LProfile G) (z : TimeGroup G) :
    (C.merge D).tandem x u 0 P z =
      C.tandem x u 0 P z ⊓ D.tandem x u 0 P z := by
  simp only [tandem_base, opp_merge, cyl_inf]
  exact tie ..

end Chamber

omit [Ambient R]

/-- The slack calculus. Width argument here is at the first vertex y. -/
structure Defect (d : Chamber s T → ℝ → ℝ) : Prop where
  nn (C a) : 0 ≤ d C a
  mono (C) : Monotone (d C)
  sub (C D : Chamber s T) (a) : d (C.merge D) a ≤ d C a + d D a

namespace Defect

variable {d : Chamber s T → ℝ → ℝ}

lemma div (h : Defect d) {c : ℝ} (hc : 0 ≤ c) : Defect (fun C a => d C a / c) where
  nn C a := div_nonneg (h.nn C a) hc
  mono C _ _ hab := div_le_div_of_nonneg_right (h.mono C hab) hc
  sub C D a := by simpa only [add_div] using div_le_div_of_nonneg_right (h.sub C D a) hc

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Chamber s T → ℝ → ℝ}
    (hf : ∀ i, Defect (f i))
    (ht : ∀ C a, Tendsto (fun i => f i C a) l (𝓝 (d C a))) :
    Defect d where
  nn C a := ge_of_tendsto' (ht C a) fun i => (hf i).nn ..
  mono C a b hab := le_of_tendsto_of_tendsto' (ht C a) (ht C b) fun i => (hf i).mono C hab
  sub C D a := le_of_tendsto_of_tendsto' (ht _ _) ((ht _ _).add (ht _ _)) fun i => (hf i).sub C D a

open Wing

lemma vanishes (h : Defect d) (a : ℝ)
    (hy : ∀ W, d ⟨W,empty,∅⟩ a = 0)
    (hx : ∀ W, d ⟨empty,W,∅⟩ a = 0)
    (he : ∀ q, d ⟨empty,empty,{q}⟩ a = 0)
    (C : Chamber s T) :
    d C a = 0 := by
  classical
  rcases C with ⟨Y,X,E⟩
  refine le_antisymm ?_ (h.nn ..)
  induction E using Finset.induction with
  | empty =>
    have hs := h.sub ⟨Y,empty,∅⟩ ⟨empty,X,∅⟩ a
    rw [hy, hx] at hs
    simpa [Chamber.merge, empty, Wing.merge] using hs
  | insert q E _ ih =>
    have hs := h.sub ⟨empty,empty,{q}⟩ ⟨Y,X,E⟩ a
    rw [he, zero_add] at hs
    simpa [Chamber.merge, empty, Wing.merge] using hs.trans ih

end Defect

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
