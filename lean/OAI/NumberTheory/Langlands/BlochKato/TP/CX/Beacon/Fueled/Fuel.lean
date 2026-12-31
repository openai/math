module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderPalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Steer
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bids
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Vanishing around a noise cut

Start with steerable cuts and a fee offset supported on them.
Widths budgeted at the star axes can be arbitrary compared with
ordinary widths; only need to be affordable relative to noise credit.
Spectator widths must stay substantially positive.

With nonnegative offset, at these unary widths plus offset we have concentration ≤ 1.
Paying the noise seam upgrades this to concentration ≤ 0 by the
noise bid. So with the noise cut also, we have concentration ≤ 0.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

open HB Fabric
open scoped Studio.Slices Studio.RowGrowth

variable {p : Panel G} {x z : ℕ} {L : Finset ℕ} {d : HD I G}

structure Fueled (p : Panel G) (T : Finset ℕ) (d : HD I G) : Prop where
  unary : d.2 = 0
  light (i) : -headroom (p.bed I) true d i ≪ₚ natScale ^ 29
  spec {i} : i ∉ T → 1 ≪ₙ headroom (p.bed I) true d i

namespace Fueled

variable {R : Type} [Ring R] {F : Fabric R (HD I G)}
variable {K : Set (HD I G)} {e : HD I G} {k : HB I} {g : HS I G}

theorem before (h : Fueled p (insert x L) d)
    (u : p.Use F) (st : F.Steer (p.bed I) (hRoad I G) true x K e L k)
    (pos : 0 ≤ e) :
    (F.slot K (d+e)).AtMost 1 := by
  simpa using st.tree.upper u.boost u.loom.ok
    ((Skirts.unary h.unary).add st.skirts) {x} (Finset.mem_insert_self ..) (by simp)
    (fun i _ away => (sub_nonneg.mp (h.spec away).nonneg).trans
      (u.loom.ok.w_mono (le_add_of_nonneg_right pos) i))

variable [ForestTheorem]

theorem hot (h : Fueled p (insert x L) d)
    (u : p.Use F) (st : F.Steer (p.bed I) (hRoad I G) true x K e L k)
    (cheap : k ≪ₙ 1)
    (noise : NoiseStrong p.P g) (ne : x ≠ z) (out : z ∉ L) :
    (F.slot K (d + (e + seam x z g))).AtMost 0 := by
  let room := headroom (p.bed I) true d
  have one : (1 : HB I) ≪ₚ natScale ^ 29 :=
    pico_via_mul fun _ => by row_growth []
  have tiny : (invScale : HB I) ^ 200 ≪ₚ 1 :=
    pico_via_mul fun _ => by row_growth []
  have spare := (tiny.trans_nano (h.spec (Finset.mem_insert.not.mpr
    (not_or.mpr ⟨ne.symm,out⟩)))).le
  have real : (natScale : HB I) ^ 29 ≪ₙ room x - -(natScale ^ 29) := by
    rw [sub_neg_eq_add, add_comm, ← sub_neg_eq_add]
    exact (h.light x).substantial
  have fund := st.fund (credit := room) cheap (one.trans_nano real)
    (fun i _ => (h.light i).trans_nano real)
  have stock := fund.plus_free u.loom.ok ne out noise.bid spare
  exact stock.at_most u.loom.bounds h.unary ∅ fun i _ away outside =>
    (h.spec (by simp at outside; simp [away,outside.2])).nonneg

theorem pure (h : Fueled p (insert x L) d)
    (u : p.Use F) (st : F.Steer (p.bed I) (hRoad I G) true x K e L k)
    (pos : 0 ≤ e) (cheap : k ≪ₙ 1)
    (noise : NoiseStrong p.P g) (ne : x ≠ z) (out : z ∉ L)
    (mon : F.Monic K (seam x z g)) :
    F.Reg (insert (seam x z g) K) ∧
      (F.slot (insert (seam x z g) K) (d + (e + seam x z g))).Pure 0 := by
  have tree := st.tree.insert_seam (Finset.mem_insert_self ..)
    (show z ∉ insert x L by simp [Ne.symm ne,out]) noise.nonneg noise.short noise.short.turn
  refine ⟨u.loom.reg tree.forest, fun i hi => ?_⟩
  rcases hi.lt_or_gt with lt | gt
  · apply tree.lower u.boost u.loom.ok _ ∅ (by simp) (by simp) _ lt
    exact (Skirts.unary h.unary).add ((st.skirts.mono
      (Finset.subset_insert ..)).add (Skirts.of_seam _ (Or.inr (Finset.mem_insert_self ..))))
  · refine (mon.short _).van_right i (h.hot u st cheap noise ne out _ gt) ?_
    rw [← add_assoc, add_sub_cancel_right]
    exact h.before u st pos _ (by omega)

end Fueled
end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
