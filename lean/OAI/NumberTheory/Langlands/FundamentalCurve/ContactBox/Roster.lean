module

import Mathlib.MeasureTheory.Order.UpperLower

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Supplement

/-!
# Arbitrary thinnings; simultaneous split
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [T2Space K] {I D : Type} [Fintype D]
open Filter

/-- The ordinary tray of independent positions with specified exits and glimmers (and tag per chip). -/
def roster (tag : D → ℝ) (i j : D → I) (f : D → Light K) (g : D → Glimmer K) :
    Tray K I where
  C := D
  D := D
  v := ⟨fun d => ⟨tag d, (g d).val.mass + (f d).mass⟩, fun d =>
    add_pos_of_pos_of_nonneg (g d).pos (f d).pr.mass_nonneg⟩
  deck := ⟨i,j,.refl _,fun d => (g d).val,f⟩
  well := ⟨fun d => (g d).pos,fun _ => rfl⟩

def rosterSignal {ι : Type} (U : UFrame ι) (tag : ι → D → ℝ)
    (i j : D → I) (f : D → Light K)
    (g : ι → D → Glimmer K) (d : D) (h : Tendsto (fun n => g n d) U.f (dim K)) :
    Signal U (fun n => roster (tag n) i j f (g n)) (i d) (j d) (f d).ray :=
  ⟨fun _ => some d, fun n => g n d,h,.of_forall fun _ =>
    ⟨d,rfl,rfl,rfl,(Light.right_one _).symm,rfl⟩⟩

theorem exists_catalog (I : Type) [Fintype I] :
    ∃ (κ : Type) (V : UFrame κ) (B : κ → Tray K I), V.CI ∧ Nonempty (Catalog V B) := by
  obtain ⟨P⟩ := Pool.exists_pool (K := K)
  let R := P.base 0
  exact ⟨_,P.U,_,inferInstance,⟨R.catalog I⟩⟩

omit [T2Space K] [SecondCountableTopology K] in
/-- Strengthening commutation recorded on lattice images: before
the thin limit, any two different test positions are built of
(entry and return) projections whose defining decompositions,
pairwise across the two tests, split each other — so would imply
actual commutation of the composites even interpreted as categorical
maps. -/
theorem Rack.split_pair {T : Tray K I} {w} (R : Rack T w) {i j} (h : i ≠ j)
    (P) (hp : P = (R.pair i).entry ∨ P = (R.pair i).ret)
    (Q) (hq : Q = (R.pair j).entry ∨ Q = (R.pair j).ret) :
    P.A = (Q.A ⊓ P.A) ⊔ (Q.K ⊓ P.A) ∧ P.K = (Q.A ⊓ P.K) ⊔ (Q.K ⊓ P.K) := by
  rw [← Q.splits_iff,← Q.splits_iff]
  apply (P.commute_iff Q.op).mp
  have k := R.circuit.cross h
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  · exact k.ee
  · exact k.er
  · exact k.re
  · exact k.rr

open _root_.MeasureTheory

/-- Downsets are read as upper events (coordinate sign reversed)
up to volume-zero. -/
theorem interior_event [Fintype I] {s : Set (I → ℝ)} (h : IsUpperSet s) :
    UpperEvent (interior s) ∧ interior s =ᵐ[volume] s :=
  ⟨⟨isOpen_interior.measurableSet,h.interior⟩,interior_ae_eq_of_null_frontier h.null_frontier⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
