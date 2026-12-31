module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Layer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect

/-!
The world predicate for the sensor state.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Assembly World Filter _root_.MeasureTheory

variable [Engine] {p : ℕ} [Fact p.Prime] {N L I J W : Type} [Finite L] [Nontrivial N]
variable {D : Stage p N (.fixed L)} {w v : World D}
variable {a : Apt N} {r : Config I J W} {t : Tape I L (QpBar p)}

/-- Record holding at record sites. -/
def Filed (r : Config I J W) (a : Apt N) (w : World D) : Prop :=
  ∀ j e, w.Holds (a.site (r.w j)) e

/-- Physical signal in the spectral model. -/
def Tape.image (t : Tape I L (QpBar p)) (w : World D) (i : I) : D.model.A w 0 :=
  ∑ᶠ l, (PF.letter (t.y i l) : Cp p) • D.model.bit w 0 {l}

/-- World predicate for the sensor state. -/
def Goal (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N) (w : World D) : Prop :=
  Filed r a w ∧ ∀ i, ∀ᵐ q ∂volume, Layer a (t.image w i) q (r.trunc i q)

omit [Engine] [Nontrivial N] in
lemma Filed.center (h : Filed r a w) (hr : r.Valid) (e) : w.Holds (0,0) e := by
  obtain ⟨j,hj⟩ := hr.zero_mem
  change w.Holds 0 e
  simpa [hj] using h j e

lemma Filed.map_image (h : Filed r a w) (hr : r.Valid) (hs : w ≤ v) (i) :
    D.model.map hs (t.image w i) = t.image v i := by
  let := Fintype.ofFinite L
  rw [Tape.image,Tape.image,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, Model.Good.map_bit hs (h.center hr {l})]

lemma Goal.extend (h : Goal r t a w) (hr : r.Valid) (hs : w ≤ v) :
    Goal r t a v := by
  refine ⟨fun j e => (h.1 j e).extend hs,fun i => ?_⟩
  rw [← h.1.map_image hr hs]
  exact (h.2 i).mono fun _ h => h.map hs

lemma Goal.of_free (h : Goal r t a v) (hr : r.Valid) (hs : w.Free v) :
    Goal r t a w := by
  have hf : Filed r a w := fun j e => (h.1 j e).of_free hs
  refine ⟨hf,fun i => ?_⟩
  filter_upwards [h.2 i] with q h
  rwa [← layer_map_free hs,hf.map_image hr hs.le]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
