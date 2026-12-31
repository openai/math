module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Bills
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.RecordGeometry

/-!
# Films from scene prices

Widths and the origin price rule. It suffices for the guarding width to be
sub-scale. For the origin bill there is exact cancellation of the sensor label
price, so only the old row's two-port price enters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable (p : Scene D (RayStar N) good) (w : Finset (Book N))

open scoped Classical

namespace ForTariff
variable {p w}

lemma spine_width (hp : p.ForTariff w) {H : ℝ} (hH : 0 ≤ H) :
    p.width {(0,0),(0,H)} = H := by
  rw [hp.book.width_pair]
  simp [Book.distE, Real.sqrt_sq_eq_abs, abs_of_nonneg hH]

lemma width_bounds (hp : p.ForTariff w) {H : ℝ} (hH : 0 ≤ H) :
    H ≤ (p.tariff w).w H ∧ (p.tariff w).w H ≤ H + p.width w + p.width w := by
  let s : Finset (Book N) := {(0,0),(0,H)}
  let u := w.image (higher H)
  have hu : (0,H) ∈ u := Finset.mem_image.mpr ⟨_,hp.center,by simp [higher]⟩
  have hw : p.width s = H := hp.spine_width hH
  have hs : s ⊆ w ∪ u := by simp [s,Finset.insert_subset_iff,hp.center,hu]
  refine ⟨hw.symm.le.trans (p.width_mono hs), ?_⟩
  calc
    p.width (w ∪ u) ≤ p.width (s ∪ w ∪ u) :=
      p.width_mono (Finset.union_subset_union (Finset.subset_union_right) (by rfl))
    _ ≤ p.width (s ∪ w) + p.width u := p.width_union_le (by simp [s]) hu
    _ ≤ _ := add_le_add ((p.width_union_le (by simp [s]) hp.center).trans
      (add_le_add hw.le le_rfl)) (p.width_higher H w).le

lemma width_pos (hp : p.ForTariff w) {H : ℝ} (hH : 0 < H) : 0 < (p.tariff w).w H :=
  hH.trans_le (hp.width_bounds hH.le).1

theorem spine_price (hp : p.ForTariff w) {H : ℝ} (hH : 0 ≤ H)
    (I : Type) [Finite I] [Nonempty I] :
    ((p.record (L := I) (0,0) id).val * p.vert H (p.record (0,0) id).val).price =
      ↑(H * Real.log (Nat.card I)) := by
  have h := p.price_records_id (L := I) {(0,0),(0,H)} ⟨(0,0), by simp⟩
  rw [hp.spine_width hH, records_insert, records_singleton, State.val_sup] at h
  rw [vert_record_val, show higher H ((0,0) : Book N) = (0,H) by simp [higher]]
  exact h

theorem origin_price (hp : p.ForTariff w) {H : ℝ} (hH : 0 ≤ H)
    (A : Space D) [Nonempty A.abc] (ha : good A.port) :
    (p.tariff w).p H ((Patch.origin _ A).connect (.id A) (.origin ..)) =
      p.through H (aid A.port) + ↑(H * Real.log (Nat.card A.abc)) := by
  have h := p.price_jump (X := .blank (p.canvas w) A) (Y := .blank _ A)
    H hH ha ha id (aid _)
  rw [window_blank, window'_blank, Probe.pull_id, hp.spine_price hH] at h
  simp only [Patch.origin, Patch.connect, Mat.id_seq]
  erw [Mat.id_seq]
  exact h

end ForTariff
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film

open Measurements Filter
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {I : Type} {S : Specs I}
variable {L : LabelCat C S.sensors}

variable (s : I → ℝ) (P : (i : I) → Projection L i)
variable {good : (i : I) → (P i).D → Prop} {N : I → Type}
variable (p : (i : I) → Scene (P i).D (RayStar (N i)) (good i))
variable (w : (i : I) → Finset (Book (N i)))

@[instance_reducible] def ofScene : Film.{1} L where
  s := s
  proj := P
  tariff i := (p i).tariff (w i)

variable [Rows C] [L.Law]

/-- Film rules by the finite scene tariff theorem. -/
theorem lawful_ofScene (T : Scene.TariffWorks)
    (hs : ∀ i, 0 < s i) (hp : ∀ᶠ i in S.fog.f, (p i).ForTariff (w i))
    (fit : ∀ᶠ i in S.fog.f, Fits (P i) ((p i).canvas (w i)))
    (hw : Tendsto (fun i => (p i).width (w i) / s i) S.fog.f (𝓝 0))
    (pair : ∀ (A : Row C) (J : ℝ), 0 < J → ∀ᶠ i in S.fog.f,
      (p i).through (s i * J) (aid ((P i).F A.obj)) = ↑(s i * J * Real.log A.dim)) :
    (ofScene s P p w).Lawful where
  tariff := hp.mono fun _ => T
  fits := fit
  scale := hs
  width {J} hJ := by
    have low : Tendsto (fun i => s i * J / s i) S.fog.f (𝓝 J) := by
      simp [mul_div_cancel_left₀ _ (hs _).ne']
    have high : Tendsto (fun i => ((s i * J + (p i).width (w i)) + (p i).width (w i)) / s i)
        S.fog.f (𝓝 J) := by
      simpa [add_div] using ((low.add hw).add hw)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
    · exact hp.mono fun i hi => div_le_div_of_nonneg_right
        (hi.width_bounds (mul_pos (hs i) hJ).le).1 (hs i).le
    · exact hp.mono fun i hi => div_le_div_of_nonneg_right
        (hi.width_bounds (mul_pos (hs i) hJ).le).2 (hs i).le
  toll n := by
    change Tendsto (fun i => (p i).width (w i) * Real.log n / s i) S.fog.f _
    simpa only [div_mul_eq_mul_div, zero_mul] using hw.mul_const (Real.log n)
  origin A J hJ := by
    have e : expAt J ↑(J * Real.log A.dim) = ENNReal.ofReal A.dim := by
      rw [expAt.coe, mul_div_cancel_left₀ _ hJ.ne', Real.exp_log A.dim_pos]
    rw [← e]
    congr 1
    apply tendsto_nhds_unique_of_eventuallyEq (nlim.tendsto ..) tendsto_const_nhds
    filter_upwards [hp, fit, pair A.lBase J hJ] with i hi fit pair
    simp only [Strip.raw, Strip.block, ofScene, origin, Projection.map_aid]
    have : Nonempty ((P i).space A).abc := A.lLab.flat.nonempty i
    erw [hi.origin_price (mul_pos (hs i) hJ).le _ (fit.ok A.lBase), pair]
    let c := Real.log (Nat.card (A.lLab.flat i))
    change normalized (s i) (J * c)
      (↑(s i * J * Real.log A.dim) + ↑(s i * J * c)) = _
    rw [normalized, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, ← mul_add,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hs i).ne', one_mul,
      mul_add, add_neg_cancel_right]

universe u

/-- Interface: seam theorem for films. -/
def Works : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
    {L : LabelCat C S.sensors} [L.Law] {F : Film.{u} L}, F.Lawful → F.Results

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film
