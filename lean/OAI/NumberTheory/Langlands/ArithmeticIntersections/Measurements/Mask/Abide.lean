module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Bounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Purchase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Sheet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate

/-!
Mask runs give actual Abodes of the sensor state.

In particular the kits not only price like such states but upon installation
also allow them to be added for (approximately) free, robustly. This uses the
same argument as the idempotence step of price matching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type} [Finite L]

private lemma through_states {c : LocalScene p N} {K : Kit c.s p N L}
    {f : W → State c.D.data L} [Finite W] {P : Probe c.D.data L}
    (h : ∀ i, Through c P K (f i).val 0) :
    Through c P K (⨆ i, f i).val 0 := by
  have aux (s : Set W) (hs : s.Finite) : Through c P K (⨆ i ∈ s, f i).val 0 := by
    induction s,hs using Set.Finite.induction_on with
    | empty =>
      rw [iSup_emptyset]
      exact through_one
    | @insert i s _ _ ih =>
      rw [iSup_insert]
      exact ((h i).mul ih).mono le_rfl (by simp)
  simpa using aux Set.univ Set.finite_univ

variable [Engine] [Fintype I] [Fintype J] [Fintype W]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}

namespace Run

variable {c : LocalScene p N} {m n : ℕ}
variable (x : Run r t a c m n) {y : Run r t a c m n} [Nontrivial N]

lemma through_of_charge (h : y.Clean x.kit) {b : ℝ} {P : Probe c.D.data L}
    (hc : Charge c P (x.kit.union (y.station 0)) y.dry (r.maskFee + b)) :
    Through c P x.kit (bill c x.kit .one) (x.fare + b) := by
  have hi : Through c P x.kit (r.index a c L).val 0 := by
    refine through_states (fun i => through_record (Kit.control_slate ?_))
    exact (Config.slate_scroll i).trans (x.stock.ge.trans ((x.core_station 0).trans x.station_kit).stock)
  have hu := bounded_union (P := P) (lo := r.rent c.frame.m n) (hi := r.rent c.frame.m n)
    x.kit_good (y.station_good 0) h
    (by rw [price_station]; exact Probe.shift_mono (State.one_le _) le_rfl)
    (by rw [price_station]; simpa using hi.shift (r.rent c.frame.m n))
  have hb := hu.trans hc.bounded
  rw [← Kit.union_add,← kit,← add_assoc] at hb
  rw [← x.match_bill,y.match_bill]
  exact hb.through_union y.kit_good h

end Run

variable [Nontrivial N] [ProfileAPI] [Nonempty J]

open Wind

private lemma through_reel {D : Stage p N (.fixed L)} {rte : Wind.Route}
    (X : Reel r t a rte D.c) (hu : D.U = mix) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k in D.U, Through (D.c k) (D.bg k) (X.x k).kit (bill (D.c k) (X.x k).kit .one) ((X.x k).fare + b) := by
  choose y hy using fun k => (X.x k).fresh_copy (X.x k).kit
  let Y : Reel r t a rte D.c := ⟨y⟩
  let v : World D := {
    k := fun k => (X.x k).kit.union ((y k).station 0)
    good := .of_forall fun k => (X.x k).kit_good.union ((y k).station_good 0) (hy k).compat
  }
  have hs : Y.station D 0 ≤ v := .of_forall fun k => (hy k).compat.sub_union_right
  have hw : X.kit D ≤ v := .of_forall fun _ => Kit.sub_union_left
  filter_upwards [Y.afford hu hs ((X.win hu).extend X.hr hw) _ (lt_add_of_pos_right _ hb)] with k hc
  exact (X.x k).through_of_charge (hy k) hc

private lemma through_ev {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ x : Σ c, Run r t a c m n,
      Through x.1 1 x.2.kit (bill x.1 x.2.kit .one) (x.2.fare + b) :=
  Wind.run (fun _ x => through_reel (D := Reel.plain L (fun k => (x k).1)) ⟨fun k => (x k).2⟩ rfl hb)

variable [VerticalSystem] [API]

/-- Across all scenes, with uniform step then span choices, all the runs
implement the sensor test as abodes, with the mask normalization. -/
theorem abide (hr : r.Valid) (ht : t.Valid r.h) (a : Apt N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ∀ (c : LocalScene p N) (x : Run r t a c m n),
        Abode c (sensor r t a c) ε x.kit (-r.fee c.frame.m n) := by
  have h₃ : 0 < ε/3 := by linarith
  filter_upwards [through_ev (r := r) (t := t) (a := a) h₃, (API.guarantee hr ht a).approx _ h₃] with m h g
  have small := (Config.tendsto_error hr).eventually (ge_mem_nhds h₃)
  filter_upwards [h,g,small] with n h g hn c x
  have htgt : r.target t a c 0 = (sensor r t a c).val := by
    change ((sensor r t a c) ⊔ c.D.record (0,0) id).val = _
    congr 1
    rw [sup_eq_left]
    obtain ⟨w,hw⟩ := hr.zero_mem
    refine le_trans ?_ (show r.index a c L ≤ sensor r t a c from le_sup_left)
    refine le_iSup_of_le w ?_
    rw [hw, Apt.site_zero]
    exact le_rfl
  specialize g c 0
  rw [htgt,x.match_bill] at g
  refine ⟨x.kit_good, Easel.printed x, ?_, ?_, ?_⟩
  · rw [output, Probe.shift_le_iff, Probe.shift_shift, ← EReal.coe_neg, ← EReal.coe_add]
    exact g.1.trans (Probe.shift_mono le_rfl (EReal.coe_le_coe_iff.mpr (by linarith)))
  · rw [output, Probe.shift_shift, ← EReal.coe_add]
    exact g.2.trans (Probe.shift_mono le_rfl (EReal.coe_le_coe_iff.mpr (by linarith)))
  · refine ((h ⟨c,x⟩).shift _).mono g.2 ?_
    change x.fare + ε/3 + _ ≤ ε
    rw [Run.fare, Config.fare_eq hr (Nat.cast_pos.mpr c.frame.m_pos) x.long]
    linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
