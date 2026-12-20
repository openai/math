module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Drip
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Local
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Tilt

/-!
# Local laws across flavors

Pass through final limits via Drip; pair and diagonal via no-fee
equality. Shift invariance by bounded convexity.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

lemma tokens_sum {S : Scene} {K α : Type} [Field K] {I : Type*}
    (s : Finset I) (f : I → XCfg S K α) :
    (∑ i ∈ s, f i).tokens = ∑ i ∈ s, (f i).tokens := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h,ih]

variable {K α β : Type} [Field K] [NumberField K]
variable {D : Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+}
variable (T : TPM.Table B u)

variable [Finite α] [Nonempty α] [TPM.Buckets]

namespace Retail

variable (v : Flavor K) {x y : XCfg D.S K α}

lemma nonneg (hx : x.Valid) : 0 ≤ retail T v x := by
  apply (Drip.const T 0).le_all (drip T v hx)
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).nonneg hx
  | fin _ => exact (hotRep s).nonneg hx
  | arch _ => exact high_nn _ hn hx i.2

lemma prod [Finite β] [Nonempty β] {y : XCfg D.S K β} (hx : x.Valid) (hy : y.Valid) :
    retail T v (x.prod y) = retail T v x + retail T v y := by
  apply (drip T v (hx.prod hy)).eq ((drip T v hx).add (drip T v hy))
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).price_prod hx hy
  | fin _ => exact (hotRep s).price_prod hx hy
  | arch _ => exact (panel_good standard hn i.2).peak_prod hx hy

lemma pull [Finite β] [Nonempty β] (hx : x.Valid) (e : β ≃ α) :
    retail T v (pull e x) = retail T v x := by
  apply (drip T v (hx.pull e.injective)).eq (drip T v hx)
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).price_pull hx e
  | fin _ => exact (hotRep s).price_pull hx e
  | arch _ => exact (panelJar standard n i.2).peak_pull x e

lemma mono (hx : x.Valid) (hy : y.Good) : retail T v x ≤ retail T v (x+y) := by
  apply (drip T v hx).le_all (drip T v (hx.add hy))
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).mono hx hy
  | fin _ => exact (hotRep s).mono hx hy
  | arch _ => exact (panel_good standard hn i.2).peak_mono hx.sep y

lemma free (hx : x.Valid) {p} {f : α → β} (h : x.Holds p f) :
    retail T v (x + record p f) = retail T v x := by
  apply (drip T v hx.record).eq (drip T v hx)
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).free hx h
  | fin _ => exact (hotRep s).free hx h
  | arch _ => exact (panel_good standard hn i.2).peak_free hx.sep h

lemma convex (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {z} (hz : Mix t x y z) :
    retail T v z ≤ (1-t)*retail T v x + t*retail T v y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply (drip T v (hz.valid ht hx hy)).le
    ((((drip T v hx).const_mul _).add ((drip T v hy).const_mul _)).add (.const _ _))
  intro n hn s
  cases v with
  | cold =>
    exact .of_forall fun _ => le_add_of_le_of_nonneg (Frost.convex (coldSolid s) hx hy hz ht) hε.le
  | fin _ =>
    exact .of_forall fun _ => le_add_of_le_of_nonneg (Frost.convex (hotSolid s) hx hy hz ht) hε.le
  | arch _ => exact high_convex T.cofinal s standard hn hx hy ht hz hε

lemma move {p q : D.S.Site} {d} (h : Scene.Step p q d) {f : α → β}
    (hx : (x + record p f).Valid) :
    retail T v (x + record q f) ≤ retail T v (x + record p f) + d * rangeLog f := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply (drip T v ((valid_move_record q).mp hx)).le
    (((drip T v hx).add (.const _ _)).add (.const _ _))
  intro n hn s
  cases v with
  | cold => exact .of_forall fun _ => le_add_of_le_of_nonneg ((coldRep s).move h hx) hε.le
  | fin _ => exact .of_forall fun _ => le_add_of_le_of_nonneg ((hotRep s).move h hx) hε.le
  | arch σ =>
    have t := tendsto_map'_iff.mp (s.good.step h)
    filter_upwards [((t.mul_const (rangeLog f)).eventually_le_const (lt_add_of_pos_right _ hε))]
      with i e
    rw [add_assoc]
    exact ((panel_good standard hn i.2).peak_move hx.sep).trans (add_le_add le_rfl e)

lemma cold_shift (hx : x.Valid) (b) : retail T .cold (shift b x) = retail T .cold x := by
  rw [cold T ((valid_shift _).mpr hx) (baseSample T), cold T hx (baseSample T)]
  exact Frost.price_shift _ (coldSolid _) hx b

lemma shift (hx : x.Valid) (c) : retail T v (shift c x) = retail T v x := by
  apply shift_constant (fun _ _ _ hx hy _ ht m => convex T v hx hy ht m) hx
  cases v with
  | cold => exact ⟨_, fun b => (cold_shift T hx b).le⟩
  | fin _ =>
    exact ⟨_, fun b => (fin_le T ((valid_shift _).mpr hx) _).trans (cold_shift T hx b).le⟩
  | arch σ =>
    refine ⟨retail T .cold x + (fees standard).total x, fun b => ?_⟩
    apply (arch_le T ((valid_shift _).mpr hx) σ).trans
    rw [cold_shift T hx]
    exact add_le_add le_rfl (le_of_eq (by simp [Fees.total,XCfg.shift]))

lemma pair {p q : D.S.Site} {d} (h : Scene.Step p q d) :
    retail T v (record p (@id α) + record q id) = d * Real.log (Nat.card α) := by
  rw [no_fee T (valid_id.add good_record) (by simp [Fees.total]),
    cold T (valid_id.add good_record) (baseSample T)]
  exact Frost.pair _ h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {s g : Finset (FloorSpace E)}

lemma diag (a : D.S.Apt E) (hs : s.Nonempty) :
    retail T v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α) := by
  have hx : (∑ p ∈ s, record (K:=K) (a.site p) (@id α)).Valid := by
    classical
    obtain ⟨p,hp⟩ := hs
    rw [← Finset.add_sum_erase _ _ hp]
    exact valid_id.add (by simp)
  rw [no_fee T hx (by simp [Fees.total,tokens_sum]), cold T hx (baseSample T)]
  exact Frost.diag _ a hs

variable {v}

lemma copy (hv : v.NA) (hx : x.Valid) (a : D.S.Apt E) (hs : s.Nonempty) (hg : s ⊆ g)
    {f : α → β} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    retail T v (x + ∑ p ∈ g, record (a.site p) f)
      ≤ retail T v x + (gwidth g - gwidth s) * rangeLog f := by
  apply (drip T v (hx.add (by simp))).le_all ((drip T v hx).add (.const _ _))
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).copy a hx hs hg h
  | fin _ => exact (hotRep s).copy a hx hs hg h
  | arch => cases hv

lemma held_sensor (hv : v.NA) (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (D.S.core z.plus) z.read) :
    retail T v (x + sensor z) = retail T v x := by
  apply (drip T v (hx.add (good_sensor.mpr hz))).eq (drip T v hx)
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).held_sensor hx hz h
  | fin _ => exact (hotRep s).held_sensor hx hz h
  | arch => cases hv

lemma play_zero (hv : v.NA) (hx : x.Valid) (q : XCfg.Script K) {f : α → q.A} {c}
    (h : x.Holds (D.S.core c) f) :
    retail T v (x + play q f c 0) = retail T v x := by
  apply (drip T v (hx.add (by simp))).eq (drip T v hx)
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).play_zero hx q h
  | fin _ => exact (hotRep s).play_zero hx q h
  | arch => cases hv

lemma mask_zero (hv : v.NA) (hx : x.Valid) (b f c) :
    retail T v (x + mask b f c 0) = retail T v (x + record (D.S.core c) f) := by
  apply (drip T v (hx.add (by simp))).eq (drip T v hx.record)
  intro n hn s i
  cases v with
  | cold => exact (coldRep s).mask_zero hx b f c
  | fin _ => exact (hotRep s).mask_zero hx b f c
  | arch => cases hv

end Retail

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
