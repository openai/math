module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Book
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Extraction

/-!
# A price specialization of finite extraction
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment

open Analysis.Langlands

open Bose

@[expose] public section

variable {R N : Type} [CommRing R] {M : Submonoid R}
variable {p : ℕ} [Fact p.Prime] (c : LocalScene p N)

/-- An observation of market comparisons in a fixed context. -/
structure Desk (m : Market (Book N) M) where
  legal : ∀ z : ℤ, (z : R) ∈ M
  z {α : Type} [Finite α] : Table (Book N) M α → EReal
  mono {α β : Type} [Finite α] [Finite β] {A : Table (Book N) M α}
    {B : Table (Book N) M β} :
    m.le A B → z A ≤ z B
  scalar {α β : Type} [Finite α] [Finite β]
    (A : Table (Book N) M α) (B : Table (Book N) M β)
    (g : α → Prop) [DecidablePred g] :
    (∀ i, A.val i = if g i then 1 else 0) →
    z (A.prod B) = z B +
      wExtend (c.ordinary.score A.fmt (fun i => if g i then 1 else 0) A.score)

/-- Request score. -/
abbrev bid (b : ℝ) (d : AffineEnd Plane) (j : ℕ) := (j : ℝ) * (d.2 / b)

end

namespace Desk

variable {R N ι : Type} [CommRing R] {M : Submonoid R}
  {p : ℕ} [Fact p.Prime] {c : LocalScene p N}

private def caps (n k : ℕ) : Option ι → ℕ :=
  fun i => i.elim k (fun _ => n)

private def ren (n k : ℕ) (i : Fin (n+1) × Plan.Degree (caps (ι := ι) n k)) :
    Scalar.Index ι n k :=
  ((i.1, fun j => i.2 (some j)), i.2 none)

private lemma surj (n k : ℕ) : Function.Surjective (ren (ι := ι) n k) := by
  rintro ⟨⟨i,v⟩,j⟩
  refine ⟨(i, ?_), ?_⟩
  · rintro (_|x)
    · exact j
    · exact v x
  rfl

variable {m : Market (Book N) M}
  (t : Desk c m) (a : Apt N) (b : ℝ) (r : AffineEnd Plane)
  (v : ι → AffineEnd Plane) (d : AffineEnd Plane)

private def plan (φ : ℕ → ℝ) : Plan (Book N) (Option ι) where
  row := a.site r.1
  root := r.2 / b
  site i := a.site (i.elim d v).1
  slope i := (i.elim d v).2 / b
  bid i j := i.elim (bid b d j - φ j) (fun k => bid b (v k) j)
  last := none

private lemma valid {φ : ℕ → ℝ} (h : Monotone φ) : (plan a b r v d φ).Valid := by
  rintro (_|i) j q
  · simp [plan, Plan.ask, bid, add_mul]
    linarith [h (show q ≤ j+q by omega)]
  · simp [plan, Plan.ask, bid, add_mul]

variable [Fintype ι] [Tensor.ScoreAPI]

set_option backward.isDefEq.respectTransparency.types false in
private lemma calibration (φ ψ : ℕ → ℝ) {w : Option ι → ℕ → ℝ}
    (hw : w = (plan a b r v d ψ).bid)
    (n k : ℕ) {α : Type} [Finite α] (A : Table (Book N) M α) :
    t.z (((plan a b r v d φ).model t.legal w n (caps n k)).prod A) =
      t.z A + Scalar.model c.ordinary a.site b r v d ψ n k := by
  subst w
  rw [t.scalar _ _ (fun i => i.1.val = Plan.total i.2) (fun _ => rfl), Scalar.model]
  congr 2
  refine c.ordinary_law.score.pad (ren n k) ?_ (Slots.good _) (Scalar.local_score ..) ?_
  · constructor
    · intros
      simp [ren, Scalar.fmt, Plan.model, Plan.slots, Plan.columns, Slots.prod, Slots.pi,
        Slots.single, plan, Option.forall]
      tauto
    · intro i; simp [Scalar.entry, ren, Plan.total, Fintype.sum_option, add_comm]
    · exact fun i h => (h (surj n k i)).elim
  · intro i _
    simp [ren, Scalar.score, Plan.model, Plan.slots, Plan.columns, Slots.prod, Slots.pi,
      Slots.single, Plan.rowScore, Fintype.sum_option, plan, bid, Plan.up, mul_comm]
    ring

/-- The finite comparison. The ask model may use enlarged caps. -/
public theorem compare (u : M)
    (hr : Absorbs m u (a.site r.1) (bid b r))
    (h : ∀ i, Absorbs m u (a.site (v i).1) (bid b (v i)))
    {φ : ℕ → ℝ} (mono : Monotone φ)
    (n k j : ℕ) :
    t.z (req u (a.site d.1) (bid b d) j) + Scalar.model c.ordinary a.site b r v d φ n k ≤
      t.z (req u (a.site d.1) (fun i => bid b d i - φ i) k) +
        (⨆ l, Scalar.model c.ordinary a.site b r v d 0 l l) := by
  let P := plan a b r v d φ
  have hA : P.Available m u := by
    constructor
    · exact hr
    · rintro (_|i) hi
      · exact (hi rfl).elim
      · exact h i
  let l := (∑ i : Option ι, caps n k i) + j
  have hu := t.mono (P.extraction t.legal m u n (caps n k) j
    (valid _ _ _ _ _ mono) hA l le_rfl)
  have h0 : P.ask = (plan a b r v d 0).bid := by
    funext i q
    cases i <;> simp [P, plan, Plan.ask, bid]
  have h' := t.calibration a b r v d φ 0 h0 l l
    (req u (P.site P.last) (P.bid P.last) (caps n k P.last))
  rw [show caps (ι := ι) l l = fun _ => l by ext (_|_) <;> rfl] at h'
  rw [t.calibration a b r v d φ φ rfl, h'] at hu
  exact hu.trans (add_le_add le_rfl (le_iSup (fun l =>
    Scalar.model c.ordinary a.site b r v d 0 l l) l))

end Desk

variable {R X : Type} [CommRing R] {M : Submonoid R}

private def split {α : Type} (u : M) (x : X) (s : ℕ → ℝ) (n : ℕ) (A : Table X M α) :
    (A.prod (req u x s n)).toSlots.Cut x (fun i : Fin (n+1) => s i) A.toSlots where
  eqv := Equiv.prodComm _ _
  layout _ _ _ := by simp [Table.prod, req, Slots.prod, Slots.single, and_comm]
  score _ := add_comm _ _

public theorem Absorbs.mono {m : Market X M} {u : M} {x : X} {s t : ℕ → ℝ}
    (h : Absorbs m u x s) (le : t ≤ s) : Absorbs m u x t := by
  intro n α _ A
  refine m.trans (m.matrix (split ..) (split ..)
    (fun i j => if i = j then 1 else 0) ?_ ?_) (h n A)
  · intro i j
    split
    · rintro -; subst j; apply le
    · simp
  · intro i v
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, Int.cast_one, one_mul]; rfl
    · intro j _ ne; simp [ne.symm]
    · simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment

/-!
# Increment comparisons at a desk
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Desk

open Filter Topology Bose Bose.Scalar

private lemma limit {x y : EReal} {z : ℝ} {f : ℝ → ℝ}
    (h : Tendsto f (𝓝[>] 0) (𝓝 z))
    (k : ∀ s, 0 < s → x ≤ y + ↑(f s)) :
    x ≤ y + ↑z := by
  apply ge_of_tendsto (f := fun s => y + ↑(f s)) (x := 𝓝[>] (0 : ℝ)) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact k s hs
  · induction y
    · simp
    · simp only [← EReal.coe_add]; exact EReal.tendsto_coe.mpr (tendsto_const_nhds.add h)
    · simp

variable {R N ι : Type} [CommRing R] {M : Submonoid R}
  {p : ℕ} [Fact p.Prime] [Fintype ι] {c : LocalScene p N}
  [Tensor.ScoreAPI] [ScalarAPI]
  {m : Market (Book N) M}
  (t : Desk c m) (u : M) (a : Apt N) {b : ℝ} (hb : 0 < b)
  (r : AffineEnd Plane) (v : ι → AffineEnd Plane) (d : AffineEnd Plane)
  (hr : Absorbs m u (a.site r.1) (bid b r))
  (h : ∀ i, Absorbs m u (a.site (v i).1) (bid b (v i)))

include hr h hb

public theorem penalty (hv : ∀ i, (v i).2 < r.2) (hd : d.2 < r.2)
    {φ : ℕ → ℝ} (mono : Monotone φ) (B : ℝ)
    (loss :
      (⨆ n, model c.ordinary a.site b r v d 0 n n) ≤
        (⨆ n, model c.ordinary a.site b r v d φ n n) + ↑B)
    (j : ℕ) :
    t.z (req u (a.site d.1) (bid b d) j) ≤
      (⨆ k, t.z (req u (a.site d.1) (fun i => bid b d i - φ i) k)) + ↑B := by
  have hC := (ScalarAPI.law c.ordinary_law rfl a.site
    (c.ordinary_gap _) hb r v hv d).with_last hd
  have can : AddLECancellable (⨆ n, model c.ordinary a.site b r v d 0 n n) := by
    rw [hC]; exact EReal.addLECancellable_coe _
  apply can.add_le_add_iff_right.mp
  refine (add_le_add le_rfl loss).trans ?_
  rw [add_right_comm _ (B : EReal), ← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [Probe.add_iSup]
  refine iSup_le fun n => (t.compare a b r v d u hr h mono n n j).trans ?_
  exact add_le_add (le_iSup_of_le n le_rfl) le_rfl

private theorem strict (hv : ∀ i, (v i).2 < r.2) (hd : d.2 < r.2) (j : ℕ) :
    t.z (req u (a.site d.1) (bid b d) j) ≤
      t.z (req u (a.site d.1) (bid b d) 0) + ↑(incrementPrice b r v d) := by
  have hC := (ScalarAPI.law c.ordinary_law rfl a.site
    (c.ordinary_gap _) hb r v hv d).without_last
  have can : AddLECancellable (⨆ n, model c.ordinary a.site b r v d 0 n 0) := by
    rw [hC]; exact EReal.addLECancellable_coe _
  apply can.add_le_add_iff_right.mp
  rw [add_right_comm, add_assoc, ← press_eq r v d c a hb hv hd, Probe.add_iSup]
  refine iSup_le fun n => ?_
  simpa using t.compare a b r v d u hr h (φ := 0) monotone_const n 0 j

public theorem increment [NuAPI] (hv : ∀ i, (v i).2 ≤ r.2) (hd : d.2 < r.2) (j : ℕ) :
    t.z (req u (a.site d.1) (bid b d) j) ≤
      t.z (req u (a.site d.1) (bid b d) 0) + ↑(incrementPrice b r v d) := by
  let w (s : ℝ) (i) := ((v i).1, (v i).2 - s)
  have cont : Continuous w := by unfold w; fun_prop
  have tend : Tendsto w (𝓝[>] 0) (𝓝 v) := by
    simpa [w] using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine limit (((continuous_incrementPrice r d (b := b) hd).tendsto v).comp tend)
    (fun s hs => strict t u a hb r (w s) d hr ?_ ?_ hd j)
  · intro i
    refine (h i).mono (fun n => ?_)
    simp only [bid, w]
    gcongr
    linarith
  · intro i
    simp only [w]
    linarith [hv i]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Desk
