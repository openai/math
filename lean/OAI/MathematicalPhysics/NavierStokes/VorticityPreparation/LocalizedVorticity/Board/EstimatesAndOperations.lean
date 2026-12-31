module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PackingEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests
import OAI.Analysis.MetricEntropy.Volumetric

/-!
# Board estimates and operations
-/

open OAI.Analysis.MetricEntropy OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Board

open Set
open scoped FastNormed FastVector

/-! ## Basic board accounting, independent of the physical layout -/

section

variable {ι κ : Type} {A : Board ι} {x y : ι → VF}

namespace Has

theorem zero : A.Has 0 := fun _ => IsPacket.zero _

theorem add (hx : A.Has x) (hy : A.Has y) : A.Has (x + y) :=
  fun i => (hx i).add (hy i)

theorem sub (hx : A.Has x) (hy : A.Has y) : A.Has (x - y) :=
  fun i => (hx i).sub (hy i)

theorem neg (hx : A.Has x) : A.Has (-x) :=
  fun i => (hx i).neg

theorem smul (hx : A.Has x) (z : ℂ) : A.Has (z • x) :=
  fun i => (hx i).smul z

theorem scale (hx : A.Has x) (α : ι → ℂ) : A.Has (fun i => α i • x i) :=
  fun i => (hx i).smul _

theorem map (hx : A.Has x) (f : κ → ι) : (A.map f).Has (x ∘ f) :=
  fun i => hx (f i)

end Has

theorem has_sum {B : Board κ} {z} :
    (A.sum B).Has z ↔ A.Has (z ∘ Sum.inl) ∧ B.Has (z ∘ Sum.inr) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩,
   fun h => Sum.rec h.1 h.2⟩

theorem Has.sum {B : Board κ} {z} (hx : A.Has x) (hz : B.Has z) :
    (A.sum B).Has (Sum.elim x z) :=
  has_sum.mpr ⟨hx, hz⟩

variable (A) (c : Caps)

theorem load_smul (α β : ι → ℂ) (x) :
    A.load c α (fun i => β i • x i) = A.load c (α * β) x := by
  refine tsum_congr fun i => ?_
  rw [Port.packet_smul, smul_smul, mul_right_comm, Pi.mul_apply]

theorem load_zero_mark (x) : A.load c 0 x = 0 := by simp [load]

theorem load_zero (α) : A.load c α 0 = 0 := by
  change A.load c α (fun _ => 0) = 0
  simpa only [Pi.zero_apply, zero_smul, mul_zero, load_zero_mark] using
    A.load_smul c α 0 0

theorem weight_scale (α : ι → ℂ) (x) :
    A.weight c (fun i => α i • x i) = A.load c α x := by
  rw [weight, load_smul, one_mul]

theorem smul_load (z : ℂ) (α x) : z • A.load c α x = A.load c (z • α) x := by
  unfold load
  rw [← tsum_const_smul'']
  refine tsum_congr fun i => ?_
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem load_const_smul (α) (z : ℂ) (x) :
    A.load c α (z • x) = z • A.load c α x := by
  change A.load c α (fun i => z • x i) = _
  rw [A.load_smul c α (fun _ => z), smul_load, mul_comm]
  rfl

theorem load_equiv (f : κ ≃ ι) (α x) :
    (A.map f).load c (α ∘ f) (x ∘ f) = A.load c α x :=
  f.tsum_eq (fun i => (α i * (A.fee i : ℂ)) • (A.port i).packet c.toRoom (x i))

variable [Finite ι] [Finite κ]

theorem load_sum (B : Board κ) (α x) :
    (A.sum B).load c α x =
      A.load c (α ∘ Sum.inl) (x ∘ Sum.inl) +
      B.load c (α ∘ Sum.inr) (x ∘ Sum.inr) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [load_eq, load_eq, load_eq, Fintype.sum_sum_type]
  rfl

theorem weight_sum (B : Board κ) (x) :
    (A.sum B).weight c x = A.weight c (x ∘ Sum.inl) + B.weight c (x ∘ Sum.inr) :=
  A.load_sum c B 1 x

end

/-! ## Subboards -/

section

open Function

variable {ι κ : Type} {A : Board ι} {B : Board κ} {f : κ → ι} {c : Caps} {S : Set R3}

theorem OK.map [Finite ι] (ha : A.OK c) (hf : Injective f) : (A.map f).OK c where
  h _ := ha.h _
  rad _ := ha.rad _
  center _ := ha.center _
  fee _ := ha.fee _
  card := (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hf)).trans ha.card

theorem Apart.map (ha : A.Apart) (hf : Injective f) : (A.map f).Apart :=
  fun _ _ hij => ha _ _ (hf.ne hij)

theorem Within.map (ha : A.Within S) (f : κ → ι) : (A.map f).Within S :=
  fun _ => ha _

theorem Within.sum (ha : A.Within S) (hb : B.Within S) : (A.sum B).Within S :=
  Sum.rec ha hb

theorem Apart.sum (ha : A.Apart) (hb : B.Apart)
    (h : ∀ i j, 20 * A.rad i * (A.port i).h + 20 * B.rad j * (B.port j).h <
      dist (A.port i).center (B.port j).center) : (A.sum B).Apart := by
  rintro (i | i) (j | j) hij
  · exact ha i j (fun e => hij (congrArg _ e))
  · exact h i j
  · rw [add_comm, dist_comm]
    exact h j i
  · exact hb i j (fun e => hij (congrArg _ e))

theorem load_map (A : Board ι) (c : Caps) (hf : Injective f) {α : ι → ℂ} {x : ι → VF}
    (hz : ∀ i ∉ range f, α i = 0 ∨ x i = 0) :
    (A.map f).load c (α ∘ f) (x ∘ f) = A.load c α x := by
  let g := fun i => (α i * (A.fee i : ℂ)) • (A.port i).packet c.toRoom (x i)
  change ∑' i, g (f i) = ∑' i, g i
  refine hf.tsum_eq ?_
  intro i hi
  by_contra h
  apply hi
  rcases hz i h with he | he <;> simp [g, he, Port.packet_zero]

theorem weight_map (A : Board ι) (c : Caps) (hf : Injective f) {x : ι → VF}
    (hz : ∀ i ∉ range f, x i = 0) :
    (A.map f).weight c (x ∘ f) = A.weight c x :=
  A.load_map c hf (α := 1) fun i hi => .inr (hz i hi)

end

/-! ## Selecting a single bus and outlet -/

section

open Tile

variable {ι κ σ τ : Type} (A : Board ι) (c : Caps)

theorem load_single (i x) :
    A.load c (select id i) x = (A.fee i : ℂ) • (A.port i).packet c.toRoom (x i) := by
  unfold load
  rw [tsum_eq_single i]
  · simp [select]
  · intro j h
    simp [select, h]

/-- Extract at identical ports across boards. A direct definitional
equality check can be expensive even on `sum` and `.inl`. -/
theorem extract_congr {A : Board ι} {B : Board κ} {i j f g K L}
    (hf : A.fee i = B.fee j) (hp : A.port i = B.port j)
    (hr : K * A.rad i = L * B.rad j) (he : f = g) :
    A.extract K f i = B.extract L g j := by
  rw [extract, extract, hf, hp, hr, he]

variable [Finite ι] [Finite κ] (B : Board κ) (p : ι → σ) (q : κ → τ)

theorem load_inl (a x) :
    (A.sum B).load c (select (Sum.map p q) (.inl a)) x =
      A.load c (select p a) (x ∘ Sum.inl) := by
  classical
  let s := select (Sum.map p q) (.inl a)
  have hl : s ∘ Sum.inl = select p a := by funext i; simp [s, select]
  have hr : s ∘ Sum.inr = 0 := by funext i; simp [s, select]
  rw [load_sum, hl, hr, load_zero_mark, add_zero]

theorem load_inr (a x) :
    (A.sum B).load c (select (Sum.map p q) (.inr a)) x =
      B.load c (select q a) (x ∘ Sum.inr) := by
  classical
  let s := select (Sum.map p q) (.inr a)
  have hl : s ∘ Sum.inl = 0 := by funext i; simp [s, select]
  have hr : s ∘ Sum.inr = select q a := by funext i; simp [s, select]
  rw [load_sum, hl, hr, load_zero_mark, zero_add]

end

/-! ## Board cardinality -/

section

open scoped Finance

variable {ι κ : Type} {c : Caps} [c.Funds] [Finite ι] [Finite κ] {A : Board ι} {B : Board κ}

theorem Apart.card_of_layout (ha : A.Apart)
    (hh : ∀ i, c.V ^ (-0.667 : ℝ) ≤ (A.port i).h)
    (hr : ∀ i, 1 ≤ A.rad i)
    (hx : ∀ i, ‖(A.port i).center‖ ≤ c.L / 8) :
    (Nat.card ι : ℝ) ≤ c.V ^ 5 := by
  refine (ball_packing (fun i => (A.port i).center) (R := c.L) (r := c.V⁻¹)
    (by finance) (by finance) (fun i => ?_) (fun i j ne => ?_)).trans ?_
  · finance [hx i]
  · refine le_trans ?_ (ha i j ne).le
    finance [hh i, hh j, hr i, hr j]
  · rw [finrank_euclideanSpace_fin]
    finance

theorem Apart.card (ha : A.Apart) (hok : A.OK c) :
    (Nat.card ι : ℝ) ≤ c.V ^ 5 :=
  ha.card_of_layout (fun i => (hok.h i).1) (fun i => (hok.rad i).1) hok.center

theorem Apart.ok (ha : A.Apart)
    (hh : ∀ i, c.V ^ (-0.667 : ℝ) ≤ (A.port i).h ∧ (A.port i).h ≤ c.V ^ (-0.6666 : ℝ))
    (hr : ∀ i, 1 ≤ A.rad i ∧ A.rad i ≤ c.V ^ (0.00001 : ℝ))
    (hx : ∀ i, ‖(A.port i).center‖ ≤ c.L / 8)
    (hf : ∀ i, c.Q ^ (-2 : ℝ) ≤ A.fee i ∧ A.fee i ≤ c.V) :
    A.OK c :=
  ⟨hh, hr, hx, hf,
    (ha.card_of_layout (fun i => (hh i).1) (fun i => (hr i).1) hx).trans (by finance)⟩

omit [c.Funds] [Finite ι] [Finite κ] in
theorem OK.sum_of_card (ha : A.OK c) (hb : B.OK c)
    (hc : (Nat.card (ι ⊕ κ) : ℝ) ≤ c.V ^ 10) :
    (A.sum B).OK c where
  h := Sum.rec ha.h hb.h
  rad := Sum.rec ha.rad hb.rad
  center := Sum.rec ha.center hb.center
  fee := Sum.rec ha.fee hb.fee
  card := hc

theorem OK.sum (ha : A.OK c) (hb : B.OK c) (ha' : A.Apart) (hb' : B.Apart) :
    (A.sum B).OK c :=
  ha.sum_of_card hb (by rw [Nat.card_sum, Nat.cast_add]; finance [ha'.card ha, hb'.card hb])

end

/-! ## Loading boards

For `h : A.OK c`:

* `h.loose` gives looser scalar bounds; compatible also
  with widening radii a bit (`h.widen`).
* Assembly estimates on such a board: `h.loose.well`
  (regularity and solenoidality), `sup_load`, `load_add`, etc.
  Pointwise holomorphy/real tests: `test_load`.

Almost all estimates here work without mutual separation.
-/

section

open SDK
open scoped Finance

variable {ι : Type} {A : Board ι} {c : Caps} {K D W : ℝ}

/-- Like `OK`, also after modest changes of radii. -/
structure Loose (A : Board ι) (c : Caps) : Prop where
  h (i) : c.V ^ (-0.667 : ℝ) ≤ (A.port i).h ∧ (A.port i).h ≤ c.V ^ (-0.6666 : ℝ)
  rad (i) : 0 < A.rad i ∧ A.rad i ≤ 20 * c.V ^ (0.00001 : ℝ)
  center (i) : ‖(A.port i).center‖ ≤ c.L / 8
  fee (i) : c.Q ^ (-2 : ℝ) ≤ A.fee i ∧ A.fee i ≤ c.V
  card : (Nat.card ι : ℝ) ≤ c.V ^ 10

theorem grow_one (A : Board ι) : A.grow 1 = A := by
  cases A; simp [grow]

theorem OK.widen (h : A.OK c) (hK : 0 < K) (hK' : K ≤ 20) : (A.grow K).Loose c where
  h := h.h
  center := h.center
  fee := h.fee
  card := h.card
  rad i :=
    have hr : 0 < A.rad i := zero_lt_one.trans_le (h.rad i).1
    ⟨mul_pos hK hr, mul_le_mul hK' (h.rad i).2 hr.le (by norm_num)⟩

theorem OK.loose (h : A.OK c) : A.Loose c :=
  A.grow_one ▸ h.widen zero_lt_one (by norm_num)

/-- Auxiliary cell to use the `Cell.pack` API. -/
abbrev sample (A : Board ι) (c : Caps) (i : ι) : Cell :=
  { c.cell c.E0 with h := (A.port i).h }

namespace Loose

variable (l : A.Loose c) {x y : ι → VF}
include l

theorem has_grow (hK : 1 ≤ K) (hx : A.Has x) : (A.grow K).Has x :=
  fun i => (hx i).mono (le_mul_of_one_le_left (l.rad i).1.le hK)

variable [c.Funds]

theorem h_pos (i) : 0 < (A.port i).h := by pay [l.h i]

omit [c.Funds] in
theorem fee_pos (i) : 0 < A.fee i := by finance [l.fee i]

theorem fits_wide (i) :
    (A.sample c i).Fits (A.port i).center (20 * A.rad i) where
  L_pos := by change 0 < c.L; pay []
  h_pos := l.h_pos i
  small := by
    change ‖(A.port i).center‖ + (A.port i).h * _ < c.L / 2
    pay [l.center i, l.h i, l.rad i]

theorem fits (i) :
    (A.sample c i).Fits (A.port i).center (A.rad i) :=
  (l.fits_wide i).mono (le_mul_of_one_le_left (l.rad i).1.le (by norm_num))

theorem well_isPacket (i) {f} (hf : IsPacket (A.rad i) f) :
    WellField c.L ((A.port i).packet c.toRoom f) :=
  (l.fits i).pack_field hf

theorem test_isPacket (i) {m f} (hf : ∀ z ∈ disk, IsPacket (A.rad i) (f z))
    (ht : TestVF m f) :
    TestVF m (fun z => (A.port i).packet c.toRoom (f z)) := by
  intro x u
  obtain ⟨y, hy⟩ := (l.fits i).select x
  exact Test.congr (ht y u) fun z hz => congrArg (fun a : C3 => a u) (hy (hf z hz).supp)

variable [Finite ι]

theorem load_add (hx : A.Has x) (hy : A.Has y) (α) :
    A.load c α (x + y) = A.load c α x + A.load c α y := by
  let := Fintype.ofFinite ι
  rw [load_eq, load_eq, load_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Port.packet_add (by pay []) (l.h_pos i) (hx i).compact (hy i).compact,
    smul_add]

theorem load_sub (hx : A.Has x) (hy : A.Has y) (α) :
    A.load c α (x - y) = A.load c α x - A.load c α y := by
  rw [eq_sub_iff_add_eq, ← l.load_add (hx.sub hy) hy, sub_add_cancel]

theorem well (hx : A.Has x) (α) : WellField c.L (A.load c α x) := by
  let := Fintype.ofFinite ι
  rw [load_eq]
  exact WellField.sum (fun i _ => (l.well_isPacket i (hx i)).smul _)

theorem test_load {m} {x : ℂ → ι → VF} {α : ℂ → ι → ℂ}
    (hx : ∀ z ∈ disk, A.Has (x z))
    (hα : ∀ i, Test m (fun z => α z i)) (ht : ∀ i, TestVF m (fun z => x z i)) :
    TestVF m (fun z => A.load c (α z) (x z)) := by
  let := Fintype.ofFinite ι
  simp_rw [load_eq]
  exact TestVF.sum _ fun i _ =>
    (l.test_isPacket i (fun z hz => hx z hz i) (ht i)).smul ((hα i).mul (Test.real _))

theorem sup_load {α : ι → ℂ} (hx : A.Has x) (hD : 0 ≤ D) (hb : ∀ i, SupLe (x i) D)
    (hα : ∀ i, ‖α i‖ * A.fee i ≤ W) (hW : 0 ≤ W) :
    SupLe (A.load c α x) (c.V ^ 10 * W * D) := by
  let := Fintype.ofFinite ι
  rw [load_eq]
  refine (SupLe.sum (C := fun _ => W * D) fun i _ => ?_).mono ?_
  · refine (((l.fits i).sup_pack (hx i).supp (hb i)).smul _).mono ?_
    rw [norm_mul, Complex.norm_of_nonneg (l.fee_pos i).le]
    exact mul_le_mul_of_nonneg_right (hα i) hD
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_assoc]
    exact mul_le_mul_of_nonneg_right l.card (mul_nonneg hW hD)

theorem sup_weight (hx : A.Has x) (hD : 0 ≤ D) (hb : ∀ i, SupLe (x i) D) :
    SupLe (A.weight c x) (c.V ^ 11 * D) := by
  rw [pow_succ]
  exact l.sup_load hx hD hb (fun i => by simpa using (l.fee i).2) (by pay [])

theorem sup_weight_sub (hx : A.Has x) (hy : A.Has y) (hD : 0 ≤ D)
    (hb : ∀ i, SupLe (x i - y i) D) : SupLe (A.weight c x - A.weight c y) (c.V ^ 11 * D) := by
  rw [weight, weight, ← l.load_sub hx hy]
  exact l.sup_weight (hx.sub hy) hD hb

end Loose

end

end VorticityPreparation.LocalizedVorticity.Board

end

end OAI.MathematicalPhysics.NavierStokes
