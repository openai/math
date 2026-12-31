module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum

/-!
# Basic operations on absolute costs (V.D1.1)

See `Tariff` in `PacketDefs`. Use dot notation on `Cost`, `FieldCost` and
`SliceCost` proofs. For a deterministic ℓ² cost use `Tariff.basic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Micro

variable [Freq] {b : Budget} {A B : Hy ℝ}
variable {I J X Y : Hy Type}

/-! ## Tiny errors in ℓ² -/

theorem tiny_iff_little : Tiny A ↔ A ≺₀[poly] 1 :=
  ⟨fun h => Or.inr h, fun h => h.elim Tiny.of_zero id⟩

namespace Dust

variable {x : Family (Arr X)}

theorem tiny_norm (h : Dust x) : Tiny (wnorm 1 x) :=
  tiny_iff_little.mpr h.norm

/-- Pay with any tame envelope, any budget. -/
theorem pay (h : Dust x) (hA : Tame A) : OBall b 1 x A :=
  RBall.iff.mpr ⟨h.fits, b.of_bound (h.tiny_norm.rel hA).strict.bound⟩

theorem of_fits_norm (h : Ev (Fits 1 x)) (h' : Tiny (wnorm 1 x)) : Dust x :=
  RBall.iff.mpr ⟨h, tiny_iff_little.mp h'⟩

theorem of_ball (h : Ev (Ball 1 x A)) (h' : Tiny A) : Dust x :=
  ⟨_, h, tiny_iff_little.mp h'⟩

theorem of_oball (h : OBall poly 1 x A) (h' : Tiny A) : Dust x :=
  h.trans_rel (tiny_iff_little.mp h')

theorem of_all (h : ∀ C : Hy ℝ, Tame C → OBall subpow 1 x C) : Dust x := by
  have h₁ := h 1 Tame.one
  apply of_fits_norm h₁.fits
  rcases tame_or_tiny ((h₁.mono subpow_le_poly).norm) with ht | ht
  · have h₂ := (h _ (ht.div Freq.tame)).norm
    change wnorm 1 x ≲ₛ wnorm 1 x / Freq.N at h₂
    fgrow [h₂, ht.nz, Freq.large]
  · exact ht

theorem hsum_poly [Testable J] {s : Family (Finset J)} {f : Family (J → Arr X)}
    (hs : ↑s.card ≲[poly] 1) (h : ∀ j : Family J, Ev (j ∈ s) → Dust (f j)) :
    Dust (∑ j ∈ s, f j) :=
  (RBall.hsum_const h).trans (by simpa only [mul_one] using hs)

end Dust

namespace Tariff

variable {t : Tariff b I}

variable {c : Hy ℂ} {r : Hy ℝ}

/-! ## Unit cost -/

section Arrays

variable {f g : Family (I → Arr X)} {T : Family (Op X Y)}

omit [Freq] in
private theorem op_id : OBd (I := X) (J := X) b 1 1 LinearMap.id 1 :=
  .of_ball (.of_forall Bd.id)

namespace Accept

theorem zero : t.Accept (X := X) 0 :=
  t.free fun _ => RBall.zero

theorem congr (h : t.Accept f) (he : Ev (f = g)) : t.Accept g :=
  t.congr h he

theorem map (h : t.Accept f) (hT : OBd b 1 1 T 1) :
    t.Accept (fun i => T (f i)) :=
  t.map h hT

theorem smul (h : t.Accept f) (hc : ‖c‖ ≲[b] 1) :
    t.Accept (c • f) :=
  h.map ((op_id.smul hc).trans (by simp only [mul_one]; exact .refl _))

theorem rsmul (h : t.Accept f) (hr : r ≲[b] 1) :
    t.Accept (r • f) :=
  h.map ((op_id.rsmul hr).trans (by simp only [mul_one]; exact .refl _))

theorem neg (h : t.Accept f) : t.Accept (-f) :=
  h.map op_id.neg

/-- Hyperfinite nonnegative weighted sum with bounded total weight. -/
theorem weighted [Testable J] {s : Family (Finset J)}
    {f : Family (J → I → Arr X)} {w : Family (J → ℝ)}
    (hw : Ev (∀ j ∈ s, 0 ≤ w j))
    (hS : (∑ j ∈ s, w j) ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.Accept (f j)) :
    t.Accept (∑ j ∈ s, w j • f j) := by
  let D : Hy ℝ := 1 + ∑ j ∈ s, w j
  have bd : D ≲[b] 1 := by unfold D; fgrow [hS]
  have pos : Ev (0 < D) :=
    hw.mono fun hw => add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hw)
  refine ((t.convex f s (fun j => D⁻¹ * w j) ?_ ?_ h).rsmul bd).congr ?_
  · filter_upwards [pos, hw] with i hd hw
    exact fun j hj => mul_nonneg (inv_nonneg.mpr hd.le) (hw j hj)
  · filter_upwards [pos] with i hd
    rw [← Finset.mul_sum, inv_mul_le_iff₀ hd, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  · filter_upwards [pos] with i hd
    simp only [Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hd.ne']

theorem hsum [Testable J] {s : Family (Finset J)} {f : Family (J → I → Arr X)}
    (hs : ↑s.card ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.Accept (f j)) :
    t.Accept (∑ j ∈ s, f j) := by
  simpa only [one_smul] using weighted (w := fun _ => 1)
    (.of_forall fun _ _ => zero_le_one)
    (by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hs) h

theorem add (hf : t.Accept f) (hg : t.Accept g) :
    t.Accept (f + g) := by
  let h : Family (Bool → I → Arr X) := fun j => if j then f else g
  have ha : t.Accept (∑ j, h j) := by
    apply hsum (by fgrow [])
    intro j _
    by_cases hj : Ev (j = true)
    · exact hf.congr (hj.mono fun hj => (ite_eq_left hj).symm)
    · exact hg.congr ((ev_not.mpr hj).mono fun hj => (ite_eq_right hj).symm)
  simpa only [Fintype.sum_bool, h, ite_eq_left, Bool.false_eq_true, ite_false] using ha

theorem sub (hf : t.Accept f) (hg : t.Accept g) :
    t.Accept (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Accept

/-! ## Cost -/

theorem cost_one : t.Cost f 1 ↔ t.Accept f := by
  simp only [Cost, inv_one, one_smul]
  exact and_iff_right (.of_forall one_ne_zero)

namespace Cost

theorem nz (h : t.Cost f A) : Ev (A ≠ 0) := h.1

theorem zero (hA : Ev (A ≠ 0)) : t.Cost (X := X) 0 A :=
  ⟨hA, by simp only [smul_zero]; exact .zero⟩

theorem congr (h : t.Cost f A) (he : Ev (f = g)) :
    t.Cost g A :=
  ⟨h.nz, h.2.congr (he.mono fun he => congrArg _ he)⟩

theorem add (hf : t.Cost f A) (hg : t.Cost g A) :
    t.Cost (f + g) A :=
  ⟨hf.nz, by simpa only [smul_add] using hf.2.add hg.2⟩

theorem neg (h : t.Cost f A) : t.Cost (-f) A :=
  ⟨h.nz, by simpa only [smul_neg] using h.2.neg⟩

theorem sub (hf : t.Cost f A) (hg : t.Cost g A) :
    t.Cost (f - g) A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem star (h : t.Cost f A) (ht : t.IsReal) : t.Cost (star f) A :=
  ⟨h.nz, (ht h.2).congr (.of_forall (funext fun i => funext fun x =>
    star_smul A⁻¹ (f i x)))⟩

theorem trans (h : t.Cost f A) (hAB : A ≲[b] B) :
    t.Cost f B := by
  have nz := hAB.nz h.nz
  have h₁ : B⁻¹ * A ≲[b] 1 := by fgrow [hAB]
  refine ⟨nz, (h.2.rsmul h₁).congr ?_⟩
  filter_upwards [h.nz] with i h
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem free (hA : Tame A) (hd : ∀ i : Family I, Dust (f i)) :
    t.Cost f A := by
  refine ⟨hA.nz, t.free fun i => ?_⟩
  simpa only [Pi.smul_apply, mul_one] using RBall.rsmul (hd i) hA.inv.1

theorem of_dust (hf : t.Cost f A) (hA : Tame A)
    (hd : ∀ i : Family I, Dust (g i - f i)) :
    t.Cost g A := by
  simpa only [sub_add_cancel] using (free (f := g - f) hA hd).add hf

theorem map (h : t.Cost f A) (hT : OBd b 1 1 T B) (hB : Ev (B ≠ 0)) :
    t.Cost (fun i => T (f i)) (B * A) := by
  have bd : OBd b 1 1 (B⁻¹ • T) 1 :=
    (hT.rsmul (.refl _)).trans (by fgrow [hB])
  refine ⟨by fgrow [hB, h.nz], (h.2.map bd).congr ?_⟩
  apply Ev.of_forall
  intro
  funext i
  simp only [LinearMap.smul_apply, Pi.smul_apply, LinearMap.map_smul_of_tower,
    smul_smul, mul_inv]

theorem map₁ (h : t.Cost f A) (hT : OBd b 1 1 T 1) :
    t.Cost (fun i => T (f i)) A := by
  simpa only [one_mul] using h.map hT (.of_forall one_ne_zero)

theorem smul (h : t.Cost f A) (hc : ‖c‖ ≲[b] B) (hB : Ev (B ≠ 0)) :
    t.Cost (c • f) (B * A) :=
  h.map ((op_id.smul hc).trans (by simp only [mul_one]; exact .refl _)) hB

theorem smul₁ (h : t.Cost f A) (hc : ‖c‖ ≲[b] 1) : t.Cost (c • f) A :=
  h.map₁ ((op_id.smul hc).trans (by simp only [mul_one]; exact .refl _))

theorem rsmul (h : t.Cost f A) (hr : r ≲[b] B) (hB : Ev (B ≠ 0)) :
    t.Cost (r • f) (B * A) :=
  h.map ((op_id.rsmul hr).trans (by simp only [mul_one]; exact .refl _)) hB

theorem rsmul₁ (h : t.Cost f A) (hr : r ≲[b] 1) : t.Cost (r • f) A :=
  h.map₁ ((op_id.rsmul hr).trans (by simp only [mul_one]; exact .refl _))

theorem to_abs (h : t.Cost f A) : t.Cost f |A| :=
  h.trans (b.of_bound (abs_same _).2)

/-- Triangle inequality for internal sums.
`A` is a nonzero envelope for the sum of absolute costs. -/
theorem hsum [Testable J] {s : Family (Finset J)} {f : Family (J → I → Arr X)}
    {w : Family (J → ℝ)} (hA : Ev (A ≠ 0))
    (hS : (∑ j ∈ s, |w j|) ≲[b] A)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.Cost (f j) (w j)) :
    t.Cost (∑ j ∈ s, f j) A := by
  suffices t.Cost (∑ j ∈ s, f j) |A| from
    this.trans (b.of_bound (abs_same _).1)
  have hs : (∑ j ∈ s, |A|⁻¹ * |w j|) ≲[b] 1 := by
    simp only [← Finset.mul_sum]
    fgrow [hS]
  refine ⟨by fgrow [hA], (Accept.weighted (f := fun j => |w j|⁻¹ • f j)
    (.of_forall fun _ _ => mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))
    hs (fun j hj => (h j hj).to_abs.2)).congr ?_⟩
  have nz : Ev (∀ j ∈ s, |w j| ≠ 0) :=
    Testable.ev_all fun j => ev_imp.mpr fun hj => (h j hj).to_abs.nz
  filter_upwards [nz] with i nz
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (nz j hj), mul_one]

theorem hsum₁ [Testable J] {s : Family (Finset J)} {f : Family (J → I → Arr X)}
    (hA : Ev (A ≠ 0)) (hs : ↑s.card ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.Cost (f j) A) :
    t.Cost (∑ j ∈ s, f j) A :=
  ⟨hA, by
    simpa only [Finset.smul_sum] using
      Accept.hsum (f := fun j => A⁻¹ • f j) hs (fun j hj => (h j hj).2)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Family (ι → I → Arr X)}
    (hA : Ev (A ≠ 0)) (h : ∀ j ∈ s, t.Cost (f j) A) :
    t.Cost (∑ j ∈ s, f j) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero hA
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Cost

end Arrays

/-! ## Costs on fields -/

variable {n : ℕ} {ι : Type}

namespace FieldCost

variable {f g : Family (I → V n → ι → ℂ)}

theorem cost (h : t.FieldCost f A) :
    t.Cost (fun i => vanalyze (f i)) A := h

theorem nz (h : t.FieldCost f A) : Ev (A ≠ 0) := h.1

theorem trans (h : t.FieldCost f A) (hAB : A ≲[b] B) :
    t.FieldCost f B :=
  h.cost.trans hAB

theorem congr (h : t.FieldCost f A) (he : Ev (f = g)) :
    t.FieldCost g A :=
  h.cost.congr (he.mono fun he => funext fun i => congrArg _ (congrFun he i))

theorem zero (hA : Ev (A ≠ 0)) : t.FieldCost (n := n) (ι := ι) 0 A :=
  (Cost.zero hA).congr (.of_forall (funext fun _ => vanalyze.map_zero.symm))

theorem add (hf : t.FieldCost f A) (hg : t.FieldCost g A) :
    t.FieldCost (f + g) A :=
  (hf.cost.add hg.cost).congr (.of_forall (funext fun _ => (map_add vanalyze _ _).symm))

theorem neg (h : t.FieldCost f A) : t.FieldCost (-f) A :=
  h.cost.neg.congr (.of_forall (funext fun _ => (map_neg vanalyze _).symm))

theorem sub (hf : t.FieldCost f A) (hg : t.FieldCost g A) :
    t.FieldCost (f - g) A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul (h : t.FieldCost f A) (hc : ‖c‖ ≲[b] B) (hB : Ev (B ≠ 0)) :
    t.FieldCost (c • f) (B * A) :=
  (h.cost.smul hc hB).congr (.of_forall (funext fun _ => (map_smul vanalyze _ _).symm))

theorem smul₁ (h : t.FieldCost f A) (hc : ‖c‖ ≲[b] 1) :
    t.FieldCost (c • f) A := by
  simpa only [one_mul] using h.smul hc (.of_forall one_ne_zero)

theorem rsmul (h : t.FieldCost f A) (hr : r ≲[b] B) (hB : Ev (B ≠ 0)) :
    t.FieldCost (r • f) (B * A) :=
  (h.cost.rsmul hr hB).congr
    (.of_forall (funext fun _ => (vanalyze.map_smul_of_tower r _).symm))

theorem rsmul₁ (h : t.FieldCost f A) (hr : r ≲[b] 1) :
    t.FieldCost (r • f) A := by
  simpa only [one_mul] using h.rsmul hr (.of_forall one_ne_zero)

omit [Freq] in
private theorem sum_eq {K : Type*} {U : Type} (s : Finset K)
    (f : K → U → V n → ι → ℂ) :
    (∑ j ∈ s, fun i => vanalyze (f j i)) =
      fun i => vanalyze ((∑ j ∈ s, f j) i) := by
  funext i
  simp only [Finset.sum_apply, map_sum]

theorem hsum [Testable J] {s : Family (Finset J)}
    {f : Family (J → I → V n → ι → ℂ)}
    {w : Family (J → ℝ)} (hA : Ev (A ≠ 0))
    (hS : (∑ j ∈ s, |w j|) ≲[b] A)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.FieldCost (f j) (w j)) :
    t.FieldCost (∑ j ∈ s, f j) A :=
  (Cost.hsum (f := fun j i => vanalyze (f j i)) hA hS h).congr
    (.of_forall (sum_eq _ _))

theorem hsum₁ [Testable J] {s : Family (Finset J)}
    {f : Family (J → I → V n → ι → ℂ)}
    (hA : Ev (A ≠ 0)) (hs : ↑s.card ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.FieldCost (f j) A) :
    t.FieldCost (∑ j ∈ s, f j) A :=
  (Cost.hsum₁ (f := fun j i => vanalyze (f j i)) hA hs h).congr
    (.of_forall (sum_eq _ _))

theorem sum {K : Type*} {s : Finset K}
    {f : Family (K → I → V n → ι → ℂ)}
    (hA : Ev (A ≠ 0)) (h : ∀ j ∈ s, t.FieldCost (f j) A) :
    t.FieldCost (∑ j ∈ s, f j) A :=
  (Cost.sum (f := fun j i => vanalyze (f j i)) hA h).congr
    (.of_forall (sum_eq _ _))

end FieldCost

namespace SliceCost

variable {f g : Family (I → V (n + 1) → ι → ℂ)}

theorem nz (h : t.SliceCost f A) : Ev (A ≠ 0) := (h 0).nz

theorem trans (h : t.SliceCost f A) (hAB : A ≲[b] B) :
    t.SliceCost f B := fun s => (h s).trans hAB

theorem congr (h : t.SliceCost f A) (he : Ev (f = g)) :
    t.SliceCost g A := by
  intro s
  apply (h s).congr
  filter_upwards [he] with i he
  rw [he]

theorem zero (hA : Ev (A ≠ 0)) : t.SliceCost (n := n) (ι := ι) 0 A :=
  fun _ => FieldCost.zero hA

theorem add (hf : t.SliceCost f A) (hg : t.SliceCost g A) :
    t.SliceCost (f + g) A := fun s => (hf s).add (hg s)

theorem neg (h : t.SliceCost f A) : t.SliceCost (-f) A := fun s => (h s).neg

theorem sub (hf : t.SliceCost f A) (hg : t.SliceCost g A) :
    t.SliceCost (f - g) A := fun s => (hf s).sub (hg s)

theorem smul (h : t.SliceCost f A) (hc : ‖c‖ ≲[b] B) (hB : Ev (B ≠ 0)) :
    t.SliceCost (c • f) (B * A) := fun s => (h s).smul hc hB

theorem smul₁ (h : t.SliceCost f A) (hc : ‖c‖ ≲[b] 1) :
    t.SliceCost (c • f) A := fun s => (h s).smul₁ hc

theorem rsmul (h : t.SliceCost f A) (hr : r ≲[b] B) (hB : Ev (B ≠ 0)) :
    t.SliceCost (r • f) (B * A) := fun s => (h s).rsmul hr hB

theorem rsmul₁ (h : t.SliceCost f A) (hr : r ≲[b] 1) :
    t.SliceCost (r • f) A := fun s => (h s).rsmul₁ hr

omit [Freq] in
private theorem sum_eq {K : Type*} {U : Type} (s : Finset K)
    (f : K → U → V (n + 1) → ι → ℂ) (u : ℝ) :
    (∑ j ∈ s, fun i x => f j i (tx u x)) =
      fun i x => (∑ j ∈ s, f j) i (tx u x) := by
  funext i x
  simp only [Finset.sum_apply]

theorem hsum [Testable J] {s : Family (Finset J)}
    {f : Family (J → I → V (n + 1) → ι → ℂ)}
    {w : Family (J → ℝ)} (hA : Ev (A ≠ 0))
    (hS : (∑ j ∈ s, |w j|) ≲[b] A)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.SliceCost (f j) (w j)) :
    t.SliceCost (∑ j ∈ s, f j) A := fun u =>
  (FieldCost.hsum (f := fun j i x => f j i (tx u x)) hA hS (fun j hj => h j hj u)).congr
    (.of_forall (sum_eq _ _ _))

theorem hsum₁ [Testable J] {s : Family (Finset J)}
    {f : Family (J → I → V (n + 1) → ι → ℂ)}
    (hA : Ev (A ≠ 0)) (hs : ↑s.card ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.SliceCost (f j) A) :
    t.SliceCost (∑ j ∈ s, f j) A := fun u =>
  (FieldCost.hsum₁ (f := fun j i x => f j i (tx u x)) hA hs (fun j hj => h j hj u)).congr
    (.of_forall (sum_eq _ _ _))

theorem sum {K : Type*} {s : Finset K}
    {f : Family (K → I → V (n + 1) → ι → ℂ)}
    (hA : Ev (A ≠ 0)) (h : ∀ j ∈ s, t.SliceCost (f j) A) :
    t.SliceCost (∑ j ∈ s, f j) A := fun u =>
  (FieldCost.sum (f := fun j i x => f j i (tx u x)) hA (fun j hj => h j hj u)).congr
    (.of_forall (sum_eq _ _ _))

end SliceCost

/-! ## Deterministic ℓ² tariff -/

/-- The basic ℓ² tariff: a bound uniformly for each index. -/
def basic (b : Budget) (I : Hy Type) : Tariff b I where
  Accept f := ∀ i : Family I, OBall b 1 (f i) 1
  free h i := (h i).pay Tame.one
  congr h he i := (h i).congr (he.mono fun he => congrFun he _)
  map h hT i := hT.ap_one (h i)
  convex f s w hn hw h i := by
    simp only [Finset.sum_apply, Pi.smul_apply]
    have bd : (∑ j ∈ s, |w j|) ≲[b] 1 := by
      have eq : Ev ((∑ j ∈ s, |w j|) = ∑ j ∈ s, w j) :=
        hn.mono fun hn => Finset.sum_congr rfl fun _ hj => abs_of_nonneg (hn _ hj)
      have nn : Ev (0 ≤ ∑ j ∈ s, w j) :=
        hn.mono fun hn => Finset.sum_nonneg hn
      fgrow [nn, hw, eq]
    refine (RBall.hsum ?_).trans bd
    intro j hj
    simpa only [mul_one] using (h j hj i).rsmul (Budget.Bound.refl (w j))

theorem isReal_basic : (basic b I).IsReal := by
  intro X f h i
  obtain ⟨a, ha, h⟩ := h i
  exact ⟨a, ha.mono (fun ha => ha.of_le fun _ => le_of_eq (norm_star _)), h⟩

theorem cost_basic {f : Family (I → Arr X)} :
    (basic b I).Cost f A ↔
      Ev (A ≠ 0) ∧ ∀ i : Family I, OBall b 1 (f i) A := by
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun i => ?_⟩
    have hi := (h i).rsmul (Budget.Bound.refl A)
    simp only [Pi.smul_apply, mul_one] at hi
    exact hi.congr (hA.mono fun hA => smul_inv_smul₀ hA _)
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun i => ((h i).rsmul (.refl _)).trans (by fgrow [hA])⟩

theorem fieldCost_basic {f : Family (I → V n → ι → ℂ)} :
    (basic b I).FieldCost f A ↔
      Ev (A ≠ 0) ∧ ∀ i : Family I, OBall b 1 (vanalyze (f i)) A :=
  cost_basic

theorem sliceCost_basic {f : Family (I → V (n + 1) → ι → ℂ)} :
    (basic b I).SliceCost f A ↔
      Ev (A ≠ 0) ∧ ∀ (s : Hy ℝ) (i : Family I),
        OBall b 1 (vanalyze (fun x => f i (tx s x))) A :=
  ⟨fun h => ⟨h.nz, fun s => (fieldCost_basic.mp (h s)).2⟩,
   fun h s => fieldCost_basic.mpr ⟨h.1, h.2 s⟩⟩

/-! ## Transporting tariffs -/

/-- A tariff works just as well for a narrower budget. -/
def narrow (t : Tariff b I) {b' : Budget} (hb : b' ≤ b) : Tariff b' I where
  Accept := t.Accept
  free := t.free
  congr := t.congr
  map h hT := t.map h (hT.mono hb)
  convex := t.convex

section

/-- Charge according to a reindexed family. -/
def pull (t : Tariff b I) (φ : Family (I → J)) : Tariff b J where
  Accept f := t.Accept (fun i => f (φ i))
  free h := t.free (fun i => h (φ i))
  congr h he := t.congr h (he.mono fun he => funext fun _ => congrFun he _)
  map h hT := t.map h hT
  convex f s w hn hw h := by
    refine t.congr (t.convex (fun j i => f j (φ i)) s w hn hw h) ?_
    apply Ev.of_forall
    intro
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]

variable {φ : Family (I → J)}

theorem cost_pull {f : Family (J → Arr X)} :
    (t.pull φ).Cost f A ↔ t.Cost (fun i => f (φ i)) A :=
  .rfl

theorem fieldCost_pull {f : Family (J → V n → ι → ℂ)} :
    (t.pull φ).FieldCost f A ↔ t.FieldCost (fun i => f (φ i)) A :=
  .rfl

theorem sliceCost_pull {f : Family (J → V (n + 1) → ι → ℂ)} :
    (t.pull φ).SliceCost f A ↔ t.SliceCost (fun i => f (φ i)) A :=
  .rfl

theorem IsReal.pull (ht : t.IsReal) : (t.pull φ).IsReal :=
  fun h => ht h

end

section

variable {K : Hy Type} [Testable K]

/-- Charge via a sum of reindexed families (e.g., a trace). -/
def pullSum (t : Tariff b I) (s : Family (Finset K))
    (φ : Family (I → K → J)) (hs : ↑s.card ≲[poly] 1) : Tariff b J where
  Accept f := t.Accept (fun i => ∑ k ∈ s, f (φ i k))
  free h := t.free (fun i => Dust.hsum_poly hs fun k _ => h (φ i k))
  congr h he := t.congr h (he.mono fun he =>
    funext fun _ => Finset.sum_congr rfl fun _ _ => congrFun he _)
  map h hT := t.congr (t.map h hT) (.of_forall (funext fun _ => map_sum _ _ _))
  convex f s' w hn hw h := by
    refine t.congr (t.convex (fun j i => ∑ k ∈ s, f j (φ i k)) s' w hn hw h) ?_
    apply Ev.of_forall
    intro
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_comm

variable {s : Family (Finset K)} {φ : Family (I → K → J)} {hs : ↑s.card ≲[poly] 1}

theorem cost_pullSum {f : Family (J → Arr X)} :
    (t.pullSum s φ hs).Cost f A ↔
      t.Cost (fun i => ∑ k ∈ s, f (φ i k)) A := by
  unfold Cost
  apply and_congr_right
  intro _
  change t.Accept (fun i => ∑ k ∈ s, A⁻¹ • f (φ i k)) ↔
    t.Accept (fun i => A⁻¹ • ∑ k ∈ s, f (φ i k))
  simp only [Finset.smul_sum]

theorem fieldCost_pullSum {f : Family (J → V n → ι → ℂ)} :
    (t.pullSum s φ hs).FieldCost f A ↔
      t.FieldCost (fun i => ∑ k ∈ s, f (φ i k)) A := by
  simp only [FieldCost, cost_pullSum, map_sum]

theorem sliceCost_pullSum {f : Family (J → V (n + 1) → ι → ℂ)} :
    (t.pullSum s φ hs).SliceCost f A ↔
      t.SliceCost (fun i => ∑ k ∈ s, f (φ i k)) A := by
  unfold SliceCost
  refine forall_congr' fun u => fieldCost_pullSum.trans ?_
  have he : Ev ((fun i => ∑ k ∈ s, fun x => f (φ i k) (tx u x)) =
      fun i x => (∑ k ∈ s, f (φ i k)) (tx u x)) := by
    apply Ev.of_forall
    intro
    funext i x
    simp only [Finset.sum_apply]
  exact ⟨fun h => h.congr he, fun h => h.congr (he.mono Eq.symm)⟩

theorem IsReal.pullSum (ht : t.IsReal) : (t.pullSum s φ hs).IsReal := by
  intro X f h
  refine t.congr (ht h) ?_
  exact .of_forall (funext fun _ => star_sum _ _)

end

/-! ## Conjugating a tariff -/

section
variable {X Y : Type}

omit [Freq] in
private theorem ball_star {w : Wt X} {x : Arr X} {r : ℝ} (h : Ball w x r) :
    Ball w (star x) r :=
  h.of_le fun _ => le_of_eq (norm_star _)

def twistOp (T : Op X Y) : Op X Y where
  toFun x := star (T (star x))
  map_add' _ _ := by rw [star_add, map_add, star_add]
  map_smul' _ _ := by rw [star_smul, map_smul, star_smul, star_star]; rfl

omit [Freq] in
theorem bd_twistOp {w : Wt X} {z : Wt Y} {T : Op X Y} {r : ℝ} (h : Bd w z T r) :
    Bd w z (twistOp T) r :=
  ⟨h.nonneg, fun hx => ball_star (h.ap (ball_star hx))⟩

end

def twist (t : Tariff b I) : Tariff b I where
  Accept f := t.Accept (star f)
  free h := t.free fun i => by
    obtain ⟨a, ha, h⟩ := h i
    exact ⟨a, ha.mono ball_star, h⟩
  congr h he := t.congr h (he.mono (congrArg star))
  map {X Y f T} h hT := by
    obtain ⟨a, ha, hT⟩ := hT
    have hT' : OBd b 1 1 (twistOp T) 1 := ⟨a, ha.mono bd_twistOp, hT⟩
    refine t.congr (t.map h hT') ?_
    apply Ev.of_forall
    intro
    funext i
    change star (T (star (star (f i)))) = star (T (f i))
    rw [star_star]
  convex f s w hn hw h := by
    refine t.congr (t.convex (star f) s w hn hw h) ?_
    apply Ev.of_forall
    intro
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul]
    rfl

theorem cost_twist {f : Family (I → Arr X)} :
    t.twist.Cost f A ↔ t.Cost (star f) A := by
  change (Ev (A ≠ 0) ∧ t.Accept (star (A⁻¹ • f))) ↔ _
  simp only [star_smul, star_trivial]
  rfl

end Tariff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
