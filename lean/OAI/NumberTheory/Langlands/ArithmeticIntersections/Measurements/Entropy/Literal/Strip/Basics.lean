module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Convex stripping along a filter of scales, for Literal measurements:K.

We use prices depending on both scale and motion parameters, extended to
all real inputs. Suppose on the scales-only subspace the sublinear cold
price has a supporting plane `m` making asymptotically perfect contact
along some filter `F`. The key point is to ask also for perfect contact
under *fixed offsets of the scale parameters*. Then the stripped
remainder is an infimum across this subspace; this also works for warm
prices. See `Flat`, `Flat.run_step`. This version of perfect contact is
easy to compose in series (`Flat.prod`).

`Duo.squeeze` gives the behavior in many directions with opposite prices.
In particular, the lower bound using negative motions may be computed at
reduced prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology

namespace Strip

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

structure Cold (C : X → ℝ) : Prop where
  smul (x) {t : ℝ} : 0 ≤ t → C (t • x) = t * C x
  add (x y) : C (x + y) ≤ C x + C y

/-- Warm increments bounded by the cold price of the step. -/
def Warmth (C H : X → ℝ) : Prop := ∀ x y, H (x + y) ≤ H x + C y

/-- Lower boundedness in scale directions after stripping. -/
def Funded (H : X → ℝ) (i : Y →ₗ[ℝ] X) (m : Y →ₗ[ℝ] ℝ) : Prop :=
  ∃ b, ∀ y, b + m y ≤ H (i y)

/-- A flattening plane for the scales-only cold price C. -/
structure Flat (C : Y → ℝ) (m : Y →ₗ[ℝ] ℝ) (F : Filter Y) : Prop where
  lower (y) : m y ≤ C y
  run (x) : Tendsto (fun y ↦ C (y + x) - m y) F (𝓝 (m x))

def shave (H : X → ℝ) (i : Y →ₗ[ℝ] X) (m : Y →ₗ[ℝ] ℝ) (x : X) : ℝ :=
  ⨅ y, H (i y + x) - m y

variable {C H : X → ℝ} {i : Y →ₗ[ℝ] X} {m : Y →ₗ[ℝ] ℝ} {F : Filter Y}

lemma Cold.zero (h : Cold C) : C 0 = 0 := by simpa using h.smul 0 le_rfl

lemma Cold.of_convex (hom : ∀ (x : X) {t : ℝ}, 0 ≤ t → C (t • x) = t * C x)
    (cv : ConvexOn ℝ Set.univ C) : Cold C where
  smul := hom
  add x y := by
    have h := cv.2 (Set.mem_univ x) (Set.mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    rw [← smul_add, hom _ (by norm_num), smul_eq_mul, smul_eq_mul] at h
    linarith

lemma Cold.comp (h : Cold C) (j : Y →ₗ[ℝ] X) : Cold (C ∘ j) where
  smul x _ ht := by simpa only [Function.comp_apply, map_smul] using h.smul (j x) ht
  add x y := by simpa only [Function.comp_apply, map_add] using h.add (j x) (j y)

lemma Cold.step (h : Cold C) : Warmth C C := h.add

lemma Cold.step_of_le (h : Cold C) (cv : ConvexOn ℝ Set.univ H) (le : H ≤ C) : Warmth C H := by
  intro x y
  have lim : Tendsto (fun t : ℝ ↦ (1-t) * H x + t * C x + C y) (𝓝[>] 0) (𝓝 (H x + C y)) := by
    have l : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((l.const_sub 1).mul_const (H x)).add (l.mul_const (C x))).add_const (C y)
  apply ge_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
  have k := cv.2 (Set.mem_univ x) (Set.mem_univ (x + t⁻¹ • y))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  rw [smul_add, smul_inv_smul₀ ht.1.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul,
    smul_eq_mul, smul_eq_mul] at k
  have cost := mul_le_mul_of_nonneg_left ((le _).trans (h.add x (t⁻¹ • y))) ht.1.le
  rw [h.smul _ (inv_nonneg.mpr ht.1.le), mul_add, mul_inv_cancel_left₀ ht.1.ne'] at cost
  linarith

lemma Flat.funded (h : Flat (C ∘ i) m F) : Funded C i m :=
  ⟨0, fun y ↦ (zero_add _).trans_le (h.lower y)⟩

lemma Warmth.bdd (h : Warmth C H) (low : Funded H i m) (x) :
    BddBelow (Set.range (fun y ↦ H (i y + x) - m y)) := by
  obtain ⟨b, hb⟩ := low
  refine ⟨b - C (-x), ?_⟩
  rintro _ ⟨y, rfl⟩
  have k := h (i y + x) (-x)
  rw [add_neg_cancel_right] at k
  linarith [hb y]

lemma Warmth.upper (h : Warmth C H) (low : Funded H i m) (y : Y) (x : X) :
    shave H i m x ≤ H (i y + x) - m y :=
  ciInf_le (h.bdd low x) y

lemma Flat.run_step (f : Flat (C ∘ i) m F) (h : Warmth C H) (low : Funded H i m) (x) :
    Tendsto (fun y ↦ H (i y + x) - m y) F (𝓝 (shave H i m x)) := by
  refine tendsto_order.mpr
    ⟨fun _ he ↦ Eventually.of_forall fun y ↦ he.trans_le (h.upper low y x), ?_⟩
  intro d hd
  obtain ⟨u, hu⟩ : ∃ u, H (i u + x) - m u < d := exists_lt_of_ciInf_lt hd
  have ht := f.run (-u)
  rw [map_neg] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith : -m u < d - H (i u + x)))] with y hy
  have k := h (i u + x) (i (y+-u))
  rw [show i u + x + i (y+-u) = i y + x by rw [map_add, map_neg]; abel] at k
  change C (i (y+-u)) - m y < _ at hy
  linarith

lemma Flat.run_cold (f : Flat (C ∘ i) m F) (h : Cold C) (x) :
    Tendsto (fun y ↦ C (i y + x) - m y) F (𝓝 (shave C i m x)) :=
  f.run_step h.step f.funded x

lemma Warmth.trim (h : Warmth C H) (low : Funded H i m) :
    Warmth (shave C i m) (shave H i m) := by
  intro x y
  suffices shave H i m (x + y) - shave C i m y ≤ shave H i m x by linarith
  refine le_ciInf fun u ↦ ?_
  suffices shave H i m (x + y) - (H (i u + x) - m u) ≤ shave C i m y by linarith
  refine le_ciInf fun v ↦ ?_
  have a := h.upper low (u+v) (x+y)
  rw [map_add, map_add, add_add_add_comm] at a
  linarith [h (i u + x) (i v + y)]

lemma Cold.shave_smul_pos_le (h : Cold C) (low : Funded C i m) (x) {t : ℝ} (ht : 0 < t) :
    shave C i m (t • x) ≤ t * shave C i m x := by
  rw [mul_comm, ← div_le_iff₀ ht]
  refine le_ciInf fun y ↦ ?_
  have a := h.step.upper low (t • y) (t • x)
  rw [map_smul, map_smul, smul_eq_mul, ← smul_add, h.smul _ ht.le] at a
  rw [div_le_iff₀ ht]
  linarith

lemma Cold.shave_smul_pos (h : Cold C) (low : Funded C i m) (x) {t : ℝ} (ht : 0 < t) :
    shave C i m (t • x) = t * shave C i m x := by
  refine le_antisymm (h.shave_smul_pos_le low x ht) ?_
  have a := h.shave_smul_pos_le low (t • x) (inv_pos.mpr ht)
  rwa [inv_smul_smul₀ ht.ne', le_inv_mul_iff₀ ht] at a

lemma Cold.trim (h : Cold C) (low : Funded C i m) : Cold (shave C i m) where
  add := h.step.trim low
  smul x {t} ht := by
    rcases ht.eq_or_lt with rfl|ht
    · have a := h.shave_smul_pos low 0 (by norm_num : (0:ℝ) < 2)
      rw [smul_zero] at a
      rw [zero_smul, zero_mul]
      linarith
    · exact h.shave_smul_pos low x ht

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

lemma Flat.shift (f : Flat (C ∘ i) m F) (u : Y) :
    Flat (C ∘ i) m (F.map (· + u)) where
  lower := f.lower
  run x := by
    rw [tendsto_map'_iff]
    simpa [Function.comp_def, add_assoc, ← sub_sub, add_sub_cancel_left]
      using (f.run (u+x)).sub_const (m u)

/-- If the tail after shaving `i` scales has a flattening plane of its own, the
whole has a combined plane, taking limits in order. -/
lemma Flat.prod
    (h : Cold C) (f : Flat (C ∘ i) m F)
    (j : Z →ₗ[ℝ] X) {n : Z →ₗ[ℝ] ℝ} {G : Filter Z}
    (g : Flat (shave C i m ∘ j) n G) :
    Flat (C ∘ i.coprod j) (m.coprod n)
      (G.bind fun z ↦ F.map (fun y ↦ (y, z))) where
  lower := by
    rintro ⟨y, z⟩
    have k : n z ≤ C (i y + j z) - m y :=
      (g.lower z).trans (h.step.upper f.funded y (j z))
    exact (le_sub_iff_add_le').mp k
  run := by
    rintro ⟨u, v⟩ S hS
    have hg := (g.run v).const_add (m u)
    have hz := hg (eventually_eventually_nhds.mpr (show S ∈ 𝓝 (m u + n v) from hS))
    rw [Filter.mem_map, Filter.mem_bind]
    change {z | S ∈ 𝓝 (m u + (shave C i m (j (z+v)) - n z))} ∈ G at hz
    refine ⟨_, hz, ?_⟩
    intro z huz
    have lim := (f.shift u).run_cold h (j (z+v))
    rw [tendsto_map'_iff] at lim
    have k := ((lim.sub_const (n z)).const_add (m u)) huz
    change ∀ᶠ y in F, C (i (y+u) + j (z+v)) - (m y + n z) ∈ S
    change ∀ᶠ y in F, m u + (C (i (y+u) + j (z+v)) - m (y+u) - n z) ∈ S at k
    filter_upwards [k] with y hy
    rw [map_add m] at hy
    convert hy using 2
    ring

lemma Flat.push (p : Y →ₗ[ℝ] X) (surj : Function.Surjective p)
    {l : X →ₗ[ℝ] ℝ} (h : Flat (C ∘ p) (l.comp p) F) :
    Flat C l (F.map p) where
  lower x := by obtain ⟨y, rfl⟩ := surj x; exact h.lower y
  run x := by
    obtain ⟨y, rfl⟩ := surj x
    simpa [tendsto_map'_iff, Function.comp_def] using h.run y

lemma Flat.empty [Subsingleton X] (h : Cold C) (F) :
    Flat C 0 F where
  lower x := by rw [Subsingleton.elim x 0, map_zero, h.zero]
  run x := by
    convert tendsto_const_nhds using 1
    ext y
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0, add_zero, map_zero, h.zero, sub_zero]

lemma Cold.flat_real_explicit {C : ℝ → ℝ} (h : Cold C) :
    Flat C (LinearMap.toSpanSingleton ℝ ℝ (C 1)) atTop := by
  constructor
  · intro x
    change x * C 1 ≤ C x
    rcases le_total 0 x with hx|hx
    · exact le_of_eq (by simpa using (h.smul 1 hx).symm)
    have hne := h.smul 1 (neg_nonneg.mpr hx)
    rw [smul_eq_mul, mul_one] at hne
    have add := h.add x (-x)
    rw [add_neg_cancel, h.zero] at add
    linarith
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (-x)] with y hy
    change x * C 1 = C (y+x) - y * C 1
    have sm := h.smul 1 (show 0 ≤ y+x by linarith)
    rw [smul_eq_mul, mul_one] at sm
    rw [sm, add_mul, add_sub_cancel_left]

lemma Cold.flat_real {C : ℝ → ℝ} (h : Cold C) :
    ∃ m, Flat C m atTop := ⟨_, h.flat_real_explicit⟩

lemma Flat.mono {C : Y → ℝ} (f : Flat C m F) {G} (l : G ≤ F) : Flat C m G :=
  ⟨f.lower, fun x ↦ (f.run x).mono_left l⟩

structure Duo (C H : X → ℝ) : Prop where
  cold : Cold C
  step : Warmth C H
  bound : ∃ b, ∀ x, b + C x ≤ H x

lemma Duo.funded (d : Duo C H) (f : Flat (C ∘ i) m F) : Funded H i m := by
  obtain ⟨b, hb⟩ := d.bound
  exact ⟨b, fun y ↦ (add_le_add le_rfl (f.lower y)).trans (hb _)⟩

lemma Duo.run (d : Duo C H) (f : Flat (C ∘ i) m F) (x) :
    Tendsto (fun y ↦ H (i y + x) - m y) F (𝓝 (shave H i m x)) :=
  f.run_step d.step (d.funded f) x

lemma Flat.increment (f : Flat (C ∘ i) m F) (h : Cold C) (x) :
    Tendsto (fun y ↦ C (i y + x) - C (i y)) F (𝓝 (shave C i m x)) := by
  simpa [(h.trim f.funded).zero] using (f.run_cold h x).sub (f.run_cold h 0)

omit [Module ℝ X] in
lemma Warmth.add_many (h : Warmth C H) (x) {I : Type*}
    (D : Finset I) (u : I → X) :
    H (x + ∑ j ∈ D, u j) ≤ H x + ∑ j ∈ D, C (u j) := by
  classical
  induction D using Finset.induction with
  | empty => simp
  | insert j D hD ih =>
    rw [Finset.sum_insert hD, add_comm (u j), ← add_assoc, Finset.sum_insert hD]
    exact (h _ _).trans (by linarith)

/-- A two-sided squeeze in stripped prices. To get an *exact*, separable
increment for many operations performed at some point x, it suffices
to be able to compute individual cold increments at 0. Moreover, the lower
inequality via negative cost to undo the operations may use a reduced
model (`C'`, `H'`) that agrees at x. -/
lemma Duo.squeeze (d : Duo C H) (f : Flat (C ∘ i) m F) [F.NeBot]
    {C' H' : X → ℝ} (d' : Duo C' H') (f' : Flat (C' ∘ i) m F)
    (below : H' ≤ H)
    (x : X) (same : ∀ y, H' (i y + x) = H (i y + x))
    {I : Type*} [Fintype I] (u : I → X) (p : I → ℝ)
    (forth : ∀ j, Tendsto (fun y ↦ C (i y + u j) - C (i y)) F (𝓝 (p j)))
    (back : ∀ j, Tendsto (fun y ↦ C' (i y + -u j) - C' (i y)) F (𝓝 (-p j))) :
    Tendsto (fun y ↦ H (i y + (x + ∑ j, u j)) - H' (i y + x))
      F (𝓝 (∑ j, p j)) := by
  have lo z : shave H' i m z ≤ shave H i m z := by
    apply le_ciInf
    exact fun y ↦ (d'.step.upper (d'.funded f') y z).trans (sub_le_sub (below _) le_rfl)
  have eq : shave H' i m x = shave H i m x := by simp [shave, same]
  have go j := tendsto_nhds_unique (f.increment d.cold (u j)) (forth j)
  have undo j := tendsto_nhds_unique (f'.increment d'.cold (-u j)) (back j)

  have a := (d.step.trim (d.funded f)).add_many x Finset.univ u
  have b := (d'.step.trim (d'.funded f')).add_many (x + ∑ j, u j) Finset.univ (fun j ↦ -u j)
  simp only [go] at a
  simp only [Finset.sum_neg_distrib, undo, add_neg_cancel_right] at b
  have val : shave H i m (x + ∑ j, u j) - shave H' i m x = ∑ j, p j := by
    linarith [lo (x + ∑ j, u j)]
  simpa [val] using (d.run f (x + ∑ j, u j)).sub (d'.run f' x)

end Strip
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
