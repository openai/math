module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Flat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

/-!
# Throughput at Zoom (TP projection leg estimate)

Throughput from a budget tower. In END, apply to kernels of tower homs
through fixed slots. Measure width upstairs via level-one bounds only.
Polynomial losses p^k are harmless. Zero-length bits vanish in these
kernels even if the ambient object is huge.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal
open TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

section
open Scale Tower Function

variable {E : Point} {p : ℕ} {M N : Tower E.R}

private lemma steps (h : M.Step p) (m k : ℕ) :
    E.length (M.X (m+k)) ≤ E.length (M.X m) + E.length (M.X k) := by
  let f := M.down (Nat.le_add_left k m)
  rw [← E.length_range_add_length_ker f, add_comm]
  apply add_le_add _ (E.length_submodule_le _)
  have a : f.ker = (h.up m k).range := by
    ext x
    exact LinearMap.mem_ker.trans (h.up_exact m k x)
  exact (a ▸ (E.length_range_of_injective _ (h.up_inj m k)).le)

private lemma pace (h : M.Budget p) (m : ℕ) :
    E.length (M.X m) ≤ m * E.length (M.X 1) := by
  obtain ⟨h⟩ := h
  induction m with
  | zero =>
    let := h.subsingleton_zero
    simp [E.length_subsingleton (M.X 0)]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (steps h m 1).trans (add_le_add ih le_rfl)


private lemma loss (h : M.Budget p) (m : ℕ) (hm : 0 < m) :
    E.length (LinearMap.ker (p • (LinearMap.id : M.X m →ₗ[E.R] M.X m))) =
      E.length (M.X 1) := by
  obtain ⟨h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have g : LinearMap.ker (p • (LinearMap.id : M.X (k+1) →ₗ[E.R] M.X (k+1))) =
      (M.down (Nat.le_succ k)).ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact h.mul_eq_zero_iff k x
  rw [g]
  suffices ∀ n, n = 1+k → ∀ hkn : k ≤ n,
      E.length (M.down hkn).ker = E.length (M.X 1) by
    exact this _ (by omega) _
  rintro _ rfl hkn
  rw [show LinearMap.ker (M.down (Nat.le_add_left k 1)) = (h.up 1 k).range by
    ext x; exact LinearMap.mem_ker.trans (h.up_exact 1 k x)]
  exact E.length_range_of_injective _ (h.up_inj 1 k)


/-- Coarse length conversion (precision vs entropy units). -/
def kilo : ℝ≥0∞ := ENNReal.ofReal (Real.log 2)⁻¹

lemma kilo_finite : kilo ≠ ⊤ := ENNReal.ofReal_ne_top

private lemma ratio (hp : 1 < p) (i : ℕ) :
    weight i * height p i ≤ kilo := by
  rw [weight, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (unit_pos i).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (unit_pos i), unit_eq, mul_assoc,
    mul_inv_cancel₀ (Real.log_pos (by norm_num)).ne', mul_one]
  exact_mod_cast height_le hp i

variable (T : Zoom E)

/-- The charge of a length kernel with p-loss. -/
structure Meter (E : Point) (A : Type) [AddCommGroup A] [Module E.R A] (p : ℕ) (r : ℝ≥0∞) : Prop where
  le : E.length A ≤ r
  mono {x : A} : p • x = 0 → x = 0
  sound {W : Submodule E.R A} : E.length W = 0 → W = ⊥


namespace Meter

variable {A B : Type} [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B]
  {r s : ℝ≥0∞}

theorem mono_cost (h : Meter E A p r) (hrs : r ≤ s) : Meter E A p s :=
  ⟨h.le.trans hrs, h.mono, h.sound⟩

theorem inject (h : Meter E A p r) (f : B →ₗ[E.R] A) (hf : Injective f) :
    Meter E B p r := by
  refine ⟨(E.length_le_of_injective _ hf).trans h.le, ?_, ?_⟩
  · intro x hx
    apply hf
    rw [map_zero]
    apply h.mono
    rw [← map_nsmul, hx, map_zero]
  · intro W hW
    have hm : W.map f = ⊥ := h.sound (nonpos_iff_eq_zero.mp ((E.length_map_le W f).trans hW.le))
    refine eq_bot_iff.mpr fun x hx => ?_
    apply (show x = 0 from hf ?_)
    rw [map_zero]
    exact (show f x ∈ (⊥ : Submodule E.R A) from hm ▸ ⟨_,hx,rfl⟩)

theorem power (h : Meter E A p r) {x : A} (k : ℕ) (hk : p ^ k • x = 0) : x = 0 := by
  induction k with
  | zero => simpa using hk
  | succ k ih => rw [pow_succ', mul_smul] at hk; exact ih (h.mono hk)

end Meter


lemma rep_nsmul {X : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)]
    (x : T.Obj X) (n : ℕ) :
    ∀ᶠ ω in T.env, T.rep (n • x) ω = n • T.rep x ω := by
  induction n with
  | zero => simpa using (T.rep_zero (X := X))
  | succ n ih =>
    filter_upwards [T.rep_add (n • x) x, ih] with _ he hn
    rw [succ_nsmul, succ_nsmul, he, hn]

lemma throughput (hp : 1 < p) (h : M.Budget p) (hf : E.length (M.X 1) ≠ ⊤) :
    Meter T.target (T.Obj (fun i => M.X (height p i))) p (kilo * E.length (M.X 1)) := by
  let X : ℕ → Type := fun i => M.X (height p i)
  have hv : T.target.Stone (T.Obj X) := by
    apply (T.thick ?_).stone
    exact Eventually.of_forall fun i => ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) (pace h (height p i))
  have sound (W : Submodule T.target.R (T.Obj X)) (hw : T.target.length W = 0) : W = ⊥ := by
    rw [T.target.length_submodule] at hw
    exact eq_bot_iff.mpr (hv.reflect T.target.compact_zero hw)
  refine ⟨?_, ?_, sound _⟩
  · apply le_of_tendsto (T.tendsto_length X)
    apply Eventually.of_forall
    intro i
    exact (mul_le_mul' le_rfl (pace h (height p i))).trans
      ((mul_assoc _ _ _).ge.trans (mul_le_mul' (ratio hp i) le_rfl))
  · let W i : Submodule E.R (X i) :=
      LinearMap.ker (p • (LinearMap.id : X i →ₗ[E.R] X i))
    have hz : T.submodule W = ⊥ := by
      apply sound
      apply tendsto_nhds_unique (T.tendsto_submodule_length W)
      rw [← zero_mul (E.length (M.X 1))]
      refine (ENNReal.Tendsto.mul_const weight_tendsto ?_).congr ?_
      · exact Or.inr hf
      · exact fun i => congrArg (weight i * ·) (loss h _ (height_pos hp i)).symm
    intro x hx
    suffices x ∈ T.submodule W by rwa [hz] at this
    rw [T.mem_submodule]
    filter_upwards [rep_nsmul T x p, T.rep_zero (X := X)] with _ hp hz
    apply LinearMap.mem_ker.mpr
    rw [hx, hz] at hp
    exact hp.symm

/-- Throughput on a transferred kernel of a tower hom. -/
lemma kernel_meter (hp : 1 < p) (f : M ⟶t N) (hm : M.Flat p) (hn : N.Budget p)
    (hf : E.length (f.f 1).ker ≠ ⊤) :
    Meter T.target ↥(LinearMap.ker (T.lin fun i => f.f (height p i))) p
      (kilo * E.length (f.f 1).ker) := by
  let j i := (f.f (height p i)).ker.subtype
  have inj : Injective (T.lin j) := by
    rw [← LinearMap.ker_eq_bot, ← T.submodule_ker]
    simp [j, T.submodule_bot]
  have range : (T.lin j).range = LinearMap.ker (T.lin fun i => f.f (height p i)) := by
    rw [← T.submodule_range, ← T.submodule_ker]
    simp [j]
  rw [← range]
  have h := throughput T hp (f.ker_budget hm hn) hf
  let e := (LinearEquiv.ofInjective _ inj).symm
  exact h.inject e.toLinearMap e.injective

/-! Sending the low width to zero, controlling one class by its annihilator. -/

variable {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]

def load (E : Point) {X : Type} [AddCommGroup X] [Module E.R X] (x : X) :=
  E.length ↥(E.R ∙ x)

lemma load_le {x : X} {y : Y} (h : ∀ a : E.R, a • y = 0 → a • x = 0) :
    load E x ≤ load E y := by
  unfold load
  rw [← LinearMap.range_toSpanSingleton, ← LinearMap.range_toSpanSingleton,
    E.length_range, E.length_range]
  apply E.h_mono Subset.rfl
  intro a ha
  exact LinearMap.mem_ker.mpr (h a (LinearMap.mem_ker.mp ha))

lemma Meter.load_bound {x : X} {A : Submodule E.R X} {r : ℝ≥0∞}
    (h : Meter E A p r) (hx : x ∈ A) : load E x ≤ r :=
  (E.length_mono ((Submodule.span_singleton_le_iff_mem x A).mpr hx)).trans h.le

lemma Meter.erase {x : X} {A : Submodule E.R X} {r : ℝ≥0∞}
    (h : Meter E A p r) (hx : x ∈ A) (hz : load E x = 0) : x = 0 := by
  let y : A := ⟨x,hx⟩
  have hy : load E y = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine le_trans (load_le ?_) hz.le
    intro a ha
    exact Subtype.ext ha
  have y0 : y = 0 := by
    have hy' : y ∈ E.R ∙ y := Submodule.mem_span_singleton_self y
    rwa [h.sound hy] at hy'
  exact congrArg Subtype.val y0

lemma Meter.erase_power {x : X} {A : Submodule E.R X} {r : ℝ≥0∞}
    (h : Meter E A p r) (hx : x ∈ A) (k : ℕ) (hk : p ^ k • x = 0) : x = 0 := by
  have hz : (⟨x,hx⟩ : A) = 0 := h.power k (Subtype.ext hk)
  exact congrArg Subtype.val hz

lemma cheap {a C : ℝ≥0∞} {b : ℝ} (hb : 0 < b) (hf : C ≠ ⊤)
    (h : ∀ e ∈ Ioo (0:ℝ) b, a ≤ C * ENNReal.ofReal e) : a = 0 := by
  have lim : Tendsto (fun e => C * ENNReal.ofReal e) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0) (Or.inr hf)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto lim
    (mem_of_superset (Ioo_mem_nhdsGT hb) (fun e he => h e he)))

end

/-!
# Degree-one throughput in cold slots (TP END)

Measure a tower kernel via a level-one stretch. Used both for the archive
low-band erasure and the auxiliary test-window sparsity.
-/

open Function Studio Scale
open scoped DC Tower

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

/-- A kernel blocked by a stretch of width r. -/
lemma blocked (F : Fabric E.R D) (k : Set D) (d r : D)
    (hr : F.Monic k r) {Y : DC E.R}
    (f : F.slot k d ⟶d Y) (g : Y ⟶d F.slot k (d+r))
    (hf : g.comp f = F.up k (le_add_of_nonneg_right hr.nonneg)) :
    E.length (f.H 1).ker ≤ E.length ((F.slot (insert r k) (d+r)).H 0) := by
  have sh : DC.Short (F.up k (show d ≤ d+r from le_add_of_nonneg_right hr.nonneg))
      (F.cut k r (d+r)) := by
        have aux (a b : D) (h : a = b-r) (ha : a ≤ b) :
            DC.Short (F.up k ha) (F.cut k r b) := by
          subst a
          exact hr.short b
        exact aux _ _ (by simp) _
  let δ := sh.δ 0 1 rfl
  refine (E.length_mono (B := δ.range) ?_).trans
    (E.length_le_of_surjective _ (LinearMap.range_eq_top.mp δ.range_rangeRestrict))
  intro x hx
  apply (sh.exact_δ_H 0 1 rfl x).mp
  rw [← hf, DC.Hom.comp_H, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]


open LiftChain

variable (T : Zoom E) {p : ℕ} [Fact p.Prime]

/-- Given a stretch at level one and cold-slot flatness, the tested kernel
after zoom has a bound in terms of the *level one* measure. -/
theorem stretch {W : Warp E.R D} {k : Set D} {d : D} {Y : LiftChain E.R}
    (f : W.slot k d ⟶l Y)
    (hx : ((W.slot k d).H 1).Flat p) (hy : (Y.H 1).Flat p)
    (r : D) (g : Y.X 1 ⟶d (W.F 1).slot k (d+r))
    (hr : (W.F 1).Monic k r)
    (hf : g.comp (f.f 1) = (W.F 1).up k (le_add_of_nonneg_right hr.nonneg))
    {C : ℝ≥0∞}
    (he : E.length (((W.F 1).slot (insert r k) (d+r)).H 0) ≤ C)
    (hc : C ≠ ∞) :
    Meter T.target ↥(LinearMap.ker (T.lin fun n => (f.f (height p n)).H 1)) p (kilo * C) := by
  have hl := (blocked _ _ _ _ hr _ _ hf).trans he
  exact (kernel_meter T (Fact.out : p.Prime).one_lt (f.H 1) hx hy.budget
      (ne_top_of_le_ne_top hc hl)).mono_cost (mul_le_mul' le_rfl hl)


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
