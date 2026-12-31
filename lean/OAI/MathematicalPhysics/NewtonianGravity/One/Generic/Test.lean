module

public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeLinear
import OAI.MathematicalPhysics.NewtonianGravity.One.Clear
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Generic pairs of columns

Tools for symplectic genericity in the clearance tests (Paper I §§B.3, ZA.3).
We work on the full symplectic group. We do not need a manifold structure:
any two points are connected by an analytic curve (transvection argument).

In this file we prove the generic single-leg result `good`.
For a generic symplectic matrix, given positivity, the first column passes
the required 1-column analytic tests and the first pair pass determinant tests.
We keep track of genericity along curves too, to later get a fiberwise
result with the first column fixed.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Generic

open RowEnd Filter Function Symp
open scoped FastNormed FastBox ContDiff Topology

abbrev Row (p : ℕ) := SiteRow (Fin p)
abbrev Sp (p : ℕ) := ↥(sympSet (Ω p))

variable {p : ℕ} {W P Q : RowEnd p → Prop}

lemma closed : IsClosed (sympSet (Ω p)) := by
  simp only [sympSet, Preserves, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const

/-- Generic test, assuming some requirement W (e.g., positivity). -/
structure Test (W P : RowEnd p → Prop) : Prop where
  global' : ∀ᶠ (B : Sp p) in residual (Sp p), W B → P B
  path {c : ℝ → RowEnd p} : ContDiff ℝ ω c → W (c 0) → P (c 0) →
    ∀ᶠ t in residual ℝ, W (c t) → P (c t)

namespace Test

theorem forced (h : ∀ B, W B → P B) : Test W P :=
  ⟨Eventually.of_forall fun _ => h _, fun _ _ _ => Eventually.of_forall fun _ => h _⟩

theorem and (hp : Test W P) (hq : Test W Q) : Test W (fun B => P B ∧ Q B) :=
  ⟨hp.global'.mp (hq.global'.mono fun _ h g w => ⟨g w, h w⟩),
    fun hc hw h => (hp.path hc hw h.1).mp
      ((hq.path hc hw h.2).mono fun _ h g w => ⟨g w, h w⟩)⟩

theorem forall' {ι : Sort*} [Countable ι] {P : RowEnd p → ι → Prop}
    (h : ∀ i, Test W (fun B => P B i)) : Test W (fun B => ∀ i, P B i) := by
  constructor
  · have := eventually_countable_forall.mpr fun i => (h i).global'
    exact this.mono fun _ g w i => g i w
  · intro c hc hw hc0
    have := eventually_countable_forall.mpr fun i => (h i).path hc hw (hc0 i)
    exact this.mono fun _ g w i => g i w

theorem congr (hp : Test W P) (he : ∀ B, W B → (P B ↔ Q B)) : Test W Q :=
  ⟨hp.global'.mono fun _ h w => (he _ w).mp (h w),
    fun hc hw h => (hp.path hc hw ((he _ hw).mpr h)).mono
      fun _ h w => (he _ w).mp (h w)⟩

end Test

private theorem path (A B : Sp p) :
    ∃ c : ℝ → RowEnd p, ContDiff ℝ ω c ∧ c 0 = A ∧ c 1 = B ∧ ∀ t, (c t).Symplectic := by
  obtain ⟨a, ha, ha0, ha1, hap⟩ := Preserves.path A.prop isSymp
  obtain ⟨b, hb, hb0, hb1, hbp⟩ := Preserves.path B.prop isSymp
  refine ⟨fun t => a (1-t) * b t, (ha.comp (contDiff_const.sub contDiff_id)).mul hb,
    ?_, ?_, fun _ => (hap _).mul (hbp _)⟩
  · simp only [sub_zero, ha1, hb0, mul_one]
  · simp only [sub_self, ha0, hb1, one_mul]

private theorem often_ne {f : ℝ → ℝ} (hf : ContDiff ℝ ω f) {x} (hx : f x ≠ 0) (y) :
    ∃ᶠ t in 𝓝 y, f t ≠ 0 := by
  intro h
  have he : f =ᶠ[𝓝 y] fun _ => 0 := h.mono fun _ hn => not_not.mp hn
  exact hx (congrFun (hf.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const he) x)

/-- Analytic test: one witness suffices. -/
theorem nonzero {f : RowEnd p → ℝ} (hf : ContDiff ℝ ω f)
    (h : ∃ B : RowEnd p, B.Symplectic ∧ f B ≠ 0) :
    Test W (fun B => f B ≠ 0) := by
  constructor
  · have : ∀ᶠ (A : Sp p) in residual (Sp p), f A ≠ 0 := by
      apply residual_of_dense_open
        (isOpen_ne_fun (hf.continuous.comp continuous_subtype_val) continuous_const)
      intro A
      obtain ⟨B, hB, hb⟩ := h
      obtain ⟨c, hc, hc0, hc1, hcp⟩ := path A ⟨B, hB⟩
      have ht : Tendsto (fun t => (⟨c t, hcp t⟩ : Sp p)) (𝓝 0) (𝓝 A) :=
        tendsto_subtype_rng.mpr (hc0 ▸ hc.continuous.continuousAt.tendsto)
      refine mem_closure_iff_frequently.mpr (ht.frequently ?_)
      exact often_ne (hf.comp hc) (x := 1) (by rw [comp_apply, hc1]; exact hb) 0
    exact this.mono fun _ h _ => h
  · intro c hc _ h
    have : ∀ᶠ t in residual ℝ, f (c t) ≠ 0 :=
      residual_of_dense_open (isOpen_ne_fun (hf.comp hc).continuous continuous_const)
        (fun _ => mem_closure_iff_frequently.mpr (often_ne (hf.comp hc) h _))
    exact this.mono fun _ h _ => h

variable [NeZero p]

theorem column {x : Row p} (hx : x ≠ 0) :
    ∃ B : RowEnd p, B.Symplectic ∧ B.col 0 = x := by
  obtain ⟨B, hB, h⟩ := isSymp.exists_preserves_frame
    (f := fun _ : Unit => horiz 0) (g := fun _ => x)
    (linearIndependent_unique_iff.mpr (horiz_ne _))
    (linearIndependent_unique_iff.mpr hx) (fun _ _ => (omega_hh _ _).trans (isSymp.skew.self _).symm)
  exact ⟨B, hB, h ()⟩

theorem distinct (hp : 2 ≤ p) : (0 : Fin p) ≠ 1 := by
  intro h
  have : 0 = 1 % p := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt hp] at this
  exact Nat.zero_ne_add_one _ this

private theorem columns (hp : 2 ≤ p) {x y : Row p}
    (hy : y ≠ 0) (hxy : ∀ a : ℝ, a • y ≠ x) (ho : Ω p x y = 0) :
    ∃ B : RowEnd p, B.Symplectic ∧ B.col 0 = x ∧ B.col 1 = y := by
  have hf : LinearIndependent ℝ ![horiz (0 : Fin p), horiz 1] := by
    apply linearIndependent_fin2.mpr
    refine ⟨horiz_ne _, fun a (h : a • horiz 1 = horiz 0) => ?_⟩
    have he := congrArg (fun z => Ω p z (vert 0)) h
    simp [omega_hv, distinct hp] at he
  have hg : LinearIndependent ℝ ![x, y] := linearIndependent_fin2.mpr ⟨hy, hxy⟩
  have ho' : Ω p y x = 0 := by rw [isSymp.skew, ho, neg_zero]
  obtain ⟨B, hB, h⟩ := isSymp.exists_preserves_frame hf hg (by
    intro i j
    fin_cases i <;> fin_cases j <;> exact (omega_hh _ _).trans (by
      first | exact ho.symm | exact ho'.symm | exact (isSymp.skew.self _).symm))
  exact ⟨B, hB, h 0, h 1⟩

omit [NeZero p] in
private theorem kernel (hp : 2 ≤ p) (f g : Row p →L[ℝ] ℝ) :
    ∃ k, k ≠ 0 ∧ f k = 0 ∧ g k = 0 := by
  have : ¬Injective (f.prod g).toLinearMap := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective h
    simp [Row, SiteRow, Module.finrank_prod] at this
    omega
  rw [injective_iff_map_eq_zero] at this
  push Not at this
  obtain ⟨k, hk, hk0⟩ := this
  exact ⟨k, hk0, congrArg Prod.fst hk, congrArg Prod.snd hk⟩

omit [NeZero p] in
private theorem cross {k : Row p} (hk : k ≠ 0)
    (f : Row p →L[ℝ] ℝ) {x : Row p} (hx : f x ≠ 0) :
    ∃ z, f z ≠ 0 ∧ Ω p z k ≠ 0 := by
  by_cases hc : Ω p x k = 0
  · have : ∃ y, Ω p y k ≠ 0 := by
      by_contra! h
      apply hk
      exact isSymp.injective (ContinuousLinearMap.ext fun y => by
        rw [map_zero, isSymp.skew k y, h, neg_zero]; rfl)
    obtain ⟨y, hy⟩ := this
    by_cases hf : f y = 0
    · exact ⟨x + y, by simpa [hf] using hx, by simpa [hc] using hy⟩
    · exact ⟨y, hf, hy⟩
  · exact ⟨x, hx, hc⟩

/-- Independent linear forms, via triangular witnesses. -/
def Pair (f g : Row p →L[ℝ] ℝ) : Prop :=
  (∃ x, f x ≠ 0) ∧ (∃ y, f y = 0 ∧ g y ≠ 0)

/-- Two-functionals test (Paper I §B.3). Use the common kernel direction to
adjust the symplectic pairing to zero while keeping a triangular witness. -/
private theorem pair_test (hp : 2 ≤ p) {f g : Row p →L[ℝ] ℝ} (h : Pair f g) :
    Test W (fun B => f (B.col 0) * g (B.col 1) - f (B.col 1) * g (B.col 0) ≠ 0) := by
  apply nonzero
  · exact ((f.contDiff.comp (contDiff_col _)).mul (g.contDiff.comp (contDiff_col _))).sub
      ((f.contDiff.comp (contDiff_col _)).mul (g.contDiff.comp (contDiff_col _)))
  obtain ⟨⟨w, hw⟩, z, hz, hg⟩ := h
  obtain ⟨k, hk, hkf, hkg⟩ := kernel hp f g
  obtain ⟨x, hx, hc⟩ := cross hk f hw
  let y := z - (Ω p x z / Ω p x k) • k
  have hf : f y = 0 := by simp [y, hkf, hz]
  have hg' : g y ≠ 0 := by simpa [y, hkg] using hg
  have hy : y ≠ 0 := fun h => hg' (by rw [h, map_zero])
  have hi (a : ℝ) : a • y ≠ x := fun h => hx (by rw [← h, map_smul, hf, smul_zero])
  have ho : Ω p x y = 0 := by simp [y, hc]
  obtain ⟨B, hB, h0, h1⟩ := columns hp hy hi ho
  exact ⟨B, hB, by simp [h0, h1, hf, hx, hg']⟩

variable {F : RowEnd p}

/-- First-column test after a surjective linear map. -/
theorem unary (hF : Surjective F) {f : Row p → ℝ} (hf : ContDiff ℝ ω f)
    (h0 : f 0 = 0) (h : ∃ x, f x ≠ 0) :
    Test W (fun B => f (F (B.col 0)) ≠ 0) := by
  apply nonzero ((hf.comp F.contDiff).comp (contDiff_col 0))
  obtain ⟨r, hr⟩ := h
  obtain ⟨x, rfl⟩ := hF r
  obtain ⟨B, hB, hBx⟩ := column (x := x) (fun hx => hr (by rw [hx, map_zero, h0]))
  exact ⟨B, hB, by simpa [hBx] using hr⟩

theorem linear (hF : Surjective F) (f : Row p →L[ℝ] ℝ) (h : ∃ x, f x ≠ 0) :
    Test W (fun B => f (F (B.col 0)) ≠ 0) :=
  unary hF f.contDiff (map_zero _) h

/-- Determinant test after a surjective linear map. -/
theorem pair (hp : 2 ≤ p) (hF : Surjective F) {f g : Row p →L[ℝ] ℝ} (h : Pair f g) :
    Test W (fun B =>
      f (F (B.col 0)) * g (F (B.col 1)) - f (F (B.col 1)) * g (F (B.col 0)) ≠ 0) := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  obtain ⟨x, rfl⟩ := hF x
  obtain ⟨y, rfl⟩ := hF y
  exact pair_test hp (f := f.comp F) (g := g.comp F) ⟨⟨x, hx⟩, y, hy⟩

/-! ## Clearance tests for a leg -/

omit [NeZero p] in
private theorem Test.injective {ι : Type} [Countable ι] {f : RowEnd p → ι → ℝ}
    (h : ∀ j k, j ≠ k → Test W (fun B => f B j ≠ f B k)) :
    Test W (fun B => Injective (f B)) := by
  have hf : Test W (fun B => ∀ j k, j ≠ k → f B j ≠ f B k) :=
    forall' fun j => forall' fun k => forall' fun ne => h _ _ ne
  exact hf.congr fun _ _ => ⟨fun g _ _ => not_imp_not.mp (g _ _), fun g _ _ => g.ne⟩

open SiteRow

/-! ### Station visits -/

omit [NeZero p] in
theorem gap_pair {j k : Fin p} (hne : j ≠ k) : Pair (gap (some j)) (gap (some k)) :=
  ⟨⟨horiz j, by simp [gap_some, horiz]⟩,
    horiz k, by simp [gap_some, horiz, hne]⟩

section
variable {m : Mass (StationIx p)} (hm : m.Pos) (i : StationIx p)
include hm

omit [NeZero p] in
private theorem rel (q v : Fin p → ℝ) :
    ∃ x, (∀ j, relPos i j x = q j) ∧ (∀ j, relVel m i j x = v j) := by
  let z : Phase (Fin p) 1 :=
    (fun j => .toLp 2 fun _ => q j, fun j => .toLp 2 fun _ => v j)
  refine ⟨Y.ofRel m i z 0, ?_, ?_⟩
  · intro j
    rw [← Y.relPos_row, Y.relPos_ofRel]
  · intro j
    rw [← Y.relVel_row, Y.relVel_ofRel hm]

omit [NeZero p] in
private theorem rel_pair (j : Fin p) : Pair (relPos i j) (relVel m i j) := by
  obtain ⟨x, hx, -⟩ := rel hm i (fun _ => 1) (fun _ => 0)
  obtain ⟨y, hy, hy'⟩ := rel hm i (fun _ => 0) (fun _ => 1)
  exact ⟨⟨x, by rw [hx]; exact one_ne_zero⟩, y, hy j, by rw [hy']; exact one_ne_zero⟩

private theorem dist_test (hF : Surjective F) {j k : Fin p} (hne : j ≠ k) :
    Test W (fun B => |relPos i j (F (B.col 0))| ≠ |relPos i k (F (B.col 0))|) := by
  refine (unary hF (f := fun x => relPos i j x ^ 2 - relPos i k x ^ 2) ?_ ?_ ?_).congr
    fun _ _ => not_congr (sub_eq_zero.trans (sq_eq_sq_iff_abs_eq_abs ..))
  · exact ((relPos i j).contDiff.pow 2).sub ((relPos i k).contDiff.pow 2)
  · simp
  · obtain ⟨x, hx, -⟩ := rel hm i (fun l => if j = l then 1 else 0) (fun _ => 0)
    exact ⟨x, by simp [hx, hne]⟩

private theorem visit (hp : 2 ≤ p) (hF : Surjective F)
    (hw : ∀ B, W B → ∀ j, 0 < (F (B.col 0)).1 j) :
    Test W (fun B => VisitTest m i (F (B.col 0)) (F (B.col 1))) := by
  simp only [visitTest_iff]
  refine .and (.forced hw) (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))))
  · exact .forall' fun _ => .forall' fun _ => .forall' fun ne => pair hp hF (gap_pair ne)
  · exact .forall' fun j => linear hF (mom (some j)) ⟨vert j, by simp [mom_some, vert]⟩
  · exact .forall' fun j => linear hF _ (rel_pair hm i j).1
  · exact .injective fun _ _ => dist_test hm i hF
  · exact .forall' fun j => pair hp hF (rel_pair hm i j)

private theorem visit_comp (hp : 2 ≤ p) (hF : Surjective F) {G : RowEnd p}
    (hG : Surjective G)
    (hw : ∀ B, W B → ∀ j, 0 < (G (F (B.col 0))).1 j) :
    Test W (fun B => VisitTest m i (G (F (B.col 0))) (G (F (B.col 1)))) :=
  visit (F := G.comp F) hm i hp (hG.comp hF) hw

end

/-! ### Flight energy, twist, two-endpoint interpolation -/

variable (l : Leg p) {m : Mass (SplitIx p)} (hm : m.Pos) {t : ℝ}
include hm

omit [NeZero p] in
private theorem energy {x : Row p} (hne : x.2 ≠ 0) : 0 < l.flightK m t (oneDim x) := by
  rw [l.flightK_src hm]
  have hj := Y.joined_pos hm l.src
  refine add_pos_of_pos_of_nonneg ?_
    (div_nonneg (mul_nonneg (Y.red_pos hm _).le (sq_nonneg _)) zero_le_two)
  refine lt_of_le_of_ne' (Y.kinetic_nonneg hj _) (fun h => hne ?_)
  have hv := (Y.kinetic_eq_zero hj _).mp h
  ext i
  change mom (some i) x = 0
  have hv' : vel (Y.joined m l.src) (some i) x = 0 :=
    congrArg (fun v => v (some i) 0) hv
  rw [← mul_vel hj, hv', mul_zero]

variable (ht : 0 < t)
include ht

private theorem twist (hF : Surjective F) :
    Test W (fun B => l.twist m 0 t (oneDim (F (B.col 0))) ≠ 0) := by
  apply unary hF (f := fun x => l.twist m 0 t (oneDim x))
  · have hk : ContDiff ℝ ω (fun x => l.flightK m t (oneDim x)) :=
      contDiff_iff_contDiffAt.mpr fun _ =>
        l.cd_flightK contDiffAt_const contDiffAt_const
          (oneDim (κ := Fin p)).contDiff.contDiffAt hm ht
    simp only [Leg.twist, inner_oneDim, Leg.splitV_oneDim, Leg.endV_oneDim]
    exact (hk.sub contDiff_const).sub
      (contDiff_const.mul ((l.splitVS m t).contDiff.mul (l.endVS t).contDiff))
  · simp [Leg.twist, Leg.flightK, Y.kinetic_eq_zero hm]
  · refine ⟨vert 0, ?_⟩
    have h : (vert (0 : Fin p)).2 ≠ 0 := by simp [vert]
    rw [Leg.twist, inner_oneDim, Leg.endV_oneDim, Leg.endVS_apply]
    simpa [vert] using (energy l hm (t := t) h).ne'

omit [NeZero p] in
private theorem endpoints (q r : V p) : ∃ x : Row p, x.1 = q ∧ (l.S m t x).1 = r := by
  let fst : Row p →L[ℝ] V p := ContinuousLinearMap.fst ℝ _ _
  let E : RowEnd p := fst.prod (fst.comp (l.S m t))
  have hi : Injective E.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hq : x.1 = 0 := congrArg Prod.fst hx
    have hr : (l.S m t x).1 = 0 := congrArg Prod.snd hx
    refine Prod.ext hq ?_
    change x.2 = 0
    by_contra h
    have e := l.pairing_S hm ht x
    rw [hq, hr, inner_zero_left, inner_zero_left, zero_add] at e
    exact (mul_pos ht (mul_pos zero_lt_two (energy l hm h))).ne e
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi (q, r)
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

/-! ### Split-flight tests

We can prescribe arbitrary station gaps at both endpoints, by `endpoints`.
We use an elementary prescription at a target split site: collapse to the
joined station (depending on the endpoint), then put that station at a
specified gap `a` from all others. Pairwise and origin tests both follow.
-/

open Y (collapse)

private def Kick (c : StationIx p) (i : SplitIx p) (a : ℝ)
    (y : SiteRow (StationIx p)) : Prop :=
  ∀ j, gap i y - gap j y = if collapse c i = collapse c j then 0 else a

omit ht in
private theorem kick_pos {c : StationIx p} {i : SplitIx p} {a : ℝ} {y : SiteRow (StationIx p)}
    (h : Kick c i a y) : pos m i y = 0 ↔ a = 0 := by
  have he : ∑ j, m j * pos m j y = 0 := by
    have eq := (hm.smul_cm (Y.pos m (oneDim y))).symm
    rw [Y.cm_pos hm, smul_zero] at eq
    have := congrArg (EuclideanSpace.proj (0 : Fin 1)) eq
    simp only [map_sum, map_smul, map_zero] at this
    exact this
  have hr : m.total * pos m i y =
      (∑ j, if collapse c i = collapse c j then 0 else m j) * a := by
    change (∑ j, m j) * _ = _
    rw [← sub_zero ((∑ j, m j) * pos m i y)]
    nth_rw 1 [← he]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_sub, pos_sub, h j]
    split_ifs <;> simp
  have hp : 0 < ∑ j, if collapse c i = collapse c j then 0 else m j := by
    obtain ⟨k, hk⟩ := exists_ne (collapse c i)
    apply Finset.sum_pos'
    · exact fun _ _ => ite_nonneg le_rfl (hm _).le
    · exact ⟨Y.station k, Finset.mem_univ _, by rw [Y.collapse_station, ite_eq_right hk.symm]; exact hm _⟩
  rw [← mul_eq_zero_iff_left hm.total_pos.ne', hr, mul_eq_zero_iff_left hp.ne']

omit [NeZero p] hm ht in
private theorem command (c : StationIx p) (i : SplitIx p) (a : ℝ) :
    ∃ q : V p, ∀ x : Row p, x.1 = q → ∀ y : SiteRow (StationIx p),
      (∀ j, gap j y = gap (collapse c j) x) → Kick c i a y := by
  let f j := if collapse c i = j then a else 0
  refine ⟨.toLp 2 fun k => f (some k) - f none, fun x hx y hy j => ?_⟩
  have e (k) : gap k x = f k - f none := by
    cases k
    · rw [gap_none, sub_self]
    · rw [gap_some, hx]
  rw [hy, hy, e, e, sub_sub_sub_cancel_right]
  simp [f, sub_ite]

local notation "D" => l.departS m t
local notation "A" => l.arriveS m t

omit [NeZero p] in
private theorem kicks (i : SplitIx p) (a b : ℝ) :
    ∃ x, Kick l.src i a (D x) ∧ Kick l.dst i b (A x) := by
  obtain ⟨q, hq⟩ := command l.src i a
  obtain ⟨r, hr⟩ := command l.dst i b
  obtain ⟨x, hx, hx'⟩ := endpoints l hm ht q r
  exact ⟨x, hq _ hx _ (l.gap_departS hm _ _), hr _ hx' _ (l.gap_arriveS hm ht _)⟩

private theorem origin (i : SplitIx p) : Pair ((pos m i).comp D) ((vel m i).comp D) := by
  obtain ⟨x, hx, -⟩ := kicks l hm ht i 1 0
  obtain ⟨y, hy, hy'⟩ := kicks l hm ht i 0 1
  have hz := (kick_pos hm hy).mpr rfl
  refine ⟨⟨x, mt (kick_pos hm hx).mp one_ne_zero⟩, y, hz, fun (h : vel m i (D y) = 0) => ?_⟩
  apply one_ne_zero ((kick_pos hm hy').mp ?_)
  rw [l.pos_motion hm, hz, h, mul_zero, add_zero]

omit [NeZero p] hm ht in
private theorem equal_vel {i j : SplitIx p} {x : Row p}
    (h : vel m i (D x) - vel m j (D x) = 0) :
    gap i (A x) - gap j (A x) = gap i (D x) - gap j (D x) := by
  rw [Leg.gap_motion, Leg.gap_motion, sub_eq_zero.mp h, add_sub_add_right_eq_sub]

omit [NeZero p] in
private theorem apart {i j : SplitIx p} (h : l.Apart i j) :
    Pair ((gap i - gap j).comp D) ((vel m i - vel m j).comp D) := by
  obtain ⟨x, hx, -⟩ := kicks l hm ht i 1 0
  obtain ⟨y, hy, hy'⟩ := kicks l hm ht i 0 1
  constructor
  · refine ⟨x, ?_⟩
    change gap i (D x) - gap j (D x) ≠ 0
    rw [hx, ite_eq_right h.1]; exact one_ne_zero
  · refine ⟨y, (hy j).trans (ite_eq_right h.1), fun he => ?_⟩
    have := equal_vel l (x := y) (i := i) (j := j) he
    rw [hy', hy, ite_eq_right h.2, ite_eq_right h.1] at this
    exact one_ne_zero this

omit [NeZero p] hm ht in
private theorem labels {i j : SplitIx p}
    (hs : collapse l.src i = collapse l.src j)
    (hd : collapse l.dst i = collapse l.dst j) : i = j := by
  induction i using Y.cases_split <;> induction j using Y.cases_split <;>
    simp only [Y.collapse_station, Y.collapse_traveler] at hs hd
  · rfl
  · exact (l.dst_ne_src (hd.trans hs.symm)).elim
  · exact (l.dst_ne_src (hd.symm.trans hs)).elim
  · rw [hs]

omit [NeZero p] in
private theorem pair_velocity {i j : SplitIx p} (ne : i ≠ j) :
    ∃ x, vel m i (D x) - vel m j (D x) ≠ 0 := by
  obtain ⟨x, hx, hx'⟩ := kicks l hm ht i 1 2
  refine ⟨x, fun h => ?_⟩
  have he := equal_vel l h
  rw [hx', hx] at he
  split_ifs at he with hd hs
  · exact ne (labels l hs hd)
  all_goals norm_num at he

private theorem safe (hp : 2 ≤ p) (hF : Surjective F) :
    Test W (fun B => l.Safe m (D (F (B.col 0))) (D (F (B.col 1)))) := by
  simp only [Leg.safe_iff]
  refine .and (.injective fun i j ne => ?_) (.and (.forall' fun i => ?_) (.and ?_ ?_))
  · exact (linear hF ((vel m i - vel m j).comp D) (pair_velocity l hm ht ne)).congr
      fun _ _ => sub_ne_zero
  · obtain ⟨x, -, hx⟩ := (origin l hm ht i).2
    exact linear hF ((vel m i).comp D) ⟨x, hx⟩
  · exact .forall' fun i => pair hp hF (origin l hm ht i)
  · exact .forall' fun _ => .forall' fun _ => .forall' fun h =>
      pair hp hF (apart l hm ht h)

/-- Generic clearance on one leg, for a prescribed transport. -/
theorem good (hp : 2 ≤ p) (hF : Surjective F)
    (hsrc : ∀ B, W B → ∀ j, 0 < (F (B.col 0)).1 j)
    (hdst : ∀ B, W B → ∀ j, 0 < (l.S m t (F (B.col 0))).1 j) :
    Test W (fun B => l.GoodTest m t (F (B.col 0)) (F (B.col 1))) := by
  have hs : Preserves (Ω p) (Ω p) (l.S m t) := l.omega_S hm ht
  have hs' : Surjective (l.S m t).toLinearMap :=
    LinearMap.surjective_of_injective (hs.injective isSymp)
  have src := visit (Y.joined_pos hm l.src) l.src hp hF hsrc
  have dst := visit_comp (Y.joined_pos hm l.dst) l.dst hp hF (G := l.S m t) hs' hdst
  refine (src.and (dst.and ((safe l hm ht hp hF).and (twist l hm ht hF)))).congr fun B _ => ?_
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨a, b, c, ht, energy l hm ?_, d⟩
    intro h
    exact a.mom_ne 0 (by rw [h]; rfl)
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, b, c, d.twist_ne⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Generic
