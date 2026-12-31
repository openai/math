module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Blur

/-!
# Covering columns by small idempotents

Integral (cost zero) projection matrices containing the columns of
an arbitrary fixed-field ink in their image, factored at cost zero
through its source block. Used for low-rank continuity and for
widening in blur interpolation.

Underlying finite-dimensional fact: one can project integrally
onto the span of finitely many vectors over a nonarchimedean field.
We add one projected column at a time.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Matrix

namespace Projector

variable {K I J : Type} [NormedField K]

private lemma update_mul [Fintype J] [DecidableEq J]
    (R : Matrix I J K) (L : Matrix J I K) (j : J) (u w : I → K)
    (hz : ∀ i, R i j = 0) :
    R.updateCol j u * L.updateRow j w = vecMulVec u w + R * L := by
  ext i k
  rw [mul_apply, Matrix.add_apply, mul_apply]
  have hj := Finset.mem_univ j
  rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ (fun s => R i s * L s k) hj]
  rw [updateCol_apply, updateRow_apply, ite_eq_left rfl, ite_eq_left rfl, hz, zero_mul, zero_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun s hs => ?_)
  rw [updateCol_apply, updateRow_apply, ite_eq_right (Finset.mem_erase.mp hs).1,
    ite_eq_right (Finset.mem_erase.mp hs).1]

variable [Fintype I] [Fintype J]
  {M : Matrix I J K} {R : Matrix I J K} {L : Matrix J I K} {s : Finset J}

private structure Covers (M : Matrix I J K) (s : Finset J)
    (R : Matrix I J K) (L : Matrix J I K) : Prop where
  left : Tally 0 R 0
  right : Tally 0 L 0
  zeros (j) (hj : j ∉ s) (i) : R i j = 0
  over (E : Subfield K) (hE : ∀ i j, M i j ∈ E) :
    (∀ i j, R i j ∈ E) ∧ (∀ j i, L j i ∈ E)
  idem (x) : (R * L) *ᵥ ((R * L) *ᵥ x) = (R * L) *ᵥ x
  hits (j) (hj : j ∈ s) : (R * L) *ᵥ M.col j = M.col j

variable [DecidableEq J] [IsUltrametricDist K]

private lemma Covers.insert (h : Covers M s R L) (j : J) (hj : j ∉ s) :
    ∃ R' L', Covers M (insert j s) R' L' := by
  classical
  let P := R * L
  let v := M.col j - P *ᵥ M.col j
  by_cases hv : v = 0
  · refine ⟨R, L, { h with zeros := ?_, hits := ?_ }⟩
    · exact fun j' h' => h.zeros _ (fun hj => h' (Finset.mem_insert_of_mem hj))
    · simpa using And.intro (sub_eq_zero.mp hv).symm h.hits
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i, _, him⟩ := Finset.exists_max_image _ (fun i => ‖v i‖) ⟨k, Finset.mem_univ _⟩
  have hip : 0 < ‖v i‖ := (norm_pos_iff.mpr hk).trans_le (him _ (Finset.mem_univ _))
  have hi : v i ≠ 0 := norm_pos_iff.mp hip
  let u := (v i)⁻¹ • v
  let w := (1 - P) i
  let Q := R.updateCol j u * L.updateRow j w
  have act x : Q *ᵥ x = (x - P *ᵥ x) i • u + P *ᵥ x := by
    rw [show Q = _ from update_mul _ _ _ _ _ (h.zeros j hj), add_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul]
    change ((1 - P) *ᵥ x) i • u + _ = _
    rw [sub_mulVec, one_mulVec]
  have keep x (hx : P *ᵥ x = x) : Q *ᵥ x = x := by rw [act, hx]; simp
  have hit : Q *ᵥ M.col j = M.col j := by
    rw [act]
    change v i • (v i)⁻¹ • v + _ = _
    rw [smul_smul, mul_inv_cancel₀ hi, one_smul]
    exact sub_add_cancel ..
  refine ⟨R.updateCol j u, L.updateRow j w, ?_⟩
  constructor
  · intro a b
    rw [updateCol_apply]
    split
    · simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, zero_mul, Real.exp_zero]
      exact (inv_mul_le_one₀ hip).mpr (him a (Finset.mem_univ _))
    exact h.left a b
  · intro a b
    rw [updateRow_apply]
    split
    · exact Tally.one.sub ((h.left.mul h.right).mono (zero_add _).le) i b
    exact h.right a b
  · intro b hb a
    simp only [Finset.mem_insert, not_or] at hb
    rw [updateCol_apply, ite_eq_right hb.1]
    exact h.zeros b hb.2 a
  · intro E hE
    obtain ⟨hr, hl⟩ := h.over E hE
    have hP (a b) : P a b ∈ E := by
      rw [show P = R * L from rfl, mul_apply]
      exact sum_mem fun j _ => E.mul_mem (hr a j) (hl j b)
    have hv (a) : v a ∈ E := E.sub_mem (hE a j)
      (sum_mem fun b _ => E.mul_mem (hP a b) (hE b j))
    constructor
    · intro a b
      rw [updateCol_apply]
      split
      · exact E.mul_mem (E.inv_mem (hv _)) (hv _)
      exact hr a b
    · intro a b
      rw [updateRow_apply]
      split
      · change (1 - P) i b ∈ E
        rw [Matrix.sub_apply, Matrix.one_apply]
        refine E.sub_mem ?_ (hP ..)
        split
        · exact E.one_mem
        exact E.zero_mem
      exact hl a b
  · have hu : Q *ᵥ u = u := by
      unfold u v
      rw [mulVec_smul, mulVec_sub, hit, keep _ (h.idem _)]
    intro x
    change Q *ᵥ Q *ᵥ x = Q *ᵥ x
    rw [act x, mulVec_add, mulVec_smul, hu, keep _ (h.idem _)]
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hit
    exact keep _ (h.hits b hb)

omit [DecidableEq J] in
private lemma exists_covers (M : Matrix I J K) (s : Finset J) :
    ∃ R L, Covers M s R L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, .zero, .zero, fun _ _ _ => rfl,
      fun E _ => ⟨fun _ _ => E.zero_mem, fun _ _ => E.zero_mem⟩, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨R, L, h⟩ := ih
    exact h.insert j hj

end Projector

open Filter

variable {p : ℕ} [Fact p.Prime] {X Y Z : Block}

lemma Ink.Fixed.exists_projector {M : Ink X Y (QpBar p)} (h : M.Fixed) :
    ∃ (L : Ink Y X (QpBar p)) (R : Ink X Y (QpBar p)),
      L.Fixed ∧ R.Fixed ∧
      (∀ l, Tally l (L l) 0) ∧ (∀ l, Tally l (R l) 0) ∧
      (∀ l, R l * L l * (R l * L l) = R l * L l) ∧
      ∀ l, R l * L l * M l = M l := by
  choose R L k using fun l => Projector.exists_covers (M l) .univ
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h] with E hE
    filter_upwards [hE] with l hl
    exact ((k l).over E.toSubfield hl).2
  · filter_upwards [h] with E hE
    filter_upwards [hE] with l hl
    exact ((k l).over E.toSubfield hl).1
  · intro l i j
    simpa using (k l).right i j
  · intro l i j
    simpa using (k l).left i j
  · intro l
    refine Matrix.ext_of_mulVec_single ?_
    intro
    rw [← mulVec_mulVec, (k l).idem]
  · intro l
    exact ext_col fun j => (k l).hits j (Finset.mem_univ _)

lemma Ink.Fixed.exists_halo {M : Ink X Y (QpBar p)} (h : M.Fixed) {δ} (lt : X.rank < δ) :
    ∃ P : Ink Y Y (QpBar p), P.Halo δ ∧ (∀ l, Tally l (P l) 0) ∧
      ∀ l, P l * M l = M l := by
  obtain ⟨L, R, lf, rf, lc, rc, idem, hits⟩ := h.exists_projector
  have pc (l) : Tally l (L.seq R l) 0 := ((rc l).mul (lc l)).mono (zero_add _).le
  have lb := Bound.of_eventually (.of_forall lc)
  have rb := Bound.of_eventually (.of_forall rc)
  refine ⟨L.seq R, ⟨lf.seq rf, .of_eventually (.of_forall pc), .of_forall idem, ?_⟩, pc, hits⟩
  exact ⟨X, L, R, lt, ⟨lf, _, lb⟩, ⟨rf, _, rb⟩, lb, rb, .of_forall fun _ => rfl⟩

lemma Ink.Blue.map_pull_eq {M : Ink X Y (Cp p)} (h : M.Blue) (l) :
    (M.pull l).map (algebraMap (QpBar p) (Cp p)) = M l :=
  Matrix.ext (h.map_pull l)

lemma Tally.algebraMap_iff (K : Type) [NormedField K] {k : Type} [NormedField k]
    [NormedAlgebra k K] {I J : Type} (M : Matrix I J k) (l c) :
    Tally l (M.map (algebraMap k K)) c ↔ Tally l M c := by
  simp only [Tally, Matrix.map_apply, norm_algebraMap']

namespace Fountain.Thin

variable {f : Fountain p X Y} {δ c ε : ℝ}

/-- Columns to cover, so the nearby variations are covered as well
(modulo `c`). -/
lemma columns (k : f.Thin δ c ε) (h : f.Clean) {x} (hx : x ∈ f.blue) :
    ∃ (Z : Block) (M : Ink Z Y (QpBar p)), Z.rank ≤ ε ∧ M.Fixed ∧
      ∀ᶠ l in atTop, ∀ y ∈ f.blue, f.sep y x ≤ δ →
        ∀ P : Matrix (Y.idx l) (Y.idx l) (QpBar p), Tally l P 0 → P * M l = M l →
          Tally l ((1 - P) * ((f.entry y).pull l - (f.entry x).pull l)) c := by
  obtain ⟨Z, B, hz, hb, he⟩ := k x hx
  refine ⟨Z, B.pull, hz, hb.pull_fixed, ?_⟩
  filter_upwards [he] with l hl y hy hδ P b fix
  obtain ⟨H, hH⟩ := hl y hy hδ
  let Q := (1 - P).map (algebraMap (QpBar p) (Cp p))
  have z : Q * B l = 0 := by
    unfold Q
    rw [← hb.map_pull_eq, ← Matrix.map_mul, Matrix.sub_mul, Matrix.one_mul, fix, sub_self]
    ext; exact map_zero (algebraMap (QpBar p) (Cp p))
  have bq : Tally l Q 0 := (Tally.algebraMap_iff ..).mpr (.sub .one b)
  have t := (bq.mul hH).mono (zero_add _).le
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, z, Matrix.zero_mul, sub_zero] at t
  rw [← Tally.algebraMap_iff (Cp p), Matrix.map_mul,
    Matrix.map_sub _ (_root_.map_sub _) ((f.entry y).pull l),
    (h.blue _ hx).map_pull_eq, (h.blue _ hy).map_pull_eq]
  exact t

lemma factor (k : f.Thin δ c ε) (h : f.Clean) {x y}
    (hx : x ∈ f.blue) (hy : y ∈ f.blue) (hyx : f.sep y x ≤ δ) :
    ∃ (Z : Block) (L : Ink X Z (QpBar p)) (R : Ink Z Y (QpBar p)),
      Z.rank ≤ ε ∧ L.Small ∧ L.Bound f.cost ∧ R.Small ∧ R.Bound 0 ∧
      ((f.entry y).pull - (f.entry x).pull - L.seq R).Bound c := by
  obtain ⟨Z, M, hz, hM, he⟩ := k.columns h hx
  obtain ⟨L, R, lf, rf, lc, rc, -, hits⟩ := hM.exists_projector
  have lb := Ink.Bound.of_eventually (.of_forall lc)
  have rb := Ink.Bound.of_eventually (.of_forall rc)
  let D := (f.entry y).pull - (f.entry x).pull
  refine ⟨Z, D.seq L, R, hz, ?_, ?_, ⟨rf, _, rb⟩, rb, ?_⟩
  · exact ((h.entry_small hy).sub (h.entry_small hx)).seq ⟨lf, _, lb⟩
  · exact (((h.entry_bound hy).sub (h.entry_bound hx)).seq lb).mono (add_zero _).le
  apply Ink.Bound.of_eventually
  filter_upwards [he] with l hl
  have t := hl y hy hyx _ (((rc l).mul (lc l)).mono (zero_add _).le) (hits l)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at t
  exact t

end Fountain.Thin

private def joint (A : Ink X Y (QpBar p)) (B : Ink Z Y (QpBar p)) :
    Ink (X.pair Z) Y (QpBar p) :=
  fun l => Matrix.of (fun i => Sum.elim (A l i) (B l i))

private lemma joint_fixed {A : Ink X Y (QpBar p)} {B : Ink Z Y (QpBar p)}
    (a : A.Fixed) (b : B.Fixed) : (joint A B).Fixed := by
  filter_upwards [a, b] with E ha hb
  filter_upwards [ha, hb] with l ha hb i
  rintro (j | j)
  · exact ha i j
  · exact hb i j

private lemma joint_fixed_by {A : Ink X Y (QpBar p)} {B : Ink Z Y (QpBar p)} {l P}
    (e : (P : Matrix (Y.idx l) (Y.idx l) _) * joint A B l = joint A B l) :
    P * A l = A l ∧ P * B l = B l :=
  ⟨Matrix.ext fun i j => Matrix.ext_iff.mpr e i (.inl j),
   Matrix.ext fun i j => Matrix.ext_iff.mpr e i (.inr j)⟩

namespace Fountain

variable (f : Fountain p X Y)

/-- A projector covers thin variations around the given anchor. -/
@[expose] def Wraps (P : Ink Y Y (QpBar p)) (η c : ℝ) (x : f.Space) : Prop :=
  ∀ᶠ l in atTop, ∀ y ∈ f.blue, f.sep y x ≤ η →
    Tally l ((1 - P l) * ((f.entry y).pull l - (f.entry x).pull l)) c

variable {f}

/-- Widen an existing halo to also cover thin variations at two anchors.
The allowed input distance `η` is uniform over anchor pairs. -/
lemma Clean.wrapping (h : f.Clean) (c : ℝ) {A : Ink Y Y (QpBar p)} {δ}
    (ha : A.Halo δ) :
    ∃ η, 0 < η ∧ ∀ x ∈ f.blue, ∀ y ∈ f.blue,
      ∃ P : Ink Y Y (QpBar p), P.Halo δ ∧ (∀ l, Tally l (P l) 0) ∧
        (∀ᶠ l in atTop, P l * A l = A l) ∧
        f.Wraps P η c x ∧ f.Wraps P η c y := by
  obtain ⟨S, L, R, hs, -, hr, -, -, fac⟩ := ha.span
  obtain ⟨η, hη, k⟩ := h.thins c ((δ - S.rank) / 3) (by linarith)
  refine ⟨η, hη, ?_⟩
  intro x hx y hy
  obtain ⟨U, B, hu, hb, hitx⟩ := k.columns h hx
  obtain ⟨V, C, hv, hc, hity⟩ := k.columns h hy
  have hz : (S.pair (U.pair V)).rank < δ := by
    change S.rank + (U.rank + V.rank) < δ
    linarith
  obtain ⟨P, hp, t, hits⟩ := (joint_fixed hr.fixed (joint_fixed hb hc)).exists_halo hz
  have hbc l := joint_fixed_by (joint_fixed_by (hits l)).2
  refine ⟨P, hp, t, ?_, ?_, ?_⟩
  · filter_upwards [fac] with l hl
    rw [← hl, ← Matrix.mul_assoc, (joint_fixed_by (hits l)).1]
  · filter_upwards [hitx] with l hl z hz he
    exact hl z hz he _ (t l) (hbc l).1
  · filter_upwards [hity] with l hl z hz he
    exact hl z hz he _ (t l) (hbc l).2

end Fountain

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
