module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobSchur

/-!
# Matrices on Hilbert scales

* `basis`, `mat`: every operator is represented, on its level, by a
  matrix in (possibly redundant) sequence coordinates.
* `MatOp`: operator norm bound between two weighted sequence spaces,
  tested on finitely supported inputs.
* On solid scales (coordinate projection = identity
  on all sequences), bridge between `MatOp` and `Op` via `mat`.
* Adjoint, multiplication, Schur test.

For transferring bounds, see `Op.mat`, `MatOp.op`,
`MatOp.op_act`, `Op.improve`. For refinements to non-solid scales
see also `Op.mat_with` and `Op.of_mat_bound` in `Sob.Scale.Interp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

open scoped FastAdditive
open Filter Set
open scoped Topology ComplexConjugate
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E F G : Type}
  [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G]

variable {I J K L : Type} {w : I → ℝ} {v : J → ℝ} {u : K → ℝ}
  {S : HScale E} {T : HScale F} {U : HScale G}
  {s t p C D r q : ℝ} {x : E} {f : E → F}
  {A : J → I → ℂ} {B : K → J → ℂ} {a : I → ℂ} {b : J → ℂ}

/-! ## Expansions -/

open Classical in
def unitSeq (i : I) (j : I) : ℂ := if j = i then 1 else 0

lemma unitSeq_self (i : I) : unitSeq i i = 1 := ite_eq_left rfl

lemma unitSeq_ne {i j : I} (h : j ≠ i) : unitSeq i j = 0 := ite_eq_right h

lemma unitSeq_support (i : I) : (Function.support (unitSeq i)).Finite :=
  (finite_singleton i).subset fun _ h => mem_singleton_iff.mpr (by_contra fun e => h (unitSeq_ne e))

lemma sq_of_finset {R : Finset I} (h : ∀ i, i ∉ R → a i = 0) (hr : 0 ≤ r)
    (le : ∑ i ∈ R, (w i ^ s * ‖a i‖)^2 ≤ r^2) : Sq w s a r := by
  have hs : HasSum (fun i => (w i ^ s * ‖a i‖)^2) (∑ i ∈ R, (w i ^ s * ‖a i‖)^2) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by simp [h i hi]
  exact sq_of_tsum_le hs.summable hr (hs.tsum_eq.trans_le le)

lemma sq_unitSeq (hw : ∀ i, 1 ≤ w i) (s : ℝ) (i : I) :
    Sq w s (unitSeq i) (w i ^ s) := by
  apply sq_of_finset (R := {i})
  · intro j hj; exact unitSeq_ne (mt Finset.mem_singleton.mpr hj)
  · exact Real.rpow_nonneg (zero_le_one.trans (hw i)) _
  · rw [Finset.sum_singleton, unitSeq_self, norm_one, mul_one]

variable (S)

/-- Projected basis element. Need not be normalized, even at level zero;
the family need not even be independent. -/
def basis (i : S.Idx) : E := S.write (unitSeq i)

lemma fast_basis (i : S.Idx) : S.Fast (S.basis i) :=
  fun s => S.has_write (sq_unitSeq S.one_le s i)

def basisSpace (s : ℝ) (i : S.Idx) : S.Space s := ⟨_, S.fast_basis i s⟩

variable {S}

/-- Expansion in projected basis elements. -/
lemma Space.expand (x : S.Space s) :
    HasSum (fun i => S.read x.val i • S.basisSpace s i) x := by
  classical
  have h := (lp.hasSum_single (by norm_num) (S.encode s x)).mapL (S.decode s)
  rw [decode_encode] at h
  refine h.congr_fun fun i => ?_
  apply Space.ext
  rw [val_smul, decode_val]
  change _ • S.write _ = _
  rw [← S.write_smul _ (sq_unitSeq S.one_le s i).moderate]
  congr 1
  funext j
  rw [Pi.smul_apply, weight_apply, lp.single_apply]
  by_cases hj : j = i
  · subst j
    rw [unitSeq_self, smul_eq_mul, mul_one, Pi.single_eq_same, encode_eq,
      ← weight_apply, weight_left S.one_le]
  · rw [unitSeq_ne hj, Pi.single_eq_of_ne hj, smul_zero, smul_zero]

variable (S T) in
/-- Matrix by action on projected basis elements. -/
def mat (f : E → F) (j : T.Idx) (i : S.Idx) : ℂ := T.read (f (S.basis i)) j

lemma Op.expand (h : S.Op s T t f C) (hx : S.Has s x) (j : T.Idx) :
    HasSum (fun i => S.mat T f j i * S.read x i) (T.read (f x) j) := by
  have e := ((Space.expand (⟨x, hx⟩ : S.Space s)).mapL h.clm).mapL (T.coord t j)
  refine e.congr_fun fun i => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

/-! ## Solid scales -/

variable (S)

/-- The full sequence case: `read ∘ write` is the identity on all sequences.
In particular `Has` adds no extra constraint beyond regularity of
coordinates. -/
class Solid : Prop where
  read_write_all (a : S.Idx → ℂ) : S.read (S.write a) = a

section
variable [S.Solid]

lemma read_write (a : S.Idx → ℂ) : S.read (S.write a) = a := Solid.read_write_all a

lemma write_read_all (x : E) : S.write (S.read x) = x := S.read_injective (S.read_write _)

lemma read_basis (i : S.Idx) : S.read (S.basis i) = unitSeq i := S.read_write _

lemma solid_bd : S.Bd s x r ↔ Sq S.w s (S.read x) r :=
  ⟨Bd.toSq, fun h => bd_of_fixed h (S.write_read_all _)⟩

lemma solid_write {a} (h : Sq S.w s a r) : S.Bd s (S.write a) r := by
  rw [solid_bd, read_write]
  exact h

lemma solid_writeBd (s : ℝ) : S.WriteBd s 1 := by
  intro a r h; rw [one_mul]; exact S.solid_write h

lemma solid_basis (s : ℝ) (i : S.Idx) : S.Bd s (S.basis i) (S.w i ^ s) :=
  S.solid_write (sq_unitSeq S.one_le s i)

end

instance [Countable I] (g : I → I) (hw : ∀ i, 1 ≤ w i) (hg : Function.Involutive g)
    (wg : ∀ i, w (g i) = w i) : (seq w g hw hg wg).Solid := ⟨fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
instance [Countable I] : (flat I).Solid := by unfold flat; infer_instance

instance [S.Solid] (e : F ≃ₗ[ℂ] E) : (S.pull e).Solid := ⟨fun a => by
  change S.read (e (e.symm (S.write a))) = _
  erw [e.apply_symm_apply, read_write]⟩

instance : scalar.Solid := by unfold scalar; infer_instance

instance [S.Solid] (c : ℝ) : (S.shift c).Solid := ⟨fun a => by
  change weight S.w c (S.read (S.write (weight S.w (-c) a))) = _
  erw [read_write, weight_right S.one_le]⟩

instance [S.Solid] [T.Solid] : (S.prod T).Solid := ⟨fun a => funext fun
  | .inl i => congrFun (S.read_write (a ∘ Sum.inl)) i
  | .inr j => congrFun (T.read_write (a ∘ Sum.inr)) j⟩

instance [S.Solid] [Countable I] : (S.pi I).Solid :=
  ⟨fun a => funext fun p => congrFun (S.read_write (a ∘ Prod.mk p.1)) p.2⟩

variable {S}

/-- Standard full sequence scale with trivial flip. -/
abbrev stdSeq [Countable I] (w : I → ℝ) (hw : ∀ i, 1 ≤ w i) : HScale (I → ℂ) :=
  seq w id hw (fun _ => rfl) (fun _ => rfl)

/-! ## Matrix calculus -/

/-- Matrix-vector action (use when sums converge). -/
def mv (A : J → I → ℂ) (a : I → ℂ) (j : J) : ℂ := ∑' i, A j i * a i

/-- Composition of matrices (use with convergence; see `MatOp.mm_summable`). -/
def mm (B : K → J → ℂ) (A : J → I → ℂ) (k : K) (i : I) : ℂ := ∑' j, B k j * A j i

/-- Conjugate transpose. -/
def adj (A : J → I → ℂ) (i : I) (j : J) : ℂ := conj (A j i)

/-- An operator bound between weighted ℓ² spaces
(of orders `s` and `t` for weights `w` and `v`), tested on finite inputs.
`C` compares norms (not squares). See `MatOp.sq` for the bound for
general inputs in our usual setting (countable index types). -/
structure MatOp (w : I → ℝ) (s : ℝ) (v : J → ℝ) (t : ℝ) (A : J → I → ℂ) (C : ℝ) : Prop where
  one_le : ∀ i, 1 ≤ w i
  one_le' : ∀ j, 1 ≤ v j
  nonneg : 0 ≤ C
  finiteBd {a : I → ℂ} {r : ℝ} : (Function.support a).Finite → Sq w s a r → Sq v t (mv A a) (C*r)

lemma MatOp.mono (h : MatOp w s v t A C) (le : C ≤ D) : MatOp w s v t A D := { h with
  nonneg := h.nonneg.trans le
  finiteBd hf ha := (h.finiteBd hf ha).mono (mul_le_mul_of_nonneg_right le ha.nonneg) }

lemma Op.read_eq (h : S.Op s T t f C) (hx : S.Has s x) :
    T.read (f x) = mv (S.mat T f) (S.read x) :=
  funext fun j => (h.expand hx j).tsum_eq.symm

lemma Op.mat [S.Solid] (h : S.Op s T t f C) : MatOp S.w s T.w t (S.mat T f) C :=
  ⟨S.one_le, T.one_le, h.nonneg, fun {a _} _ ha => by
    have h₁ := S.solid_write ha
    have h₂ := (h.bd h₁).toSq
    rwa [h.read_eq h₁.has, read_write] at h₂⟩

lemma Op.mat_comp {g : F → G} (h : S.Op s T t f C) (k : T.Op t U p g D) :
    S.mat U (g ∘ f) = mm (T.mat U g) (S.mat T f) :=
  funext fun l => funext fun i =>
    (k.expand (h.has (S.fast_basis i s)) l).tsum_eq.symm

lemma mv_unitSeq (A : J → I → ℂ) (i : I) : mv A (unitSeq i) = fun j => A j i := by
  funext j
  rw [mv, tsum_eq_single i, unitSeq_self, mul_one]
  intro k hk
  rw [unitSeq_ne hk, mul_zero]

lemma adj_adj (A : J → I → ℂ) : adj (adj A) = A :=
  funext fun _ => funext fun _ => starRingEnd_self_apply _

lemma adj_mm (B : K → J → ℂ) (A : J → I → ℂ) :
    adj (mm B A) = mm (adj A) (adj B) := by
  funext i k
  rw [adj, mm, mm, Complex.conj_tsum]
  refine tsum_congr fun j => ?_
  rw [map_mul, mul_comm]
  rfl

lemma MatOp.column (h : MatOp w s v t A C) (i : I) :
    Sq v t (fun j => A j i) (C * w i ^ s) := by
  rw [← mv_unitSeq]
  exact h.finiteBd (unitSeq_support i) (sq_unitSeq h.one_le s i)

lemma mv_sum_finset (A : J → I → ℂ) {R : Finset I} (ha : ∀ i, i ∉ R → a i = 0) (j : J) :
    mv A a j = ∑ i ∈ R, A j i * a i :=
  tsum_eq_sum fun i hi => by rw [ha i hi, mul_zero]

/-! ## Duality

Main steps (countable indices):

* Dual criterion by testing finite sequences.
* Adjoint matrix bound (finite swapping).
* This supplies row bounds and thus convergence in each coordinate of
  `mv` for general inputs of order `s`. The operator bound follows by
  truncation and limit.
-/

/-- The level-zero pairing of sequences (use with convergence). -/
def seqPair (a b : I → ℂ) : ℂ := ∑' i, conj (a i) * b i

lemma seqPair_sum_finset {R : Finset I} (ha : ∀ i, i ∉ R → a i = 0) (b : I → ℂ) :
    seqPair a b = ∑ i ∈ R, conj (a i) * b i :=
  tsum_eq_sum fun i hi => by rw [ha i hi, map_zero, zero_mul]

lemma seqPair_sum_finset' (a : I → ℂ) {b : I → ℂ} {R : Finset I}
    (hb : ∀ i, i ∉ R → b i = 0) :
    seqPair a b = ∑ i ∈ R, conj (a i) * b i :=
  tsum_eq_sum fun i hi => by rw [hb i hi, mul_zero]

lemma Sq.seqPair_norm_le [Countable I] {b : I → ℂ} (hw : ∀ i, 1 ≤ w i)
    (ha : Sq w s a r) (hb : Sq w (-s) b q) : ‖seqPair a b‖ ≤ r*q :=
  Bd.pair_norm_le (S := stdSeq w hw) (seq_bd.mpr ha) (seq_bd.mpr hb)

lemma Sq.seqPair_summable [Countable I] {b : I → ℂ} (hw : ∀ i, 1 ≤ w i)
    (ha : Sq w s a r) (hb : Sq w (-s) b q) :
    Summable fun i => conj (a i) * b i :=
  Has.pair_summable (S := stdSeq w hw) (seq_bd.mpr ha).has (seq_bd.mpr hb).has

lemma sq_of_dual (hw : ∀ i, 1 ≤ w i) (hr : 0 ≤ r)
    (h : ∀ {b q}, (Function.support b).Finite → Sq w (-s) b q → ‖seqPair b a‖ ≤ q*r) :
    Sq w s a r := by
  refine ⟨hr, fun R => ?_⟩
  let z := ∑ i ∈ R, (w i ^ s * ‖a i‖)^2
  have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let q := √z
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = z := Real.sq_sqrt hz
  let b := (R : Set I).indicator (weight w s (weight w s a))
  have hb : ∀ i, i ∉ R → b i = 0 := fun _ hn => indicator_of_notMem hn _
  have on_R (i) (hi : i ∈ R) : b i = weight w s (weight w s a) i := indicator_of_mem hi _
  have hf : (Function.support b).Finite := R.finite_toSet.subset support_indicator_subset
  -- The finite test b has dual norm q and pairing q² with a.
  have hs : Sq w (-s) b q := by
    apply sq_of_finset hb hq
    rw [hq2]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [on_R i hi, ← norm_weight_sq, weight_left hw, norm_weight_sq]
  have e : seqPair b a = z := by
    rw [seqPair_sum_finset hb]
    dsimp only [z]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [on_R i hi, weight_apply, weight_apply, Complex.real_smul,
      Complex.real_smul, ← mul_assoc, ← sq, map_mul, map_pow, Complex.conj_ofReal, mul_assoc,
      Complex.conj_mul', Complex.ofReal_pow, Complex.ofReal_mul, mul_pow]
  have le := h hf hs
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz, ← hq2, sq] at le
  change z ≤ _
  rw [← hq2]
  refine pow_le_pow_left₀ hq ?_ 2
  rcases hq.eq_or_lt with he | hp
  · exact he.ge.trans hr
  · exact le_of_mul_le_mul_left le hp

lemma finite_off_support (ha : (Function.support a).Finite) :
    ∀ i, i ∉ ha.toFinset → a i = 0 :=
  fun _ hi => by_contra fun h => hi (ha.mem_toFinset.mpr h)

lemma adj_finite (A : J → I → ℂ) (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) :
    seqPair a (mv (adj A) b) = seqPair (mv A a) b := by
  rw [seqPair_sum_finset (finite_off_support ha), seqPair_sum_finset' _ (finite_off_support hb)]
  simp_rw [mv_sum_finset _ (finite_off_support ha), mv_sum_finset _ (finite_off_support hb),
    Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [adj, map_mul, ← mul_assoc, mul_comm (conj (a i))]

lemma matOp_of_dual (hw : ∀ i, 1 ≤ w i) (hv : ∀ j, 1 ≤ v j) (hc : 0 ≤ C)
    (h : ∀ {a b r q}, (Function.support a).Finite → (Function.support b).Finite →
      Sq w s a r → Sq v (-t) b q → ‖seqPair b (mv A a)‖ ≤ q * (C*r)) :
    MatOp w s v t A C :=
  ⟨hw, hv, hc, fun hf ha => sq_of_dual hv (mul_nonneg hc ha.nonneg) fun hg => h hf hg ha⟩

lemma MatOp.adjoint [Countable J] (h : MatOp w s v t A C) :
    MatOp v (-t) w (-s) (adj A) C := by
  refine matOp_of_dual h.one_le' h.one_le h.nonneg ?_
  intro b a q r hf hg hb ha
  rw [neg_neg] at ha
  rw [adj_finite A hg hf, ← mul_assoc, mul_comm r C]
  exact (h.finiteBd hg ha).seqPair_norm_le h.one_le' hb

section
variable [Countable I] [Countable J]

lemma MatOp.summable (h : MatOp w s v t A C) (ha : Sq w s a r) (j : J) :
    Summable fun i => A j i * a i := by
  have ha' : Sq w (- -s) a r := by rwa [neg_neg]
  simpa only [adj, starRingEnd_self_apply] using
    (h.adjoint.column j).seqPair_summable h.one_le ha'

/-- The matrix bound, on general inputs. -/
lemma MatOp.sq (h : MatOp w s v t A C) (ha : Sq w s a r) : Sq v t (mv A a) (C*r) := by
  -- Truncate the input to finite subsets and pass to coordinate limits.
  let u (R : Finset I) j := ∑ i ∈ R, A j i * a i
  have hb (R) : Sq v t (u R) (C*r) := by
    have e : u R = mv A ((R : Set I).indicator a) := funext fun j =>
      (sum_eq_tsum_indicator (fun i => A j i * a i) R).trans
        (tsum_congr fun _ => indicator_mul_right _ _ _)
    rw [e]
    apply h.finiteBd (R.finite_toSet.subset support_indicator_subset)
    apply ha.dom h.one_le
    intro i
    by_cases hi : i ∈ R <;> simp [hi]
  have ht (j) : Tendsto (fun R => u R j) atTop (𝓝 (mv A a j)) := (h.summable ha j).hasSum
  refine ⟨mul_nonneg h.nonneg ha.nonneg, fun P => ?_⟩
  exact le_of_tendsto
    (tendsto_finsetSum P (fun j _ => ((ht j).norm.const_mul (v j ^ t)).pow 2))
    (Eventually.of_forall fun R => (hb R).sums P)

lemma MatOp.mv_add (h : MatOp w s v t A C) {a' : I → ℂ}
    (ha : Sq w s a r) (ha' : Sq w s a' q) :
    mv A (a+a') = mv A a + mv A a' := by
  funext j
  simp only [mv, Pi.add_apply, mul_add]
  exact (h.summable ha j).tsum_add (h.summable ha' j)

omit [Countable I] [Countable J] in
lemma mv_smul (A : J → I → ℂ) (z : ℂ) (a : I → ℂ) :
    mv A (z • a) = z • mv A a := by
  funext j
  rw [mv, Pi.smul_apply, smul_eq_mul, mv, ← tsum_mul_left]
  exact tsum_congr fun i => mul_left_comm _ _ _

/-! ## Matrix to operator -/

lemma MatOp.op [T.Solid] {A : T.Idx → S.Idx → ℂ} (h : MatOp S.w s T.w t A C)
    (hf : ∀ ⦃x⦄, S.Has s x → T.read (f x) = mv A (S.read x)) : S.Op s T t f C where
  add hx hy := T.read_injective (by
    rw [hf (hx.add hy), read_add, read_add, hf hx, hf hy]
    exact h.mv_add hx.bd.toSq hy.bd.toSq)
  smul z _ hx := T.read_injective (by
    rw [hf (hx.smul z), read_smul, read_smul, hf hx, mv_smul])
  bd hx := by
    rw [solid_bd, hf hx.has]
    exact h.sq hx.toSq

set_option backward.isDefEq.respectTransparency.types false in
lemma MatOp.op_seq (h : MatOp w s v t A C) :
    (stdSeq w h.one_le).Op s (stdSeq v h.one_le') t (mv A) C :=
  MatOp.op h (fun _ _ => rfl)

variable (S T) in
/-- Operator defined by a matrix. -/
def act (A : T.Idx → S.Idx → ℂ) (x : E) : F := T.write (mv A (S.read x))

lemma MatOp.op_act [T.Solid] {A : T.Idx → S.Idx → ℂ} (h : MatOp S.w s T.w t A C) :
    S.Op s T t (S.act T A) C :=
  MatOp.op h (fun _ _ => T.read_write _)

variable (S T) in
lemma mat_act [S.Solid] [T.Solid] (A : T.Idx → S.Idx → ℂ) :
    S.mat T (S.act T A) = A := by
  funext j i
  rw [mat, act, read_write, read_basis, mv_unitSeq]

lemma Op.improve [T.Solid] (h : S.Op s T t f C)
    (hm : MatOp S.w s T.w t (S.mat T f) D) : S.Op s T t f D :=
  MatOp.op hm (fun _ hx => h.read_eq hx)

/-! ## Multiplication

To justify matrix algebra we interpret it via bounded operators on
standard sequence scales. For the adjoint identity `MatOp.pair_eq`
a pairing becomes multiplication by a row matrix.
-/

set_option backward.isDefEq.respectTransparency.types false in
lemma mat_mv (hw : ∀ i, 1 ≤ w i) (hv : ∀ j, 1 ≤ v j) (A : J → I → ℂ) :
    (stdSeq w hw).mat (stdSeq v hv) (mv A) = A :=
  mat_act (stdSeq w hw) (stdSeq v hv) A

namespace MatOp

variable [Countable K]

lemma mat_mv_comp (k : MatOp v t u p B D) (h : MatOp w s v t A C) :
    (stdSeq w h.one_le).mat (stdSeq u k.one_le') (mv B ∘ mv A) = mm B A := by
  rw [h.op_seq.mat_comp k.op_seq, mat_mv, mat_mv]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma comp (k : MatOp v t u p B D) (h : MatOp w s v t A C) :
    MatOp w s u p (mm B A) (D*C) := by
  rw [← k.mat_mv_comp h]
  exact (k.op_seq.comp h.op_seq).mat

lemma mm_mv (k : MatOp v t u p B D) (h : MatOp w s v t A C) (ha : Sq w s a r) :
    mv (mm B A) a = mv B (mv A a) := by
  rw [← k.mat_mv_comp h]
  exact ((k.op_seq.comp h.op_seq).read_eq (seq_bd.mpr ha).has).symm

omit [Countable I] in
lemma mm_summable (k : MatOp v t u p B D) (h : MatOp w s v t A C) (l : K) (i : I) :
    Summable fun j => B l j * A j i :=
  k.summable (h.column i) l

omit [Countable I] in
lemma mm_assoc [Countable L] {z : L → ℝ} {H e}
    (l : MatOp u p z q H e) (k : MatOp v t u p B D) (h : MatOp w s v t A C) :
    mm (mm H B) A = mm H (mm B A) :=
  funext fun n => funext fun i => congrFun (l.mm_mv k (h.column i)) n

end MatOp

lemma Sq.matOp_row (hw : ∀ i, 1 ≤ w i) (ha : Sq w (-s) a r) :
    MatOp w s (fun _ : Unit => 1) 0 (fun _ i => conj (a i)) r := by
  refine ⟨hw, fun _ => le_rfl, ha.nonneg, fun {b q} _ hb => ?_⟩
  apply sq_of_finset (R := Finset.univ)
  · intro _ hn; exact absurd (Finset.mem_univ _) hn
  · exact mul_nonneg ha.nonneg hb.nonneg
  · rw [Finset.univ_unique, Finset.sum_singleton, Real.one_rpow, one_mul]
    exact pow_le_pow_left₀ (_root_.norm_nonneg _)
      (ha.seqPair_norm_le hw (by rw [neg_neg]; exact hb)) 2

lemma MatOp.pair_eq (h : MatOp w s v t A C) (ha : Sq w s a r) (hb : Sq v (-t) b q) :
    seqPair b (mv A a) = seqPair (mv (adj A) b) a := by
  let B (_ : Unit) j := conj (b j)
  change mv B (mv A a) () = _
  have k : MatOp v t (fun _ => 1) 0 B q := hb.matOp_row h.one_le'
  rw [← k.mm_mv h ha, mv, seqPair]
  refine tsum_congr fun i => congrArg (· * a i) ?_
  rw [mm, mv, Complex.conj_tsum]
  refine tsum_congr fun j => ?_
  rw [adj, map_mul, starRingEnd_self_apply, mul_comm]

lemma Op.pair_eq [S.Solid] {y : F} {g : F → E}
    (h : S.Op s T t f C) (k : T.Op (-t) S (-s) g D)
    (e : T.mat S g = adj (S.mat T f)) (hx : S.Has s x) (hy : T.Has (-t) y) :
    T.pair y (f x) = S.pair (g y) x := by
  unfold pair
  rw [h.read_eq hx, k.read_eq hy, e]
  exact h.mat.pair_eq hx.bd.toSq hy.bd.toSq

lemma Op.improve_adj [S.Solid] {g : F → E}
    (h : S.Op s T t f C) (k : T.Op (-t) S (-s) g D)
    (e : T.mat S g = adj (S.mat T f)) : T.Op (-t) S (-s) g C :=
  k.improve (by rw [e]; exact h.mat.adjoint)

variable (S)

lemma pair_basis [S.Solid] (i : S.Idx) (x : E) : S.pair (S.basis i) x = S.read x i := by
  rw [pair, read_basis, tsum_eq_single i, unitSeq_self, map_one, one_mul]
  intro j hj
  rw [unitSeq_ne hj, map_zero, zero_mul]

lemma mat_adj [S.Solid] [T.Solid] {g : F → E}
    (e : ∀ i j, T.pair (T.basis j) (f (S.basis i)) =
      S.pair (g (T.basis j)) (S.basis i)) :
    T.mat S g = adj (S.mat T f) := by
  funext i j
  rw [adj, mat, mat, ← T.pair_basis, e, pair_conj, pair_basis]

end

/-! ## Schur test -/

/-- Schur test: let `g` dominate the absolute matrix entries
(after conjugation by the weights). If the row (column) sums of
`g` are bounded by nonnegative `C` (respectively `D`), the matrix
bound holds with the geometric mean. -/
lemma matOp_schur' (hw : ∀ i, 1 ≤ w i) (hv : ∀ j, 1 ≤ v j)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (g : J → I → ℝ)
    (hg : ∀ j i, v j ^ t * ‖A j i‖ ≤ g j i * w i ^ s)
    (hrow : ∀ j (R : Finset I), ∑ i ∈ R, g j i ≤ C)
    (hcol : ∀ i (Q : Finset J), ∑ j ∈ Q, g j i ≤ D) :
    MatOp w s v t A √(C*D) := by
  refine ⟨hw, hv, Real.sqrt_nonneg _, fun {a r} hf ha =>
    ⟨mul_nonneg (Real.sqrt_nonneg _) ha.nonneg, fun Q => ?_⟩⟩
  have hp j : 0 ≤ v j ^ t := Real.rpow_nonneg (zero_le_one.trans (hv j)) _
  have hg0 j i : 0 ≤ g j i := nonneg_of_mul_nonneg_left
    ((mul_nonneg (hp j) (_root_.norm_nonneg _)).trans (hg j i))
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hw i)) s)
  let R := hf.toFinset
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hc hd)]
  refine le_trans ?_ ((schur_sum R Q hc hg0 (fun j _ => hrow j _) (fun i _ => hcol i _)
    (fun i => w i ^ s * ‖a i‖)).trans (mul_le_mul_of_nonneg_left (ha.sums R) (mul_nonneg hc hd)))
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀
    (mul_nonneg (hp j) (_root_.norm_nonneg _)) ?_ 2
  rw [mv_sum_finset _ (finite_off_support hf)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le R _) (hp j)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg j i) (_root_.norm_nonneg _)

lemma matOp_schur (hw : ∀ i, 1 ≤ w i) (hv : ∀ j, 1 ≤ v j)
    (hc : 0 ≤ C) (g : J → I → ℝ)
    (hg : ∀ j i, v j ^ t * ‖A j i‖ ≤ g j i * w i ^ s)
    (hrow : ∀ j (R : Finset I), ∑ i ∈ R, g j i ≤ C)
    (hcol : ∀ i (Q : Finset J), ∑ j ∈ Q, g j i ≤ C) :
    MatOp w s v t A C := by
  simpa only [Real.sqrt_mul_self hc] using matOp_schur' hw hv hc hc g hg hrow hcol

lemma matOp_conv [AddCommGroup I] {v : I → ℝ} {A : I → I → ℂ}
    (hw : ∀ i, 1 ≤ w i) (hv : ∀ j, 1 ≤ v j)
    (g : I → ℝ) (hg : ∀ j i, v j ^ t * ‖A j i‖ ≤ g (j-i) * w i ^ s)
    (hsum : ∀ R : Finset I, ∑ i ∈ R, g i ≤ C) :
    MatOp w s v t A C := by
  classical
  have hc : 0 ≤ C := by simpa using hsum ∅
  apply matOp_schur hw hv hc (fun j i => g (j-i)) hg
  · intro j R
    simpa only [Finset.sum_image (sub_right_injective.injOn)] using hsum (R.image (j-·))
  · intro i Q
    simpa only [Finset.sum_image (sub_left_injective.injOn)] using hsum (Q.image (·-i))

/-! ## Finite systems -/

variable [Fintype I] [Fintype J]

/-- Schur test for a finite matrix of operators. -/
lemma op_pi_sum {g : J → I → E → F} {b : J → I → ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (h : ∀ j i, S.Op s T t (g j i) (b j i))
    (hrow : ∀ j, ∑ i, b j i ≤ C)
    (hcol : ∀ i, ∑ j, b j i ≤ D) :
    (S.pi I).Op s (T.pi J) t (fun x j => ∑ i, g j i (x i)) √(C*D) where
  add hx hy := by
    funext j
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h j i).add (hx.eval i) (hy.eval i)
  smul z x hx := by
    funext j
    rw [Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (h j i).smul z (hx.eval i)
  bd := by
    intro x r hx
    refine (bd_pi_finite (fun j => bd_sum (fun i _ => (h j i).bd (hx.has.eval i).bd))).mono ?_
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hx.nonneg, ?_⟩
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hc hd)]
    refine (schur_sum _ _ hc (fun j i => (h j i).nonneg)
      (fun j _ => hrow j) (fun i _ => hcol i) _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hd)
    have he := hx.has.pi_norm_sq
    rw [tsum_fintype] at he
    rw [← he]
    exact pow_le_pow_left₀ ((S.pi I).norm_nonneg _ _) hx.norm_le 2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
