module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBoxDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierArray

/-!
# Support lemmas for arrays and operators

An operator may read and/or write only specified coordinates
(`InSupp` and `OutSupp`). If confined in both directions to a finite
set of coordinates, we call it `Boxed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

variable {I J K : Type}

/-! ## Supported arrays -/

/-- Zero off S. -/
def Supported (S : Set I) (x : Arr I) : Prop :=
  ∀ i, i ∉ S → x i = 0

variable {S S' : Set I} {x y : Arr I}

theorem supported_zero : Supported S (0 : Arr I) := fun _ _ => rfl

theorem Supported.add (hx : Supported S x) (hy : Supported S y) :
    Supported S (x + y) :=
  fun i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]

theorem Supported.sub (hx : Supported S x) (hy : Supported S y) :
    Supported S (x - y) :=
  fun i hi => by rw [Pi.sub_apply, hx i hi, hy i hi, sub_zero]

theorem Supported.neg (hx : Supported S x) : Supported S (-x) :=
  fun i hi => by rw [Pi.neg_apply, hx i hi, neg_zero]

theorem Supported.smul (c : ℂ) (hx : Supported S x) : Supported S (c • x) :=
  fun i hi => by rw [Pi.smul_apply, hx i hi, smul_zero]

theorem supported_sum {α : Type*} {s : Finset α} {f : α → Arr I}
    (h : ∀ i ∈ s, Supported S (f i)) :
    Supported S (∑ i ∈ s, f i) := by
  intro j hj
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi j hj

theorem Supported.ext (hx : Supported S x) (hy : Supported S y)
    (e : EqOn x y S) : x = y :=
  funext fun i => (em (i ∈ S)).elim (fun hi => e hi)
    fun hi => (hx i hi).trans (hy i hi).symm

theorem Supported.mono (hx : Supported S x) (h : S ⊆ S') : Supported S' x :=
  fun i hi => hx i (mt (@h i) hi)

theorem Supported.finSupp (hx : Supported S x) (h : S.Finite) : FinSupp x :=
  h.subset fun i hi => by_contra fun hn => hi (hx i hn)

theorem supported_projOp (S : Set I) (x : Arr I) : Supported S (projOp S x) :=
  fun _ hi => projOp_notMem _ hi

theorem projOp_eqOn : EqOn (projOp S x) x S :=
  fun _ => projOp_mem _

theorem Supported.proj (hx : Supported S x) : projOp S x = x :=
  projOp_eq _ hx

theorem supported_iff_proj : Supported S x ↔ projOp S x = x :=
  ⟨Supported.proj, fun h => h ▸ supported_projOp _ _⟩

theorem supported_univ : Supported univ x := fun _ h => (h trivial).elim

theorem supported_empty : Supported ∅ x ↔ x = 0 :=
  ⟨fun h => funext fun i => h i (notMem_empty _), fun e => e.symm ▸ supported_zero⟩

theorem supported_unit {i : I} (hi : i ∈ S) : Supported S (unit i) := by
  intro j hj
  refine indicator_of_notMem ?_ _
  rintro rfl
  exact hj hi

theorem sum_unit_eqOn (S : Set I) [Fintype S] (x : Arr I) :
    EqOn (∑ i : S, x i • unit (i : I)) x S := by
  intro j hj
  classical
  rw [Finset.sum_apply, Finset.sum_eq_single (⟨j, hj⟩ : S)]
  · simp [unit]
  · intro i _ h
    rw [Pi.smul_apply, unit, indicator_of_notMem, smul_zero]
    rintro rfl
    exact h rfl
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem Supported.sum_unit (hx : Supported S x) [Fintype S] :
    ∑ i : S, x i • unit (i : I) = x :=
  (supported_sum (fun (i : S) _ => (supported_unit i.2).smul (x i))).ext hx (sum_unit_eqOn _ _)

theorem Supported.diag (hx : Supported S x) (d : Arr I) : Supported S (diagOp d x) :=
  fun _ hi => by rw [diagOp_apply, hx _ hi, mul_zero]

theorem Supported.inter (hx : Supported S x) (hx' : Supported S' x) :
    Supported (S ∩ S') x := by
  intro i hi
  by_cases h : i ∈ S
  · exact hx' i (fun hn => hi ⟨h, hn⟩)
  · exact hx i h

theorem FinSupp.exists_supported (hx : FinSupp x) :
    ∃ S : Set I, S.Finite ∧ Supported S x :=
  ⟨_, hx.finset.finite_toSet, hx.zero_off⟩

/-! ## Input and output support -/

theorem InSupp.proj {A : Op I J} (ha : InSupp S A) (x : Arr I) :
    A (projOp S x) = A x :=
  DFunLike.congr_fun ha x

theorem InSupp.read {A : Op I J} (ha : InSupp S A) (e : EqOn x y S) :
    A x = A y := by
  rw [← ha.proj x, ← ha.proj y]
  exact congrArg A ((supported_projOp S x).ext (supported_projOp S y)
    (projOp_eqOn.trans (e.trans projOp_eqOn.symm)))

theorem InSupp.of_read {A : Op I J}
    (ha : ∀ ⦃x y⦄, EqOn x y S → A x = A y) :
    InSupp S A :=
  LinearMap.ext fun _ => ha projOp_eqOn

theorem OutSupp.write {A : Op J I} (ha : OutSupp S A) (x : Arr J) :
    Supported S (A x) :=
  supported_iff_proj.mpr (DFunLike.congr_fun ha x)

theorem OutSupp.of_write {A : Op J I} (ha : ∀ x, Supported S (A x)) :
    OutSupp S A :=
  LinearMap.ext fun x => (ha x).proj

theorem inSupp_zero : InSupp S (0 : Op I J) :=
  InSupp.of_read fun _ _ _ => rfl

theorem outSupp_zero : OutSupp S (0 : Op J I) :=
  OutSupp.of_write fun _ => supported_zero

theorem InSupp.add {A B : Op I J} (ha : InSupp S A) (hb : InSupp S B) :
    InSupp S (A + B) :=
  InSupp.of_read fun _ _ h => congrArg₂ (· + ·) (ha.read h) (hb.read h)

theorem OutSupp.add {A B : Op J I} (ha : OutSupp S A) (hb : OutSupp S B) :
    OutSupp S (A + B) :=
  OutSupp.of_write fun x => (ha.write x).add (hb.write x)

theorem InSupp.sub {A B : Op I J} (ha : InSupp S A) (hb : InSupp S B) :
    InSupp S (A - B) :=
  InSupp.of_read fun _ _ h => congrArg₂ (· - ·) (ha.read h) (hb.read h)

theorem OutSupp.sub {A B : Op J I} (ha : OutSupp S A) (hb : OutSupp S B) :
    OutSupp S (A - B) :=
  OutSupp.of_write fun x => (ha.write x).sub (hb.write x)

theorem InSupp.comp {A : Op I J} (ha : InSupp S A) (B : Op J K) :
    InSupp S (B ∘ₗ A) :=
  InSupp.of_read fun _ _ h => congrArg B (ha.read h)

theorem OutSupp.comp {A : Op J I} (ha : OutSupp S A) (B : Op K J) :
    OutSupp S (A ∘ₗ B) :=
  OutSupp.of_write fun x => ha.write (B x)

theorem InSupp.mono {A : Op I J} (ha : InSupp S A) (h : S ⊆ S') : InSupp S' A :=
  InSupp.of_read fun _ _ e => ha.read (e.mono h)

theorem OutSupp.mono {A : Op J I} (ha : OutSupp S A) (h : S ⊆ S') : OutSupp S' A :=
  OutSupp.of_write fun x => (ha.write x).mono h

theorem inSupp_diagOp (hx : Supported S x) : InSupp S (diagOp x) := by
  apply InSupp.of_read
  intro y z h
  funext i
  change x i * y i = x i * z i
  by_cases hi : i ∈ S
  · rw [h hi]
  · rw [hx i hi, zero_mul, zero_mul]

theorem outSupp_diagOp (hx : Supported S x) : OutSupp S (diagOp x) := by
  apply OutSupp.of_write
  intro y i hi
  change x i * y i = 0
  rw [hx i hi, zero_mul]

theorem inSupp_projOp : InSupp S (projOp S) :=
  inSupp_diagOp fun _ hi => indicator_of_notMem hi _

theorem outSupp_projOp : OutSupp S (projOp S) :=
  outSupp_diagOp fun _ hi => indicator_of_notMem hi _

theorem InSupp.apply_eq_sum {A : Op I J} (ha : InSupp S A) [Fintype S]
    (x : Arr I) (j : J) :
    A x j = ∑ i : S, mat A j i * x i := by
  calc A x j
    _ = A (∑ i : S, x i • unit (i : I)) j :=
      congrFun (ha.read (sum_unit_eqOn _ _)).symm _
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm ..

theorem InSupp.ext {A B : Op I J} (ha : InSupp S A) (hb : InSupp S B)
    (hf : S.Finite) (e : ∀ j i, i ∈ S → mat A j i = mat B j i) :
    A = B := by
  let := hf.fintype
  refine LinearMap.ext fun x => funext fun j => ?_
  rw [ha.apply_eq_sum, hb.apply_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ i i.2]

theorem InSupp.mat_eq_zero {A : Op I J} (ha : InSupp S A) (j) {i} (hi : i ∉ S) :
    mat A j i = 0 := by
  have e : EqOn (unit i) 0 S := fun _ hk => unit_of_ne (ne_of_mem_of_not_mem hk hi)
  rw [mat, ha.read e, map_zero, Pi.zero_apply]

theorem OutSupp.mat_eq_zero {A : Op J I} (ha : OutSupp S A) {i} (hi : i ∉ S) (j) :
    mat A i j = 0 :=
  ha.write _ _ hi

theorem inSupp_univ (A : Op I J) : InSupp univ A :=
  .of_read fun _ _ h => congrArg A (funext fun _ => h trivial)

theorem outSupp_univ (A : Op J I) : OutSupp univ A :=
  .of_write fun _ => supported_univ

theorem InSupp.neg {A : Op I J} (ha : InSupp S A) : InSupp S (-A) :=
  .of_read fun _ _ h => congrArg Neg.neg (ha.read h)

theorem OutSupp.neg {A : Op J I} (ha : OutSupp S A) : OutSupp S (-A) :=
  .of_write fun x => (ha.write x).neg

theorem InSupp.smul {A : Op I J} (ha : InSupp S A) (c : ℂ) : InSupp S (c • A) :=
  .of_read fun _ _ h => congrArg (c • ·) (ha.read h)

theorem OutSupp.smul {A : Op J I} (ha : OutSupp S A) (c : ℂ) : OutSupp S (c • A) :=
  .of_write fun x => (ha.write x).smul c

theorem inSupp_sum {α : Type*} {s : Finset α} {A : α → Op I J}
    (h : ∀ k ∈ s, InSupp S (A k)) : InSupp S (∑ k ∈ s, A k) :=
  .of_read fun _ _ e => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k hk => (h k hk).read e

theorem outSupp_sum {α : Type*} {s : Finset α} {A : α → Op J I}
    (h : ∀ k ∈ s, OutSupp S (A k)) : OutSupp S (∑ k ∈ s, A k) :=
  .of_write fun x => by
    rw [LinearMap.sum_apply]
    exact supported_sum (fun k hk => (h k hk).write x)

/-! ## Adjoint identities -/

theorem adj_projOp (S : Set I) : adj (projOp S) = projOp S := by
  rw [projOp, adj_diagOp]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem adj_projOp_comp (S : Set I) (A : Op J I) :
    adj (projOp S ∘ₗ A) = adj A ∘ₗ projOp S := by
  rw [projOp, adj_diagOp_comp, ← adj_diagOp]
  rw [← projOp, adj_projOp]

theorem adj_comp_projOp (A : Op I J) (S : Set I) :
    adj (A ∘ₗ projOp S) = projOp S ∘ₗ adj A := by
  rw [adj_comp_of_finSupp (fun i => (FinSupp.unit i).proj S), adj_projOp]

theorem OutSupp.adjoint {A : Op J I} (ha : OutSupp S A) : InSupp S (adj A) := by
  rw [InSupp, ← adj_projOp_comp, show projOp S ∘ₗ A = A from ha]

theorem InSupp.adjoint {A : Op I J} (ha : InSupp S A) : OutSupp S (adj A) := by
  rw [OutSupp, ← adj_comp_projOp, show A ∘ₗ projOp S = A from ha]

theorem InSupp.adj_adj {A : Op I J} (ha : InSupp S A) (hf : S.Finite) :
    adj (adj A) = A :=
  ha.adjoint.adjoint.ext ha hf fun _ _ _ => by rw [mat_adj, mat_adj, starRingEnd_self_apply]

theorem adj_comp_of_outSupp {A : Op J I} (ha : OutSupp S A) (hf : S.Finite) (B : Op I K) :
    adj (B ∘ₗ A) = adj A ∘ₗ adj B :=
  adj_comp_of_finSupp (fun _ => (ha.write _).finSupp hf) B

theorem adj_comp_of_inSupp {B : Op I K} (hb : InSupp S B) (hf : S.Finite) (A : Op J I) :
    adj (B ∘ₗ A) = adj A ∘ₗ adj B := by
  have e := adj_comp_of_outSupp (outSupp_projOp.comp A) hf B
  rw [← LinearMap.comp_assoc, show B ∘ₗ projOp S = B from hb,
    adj_projOp_comp, LinearMap.comp_assoc,
    show projOp S ∘ₗ adj B = adj B from hb.adjoint] at e
  exact e

theorem InSupp.pair_adj {A : Op I J} (ha : InSupp S A) (hf : S.Finite)
    (x : Arr I) (y : Arr J) :
    pair x (adj A y) = pair (A x) y := by
  have e := (supported_projOp S x).finSupp hf |>.pair_adj A y
  rw [ha.proj, pair_projOp, (ha.adjoint.write y).proj] at e
  exact e

/-! ## Boxed operators -/

variable {T T' : Set J} {U : Set K} {A B : Op I J}

/-- Both reads and writes only finitely many coordinates. -/
def Boxed (A : Op I J) : Prop :=
  ∃ S T, Set.Finite S ∧ Set.Finite T ∧ Box S T A

theorem Box.boxed (ha : Box S T A) (hs : S.Finite) (ht : T.Finite) :
    Boxed A :=
  ⟨_, _, hs, ht, ha⟩

theorem Box.mono (ha : Box S T A) (hs : S ⊆ S') (ht : T ⊆ T') :
    Box S' T' A :=
  ⟨ha.inp.mono hs, ha.out.mono ht⟩

theorem box_zero : Box S T 0 := ⟨inSupp_zero, outSupp_zero⟩

theorem box_diagOp (hx : Supported S x) : Box S S (diagOp x) :=
  ⟨inSupp_diagOp hx, outSupp_diagOp hx⟩

theorem box_projOp (S : Set I) : Box S S (projOp S) :=
  ⟨inSupp_projOp, outSupp_projOp⟩

theorem box_univ (A : Op I J) : Box univ univ A :=
  ⟨inSupp_univ A, outSupp_univ A⟩

theorem boxed_of_finite [Finite I] [Finite J] (A : Op I J) : Boxed A :=
  (box_univ A).boxed finite_univ finite_univ

theorem boxed_zero : Boxed (0 : Op I J) :=
  box_zero.boxed finite_empty finite_empty

theorem boxed_projOp (hs : S.Finite) : Boxed (projOp S) :=
  (box_projOp S).boxed hs hs

theorem boxed_diagOp (hx : FinSupp x) : Boxed (diagOp x) := by
  obtain ⟨s, hs, h⟩ := hx.exists_supported
  exact (box_diagOp h).boxed hs hs

theorem Boxed.common (ha : Boxed A) (hb : Boxed B) :
    ∃ S T, Set.Finite S ∧ Set.Finite T ∧ Box S T A ∧ Box S T B := by
  obtain ⟨_, _, hs, ht, h⟩ := ha
  obtain ⟨_, _, hs', ht', h'⟩ := hb
  exact ⟨_, _, hs.union hs', ht.union ht',
    h.mono subset_union_left subset_union_left,
    h'.mono subset_union_right subset_union_right⟩

theorem Box.neg (ha : Box S T A) : Box S T (-A) :=
  ⟨ha.inp.neg, ha.out.neg⟩

theorem Boxed.neg (ha : Boxed A) : Boxed (-A) := by
  obtain ⟨_, _, hs, ht, h⟩ := ha
  exact h.neg.boxed hs ht

theorem Box.smul (ha : Box S T A) (c : ℂ) : Box S T (c • A) :=
  ⟨ha.inp.smul c, ha.out.smul c⟩

theorem Boxed.smul (ha : Boxed A) (c : ℂ) : Boxed (c • A) := by
  obtain ⟨_, _, hs, ht, h⟩ := ha
  exact (h.smul c).boxed hs ht

theorem Box.add (ha : Box S T A) (hb : Box S T B) : Box S T (A + B) :=
  ⟨ha.inp.add hb.inp, ha.out.add hb.out⟩

theorem Boxed.add (ha : Boxed A) (hb : Boxed B) : Boxed (A + B) := by
  obtain ⟨_, _, hs, ht, h, g⟩ := ha.common hb
  exact (h.add g).boxed hs ht

theorem Box.sub (ha : Box S T A) (hb : Box S T B) : Box S T (A - B) :=
  ⟨ha.inp.sub hb.inp, ha.out.sub hb.out⟩

theorem Boxed.sub (ha : Boxed A) (hb : Boxed B) : Boxed (A - B) := by
  obtain ⟨_, _, hs, ht, h, g⟩ := ha.common hb
  exact (h.sub g).boxed hs ht

theorem Box.adjoint (ha : Box S T A) : Box T S (adj A) :=
  ⟨ha.out.adjoint, ha.inp.adjoint⟩

theorem Boxed.adjoint (ha : Boxed A) : Boxed (adj A) := by
  obtain ⟨_, _, hs, ht, h⟩ := ha
  exact h.adjoint.boxed ht hs

theorem Boxed.adj_adj (ha : Boxed A) : adj (adj A) = A := by
  obtain ⟨_, _, hs, -, h⟩ := ha
  exact h.inp.adj_adj hs

theorem Box.comp {C : Op J K} (hc : Box T' U C) (ha : Box S T A) :
    Box S U (C ∘ₗ A) :=
  ⟨ha.inp.comp C, hc.out.comp A⟩

theorem Boxed.comp {C : Op J K} (hc : Boxed C) (ha : Boxed A) :
    Boxed (C ∘ₗ A) := by
  obtain ⟨_, _, hs, -, h⟩ := ha
  obtain ⟨_, _, -, hu, g⟩ := hc
  exact (g.comp h).boxed hs hu

theorem box_sum {α : Type*} {s : Finset α} {A : α → Op I J}
    (h : ∀ k ∈ s, Box S T (A k)) :
    Box S T (∑ k ∈ s, A k) :=
  ⟨inSupp_sum fun _ hk => (h _ hk).inp,
    outSupp_sum fun _ hk => (h _ hk).out⟩

theorem boxed_sum {α : Type*} {s : Finset α} {A : α → Op I J}
    (h : ∀ k ∈ s, Boxed (A k)) :
    Boxed (∑ k ∈ s, A k) :=
  Finset.sum_induction _ Boxed (fun _ _ => Boxed.add) boxed_zero h

theorem Box.ext (ha : Box S T A) (hb : Box S T B) (hs : S.Finite)
    (e : ∀ j ∈ T, ∀ i ∈ S, mat A j i = mat B j i) :
    A = B := by
  refine ha.inp.ext hb.inp hs fun j i hi => ?_
  by_cases hj : j ∈ T
  · exact e j hj i hi
  · exact (ha.out.mat_eq_zero hj i).trans (hb.out.mat_eq_zero hj i).symm

theorem Boxed.ext (ha : Boxed A) (hb : Boxed B)
    (e : ∀ j i, mat A j i = mat B j i) : A = B := by
  obtain ⟨_, _, hs, -, h, g⟩ := ha.common hb
  exact h.ext g hs fun _ _ _ _ => e _ _

theorem Boxed.adj_comp (ha : Boxed A) (B : Op J K) :
    adj (B ∘ₗ A) = adj A ∘ₗ adj B := by
  obtain ⟨_, _, -, ht, h⟩ := ha
  exact adj_comp_of_outSupp h.out ht B

theorem Boxed.pair_adj (ha : Boxed A) (x : Arr I) (y : Arr J) :
    pair x (adj A y) = pair (A x) y := by
  obtain ⟨_, _, hs, -, h⟩ := ha
  exact h.inp.pair_adj hs x y

theorem Boxed.finSupp (ha : Boxed A) (x : Arr I) : FinSupp (A x) := by
  obtain ⟨_, _, -, ht, h⟩ := ha
  exact (h.out.write x).finSupp ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
