module

public import OAI.MathematicalPhysics.NewtonianGravity.Algebra
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam.PolyBCH
import OAI.MathematicalPhysics.NewtonianGravity.NC.Scalar

/-!
# Prediction predicate for polynomial Hamiltonians

In particular the variable-length BCH formula: if the number of input
letters is short, then for each fixed BCH order the number of words is
also short. We predict the summands using random access into the input,
then the total via the long sum rule. As elsewhere the analytic bounds
for stable evaluation on predicted operands are built into the predicate.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter NC

variable {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {d : ℕ}
  (o : Outer κ) {ι : κ → Type} (C : ∀ k, Ctx (ι k)) {S : κ → Set E}

/-- A uniform degree bound and predictable coefficients. -/
@[nc_pred] structure PolyCheap
    (H : ∀ k, PolyHam d (LGerm (C k).l (S k) ℝ)) : Prop where
  finite : ∃ n, ∀ᶠ k in o.l, (H k).totalDegree ≤ n
  coeff : ∀ m, GCheap o C (fun k => (H k).coeff m)

end OAI.MathematicalPhysics.NewtonianGravity.Three

end
end

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.GCheap

open NC

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

variable {κ : Type} {o : Outer κ} {ι : κ → Type} {C : ∀ k, Ctx (ι k)}
  {S : κ → Set E} {f : ∀ k, LGerm (C k).l (S k) F}
  {a b : ∀ k, LGerm (C k).l (S k) ℝ}

variable {π : ∀ k, Tensor (ADom.local (C k).l (S k))}

@[nc]
theorem ham (hπ : GCheap o C (fun k => (π k).tensor))
    (ha : GCheap o C a) (big : o.Big C) :
    GCheap o C (fun k => (π k).ham (a k)) :=
  hπ.app (ha.der big) big

@[nc]
theorem act [CompleteSpace F] (hπ : GCheap o C (fun k => (π k).tensor))
    (hf : GCheap o C f) (ha : GCheap o C a) (big : o.Big C) :
    GCheap o C (fun k => (π k).act (f k) (a k)) :=
  hf.dir (hπ.ham ha big) big

@[nc]
theorem pb (hπ : GCheap o C (fun k => (π k).tensor))
    (ha : GCheap o C a) (hb : GCheap o C b) (big : o.Big C) :
    GCheap o C (fun k => (π k).pb (a k) (b k)) :=
  hπ.act ha hb big

end OAI.MathematicalPhysics.NewtonianGravity.Three.GCheap

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.PolyCheap
open NC Filter PolyHam

variable {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  {d : ℕ} {S : κ → Set E} {o : Outer κ} {ι δ : κ → Type}
  {C : ∀ k, Ctx (ι k)} {D : ∀ k, Ctx (δ k)}
  {H K : ∀ k, PolyHam d (LGerm (C k).l (S k) ℝ)}
  {a : ∀ k, LGerm (C k).l (S k) ℝ}

open MvPolynomial hiding C

theorem congr (h : PolyCheap o C H) (e : ∀ᶠ k in o.l, H k = K k) : PolyCheap o C K where
  finite := h.finite.imp fun _ hn => by
    filter_upwards [hn, e] with k h g; rwa [← g]
  coeff m := (h.coeff m).congr (e.mono fun _ he => congrArg (fun p => AddMonoidAlgebra.coeff p m) he)

theorem reidx' (h : PolyCheap o C H) (big : o.Big D)
    {p : ∀ k, δ k → ι k} (e : o.Ext C D p)
    {L : ∀ k, PolyHam d (LGerm (D k).l (S k) ℝ)}
    (he : ∀ᶠ k in o.l, ∀ hp : Tendsto (p k) (D k).l (C k).l, L k = (H k).reidx hp) :
    PolyCheap o D L where
  finite := h.finite.imp fun _ hh => by
    filter_upwards [hh, he, e.tendsto] with k h g hp
    rw [g hp]
    exact (totalDegree_reidx_le ..).trans h
  coeff m := (h.coeff m).reidx' big e (he.mono fun k g hp => by rw [g hp, coeff_reidx])

theorem reidx (h : PolyCheap o C H) (big : o.Big D)
    {p : ∀ k, δ k → ι k} (e : o.Ext C D p) (hp : ∀ k, Tendsto (p k) (D k).l (C k).l) :
    PolyCheap o D (fun k => (H k).reidx (hp k)) :=
  h.reidx' big e (.of_forall fun _ _ => rfl)

@[nc]
theorem zero (big : o.Big C) :
    PolyCheap o C (fun k => (0 : PolyHam d (LGerm (C k).l (S k) ℝ))) where
  finite := ⟨0, .of_forall fun _ => totalDegree_zero.le⟩
  coeff m := by simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact GCheap.zero big

@[nc]
theorem add (h : PolyCheap o C H) (g : PolyCheap o C K) (big : o.Big C) :
    PolyCheap o C (fun k => H k + K k) where
  finite := by
    obtain ⟨m, hm⟩ := h.finite
    obtain ⟨n, hn⟩ := g.finite
    exact ⟨max m n, (hm.and hn).mono fun _ b =>
      (totalDegree_add ..).trans (max_le_max b.1 b.2)⟩
  coeff m := by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact (h.coeff m).add (g.coeff m) big

@[nc]
theorem neg (h : PolyCheap o C H) (big : o.Big C) :
    PolyCheap o C (fun k => -H k) where
  finite := by simp only [totalDegree_neg]; exact h.finite
  coeff m := by simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact (h.coeff m).neg big

@[nc]
theorem sub (h : PolyCheap o C H) (g : PolyCheap o C K) (big : o.Big C) :
    PolyCheap o C (fun k => H k - K k) := by
  simp only [sub_eq_add_neg]
  exact h.add (g.neg big) big

@[nc]
theorem sum {A : Type} {s : Finset A} {P : ∀ k, A → PolyHam d (LGerm (C k).l (S k) ℝ)}
    (h : ∀ i ∈ s, PolyCheap o C (fun k => P k i)) (big : o.Big C) :
    PolyCheap o C (fun k => ∑ i ∈ s, P k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero big
  | @insert _ _ hx ih =>
    simp only [Finset.sum_insert hx]
    exact add (h _ (Finset.mem_insert_self ..))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) big

@[nc]
theorem monomial (m : Index d) (h : GCheap o C a) (big : o.Big C) :
    PolyCheap o C (fun k => monomial m (a k)) where
  finite := ⟨_, .of_forall fun _ => totalDegree_monomial_le ..⟩
  coeff j := by simp only [coeff_monomial]; split <;> first | exact h | exact GCheap.zero big

@[nc]
theorem ofBase (h : GCheap o C a) (big : o.Big C) :
    PolyCheap o C (fun k => (MvPolynomial.C (a k) : PolyHam d _)) :=
  monomial 0 h big

@[nc]
theorem mul (h : PolyCheap o C H) (g : PolyCheap o C K) (big : o.Big C) :
    PolyCheap o C (fun k => H k * K k) where
  finite := by
    obtain ⟨m, hm⟩ := h.finite
    obtain ⟨n, hn⟩ := g.finite
    exact ⟨m + n, (hm.and hn).mono fun _ b =>
      (totalDegree_mul ..).trans (Nat.add_le_add b.1 b.2)⟩
  coeff m := by
    simp only [coeff_mul]
    exact GCheap.sum (fun _ _ => (h.coeff _).mul (g.coeff _) big) big

@[nc]
theorem smul (ha : GCheap o C a) (h : PolyCheap o C H) (big : o.Big C) :
    PolyCheap o C (fun k => a k • H k) := by
  simp only [smul_eq_C_mul]
  exact (ofBase ha big).mul h big

@[nc]
theorem scale {r} (hr : o.Cheap C r) (h : PolyCheap o C H) (big : o.Big C) :
    PolyCheap o C (fun k => (H k).scale (r k)) :=
  smul (.const hr big) h big

@[nc]
theorem const_smul {r : κ → ℝ} (hr : ∀ k, NCConst (r k)) (h : PolyCheap o C H)
    (big : o.Big C) :
    PolyCheap o C (fun k => r k • H k) := by
  simp only [← scale_const]
  exact scale (.const hr big) h big

theorem support (h : PolyCheap o C H) :
    ∃ s, ∀ᶠ k in o.l, (H k).support ⊆ s := by
  obtain ⟨n, hn⟩ := h.finite
  refine ⟨(Finsupp.finite_of_degree_le n).toFinset, hn.mono fun k hk m hm => ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact (Finset.le_sup (f := fun e => Finsupp.degree e) hm).trans hk

/-- Prediction for all coefficients simultaneously (only finitely many needed). -/
theorem all_pred (h : PolyCheap o C H) (big : o.Big C) {r : ℝ}
    (hr : 0 < r) (p : ℝ) :
    ∀ᶠ k in o.l, ∀ m, GPred (C k) r p ((H k).coeff m) := by
  obtain ⟨s, hs⟩ := h.support
  have hz : GCheap o C (fun k => (0 : LGerm (C k).l (S k) ℝ)) := .zero big
  filter_upwards [hs, eventually_all.mpr (fun m : s => (h.coeff m).pred r hr p),
    hz.pred r hr p] with k hk hg hz m
  by_cases e : (H k).coeff m = 0
  · rw [e]; exact hz
  · exact hg ⟨m, hk (MvPolynomial.mem_support_iff.mpr e)⟩

theorem as_sum (h : PolyCheap o C H) :
    ∃ s : Finset (Index d), ∀ᶠ k in o.l,
      H k = ∑ m ∈ s, MvPolynomial.monomial m ((H k).coeff m) :=
  h.support.imp fun _ hs => hs.mono fun k hk =>
    (H k).as_sum.trans (Finset.sum_subset hk fun _ _ hm => by
      rw [notMem_support_iff.mp hm, map_zero])

/-- Induct up to eventual equality (the support is uniformly finite
only eventually). -/
theorem induction
    {P : (∀ k, PolyHam d (LGerm (C k).l (S k) ℝ)) → Prop}
    (h : PolyCheap o C H) (big : o.Big C)
    (single : ∀ (m : Index d) {a}, GCheap o C a →
      P (fun k => MvPolynomial.monomial m (a k)))
    (add : ∀ {x y}, P x → P y → P (fun k => x k + y k))
    (congr : ∀ {x y}, P x → (∀ᶠ k in o.l, x k = y k) → P y) : P H := by
  obtain ⟨s, hs⟩ := h.as_sum
  refine congr ?_ (hs.mono fun _ => Eq.symm)
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using single 0 (GCheap.zero big)
  | @insert m _ hm ih =>
    simp only [Finset.sum_insert hm]
    exact add (single m (h.coeff m)) ih

private theorem nc_rat (q : ℚ) : NCConst (q : ℝ) := fun _ _ => RunsR.real_ratCast q

@[nc]
theorem rat_smul (q : κ → ℚ) (h : PolyCheap o C H) (big : o.Big C) :
    PolyCheap o C (fun k => q k • H k) := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ]
  exact const_smul (fun k => nc_rat (q k)) h big

private theorem natCast (big : o.Big C) (n : ℕ) :
    GCheap o C (fun k => (n : LGerm (C k).l (S k) ℝ)) := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact GCheap.zero big
  | succ _ h => simp only [Nat.cast_succ]; exact h.add (GCheap.one big) big

@[nc]
theorem pderiv (i : Axis d) (h : PolyCheap o C H) (big : o.Big C) :
    PolyCheap o C (fun k => pderiv i (H k)) := by
  refine h.induction (P := fun f => PolyCheap o C (fun k => MvPolynomial.pderiv i (f k))) big ?_ ?_ ?_
  · intro m a ha
    simp only [pderiv_monomial]
    exact monomial _ (ha.mul (natCast big _) big) big
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy big
  · intro x y hx he
    exact hx.congr (he.mono fun _ => congrArg _)

variable {π : ∀ k, Tensor (ADom.local (C k).l (S k))}

@[nc]
theorem pb_base (h : PolyCheap o C H) (g : PolyCheap o C K)
    (ht : GCheap o C (fun k => (π k).tensor)) (big : o.Big C) :
    PolyCheap o C (fun k => letI := (π k).poisson; pbBase (H k) (K k)) := by
  let P (x y : ∀ k, PolyHam d (LGerm (C k).l (S k) ℝ)) :=
    PolyCheap o C (fun k => letI := (π k).poisson; pbBase (x k) (y k))
  refine h.induction (P := fun x => P x K) big ?_ ?_ ?_
  · intro m a ha
    refine g.induction (P := P _) big ?_ ?_ ?_
    · intro n b hb
      simp only [P, pbBase_mono]
      exact monomial _ (GCheap.pb ht ha hb big) big
    · intro x y hx hy
      simp only [P, pbBase_add]
      exact add hx hy big
    · intro x y hx he
      exact congr hx (he.mono fun k e => by rw [e])
  · intro x y hx hy
    simp only [P, add_pbBase]
    exact add hx hy big
  · intro x y hx he
    exact congr hx (he.mono fun k e => by rw [e])

@[nc]
theorem pb (h : PolyCheap o C H) (g : PolyCheap o C K)
    (ht : GCheap o C (fun k => (π k).tensor)) (big : o.Big C) :
    PolyCheap o C (fun k => letI := (π k).poisson; pb (H k) (K k)) := by
  simp only [pb_def, pbPair]
  nc

variable {s : ∀ k, (LGerm (C k).l (S k) ℝ)ˣ}

@[nc]
theorem factor (hs : GCheap o C (fun k => (s k).val))
    (hi : GCheap o C (fun k => (s k)⁻¹.val)) (m : ℕ) (big : o.Big C) :
    GCheap o C (fun k => (factor (s k) m).val) := by
  unfold PolyHam.factor
  cases beta m with
  | ofNat n => exact hs.pow n big
  | negSucc n => simpa only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val] using hi.pow (n + 1) big

@[nc]
theorem nmono (hs : GCheap o C (fun k => (s k).val))
    (hi : GCheap o C (fun k => (s k)⁻¹.val)) (m : Index d)
    (ha : GCheap o C a) (big : o.Big C) :
    PolyCheap o C (fun k => nmono (s k) m (a k)) := by
  simp only [nmono_def]
  exact monomial _ ((factor hs hi _ big).mul ha big) big

@[nc]
theorem ncoeff (h : PolyCheap o C H) (hs : GCheap o C (fun k => (s k).val))
    (hi : GCheap o C (fun k => (s k)⁻¹.val)) (m : Index d) (big : o.Big C) :
    GCheap o C (fun k => ncoeff (s k) m (H k)) := by
  have hinv : GCheap o C (fun k => ((s k)⁻¹)⁻¹.val) := by simp only [inv_inv]; exact hs
  simp only [ncoeff_def, PolyHam.factor, ← inv_zpow]
  exact (factor hi hinv _ big).mul (h.coeff _) big

theorem aggregate {J : ∀ k, ι k → Type} [∀ k i, Fintype (J k i)]
    {len : ∀ k, ι k → ℕ} (e : ∀ k i, J k i ≃ Fin (len k i))
    {P : ∀ k, PolyHam d (LGerm (widen (C k).l (J k)) (S k) ℝ)}
    (h : PolyCheap o (fun k => (C k).widen (J k) (fun i y => (e k i y).val)) P)
    (hlen : o.Free C len) (hshort : o.Short C len)
    {w} (hw : o.Cheap C w) (big : o.Big C) :
    PolyCheap o C (fun k => (P k).aggregate (J k) (w k)) where
  finite := h.finite.imp fun _ hf =>
    hf.mono fun _ hm => (totalDegree_aggregate_le ..).trans hm
  coeff m := by
    simp only [coeff_aggregate]
    exact GCheap.aggregate e (h.coeff m) hlen hshort hw big

/-! ## BCH -/

@[nc]
theorem pbIter (n : ℕ) (h : PolyCheap o C H) (g : PolyCheap o C K)
    (ht : GCheap o C (fun k => (π k).tensor)) (big : o.Big C) :
    PolyCheap o C (fun k => letI := (π k).poisson; pbIter n (H k) (K k)) := by
  induction n with
  | zero => exact g
  | succ n ih => simp only [pbIter_succ]; exact h.pb ih ht big

@[nc]
theorem pbExp (n : ℕ) (h : PolyCheap o C H) (g : PolyCheap o C K)
    (ht : GCheap o C (fun k => (π k).tensor)) (big : o.Big C) :
    PolyCheap o C (fun k => letI := (π k).poisson; pbExp n (H k) (K k)) := by
  simp only [pbExp_def]
  exact sum (fun _ _ => rat_smul _ (pbIter _ h g ht big) big) big

@[nc]
theorem pbNest {n : ℕ} {x : ∀ k, Fin n → PolyHam d (LGerm (C k).l (S k) ℝ)}
    (h : ∀ i, PolyCheap o C (fun k => x k i))
    (ht : GCheap o C (fun k => (π k).tensor)) (big : o.Big C) :
    PolyCheap o C (fun k => letI := (π k).poisson; pbNest n (x k)) := by
  induction n with
  | zero => exact zero big
  | succ n ih =>
    cases n with
    | zero => exact h 0
    | succ n =>
      simp only [pbNest_succ (Nat.succ_pos _)]
      refine pb (h 0) (ih ?_) ht big
      exact fun i => h i.succ

private theorem test_all {A : Type} [Fintype A] {p : ∀ k, ι k → A → Prop}
    (h : ∀ a, o.Free C (fun k i => p k i a)) : o.Free C (fun k i => ∀ a, p k i a) := by
  classical
  suffices ∀ s : Finset A, o.Free C (fun k i => ∀ a ∈ s, p k i a) by
    simpa only [Finset.mem_univ, forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    exact Outer.Free.const _
  | @insert a _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact (h a).and ih

/-- Lookup in a fixed finite table of rational coefficients. -/
private theorem lookup {A : Type} [Fintype A] {x : ∀ k, ι k → A}
    (h : ∀ a, o.Free C (fun k i => x k i = a)) (big : o.Big C) (f : A → ℚ) :
    o.Cheap C (fun k i => (f (x k i) : ℝ)) := by
  classical
  suffices ∀ s : Finset A, o.Cheap C (fun k i =>
      if x k i ∈ s then (f (x k i) : ℝ) else ((0 : ℚ) : ℝ)) by
    simpa only [Finset.mem_univ, ite_true] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ite_false]
    exact Outer.Cheap.const (fun _ => nc_rat 0) big
  | @insert a _ _ ih =>
    refine (Outer.Cheap.ite (h a) (.const (fun _ => nc_rat (f a)) big) ih big).congr ?_
    refine .of_forall fun _ => .of_forall fun _ => ?_
    simp only [Finset.mem_insert, ite_or]
    split
    · rename_i h
      rw [h]
    · rfl

open BCH (Word wordCoeff wordProj wordProj_tendsto)
variable {n : ℕ}

private theorem coeffCheap {m : ∀ k, ι k → ℕ} (x : ∀ k i, Word (m k) n i)
    (h : ∀ a, o.Free C (fun k i => (x k i a).val)) (big : o.Big C) :
    o.Cheap C (fun k i => (BCH.coeff (x k i) : ℝ)) := by
  simp only [BCH.coeff_table]
  refine lookup (fun t => ?_) big _
  simp only [funext_iff]
  refine test_all (fun a => test_all (fun b => ?_))
  exact ((h a).lt (h b)).decide.eq (.const (fun _ => t a b))

private theorem oneCheap (big : o.Big C) : o.Cheap C (fun _ _ => (1 : ℝ)) :=
  Outer.Cheap.const (fun _ => by simpa only [Rat.cast_one] using nc_rat 1) big

private theorem digit {m : ℕ} (x : Fin n → Fin m) (a : Fin n) :
    (finFunctionFinEquiv x).val / m ^ a.val % m = (x a).val :=
  congrArg (fun f : Fin n → Fin m => (f a).val) (finFunctionFinEquiv.symm_apply_apply x)

variable {m : ∀ k, ι k → ℕ}
  {P : ∀ k, PolyHam d (LGerm (widen (C k).l (fun i => Fin (m k i))) (S k) ℝ)}

@[nc]
theorem vterm (n : ℕ)
    (h : PolyCheap o (fun k => (C k).widen (fun i => Fin (m k i)) (fun _ => Fin.val)) P)
    (ht : GCheap o C (fun k => (π k).tensor))
    (hm : o.Free C m) (hs : o.Short C m) (big : o.Big C) :
    PolyCheap o C (fun k => vterm (π k) n (m k) (P k)) := by
  let J k := Word (m k) n
  let e (k) (i) : J k i ≃ Fin (m k i ^ n) := finFunctionFinEquiv
  let addr k i j := (e k i j).val
  let W k := (C k).widen (J k) (addr k)
  have short := hs.pow big n
  refine aggregate e ?_ (hm.pow _) short (oneCheap big) big
  change PolyCheap o W _
  have hw : o.Ext C W (fun _ => Sigma.fst) := Outer.Ext.widen ..
  have bigw := big.lift hw
  have ha : o.Free W (fun k z => addr k z.1 z.2) :=
    short.free_addr (fun k i j => (e k i j).isLt)
  have hd (a : Fin n) : o.Free W (fun _ z => (z.2 a).val) := by
    have hm' := hm.lift hw
    exact ((ha.div (hm'.pow (fun _ => a.val))).mod hm').congr
      (.of_forall fun _ => .of_forall fun _ => digit ..)
  have hc : o.Cheap W (fun k => wordCoeff (m k) n) :=
    coeffCheap (C := W) (n := n) (m := fun k z => m k z.1) (fun _ z => z.2) hd bigw
  unfold wordTerm
  refine smul (.const hc bigw) ?_ bigw
  refine pbNest ?_ ?_ bigw
  · intro a
    exact h.reidx bigw (Outer.Ext.of_widen (q := fun k => wordProj (m k) a) hw (hd a))
      (fun k => wordProj_tendsto a)
  · exact ht.reidx bigw hw (fun k => tendsto_widen_fst)

@[nc]
theorem vtrunc (n : ℕ)
    (h : PolyCheap o (fun k => (C k).widen (fun i => Fin (m k i)) (fun _ => Fin.val)) P)
    (ht : GCheap o C (fun k => (π k).tensor))
    (hm : o.Free C m) (hs : o.Short C m) (big : o.Big C) :
    PolyCheap o C (fun k => vtrunc (π k) n (m k) (P k)) :=
  sum (fun i _ => vterm i h ht hm hs big) big

@[nc]
theorem vhigher (n : ℕ)
    (h : PolyCheap o (fun k => (C k).widen (fun i => Fin (m k i)) (fun _ => Fin.val)) P)
    (ht : GCheap o C (fun k => (π k).tensor))
    (hm : o.Free C m) (hs : o.Short C m) (big : o.Big C) :
    PolyCheap o C (fun k => vhigher (π k) n (m k) (P k)) :=
  (vtrunc n h ht hm hs big).sub
    (aggregate (fun _ _ => .refl _) h hm hs (oneCheap big) big) big

end OAI.MathematicalPhysics.NewtonianGravity.Three.PolyCheap
