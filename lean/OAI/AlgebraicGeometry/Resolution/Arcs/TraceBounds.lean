module

public import Mathlib.RingTheory.Trace.Basic
public import OAI.Analysis.Nonarchimedean.NormedSpace.Orthogonality
public import OAI.LinearAlgebra.Unitriangular.Norm

/-!
# Transfer of unit ball bounds by traces

We index the embeddings of a finite separable extension by their values
on a single element. Vandermonde interpolation recovers the bounds for
each embedding from bounds for traces. This transfers compatibility with
Cartier frames across a fixed-field quotient.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding

open OAI.LinearAlgebra Module IsUltrametricDist

variable {Z : Type*}

private theorem list_embeddings {C : Type*} (D : Type*)
    [Field C] [Field D] [Algebra C D] [FiniteDimensional C D] [Algebra.IsSeparable C D]
    [Field Z] [IsAlgClosed Z] (σ : C →+* Z) :
    ∃ e : Fin (finrank C D) → (D →+* Z),
      Function.Injective e ∧
      (∀ τ : D →+* Z, τ ∈ Set.range e ↔ τ.comp (algebraMap C D) = σ) ∧
      ∀ x : D, ∑ i, e i x = σ (Algebra.trace C D x) := by
  let := σ.toAlgebra
  let b := (Fintype.equivFinOfCardEq (AlgHom.card C D Z)).symm
  refine ⟨fun i => (b i).toRingHom, ?_, ?_, ?_⟩
  · intro i j h
    have h' := DFunLike.congr_fun h
    exact b.injective (AlgHom.ext h')
  · intro τ
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨i, rfl⟩
      exact RingHom.ext (b i).commutes
    · obtain ⟨i, hi⟩ := b.surjective { τ with commutes' := DFunLike.congr_fun h }
      exact ⟨i, congrArg AlgHom.toRingHom hi⟩
  · intro x
    exact (b.sum_comp (fun σ => σ x)).trans (trace_eq_sum_embeddings Z).symm

variable [NormedField Z]

/-- If first moments on nodes of mutual distance `1` are bounded, the weights are
bounded, with cost depending on the size of the nodes. -/
private theorem weights_le [IsUltrametricDist Z] {ι : Type*} [Fintype ι]
    (z w : ι → Z) {r : ℝ} (hr : 1 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r)
    (hsep : Pairwise fun i j => ‖z i - z j‖ = 1)
    (hmom : ∀ k < Fintype.card ι, ‖∑ i, z i ^ k * w i‖ ≤ 1)
    (i : ι) : ‖w i‖ ≤ r ^ Fintype.card ι := by
  classical
  let S (s : Finset ι) (k : ℕ) := ∑ i, z i ^ k * w i * ∏ j ∈ s, (z i - z j)
  have aux (s k) (hk : s.card + k < Fintype.card ι) : ‖S s k‖ ≤ r ^ s.card := by
    induction s using Finset.induction_on generalizing k with
    | empty => simpa [S] using hmom k (by simpa using hk)
    | @insert j s hj ih =>
      have heq : S (insert j s) k = S s (k + 1) - z j * S s k := by
        unfold S
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.prod_insert hj, pow_succ]
        ring
      rw [Finset.card_insert_of_notMem hj] at hk ⊢
      rw [heq, sub_eq_add_neg]
      refine (norm_add_le_max ..).trans (max_le ?_ ?_)
      · exact (ih _ (by omega)).trans (pow_le_pow_right₀ hr (by omega))
      · rw [norm_neg, norm_mul, pow_succ']
        exact mul_le_mul (hz _) (ih _ (by omega)) (norm_nonneg _) (zero_le_one.trans hr)
  let s := Finset.univ.erase i
  have hcard : s.card < Fintype.card ι :=
    Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ i))
  have heq : ‖S s 0‖ = ‖w i‖ := by
    unfold S
    rw [Finset.sum_eq_single i]
    · rw [pow_zero, one_mul, norm_mul, norm_prod, Finset.prod_eq_one, mul_one]
      exact fun j hj => hsep (Finset.mem_erase.mp hj).1.symm
    · intro j hj h
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hj⟩) (sub_self _))
    · exact fun h => (h (Finset.mem_univ i)).elim
  rw [← heq]
  exact (aux s 0 hcard).trans (pow_le_pow_right₀ hr hcard.le)

/-- Power sums bound the nodes, even in positive characteristic, if they
are mutually at distance `1`. -/
private theorem nodes_le [IsUltrametricDist Z] {ι : Type*} [Fintype ι] (z : ι → Z)
    (hsep : Pairwise fun i j => ‖z i - z j‖ = 1)
    (hmom : ∀ k ≤ 2 * Fintype.card ι, ‖∑ i, z i ^ k‖ ≤ 1)
    (i : ι) : ‖z i‖ ≤ 1 := by
  by_contra! h
  let m := Fintype.card ι
  have hz (j) : ‖z j‖ ≤ ‖z i‖ := by
    by_cases e : j = i
    · exact e ▸ le_rfl
    simpa only [sub_add_cancel] using (norm_add_le_max (z j - z i) (z i)).trans
      (max_le ((hsep e).le.trans h.le) le_rfl)
  have hw : ‖z i ^ (m + 1)‖ ≤ ‖z i‖ ^ m := by
    apply weights_le z (fun j => z j ^ (m + 1)) h.le hz hsep _ i
    intro k hk
    simp only [← pow_add]
    exact hmom _ (by unfold m; omega)
  rw [norm_pow] at hw
  exact not_lt_of_ge hw (pow_lt_pow_right₀ h (Nat.lt_succ_self m))

variable {C D : Subfield Z} {I J : Type*} [Fintype I] [Fintype J]

/-- `σ` maps the unit ball in the space of coordinates `y` back into the
unit ball (apply `σ` on coefficients only). -/
def PreservesUnitBall (σ : C →+* Z) (y : I → Z) : Prop :=
  ∀ v : I → C, ‖(C.subtype ∘ v) ⬝ᵥ y‖ ≤ 1 → ‖(σ ∘ v) ⬝ᵥ y‖ ≤ 1

namespace PreservesUnitBall

/-- The same expression in coordinates, untwisted and twisted on coefficients. -/
private def Pair (σ : C →+* Z) (y : I → Z) (x x' : Z) : Prop :=
  ∃ v : I → C, (C.subtype ∘ v) ⬝ᵥ y = x ∧ (σ ∘ v) ⬝ᵥ y = x'

variable {σ : C →+* Z} {y : I → Z}

private theorem transfer (ht : PreservesUnitBall σ y) {x x' : Z} (hp : Pair σ y x x')
    (h : ‖x‖ ≤ 1) : ‖x'‖ ≤ 1 := by
  rcases hp with ⟨v, rfl, rfl⟩
  exact ht v h

private theorem Pair.zero : Pair σ y 0 0 :=
  ⟨0, by simp [dotProduct], by simp [dotProduct]⟩

private theorem Pair.add {x x' z z' : Z} (hx : Pair σ y x x') (hz : Pair σ y z z') :
    Pair σ y (x + z) (x' + z') := by
  rcases hx with ⟨v, rfl, rfl⟩
  rcases hz with ⟨w, rfl, rfl⟩
  refine ⟨v + w, ?_, ?_⟩ <;> simp [dotProduct, add_mul, Finset.sum_add_distrib]

private theorem Pair.sum {x x' : J → Z} (h : ∀ i, Pair σ y (x i) (x' i)) :
    Pair σ y (∑ i, x i) (∑ i, x' i) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using (Pair.zero (σ := σ) (y := y))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

private theorem Pair.scale (a : C) {x x' : Z} (hx : Pair σ y x x') :
    Pair σ y (a * x) (σ a * x') := by
  rcases hx with ⟨v, rfl, rfl⟩
  refine ⟨fun i => a * v i, ?_, ?_⟩ <;> simp [dotProduct, Finset.mul_sum, mul_assoc]

private theorem Pair.sub {x x' z z' : Z} (hx : Pair σ y x x') (hz : Pair σ y z z') :
    Pair σ y (x - z) (x' - z') := by
  simpa [sub_eq_add_neg] using hx.add (hz.scale (-1))

private theorem span_pair {K : Subring Z} (hK : K ≤ C.toSubring)
    (hfix : ∀ x : C, (x : Z) ∈ K → σ x = x)
    {x : Z} (hx : x ∈ Submodule.span K (Set.range y)) : Pair σ y x x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    classical
    obtain ⟨i, rfl⟩ := hx
    refine ⟨Pi.single i 1, ?_, ?_⟩ <;> simp [dotProduct, Pi.single_apply, apply_ite]
  | zero => exact Pair.zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul a _ _ h =>
    have hh := h.scale (⟨a, hK a.property⟩ : C)
    rw [hfix _ a.property] at hh
    exact hh

/-- Elements of the coordinate span within unit distance of the center stay that close. -/
theorem norm_sub_center_le_one (ht : PreservesUnitBall σ y) {K : Subring Z} (hK : K ≤ C.toSubring)
    (hfix : ∀ x : C, (x : Z) ∈ K → σ x = x) {s : Z} {a : C}
    (hspan : ({1, s} : Set Z) ⊆ Submodule.span K (Set.range y))
    (hs : ‖s - a‖ ≤ 1) : ‖s - σ a‖ ≤ 1 := by
  refine ht.transfer ?_ hs
  refine (span_pair hK hfix (hspan (by simp))).sub ?_
  simpa using (span_pair hK hfix (hspan (show (1 : Z) ∈ _ by simp))).scale a

private theorem moment_pair [Algebra C D]
    {e e' : J → D →+* Z}
    (he : ∀ b, ∑ j, e j b = (Algebra.trace C D b : Z))
    (he' : ∀ b, ∑ j, e' j b = σ (Algebra.trace C D b))
    (s : Z) (a : D) (k : ℕ) (b : D) (x : Z)
    (hx : ∀ l ≤ k, Pair σ y (s ^ l * x) (s ^ l * x)) :
    Pair σ y (∑ j, (s - e j a) ^ k * (e j b * x))
      (∑ j, (s - e' j a) ^ k * (e' j b * x)) := by
  induction k generalizing b x with
  | zero =>
    simp only [pow_zero, one_mul, ← Finset.sum_mul, he, he']
    exact Pair.scale _ (by simpa using hx 0 le_rfl)
  | succ k ih =>
    have step (f : J → D →+* Z) :
        ∑ j, (s - f j a) ^ (k + 1) * (f j b * x)
          = ∑ j, (s - f j a) ^ k * (f j b * (s * x)) -
            ∑ j, (s - f j a) ^ k * (f j (a * b) * x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [map_mul, pow_succ]
      ring
    rw [step e, step e']
    refine (ih _ _ (fun l hl => ?_)).sub (ih _ _ (fun l hl => hx l (by omega)))
    rw [← mul_assoc, ← pow_succ]
    exact hx _ (by omega)

/-- Products of powers of the center through degree `2 * m` with the coordinates
or with `1`. Spanning these products allows transfer via traces for degree `m`. -/
def momentSet (y' : J → Z) (s : Z) (m : ℕ) : Set Z :=
  Set.image2 (fun k x => s ^ k * x) (Set.Iic (2 * m)) (insert 1 (Set.range y'))

theorem momentSet_finite (y' : J → Z) (s : Z) (m : ℕ) :
    (momentSet y' s m).Finite :=
  (Set.finite_Iic _).image2 _ ((Set.finite_range y').insert 1)

omit [Fintype J] in
theorem momentSet_subset {R : Subring Z} {y' : J → Z} {s : Z} {m : ℕ}
    (hy : ∀ j, y' j ∈ R) (hs : s ∈ R) : momentSet y' s m ⊆ R := by
  rintro _ ⟨k, -, x, hx, rfl⟩
  refine R.mul_mem (R.pow_mem hs k) ?_
  rcases hx with rfl | ⟨j, rfl⟩
  · exact R.one_mem
  · exact hy j

/-- Transfer of the ball test.
Let `D/C` have degree `m`. Suppose `s - e(a)` is integral for every `C`-embedding
`e` of `D`, and all such embeddings respect the unit ball for `y'`. To transfer
this property to *twisted* embeddings (i.e., over `σ`), it suffices that the twisted
embeddings stay a unit apart on `a` and that `σ` respects the unit ball for
a family `y` spanning `momentSet y' s m` over a ring fixed by `σ`.

We compare integrality by taking traces of the test expression after multiplying
by powers of `s - e(a)`, up through exponent `2m`. -/
theorem lift [IsUltrametricDist Z] [IsAlgClosed Z]
    [Algebra C D] [FiniteDimensional C D] [Algebra.IsSeparable C D]
    (ht : PreservesUnitBall σ y)
    {y' : J → Z} {a : D} {s : Z}
    (hbase : ∀ e : D →+* Z, e.comp (algebraMap C D) = C.subtype →
      ‖s - e a‖ ≤ 1 ∧ PreservesUnitBall e y')
    (hsep : ∀ e₁ e₂ : D →+* Z, e₁.comp (algebraMap C D) = σ →
      e₂.comp (algebraMap C D) = σ → e₁ ≠ e₂ → ‖e₁ a - e₂ a‖ = 1)
    {K : Subring Z} (hK : K ≤ C.toSubring)
    (hfix : ∀ x : C, (x : Z) ∈ K → σ x = x)
    (hspan : momentSet y' s (finrank C D) ⊆ Submodule.span K (Set.range y))
    (τ : D →+* Z) (hτ : τ.comp (algebraMap C D) = σ) :
    ‖s - τ a‖ ≤ 1 ∧ PreservesUnitBall τ y' := by
  obtain ⟨e, -, he, hte⟩ := list_embeddings D C.subtype
  obtain ⟨f, hf_inj, hf, htf⟩ := list_embeddings D σ
  obtain ⟨i, rfl⟩ := (hf τ).mpr hτ
  let z i := s - f i a
  have hz : Pairwise fun i j => ‖z i - z j‖ = 1 := by
    intro i j hij
    dsimp [z]
    rw [sub_sub_sub_cancel_left]
    exact hsep _ _ ((hf _).mp ⟨_, rfl⟩) ((hf _).mp ⟨_, rfl⟩) (hf_inj.ne hij.symm)
  have heTest j := hbase (e j) ((he _).mp ⟨_, rfl⟩)
  have hp (k) (hk : k ≤ 2 * finrank C D) (b : D) (x : Z) (hx : x ∈ insert 1 (Set.range y')) :=
    moment_pair (y := y) hte htf s a k b x (fun l hl =>
      span_pair hK hfix (hspan ⟨l, hl.trans hk, x, hx, rfl⟩))
  have hzsmall (i) : ‖z i‖ ≤ 1 := by
    apply nodes_le z hz _ i
    intro k hk
    rw [Fintype.card_fin] at hk
    have h := hp k hk 1 1 (by simp)
    simp only [map_one, mul_one] at h
    apply ht.transfer h
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (heTest j).1
  refine ⟨hzsmall i, ?_⟩
  intro v hv
  let w (τ : D →+* Z) := (τ ∘ v) ⬝ᵥ y'
  refine (weights_le z (fun i => w (f i)) le_rfl hzsmall hz ?_ i).trans (one_pow _).le
  intro k hk
  refine ht.transfer (x := ∑ j, (s - e j a) ^ k * w (e j)) ?_ ?_
  · simp only [w, z, dotProduct, Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Pair.sum fun j => hp k ?_ (v j) (y' j) (Or.inr ⟨_, rfl⟩)
    rw [Fintype.card_fin] at hk
    omega
  · refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (heTest j).1)).trans
      ((heTest j).2 _ hv)

/-! ### Translation to frame compatibility -/

open OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.NormedSpace

variable [IsUltrametricDist Z] {n : ℕ}
variable {M : Subfield Z}

private theorem dot_integral {v w : Fin n → Z}
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) : ‖v ⬝ᵥ w‖ ≤ 1 := by
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans (hw i)

/-- A compatible frame respects the unit ball. -/
theorem of_frame {y : Fin n → Z} {g : Unitriangular n D}
    (hon : OrthonormalFamily D ((Unitriangular.map D.subtype g).actVec y))
    {σ : D →+* Z} (hσ : Isometry σ)
    (h : ‖Unitriangular.map σ g / Unitriangular.map D.subtype g‖ ≤ 1) : PreservesUnitBall σ y := by
  intro v hv
  let w := Matrix.vecMul v g⁻¹.toMatrix
  have decomp (τ : D →+* Z) :
      (τ ∘ v) ⬝ᵥ y = (τ ∘ w) ⬝ᵥ ((Unitriangular.map τ g).actVec y) := by
    have hw : Matrix.vecMul w g.toMatrix = v := by
      unfold w
      rw [Matrix.vecMul_vecMul, ← Unitriangular.toMatrix_mul, inv_mul_cancel,
        Unitriangular.toMatrix_one, Matrix.vecMul_one]
    have hw' : τ ∘ v = Matrix.vecMul (τ ∘ w) (Unitriangular.map τ g).toMatrix := by
      rw [← hw]
      exact funext (τ.map_vecMul _ _)
    rw [hw', ← Matrix.dotProduct_mulVec]
    rfl
  rw [decomp] at hv ⊢
  apply dot_integral
  · intro i
    rw [Function.comp_apply, hσ.norm_map_of_map_zero (map_zero σ)]
    exact (hon.coeff_le _ w i (Finset.mem_univ _)).trans hv
  · intro i
    rw [← div_mul_cancel (Unitriangular.map σ g) (Unitriangular.map D.subtype g),
      Unitriangular.actVec_mul]
    exact dot_integral (Unitriangular.norm_le_one_iff.mp h i) (fun j => (hon.norm_eq_one j).le)

variable [Algebra D M] [IsScalarTower D M Z] [FiniteDimensional D M] [IsGalois D M]

private theorem bound_of_trace_one {y : Fin n → Z}
    (hon : OrthonormalFamily D y) (r : Fin n → M)
    (hisom : ∀ γ : Gal(M/D), Isometry γ)
    (ht : ∃ t : M, ‖t‖ ≤ 1 ∧ ∑ γ : Gal(M/D), γ t = 1)
    (h : ∀ γ : Gal(M/D), ‖(M.subtype ∘ γ ∘ r) ⬝ᵥ y‖ ≤ 1)
    (j : Fin n) : ‖r j‖ ≤ 1 := by
  by_contra! hn
  obtain ⟨t, ht, ht'⟩ := ht
  let d := t / r j
  let b := fun k => Algebra.trace D M (d * r k)
  have hb : b j = 1 := by
    apply (algebraMap D M).injective
    have hd : d * r j = t := div_mul_cancel₀ _
      (norm_pos_iff.mp (zero_lt_one.trans hn))
    unfold b
    rw [hd, trace_eq_sum_automorphisms, ht', map_one]
  have sum_id : (D.subtype ∘ b) ⬝ᵥ y =
      ∑ γ : Gal(M/D), (γ d : Z) * ((M.subtype ∘ γ ∘ r) ⬝ᵥ y) := by
    simp only [dotProduct, Finset.mul_sum, Function.comp_apply]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    change algebraMap D Z (b k) * _ = _
    rw [IsScalarTower.algebraMap_apply D M Z, trace_eq_sum_automorphisms,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [map_mul, map_mul, mul_assoc]
    rfl
  have hd : ‖d‖ < 1 := by
    rw [show d = t / r j from rfl, norm_div]
    exact (div_lt_one (zero_lt_one.trans hn)).mpr (ht.trans_lt hn)
  refine not_le_of_gt hd ?_
  calc
    1 = ‖b j‖ := by rw [hb, norm_one]
    _ ≤ ‖(D.subtype ∘ b) ⬝ᵥ y‖ := hon.coeff_le _ b j (Finset.mem_univ _)
    _ ≤ ‖d‖ := by
      rw [sum_id]
      refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun γ _ => ?_
      rw [norm_mul]
      change ‖γ d‖ * _ ≤ _
      rw [(hisom γ).norm_map_of_map_zero (map_zero _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (h γ)

/-- Conversely, for an unramified target the ball test along with all its
conjugates implies frame compatibility. -/
theorem frame_of_conjugates {y : Fin n → Z} {g : Unitriangular n D}
    (hon : OrthonormalFamily D ((Unitriangular.map D.subtype g).actVec y))
    (hisom : ∀ γ : Gal(M/D), Isometry γ)
    (ht : ∃ t : M, ‖t‖ ≤ 1 ∧ ∑ γ : Gal(M/D), γ t = 1)
    (σ : D →+* M)
    (h : ∀ γ : Gal(M/D), PreservesUnitBall (M.subtype.comp (γ.toAlgHom.toRingHom.comp σ)) y) :
    ‖Unitriangular.map (M.subtype.comp σ) g / Unitriangular.map D.subtype g‖ ≤ 1 := by
  let u := Unitriangular.map σ g / Unitriangular.map (algebraMap D M) g
  have hu (f : M →+* Z) (hf : f.comp (algebraMap D M) = D.subtype) :
      Unitriangular.map f u = Unitriangular.map (f.comp σ) g / Unitriangular.map D.subtype g := by
    rw [← hf, Unitriangular.map_comp, Unitriangular.map_comp, ← map_div]
  have hsub (x : D) : M.subtype (algebraMap D M x) = D.subtype x :=
    (IsScalarTower.algebraMap_apply D M Z x).symm
  rw [← hu _ (RingHom.ext hsub)]
  refine Unitriangular.norm_le_one_iff.mpr ?_
  intro i j
  refine bound_of_trace_one hon (u i) hisom ht ?_ j
  intro γ
  let f := M.subtype.comp γ.toAlgHom.toRingHom
  have hf : f.comp (algebraMap D M) = D.subtype :=
    RingHom.ext fun x => (congrArg _ (γ.commutes x)).trans (hsub x)
  change ‖(Unitriangular.map f u).actVec ((Unitriangular.map D.subtype g).actVec y) i‖ ≤ 1
  rw [← Unitriangular.actVec_mul, hu f hf, div_mul_cancel]
  exact h γ (g i) (hon.norm_eq_one i).le

end PreservesUnitBall
end OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
