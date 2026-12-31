module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Scalar
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam.PolyBCH
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# The weight criterion and calibrated ticks

The coefficient-offset grading respects Poisson brackets: between pure
base Hamiltonians or with one positive-degree monomial, size adds and
we even gain powers. Between two positive degrees the same holds for
the *base-bracket term*; only the offset-bracket term, differentiating
the monomials, has no gain (except when it returns to degree zero).
This is decisive for the cleanup and compiler estimates of §§CG–CH.

In particular we have:
* bracket closure with a strengthened estimate at the constant
  coefficient;
* stability of ticks under truncated nominal transport;
* arbitrarily small tail estimates in this transport, by inclining
  the weights according to degree in the opposite variables;
* weight estimates for variable-length BCH with its nonlinear part
  separately bounded.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
open Filter Asymptotics PolyHam

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}
  {J : ι → Type} [∀ i, Fintype (J i)]
  {D : Dim} {M : Model D l} {p q : ℝ} {r v : ι → ℝ}

theorem reidx_ncoeff (M : Model D l) (e : Tendsto ρ u l) (m) (H : NHam D l) :
    (ncoeff M.s m H).reidx e = ncoeff (M.reindex e).s m (H.reidx e) := by
  rw [← M.map_s]
  exact (ncoeff_map M.s (AGerm.reidxHom e).toRingHom m H).symm

theorem ncoeff_aggregate (M : Model D l) (v : ι → ℝ) (m) (F : NHam D (widen l J)) :
    ncoeff M.s m (F.aggregate J v) = (ncoeff (M.wide J).s m F).aggregate J v := by
  rw [ncoeff_def, ncoeff_def, coeff_aggregate, ← AGerm.aggregate_mul_right,
    Model.wide, ← M.map_s, factor, factor, ← map_zpow, ← map_inv]
  rfl

/-! ## Weight -/

/-- We use the polynomial coefficient spaces, to share the bracket
calculation with the formal weight proof of §CHwords. -/
private def bases (M : Model D l) (p : ℝ) : Submodule ℚ (NGerm D l ℝ) where
  carrier := {f | M.Pure p f}
  zero_mem' := Pure.zero
  add_mem' := Pure.add
  smul_mem' q _ h := Pure.rat_smul h q

private def units (M : Model D l) (p : ℝ) : Submodule ℚ (NGerm D l ℝ) where
  carrier := {f | M.Unitless p f}
  zero_mem' := Unitless.zero
  add_mem' := Unitless.add
  smul_mem' q _ h := Unitless.rat_smul h q

variable {H K : NHam D l}

private def region (M : Model D l) (p q : ℝ) : Submodule ℚ (NHam D l) :=
  space M.s (bases M p) (fun _ => units M q)

private theorem mem_region (hp : q - 0.005 ≤ p) :
    H ∈ region M p q ↔ M.Pure p (H.coeff 0) ∧ M.Offsets q H :=
  mem_space_saturated (P := bases M p) (A := fun _ => units M q)
    (fun _ h => (Unitless.to_pure h).mono hp)

private theorem weight_iff :
    M.Weight p H ↔ H ∈ region M (p + 0.0011) p := by
  rw [mem_region (by est)]
  exact ⟨fun h => ⟨h.base, h.offsets⟩, fun h => ⟨h.1, h.2⟩⟩

theorem Pure.weight_C {f} (h : M.Pure (p + 0.0011) f) :
    M.Weight p (MvPolynomial.C f) :=
  weight_iff.mpr (C_mem_space h)

theorem Unitless.weight_nmono {f} (h : M.Unitless p f) (m) :
    M.Weight p (nmono M.s m f) :=
  weight_iff.mpr (nmono_mem_space h)

theorem Unitless.shape {t} (h : M.Unitless p t) (g : Shape D.d) :
    M.Weight p (g.ham M.s t) :=
  (h.rat_smul g.coeff).weight_nmono g.index

private theorem offsets_mono {F : NHam D l} (h : M.Offsets p F) (hp : p ≤ q) :
    M.Offsets q F :=
  fun _ hm => (h _ hm).mono hp

namespace Weight

/-- A crude power bound on the raw coefficients. -/
theorem coeff_est (h : M.Weight p H) (m) :
    Est M.scale (p + 1 + 2 * m.degree) (H.coeff m) := by
  by_cases hz : m = 0
  · subst m
    exact h.base.est.mono (by est)
  · rw [← factor_ncoeff M.s]
    have e : (factor M.s m.degree).val = M.s.val ^ 2 * M.s⁻¹.val ^ m.degree := by
      rw [← factor_pow M.s m.degree, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    rw [e]
    exact (((M.est_s.pow 2).mul (M.est_s_inv.pow m.degree)).mul (h.offsets m hz).est).mono
      (by push_cast; est)

theorem mono (h : M.Weight p H) (hp : p ≤ q) : M.Weight q H :=
  ⟨h.base.mono (add_le_add_left hp _), offsets_mono h.offsets hp⟩

theorem zero : M.Weight p 0 :=
  weight_iff.mpr (Submodule.zero_mem _)

theorem add (h : M.Weight p H) (k : M.Weight p K) : M.Weight p (H + K) :=
  weight_iff.mpr (Submodule.add_mem _ (weight_iff.mp h) (weight_iff.mp k))

theorem neg (h : M.Weight p H) : M.Weight p (-H) :=
  weight_iff.mpr (Submodule.neg_mem _ (weight_iff.mp h))

theorem sub (h : M.Weight p H) (k : M.Weight p K) : M.Weight p (H - K) :=
  weight_iff.mpr (Submodule.sub_mem _ (weight_iff.mp h) (weight_iff.mp k))

theorem rat_smul (h : M.Weight p H) (c : ℚ) : M.Weight p (c • H) :=
  weight_iff.mpr (Submodule.smul_mem _ c (weight_iff.mp h))

theorem sum {A : Type} {s : Finset A} {F : A → NHam D l}
    (h : ∀ i ∈ s, M.Weight p (F i)) : M.Weight p (∑ i ∈ s, F i) :=
  weight_iff.mpr (Submodule.sum_mem _ fun i hi => weight_iff.mp (h i hi))

theorem scale (h : M.Weight p H) (hr : r =O[l] M.w q) :
    M.Weight (p + q) (H.scale r) := by
  constructor
  · rw [coeff_scale, add_right_comm]
    exact h.base.scale hr
  · intro m hm
    rw [ncoeff_scale]
    exact (h.offsets m hm).scale hr

theorem scale_bdd (h : M.Weight p H) (hr : r =O[l] (1 : ι → ℝ)) :
    M.Weight p (H.scale r) :=
  (h.scale ((M.w_zero ▸ hr) : r =O[l] M.w 0)).mono (add_zero p).le

theorem const_smul (h : M.Weight p H) (c : ℝ) : M.Weight p (c • H) := by
  rw [← scale_const]
  exact h.scale_bdd (isBigO_const_one ..)

theorem reidx (h : M.Weight p H) (e : Tendsto ρ u l) : (M.reindex e).Weight p (H.reidx e) := by
  constructor
  · rw [coeff_reidx]
    exact h.base.reidx e
  · intro m hm
    rw [← reidx_ncoeff]
    exact (h.offsets m hm).reidx e

theorem aggregate {F : NHam D (widen l J)} (h : (M.wide J).Weight p F)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] M.w q) :
    M.Weight (p + q) (F.aggregate J v) := by
  constructor
  · rw [coeff_aggregate, add_right_comm]
    exact h.base.aggregate hv
  · intro m hm
    rw [ncoeff_aggregate]
    exact (h.offsets m hm).aggregate hv

theorem aggregate_bdd {F : NHam D (widen l J)} (h : (M.wide J).Weight p F)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    M.Weight p (F.aggregate J v) :=
  (h.aggregate (q := 0) (M.w_zero ▸ hv)).mono (add_zero p).le

end Weight

/-! ## Bracket -/

section

variable {f g : NGerm D l ℝ}

private theorem zsmul_unit (h : M.Unitless p f) (n : ℤ) : M.Unitless p (n • f) :=
  zsmul_mem (show f ∈ units M p from h) _

private theorem on_coeff (h : M.Pure p f) (k : M.Unitless q g) (m : ℕ) :
    letI := M.tensor.poisson
    M.Unitless (p + q - 0.1) (onCoeff M.s m f g) := by
  refine (h.pb_unitless k).add ?_
  exact ((zsmul_unit h.logPb _).mul k).mono (by est)

private theorem base_coeff (h : M.Unitless p f) (k : M.Unitless q g) (m n : ℕ) :
    letI := M.tensor.poisson
    M.Unitless (p + q - 0.1) (baseCoeff M.s m n f g) := by
  refine ((h.thinPb k).add ?_).sub ?_
  · exact ((zsmul_unit h.thin _).mul k).mono (by est)
  · exact ((zsmul_unit k.thin _).mul h).mono (by est)

private theorem pb_region (h : M.Weight p H) (k : M.Weight q K) :
    letI := M.tensor.poisson
    pb H K ∈ region M (p + q - 0.004) (p + q) :=
  letI := M.tensor.poisson
  BracketRule.pb_mem
    { pure_pb := fun hf hg => (Pure.pb hf hg).mono (by est)
      left := fun hf hg => (on_coeff hf hg _).mono (by est)
      right := fun hf hg => (on_coeff hg hf _).mono (by est)
      base := fun hf hg => (base_coeff hf hg _ _).mono (by est)
      mul := fun hf hg _ _ _ _ _ => Unitless.mul hf hg }
    (weight_iff.mp h) (weight_iff.mp k)

end

namespace Weight

theorem pb (h : M.Weight p H) (k : M.Weight q K) :
    letI := M.tensor.poisson
    M.Weight (p + q) (pb H K) := by
  obtain ⟨hb, ho⟩ := (mem_region (by est)).mp (pb_region h k)
  exact ⟨hb.mono (by est), ho⟩

theorem pb_coeff (h : M.Weight p H) (k : M.Weight q K) :
    letI := M.tensor.poisson
    M.Pure (p + q - 0.004) ((OAI.MathematicalPhysics.NewtonianGravity.Three.pb H K).coeff 0) :=
  ((mem_region (by est)).mp (pb_region h k)).1

private theorem ad_weight (h : M.Weight 0 H) (k : M.Weight p K) (n : ℕ) :
    letI := M.tensor.poisson
    M.Weight p (pbIter n H K) := by
  let := M.tensor.poisson
  induction n with
  | zero => exact k
  | succ _ ih =>
      rw [pbIter_succ]
      exact (h.pb ih).mono (zero_add p).le

end Weight

theorem Weight.pbExp (h : M.Weight 0 H) (k : M.Weight p K) (n : ℕ) :
    letI := M.tensor.poisson
    M.Weight p (pbExp n H K) := by
  let := M.tensor.poisson
  rw [OAI.MathematicalPhysics.NewtonianGravity.Three.pbExp_def]
  exact Weight.sum fun _ _ => (h.ad_weight k _).rat_smul _

/-! ## Inclined weights for nominal ad

An elementary shape Hamiltonian is a single monomial (say with index m)
on an isotropic set of axes. Count degree in the variables not in m.
At each bracketing, we either gain weight or lower this degree. Formalize
by a single grading combining the two.
-/

namespace Tilt

section
variable {d : ℕ}

private def Iso (m : Index d) : Prop :=
  ∀ ⦃i j⦄, Opposite i j → m i ≠ 0 → m j = 0

private theorem opposite_facts {i j : Axis d} (h : Opposite i j) :
    i ≠ j ∧ i.pair = j.pair := by
  rcases h with ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨by simp, rfl⟩

private theorem iso_zero : Iso (0 : Index d) :=
  fun _ _ _ _ => rfl

private theorem iso_single (a : Axis d) (n : ℕ) : Iso (Finsupp.single a n) := by
  intro i j h
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split
  · subst i; rw [ite_eq_right (opposite_facts h).1]; exact fun _ => rfl
  · exact fun h => (h rfl).elim

private theorem iso_shape (g : Shape d) (hg : g.coeff ≠ 0) : Iso g.index := by
  cases g with
  | ct => exact iso_zero
  | lin | quad | cubic => exact iso_single ..
  | mix a b =>
      have hab : a.pair ≠ b.pair := fun e => hg (ite_eq_left e)
      intro i j h hi
      obtain ⟨hne, he⟩ := opposite_facts h
      by_contra hj
      have side (k : Axis d) (hk : (Shape.mix a b).index k ≠ 0) : a = k ∨ b = k := by
        refine or_iff_not_imp_left.mpr fun ha => by_contra fun hb => hk ?_
        rw [Shape.index, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
          ite_eq_right ha, ite_eq_right hb, add_zero]
      rcases side i hi with rfl | rfl <;> rcases side j hj with rfl | rfl
      · exact hne rfl
      · exact hab he
      · exact hab he.symm
      · exact hne rfl

private def other (m : Index d) : Index d →+ ℕ :=
  Finsupp.weight (fun i => if m i = 0 then 1 else 0)

private theorem other_le (m n : Index d) : other m n ≤ n.degree := by
  rw [Finsupp.degree_apply, other, Finsupp.weight_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  beta_reduce
  rw [smul_eq_mul]
  split
  · rw [mul_one]
  · rw [mul_zero]
    exact Nat.zero_le _

private theorem other_self (m : Index d) : other m m = 0 := by
  rw [other, Finsupp.weight_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  beta_reduce
  rw [ite_eq_right (Finsupp.mem_support_iff.mp hi), smul_zero]

private theorem other_cross {m n : Index d} (h : Iso m)
    {i j : Axis d} (ho : Opposite i j) (hi : m i ≠ 0) (hj : n j ≠ 0) :
    other m (cross m n i j) + 1 = other m n := by
  have hm := congrArg (other m) (Finsupp.sub_add_single_one_cancel hi)
  rw [map_add, other_self] at hm
  rw [cross, map_add, (Nat.add_eq_zero_iff.mp hm).1, zero_add]
  have e : other m (Finsupp.single j 1) = 1 := by
    rw [other, Finsupp.weight_single, ite_eq_left (h ho hi), one_smul]
  exact (congrArg (_ + ·) e.symm).trans ((map_add (other m) _ _).symm.trans
    (congrArg (other m) (Finsupp.sub_add_single_one_cancel hj)))

end

private def slope (M : Model D l) (m : Index D.d) (p : ℝ) :=
  space M.s (bases M (p + 0.0011)) (fun n => units M (p - 0.001 * other m n))

variable {m : Index D.d} {t : NGerm D l ℝ}

private theorem step (h : H ∈ slope M m p) (hm : Iso m) (ht : M.Unitless 0 t) :
    letI := M.tensor.poisson
    pb (nmono M.s m t) H ∈ slope M m (p - 0.001) := by
  let := M.tensor.poisson
  apply pb_space_mem h
  · intro f hf
    rw [← Poisson.pb_skew, pb_C_nmono]
    refine Submodule.neg_mem _ (nmono_mem_space ((on_coeff hf ht _).mono ?_))
    rw [other_self, Nat.cast_zero]
    est
  · intro n f hf
    apply pb_nmono_mem
    · refine nmono_mem_space ((base_coeff ht hf _ _).mono ?_)
      rw [map_add, other_self, Nat.zero_add]
      est
    · intro i j ho hi hj
      refine nmono_mem_space ((ht.mul hf).mono ?_)
      rw [← other_cross hm ho hi hj, Nat.cast_add, Nat.cast_one]
      est

private theorem of_weight (h : M.Weight p H) (m : Index D.d) :
    H ∈ slope M m (p + 0.001 * H.totalDegree) := by
  refine mem_space_iff.mpr ⟨⟨_, h.base.mono ?_, 0, Submodule.zero_mem _,
    by rw [mul_zero, add_zero]⟩, fun n hn => ?_⟩
  · est [Nat.cast_nonneg (α := ℝ) H.totalDegree]
  rcases le_or_gt n.degree H.totalDegree with hdeg | hdeg
  · have hcast : (other m n : ℝ) ≤ H.totalDegree :=
      Nat.cast_le.mpr ((other_le m n).trans hdeg)
    exact (h.offsets n hn).mono (by est [hcast])
  · rw [(ncoeff_eq_zero ..).mpr (MvPolynomial.coeff_eq_zero_of_totalDegree_lt hdeg)]
    exact Submodule.zero_mem _

private theorem weight (h : H ∈ slope M m p) : M.Weight p H := by
  refine weight_iff.mpr (space_mono le_rfl ?_ h)
  intro n _ hf
  exact Unitless.mono hf (by est [Nat.cast_nonneg (α := ℝ) (other m n)])

private theorem iterate (h : M.Weight p H) (hm : Iso m) (ht : M.Unitless 0 t) (n : ℕ) :
    letI := M.tensor.poisson
    pbIter n (nmono M.s m t) H ∈ slope M m (p + 0.001 * H.totalDegree - 0.001 * n) := by
  let := M.tensor.poisson
  induction n with
  | zero =>
      rw [Nat.cast_zero, mul_zero, sub_zero]
      exact of_weight h m
  | succ n ih =>
      rw [pbIter_succ, Nat.cast_succ, mul_add, mul_one, ← sub_sub]
      exact step ih hm ht

private theorem shape_eq (ht : M.Unitless 0 t) (g : Shape D.d) :
    ∃ m u, Iso m ∧ M.Unitless 0 u ∧ g.ham M.s t = nmono M.s m u := by
  by_cases hg : g.coeff = 0
  · exact ⟨0, 0, iso_zero, .zero, by rw [Shape.ham, hg, zero_smul, map_zero, map_zero]⟩
  · exact ⟨_, _, iso_shape g hg, ht.rat_smul _, rfl⟩

end Tilt

/-- Iterated ad of a fixed elementary nominal shape gains arbitrarily
high weight for large order. The bound is uniform given the degree. -/
theorem Weight.pbIter_shape {t} (h : M.Weight p H) (ht : M.Unitless 0 t)
    (n : ℕ) (g : Shape D.d) :
    letI := M.tensor.poisson
    M.Weight (p - 0.001 * ((n - 1 - H.totalDegree : ℕ) : ℝ))
      (pbIter n (g.ham M.s t) H) := by
  rcases le_or_gt n (1 + H.totalDegree) with hn | hn
  · rw [Nat.sub_sub, Nat.sub_eq_zero_of_le hn, Nat.cast_zero, mul_zero, sub_zero]
    exact (ht.shape g).ad_weight h n
  obtain ⟨m, u, hm, hu, e⟩ := Tilt.shape_eq ht g
  rw [e, Nat.sub_sub, Nat.cast_sub hn.le, Nat.cast_add, Nat.cast_one]
  exact (Tilt.weight (Tilt.iterate h hm hu n)).mono (by est)

/-! ## Variable length BCH estimates -/

section

private theorem nest {n : ℕ} {x : Fin n → NHam D l}
    (h : ∀ i, M.Weight q (x i)) :
    letI := M.tensor.poisson
    M.Weight (q * n) (pbNest n x) := by
  let := M.tensor.poisson
  induction n with
  | zero => exact Weight.zero
  | succ n ih =>
      cases n with
      | zero =>
          rw [Nat.cast_one, mul_one]
          exact h 0
      | succ n =>
          rw [pbNest_succ (Nat.succ_pos _)]
          exact ((h 0).pb (ih (x := Fin.tail x) (fun i => h i.succ))).mono
            (by rw [Nat.cast_succ (n + 1), mul_add, mul_one, add_comm])

private theorem nest_diff {n : ℕ} {x y : Fin n → NHam D l}
    (h : ∀ i, M.Weight q (x i))
    (k : ∀ i, M.Weight q (y i))
    (hd : ∀ i, M.Weight p (x i - y i)) :
    letI := M.tensor.poisson
    M.Weight (p - q + q * n) (pbNest n x - pbNest n y) := by
  let := M.tensor.poisson
  induction n with
  | zero =>
      rw [pbNest_zero, pbNest_zero, sub_zero]
      exact Weight.zero
  | succ n ih =>
      cases n with
      | zero =>
          rw [Nat.cast_one, mul_one, sub_add_cancel]
          exact hd 0
      | succ n =>
          rw [pbNest_succ (Nat.succ_pos _), pbNest_succ (Nat.succ_pos _),
            ← sub_add_sub_cancel _ (pb (y 0) (pbNest _ (Fin.tail x))),
            ← Poisson.sub_pb, ← Poisson.pb_sub,
            Nat.cast_succ (n + 1), mul_add, mul_one]
          have hx : ∀ i, M.Weight q (Fin.tail x i) := fun i => h i.succ
          have ih' := ih (y := Fin.tail y) hx (fun i => k i.succ) (fun i => hd i.succ)
          exact (((hd 0).pb (nest hx)).mono (by est)).add (((k 0).pb ih').mono (by est))

open BCH (Word wordProj_tendsto wordCoeff)

variable {m : ι → ℕ}
  {F G : NHam D (widen l (fun i => Fin (m i)))}

private theorem aggregate_word {n : ℕ} {H : NHam D (widen l (Word m n))}
    (hm : (fun i => (m i : ℝ)) =O[l] M.w p)
    (h : (M.wide (Word m n)).Weight q H) :
    M.Weight (q + p * n) ((H.scale (wordCoeff m n)).aggregate _ 1) := by
  refine (h.scale_bdd (BCH.wordCoeff_bdd n)).aggregate ?_
  simp only [Pi.one_apply, one_mul, Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Scale.w_mul_nat]
  exact hm.pow n

private theorem word_input (h : (M.wide (fun i => Fin (m i))).Weight p F)
    {n : ℕ} (a : Fin n) :
    (M.wide (Word m n)).Weight p (F.reidx (wordProj_tendsto a)) :=
  h.reidx (wordProj_tendsto a)

private theorem term (h : (M.wide (fun i => Fin (m i))).Weight q F)
    (hm : (fun i => (m i : ℝ)) =O[l] M.w p) (n : ℕ) :
    M.Weight (q * n + p * n) (vterm M.tensor n m F) := by
  unfold vterm wordTerm
  rw [M.reidx_tensor]
  exact aggregate_word hm (nest (word_input h))

private theorem term_diff {r : ℝ} (h : (M.wide (fun i => Fin (m i))).Weight q F)
    (k : (M.wide (fun i => Fin (m i))).Weight q G)
    (hd : (M.wide (fun i => Fin (m i))).Weight p (F - G))
    (hm : (fun i => (m i : ℝ)) =O[l] M.w r) (n : ℕ) :
    M.Weight (p - q + q * n + r * n) (vterm M.tensor n m F - vterm M.tensor n m G) := by
  rw [vterm, vterm, ← aggregate_sub]
  unfold wordTerm
  rw [M.reidx_tensor, ← smul_sub]
  refine aggregate_word hm (nest_diff (word_input h) (word_input k) ?_)
  intro i
  rw [← reidx_sub]
  exact word_input hd i

theorem Weight.vhigher
    (h : (M.wide (fun i => Fin (m i))).Weight (-0.0008) F)
    (hm : (fun i => (m i : ℝ)) =O[l] M.w 0.00001)
    {n : ℕ} (hn : 0 < n) :
    M.Weight (-0.0013) (PolyHam.vhigher M.tensor n m F) := by
  induction n, hn using Nat.le_induction with
  | base =>
      rw [vhigher_one]
      exact .zero
  | succ n hn ih =>
      rw [vhigher_succ]
      have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      exact ih.add ((term h hm _).mono (by rw [Nat.cast_succ]; est [hn']))

theorem Weight.vhigher_sub
    (h : (M.wide (fun i => Fin (m i))).Weight (-0.0008) F)
    (k : (M.wide (fun i => Fin (m i))).Weight (-0.0008) G)
    (hdiff : (M.wide (fun i => Fin (m i))).Weight p (F - G))
    (hm : (fun i => (m i : ℝ)) =O[l] M.w 0.00001)
    {n : ℕ} (hn : 0 < n) :
    M.Weight (p - 0.0007) (PolyHam.vhigher M.tensor n m F - PolyHam.vhigher M.tensor n m G) := by
  induction n, hn using Nat.le_induction with
  | base =>
      rw [vhigher_one, vhigher_one, sub_self]
      exact .zero
  | succ n hn ih =>
      rw [vhigher_succ, vhigher_succ, add_sub_add_comm]
      have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      exact ih.add ((term_diff h k hdiff hm _).mono (by rw [Nat.cast_succ]; est [hn']))

end

/-! ## Calibrated ticks -/

variable {c d : ι → ℝ}

theorem Tick.weight (h : M.Tick c H) : M.Weight (-0.001) H :=
  ⟨h.cal.pure.mono (by est), h.offsets⟩

theorem Weight.tick (h : M.Weight p H) (hp : p < -0.0011) : M.Tick 0 H :=
  ⟨h.base.calibrated (by est [hp]), offsets_mono h.offsets (by est [hp])⟩

namespace Tick

theorem zero : M.Tick 0 0 :=
  Weight.zero.tick (p := -1) (by est)

theorem add (h : M.Tick c H) (k : M.Tick d K) : M.Tick (c + d) (H + K) := by
  refine ⟨?_, (h.weight.add k.weight).offsets⟩
  rw [AddMonoidAlgebra.coeff_add]
  exact h.cal.add k.cal

theorem congr (h : M.Tick c H) (hc : c =ᶠ[l] d) : M.Tick d H :=
  ⟨h.cal.congr hc hc, h.offsets⟩

theorem scale (h : M.Tick c H) (hr : r =O[l] (1 : ι → ℝ)) :
    M.Tick (r * c) (H.scale r) := by
  refine ⟨?_, (h.weight.scale_bdd hr).offsets⟩
  rw [coeff_scale]
  exact h.cal.scale hr

theorem neg (h : M.Tick c H) : M.Tick (-c) (-H) := by
  have hr : (-1 : ι → ℝ) =O[l] (1 : ι → ℝ) := isBigO_const_one _ (-1 : ℝ) l
  have hs := h.scale hr
  rwa [neg_scale, one_scale, neg_one_mul] at hs

theorem sub (h : M.Tick c H) (k : M.Tick d K) : M.Tick (c - d) (H - K) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem reidx (h : M.Tick c H) (e : Tendsto ρ u l) :
    (M.reindex e).Tick (c ∘ ρ) (H.reidx e) := by
  refine ⟨?_, (h.weight.reidx e).offsets⟩
  rw [coeff_reidx]
  exact h.cal.reidx e

theorem aggregate {b} {F : NHam D (widen l J)} (h : (M.wide J).Tick b F)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    M.Tick (fun i => v i * ∑ j, b ⟨i, j⟩) (F.aggregate J v) := by
  refine ⟨?_, (h.weight.aggregate_bdd hv).offsets⟩
  rw [coeff_aggregate]
  exact h.cal.aggregate hv

theorem sum {A : Type} {s : Finset A} {b : A → ι → ℝ} {F : A → NHam D l}
    (h : ∀ i ∈ s, M.Tick (b i) (F i)) : M.Tick (∑ i ∈ s, b i) (∑ i ∈ s, F i) := by
  rw [← s.sum_attach b, ← s.sum_attach F]
  exact Finset.sum_hom_rel zero fun i _ _ => (h i i.prop).add

private theorem rat_zero (h : M.Tick 0 H) (a : ℚ) : M.Tick 0 (a • H) := by
  have ha := h.scale (isBigO_const_one ℝ (a : ℝ) l)
  rwa [scale_const, Rat.cast_smul_eq_qsmul, mul_zero] at ha

end Tick

theorem Weight.pb_tick (h : M.Weight 0 H) (k : M.Weight (-0.001) K) :
    letI := M.tensor.poisson
    M.Tick 0 (OAI.MathematicalPhysics.NewtonianGravity.Three.pb H K) :=
  ⟨(h.pb_coeff k).calibrated (by est), offsets_mono (h.pb k).offsets (zero_add _).le⟩

theorem Tick.pbExp (h : M.Weight 0 H) (k : M.Tick c K) {n : ℕ} (hn : 0 < n) :
    letI := M.tensor.poisson
    M.Tick c (pbExp n H K) := by
  let := M.tensor.poisson
  induction n, hn using Nat.le_induction with
  | base =>
      rw [OAI.MathematicalPhysics.NewtonianGravity.Three.pbExp_def, Finset.sum_range_one,
        Nat.factorial_zero, Nat.cast_one,
        inv_one, one_smul, pbIter_zero]
      exact k
  | succ n hn ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      rw [OAI.MathematicalPhysics.NewtonianGravity.Three.pbExp_def, Finset.sum_range_succ,
        pbIter_succ m, ← add_zero c]
      exact ih.add ((h.pb_tick (h.ad_weight k.weight m)).rat_zero _)

/-! ## Markers -/

theorem Weight.component (h : M.Weight p H) (i : Axis D.d) :
    M.Unitless p (M.component i H) :=
  (h.offsets _ (Finsupp.single_ne_zero.mpr one_ne_zero)).const_smul _

theorem Weight.mark (h : M.Weight p H) (hp : p ≤ -0.0013) : M.Mark 0 H := by
  intro i
  rw [AGerm.const_zero, zero_mul, sub_zero]
  exact (h.component i).mono hp

namespace Mark

theorem zero : M.Mark 0 0 :=
  Weight.zero.mark le_rfl

theorem congr (h : M.Mark c H) (hc : c =ᶠ[l] d) : M.Mark d H := by
  intro i
  rw [← AGerm.const_congr hc]
  exact h i

theorem add (h : M.Mark c H) (k : M.Mark d K) : M.Mark (c + d) (H + K) := by
  intro i
  rw [component, map_add, smul_add, AGerm.const_add, add_mul, add_sub_add_comm]
  exact (h i).add (k i)

theorem scale (h : M.Mark c H) (hr : r =O[l] (1 : ι → ℝ)) :
    M.Mark (r * c) (H.scale r) := by
  intro i
  rw [component, ncoeff_scale, ← mul_smul_comm, AGerm.const_mul, mul_assoc, ← mul_sub]
  exact (h i).scale_bdd hr

theorem neg (h : M.Mark c H) : M.Mark (-c) (-H) := by
  have hr : (-1 : ι → ℝ) =O[l] (1 : ι → ℝ) := isBigO_const_one _ (-1 : ℝ) l
  have hs := h.scale hr
  rwa [neg_scale, one_scale, neg_one_mul] at hs

theorem sub (h : M.Mark c H) (k : M.Mark d K) : M.Mark (c - d) (H - K) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem sum {A : Type} {s : Finset A} {b : A → ι → ℝ} {F : A → NHam D l}
    (h : ∀ i ∈ s, M.Mark (b i) (F i)) : M.Mark (∑ i ∈ s, b i) (∑ i ∈ s, F i) := by
  rw [← s.sum_attach b, ← s.sum_attach F]
  exact Finset.sum_hom_rel zero fun i _ _ => (h i i.prop).add

theorem reidx (h : M.Mark c H) (e : Tendsto ρ u l) :
    (M.reindex e).Mark (c ∘ ρ) (H.reidx e) := by
  intro i
  have hi := (h i).reidx e
  rwa [AGerm.reidx_sub, component, AGerm.reidx_const_smul, reidx_ncoeff,
    AGerm.reidx_mul, AGerm.reidx_const, reidx_lift, M.reidx_probe] at hi

theorem aggregate {b} {F : NHam D (widen l J)} (h : (M.wide J).Mark b F)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    M.Mark (fun i => v i * ∑ j, b ⟨i, j⟩) (F.aggregate J v) := by
  intro i
  have hi := (h i).aggregate_bdd hv
  rwa [AGerm.aggregate_sub, component, AGerm.aggregate_const_smul, ← ncoeff_aggregate,
    wide, ← reidx_probe, ← reidx_lift, AGerm.aggregate_mul_left, AGerm.aggregate_const] at hi

end Mark
end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
