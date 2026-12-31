module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Polynomial dependence

Elementary algebraic tool for the statistical construction (V.D). A map qualifies
as `LinePoly n` by carrying polynomial curves to polynomial curves, multiplying
their degree bound by `n`. There is no topology and in particular no continuity
requirement on coefficient maps etc. The API supports construction of such maps,
and differentiation and interpolation along lines; for example to recover estimates
on first derivatives uniformly with finitely many evaluation bounds when the degree
is fixed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
variable {n m : ℕ}

/-- Polynomial curve of degree at most `n`, presented inductively by monomials
and addition. -/
inductive Curve (n : ℕ) : (ℝ → E) → Prop where
  | pow (k : ℕ) (h : k ≤ n) (x : E) : Curve n (fun t => t^k • x)
  | add {f g} : Curve n f → Curve n g → Curve n (fun t => f t + g t)

/-- Map with degree bound `n` on polynomial curves. -/
def LinePoly (n : ℕ) (f : E → F) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃g : ℝ → E⦄, Curve m g → Curve (n * m) (fun t => f (g t))

namespace Curve
variable {f g : ℝ → E}

lemma congr (hf : Curve n f) (h : ∀ t, f t = g t) : Curve n g := funext h ▸ hf

lemma mono (hf : Curve n f) (h : n ≤ m) : Curve m f := by
  induction hf with
  | pow k hk x => exact .pow k (hk.trans h) x
  | add _ _ hf hg => exact hf.add hg

lemma const (x : E) : Curve n (fun _ => x) :=
  (Curve.pow 0 (Nat.zero_le n) x).congr fun _ => by rw [pow_zero, one_smul]

lemma line (x y : E) : Curve 1 (fun t => x + t • y) :=
  .add (.const _) ((Curve.pow 1 le_rfl y).congr fun _ => by rw [pow_one])

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Curve n (f i)) :
    Curve n (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Curve.const (n := n) (0 : E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (hf _ (Finset.mem_insert_self ..))
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

lemma map (hf : Curve n f) (L : E →ₗ[ℝ] F) : Curve n (fun t => L (f t)) := by
  induction hf with
  | pow k hk x =>
    simp only [map_smul]
    exact .pow k hk _
  | add _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg

lemma const_smul (hf : Curve n f) (x : ℝ) : Curve n (fun t => x • f t) :=
  hf.map (LinearMap.lsmul ℝ E x)

lemma prodMk (hf : Curve n f) {g : ℝ → F} (hg : Curve n g) :
    Curve n (fun t => (f t, g t)) :=
  ((hf.map (LinearMap.inl ℝ E F)).add (hg.map (LinearMap.inr ℝ E F))).congr fun t => by
    change (f t + 0, 0 + g t) = _
    rw [zero_add, add_zero]

lemma map₂ (hf : Curve n f) {g : ℝ → F} (hg : Curve m g) (L : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    Curve (n + m) (fun t => L (f t) (g t)) := by
  induction hf with
  | add _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact ha.add hb
  | pow i hi x =>
    induction hg with
    | add _ _ ha hb =>
      simp only [map_add]
      exact ha.add hb
    | pow j hj y =>
      refine (Curve.pow _ (Nat.add_le_add hi hj) (L x y)).congr fun t => ?_
      rw [map_smul L, LinearMap.smul_apply, map_smul, smul_smul, pow_add]

lemma smul {x : ℝ → ℝ} (hx : Curve m x) (hf : Curve n f) :
    Curve (m + n) (fun t => x t • f t) :=
  hx.map₂ hf (LinearMap.lsmul ℝ E)

/-! ## Coefficients -/

/-- Interpolation weights for the kth coefficient. -/
def weights (z : Fin (n+1) → ℝ) (k : ℕ) (i : Fin (n+1)) : ℝ :=
  if h : k < n+1 then (Matrix.vandermonde z)⁻¹ ⟨k, h⟩ i else 0

private def probe (z : Fin (n+1) → ℝ) (k : ℕ) : (ℝ → E) →ₗ[ℝ] E :=
  ∑ i, weights z k i • LinearMap.proj (z i)

private lemma probe_pow {z : Fin (n+1) → ℝ} (hz : Function.Injective z)
    (k : ℕ) {j : ℕ} (hj : j ≤ n) (x : E) :
    probe z k (fun t => t^j • x) = if j = k then x else 0 := by
  simp only [probe, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_smul, ← Finset.sum_smul]
  by_cases hk : k < n+1
  · simp only [weights, dite_eq_left hk]
    change ((Matrix.vandermonde z)⁻¹ * Matrix.vandermonde z) ⟨k, hk⟩ ⟨j, by omega⟩ • x = _
    rw [Matrix.nonsing_inv_mul, Matrix.one_apply]
    · simp only [Fin.mk.injEq, eq_comm (a := k)]
      split <;> simp
    · exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
  · have : j ≠ k := by omega
    simp [weights, hk, this]

/-- A particular interpolation grid. -/
def grid (n : ℕ) (i : Fin (n+1)) : ℝ := i.val

lemma grid_injective (n : ℕ) : Function.Injective (grid n) :=
  fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h)

lemma exists_coeff (k : ℕ) :
    ∃ c : (ℝ → E) →ₗ[ℝ] E, ∀ (j : ℕ) (x : E),
      c (fun t => t^j • x) = if j = k then x else 0 := by
  let v (j : ℕ) : E →ₗ[ℝ] (ℝ → E) := LinearMap.pi fun t => LinearMap.lsmul ℝ E (t^j)
  let L : (ℕ →₀ E) →ₗ[ℝ] (ℝ → E) := Finsupp.lsum ℝ v
  have hinj : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun p hp => ?_
    let n := p.support.sup id
    ext i
    by_contra hi
    have himem : i ∈ p.support := Finsupp.mem_support_iff.mpr hi
    have read (j) (hj : j ∈ p.support) :
        probe (grid n) i (v j (p j)) = if j = i then p j else 0 :=
      probe_pow (grid_injective _) i (Finset.le_sup (f := id) hj) _
    apply hi
    calc p i
      _ = probe (grid n) i (L p) := by
        rw [show L p = ∑ j ∈ p.support, v j (p j) from rfl, map_sum,
          Finset.sum_congr rfl read]
        simp [himem]
      _ = 0 := hp ▸ map_zero _
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective hinj
  refine ⟨Finsupp.lapply k ∘ₗ P, fun j x => ?_⟩
  have hv : L (Finsupp.single j x) = v j x := Finsupp.lsum_single ..
  change (P (v j x)) k = _
  rw [← hv, ← LinearMap.comp_apply, hP]
  exact Finsupp.single_apply

/-- Coefficient functional (extended linearly to all functions;
properties only claimed on curves). -/
def coeff (k : ℕ) : (ℝ → E) →ₗ[ℝ] E := (exists_coeff k).choose

lemma coeff_pow (k j : ℕ) (x : E) :
    coeff k (fun t => t^j • x) = if j = k then x else 0 :=
  (exists_coeff k).choose_spec _ _

lemma coeff_add (k : ℕ) (f g : ℝ → E) :
    coeff k (fun t => f t + g t) = coeff k f + coeff k g :=
  map_add (coeff k) f g

lemma coeff_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → ℝ → E) :
    coeff k (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, coeff k (f i) := by
  rw [← map_sum]
  exact congrArg _ (funext fun t => (Finset.sum_apply t ..).symm)

lemma interp (hf : Curve n f) {z : Fin (n+1) → ℝ} (hz : Function.Injective z)
    (k : ℕ) :
    coeff k f = ∑ i, weights z k i • f (z i) := by
  induction hf with
  | pow j hj x =>
    rw [coeff_pow, ← probe_pow hz k hj x, probe, LinearMap.sum_apply]
    rfl
  | add _ _ ha hb => simp only [coeff_add, ha, hb, smul_add, Finset.sum_add_distrib]

lemma eval (hf : Curve n f) (t : ℝ) :
    f t = ∑ j : Fin (n+1), t^j.val • coeff j f := by
  induction hf with
  | pow j hj x =>
    rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (n+1))]
    · rw [coeff_pow, ite_eq_left rfl]
    · intro i _ hi
      rw [coeff_pow, ite_eq_right (fun h => hi (Fin.ext h.symm)), smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  | add _ _ ha hb => simp only [coeff_add, ha, hb, smul_add, Finset.sum_add_distrib]

lemma coeff_zero (hf : Curve n f) : coeff 0 f = f 0 := by
  induction hf with
  | pow j _ x =>
    simp only [coeff_pow]
    split
    · subst j; rw [pow_zero, one_smul]
    · rename_i h; rw [zero_pow h, zero_smul]
  | add _ _ ha hb => rw [coeff_add, ha, hb]

lemma coeff_map (hf : Curve n f) (L : E →ₗ[ℝ] F) (k : ℕ) :
    coeff k (fun t => L (f t)) = L (coeff k f) := by
  rw [(hf.map L).interp (grid_injective _), hf.interp (grid_injective _)]
  simp only [map_sum, map_smul]

lemma pi {ι : Type*} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)]
    {f : ℝ → ∀ i, H i} (hf : ∀ i, Curve n (fun t => f t i)) : Curve n f := by
  let c (j : Fin (n+1)) (i : ι) := coeff j (fun t => f t i)
  have h : f = fun t => ∑ j, t^(j : Fin (n+1)).val • c j := by
    funext t i
    rw [Finset.sum_apply]
    exact (hf i).eval t
  rw [h]
  exact .sum _ fun j _ => .pow _ (Nat.lt_succ_iff.mp j.isLt) _

lemma multilinear {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module ℝ (H i)] {d : ι → ℕ} (L : MultilinearMap ℝ H E)
    {f : ∀ i, ℝ → H i} (hf : ∀ i, Curve (d i) (f i)) :
    Curve (∑ i, d i) (fun t => L (fun i => f i t)) := by
  classical
  have hf' (i : ι) := (hf i).eval
  simp only [hf', L.map_sum]
  refine Curve.sum _ fun r _ => ?_
  simp only [L.map_smul_univ, Finset.prod_pow_eq_pow_sum]
  exact .pow _ (Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (r i).isLt) _

/-! ## Differentiating on the diagonal -/

lemma coeff_one_const (x : E) : coeff 1 (fun _ => x) = 0 := by
  simpa using coeff_pow 1 0 x

lemma coeff_one_line (x y : E) : coeff 1 (fun t => x + t • y) = y := by
  rw [coeff_add, coeff_one_const, zero_add]
  simpa using coeff_pow 1 1 y

lemma coeff_one_shift_diag (hf : Curve n f) (j : ℕ) :
    coeff 1 (fun t => t^j • f t) =
      coeff 1 (fun t => t^j • f 0) + coeff 1 (fun t => (0 : ℝ)^j • f t) := by
  by_cases hj : j = 0
  · simp [hj, coeff_one_const]
  simp only [zero_pow hj, zero_smul, coeff_one_const, add_zero]
  induction hf with
  | add _ _ ha hb => simp only [smul_add, coeff_add, ha, hb]
  | pow i _ x =>
    by_cases hi : i = 0
    · simp [hi]
    · simp only [zero_pow hi, zero_smul, smul_zero, smul_smul, ← pow_add]
      rw [coeff_one_const, coeff_pow, ite_eq_right (by omega)]

lemma coeff_one_diag {f : ℝ → ℝ → E}
    (h : ∀ y, Curve n (fun x => f x y)) (k : ∀ x, Curve m (f x)) :
    coeff 1 (fun t => f t t) =
      coeff 1 (fun t => f t 0) + coeff 1 (fun t => f 0 t) := by
  let c (j : Fin (n+1)) (t : ℝ) := coeff j (fun s => f s t)
  have hc (j) : Curve m (c j) :=
    (Curve.pi (f := fun t s => f s t) k).map (coeff j.val)
  have ev : f = fun x y => ∑ j, x^(j : Fin (n+1)).val • c j y :=
    funext fun x => funext fun y => (h y).eval x
  rw [ev]
  simp only [coeff_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (hc j).coeff_one_shift_diag j

lemma coeff_scale (hf : Curve n f) (x : ℝ) (k : ℕ) :
    coeff k (fun t => f (t * x)) = x^k • coeff k f := by
  induction hf with
  | add _ _ ha hb => simp only [coeff_add, ha, hb, smul_add]
  | pow j _ y =>
    simp only [mul_pow, mul_smul, coeff_pow]
    split
    · subst j; rfl
    · exact (smul_zero _).symm

lemma exists_slope (hf : Curve n f) :
    ∃ g : ℝ → E, Curve n g ∧ g 0 = coeff 1 f ∧ ∀ t, f t = f 0 + t • g t := by
  induction hf with
  | add _ _ ha hb =>
    obtain ⟨p, hp, hp0, hpa⟩ := ha
    obtain ⟨q, hq, hq0, hqb⟩ := hb
    refine ⟨_, hp.add hq, ?_, ?_⟩
    · simp only [coeff_add, hp0, hq0]
    · intro t
      dsimp only
      rw [hpa t, hqb t, smul_add]
      exact add_add_add_comm ..
  | pow k hk x =>
    cases k with
    | zero =>
      simp only [pow_zero, one_smul]
      exact ⟨_, .const 0, (coeff_one_const _).symm, by simp⟩
    | succ k =>
      refine ⟨_, .pow k (Nat.le_of_lt hk) x, ?_, ?_⟩
      · rw [coeff_pow]
        cases k <;> simp
      · simp [pow_succ', mul_smul]

lemma coeff_one_map₂ (hf : Curve n f) {g : ℝ → F} (hg : Curve m g)
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    coeff 1 (fun t => L (f t) (g t)) =
      L (coeff 1 f) (g 0) + L (f 0) (coeff 1 g) :=
  (coeff_one_diag (f := fun x y => L (f x) (g y))
    (fun y => hf.map (L.flip (g y))) (fun x => hg.map (L (f x)))).trans
      (congrArg₂ (· + ·) (hf.coeff_map (L.flip (g 0)) _) (hg.coeff_map (L (f 0)) _))

end Curve

/-- Directional derivative via the coefficient on the line. -/
def linDiff (f : E → F) (x h : E) : F :=
  Curve.coeff 1 (fun t => f (x + t • h))

lemma linDiff_add (f g : E → F) (x h : E) :
    linDiff (fun y => f y + g y) x h = linDiff f x h + linDiff g x h :=
  Curve.coeff_add ..

lemma linDiff_sum {ι : Type*} (s : Finset ι) (f : ι → E → F) (x h : E) :
    linDiff (fun y => ∑ i ∈ s, f i y) x h = ∑ i ∈ s, linDiff (f i) x h :=
  Curve.coeff_sum _ s (fun i t => f i (x + t • h))

lemma linDiff_const (y : F) (x h : E) : linDiff (fun _ => y) x h = 0 :=
  Curve.coeff_one_const _

lemma linDiff_id (x h : E) : linDiff (fun y => y) x h = h :=
  Curve.coeff_one_line ..

lemma linDiff_linear (L : E →ₗ[ℝ] F) (x h : E) : linDiff L x h = L h := by
  simp only [linDiff, map_add, map_smul, Curve.coeff_one_line]

namespace LinePoly

variable {f g : E → F}

/-! ## Building polynomial maps -/

lemma mono (hf : LinePoly n f) (h : n ≤ m) : LinePoly m f :=
  fun _ _ hg => (hf hg).mono (Nat.mul_le_mul_right _ h)

lemma const (y : F) : LinePoly n (fun _ : E => y) :=
  fun _ _ _ => .const y

lemma id : LinePoly 1 (fun x : E => x) := by
  intro m g hg
  rw [one_mul]
  exact hg

lemma add (hf : LinePoly n f) (hg : LinePoly n g) : LinePoly n (fun x => f x + g x) :=
  fun _ _ h => (hf h).add (hg h)

lemma map (hf : LinePoly n f) (L : F →ₗ[ℝ] G) : LinePoly n (fun x => L (f x)) :=
  fun _ _ h => (hf h).map L

lemma linear (L : E →ₗ[ℝ] F) : LinePoly 1 L := id.map L

lemma const_smul (hf : LinePoly n f) (c : ℝ) : LinePoly n (fun x => c • f x) :=
  fun _ _ h => (hf h).const_smul _

lemma neg (hf : LinePoly n f) : LinePoly n (fun x => -f x) :=
  hf.map (-LinearMap.id)

lemma sub (hf : LinePoly n f) (hg : LinePoly n g) : LinePoly n (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, LinePoly n (f i)) :
    LinePoly n (fun x => ∑ i ∈ s, f i x) :=
  fun _ _ h => .sum _ fun i hi => hf i hi h

lemma comp {g : F → G} (hg : LinePoly m g) (hf : LinePoly n f) :
    LinePoly (m * n) (fun x => g (f x)) := by
  intro _ _ h
  rw [mul_assoc]
  exact hg (hf h)

lemma prodMk (hf : LinePoly n f) {g : E → G} (hg : LinePoly n g) :
    LinePoly n (fun x => (f x, g x)) :=
  fun _ _ h => (hf h).prodMk (hg h)

lemma pi {ι : Type*} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)]
    {f : E → ∀ i, H i} (hf : ∀ i, LinePoly n (fun x => f x i)) : LinePoly n f :=
  fun _ _ h => .pi fun i => hf i h

lemma map₂ (hf : LinePoly n f) {g : E → G} (hg : LinePoly m g)
    {H : Type*} [AddCommGroup H] [Module ℝ H] (L : F →ₗ[ℝ] G →ₗ[ℝ] H) :
    LinePoly (n + m) (fun x => L (f x) (g x)) := by
  intro _ _ h
  rw [add_mul]
  exact (hf h).map₂ (hg h) L

lemma smul {c : E → ℝ} (hc : LinePoly m c) (hf : LinePoly n f) :
    LinePoly (m + n) (fun x => c x • f x) :=
  hc.map₂ hf (LinearMap.lsmul ℝ F)

lemma multilinear {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module ℝ (H i)] {d : ι → ℕ} (L : MultilinearMap ℝ H F)
    {f : ∀ i, E → H i} (hf : ∀ i, LinePoly (d i) (f i)) :
    LinePoly (∑ i, d i) (fun x => L (fun i => f i x)) := by
  intro _ _ h
  rw [Finset.sum_mul]
  exact .multilinear L fun i => hf i h

lemma line (hf : LinePoly n f) (x y : E) : Curve n (fun t => f (x + t • y)) :=
  (hf (Curve.line x y)).mono (Nat.mul_one n).le

/-! ## Differentiation -/

lemma interp (hf : LinePoly n f) {z : Fin (n+1) → ℝ} (hz : Function.Injective z)
    (x h : E) : linDiff f x h = ∑ i, Curve.weights z 1 i • f (x + z i • h) :=
  (hf.line x h).interp hz _

lemma diff_add (hf : LinePoly n f) (x h k : E) :
    linDiff f x (h + k) = linDiff f x h + linDiff f x k := by
  have a (t : ℝ) : Curve n (fun s => f ((x + s • h) + t • k)) := by
    refine (hf.line (x + t • k) h).congr fun s => congrArg _ ?_
    exact add_right_comm ..
  have := Curve.coeff_one_diag (f := fun s t => f ((x + s • h) + t • k))
    a fun s => hf.line (x + s • h) k
  simpa only [linDiff, smul_add, ← add_assoc, zero_smul, add_zero] using this

lemma diff_smul (hf : LinePoly n f) (x : E) (c : ℝ) (h : E) :
    linDiff f x (c • h) = c • linDiff f x h := by
  simpa only [linDiff, smul_smul, pow_one] using (hf.line x h).coeff_scale c 1

/-- Bundled linear map for `linDiff`. -/
def diffLinear (hf : LinePoly n f) (x : E) : E →ₗ[ℝ] F where
  toFun := linDiff f x
  map_add' := hf.diff_add x
  map_smul' := hf.diff_smul x

lemma diffLinear_apply (hf : LinePoly n f) (x h : E) :
    hf.diffLinear x h = linDiff f x h := rfl

lemma diff_poly (hf : LinePoly n f) :
    LinePoly n (fun p : E × E => linDiff f p.1 p.2) := by
  intro k p hp
  have h₁ := hp.map (LinearMap.fst ℝ E E)
  have h₂ := hp.map (LinearMap.snd ℝ E E)
  exact (Curve.pi (f := fun t s => f ((p t).1 + s • (p t).2)) (fun s =>
    hf (h₁.add (h₂.const_smul s)))).map (Curve.coeff 1)

lemma chain (hf : LinePoly n f) {p : ℝ → E} (hp : Curve m p) :
    Curve.coeff 1 (fun t => f (p t)) = linDiff f (p 0) (Curve.coeff 1 p) := by
  obtain ⟨g, hg, hg0, h⟩ := hp.exists_slope
  have hdiag := Curve.coeff_one_diag (f := fun s t => f (p 0 + s • g t))
    (fun t => hf.line _ (g t)) (fun s => hf ((Curve.const _).add (hg.const_smul s)))
  simp only [hg0, zero_smul, add_zero, Curve.coeff_one_const] at hdiag
  refine Eq.trans ?_ hdiag
  exact congrArg _ (funext fun t => congrArg f (h t))

lemma diff_comp {g : F → G} (hg : LinePoly m g) (hf : LinePoly n f) (x h : E) :
    linDiff (fun y => g (f y)) x h = linDiff g (f x) (linDiff f x h) := by
  have := hg.chain (hf.line x h)
  simp only [zero_smul, add_zero] at this
  exact this

lemma diff_map (hf : LinePoly n f) (L : F →ₗ[ℝ] G) (x h : E) :
    linDiff (fun y => L (f y)) x h = L (linDiff f x h) :=
  (hf.line x h).coeff_map L 1

lemma diff_map₂ (hf : LinePoly n f) {g : E → G} (hg : LinePoly m g)
    {H : Type*} [AddCommGroup H] [Module ℝ H] (L : F →ₗ[ℝ] G →ₗ[ℝ] H) (x h : E) :
    linDiff (fun y => L (f y) (g y)) x h =
      L (linDiff f x h) (g x) + L (f x) (linDiff g x h) := by
  have := (hf.line x h).coeff_one_map₂ (hg.line x h) L
  simp only [zero_smul, add_zero] at this
  exact this

end LinePoly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
