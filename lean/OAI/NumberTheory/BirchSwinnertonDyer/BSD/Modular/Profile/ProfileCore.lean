module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Corner.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.BadAction

/-!
# Core for local-global transfer in characteristic zero

Auxiliary predicates, enabling the same argument on spectral vectors
at a given residual datum or in more general packets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Profile

open Auto Common Corner

variable {p q : Nat.Primes} {t : Packet p} {X : Start p}
    {ρ : GRep Gℚ (Cp p)}

/-- Hypotheses on the characteristic-zero representation. -/
structure Regular (ρ : GRep Gℚ (Cp p)) : Prop where
  two : IsUnit (2 : ℤ_[p])
  cyclo : ρ.Cyclo p
  conj : ρ qbarConj = signMat _
  upper : ∃ g, ρ g 0 1 ≠ 0
  lower : ∃ g, ρ g 1 0 ≠ 0

theorem regular (h : X.Lift ρ) : Regular ρ where
  two := X.two_unit
  cyclo := h.cyclo
  conj := h.conj
  upper := X.upper.imp fun _ => (h.red ..).ne_zero
  lower := X.lower.imp fun _ => (h.red ..).ne_zero

/-- Eigen-condition with cyclotomic determinant. -/
def Wave (ρ : GRep Gℚ (Cp p)) (x : Spectral t) : Prop :=
  ∀ g, g • x + algebraMap ℤ_[p] (Cp p) (cyc ℚ p g) • (g⁻¹ • x) = ρ.tr g • x

theorem wave {x : X.V} (h : X.Eigen ρ x) : Wave ρ x :=
  fun g => by rw [algebraMap_smul, ← X.vt_eq, h]

variable {x y : Spectral t}

namespace Wave

theorem zero : Wave ρ (0 : Spectral t) := fun _ => by simp

theorem add (hx : Wave ρ x) (hy : Wave ρ y) : Wave ρ (x+y) :=
  fun _ => by simp only [smul_add]; rw [add_add_add_comm, hx, hy]


theorem sum {ι : Type*} (s : Finset ι) {f : ι → Spectral t}
    (h : ∀ i, Wave ρ (f i)) : Wave ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i _ hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem smul (hx : Wave ρ x) (c : Cp p) : Wave ρ (c • x) :=
  fun _ => by simp only [smul_comm _ c, ← smul_add]; rw [hx]

theorem translate (hx : Wave ρ x) (a : G) : Wave ρ (a • x) :=
  fun _ => by simp only [smul_comm _ a, ← smul_add]; rw [hx]

theorem gal (hx : Wave ρ x) (h : Gℚ) : Wave ρ (h • x) := by
  intro g
  have hh := hx (h⁻¹ * g * h⁻¹⁻¹)
  rw [ρ.tr_conj, map_mul, map_inv, map_mul, mul_comm (cyc ℚ p h⁻¹),
    mul_inv_cancel_right] at hh
  rw [← smul_left_cancel_iff h⁻¹, smul_add, smul_comm h⁻¹ (ρ.tr _),
    smul_comm h⁻¹ (algebraMap _ _ _), inv_smul_smul]
  simpa only [mul_smul, mul_inv_rev, inv_inv] using hh

theorem test (hx : Wave ρ x) (hr : Regular ρ) (hne : x ≠ 0)
    {a} {f : Spectral t → Spectral t} (hw : Match (Cp p) ρ a f) :
    a = 0 ↔ ∀ h : Gℚ, f (h • x) = 0 :=
  test_cp hr.two hr.conj hr.upper hr.lower hne (fun g h => hx.gal h g) hw

theorem spherical (hx : Wave ρ x) (hr : Regular ρ) (hne : x ≠ 0)
    (hq : q ≠ p) (hfix : FixedAt q ⊤ x) : ρ.UnramAt q := by
  intro i hi
  change ρ (loc q i) = 1
  rw [← sub_eq_zero, hx.test hr hne ((Match.action _).sub .one)]
  intro h
  rw [sub_eq_zero]
  exact Spectral.ext fun u => by
    rw [Spectral.gal_apply]
    exact H.unram hq ((h • x).fixedAt_iff.mp (hfix.smul h) u) hi

theorem hecke (hx : Wave ρ x) (hq : q ≠ p) (hfix : FixedAt q ⊤ x) :
    hecke q x = ρ.tr (Frob q) • x := by
  rw [← hx, cyc_Frob hq, map_natCast, Nat.cast_smul_eq_nsmul]
  exact Spectral.ext fun u => by
    simp only [Spectral.hecke_apply, Spectral.add_apply, Spectral.gal_apply,
      Spectral.nat_smul_apply]
    exact (H.es hq (x.fixedAt_iff.mp hfix u)).symm

end Wave

section matrix

variable {K : Type*} [Field K] {A : Mat K} {u v : K}

private theorem det_sub_scalar (A : Mat K) (u : K) :
    (A - u • (1 : Mat K)).det = A.det - u * A.trace + u ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

theorem trace_iwahori [CharZero K]
    (hs : u ^ 2 = 1) (hd : A.det = q.val)
    (he : (A ^ 4 - ((q.val : K)^4) • (1 : Mat K)) * (A - u • (1 : Mat K)) = 0) :
    A.trace = u * (q.val + 1) := by
  by_cases h : (A - u • (1 : Mat K)).det = 0
  · rw [det_sub_scalar, hs, hd] at h
    linear_combination -u * h - A.trace * hs
  · have eq := sub_eq_zero.mp (((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr h)).mul_left_eq_zero.mp he)
    have e := congrArg Matrix.det eq
    rw [Matrix.det_pow, hd, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, mul_one, ← pow_mul] at e
    exact (ne_of_lt (pow_lt_pow_right₀ q.prop.one_lt (show 4 < 4*2 by decide))
      (by exact_mod_cast e)).elim

theorem trace_unip (hd : A.det = 1) (he : (A - 1)*(A - 1) = 0) : A.trace = 2 := by
  have e := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_zero, mul_self_eq_zero] at e
  rw [← one_smul K (1 : Mat K), det_sub_scalar, hd] at e
  linear_combination -e

/-- Detect a forbidden eigenvalue by a vanishing power sum.
The coefficients may incorporate an auxiliary character. -/
theorem exclude [CharZero K] (hd : A.det = 1) {z : Kˣ}
    (ht : z.val + (z⁻¹).val = A.trace) {n : ℕ} (hn : n ≠ 0)
    (c : ℕ → K) (e : ℕ → ℕ) (hc : ∀ i, c i * z.val ^ e i = 1) :
    ∑ i ∈ Finset.range n, c i • A ^ e i ≠ 0 := by
  intro h
  have hx : (A - z.val • (1 : Mat K)).det = 0 := by
    rw [det_sub_scalar, hd, ← ht]
    linear_combination -z.mul_inv
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at he
  have pow (i : ℕ) : (A ^ i).mulVec v = z.val ^ i • v := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        he, ← mul_smul, pow_succ]
  have h' := congrArg (fun a : Mat K => a.mulVec v) h
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, pow, ← mul_smul, hc, one_smul,
    Matrix.zero_mulVec, Finset.sum_const, Finset.card_range] at h'
  rw [← Nat.cast_smul_eq_nsmul K] at h'
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr hn) hv) h'

end matrix

section cyclic

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {M : Type*} [Monoid M] [DistribMulAction M V] [SMulCommClass M K V]

/-- For many identities on a vector with cyclic symmetry it suffices
to check on the eigenvectors. No finite-dimensionality needed.
The expression as a weighted sum makes it easy to check auxiliary
properties of the vectors. -/
theorem cyclic (d : M) (n : ℕ) (hn : 0 < n) (x : V) (hx : d ^ n • x = x)
    (P : V → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (eigen : ∀ (w : K), w ≠ 0 → ∀ y : V,
      (∃ c : ℕ → K, y = ∑ i ∈ Finset.range n, c i • d ^ i • x) →
      d • y = w • y → P y) :
    P x := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  let f (j i : ℕ) := (((n : K)⁻¹ * (ζ^i)^j) • d ^ i • x)
  have sum (s : Finset ℕ) (g : ℕ → V) (h : ∀ i, P (g i)) : P (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact add _ _ (h i) ih
  have expand : (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, f j i) = x := by
    rw [Finset.sum_comm]
    simp only [f, ← Finset.sum_smul, ← Finset.mul_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hne
      rw [geom_sum_eq (hζ.pow_ne_one_of_pos_of_lt hne (Finset.mem_range.mp hi)),
          pow_right_comm, hζ.pow_eq_one]
      simp
    · exact fun h => (h (Finset.mem_range.mpr hn)).elim
  rw [← expand]
  apply sum
  intro j
  have nz : ζ^j ≠ 0 := pow_ne_zero _ (hζ.ne_zero hn.ne')
  refine eigen _ (inv_ne_zero nz) _
    ⟨fun i => (n : K)⁻¹ * (ζ^i)^j, rfl⟩ ?_
  rw [eq_inv_smul_iff₀ nz, Finset.smul_sum, Finset.smul_sum]
  have succ (i : ℕ) : ζ ^ j • d • f j i = f j (i+1) := by
    unfold f
    rw [smul_comm d ((_ : K)*_), ← mul_smul d, pow_succ' d,
        pow_succ' ζ, mul_pow, ← mul_smul, mul_left_comm]
  simp only [succ]
  have period : f j n = f j 0 := by simp [f,hx,hζ.pow_eq_one]
  exact add_right_cancel <| calc
    _ = _ := (Finset.sum_range_succ' (f j) n).symm
    _ = _ := by rw [Finset.sum_range_succ, period]

end cyclic

section diamond

/-!
When `g` is a Galois operator and `d` an adelic operator of finite order
(on the vector of interest), consider a power of the quadratic relation
`(g-d)(g-d⁻¹)`. On a wave for ρ, with det(ρ g)=1, this relation is
just `g * (tr(ρ g) - d - d⁻¹)`. Thus if that power kills the vector,
`tr(ρ g)` acts as the sum of diamond operators.
-/

variable {g : Gℚ} {d : G}

private theorem diamond_smul (c : Cp p) (x : Spectral t) :
    diamond g d (c • x) = c • diamond g d x := by
  simp only [diamond_apply, smul_comm _ c, ← smul_sub]


private theorem diamond_g (x : Spectral t) :
    diamond g d (g • x) = g • diamond g d x := by
  rw [diamond_apply, diamond_apply, smul_comm d⁻¹ g, ← smul_sub, smul_comm d g, ← smul_sub]

private theorem diamond_d (x : Spectral t) :
    diamond g d (d • x) = d • diamond g d x := by
  simp only [diamond_apply, smul_sub, smul_comm d g, smul_inv_smul, inv_smul_smul]

private theorem diamond_pow (i : ℕ) (x : Spectral t) :
    diamond g d (d ^ i • x) = d ^ i • diamond g d x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_smul, diamond_d, ih, mul_smul]

private theorem inverse_d {w : Cp p} (hw : w ≠ 0) (h : d • x = w • x) :
    d⁻¹ • x = w⁻¹ • x := by
  rw [eq_inv_smul_iff₀ hw, smul_comm, ← h, inv_smul_smul]

theorem Wave.diamond_eigen (hx : Wave ρ x) (hc : (cyc ℚ p g) = 1)
    (hne : x ≠ 0) {w : Cp p} (hw : w ≠ 0) (h : d • x = w • x)
    (he : diamond g d (diamond g d x) = 0) :
    ρ.tr g = w + w⁻¹ := by
  have hh := hx g
  rw [hc, Units.val_one, map_one, one_smul] at hh
  have eq : diamond g d x = (ρ.tr g - (w + w⁻¹)) • g • x := by
    rw [diamond_apply, smul_sub, smul_sub, smul_inv_smul, smul_comm d g,
      inverse_d hw h, h, smul_comm (_ - _) g, sub_smul, ← hh, add_smul,
      smul_sub, smul_add, smul_inv_smul, smul_add]
    abel
  rw [eq, diamond_smul, diamond_g, eq] at he
  by_contra hne'
  simp [smul_eq_zero_iff_eq, hne, sub_eq_zero, hne'] at he

theorem Wave.diamond_trace (hx : Wave ρ x) (hc : cyc ℚ p g = 1)
    {n : ℕ} (hn : 0 < n) (hd : d ^ n • x = x)
    (he : diamond g d (diamond g d x) = 0) :
    ρ.tr g • x = d • x + d⁻¹ • x ∧ (ρ.tr g = 2 → d • x = x) := by
  refine cyclic (Cp p) d n hn x hd (fun y =>
    ρ.tr g • y = d • y + d⁻¹ • y ∧ (ρ.tr g = 2 → d • y = y)) (by simp) ?_ ?_
  · rintro y z ⟨ey,py⟩ ⟨ez,pz⟩
    simp only [smul_add, ey, ez]
    exact ⟨add_add_add_comm .., fun h => by rw [py h, pz h]⟩
  · rintro w hw y ⟨c,hy⟩ heig
    by_cases hzero : y = 0
    · simp [hzero]
    have wave : Wave ρ y := by
      rw [hy]
      exact Wave.sum _ (fun i => (hx.translate _).smul _)
    have hh : diamond g d (diamond g d y) = 0 := by
      simp only [hy, map_sum, diamond_smul, diamond_pow, he, smul_zero, Finset.sum_const_zero]
    rw [wave.diamond_eigen hc hzero hw heig hh, inverse_d hw heig, heig, add_smul]
    refine ⟨rfl, fun e => ?_⟩
    have : (w-1)^2 = 0 := by linear_combination w * e - mul_inv_cancel₀ hw
    rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero this), one_smul]

end diamond

/-! ## Local profiles -/

private theorem cyc_one (hq : q ≠ p) {τ : Gq q} (ht : τ ∈ Iq q) :
    cyc ℚ p (loc q τ) = 1 := by
  rw [cyc_loc, cyc_Iq hq ht]

namespace Wave

theorem iw_nil (hx : Wave ρ x) (hr : Regular ρ) (hne : x ≠ 0)
    (hq : q ≠ p) (hfix : FixedAt q (iw q) x)
    {i j : Gq q} (hi : i ∈ Iq q) (hj : j ∈ Iq q) :
    (ρ (loc q i) - 1) * (ρ (loc q j) - 1) = 0 := by
  rw [hx.test hr hne (((Match.action _).sub .one).mul ((Match.action _).sub .one))]
  intro h
  rw [sub_eq_zero]
  exact Spectral.ext fun u =>
    H.iw_nil hq ((h • x).fixedAt_iff.mp (hfix.smul h) u) hi hj

theorem iw_trace (hx : Wave ρ x) (hr : Regular ρ) (hne : x ≠ 0)
    (hq : q ≠ p) (hfix : FixedAt q (iw q) x)
    {i : Gq q} (hi : i ∈ Iq q) : ρ.tr (loc q i) = 2 :=
  trace_unip ((hr.cyclo.loc q).Iq hq hi) (hx.iw_nil hr hne hq hfix hi hi)

theorem iw_new (hx : Wave ρ x) (hr : Regular ρ) (hne : x ≠ 0)
    (hq : q ≠ p) (hnew : NewAt q x)
    {σ : ℤ} (hs : σ ^ 2 = 1) (he : weyl q • x = (-σ) • x) :
    ρ.tr (Frob q) = σ * (q.val + 1) := by
  refine trace_iwahori (by exact_mod_cast hs) (hr.cyclo.Frob hq) ?_
  rw [← map_pow, hx.test hr hne
    (((Match.action _).sub (Match.one.smul _)).mul ((Match.action _).sub (Match.one.smul _)))]
  intro h
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul,
    sub_eq_add_neg (Frob q • _), ← neg_smul, smul_comm (-σ) h, ← he, smul_comm h (weyl q)]
  exact Spectral.ext fun u =>
    H.iw_new hq (((h • x).newAt_iff q).mp (hnew.smul h) u)

private theorem diamond_sq (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ)
    (hfix : FixedAt q (proIw q) x) :
    diamond (loc q τ) (delta q τ) (diamond (loc q τ) (delta q τ) x) = 0 :=
  Spectral.ext fun u => H.diamond_sq hq ht (x.fixedAt_iff.mp hfix u)

theorem diagonal (hx : Wave ρ x) (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ)
    (hfix : FixedAt q (proIw q) x) :
    ρ.tr (loc q τ) • x = delta q τ • x + (delta q τ)⁻¹ • x ∧
      (ρ.tr (loc q τ) = 2 → delta q τ • x = x) := by
  have h := hfix.mono ball_le_proIw
  refine hx.diamond_trace (cyc_one hq ht.mem) (orderOf_pos (GL2.diag (tameCyclo q τ) 1))
    ?_ (diamond_sq hq ht hfix)
  rw [delta, ← h.hereF_pow, pow_orderOf_eq_one, h.hereF_one]

theorem diagonal_eigen (hx : Wave ρ x) (hne : x ≠ 0)
    (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ)
    (hfix : FixedAt q (proIw q) x) {w : (Cp p)ˣ} (he : delta q τ • x = w.val • x) :
    ρ.tr (loc q τ) = w.val + (w⁻¹).val :=
  by simpa using hx.diamond_eigen (cyc_one hq ht.mem) hne w.ne_zero he (diamond_sq hq ht hfix)

/-- If inertia trace is 2 then pro-Iwahori and Iwahori invariants coincide. -/
theorem iw_of_trace (hx : Wave ρ x) (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ)
    (hfix : FixedAt q (proIw q) x) (he : ρ.tr (loc q τ) = 2) :
    FixedAt q (iw q) x :=
  hfix.iw_of_gen x.central ht.tameCyclo_gen ((hx.diagonal hq ht hfix).2 he)

end Wave

/-! ## Super exclusions -/

private theorem apply_super (hx : Super q x) (u : Tests p) : Super q (x u) := by
  refine ⟨x.fixedAt_iff.mp hx.fixed u, fun g => ?_⟩
  simpa [usum_apply] using congrArg (fun y : Spectral t => y u) (hx.kill g)

private theorem clear_scalar {x : Spectral t} {m : ℕ} (hm : m ≠ 0)
    (h : ∀ u, m • x u = 0) : x = 0 := by
  have eq : m • x = 0 := Spectral.ext h
  rw [← Nat.cast_smul_eq_nsmul (Cp p)] at eq
  exact (smul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr hm)

private theorem relations (t : Packet p) (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) :
    ∃ n, Singer n ∧ ∀ x : Spectral t, Super q x →
      (∑ i ∈ Finset.range (q.val + 1), loc q τ ^ ((q.val - 1) * i) • x) = 0 ∧
      (∑ i ∈ Finset.range (q.val ^ 2 - 1), loc q τ ^ i • hereF q n ^ i • x) = 0 := by
  obtain ⟨n,hn,m,hm,he⟩ := H.super_relations t hq ht
  refine ⟨n,hn,fun x hx => ⟨clear_scalar hm ?_, clear_scalar hm ?_⟩⟩
  · intro u
    rw [Spectral.sum_apply]
    exact (he (x u) (apply_super hx u)).1
  · intro u
    rw [Spectral.sum_apply]
    exact (he (x u) (apply_super hx u)).2

/-- In the super sector the two inertia eigenvalues cannot be of order
dividing q−1. -/
theorem Wave.nonsplit (hx : Wave ρ x) (hr : Regular ρ) (hne : x ≠ 0)
    (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) (hs : Super q x)
    {z : (Cp p)ˣ} (hz : z.val + (z⁻¹).val = ρ.tr (loc q τ)) :
    z ^ (q.val - 1) ≠ 1 := by
  obtain ⟨_,_,he⟩ := relations t hq ht
  have hd : (ρ (loc q τ)).det = 1 := (hr.cyclo.loc q).Iq hq ht.mem
  intro bad
  apply exclude hd hz (Nat.succ_ne_zero q.val) (fun _ => 1) (fun i => (q.val - 1)*i)
  · intro i
    rw [pow_mul, ← Units.val_pow_eq_pow_val, bad, Units.val_one, one_pow, one_mul]
  simp only [one_smul, ← map_pow ρ]
  rw [hx.test hr hne (Match.sum _ (fun i => .action _))]
  exact fun g => (he _ (hs.smul g)).1

/-- A generator of the nonsplit torus omits both inertia eigenvalues in
the super sector (mixed relation). -/
theorem singer (t : Packet p) (hq : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) :
    ∃ n, Singer n ∧ ∀ (ρ : GRep Gℚ (Cp p)) (x : Spectral t),
      Wave ρ x → Regular ρ → x ≠ 0 → Super q x →
      ∀ z : (Cp p)ˣ, z.val + (z⁻¹).val = ρ.tr (loc q τ) →
        hereF q n • x ≠ z.val • x := by
  obtain ⟨n,hn,he⟩ := relations t hq ht
  refine ⟨n,hn,fun ρ x hx hr hne hs z hz bad => ?_⟩
  have hd : (ρ (loc q τ)).det = 1 := (hr.cyclo.loc q).Iq hq ht.mem
  have hi : (z⁻¹).val + (z⁻¹⁻¹).val = (ρ (loc q τ)).trace := by rw [inv_inv,add_comm,hz]; rfl
  have hq' : q.val ^ 2 - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ q.prop.one_lt (by decide))
  apply exclude hd hi hq' (fun i => z.val ^ i) (fun i => i)
    (fun i => by rw [← mul_pow, z.mul_inv, one_pow])
  simp only [← map_pow ρ]
  rw [hx.test hr hne (Match.sum _ (fun i => (Match.action _).smul _))]
  intro g
  have pow (i : ℕ) : hereF q n ^ i • x = z.val ^ i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_smul, ih, smul_comm, bad, ← mul_smul, pow_succ]
  rw [← (he _ (hs.smul g)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (hereF q n ^ i) g, pow, smul_comm g, smul_comm (loc q τ ^ i) (z.val ^ i)]

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
