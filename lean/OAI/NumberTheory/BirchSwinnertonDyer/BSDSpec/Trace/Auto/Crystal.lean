module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Auto
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.Galois.Profinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.FundamentalImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.FontaineActual

/-!
# Nonarchimedean bounds from Galois and crystalline data

For a matrix of crystalline periods with columns forming a
ℚp-space with Frobenius, obtain the eigenvalue bound after
multiplication by t^b to have nonnegative filtration. Lift
these periods into Disc: adapt the fundamental exact sequence
proof to strip unnecessary t powers. Then use contractiveness
of Disc Frobenius.

This lets us work directly with Crystal input in place of
routing through filtered Frobenius modules and a general
weak admissibility theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

noncomputable section

open Abelian Filter
open scoped Topology

/-! ## Compact powers -/

section

variable {n d : ℕ} {k : Type} [NontriviallyNormedField k]

def CompactPower (A : Square d k) : Prop :=
  ∃ C : Set (Square d k), IsCompact C ∧ ∀ j : ℕ, A^j ∈ C

variable {A : Square d k}

lemma CompactPower.pow (h : CompactPower A) (m : ℕ) : CompactPower (A^m) := by
  obtain ⟨C, hc, e⟩ := h
  exact ⟨C, hc, fun j => by rw [← pow_mul]; apply e⟩

lemma CompactPower.contract [ProperSpace k] {D : Type} [NormedAddCommGroup D] [NormedSpace k D]
    (i : (Fin d → k) →ₗ[k] D) (inj : Function.Injective i)
    (step : ∀ x, ‖i (A.mulVec x)‖ ≤ ‖i x‖) :
    CompactPower A := by
  obtain ⟨K, _, hK⟩ := i.injective_iff_antilipschitz.mp inj
  have b (x) (n : ℕ) : ‖(A^n).mulVec x‖ ≤ K * ‖i x‖ := by
    have e := hK.le_mul_dist ((A^n).mulVec x) 0
    rw [dist_zero_right, map_zero, dist_zero_right] at e
    refine e.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    clear e
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact (step _).trans ih
  let boxes (j : Fin d) :=
    Metric.closedBall (0 : Fin d → k) (K * ‖i (Pi.single j 1)‖)
  let assemble (m : Fin d → Fin d → k) : Square d k := .of fun a j => m j a
  refine ⟨assemble '' Set.univ.pi boxes,
    (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).image ?_, ?_⟩
  · unfold assemble
    fun_prop
  · intro n
    refine ⟨(A^n).col, fun j _ => ?_, rfl⟩
    rw [← Matrix.mulVec_single_one]
    exact mem_closedBall_zero_iff.mpr (b _ _)

lemma CompactPower.map {l : Type} [NontriviallyNormedField l]
    (h : CompactPower A) (f : k →+* l) (hc : Continuous f) :
    CompactPower (A.map f) := by
  obtain ⟨C, cp, e⟩ := h
  have cont : Continuous fun X : Square d k => X.map f := by
    fun_prop
  refine ⟨_, cp.image cont, fun j => ⟨A^j, e j, ?_⟩⟩
  exact map_pow f.mapMatrix _ _

private lemma eigenvector (W : Square n k) (x : k) (hx : W.charpoly.IsRoot x) :
    ∃ y, W.mulVec y = x • y ∧ y ≠ 0 := by
  have he : Module.End.HasEigenvalue (Matrix.toLin' W) x := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
  obtain ⟨y, hy⟩ := he.exists_hasEigenvector
  exact ⟨y, hy.apply_eq_smul, hy.2⟩

private lemma CompactPower.bound (h : CompactPower A)
    (P : Matrix (Fin n) (Fin d) k) (W : Square n k) (s x : k)
    (proj : Function.Surjective P.mulVec)
    (eq : P * A = s • (W * P))
    (hx : W.charpoly.IsRoot x) :
    ‖s * x‖ ≤ 1 := by
  obtain ⟨y, hy, ne⟩ := eigenvector W x hx
  obtain ⟨z, hz⟩ := proj y
  let f (B : Square d k) := P.mulVec (B.mulVec z)
  have cp : Continuous f := by unfold f; fun_prop
  have val (j : ℕ) : f (A^j) = (s*x)^j • y := by
    unfold f
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ P A,
        eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        hy, smul_comm ((s*x)^j) x, ← mul_smul, ← mul_smul, ← pow_succ']
  obtain ⟨C, cc, e⟩ := h
  obtain ⟨r, hr⟩ := (cc.image cp.norm).bddAbove
  by_contra! lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (r / ‖y‖) lt
  rw [div_lt_iff₀ (norm_pos_iff.mpr ne)] at hj
  apply hj.not_ge
  apply hr
  exact ⟨A^j, e j, by simp [val, norm_smul]⟩

private lemma CompactPower.direct (h : CompactPower A)
    (x : k) (hx : A.charpoly.IsRoot x) : ‖x‖ ≤ 1 := by
  rw [← one_mul x]
  exact h.bound 1 A 1 x (fun y => ⟨y, by simp⟩) (by simp) hx

/-! ## Bounds on matched spectra -/

variable {p : Nat.Primes} {ι : PadicAlgCl p ≃+* ℂ}

private lemma mem_spec {W : Square n (PadicAlgCl p)} {x : ℂ}
    (hx : x ∈ spec ι W) :
    W.charpoly.IsRoot (ι.symm x) := by
  unfold spec at hx
  have one := Polynomial.isRoot_of_mem_roots hx
  unfold Polynomial.IsRoot
  apply ι.toRingHom.injective
  rw [← Polynomial.eval_map_apply, show ι.toRingHom (ι.symm x) = x from
    ι.apply_symm_apply x, map_zero]
  exact one

public lemma Matches.bound {K : Type} [Field K] [NumberField K] {F : Frame K}
    {a : Params F} {v : F.V} {ρ : Rep K p n}
    (m : Matches F a ι ρ v) (hc : Continuous ρ)
    (x : ℂ) (hx : x ∈ a v) (s : ℕ) :
    ‖(s : PadicAlgCl p) * ι.symm x‖ ≤ 1 := by
  let g := (F.frob v)⁻¹
  have h : CompactPower (ρ g) :=
    ⟨_, isCompact_range hc, fun j => ⟨g^j, map_pow _ _ _⟩⟩
  rw [← m.2] at hx
  rw [norm_mul]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
    (h.direct _ (mem_spec hx))

lemma projected_bound (f b : ℕ) (φ : Square d ℚ_[p])
    (P : Matrix (Fin n) (Fin d) (PadicAlgCl p)) (W : Square n (PadicAlgCl p))
    (cp : CompactPower ((p.val : ℚ_[p])^b • φ))
    (proj : Function.Surjective P.mulVec)
    (eq : P * (φ ^ f).map (algebraMap _ _) = W * P)
    (x : ℂ) (hx : x ∈ spec ι W) :
    ‖((p.val : PadicAlgCl p)^f)^b * ι.symm x‖ ≤ 1 := by
  let i := algebraMap ℚ_[p] (PadicAlgCl p)
  have pow := (cp.pow f).map i (continuous_algebraMap _ _)
  refine pow.bound P W _ _ proj ?_ (mem_spec hx)
  have map (s : ℚ_[p]) (X : Square d ℚ_[p]) : (s • X).map i = i s • X.map i := by
    ext
    exact map_mul i _ _
  rw [smul_pow, map, map_pow, map_pow, map_natCast, Matrix.mul_smul, pow_right_comm]
  exact congrArg _ eq

/-! ## Period-matrix criterion -/

section

variable {r : ℕ} {D : Type} [NormedCommRing D] [NormedAlgebra k D]

private def periodMap (Y : Matrix (Fin r) (Fin d) D) :
    (Fin d → k) →ₗ[k] (Fin r → D) where
  toFun x := Y.mulVec (fun j => algebraMap k D (x j))
  map_add' x y := by
    rw [← Matrix.mulVec_add]
    congr 1
    exact funext fun _ => map_add _ _ _
  map_smul' s x := by
    rw [RingHom.id_apply, ← Matrix.mulVec_smul]
    congr 1
    ext j
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]

private lemma period_step (Y : Matrix (Fin r) (Fin d) D) (φ : D →ₐ[k] D)
    (eq : Y.map φ = Y * A.map (algebraMap k D)) (x : Fin d → k) (i) :
    φ (periodMap Y x i) = periodMap Y (A.mulVec x) i := by
  let s := algebraMap k D
  change φ.toRingHom (Y.mulVec (s ∘ x) i) = Y.mulVec (s ∘ A.mulVec x) i
  rw [RingHom.map_mulVec]
  change ((Y.map φ).mulVec _) i = _
  rw [eq, ← Matrix.mulVec_mulVec,
    show φ.toRingHom ∘ (s ∘ x) = s ∘ x from funext fun _ => φ.commutes _,
    show s ∘ A.mulVec x = _ from funext (s.map_mulVec A x)]

variable {B : Type} [Field B] [Algebra k B]

lemma CompactPower.period [ProperSpace k]
    (C : Matrix (Fin r) (Fin d) B) (Y : Matrix (Fin r) (Fin d) D)
    (φ : D →ₐ[k] D) (norm : ∀ y, ‖φ y‖ ≤ ‖y‖)
    (e : D →ₐ[k] B) (t : B) (ne : t ≠ 0)
    (inj : ∀ x : Fin d → k, C.mulVec (fun i => algebraMap k B (x i)) = 0 → x = 0)
    (lift : ∀ i j, e (Y i j) = C i j * t)
    (eq : Y.map φ = Y * A.map (algebraMap k D)) :
    CompactPower A := by
  apply CompactPower.contract (periodMap Y)
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply inj
    ext i
    have h := congrArg e.toRingHom (congrFun hx i)
    change e.toRingHom (Y.mulVec (algebraMap k D ∘ x) i) = e.toRingHom 0 at h
    have l : Y.map e.toRingHom = t • C := by
      ext i j
      exact (lift i j).trans (mul_comm _ _)
    rw [map_zero, RingHom.map_mulVec, l,
      show e.toRingHom ∘ (algebraMap k D ∘ x) = algebraMap k B ∘ x from
        funext fun _ => e.commutes _, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left ne
  · intro x
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [← period_step Y φ eq]
    exact (norm _).trans (norm_le_pi_norm _ i)

end

end

open BSD.Common.Hodge BDR

variable {p : Nat.Primes} {r d : ℕ}

/-! ## Lifting period matrices -/

private def Lift (b : ℕ) (x : BDR p) (y : Disc p) : Prop :=
  algebraMap _ _ y = x * t p ^ b ∧
    algebraMap _ _ (Disc.phi y) = phi x * ((p : ℕ) * t p)^b

private lemma shift (b : ℕ) (x : BDR p) (y : Disc p) :
    Lift (b+1) x (y * Disc.t p) ↔ Lift b x y := by
  have ne := t_ne_zero p
  have pne : (p.val : BDR p) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  unfold Lift
  rw [map_mul, Disc.t_bdr, pow_succ, ← mul_assoc, mul_left_inj' ne,
    map_mul Disc.phi, Disc.phi_t, map_mul, map_mul, map_natCast, Disc.t_bdr,
    pow_succ, ← mul_assoc (phi x), mul_left_inj' (mul_ne_zero pne ne)]

private lemma high {x : BDR p} (hx : x ∈ cris p) :
    ∀ᶠ b in atTop, ∃ y, Lift b x y := by
  obtain ⟨n, hn⟩ := phi_lift_disc hx
  filter_upwards [eventually_ge_atTop n] with b le
  induction b, le using Nat.le_induction with
  | base => exact hn
  | succ b _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨_, (shift _ _ _).mpr hy⟩

private lemma equation
    {C : Matrix (Fin r) (Fin d) (BDR p)} {φ : Square d ℚ_[p]}
    (eq : C.map phi = C * φ.map (algebraMap _ _))
    {b : ℕ} {Y : Matrix (Fin r) (Fin d) (Disc p)}
    (l : ∀ i j, Lift b (C i j) (Y i j)) :
    Y.map Disc.phi = Y * ((p.val : ℚ_[p]) ^ b • φ).map (algebraMap _ _) := by
  ext i j
  apply Disc.inj p
  rw [Matrix.map_apply, (l i j).2, ← Matrix.map_apply (M := C) (f := phi), eq,
    Matrix.mul_apply, Finset.sum_mul, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.map_apply, map_mul, (l i k).1, Matrix.map_apply,
    ← IsScalarTower.algebraMap_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, map_pow, map_natCast, mul_pow]
  ac_rfl

private lemma divisible
    {Y : Matrix (Fin r) (Fin d) (Disc p)}
    {M : Square d (Disc p)}
    (eq : Y.map Disc.phi = Y * M)
    (zero : ∀ i j, Disc.θ (Y i j) = 0)
    (i j) : Disc.t p ∣ Y i j := by
  apply Disc.t_dvd
  intro k
  induction k generalizing j with
  | zero => exact zero i j
  | succ k ih =>
    have e : Disc.phi (Y i j) = (Y * M) i j :=
      congrArg (fun Z => Z i j) eq
    rw [Disc.leg_succ, e, Matrix.mul_apply, map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_mul, ih, zero_mul]

private lemma Lift.theta {b n : ℕ} {x : BDR p} {y : Disc p}
    (l : Lift n x y) (lo : x ∈ fil p (-b)) (lt : b < n) :
    Disc.θ y = 0 := by
  rw [Disc.θ_apply, l.1]
  apply residue_eq_zero
  have h := mul_mem_fil lo (t_zpow_mem_fil p n)
  rw [zpow_natCast] at h
  exact fil_anti p (by omega) h

private lemma lift_matrix
    {C : Matrix (Fin r) (Fin d) (BDR p)} {φ : Square d ℚ_[p]} {b : ℕ}
    (crisC : ∀ i j, C i j ∈ cris p)
    (eq : C.map phi = C * φ.map (algebraMap _ _))
    (lo : ∀ i j, C i j ∈ fil p (-b)) :
    ∃ Y : Matrix (Fin r) (Fin d) (Disc p), ∀ i j, Lift b (C i j) (Y i j) := by
  let L n := ∃ Y : Matrix (Fin r) (Fin d) (Disc p),
    ∀ i j, Lift n (C i j) (Y i j)
  have highL : ∀ᶠ n in atTop, L n := by
    have h : ∀ᶠ n in atTop, ∀ i j, ∃ y, Lift n (C i j) y :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => high (crisC i j)
    filter_upwards [h] with n hn
    choose y hy using hn
    exact ⟨.of y, hy⟩
  suffices ∀ n, b ≤ n → L n → L b by
    obtain ⟨n, hn, hl⟩ := ((eventually_ge_atTop b).and highL).exists
    exact this n hn hl
  intro n le
  induction n, le using Nat.le_induction with
  | base => exact id
  | succ n le ih =>
    rintro ⟨Y, l⟩
    have dvd := divisible (equation eq l) (fun i j =>
      (l i j).theta (lo i j) (Nat.lt_succ_of_le le))
    choose z hz using dvd
    refine ih ⟨.of z, fun i j => (shift _ _ (z i j)).mp ?_⟩
    rw [mul_comm, ← hz]
    exact l i j

/-! ## From filtration to compact powers -/

private lemma column_low (x : Fin r → BDR p) (c : ℤ)
    (step : ∀ i < c, (∀ k, x k ∈ fil p i) → ∀ k, x k ∈ fil p (i+1)) :
    ∀ k, x k ∈ fil p c := by
  have e : ∀ᶠ i in atBot, ∀ k, x k ∈ fil p i := by
    refine eventually_all.mpr fun k => ?_
    obtain ⟨j, hj⟩ := exists_fil (x k)
    exact (eventually_le_atBot j).mono fun _ le => fil_anti p le hj
  suffices ∀ i ≤ c, (∀ k, x k ∈ fil p i) → ∀ k, x k ∈ fil p c by
    obtain ⟨i, le, hi⟩ := ((eventually_le_atBot c).and e).exists
    exact this i le hi
  intro i le
  induction i, le using Int.leInductionDown with
  | base => exact id
  | pred i le ih =>
    intro h
    apply ih
    simpa only [sub_add_cancel] using step _ (by omega : i - 1 < c) h

private lemma compact_power
    {C : Matrix (Fin r) (Fin d) (BDR p)} {φ : Square d ℚ_[p]} {b : ℕ}
    (crisC : ∀ i j, C i j ∈ cris p)
    (inj : ∀ x : Fin d → ℚ_[p], C.mulVec (fun i => algebraMap _ _ (x i)) = 0 → x = 0)
    (eq : C.map phi = C * φ.map (algebraMap _ _))
    (lo : ∀ i j, C i j ∈ fil p (-b)) :
    CompactPower ((p.val : ℚ_[p]) ^ b • φ) := by
  obtain ⟨Y, l⟩ := lift_matrix crisC eq lo
  exact CompactPower.period C Y Disc.phi Disc.norm_phi
    (IsScalarTower.toAlgHom ℚ_[p] (Disc p) (BDR p)) (t p ^ b)
    (pow_ne_zero _ (t_ne_zero p)) inj
    (fun i j => (l i j).1)
    (equation eq l)

/-! ## Applying Crystal -/

private lemma low
    (C : Matrix (Fin r) (Fin d) (BDR p))
    (b : ℕ) {J : Finset ℤ} (hJ : ∀ i ∈ J, -(b : ℤ) ≤ i)
    (step : ∀ j, ∀ i ∉ J, Fil (fontaine p) C j i → Fil (fontaine p) C j (i+1)) :
    ∀ i j, C i j ∈ fil p (-b) := by
  intro i j
  refine column_low (fun i => C i j) _ ?_ i
  intro k lt
  simp only [mem_fil]
  exact step j k (fun h => lt.not_ge (hJ k h))

private lemma scalar (p : Nat.Primes) :
    (fontaine p).scalar = algebraMap ℚ_[p] (BDR p) :=
  (IsScalarTower.algebraMap_eq ℚ_[p] (PadicAlgCl p) (BDR p)).symm

/-- Eigenvalue bound from crystalline data, uniform twist
as soon as b dominates the negatives of the jumps. -/
public theorem crystal_bound {J : Finset ℤ} {ι : PadicAlgCl p ≃+* ℂ}
    {f n : ℕ} {a : Multiset ℂ}
    (data : ∀ ζ, RootsOfUnity ζ → ∀ M : Fontaine p ζ, Crystal M J ι f n a)
    (b : ℕ) (hJ : ∀ i ∈ J, -(b : ℤ) ≤ i)
    (x : ℂ) (hx : x ∈ a) :
    ‖((p.val : PadicAlgCl p)^f)^b * ι.symm x‖ ≤ 1 := by
  have roots : RootsOfUnity (zeta p) := ⟨zeta_primitive p, zeta_succ_pow p⟩
  obtain ⟨r, d, C, φ, P, W, crisC, inj, eq, proj, wd, specW, step⟩ :=
    data _ roots (fontaine p)
  rw [← specW] at hx
  refine projected_bound _ _ φ P W ?_ proj wd x hx
  rw [scalar] at inj eq
  exact compact_power crisC inj eq (low C b hJ step)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto
