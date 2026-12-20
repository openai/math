module

public import OAI.NumberTheory.BSD.C02.Charge.Average
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.RingPrism

open Filter Set MeasureTheory RankCircuits
open scoped Topology Pointwise

variable {p : Nat.Primes} (P : RingPrism p)
variable {ι ι' : Type} {M : Type} [AddCommGroup M] [Module P.R M]

open scoped Classical

/-! ## Socle -/

private theorem last_multiple {I : Ideal P.R} (a : P.R) {m : ℕ} (h : a^m ∈ I)
    (x : P.R) (hx : x ∉ I) :
    ∃ r : P.R, r * x ∉ I ∧ a * (r * x) ∈ I := by
  have ex : ∃ i : ℕ, a ^ i * x ∈ I := ⟨m,I.mul_mem_right _ h⟩
  have e := Nat.find_spec ex
  cases n : Nat.find ex with
  | zero => rw [n, pow_zero, one_mul] at e; contradiction
  | succ i =>
    rw [n,pow_succ',mul_assoc] at e
    exact ⟨_,Nat.find_min ex (show i < _ by omega),e⟩

private def corner (k n : ℕ) : P.R := (p.val : P.R)^k * P.u^n

section

variable (k n : ℕ)

private theorem corner_mul (x : P.R) :
    P.corner k n * x ∈ P.gridBox (k+1) (n+1) ↔ ¬ IsUnit x := by
  rw [corner, mul_assoc, gridBox_drop_p, gridBox_drop_u, gridBox, pow_one, pow_one, ← P.maximal]
  rfl

private theorem corner_out : P.corner k n ∉ P.gridBox (k+1) (n+1) := by
  rw [← mul_one (P.corner k n), corner_mul]
  exact not_not_intro isUnit_one

private theorem exists_corner_multiple (x : P.R) (hx : x ∉ P.gridBox (k+1) (n+1)) :
    ∃ r : P.R, r * x - P.corner k n ∈ P.gridBox (k+1) (n+1) := by
  let I := P.gridBox (k+1) (n+1)
  let pR : P.R := p.val
  obtain ⟨r,hr,e⟩ := P.last_multiple pR (P.gridBox_mem_p dvd_rfl) x hx
  obtain ⟨s,hs,g⟩ := P.last_multiple P.u (P.gridBox_mem_u dvd_rfl) _ hr
  -- z nonzero mod I, but killed by p and u. This forces it into
  -- the p^k edge, then the corner.
  let z := s * (r * x)
  have pz : pR * z ∈ I := by
    rw [show pR * z = s * (pR * (r*x)) from mul_left_comm ..]
    exact I.mul_mem_left _ e
  have z1 : z ∈ P.gridBox k (n+1) := by
    rw [← P.gridBox_drop_p _ 1, pow_one, add_comm 1 k]
    exact pz
  rw [gridBox_box, WPrism.mem_box] at z1
  obtain ⟨a,b,ez⟩ := z1
  have za : z - pR^k * a ∈ I := by
    have : z = pR^k * a + P.u^(n+1)*b := ez
    rw [this, add_sub_cancel_left]
    exact P.gridBox_mem_u (dvd_mul_right ..)
  have ua : P.u * a ∈ P.gridBox 1 (n+1) := by
    have h := I.sub_mem (show P.u * z ∈ I from g) (I.mul_mem_left P.u za)
    rw [mul_sub, sub_sub_cancel, mul_left_comm] at h
    exact (P.gridBox_drop_p 1 k _ _).mp h
  have a1 : a ∈ P.gridBox 1 n := by
    rwa [← P.gridBox_drop_u _ _ 1, pow_one, add_comm 1 n]
  rw [gridBox_box, WPrism.mem_box] at a1
  obtain ⟨c,t,ea⟩ := a1
  have h : z - P.corner k n * t ∈ I := by
    rw [← sub_add_sub_cancel z (pR^k * a)]
    apply I.add_mem za
    change (p.val : P.R)^k * a - _ ∈ P.gridBox _ _
    rw [corner, mul_assoc, ← mul_sub, gridBox_drop_p]
    rw [ea,add_sub_cancel_right]
    exact P.gridBox_mem_p (dvd_mul_right ..)
  have u : IsUnit t := by
    by_contra bad
    have f := I.add_mem h ((P.corner_mul k n t).mpr bad)
    rw [sub_add_cancel] at f
    exact hs f
  obtain ⟨t',et⟩ := isUnit_iff_exists_inv.mp u
  have e' := I.mul_mem_right t' h
  rw [sub_mul,mul_assoc _ t,et,mul_one,mul_comm z] at e'
  exact ⟨t' * s * r, by rw [mul_assoc,mul_assoc]; exact e'⟩

end

/-! ## Character duality -/

private theorem char_dot {Q : Type} [CommRing Q] [Finite Q]
    (ψ : AddChar Q ℂ) (faith : ∀ x, (∀ r, ψ (r*x) = 1) → x = 0)
    [Fintype ι] (χ : AddChar (ι → Q) ℂ) :
    ∃ a : ι → Q, ∀ x, ψ (a ⬝ᵥ x) = χ x := by
  let := Fintype.ofFinite Q
  let f (a : ι → Q) := ψ.compAddMonoidHom
    (⟨⟨dotProduct a,dotProduct_zero a⟩, dotProduct_add a⟩ : (ι → Q) →+ Q)
  suffices h : Function.Bijective f by
    obtain ⟨a,rfl⟩ := h.2 χ
    exact ⟨a, fun _ => rfl⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, AddChar.card_eq.symm⟩
  intro a b e
  funext i
  apply sub_eq_zero.mp
  apply faith
  intro r
  have v : ψ (a ⬝ᵥ Pi.single i r) = ψ (b ⬝ᵥ Pi.single i r) :=
    DFunLike.congr_fun e _
  rw [dotProduct_single, dotProduct_single] at v
  rw [mul_comm, sub_mul, sub_eq_add_neg, ψ.map_add_eq_mul, v, ← ψ.map_add_eq_mul,
    add_neg_cancel, ψ.map_zero_eq_one]

open Ideal.Quotient

private theorem separates {R : Type} [CommRing R] (I : Ideal R) [Finite (R ⧸ I)]
    (ψ : AddChar (R ⧸ I) ℂ) (faith : ∀ x, (∀ r, ψ (r*x) = 1) → x = 0)
    [Fintype ι] (U : Submodule R (ι → R))
    (cap : ∀ x, (∀ i, x i ∈ I) → x ∈ U) (x) (hx : x ∉ U) :
    ∃ a : ι → R, a ⬝ᵥ x ∉ I ∧ ∀ y ∈ U, a ⬝ᵥ y ∈ I := by
  let f : (ι → R) →ₗ[R] (ι → R ⧸ I) :=
    LinearMap.pi fun i => I.mkQ.comp (LinearMap.proj i)
  let V := U.map f
  have n : V.mkQ (f x) ≠ 0 := by
    intro e
    obtain ⟨y,hy,ey⟩ := (Submodule.Quotient.mk_eq_zero V).mp e
    have d := cap (x-y) (fun i => Ideal.Quotient.eq.mp (congrFun ey.symm i))
    exact hx ((sub_add_cancel x y) ▸ U.add_mem d hy)
  have : Finite ((ι → R ⧸ I) ⧸ V) := Finite.of_surjective _ V.mkQ_surjective
  obtain ⟨χ,t⟩ := AddChar.exists_apply_ne_zero.mpr n
  obtain ⟨b,hb⟩ := char_dot ψ faith (χ.compAddMonoidHom V.mkQ.toAddMonoidHom)
  choose a ea using fun i => mk_surjective (b i)
  have e (z : ι → R) : ψ (Ideal.Quotient.mk I (a ⬝ᵥ z)) = χ (V.mkQ (f z)) := by
    unfold dotProduct
    simp_rw [map_sum,map_mul,ea]
    exact hb (f z)
  refine ⟨a, fun m => t ?_, fun y hy => eq_zero_iff_mem.mp (faith _ ?_)⟩
  · rw [← e, eq_zero_iff_mem.mpr m, ψ.map_zero_eq_one]
  · intro r
    obtain ⟨r,rfl⟩ := mk_surjective r
    have h : V.mkQ (f (r • y)) = 0 :=
      (Submodule.Quotient.mk_eq_zero V).mpr ⟨_, U.smul_mem r hy,rfl⟩
    rw [← map_mul, ← smul_eq_mul, ← dotProduct_smul, e, h, χ.map_zero_eq_one]

private theorem finite_quot {V : Submodule P.R M} (h : DFin ⊤ V) : Finite (M ⧸ V) := by
  rw [DFin.iff, WPrism.rix_top] at h
  exact Nat.finite_of_card_ne_zero h

variable [BoxFacts]

private theorem corner_separates_succ (k n : ℕ) [Fintype ι]
    (U : Submodule P.R (ι → P.R))
    (cap : ∀ x, (∀ i, x i ∈ P.gridBox (k+1) (n+1)) → x ∈ U) (x) (hx : x ∉ U) :
    ∃ a : ι → P.R, a ⬝ᵥ x ∉ P.gridBox (k+1) (n+1) ∧
      ∀ y ∈ U, a ⬝ᵥ y ∈ P.gridBox (k+1) (n+1) := by
  let I := P.gridBox (k+1) (n+1)
  have : Finite (P.R ⧸ I) := P.finite_quot (P.dFin_gridBox _ _)
  have ne : Ideal.Quotient.mk I (P.corner k n) ≠ 0 :=
    fun e => P.corner_out k n (eq_zero_iff_mem.mp e)
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr ne
  refine separates I ψ ?_ U cap x hx
  intro t ht
  obtain ⟨z,rfl⟩ := mk_surjective t
  apply eq_zero_iff_mem.mpr
  by_contra bad
  obtain ⟨r,hr⟩ := P.exists_corner_multiple k n z bad
  apply hψ
  rw [← Ideal.Quotient.eq.mpr hr, map_mul]
  exact ht _

private theorem corner_separates (k n : ℕ) [Fintype ι]
    (U : Submodule P.R (ι → P.R))
    (cap : ∀ x, (∀ i, x i ∈ P.gridBox k n) → x ∈ U) (x) (hx : x ∉ U) :
    ∃ a : ι → P.R, a ⬝ᵥ x ∉ P.gridBox k n ∧
      ∀ y ∈ U, a ⬝ᵥ y ∈ P.gridBox k n := by
  cases k with
  | zero =>
    rw [gridBox_zero_k] at cap
    exact (hx (cap _ fun _ => trivial)).elim
  | succ k =>
  cases n with
  | zero =>
    rw [gridBox_zero_n] at cap
    exact (hx (cap _ fun _ => trivial)).elim
  | succ n => exact P.corner_separates_succ k n U cap x hx

/-! ## Applications -/

public theorem exists_rows_sep {X : Type} [Finite X] (k n : ℕ)
    (U : Submodule P.R (X → P.R))
    (hU : P.rowKer (P.unitRows k) (fun _ : X => n) ≤ U) :
    ∃ (ι : Type) (_ : Finite ι) (r : ι → P.Row (X → P.R)),
      (∀ i, (r i).k = k) ∧ U = P.rowKer r (fun _ => n) := by
  let := Fintype.ofFinite X
  have cap (x) (hx : ∀ i, x i ∈ P.gridBox k n) : x ∈ U := hU (P.mem_rowKer.mpr hx)
  have := P.finite_quot ((P.dFin_rowKer _ _).mono le_rfl hU)
  let J := {z : (X → P.R) ⧸ U // z ≠ 0}
  choose v ev using fun i : J => U.mkQ_surjective i.val
  have nmem (i) : v i ∉ U := fun m => i.property
    ((ev i).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr m))
  choose a na ha using fun i => P.corner_separates k n U cap (v i) (nmem i)
  let r (i) : P.Row (X → P.R) :=
    ⟨k, { toFun := dotProduct (a i)
          map_add' := dotProduct_add (a i)
          map_smul' := fun c x => dotProduct_smul c (a i) x }⟩
  refine ⟨J,inferInstance,r,fun _ => rfl,le_antisymm ?_ ?_⟩
  · exact fun x hx => P.mem_rowKer.mpr fun i => ha i x hx
  · intro x hx
    by_contra bad
    let i : J := ⟨U.mkQ x, fun e => bad ((Submodule.Quotient.mk_eq_zero _).mp e)⟩
    have d : v i - x ∈ U := by
      suffices h : U.mkQ (v i - x) = 0 from (Submodule.Quotient.mk_eq_zero _).mp h
      rw [map_sub, sub_eq_zero]
      exact ev i
    apply na i
    rw [← sub_add_cancel (v i) x, dotProduct_add]
    exact (P.gridBox k n).add_mem (ha i _ d) (P.mem_rowKer.mp hx i)

private theorem extend_rows_succ (k n : ℕ) [Fintype ι]
    (f : ι → M →ₗ[P.R] P.R) (g : M →ₗ[P.R] P.R)
    (h : ∀ x, (∀ i, f i x ∈ P.gridBox (k+1) (n+1)) → g x ∈ P.gridBox (k+1) (n+1)) :
    ∃ a : ι → P.R, ∀ x, g x - (∑ i, a i * f i x) ∈ P.gridBox (k+1) (n+1) := by
  let I := P.gridBox (k+1) (n+1)
  let v : M →ₗ[P.R] (Option ι → P.R) :=
    LinearMap.pi (fun i => i.elim g f)
  let B := P.rowKer (P.unitRows (k+1)) (fun _ : Option ι => n+1)
  let V := LinearMap.range v ⊔ B
  let z : Option ι → P.R := Pi.single none (P.corner k n)
  -- Hypothesis excludes a nonzero vertical vector in the graph.
  have hz : z ∉ V := by
    intro hz
    obtain ⟨_,⟨x,rfl⟩,b,hb,e⟩ := Submodule.mem_sup.mp hz
    have cap (i) : b i ∈ I := P.mem_rowKer.mp hb i
    have gx : g x ∈ I := by
      apply h
      intro i
      have qi : f i x + b (some i) = 0 := Eq.trans (congrFun e (some i)) (by simp [z])
      rw [eq_neg_of_add_eq_zero_left qi]
      exact I.neg_mem (cap _)
    apply P.corner_out k n
    have q : g x + b none = P.corner k n := Eq.trans (congrFun e none) (by simp [z])
    rw [← q]
    exact I.add_mem gx (cap _)
  obtain ⟨a,ne,m⟩ := P.corner_separates_succ k n V
    (fun _ s => show _ ∈ LinearMap.range v ⊔ B from
      (show B ≤ _ from le_sup_right) (P.mem_rowKer.mpr s)) z hz
  -- Any separator here has unit last-output coefficient.
  unfold z at ne
  rw [dotProduct_single, mul_comm, corner_mul, not_not] at ne
  obtain ⟨b,eb⟩ := isUnit_iff_exists_inv'.mp ne
  refine ⟨fun i => -(b * a (some i)), fun x => ?_⟩
  have mv : a ⬝ᵥ v x ∈ I :=
    m _ ((show LinearMap.range v ≤ V from le_sup_left) ⟨x,rfl⟩)
  rw [dotProduct, Fintype.sum_option] at mv
  have e := I.mul_mem_left b mv
  rw [mul_add, ← mul_assoc, eb, one_mul, Finset.mul_sum] at e
  simp_rw [neg_mul,mul_assoc,Finset.sum_neg_distrib,sub_neg_eq_add]
  exact e

public theorem extend_rows_sep (k n : ℕ) [Fintype ι]
    (f : ι → M →ₗ[P.R] P.R) (g : M →ₗ[P.R] P.R)
    (h : ∀ x, (∀ i, f i x ∈ P.gridBox k n) → g x ∈ P.gridBox k n) :
    ∃ a : ι → P.R, ∀ x, g x - (∑ i, a i * f i x) ∈ P.gridBox k n := by
  cases k with
  | zero => rw [gridBox_zero_k]; exact ⟨0, fun _ => trivial⟩
  | succ k =>
  cases n with
  | zero => rw [gridBox_zero_n]; exact ⟨0, fun _ => trivial⟩
  | succ n => exact P.extend_rows_succ k n f g h

/-! ## Duration annihilation -/

private theorem cyclic_bound {n : ℕ} {I : Ideal P.R}
    (hi : DFin ⊤ I) (ne : P.u^n ∉ I) :
    (n+1 : ℝ) * P.μ ≤ P.dlen ⊤ I := by
  have residue : P.dlen ⊤ (IsLocalRing.maximalIdeal P.R) = P.μ := by
    have h : IsLocalRing.maximalIdeal P.R = P.gridBox 1 1 := by
      simp [P.maximal,gridBox]
    rw [h,(P.dLen_gridBox ..).2]
    simp
  induction n generalizing I with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul, ← residue]
    exact P.dlen_mono hi le_rfl (IsLocalRing.le_maximalIdeal
      (fun e => ne (by rw [e]; trivial)))
  | succ n ih =>
    let f := DistribSMul.toLinearMap P.R P.R P.u
    let B := Submodule.map f ⊤
    let J : Ideal P.R := Submodule.comap f I
    have hj : DFin ⊤ J := (DFin.comap_right f).mpr (hi.mono le_top le_rfl)
    have nj : P.u^n ∉ J := by
      change P.u * P.u^n ∉ I
      rwa [← pow_succ']
    have e : P.dlen ⊤ J = P.dlen ⊤ I - P.dlen ⊤ (B ⊔ I) :=
      (P.dlen_comap ..).trans (P.dlen_eq_sup B hi)
    have le : B ⊔ I ≤ IsLocalRing.maximalIdeal P.R := by
      refine sup_le ?_ (IsLocalRing.le_maximalIdeal (fun g => ne (by rw [g]; trivial)))
      rintro _ ⟨x,_,rfl⟩
      exact Ideal.mul_mem_right x _ P.u_prime.not_isUnit
    have le' : P.μ ≤ P.dlen ⊤ (B ⊔ I) :=
      residue.ge.trans (P.dlen_mono (hi.mono le_rfl le_sup_right) le_rfl le)
    rw [Nat.cast_succ]
    cash [ih hj nj]

public theorem charge_kill {U V : Submodule P.R M} (h : DFin U V) :
    ∃ n : ℕ, (n : ℝ) * P.μ ≤ P.dlen U V ∧ ∀ x ∈ U, P.u ^ n • x ∈ V := by
  let n := ⌊P.dlen U V / P.μ⌋₊
  refine ⟨n, (le_div_iff₀ P.μ_pos).mp
    (Nat.floor_le (div_nonneg (P.dlen_nonneg ..) P.μ_pos.le)), ?_⟩
  intro x hx
  let f := LinearMap.toSpanSingleton P.R M x
  have le : Submodule.map f ⊤ ≤ U := by
    rintro _ ⟨r,_,rfl⟩
    exact U.smul_mem r hx
  have fin : DFin ⊤ (V.comap f) := (DFin.comap_right f).mpr (h.mono le le_rfl)
  by_contra ne
  have a : ((n:ℝ)+1) * P.μ ≤ P.dlen U V := calc
    _ ≤ P.dlen ⊤ (V.comap f) := P.cyclic_bound fin ne
    _ ≤ _ := (P.dlen_comap ..).le.trans (P.dlen_mono h le le_rfl)
  exact a.not_gt ((div_lt_iff₀ P.μ_pos).mp (Nat.lt_floor_add_one _))

/-! ## Transfer to real depths -/

/-- An interpretation of linear forms with a depth filtration (e.g.,
evaluation on symbols followed by momentum projection). -/
public structure Sounding (M : Type) [AddCommGroup M] [Module P.R M] where
  deep : ℕ → ℝ → Submodule P.R (M →ₗ[P.R] P.R)
  zero (k y) : y ∈ deep k 0
  mono (k) {a b : ℝ} (h : a ≤ b) : deep k b ≤ deep k a
  closed {k d y} (h : ∀ c, c < d → y ∈ deep k c) : y ∈ deep k d
  drop_p (k l d y) : (p.val : P.R)^l • y ∈ deep (l+k) d ↔ y ∈ deep k d
  drop_u (k n : ℕ) (d y) : P.u^n • y ∈ deep k d ↔ y ∈ deep k (d - n * P.μ)
  box (k n) (y : M →ₗ[P.R] P.R) (h : ∀ x, y x ∈ P.gridBox k n) : y ∈ deep k (n * P.μ)

namespace Sounding

variable {P}
variable (S : P.Sounding M)

/-- Depth of n steps in rounding phase t means real depth (n-t)μ. -/
private def rung (t : ℝ) (k n : ℕ) :=
  S.deep k ((n - t) * P.μ)

private def pad (P : RingPrism p) (K N k n : ℕ) : P.R :=
  (p.val : P.R)^(K-k) * P.u^(N-n)

section
omit [BoxFacts]

private theorem pad_rung (t : ℝ) {K N k n} (hk : k ≤ K) (hn : n ≤ N) (y) :
    pad P K N k n • y ∈ S.rung t K N ↔ y ∈ S.rung t k n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold rung
  rw [pad, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, add_comm k a, mul_smul,
    S.drop_p, S.drop_u, Nat.cast_add]
  rw [show (n+b-t)*P.μ - b*P.μ = (n-t)*P.μ by ring]

private theorem pad_grid {K N k n} (hk : k ≤ K) (hn : n ≤ N) (x) :
    pad P K N k n • x ∈ P.gridBox K N ↔ x ∈ P.gridBox k n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pad, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, add_comm k a, add_comm n b,
    smul_eq_mul, mul_assoc, gridBox_drop_p, gridBox_drop_u]

private theorem rung_floor {t : ℝ} (ht : 0 ≤ t) (k) {d y} (h : y ∈ S.deep k d) :
    y ∈ S.rung t k (P.rnd t d) := by
  by_cases pos : 0 ≤ d/P.μ+t
  · have e : ((P.rnd t d : ℝ)-t) * P.μ ≤ d :=
      (le_div_iff₀ P.μ_pos).mp (sub_le_iff_le_add.mpr (Nat.floor_le pos))
    exact S.mono k e h
  · rw [rnd, Nat.floor_eq_zero.mpr ((not_le.mp pos).trans zero_lt_one), rung, Nat.cast_zero]
    exact S.mono k (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) P.μ_pos.le) (S.zero k y)

end

/-- Any consequence at the discrete level in a given phase
transfers to the depth interpretation. -/
private theorem bridge [Finite ι] {t : ℝ} (ht : 0 ≤ t)
    (r : ι → P.Row M) (d : ι → ℝ)
    (hr : ∀ i, (r i).y ∈ S.deep (r i).k (d i))
    (k n : ℕ) (y : M →ₗ[P.R] P.R)
    (h : ∀ x ∈ P.snapKer r d t, y x ∈ P.gridBox k n) :
    y ∈ S.rung t k n := by
  let := Fintype.ofFinite ι
  let m (i) := P.rnd t (d i)
  -- Inflate all rectangular outputs to common rectangle.
  let K := k ⊔ Finset.univ.sup (fun i => (r i).k)
  let N := n ⊔ Finset.univ.sup m
  have kK : k ≤ K := le_sup_left
  have nN : n ≤ N := le_sup_left
  have rK (i) : (r i).k ≤ K :=
    le_trans (Finset.le_sup (f := fun i => (r i).k) (Finset.mem_univ i)) le_sup_right
  have mN (i) : m i ≤ N :=
    le_trans (Finset.le_sup (f := m) (Finset.mem_univ i)) le_sup_right
  let f (i) := pad P K N (r i).k (m i) • (r i).y
  let g := pad P K N k n • y
  have hg (x) (hx : ∀ i, f i x ∈ P.gridBox K N) : g x ∈ P.gridBox K N :=
    (pad_grid kK nN _).mpr (h x (P.mem_snapKer.mpr fun i =>
      (pad_grid (rK i) (mN i) _).mp (hx i)))
  -- Represent modulo the rectangle; then transfer the representation.
  obtain ⟨a,ha⟩ := P.extend_rows_sep K N f g hg
  let z := ∑ i, a i • f i
  have hz : z ∈ S.rung t K N :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <|
      (S.pad_rung t (rK i) (mN i) _).mpr (S.rung_floor ht _ (hr i))
  have hg' : g - z ∈ S.deep K (N * P.μ) :=
    S.box K N _ (by simpa [z,smul_eq_mul])
  have eg : g - z ∈ S.rung t K N :=
    S.mono K (mul_le_mul_of_nonneg_right (sub_le_self _ ht) P.μ_pos.le) hg'
  exact (S.pad_rung t kK nN _).mp (show g ∈ S.rung t K N from
    (sub_add_cancel g z) ▸ (S.rung t K N).add_mem eg hz)

/-- Real row consequence. Suppose rows r are in force at their real
depths. Compare to a larger constraint list (snap kernel containment
in each phase), with colength gain Δ. Then every row of that list is
already in force at depth b − Δ, where b is its target depth. -/
public theorem consequence [Finite ι] [Finite ι']
    (r : ι → P.Row M) (d : ι → ℝ)
    (r' : ι' → P.Row M) (d' : ι' → ℝ)
    (h : ∀ t ∈ Ico (0:ℝ) 1, P.snapKer r' d' t ≤ P.snapKer r d t)
    (hr : ∀ i, (r i).y ∈ S.deep (r i).k (d i)) (j : ι') :
    (r' j).y ∈ S.deep (r' j).k (d' j - (P.col r' d' - P.col r d)) := by
  let k := (r' j).k
  let b := d' j
  let y := (r' j).y
  apply S.closed
  intro c hc
  by_contra bad
  have pos : 0 < c := lt_of_not_ge fun e => bad (S.mono k e (S.zero k _))
  -- The gain in each phase must cover the rounded gap from c to b.
  suffices phase : ∀ t ∈ Ico (0:ℝ) 1, P.rnd t b * P.μ - P.rnd t c * P.μ ≤
      P.dlen ⊤ (P.snapKer r' d' t) - P.dlen ⊤ (P.snapKer r d t) by
    have e : b⁺ - c⁺ ≤ P.col r' d' - P.col r d := by
      rw [← P.mean_steps b, ← P.mean_steps c, col, col,
        ← intervalIntegral.integral_sub (P.int_steps b) (P.int_steps c),
        ← intervalIntegral.integral_sub (P.int_snapKer ..) (P.int_snapKer ..)]
      exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((P.int_steps b).sub (P.int_steps c)) ((P.int_snapKer r' d').sub (P.int_snapKer r d))
        (fun t ht => phase t ⟨ht.1.le,ht.2⟩)
    rw [posPart_eq_self.mpr pos.le] at e
    exact (sub_le_iff_le_add'.mpr ((le_posPart b).trans (sub_le_iff_le_add.mp e))).not_gt hc
  intro t ht
  -- u^L kills the incremental quotient for L covered by phase gain.
  have fin := P.dFin_snapKer r' d' t
  rw [← P.dlen_add fin le_top (h t ht), add_sub_cancel_left]
  have rel := fin.mono (show P.snapKer r d t ≤ ⊤ from le_top) le_rfl
  obtain ⟨L,cost,kill⟩ := P.charge_kill rel
  let n := P.rnd t b
  -- Transfer this inclusion to the depth interpretation.
  have up : P.u ^ L • y ∈ S.rung t k n := by
    apply S.bridge ht.1 r d hr
    intro x hx
    rw [LinearMap.smul_apply, ← map_smul]
    exact P.mem_snapKer.mp (kill x hx) j
  have depth := (S.drop_u ..).mp up
  have gap : ((n:ℝ) - t) * P.μ - L * P.μ < c :=
    lt_of_not_ge fun g => bad (S.mono k g depth)
  have next := (div_lt_iff₀ P.μ_pos).mp
    (lt_sub_iff_add_lt.mpr (show c / P.μ + t < (P.rnd t c : ℝ)+1 from Nat.lt_floor_add_one _))
  have lt : (n : ℝ) < L + P.rnd t c + (1:ℝ) := by
    apply (mul_lt_mul_iff_left₀ P.μ_pos).mp
    cash
  have le : n ≤ L + P.rnd t c := Nat.le_of_lt_succ (by exact_mod_cast lt)
  have le' : (P.rnd t b : ℝ) ≤ L + P.rnd t c := by exact_mod_cast le
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr le') P.μ_pos.le).trans cost

end Sounding
end OAI.NumberTheory.BSD.C02.RingPrism
