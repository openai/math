module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Dwell.AngularFilterAndThreeRegimes

/-!
# Recovery from rank-one probes

The algebra part of the focusing argument (our variant of IV §CO.d).
First invert the tests in the ideal model (`recover`). Then turn
individual atom estimates into a measurement of the full conormal.
This gives separation (`AtomTests.separates`): absorb the deviation
from the ideal model, since it is bounded by a strict fraction of
the size of what we're trying to recover.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.MaterialKernel.Dwell

open Analysis.AsymptoticField
open scoped Matrix Matrix.Norms.Elementwise FastNormed FastCol Fast

variable {L : ℝ}

theorem bound_entry {E : Type*} [SeminormedAddCommGroup E]
    {A : Matrix (Fin 3) (Fin 3) E} (h : ‖A‖ ≤ L) (i k : Fin 3) : ‖A i k‖ ≤ L :=
  A.norm_entry_le_entrywise_sup_norm.trans h

theorem bound_val {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {f : ι → E} (h : ‖f‖ ≤ L) (i : ι) : ‖f i‖ ≤ L :=
  (norm_le_pi_norm f i).trans h

section

variable [Scale] {j : ℕ}

/-! ## One-sided inversion -/

/-- Frequency samples see all coefficients up to degree 5:
the monomials become distinguishable powers on the curve of frequencies. -/
theorem freq_controls (hj : j ≤ 5) (z : CScalar j)
    (h : ∀ i, ‖psym z (freq i)‖ ≤ L) (m : Multi j) : ‖z m‖ ≤ L := by
  let e (m : Multi j) : Fin 31 := ⟨m.count 0 + 6 * m.count 1, by
    have hc := m.sum_count
    rw [Fin.sum_univ_three] at hc
    omega⟩
  have ei : Function.Injective e := by
    intro m m' he
    have he' : m.count 0 + 6 * m.count 1 = m'.count 0 + 6 * m'.count 1 := congrArg Fin.val he
    have hc := m.sum_count
    have hc' := m'.sum_count
    rw [Fin.sum_univ_three] at hc hc'
    apply Multi.count_injective
    funext k
    have hh : m.count 1 = m'.count 1 := by omega
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 from by omega) with rfl | rfl | rfl <;> omega
  let u (i : Fin 31) : 𝓡 := i.val
  let V := Matrix.vandermonde u
  have hm (l : Multi j) (i : Fin 31) : l.mono (freq i) = V i (e l) := by
    rw [Multi.mono_eq_prod, Fin.prod_univ_three]
    change u i ^ l.count 0 * (u i ^ 6) ^ l.count 1 * 1 ^ l.count 2 = _
    rw [one_pow, mul_one, ← pow_mul, ← pow_add]
    exact (Matrix.vandermonde_apply u i (e l)).symm
  have hu : UnitNodes u := unitNodes_natCast.comp Fin.val_injective
  have hV : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (ne_zero_of_eq_one hu.norm_vandermonde_det))
  have key : ∑ i, V⁻¹ (e m) i * psym z (freq i) = z m := by
    simp only [psym, smul_eq_mul, hm, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Matrix.mul_apply]
    simp [Matrix.nonsing_inv_mul _ hV, Matrix.one_apply, ei.eq_iff]
  rw [← key]
  have hL : 0 ≤ L := (norm_nonneg _).trans (h 0)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hL fun i _ => ?_
  exact um_mul_left (hu.norm_vandermonde_inv_le _ _) (h i)

theorem bound_psym_freq (z : CScalar j) (hL : 0 ≤ L)
    (h : ∀ m, ‖z m‖ ≤ L) (i) : ‖psym z (freq i)‖ ≤ L := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hL fun m _ => ?_
  refine um_mul_left ?_ (h m)
  rw [Multi.mono_eq_prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (bound_val (norm_freq i) k)

/-- One transverse direction controls two entries of a row: multiply
its test by the last variable to get a homogeneous polynomial, then
use disjointness of monomial supports by canonical restriction. -/
theorem transverse_controls (hj : j ≤ 4) (p q : CScalar j) {k : Fin 3} (hk : k ≠ 2)
    (hc : ∀ m : Multi j, (2 : Fin 3) ∈ m → q m = 0)
    (h : ∀ i, ‖psym p (freq i) - freq i k * psym q (freq i)‖ ≤ L)
    (m : Multi j) :
    ‖p m‖ ≤ L ∧ ‖q m‖ ≤ L := by
  have hm := freq_controls (j := j + 1) (by omega) (pshift 2 p - pshift k q)
    (L := L) (fun i => by
      rw [psym_sub, psym_pshift, psym_pshift, show freq i 2 = 1 from rfl, one_smul]
      exact h i)
  constructor
  · have hz (l : Multi (j + 1)) (h2 : (2 : Fin 3) ∈ l) : pshift k q l = 0 := by
      by_cases hl : k ∈ l
      · obtain ⟨w, rfl⟩ := Sym.exists_cons_of_mem hl
        rw [pshift_cons]
        exact hc w ((Sym.mem_cons.mp h2).resolve_left (Ne.symm hk))
      · exact pshift_of_notMem hl _
    simpa only [Pi.sub_apply, pshift_cons, hz _ (Sym.mem_cons_self _ _), sub_zero] using
      hm (2 ::ₛ m)
  · by_cases h2 : (2 : Fin 3) ∈ m
    · rw [hc m h2, norm_zero]
      exact (norm_nonneg _).trans (h 0)
    · have ht : (2 : Fin 3) ∉ k ::ₛ m := by
        simpa [Sym.mem_cons, Ne.symm hk]
      simpa only [Pi.sub_apply, pshift_cons, pshift_of_notMem ht, zero_sub, norm_neg] using
        hm (k ::ₛ m)

/-- Reading a vector on one of the directions. -/
def readDir (z : AsymptoticVector3) (i : Fin 31) (s : Fin 3) := z ⬝ᵥ direction i s

theorem readDir_zero (z : AsymptoticVector3) (i) :
    readDir z i 0 = z 1 - freq i 1 * z 2 := by
  simp [readDir, dotProduct, Fin.sum_univ_three, direction, slope, sub_eq_add_neg,
    mul_comm (freq _ _) (z _)]

/-- Recover row evaluated on basic test vectors from side probes. -/
theorem readDir_sides (z : AsymptoticVector3) (i)
    (hp : ‖readDir z i 1‖ ≤ L)
    (hn : ‖readDir z i 2‖ ≤ L) :
    ‖z 0 - freq i 0 * z 2‖ ≤ L ∧ ‖z 1 - freq i 1 * z 2‖ ≤ L := by
  have h₀ : readDir z i 1 - readDir z i 2 = 2 * (z 0 - freq i 0 * z 2) := by
    simp [readDir, dotProduct, Fin.sum_univ_three, direction, slope]
    ring
  have h₁ : readDir z i 1 + readDir z i 2 = 2 * (z 1 - freq i 1 * z 2) := by
    simp [readDir, dotProduct, Fin.sum_univ_three, direction, slope]
    ring
  constructor
  · simpa only [h₀, norm_mul, norm_ofNat_col, one_mul] using um_sub hp hn
  · simpa only [h₁, norm_mul, norm_ofNat_col, one_mul] using um_add hp hn

theorem bound_row (hj : j ≤ 4) (z : Fin 3 → CScalar j)
    (hc : ∀ m : Multi j, (2 : Fin 3) ∈ m → z 2 m = 0)
    (h : ∀ i s, s ≠ 0 → ‖(fun k => psym (z k) (freq i)) ⬝ᵥ direction i s‖ ≤ L)
    (k) (m) : ‖z k m‖ ≤ L := by
  have hside (i) := readDir_sides (fun k => psym (z k) (freq i)) i
    (h i 1 (by decide)) (h i 2 (by decide))
  have h₀ := transverse_controls hj (z 0) (z 2) (k := 0) (by decide)
    hc (fun i => (hside i).1) m
  have h₁ := transverse_controls hj (z 1) (z 2) (k := 1) (by decide)
    hc (fun i => (hside i).2) m
  fin_cases k
  · exact h₀.1
  · exact h₁.1
  · exact h₀.2

/-- Operator test on a rank-one probe. -/
def probe (a : COp j) (i : Fin 31) (s : Fin 3) : AsymptoticVector3 :=
  psym a (freq i) *ᵥ direction i s

theorem probe_read (a : COp j) (i s r) :
    probe a i s r =
      readDir (fun k => psym (fun m => a m r k) (freq i)) i s := by
  have h : (psym a (freq i)) r = _ := funext (Op.psym_apply _ _ _)
  exact congrArg (fun z => readDir z i s) h

theorem bound_op (hj : j ≤ 4) (a : COp j) (ha : a.Canon)
    (hL : 0 ≤ L)
    (h : ∀ i s, s ≠ 0 → ∀ k, ‖probe a i s k‖ ≤ L) : ‖a‖ ≤ L := by
  refine (pi_norm_le_iff_of_nonneg hL).mpr fun m =>
    (Matrix.norm_le_iff hL).mpr fun r k =>
      bound_row hj (fun k m => a m r k) (fun m hm => ha m hm r) ?_ k m
  intro i s hs
  simpa only [probe_read, readDir] using h i s hs r

/-! ## Two-sided inversion -/

/-- When b has zero 00 entry, reading the first row at s=0 suffices
to recover that row's probe at all s. -/
theorem first_probe (hj : j ≤ 4) (b : COp j)
    (hb : b.Canon) (hzero : b.first = 0) (hL : 0 ≤ L)
    (h : ∀ i, ‖probe b i 0 0‖ ≤ L) (i s) : ‖probe b i s 0‖ ≤ L := by
  let z (k : Fin 3) : CScalar j := fun m => b m 0 k
  simp_rw [probe_read, readDir_zero] at h
  have hcoef (k : Fin 3) (m) : ‖z k m‖ ≤ L := by
    have hx := transverse_controls hj (z 1) (z 2) (k := 1) (by decide)
      (fun m hm => hb m hm 0) h m
    fin_cases k
    · change ‖b.first m‖ ≤ L
      rw [hzero, Pi.zero_apply, norm_zero]
      exact hL
    · exact hx.1
    · exact hx.2
  rw [probe_read, readDir, dotProduct]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hL fun k _ =>
    um_mul_right (bound_psym_freq (z k) hL (hcoef k) i) (bound_val (norm_direction _ _) _)

/-- Two-sided receiver/source response. -/
def pair (a b : COp j) (i : Fin 31) (s : Fin 3) : AsymptoticMatrix3 :=
  Matrix.vecMulVec (probe a i s) (direction i s) +
  Matrix.vecMulVec (direction i s) (probe b i s)

theorem bound_pair (hj : j ≤ 4) (a b : COp j)
    (ha : a.Canon) (hb : b.Canon) (hzero : b.first = 0) (hL : 0 ≤ L)
    (h : ∀ i s, ‖pair a b i s‖ ≤ L) : ‖a‖ ≤ L ∧ ‖b‖ ≤ L := by
  have ent (i s r k) :
      ‖probe a i s r * direction i s k + direction i s r * probe b i s k‖ ≤ L :=
    bound_entry (h i s) r k
  -- slope 0 kills a contribution at (1,0); thus first row of b is known.
  have hb₀ := first_probe hj b hb hzero hL (fun i => by
    simpa [direction, slope] using ent i 0 1 0)
  -- Now column zero tells us the probe on ± slopes.
  have ha' (i s) (hs : s ≠ 0) (r) : ‖probe a i s r‖ ≤ L := by
    have hd : ‖direction i s 0‖ = 1 := by
      rcases (show s = 1 ∨ s = 2 from by omega) with rfl | rfl <;> simp [direction, slope]
    have := um_sub (ent i s r 0) (um_mul_left (bound_val (norm_direction i s) r) (hb₀ i s))
    rwa [add_sub_cancel_right, norm_mul, hd, mul_one] at this
  refine ⟨bound_op hj a ha hL ha', bound_op hj b hb hL fun i s hs k => ?_⟩
  have := um_sub (ent i s 1 k) (um_mul_right (ha' i s hs 1) (bound_val (norm_direction i s) k))
  rwa [add_sub_cancel_left, show direction i s 1 = 1 from rfl, one_mul] at this

/-! ## Ideal responses -/

/-- First parity of the focus response: endpoint operators and heat. -/
def endpoint (S : Setup) (P : Case) (a b : COp j) (T : Heat j) : AsymptoticMatrix3 :=
  pair a b P.node P.side +
    ∑ i, ∑ k, S.g P.group i k • Matrix.vecMulVec (probe (T i k) P.node P.side) P.X

/-- Second parity: scalar and derivative coefficients. -/
def gaugeScalar (P : Case) (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1)) : 𝓡 :=
  P.X ⬝ᵥ (fun k => psym (c k) P.ξ) + P.h * (j + 1) * psym p P.ξ

def gauge (P : Case) (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1)) : AsymptoticMatrix3 :=
  gaugeScalar P p c • Matrix.vecMulVec P.X P.X

theorem probe_zero (i s) : probe (0 : COp j) i s = 0 := by
  simp [probe]

theorem bound_endpoint (S : Setup) (hj : j ≤ 4)
    (a b : COp j) (T : Heat j)
    (ha : a.Canon) (hb : b.Canon) (hT : T.Canon)
    (hzero : b.first = 0) (hL : 0 ≤ L)
    (h : ∀ P, ‖endpoint S P a b T‖ ≤ L) :
    ‖a‖ ≤ L ∧ ‖b‖ ≤ L ∧ ‖T‖ ≤ L := by
  -- For each entry of the response matrix, read off the operator
  -- response and the six heat responses using the heat groups.
  have he (i s r l) :
      ‖pair a b i s r l‖ ≤ L ∧
      ∀ m k, ‖probe (T m k) i s r * direction i s l‖ ≤ L := by
    let v : AsymptoticMatrix3 := Matrix.of fun m k => probe (T m k) i s r * direction i s l
    have hv (m k) (hkm : k < m) : v m k = 0 := by
      simp [v, (hT m k).2 hkm, probe_zero]
    obtain ⟨g, hg⟩ := S.span (pair a b i s r l) v hv
    have hn : ‖(pair a b i s r l, v)‖ ≤ L := by
      refine hg.trans ?_
      have hh := bound_entry (h ⟨i, s, false, g⟩) r l
      simp only [endpoint, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply] at hh
      exact hh
    rw [Prod.norm_def, max_le_iff] at hn
    exact ⟨hn.1, fun _ _ => bound_entry hn.2 _ _⟩
  obtain ⟨h₁, h₂⟩ := bound_pair hj a b ha hb hzero hL
    (fun i s => (Matrix.norm_le_iff hL).mpr fun r l => (he i s r l).1)
  refine ⟨h₁, h₂, (pi_norm_le_iff_of_nonneg hL).mpr fun m =>
    (pi_norm_le_iff_of_nonneg hL).mpr fun k =>
      bound_op hj _ (hT m k).1 hL (fun i s _ r => ?_)⟩
  simpa only [show direction i s 1 = 1 from rfl, mul_one] using (he i s r 1).2 m k

theorem bound_gauge (hj : j ≤ 3)
    (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1)) (hc : Irred c)
    (hL : 0 ≤ L) (h : ∀ P, ‖gauge P p c‖ ≤ L) : ‖p‖ ≤ L ∧ ‖c‖ ≤ L := by
  have hs (P) : ‖gaugeScalar P p c‖ ≤ L := by
    have he := bound_entry (h P) 1 1
    change ‖_ * (1 * 1 : 𝓡)‖ ≤ L at he
    rwa [mul_one, mul_one] at he
  have hx (i s) : ‖direction i s ⬝ᵥ (fun k => psym (c k) (freq i))‖ ≤ L := by
    have he := hs ⟨i, s, false, 0⟩
    simp only [gaugeScalar, Case.h, Bool.false_eq_true, ↓reduceIte,
      zero_mul, add_zero] at he
    exact he
  have hp (i) : ‖psym p (freq i)‖ ≤ L := by
    have he := hs ⟨i, 0, true, 0⟩
    simp only [gaugeScalar, Case.h, Case.X, Case.ξ, ↓reduceIte, one_mul] at he
    have hn : ‖(j + 1 : 𝓡)‖ = 1 := by
      rw [← Nat.cast_add_one]
      exact norm_natCast_col (by omega)
    have := um_sub he (hx i 0)
    rwa [add_sub_cancel_left, norm_mul, hn, one_mul] at this
  exact ⟨(pi_norm_le_iff_of_nonneg hL).mpr (freq_controls (by omega) p hp),
    (pi_norm_le_iff_of_nonneg hL).mpr fun k =>
      (pi_norm_le_iff_of_nonneg hL).mpr
        (bound_row (by omega) c hc (fun i s _ => by rw [dotProduct_comm]; exact hx i s) k)⟩

/-- Ideal (leading) response with scalar multipliers u,v. -/
def ideal (S : Setup) (P : Case) (u v : 𝓡)
    (a b : COp j) (T : Heat j) (p : CScalar (j + 1))
      (c : Fin 3 → CScalar (j + 1)) : AsymptoticMatrix3 :=
  u • endpoint S P a b T + v • gauge P p c

theorem demix (A B : AsymptoticMatrix3) (u v : Bool → 𝓡)
    (hu : ∀ t, ‖u t‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1)
    (hd : ‖u false * v true - u true * v false‖ = 1)
    (h : ∀ t, ‖u t • A + v t • B‖ ≤ L) :
    ‖A‖ ≤ L ∧ ‖B‖ ≤ L := by
  let d := u false * v true - u true * v false
  let z t := u t • A + v t • B
  have hd' (M : AsymptoticMatrix3) : ‖d • M‖ = ‖M‖ := by rw [norm_smul, show ‖d‖ = 1 from hd, one_mul]
  have ha : d • A = v true • z false - v false • z true := by unfold d z; module
  have hb : d • B = u false • z true - u true • z false := by unfold d z; module
  rw [← hd' A, ha, ← hd' B, hb]
  exact ⟨um_sub (um_smul_left (hv _) (h _)) (um_smul_left (hv _) (h _)),
    um_sub (um_smul_left (hu _) (h _)) (um_smul_left (hu _) (h _))⟩

/-- Recovery from ideal responses. -/
theorem recover (S : Setup) (hj : j ≤ 3)
    (u v : Bool → 𝓡) (hu : ∀ t, ‖u t‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1)
    (hd : ‖u false * v true - u true * v false‖ = 1)
    (a b : COp j) (T : Heat j) (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1))
    (ha : a.Canon) (hb : b.Canon) (hT : T.Canon) (hc : Irred c) (hzero : b.first = 0)
    (hL : 0 ≤ L) (h : ∀ P t, ‖ideal S P (u t) (v t) a b T p c‖ ≤ L) :
    ‖(a, b, T, p, c)‖ ≤ L := by
  have hr (P) := demix (endpoint S P a b T) (gauge P p c) u v hu hv hd (h P)
  obtain ⟨h₁, h₂, h₃⟩ := bound_endpoint S (by omega) a b T ha hb hT hzero hL (fun P => (hr P).1)
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨h₁, h₂, h₃, bound_gauge hj p c hc hL (fun P => (hr P).2)⟩

/-- Ideal response for order minus one. -/
def idealScalar (P : Case) (u : 𝓡) (c : AsymptoticVector3) : AsymptoticMatrix3 :=
  (P.X ⬝ᵥ c) • (u • Matrix.vecMulVec P.X P.X)

theorem recoverScalar {u : 𝓡} (hu : ‖u‖ = 1) (c : AsymptoticVector3)
    (hL : 0 ≤ L) (h : ∀ P, ‖idealScalar P u c‖ ≤ L) : ‖c‖ ≤ L := by
  have hpc (P : Case) : ‖c ⬝ᵥ P.X‖ ≤ L := by
    rw [dotProduct_comm]
    have he := bound_entry (h P) 1 1
    change ‖_ * (u * (1 * 1))‖ ≤ L at he
    rwa [mul_one, mul_one, norm_mul, hu, mul_one] at he
  let z : Fin 3 → CScalar 0 := fun k _ => c k
  have hz (i) : (fun k => psym (z k) (freq i)) = c := by
    funext k
    rw [psym, Finset.sum_eq_single_of_mem Sym.nil (Finset.mem_univ _)]
    · rw [Multi.mono_nil, one_smul]
    · intro m _ hm
      exact (hm m.eq_nil_of_card_zero).elim
  refine (pi_norm_le_iff_of_nonneg hL).mpr fun k => bound_row (by decide) z ?_ ?_ k Sym.nil
  · intro m hm
    rw [m.eq_nil_of_card_zero] at hm
    exact (Sym.notMem_nil _ hm).elim
  · intro i s _
    rw [hz]
    exact hpc ⟨i, s, false, 0⟩

end

/-! ## Assembly

From the response to individual atoms, read the ideal response
to the full conormal with `p,c` scaled by ε². `coords` and
`displacement` assemble its last two terms. For the latter we
get a contribution per spatial direction `i` of

    h * ξ i * psym (pdiff i p) ξ,

i.e. we see the radial derivative of a homogeneous polynomial
(which is `(j+1)` times the polynomial itself).
-/

variable [Scale]
variable {n : ℕ} {τ : Test n} {scale : 𝓡} {e : ℝ}

namespace Measures

variable {f g : AsymptoticVector3 → AsymptoticMatrix3} {A B : AsymptoticMatrix3}

theorem add (hf : Measures τ scale e f A) (hg : Measures τ scale e g B) :
    Measures τ scale e (fun Y => f Y + g Y) (A + B) := by
  have eqn : τ.apply (fun Y => f Y + g Y) = τ.apply f + τ.apply g := by
    simp [Test.apply, Moment.apply, Finset.sum_add_distrib]
  rw [Measures, eqn, smul_add, add_sub_add_comm]
  exact um_add hf hg

theorem sum {ι : Type*} [Fintype ι]
    {f : ι → AsymptoticVector3 → AsymptoticMatrix3} {A : ι → AsymptoticMatrix3}
    (he : 0 ≤ e) (h : ∀ i, Measures τ scale e (f i) (A i)) :
    Measures τ scale e (fun Y => ∑ i, f i Y) (∑ i, A i) := by
  have eqn : τ.apply (fun Y => ∑ i, f i Y) = ∑ i, τ.apply (f i) := by
    simp only [Test.apply, Moment.apply, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [Measures, eqn, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he fun i _ => h i

theorem transpose (hf : Measures τ scale e f A) :
    Measures τ scale e (fun Y => (f Y)ᵀ) Aᵀ := by
  have eqn : τ.apply (fun Y => (f Y)ᵀ) = (τ.apply f)ᵀ := by
    simp [Test.apply, Moment.apply, Matrix.transpose_sum]
  rw [Measures, eqn, ← Matrix.transpose_smul, ← Matrix.transpose_sub, Matrix.norm_transpose]
  exact hf

theorem mat (hf : Measures τ scale e f A) (hB : ‖B‖ ≤ L) :
    Measures τ scale (L * e) (fun Y => B * f Y) (B * A) := by
  have eqn : τ.apply (fun Y => B * f Y) = B * τ.apply f := by
    simp [Test.apply, Moment.apply, Finset.mul_sum]
  rw [Measures, eqn, ← Matrix.mul_smul, ← mul_sub]
  exact (norm_matMul_le ..).trans
    (mul_le_mul hB hf (norm_nonneg _) ((norm_nonneg _).trans hB))

theorem apply_smul (τ : Test n) (f : AsymptoticVector3 → AsymptoticMatrix3) (b : 𝓡) :
    τ.apply (fun Y => b • f Y) = b • τ.apply f := by
  exact τ.moment.apply_smul ..

theorem smul (hf : Measures τ scale e f A) {b : 𝓡} (hb : ‖b‖ ≤ L) :
    Measures τ scale (L * e) (fun Y => b • f Y) (b • A) := by
  rw [Measures, apply_smul, smul_comm, ← smul_sub]
  exact norm_smul_le_of_le hb hf

theorem rescale {b : 𝓡} (hf : Measures τ (scale * b) e f A) :
    Measures τ scale e (fun Y => b • f Y) A := by
  rw [Measures, apply_smul, ← mul_smul]
  exact hf

theorem absorb (hf : Measures τ scale e f A)
    (hs : ‖scale‖ ≤ 1) (h : ‖τ.apply f‖ ≤ L) : ‖A‖ ≤ max L e := by
  exact um_transfer ((um_smul_left hs h).trans (le_max_left ..)) (um_symm hf) (le_max_right ..)

end Measures

namespace MeasuresAtoms

variable {S : Setup} {P : Case} {m : Motion} {x : AsymptoticVector3} {v : ℕ → 𝓡}
variable (h : MeasuresAtoms S P m x τ v) {j : ℕ}

include h

theorem operator (F : Flavor) (hj : F.order j ≤ 4) (a : COp j) (ha : ‖a‖ ≤ L) :
    Measures τ (S.amp (F.order j)) (L * ‖S.η‖)
      (fun Y => ∑ l, a l * F.atom m x l Y)
      (v (F.order j) • F.factor S P • Matrix.vecMulVec (probe a P.node P.side) P.X) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans ha
  change Measures _ _ _ _ (_ • _ • Matrix.vecMulVec (psym a P.ξ *ᵥ P.X) _)
  rw [← Matrix.mul_vecMulVec, psym, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
  refine Measures.sum (by positivity) fun l => ?_
  rw [Matrix.smul_mul, ← mul_smul, mul_comm (v _), smul_comm, ← Matrix.mul_smul,
    ← Matrix.mul_smul]
  exact (h F hj l).mat (bound_val ha l)

theorem receiver (hj : j ≤ 4) (a : COp j) (ha : ‖a‖ ≤ L) :
    Measures τ (S.amp j) (L * ‖S.η‖)
      (a.actMat (m.principal x))
      (v j • Matrix.vecMulVec (probe a P.node P.side) P.X) := by
  have hr := h.operator .plain hj a ha
  rw [Flavor.factor, one_smul] at hr
  exact hr

theorem ab (hj : j ≤ 4) (a b : COp j) (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) :
    Measures τ (S.amp j) (L * ‖S.η‖)
      (fun Y => a.actMat (m.principal x) Y + (b.actMat (m.principal x) Y)ᵀ)
      (v j • pair a b P.node P.side) := by
  have hr := (h.receiver hj a ha).add (h.receiver hj b hb).transpose
  rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec, ← smul_add] at hr
  exact hr

theorem ends (hj : j ≤ 4) (a b : COp j) (T : Heat j)
    (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (hT : ‖T‖ ≤ L) :
    Measures τ (S.amp j) (L * ‖S.η‖)
      (fun Y => a.actMat (m.principal x) Y + (b.actMat (m.principal x) Y)ᵀ +
        ∑ i, ∑ k, (T i k).actMat (m.heated x i k) Y)
      (v j • endpoint S P a b T) := by
  have he : 0 ≤ L * ‖S.η‖ := mul_nonneg ((norm_nonneg _).trans ha) (norm_nonneg _)
  rw [endpoint, smul_add]
  refine (h.ab hj a b ha hb).add ?_
  simp only [Finset.smul_sum]
  exact Measures.sum he fun i => Measures.sum he fun k =>
    h.operator (.heat i k) hj _ (bound_val (bound_val hT i) k)

theorem scalar (F : Flavor) (hj : F.order j ≤ 4) (p : CScalar j) (hp : ‖p‖ ≤ L) :
    Measures τ (S.amp (F.order j)) (L * ‖S.η‖)
      (fun Y => ∑ l, p l • F.atom m x l Y)
      (v (F.order j) • (F.factor S P * psym p P.ξ) • P.XX) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hp
  rw [psym, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  refine Measures.sum (by positivity) fun l => ?_
  have eqn : v (F.order j) * (F.factor S P * (l.mono P.ξ * p l)) =
      p l * (l.mono P.ξ * (F.factor S P * v (F.order j))) := by ring
  rw [smul_eq_mul, ← mul_smul, eqn, mul_smul, mul_smul (l.mono _)]
  exact (h F hj l).smul (bound_val hp l)

theorem coords_raw (hj : j ≤ 4) (i : Fin 3)
    (q : CScalar j) (hq : ‖q‖ ≤ L) :
    Measures τ (S.amp j) (L * ‖S.η‖)
      (fun Y => Y i • q.act (m.principal x) Y)
      (v j • (P.X i * psym q P.ξ) • P.XX) := by
  have e (Y : AsymptoticVector3) : Y i • q.act (m.principal x) Y =
      ∑ l, q l • Flavor.atom (.coord i) m x l Y := by
    rw [Scalar.act, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_comm _ (q l) _
  simp only [e]
  exact h.scalar (.coord i) hj q hq

omit h in
theorem scale_act {j} (r : 𝓡) (q : CScalar j) (f : AsymptoticVector3 → AsymptoticMatrix3) (Y) :
    Scalar.act (r • q) f Y = r • q.act f Y := by
  simp [Scalar.act, Finset.smul_sum, mul_smul]

theorem coords (hj : j ≤ 3) (c : Fin 3 → CScalar (j + 1)) (hc : ‖c‖ ≤ L) :
    Measures τ (S.amp j) (L * ‖S.η‖)
      (fun Y => ∑ i, Y i • Scalar.act (S.ε ^ 2 • c i) (m.principal x) Y)
      (v (j + 1) • (P.X ⬝ᵥ fun i => psym (c i) P.ξ) • P.XX) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hc
  rw [dotProduct, Finset.sum_smul, Finset.smul_sum]
  refine Measures.sum (by positivity) fun i => ?_
  simp only [scale_act, ← smul_comm (S.ε ^ 2)]
  exact ((S.amp_succ j ▸ h.coords_raw (by omega) i _ (bound_val hc i)) : Measures τ _ _ _ _).rescale

section

omit h

theorem scale_pdiff (r : 𝓡) (p : CScalar (j + 1)) (i) :
    pdiff i (r • p) = r • pdiff i p := by
  funext l
  exact smul_comm (l.count i + 1) r _

theorem bound_pdiff {p : CScalar (j + 1)} (hp : ‖p‖ ≤ L) (i) :
    ‖pdiff i p‖ ≤ L := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hp)).mpr fun l => ?_
  rw [pdiff, nsmul_eq_mul]
  exact um_mul_left (unitNodes_natCast.norm_le _) (bound_val hp _)

theorem euler (p : CScalar (j + 1)) (ξ : AsymptoticVector3) :
    (j + 1 : 𝓡) * psym p ξ = ∑ i, ξ i * psym (pdiff i p) ξ := by
  calc
    _ = psym ((j + 1 : ℕ) • p) ξ := by
      rw [← Nat.cast_add_one, ← smul_eq_mul, ← psym_smul, Nat.cast_smul_eq_nsmul]
    _ = ∑ i, psym (pshift i (pdiff i p)) ξ := by
      rw [← sum_pshift_pdiff]
      simp only [psym, Finset.sum_apply, Finset.smul_sum]
      exact Finset.sum_comm
    _ = _ := by simp [psym_pshift]

end

theorem displacement (hj : j ≤ 3) (p : CScalar (j + 1)) (hp : ‖p‖ ≤ L) :
    Measures τ (S.amp j) (L * ‖S.η‖)
      (fun Y => ∑ i, Scalar.act (pdiff i (S.ε ^ 2 • p))
        (fun Z => dirDerivWithin Set.univ (asymptoticUnitVec i) (fun z => m.principal z Z) x) Y)
      (v (j + 1) • (P.h * (j + 1) * psym p P.ξ) • P.XX) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hp
  rw [mul_assoc, euler, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  refine Measures.sum (by positivity) fun i => ?_
  rw [scale_pdiff, funext (scale_act _ _ _)]
  rw [← mul_assoc]
  apply Measures.rescale
  rw [← S.amp_succ]
  exact h.scalar (.base i) (show j + 1 ≤ 4 by omega) _ (bound_pdiff hp i)

theorem conormal (hj : j ≤ 3)
    (a b : COp j) (T : Heat j) (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1))
    (hn : ‖(a, b, T, p, c)‖ ≤ L) :
    Measures τ (S.amp j) (L * ‖S.η‖)
      (m.conormal x a b T (S.ε ^ 2 • p) (S.ε ^ 2 • c))
      (ideal S P (v j) (v (j + 1)) a b T p c) := by
  simp only [Prod.norm_def, max_le_iff] at hn
  obtain ⟨ha, hb, hT, hp, hc⟩ := hn
  rw [ideal, gauge, gaugeScalar, add_smul, smul_add, ← add_assoc]
  exact (((h.ends (by omega) a b T ha hb hT).add (h.coords hj c hc)).add
    (h.displacement hj p hp) :)

theorem minus_one (c : AsymptoticVector3) :
    Measures τ (S.amp 0) (‖c‖ * ‖S.η‖)
      (fun Y => (Y ⬝ᵥ c) • m.principal x Y) (idealScalar P (v 0) c) := by
  simp only [idealScalar, dotProduct, Finset.sum_smul]
  refine Measures.sum (by positivity) fun i => ?_
  have hr := h (.coord i) (show 0 ≤ 4 by decide) Sym.nil
  rw [Multi.mono_nil, one_smul] at hr
  have eqn (Y : AsymptoticVector3) : (Y i * c i) • m.principal x Y =
      c i • Flavor.atom (.coord i) m x Sym.nil Y := by
    rw [Flavor.atom, md_nil, mul_comm, mul_smul]
  simp only [eqn]
  rw [mul_comm (P.X i), ← mul_smul, mul_assoc, mul_smul]
  exact hr.smul (norm_le_pi_norm c i)

end MeasuresAtoms

/-! ## Exact recovery -/

namespace IsPair

variable {v : Bool → ℕ → 𝓡} {m : Motion} {x : AsymptoticVector3} {S : Setup}
variable (hv : IsPair v) {Tst : Case → Bool → Test n}
variable (ht : ∀ P t, MeasuresAtoms S P m x (Tst P t) (v t))
variable {j : ℕ}

theorem absorb (S : Setup) {X : ℝ} (hL : 0 ≤ L)
    (h : X ≤ max L (X * ‖S.η‖)) : X ≤ L := by
  by_contra! hn
  exact (max_lt hn (mul_lt_of_lt_one_right (hL.trans_lt hn) S.small)).not_ge h

include hv ht

theorem minus_one (c : AsymptoticVector3) :
    ∃ P, ‖c‖ ≤ ‖(Tst P false).apply (fun Y => (Y ⬝ᵥ c) • m.principal x Y)‖ := by
  obtain ⟨P₀, hP₀⟩ := Finite.exists_max
    (fun P => ‖(Tst P false).apply (fun Y => (Y ⬝ᵥ c) • m.principal x Y)‖)
  exact ⟨P₀, absorb S (norm_nonneg _) (recoverScalar (hv.unit false 0 (by decide)) c
    (le_max_of_le_left (norm_nonneg _))
    (fun P => ((ht P false).minus_one c).absorb (S.amp_le _) (hP₀ P)))⟩

theorem scaled (hj : j ≤ 3) (a b : COp j) (T : Heat j)
    (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1))
    (ha : a.Canon) (hb : b.Canon) (hT : T.Canon) (hc : Irred c) (hzero : b.first = 0)
    (hL : 0 ≤ L)
    (h : ∀ P t, ‖(Tst P t).apply (m.conormal x a b T (S.ε ^ 2 • p) (S.ε ^ 2 • c))‖ ≤ L) :
    ‖(a, b, T, p, c)‖ ≤ L := by
  apply absorb S hL
  refine recover S hj (fun t => v t j) (fun t => v t (j + 1))
    (fun t => (hv.unit t j (by omega)).le) (fun t => (hv.unit t (j + 1) (by omega)).le)
    (hv.det j hj) a b T p c ha hb hT hc hzero (le_max_of_le_left hL) (fun P t => ?_)
  exact ((ht P t).conormal hj a b T p c le_rfl).absorb (S.amp_le j) (h P t)

theorem invert (hj : j ≤ 3) (a b : COp j) (T : Heat j)
    (p : CScalar (j + 1)) (c : Fin 3 → CScalar (j + 1))
    (ha : a.Canon) (hb : b.Canon) (hT : T.Canon) (hc : Irred c) (hzero : b.first = 0)
    (hL : 0 ≤ L) (h : ∀ P t, ‖(Tst P t).apply (m.conormal x a b T p c)‖ ≤ L) :
    ‖(a, b, T, p, c)‖ ≤ L := by
  have he := pow_ne_zero 2 S.ε_ne
  have hir : Irred ((S.ε ^ 2)⁻¹ • c) := by
    intro l hl
    simp only [Pi.smul_apply, hc l hl, smul_zero]
  have hr := hv.scaled ht hj a b T ((S.ε ^ 2)⁻¹ • p) _ ha hb hT hir hzero hL (fun P t => by
    rw [smul_inv_smul₀ he, smul_inv_smul₀ he]
    exact h P t)
  refine le_trans ?_ hr
  simp only [Prod.norm_def, norm_smul, norm_inv]
  have hone : 1 ≤ ‖S.ε ^ 2‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr he)).mpr S.sq_le
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (max_le_max
    (le_mul_of_one_le_left (norm_nonneg _) hone) (le_mul_of_one_le_left (norm_nonneg _) hone))))

end IsPair

public theorem AtomTests.separates {A : Aperture} {m : Motion} {S : Setup}
    (h : AtomTests S A m) : Separates A m := by
  classical
  obtain ⟨v, hv, h⟩ := h
  choose τ ht using h
  constructor
  · intro j hj n
    let f (w : Case × Bool) := τ n w.1 w.2
    let s := (Set.finite_range f).toFinset
    refine ⟨s, ?_⟩
    intro x hx a b T p c ha hb hT hc hz
    obtain ⟨w, hw⟩ := Finite.exists_max (fun w => ‖(f w).apply (m.conormal x a b T p c)‖)
    have hmem : f w ∈ s := Set.Finite.mem_toFinset _ |>.mpr ⟨w, rfl⟩
    exact ⟨f w, hmem,
      hv.invert (fun P t => ht n P t x hx) hj a b T p c ha hb hT hc hz
        (norm_nonneg _) (fun P t => hw (P, t))⟩
  · intro n x hx c
    obtain ⟨P, hP⟩ := hv.minus_one (fun P t => ht n P t x hx) c
    exact ⟨τ n P false, hP⟩

end StableCascade.MaterialKernel.Dwell

end

end OAI.MathematicalPhysics.NavierStokes
