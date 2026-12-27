module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Hensel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# The ground valuation ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common

/-- Integers and residue field of Cp. -/
abbrev ballCp (q : Nat.Primes) := LocalInt (Cp q)
abbrev kq (q : Nat.Primes) := Res (Cp q)

variable {q : Nat.Primes}

lemma norm_gq (σ : Gq q) (x : Cp q) : ‖σ • x‖ = ‖x‖ := by
  simpa using dist_smul σ x 0

@[no_expose]
private def resAction (σ : Gq q) : kq q →+* kq q :=
  Res.map (MulSemiringAction.toRingHom _ _ σ) (norm_gq σ)

private lemma redAct (σ : Gq q) (x : Cp q) : resAction σ (red x) = red (σ • x) :=
  Res.map_red (MulSemiringAction.toRingHom _ _ σ) _ _

@[no_expose]
instance : MulSemiringAction (Gq q) (kq q) where
  smul σ := resAction σ
  one_smul x := by
    obtain ⟨y,hy⟩ := red_lift x
    change resAction 1 x = x
    rw [← hy.eq, redAct, one_smul]
  mul_smul σ τ x := by
    obtain ⟨y,hy⟩ := red_lift x
    change resAction (σ*τ) x = resAction σ (resAction τ x)
    rw [← hy.eq, redAct, redAct, redAct, mul_smul]
  smul_zero σ := map_zero (resAction σ)
  smul_one σ := map_one (resAction σ)
  smul_mul σ := map_mul (resAction σ)
  smul_add σ := map_add (resAction σ)

lemma Red.gq {x : Cp q} {a} (h : Red x a) (σ : Gq q) :
    Red (σ • x) (σ • a) :=
  h.map (MulSemiringAction.toRingHom _ _ σ) (norm_gq σ)

lemma red_gq (σ : Gq q) (x : Cp q) : red (σ • x) = σ • red x := (redAct σ x).symm

lemma kq.lift_ac (a : kq q) :
    ∃ x : PadicAlgCl q, ‖x‖ ≤ 1 ∧ Red (algebraMap _ (Cp q) x) a := by
  obtain ⟨y,hy⟩ := red_lift a
  obtain ⟨x,hx⟩ := (Hodge.Cp.denseRange q).exists_dist_lt y one_pos
  rw [dist_eq_norm] at hx
  exact ⟨x, (norm_algebraMap' (Cp q) x).symm.trans_le (hy.congr hx).le, hy.congr hx⟩

instance : CharP (kq q) q := by
  have := charP_localRes (Cp q) q
  exact CharP.of_ringHom_of_ne_zero ((resEquiv _).toRingHom) q q.2.ne_zero

lemma kq.smul_Iq {σ : Gq q} (h : σ ∈ Iq q) (a : kq q) : σ • a = a := by
  obtain ⟨x, hl, hx⟩ := kq.lift_ac a
  refine ((hx.gq σ).close hx).mp ?_
  rw [Hodge.Cp.smul_algebraMap, ← map_sub, norm_algebraMap']
  exact h x hl

lemma kq.smul_Fq (a : kq q) : Fq q • a = a ^ q.val := by
  obtain ⟨x, hl, hx⟩ := kq.lift_ac a
  refine ((hx.gq (Fq q)).close (hx.pow q.val)).mp ?_
  rw [Hodge.Cp.smul_algebraMap, ← map_pow, ← map_sub, norm_algebraMap']
  have h := localFrob_spec ℚ_[q] x hl
  rw [card_localRes_padic] at h
  exact h

open Filter in
lemma kq.open_stabilizer (a : kq q) : IsOpen (MulAction.stabilizer (Gq q) a : Set (Gq q)) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  obtain ⟨x, _, hx⟩ := kq.lift_ac a
  filter_upwards [gal_eventually_one (K := ℚ_[q]) x] with σ hσ
  exact (hx.gq σ).unique hx (by rw [Hodge.Cp.smul_algebraMap, hσ])

lemma kq.periodic (a : kq q) : ∃ n : ℕ, 0 < n ∧ a ^ (q.val ^ n) = a := by
  let H := MulAction.stabilizer (Gq q) a
  have : DiscreteTopology (Gq q ⧸ H) := QuotientGroup.discreteTopology_iff.mpr a.open_stabilizer
  have : Finite (Gq q ⧸ H) := finite_of_compact_of_discrete
  obtain ⟨n, hn, -, hm⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (Fq q)
  refine ⟨n, hn, Eq.trans ?_ (show Fq q ^ n • a = a from hm)⟩
  clear hm hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, pow_succ' (Fq q), mul_smul, kq.smul_Fq]

variable (q)

/-- Norm of q in Cp. -/
lemma norm_char : ‖(q.val : Cp q)‖ = (q.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[q] (Cp q)), norm_algebraMap']
  exact Padic.norm_p

lemma norm_char_lt : ‖(q.val : Cp q)‖ < 1 := by
  rw [norm_char]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)

/-- If q doesn't divide m, it's a unit. -/
lemma norm_char_unit {m : ℕ} (h : ¬ q.val ∣ m) : ‖(m : Cp q)‖ = 1 :=
  (Red.natCast _).norm (mt (CharP.cast_eq_zero_iff _ q.val _).mp h)

section Extension
variable (F : Type*) [NormedField F] [NormedAlgebra (Cp q) F]

include q in
lemma field_charZero : CharZero F :=
  ⟨fun m n h => Nat.cast_injective (R := Cp q) ((algebraMap (Cp q) F).injective
    (by rw [map_natCast, map_natCast]; exact h))⟩

lemma norm_char_field : ‖(q.val : F)‖ = (q.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (Cp q) F), norm_algebraMap', norm_char]

variable [IsUltrametricDist F]

lemma Res.charP : CharP (Res F) q :=
  CharP.of_ringHom_of_ne_zero (algebraMap (kq q) (Res F)) q q.2.ne_zero

end Extension

variable {q}

/-- Teichmüller shape. -/
def IsTeich (x : Cp q) : Prop :=
  x = 0 ∨ ∃ m : ℕ, (m : kq q) ≠ 0 ∧ x ^ m = 1

lemma exists_teich (a : kq q) : ∃ x, Red x a ∧ IsTeich x := by
  by_cases ha : a = 0
  · exact ⟨0, ha ▸ Red.zero, .inl rfl⟩
  obtain ⟨n, hn, e⟩ := a.periodic
  have hn' : 1 < q.val ^ n := one_lt_pow₀ q.2.one_lt hn.ne'
  let m := q.val ^ n - 1
  have hm : (m : kq q) ≠ 0 := by
    rw [Nat.cast_sub hn'.le, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn.ne',
      Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have ep : a ^ m = 1 := by
    apply mul_right_cancel₀ ha
    rw [← pow_succ, Nat.sub_add_cancel hn'.le, e, one_mul]
  obtain ⟨x,hx,hx'⟩ := (show Red (1 : Cp q) (a ^ m) from ep ▸ Red.one).root hm ha
  exact ⟨x, hx, .inr ⟨m, hm, hx'⟩⟩

variable {x y : Cp q}

lemma IsTeich.mul (hx : IsTeich x) (hy : IsTeich y) : IsTeich (x * y) := by
  rcases hx with rfl | ⟨m, hm, hx⟩
  · exact .inl (zero_mul _)
  rcases hy with rfl | ⟨n, hn, hy⟩
  · exact .inl (mul_zero _)
  refine .inr ⟨m*n, by rw [Nat.cast_mul]; exact mul_ne_zero hm hn, ?_⟩
  rw [mul_pow, pow_mul, hx, one_pow, pow_mul', hy, one_pow, one_mul]

lemma IsTeich.eq_zero (hx : IsTeich x) (h : Red x 0) : x = 0 := by
  rcases hx with h | ⟨m, hm, hx⟩
  · exact h
  exact (zero_ne_one' (kq q) ((zero_pow (show m ≠ 0 by rintro rfl; simp at hm)).symm.trans
    ((h.pow m).unique Red.one hx))).elim

lemma IsTeich.unique (hx : IsTeich x) (hy : IsTeich y) {a} (h : Red x a) (g : Red y a) : x = y := by
  by_cases ha : a = 0
  · exact (hx.eq_zero (ha ▸ h)).trans (hy.eq_zero (ha ▸ g)).symm
  obtain ⟨m,hm,hx'⟩ := Or.resolve_left hx (h.ne ha)
  obtain ⟨n,hn,hy'⟩ := Or.resolve_left hy (g.ne ha)
  apply h.root_unique (m := m*n) g ha (by rw [Nat.cast_mul]; exact mul_ne_zero hm hn)
  rw [pow_mul, hx', one_pow, pow_mul', hy', one_pow]

lemma IsTeich.gq (hx : IsTeich x) (σ : Gq q) : IsTeich (σ • x) := by
  rcases hx with rfl | ⟨m, hm, hx⟩
  · exact .inl (smul_zero _)
  exact .inr ⟨m,hm,by rw [← smul_pow', hx, smul_one]⟩

/-- The Teichmüller section as a multiplicative map. -/
@[no_expose]
def teich : kq q →*₀ Cp q where
  toFun a := (exists_teich a).choose
  map_zero' := (exists_teich _).choose_spec.2.eq_zero (exists_teich _).choose_spec.1
  map_one' := (exists_teich _).choose_spec.2.unique
    (.inr ⟨1, by simp, one_pow _⟩) (exists_teich _).choose_spec.1 Red.one
  map_mul' a b := (exists_teich _).choose_spec.2.unique
    ((exists_teich _).choose_spec.2.mul (exists_teich _).choose_spec.2)
    (exists_teich _).choose_spec.1
    ((exists_teich _).choose_spec.1.mul (exists_teich _).choose_spec.1)

lemma teich_red (a : kq q) : Red (teich a) a := (exists_teich _).choose_spec.1
lemma teich_good (a : kq q) : IsTeich (teich a) := (exists_teich _).choose_spec.2

lemma teich_gq (σ : Gq q) (a : kq q) : teich (σ • a) = σ • teich a :=
  (teich_good _).unique ((teich_good a).gq σ) (teich_red _) ((teich_red a).gq σ)

lemma teich_periodic (a : kq q) : ∃ n : ℕ, 0 < n ∧ teich a ^ (q.val ^ n) = teich a := by
  obtain ⟨n,hn,e⟩ := a.periodic
  exact ⟨n,hn,by rw [← map_pow, e]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
