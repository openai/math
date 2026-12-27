module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.CRT
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Rational intersection and strong approximation

Integral special linear group as the intersection of rational
positive GL₂ and maximal compact. Levels correspond to congruence
subgroups. Strong approximation for SL₂ via unipotents.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped MatrixGroups
open CongruenceSubgroup

namespace BSD.Modular.Auto

variable {q : Nat.Primes}

lemma int_of_integral (x : ℚ) (h : ∀ q : Nat.Primes, ‖(x : ℚ_[q])‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = x := by
  have hd : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hd
    obtain ⟨q, rfl⟩ : ∃ q : Nat.Primes, (q : ℕ) = p := ⟨⟨p, hp⟩, rfl⟩
    have hu := PadicInt.isUnit_den x (h q)
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff] at hu
    exact (q.property.coprime_iff_not_dvd.mp hu) hd
  exact ⟨x.num, by simpa [hd] using x.num_div_den⟩

lemma one_of_unit {x : ℚ} (hx : 0 < x)
    (h : ∀ q : Nat.Primes, ‖(x : ℚ_[q])‖ = 1) : x = 1 := by
  obtain ⟨z, hz⟩ := int_of_integral x (fun q => (h q).le)
  obtain ⟨w, hw⟩ := int_of_integral x⁻¹ (fun q => by simp [h])
  have hu : IsUnit z := isUnit_iff_exists_inv.mpr ⟨w, by
    apply Int.cast_injective (α := ℚ)
    simp [hz, hw, hx.ne']⟩
  rw [← hz] at hx ⊢
  rcases Int.isUnit_iff.mp hu with rfl | rfl
  · simp
  · norm_num at hx

/-- Two positive rationals agreeing in norm at every prime agree. -/
lemma eq_of_norm_eq {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ q : Nat.Primes, ‖(x : ℚ_[q])‖ = ‖(y : ℚ_[q])‖) : x = y :=
  (div_eq_one_iff_eq hy.ne').mp (one_of_unit (div_pos hx hy)
    (fun q => by rw [Rat.cast_div, norm_div, h, div_self
      (norm_ne_zero_iff.mpr (by exact_mod_cast hy.ne'))]))

/-! ## More localization lemmas -/

lemma ratAt_injective : Function.Injective (ratAt q) :=
  (GL2.map_injective (Rat.castHom ℚ_[q]).injective).comp GQ.toGL_injective

@[simp] lemma det_ratAt (r : GQ) :
    ((ratAt q r).det : ℚ_[q]) = r.det := by
  simp [GL2.det_eq, GQ.det_eq]

@[simp] lemma ratAt_upper (x : ℚ) :
    ratAt q (GQ.upper x) = GL2.upper (x : ℚ_[q]) :=
  GL2.map_upper (Rat.castHom ℚ_[q]) x

@[simp] lemma ratAt_lower (x : ℚ) :
    ratAt q (GQ.lower x) = GL2.lower (x : ℚ_[q]) :=
  GL2.map_lower (Rat.castHom ℚ_[q]) x

def ratAtUnit (q : Nat.Primes) : ℚˣ →* ℚ_[q]ˣ :=
  Units.map (Rat.castHom ℚ_[q]).toMonoidHom

@[simp] lemma coe_ratAtUnit (a : ℚˣ) :
    (ratAtUnit q a : ℚ_[q]) = (a : ℚ) := rfl

@[simp] lemma ratAt_scalar (a : ℚˣ) :
    ratAt q (GQ.scalar a) = GL2.scalar (ratAtUnit q a) :=
  GL2.map_scalar (Rat.castHom ℚ_[q]) a

lemma rat_scalar_mem_center (a : ℚˣ) :
    ratG (GQ.scalar a) ∈ Subgroup.center G := by
  rw [G.mem_center]
  intro q
  rw [ratG_apply, ratAt_scalar, GL2.center_eq_range_scalar]
  exact ⟨_, rfl⟩

lemma ratAt_diag (a d : ℚˣ) (h : 0 < (a : ℚ)*(d : ℚ)) :
    ratAt q (GQ.diag a d h) = GL2.diag (ratAtUnit q a) (ratAtUnit q d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ## Integral group -/

namespace Khat

def int : SL(2, ℤ) →* Khat :=
  MonoidHom.pi fun q => (GL2.map (Int.castRingHom ℤ_[q])).comp GL2.sl

@[simp] lemma int_apply (γ : SL(2, ℤ)) (q) (i j) :
    int γ q i j = γ i j := rfl

@[simp] lemma entry_int (γ : SL(2, ℤ)) (i j) :
    entry (int γ) i j = γ i j := by
  funext; simp

@[simp] lemma det_int (γ : SL(2, ℤ)) : det (int γ) = 1 := by
  funext q
  change GL2.det (GL2.map _ (GL2.sl _)) = 1
  simp

lemma reduce_int (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    reduce N (int γ) =
      GL2.sl (Matrix.SpecialLinearGroup.map (Int.castRingHom _) γ) := by
  ext i j; simp [reduce_apply]

@[simp] lemma reduce_int_apply (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) (i j) :
    reduce N (int γ) i j = γ i j := by
  simp [reduce_apply]

end Khat

lemma rat_int (γ : SL(2, ℤ)) :
    ratG (GQ.int γ) = includeG (Khat.int γ) := by
  ext q i j; simp

lemma Khat.int_injective : Function.Injective Khat.int :=
  fun _ _ e => GQ.int_injective (ratG_injective (by rw [rat_int, rat_int, e]))

theorem int_intersection (r : GQ) :
    ratG r ∈ includeG.range ↔ r ∈ GQ.int.range := by
  constructor
  · intro h
    have he (q : Nat.Primes) : ratAt q r ∈ (includeK q).range := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k q, congrArg (G.eval q) hk⟩
    simp only [mem_range_includeK', ratAt_apply, det_ratAt] at he
    have hd : r.det = 1 := one_of_unit r.det_pos (fun q => (he q).2)
    choose a ha using fun i j => int_of_integral (r i j) (fun q => (he q).1 i j)
    have hd' : (Matrix.of a).det = 1 := by
      apply Int.cast_injective (α := ℚ)
      simp [Matrix.det_fin_two, ha, ← r.det_eq, hd]
    exact ⟨⟨_, hd'⟩, GQ.ext ha⟩
  · rintro ⟨γ, rfl⟩
    rw [rat_int]
    exact ⟨_, rfl⟩

lemma rat_eq_include (r : GQ) (k : Khat) :
    ratG r = includeG k ↔ ∃ γ, GQ.int γ = r ∧ Khat.int γ = k := by
  constructor
  · intro h
    obtain ⟨γ, rfl⟩ := (int_intersection r).mp ⟨k, h.symm⟩
    rw [rat_int] at h
    exact ⟨γ, rfl, includeG_injective h⟩
  · rintro ⟨_, rfl, rfl⟩; exact rat_int _

lemma rat_mul_eq (r s : GQ) (k l : Khat) :
    ratG r * includeG k = ratG s * includeG l ↔
      ∃ γ, r * GQ.int γ = s ∧ Khat.int γ * l = k := by
  rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← map_inv, ← map_mul,
    ← eq_inv_mul_iff_mul_eq, ← map_inv, ← map_mul, eq_comm, rat_eq_include]
  simp only [eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq]

/-! ## Levels -/

namespace Level

/-- Integral intersection. -/
def gamma (K : Level) : Subgroup SL(2, ℤ) :=
  K.compact.comap Khat.int

lemma mem_gamma {K : Level} {γ : SL(2, ℤ)} :
    γ ∈ K.gamma ↔ Khat.int γ ∈ K.compact := Iff.rfl

lemma rat_int_mem (K : Level) (γ : SL(2, ℤ)) :
    ratG (GQ.int γ) ∈ K.sub ↔ γ ∈ K.gamma := by
  rw [rat_int]; rfl

lemma rat_mem (K : Level) (r : GQ) :
    ratG r ∈ K.sub ↔ ∃ γ ∈ K.gamma, GQ.int γ = r := by
  constructor
  · intro h
    obtain ⟨γ, rfl⟩ := (int_intersection r).mp (K.le_range h)
    exact ⟨γ, (K.rat_int_mem _).mp h, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact (K.rat_int_mem _).mpr hγ

lemma gamma_mono : Monotone gamma :=
  fun _ _ h => Subgroup.comap_mono (compact_mono h)

@[simp] lemma gamma_top : (⊤ : Level).gamma = ⊤ := by simp [gamma]

@[simp] lemma gamma_inf (K L : Level) : (K ⊓ L).gamma = K.gamma ⊓ L.gamma := by
  ext
  simp [← rat_int_mem]

variable (N : ℕ) [NeZero N]

@[simp] lemma gamma_principal : (principal N).gamma = Gamma N := by
  ext
  rw [mem_gamma, mem_principal, Khat.reduce_int, Gamma_mem',
    map_eq_one_iff _ GL2.sl_injective]

@[simp] lemma gamma_kZero : (kZero N).gamma = Gamma0 N := by
  ext
  rw [mem_gamma, mem_kZero, Khat.reduce_int_apply, Gamma0_mem]

lemma int_mem_principal (γ : SL(2, ℤ)) :
    ratG (GQ.int γ) ∈ (principal N).sub ↔ γ ∈ Gamma N := by
  rw [rat_int_mem, gamma_principal]

lemma int_mem_kZero (γ : SL(2, ℤ)) :
    ratG (GQ.int γ) ∈ (kZero N).sub ↔ γ ∈ Gamma0 N := by
  rw [rat_int_mem, gamma_kZero]

lemma isCongruence (K : Level) : IsCongruenceSubgroup K.gamma := by
  obtain ⟨n, hn, h⟩ := K.exists_principal_le
  have : NeZero n := ⟨hn⟩
  exact ⟨n, hn, by simpa using gamma_mono h⟩

instance (K : Level) : K.gamma.FiniteIndex :=
  K.isCongruence.finiteIndex

end Level

/-! ## Strong approximation

We consider the closure of rational SL₂. It contains compact integral
upper and lower unipotents by reduction mod N. Thus it also contains
all local upper and lower unipotents (by diagonal conjugation), hence
all local SL₂.
-/

open Filter

private def approxSL : Subgroup G where
  carrier := {g | ∀ L : Level, ∃ r : GQ, r.det = 1 ∧ (ratG r)⁻¹ * g ∈ L.sub}
  one_mem' L := ⟨1, by simp, by simp⟩
  mul_mem' {g h} hg hh L := by
    obtain ⟨K, hK⟩ := L.shrink_sub h
    obtain ⟨r, hr, h₁⟩ := hg K
    obtain ⟨s, hs, h₂⟩ := hh L
    refine ⟨r*s, by simp [hr, hs], ?_⟩
    simpa [mul_assoc] using L.sub.mul_mem h₂ (hK _ h₁)
  inv_mem' {g} hg L := by
    obtain ⟨K, hK⟩ := L.shrink_sub g⁻¹
    obtain ⟨r, hr, h₁⟩ := hg K
    exact ⟨r⁻¹, by simp [hr], by simpa [mul_assoc] using hK _ (K.sub.inv_mem h₁)⟩

private lemma approxSL_conj {g : G} (hg : g ∈ approxSL) (r : GQ) :
    ratG r * g * (ratG r)⁻¹ ∈ approxSL := by
  intro L
  obtain ⟨K, hK⟩ := L.shrink_sub (ratG r)⁻¹
  obtain ⟨s, hs, h⟩ := hg K
  refine ⟨r*s*r⁻¹, ?_, by simpa [mul_assoc] using hK _ h⟩
  simp [hs, r.det_pos.ne']

private lemma approxSL_compact_upper (x : Rhat) :
    includeG (Khat.upper x) ∈ approxSL := by
  intro L
  obtain ⟨N, hN, hl⟩ := L.exists_principal_le
  have : NeZero N := ⟨hN⟩
  let m := (Rhat.reduce N x).val
  have e : ratG (GQ.upper m) = includeG (Khat.upper m) :=
    G.ext fun q => by simp
  refine ⟨GQ.upper m, by simp, Level.sub_mono hl ?_⟩
  rw [e, ← map_inv, ← map_mul, Level.include_mem_principal]
  simp [m, ← GL2.upper_add]

private lemma approxSL_here_upper_int (x : ℤ_[q]) :
    here q (GL2.upper (x : ℚ_[q])) ∈ approxSL := by
  have e : includeG (Khat.upper (Pi.single q x)) =
      here q (GL2.upper (x : ℚ_[q])) := G.ext fun r => by
    by_cases h : r = q
    · subst r; simp
    · simp [h]
  rw [← e]; exact approxSL_compact_upper _

lemma exists_local_clear (x : ℚ_[q]) :
    ∃ n : ℕ, ‖x * ((q : ℕ) : ℚ_[q])^n‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (one_div_pos.mpr (norm_pos_iff.mpr hx)) (Padic.norm_p_lt_one (p := q))
  exact ⟨n, by rw [norm_mul, norm_pow, mul_comm]; exact ((lt_div_iff₀
    (norm_pos_iff.mpr hx)).mp hn).le⟩

private lemma approxSL_here_upper (x : ℚ_[q]) :
    here q (GL2.upper x) ∈ approxSL := by
  obtain ⟨n, hn⟩ := exists_local_clear x
  have hq := q.property.pos
  let a : ℚˣ := Units.mk0 (((q : ℕ) : ℚ)^n) (by positivity)
  let d : ℚ_[q]ˣ := ratAtUnit q a
  have hd : (d : ℚ_[q]) = ((q : ℕ) : ℚ_[q])^n := by simp [d,a]
  have hx : here q (GL2.upper (x * (d : ℚ_[q]))) ∈ approxSL :=
    approxSL_here_upper_int ⟨_, by rwa [hd]⟩
  have ha : 0 < (↑(1 : ℚˣ) : ℚ) * (a : ℚ) := by dsimp [a]; positivity
  have h := approxSL_conj hx (GQ.diag _ _ ha)
  rw [conj_here, ratG_apply, ratAt_diag, map_one, GL2.diag_upper,
      mul_inv_cancel_right] at h
  simpa [d] using h

lemma ratAt_rot_upper (x : ℚ_[q]) :
    ratAt q GQ.rot * GL2.upper x = GL2.lower (-x) * ratAt q GQ.rot := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]

private lemma approxSL_here_lower (x : ℚ_[q]) :
    here q (GL2.lower x) ∈ approxSL := by
  have h := approxSL_conj (approxSL_here_upper (-x)) GQ.rot
  rwa [conj_here, ratG_apply, ratAt_rot_upper, neg_neg, mul_inv_cancel_right] at h

private lemma approxSL_here (g : GL2 ℚ_[q]) (hd : g.det = 1) :
    here q g ∈ approxSL :=
  GL2.mem_of_unipotents (U := approxSL.comap (here q))
    approxSL_here_upper approxSL_here_lower g hd

theorem strong_approx (L : Level) (g : G) (hd : ∀ q, (g q).det = 1) :
    ∃ r : GQ, r.det = 1 ∧ (ratG r)⁻¹ * g ∈ L.sub := by
  let S := {q | g q ∉ (L q).image}
  have hs : S.Finite := by
    change ∀ᶠ q in cofinite, g q ∈ (L q).image
    filter_upwards [L.full, g.integral] with q hl hg
    simpa [hl]
  have happ : G.cut S g ∈ approxSL :=
    G.cut_induction approxSL.one_mem (fun ha hb => approxSL.mul_mem ha hb) hs
      (fun q _ => approxSL_here _ (hd q))
  obtain ⟨r, hr, h⟩ := happ L
  refine ⟨r, hr, ?_⟩
  rw [← G.cut_mul_cut_compl S g, ← mul_assoc]
  refine L.sub.mul_mem h (fun q => ?_)
  by_cases hq : q ∈ S
  · simp [hq]
  · simpa [hq] using not_not.mp hq

theorem dense_int (L : Level) (k : Khat) (hd : k.det = 1) :
    ∃ γ, (Khat.int γ)⁻¹ * k ∈ L.compact := by
  have hd' (q) : (includeG k q).det = 1 := by
    rw [includeG_apply, det_includeK, ← Khat.det_apply, hd, Pi.one_apply, map_one]
  obtain ⟨r, _, h⟩ := strong_approx L _ hd'
  obtain ⟨γ, rfl⟩ := (int_intersection r).mp (by
    simpa using includeG.range.mul_mem (show includeG k ∈ includeG.range from ⟨k, rfl⟩)
      (includeG.range.inv_mem (L.le_range h)))
  rw [rat_int, ← map_inv, ← map_mul] at h
  exact ⟨γ, h⟩

/-- Given compact level with surjective determinant, approximate any
maximal-compact element. -/
lemma dense_int_of_det (L : Level) (k : Khat)
    (hd : k.det ∈ L.compact.map Khat.det) :
    ∃ γ, (Khat.int γ)⁻¹ * k ∈ L.compact := by
  obtain ⟨l, hl, he⟩ := hd
  obtain ⟨γ, h⟩ := dense_int L (k * l⁻¹) (by simp [he])
  exact ⟨γ, by simpa [mul_assoc] using L.compact.mul_mem h hl⟩

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
