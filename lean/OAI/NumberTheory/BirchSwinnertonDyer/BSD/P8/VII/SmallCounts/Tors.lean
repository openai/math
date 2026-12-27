module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Specialization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LangPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SmallCounts.PairCount

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII

open BSDSpec.P8.VII Polynomial


namespace SmallCounts

open Function ENat Classical

variable {K : Type} [Field K] [Healthy K] [IsAlgClosed K]

abbrev fiber (w ε : K) (σ : K →+* K) :=
  {y // y ^ 2 = w ∧ σ y = ε * y}

def number (m : ℕ) (w ε : K) : ℕ :=
  if w = 0 then 1 else if w ^ m = ε then 2 else 0

theorem enum (σ : K →+* K) (m : ℕ) (h : ∀ y, σ y = y ^ (2 * m + 1)) (w ε : K) :
    Nonempty (fiber w ε σ ≃ Fin (number m w ε)) := by
  unfold number
  split_ifs with hw he
  · subst w
    let : Unique (fiber 0 ε σ) :=
      ⟨⟨⟨0, by simp⟩⟩, fun y => Subtype.ext (by simpa using y.property.1)⟩
    exact ⟨Equiv.ofUnique _ _⟩
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
    have ne : a ≠ -a := by
      intro hx
      have hh : 2 * a = 0 := by rwa [two_mul, ← eq_neg_iff_add_eq_zero]
      obtain rfl := (mul_eq_zero.mp hh).resolve_left (Healthy.two_ne K)
      simp [Ne.symm hw] at ha
    let pos : fiber w ε σ := ⟨a, ha, by rw [h, pow_succ, pow_mul, ha, he]⟩
    let neg : fiber w ε σ := ⟨-a, by rw [neg_sq, ha], by rw [h, pow_succ, pow_mul, neg_sq, ha, he]⟩
    have pine : pos ≠ neg := fun h => ne (congrArg Subtype.val h)
    refine ⟨(Equiv.ofBijective (fun i => if i = 0 then pos else neg) ⟨?_, ?_⟩).symm⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [pine, pine.symm]
    · intro y
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (y.property.1.trans ha.symm) with hy | hy
      · exact ⟨0, _root_.ite_eq_left rfl |>.trans (Subtype.ext hy.symm)⟩
      · exact ⟨1, _root_.ite_eq_right one_ne_zero |>.trans (Subtype.ext hy.symm)⟩
  · have : IsEmpty (fiber w ε σ) := by
      refine ⟨?_⟩
      rintro ⟨y, hy, hε⟩
      have ne : y ≠ 0 := by rintro rfl; simp [Ne.symm hw] at hy
      rw [h, pow_succ, pow_mul, hy] at hε
      exact he (mul_right_cancel₀ ne hε)
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

theorem N_curve (g : Projective K → Projective K) (σ : K →+* K)
    (m : ℕ) (h : ∀ y, σ y = y ^ (2 * m + 1)) (ε : K) (hn : g none = none)
    (hg : ∀ z, g (some z) = some z ↔ σ z.x = z.x ∧ σ z.y = ε * z.y)
    {I : Type} [Fintype I] (x : I → K)
    (hf : ∀ i, σ (x i) = x i) (hi : Injective x)
    (hm : 0 < m) (hc : Fintype.card I = 2 * m + 1) :
    N g = ((∑ i, number m ((quintic K).eval (x i)) ε) + 1 : ℕ) := by
  have hs (a : K) (ha : σ a = a) : ∃ i, x i = a := by
    let w : K[X] := X ^ (2 * m + 1) - X
    have hd : w.natDegree = 2 * m + 1 := by
      unfold w
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_X_pow, natDegree_X]
      omega
    have nw : w ≠ 0 := fun h => by simp [h] at hd
    have mem (a : K) (ha : σ a = a) : a ∈ w.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots nw).mpr (by simp [IsRoot, w, ← h, ha]))
    have eq : Finset.univ.image x = w.roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        exact mem _ (hf i)
      · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, hc]
        exact (Multiset.toFinset_card_le _).trans (by rw [IsAlgClosed.card_roots_eq_natDegree, hd])
    simpa [← eq] using mem a ha
  let F (i) := fiber ((quintic K).eval (x i)) ε σ
  let j : Option (Σ i, F i) → Fixed g :=
    fun z => z.elim ⟨none, hn⟩ (fun z =>
      ⟨some ⟨x z.1, z.2, z.2.property.1⟩, (hg _).mpr ⟨hf _, z.2.property.2⟩⟩)
  have hj : Bijective j := by
    constructor
    · rintro (_|⟨a, y⟩) (_|⟨b, z⟩) h'
      · rfl
      · cases h'
      · cases h'
      · simp [j] at h'
        obtain rfl := hi h'.1
        obtain rfl : y = z := Subtype.ext h'.2
        rfl
    · rintro ⟨_|⟨a, b, e⟩, h'⟩
      · exact ⟨none, rfl⟩
      · obtain ⟨ha, hb⟩ := (hg _).mp h'
        obtain ⟨i, rfl⟩ := hs a ha
        exact ⟨some ⟨i, b, e, hb⟩, rfl⟩
  let e (i : I) : F i ≃ Fin (number m ((quintic K).eval (x i)) ε) :=
    (enum σ m h _ ε).some
  rw [N, ← card_congr (Equiv.ofBijective _ hj), card_congr
    (Equiv.optionCongr (Equiv.sigmaCongrRight e)), card_eq_coe_fintype_card]
  simp [Fintype.card_sigma]

abbrev UV := ℕ × ℕ
def val (c : K) (a : UV) : K := a.1 + a.2 * c
def mul (d : ℕ) (a b : UV) : UV :=
  (a.1 * b.1 + a.2 * b.2 * d, a.1 * b.2 + a.2 * b.1)
def pw (d : ℕ) (a : UV) (n : ℕ) : UV :=
  Nat.rec (motive := fun _ => UV) (1, 0) (fun _ z => mul d z a) n
def rhs (d : ℕ) (a : UV) : UV :=
  pw d a 5 + pw d a 3 + pw d a 2 + a + (1, 0)
def eqm (p : ℕ) (a b : UV) : Bool :=
  a.1 % p == b.1 % p && a.2 % p == b.2 % p
def score (p d m e : ℕ) (a : UV) : ℕ :=
  let b := rhs d a
  bif eqm p b (0, 0) then 1 else bif eqm p (pw d b m) (e, 0) then 2 else 0

structure Chart (σ : K →+* K) (d : ℕ) (c : K) : Prop where
  sq : c ^ 2 = d
  neg : σ c = -c
  ne : c ≠ 0

variable {σ : K →+* K}

section

variable {d p : ℕ} {c : K} (C : Chart σ d c)

include C

omit [IsAlgClosed K]

omit [Healthy K] in
theorem pw_ok (a : UV) (m) :
    val c (pw d a m) = val c a ^ m := by
  have hm (a b : UV) : val c (mul d a b) = val c a * val c b := by
    simp [val, mul, ← C.sq]
    ring
  induction m with
  | zero => simp [val, pw]
  | succ m ih => exact (hm (pw d a m) _).trans (by rw [pow_succ, ih])

omit [Healthy K] in
theorem rhs_ok (a : UV) :
    val c (rhs d a) = (quintic K).eval (val c a) := by
  have ha (a b : UV) : val c (a + b) = val c a + val c b := by
    simp [val]; ring
  simp [rhs, quintic, ha, pw_ok C, show val c (1, 0) = 1 by simp [val]]

variable [CharP K p]

theorem eqm_ok (a b : UV) :
    eqm p a b = true ↔ val c a = val c b := by
  have iff (i j : ℕ) : i % p = j % p ↔ (i : K) = j := (CharP.natCast_eq_natCast K p).symm
  simp only [eqm, Bool.and_eq_true, beq_iff_eq, iff, val]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]
  intro h
  have h' := congrArg σ h
  simp [C.neg] at h'
  have h₁ : (a.1 : K) = b.1 := by
    apply mul_left_cancel₀ (Healthy.two_ne K)
    linear_combination h + h'
  rw [h₁, add_right_inj] at h
  exact ⟨h₁, mul_right_cancel₀ C.ne h⟩

theorem score_ok (m e : ℕ) (a : UV) :
    score p d m e a = number m ((quintic K).eval (val c a)) e := by
  have hv (n : ℕ) : val c (n, 0) = n := by simp [val]
  simp [score, number, Bool.cond_eq_ite, eqm_ok C, hv, pw_ok C, rhs_ok C]

theorem inj :
    Injective (fun a : Fin p × Fin p => val c (a.1, a.2)) := by
  intro a b h
  have eq : eqm p (a.1, a.2) (b.1, b.2) = true := (eqm_ok C ..).mpr h
  simpa [eqm, Nat.mod_eq_of_lt (Fin.isLt _), Prod.ext_iff, Fin.ext_iff] using eq

end

def first (p d m e : ℕ) : ℕ :=
  (List.ofFn fun i : Fin p => score p d m e (i, 0)).sum + 1

def second (p d m : ℕ) : ℕ :=
  (List.ofFn fun i : Fin p =>
    (List.ofFn fun j : Fin p => score p d m 1 (i, j)).sum).sum + 1

theorem table (p d m r : ℕ) [CharP K p] (hp : p = 2 * m + 1) (hm : 0 < m)
    (hr : p * p = 2 * r + 1) (hr' : 0 < r)
    (hd : p ∣ d ^ m + 1) (h : ∀ x, σ x = x ^ p) :
    Row σ (first p d m 1) (first p d m (p - 1)) (second p d r) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (d : K) (by decide : 0 < 2)
  have ct : Chart σ d c := by
    have e : (d : K) ^ m = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      simpa using (CharP.cast_eq_zero_iff K p _).mpr hd
    refine ⟨hc, ?_, ?_⟩
    · rw [h, hp, pow_succ, pow_mul, hc, e, neg_one_mul]
    · rintro rfl
      rw [← hc, zero_pow (by decide), zero_pow hm.ne'] at e
      simp at e
  have low {g : Projective K → Projective K} {e : ℕ} (hn : g none = none)
      (hg : ∀ z, g (some z) = some z ↔ σ z.x = z.x ∧ σ z.y = e * z.y) :
      N g = first p d m e := by
    let x (i : Fin p) := val c (i, 0)
    have hi : Injective x := by
      intro i j hij
      let z : Fin p := ⟨0, by omega⟩
      exact (Prod.mk.inj (inj ct (a₁ := (i, z)) (a₂ := (j, z)) hij)).1
    rw [N_curve g σ m (hp ▸ h) e hn hg x (by simp [x, val]) hi hm (by
        rw [Fintype.card_fin, hp])]
    simp [first, List.sum_ofFn, score_ok ct, x]
  constructor
  · apply low rfl
    intro z
    simpa [phi] using Cpt.ext_iff (p := z.map σ) (q := z)
  · apply low rfl
    intro z
    rw [Nat.cast_sub (by omega), CharP.cast_eq_zero K p]
    simpa [vert, phi, neg_eq_iff_eq_neg] using Cpt.ext_iff (p := (z.map σ).flip) (q := z)
  · let x (a : Fin p × Fin p) := val c (a.1, a.2)
    have h₂ (y) : σ.comp σ y = y ^ (2 * r + 1) := by
      rw [RingHom.comp_apply, h, h, ← pow_mul, hr]
    have hg (z : Cpt K) :
        (phi σ ∘ phi σ) (some z) = some z ↔
        σ.comp σ z.x = z.x ∧ σ.comp σ z.y = 1 * z.y := by
      simpa [phi] using Cpt.ext_iff (p := (z.map σ).map σ) (q := z)
    rw [N_curve _ _ _ h₂ 1 rfl hg x (by simp [x, val, ct.neg]) (inj ct) hr' (by simp [hr])]
    simp [second, List.sum_ofFn, score_ok ct, x, Fintype.sum_prod_type]

theorem row3 [CharP K 3] (h : ∀ x, σ x = x ^ 3) : Row σ 3 5 13 := by
  have plus : first 3 2 1 1 = 3 := by decide
  have minus : first 3 2 1 (3 - 1) = 5 := by decide
  have both : second 3 2 4 = 13 := by decide
  have t := table 3 2 1 4 rfl (by decide) rfl (by decide) (by decide) h
  rwa [plus, minus, both] at t

theorem row5 [CharP K 5] (h : ∀ x, σ x = x ^ 5) : Row σ 6 6 38 := by
  have plus : first 5 2 2 1 = 6 := by decide
  have minus : first 5 2 2 (5 - 1) = 6 := by decide
  have both : second 5 2 12 = 38 := by decide
  have t := table 5 2 2 12 rfl (by decide) rfl (by decide) (by decide) h
  rwa [plus, minus, both] at t

theorem row7 [CharP K 7] (h : ∀ x, σ x = x ^ 7) : Row σ 3 13 59 := by
  have plus : first 7 3 3 1 = 3 := by decide
  have minus : first 7 3 3 (7 - 1) = 13 := by decide
  have both : second 7 3 24 = 59 := by decide
  have t := table 7 3 3 24 rfl (by decide) rfl (by decide) (by decide) h
  rwa [plus, minus, both] at t

end SmallCounts

end BSD.P8.VII

namespace BSD.P8.VII

open BSD.Common BSDSpec.P8.VII CategoryTheory


namespace SmallCounts

open Function

section Reduction

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

local notation "k" => LocalRes K
local notation "Ω" => AlgebraicClosure K
local notation "κ" => AlgebraicClosure k

variable (A : AV K)

/-- Good reduction: prime-to-residue-characteristic torsion
is inertia-fixed, by comparing n-torsion orders. -/
theorem unram (good : A.Good) (n : ℕ) (hne : (n : k) ≠ 0)
    (x : A.pts Ω) (hx : n • x = 0) :
    x ∈ A.inertiaPts := by
  have := good.isAV
  have : NeZero (n : Ω) := ⟨Nat.cast_ne_zero.mpr fun h => hne (by simp [h])⟩
  have : NeZero (n : κ) := ⟨by simpa using (algebraMap k κ).injective.ne hne⟩
  have : Finite (ntors (A.pts Ω) n) := A.finite_ntors _ _
  have hb : Bijective (ntors.map n A.inertiaPts.subtype) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro y z h
      have hh := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hh)
    · rw [Nat.card_congr (Equiv.ofBijective _ (A.bijective_ntors_specialize n hne))]
      rw [A.special.card_ntors, A.card_ntors, A.dim_special]
  obtain ⟨y, hy⟩ := hb.2 ⟨x, hx⟩
  exact (show y.val.val = x from congrArg Subtype.val hy) ▸ y.val.property

theorem prime_dvd_fixed {G : Type} [AddCommGroup G] (π : G →+ G)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {m : ℕ} (hm : N π = m)
    (x : G) (hx : x ≠ 0) (hk : ℓ • x = 0) (hf : π x = x) :
    ℓ ∣ m := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let H := π.eqLocus (.id G)
  change ENat.card H = m at hm
  have : Finite H := ENat.card_lt_top.mp (by simp [hm])
  let := Fintype.ofFinite H
  have hcard : Nat.card H = m := by simpa [Nat.card_eq_fintype_card] using hm
  let y : H := ⟨x, hf⟩
  have hy : addOrderOf y = ℓ := addOrderOf_eq_prime (Subtype.ext hk)
    (fun h => hx (congrArg Subtype.val h))
  rw [← hcard, ← hy]
  exact addOrderOf_dvd_natCard _

def pi := A.special.frob.onPts κ

theorem prime_dvd (good : A.Good) {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : (ℓ : k) ≠ 0)
    {m : ℕ} (hm : N (pi A ∘ pi A) = m)
    (x : A.pts Ω) (hx : x ≠ 0) (hk : ℓ • x = 0) (hf : (localFrob K ^ 2) • x = x) :
    ℓ ∣ m := by
  let y : A.inertiaPts := ⟨x, unram A good ℓ hne x hk⟩
  have yk : ℓ • y = 0 := Subtype.ext hk
  have yf : localFrob K • localFrob K • y = y := Subtype.ext (by simpa [sq, mul_smul] using hf)
  let := Fintype.ofFinite k
  have compat (z) : pi A (A.specialize z) = A.specialize (localFrob K • z) := by
    rw [pi, GS.frob_onPts, AV.specialize_frob]
    rfl
  refine prime_dvd_fixed ((pi A).comp (pi A)) hℓ hm (A.specialize y) ?_
    (by rw [← map_nsmul, yk, map_zero])
    (by rw [AddMonoidHom.comp_apply, compat, compat, yf])
  intro he
  have : (⟨y, yk⟩ : ntors _ _) = 0 := by
    apply (A.bijective_ntors_specialize ℓ hne).1
    rw [map_zero]
    exact Subtype.ext he
  have : y = 0 := congrArg Subtype.val this
  exact hx (congrArg Subtype.val this)

variable {F : Type} [Field F] [NumberField F] [Algebra ℚ F]

theorem row_dvd (h : IsGalois ℚ F ∧ ∀ g : Gal(F/ℚ), g ^ 2 = 1)
    (hh : Healthy k) {n m r : ℕ} (row : Row (qfrob (algebraMap k κ)) n m r)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : (ℓ : k) ≠ 0) (x : J.pts F) (hx : x ≠ 0) (hk : ℓ • x = 0) :
    ℓ ∣ order n m r * order m n r := by
  let A := J.bc (algebraMap ℚ K)
  obtain ⟨good, e, he⟩ := J.reduction (algebraMap ℚ K) hh
  have : A.special.IsAV := good.isAV
  have : Healthy κ := Healthy.map (algebraMap k κ)
  have count : N (pi A ∘ pi A) = (order n m r * order m n r : ℕ) := by
    rw [Nat.cast_mul]
    exact row.count he _ (qfrob_comp _) (A.special.surjective_lang _)
  let i : F →ₐ[ℚ] Ω := IsAlgClosed.lift
  let j : J.pts F →+ A.pts Ω := J.map i.toRingHom (Subsingleton.elim _ _)
  have hi : Injective j := J.map_injective_sep i.toRingHom.injective _
  refine prime_dvd A good hℓ hne count (j x) ((map_ne_zero_iff j hi).mpr hx)
    (by rw [← map_nsmul, hk, map_zero]) ?_
  have := h.1
  have sq : (localFrob K ^ 2).toRingHom.comp i.toRingHom = i.toRingHom := by
    ext z
    change (localFrob K ^ 2) (i z) = i z
    rw [← galRestrictHom_apply, map_pow, h.2]
    rfl
  exact J.map_map_eq sq x

end Reduction

variable {F : Type} [Field F] [NumberField F] [Algebra ℚ F]
  (h : IsGalois ℚ F ∧ ∀ g : Gal(F/ℚ), g ^ 2 = 1)
include h

theorem criterion {ℓ : ℕ} (hℓ : ℓ.Prime) (x : J.pts F) (hx : x ≠ 0) (hk : ℓ • x = 0)
    (p n m r : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (h₂' : p ≠ 2297) (hne : p ≠ ℓ)
    (count : ∀ {κ : Type} [Field κ] [Healthy κ] [IsAlgClosed κ] [CharP κ p]
      {σ : κ →+* κ}, (∀ x, σ x = x ^ p) → Row σ n m r) :
    ℓ ∣ order n m r * order m n r := by
  let : Fact p.Prime := ⟨hp⟩
  let k := LocalRes ℚ_[p]
  let κ := AlgebraicClosure k
  have : CharP k p := charP_localRes _ p
  have : Healthy k := Healthy.of_charP k hp h₂ h₂'
  have : Healthy κ := Healthy.map (algebraMap k κ)
  have nonzero : (ℓ : k) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff _ p, Nat.prime_dvd_prime_iff_eq hp hℓ]
  apply row_dvd h ‹Healthy k› _ hℓ nonzero x hx hk
  change Row (qfrob (algebraMap k κ)) n m r
  apply count
  intro y
  rw [qfrob_apply, show Nat.card k = p from card_localRes_padic p]

theorem prime_torsion {ℓ : ℕ} (hℓ : ℓ.Prime) (x : J.pts F) (hk : ℓ • x = 0) :
    x = 0 := by
  by_contra hx
  by_cases h₃ : 3 = ℓ
  · subst ℓ
    have : 3 ∣ 1024 := criterion h hℓ x hx hk 5 6 6 38 (by decide)
      (by decide) (by decide) (by decide) row5
    exact (by decide : ¬ 3 ∣ 1024) this
  have dvd : ℓ ∣ 2 ^ 7 := criterion h hℓ x hx hk 3 3 5 13 (by decide)
    (by decide) (by decide) h₃ row3
  obtain rfl : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow dvd)
  have : 2 ∣ 2889 := criterion h hℓ x hx hk 7 3 13 59 (by decide)
    (by decide) (by decide) (by decide) row7
  exact (by decide : ¬ 2 ∣ 2889) this

public theorem torsion_free : IsAddTorsionFree (J.pts F) := by
  rw [isAddTorsionFree_iff]
  intro n hne
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => intro x y he; simpa using he
  | prime ℓ hℓ =>
    intro x y he
    exact sub_eq_zero.mp (prime_torsion h hℓ _ (by rw [smul_sub, sub_eq_zero]; exact he))
  | mul n m hn hm =>
    intro x y he
    obtain ⟨hn0, hm0⟩ := mul_ne_zero_iff.mp hne
    exact hm hm0 (hn hn0 (by simpa only [mul_smul] using he))

end SmallCounts

end BSD.P8.VII

end OAI.NumberTheory.BirchSwinnertonDyer
