module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Network
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-!
# Scalars at a prime; full inertia criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common IsLocalRing
open scoped LocalNorm
abbrev O (ℓ : Nat.Primes) := LocalInt (closureOf ℓ)
abbrev k (ℓ : Nat.Primes) := LocalRes (closureOf ℓ)
variable {ℓ : Nat.Primes}

/-- Graph of the partial operation of taking residue. -/
def Red (x : closureOf ℓ) (a : k ℓ) : Prop :=
  ∃ y : O ℓ, algebraMap (O ℓ) _ y = x ∧ algebraMap (O ℓ) _ y = a

lemma characteristic (ℓ : Nat.Primes) : CharP (k ℓ) ℓ.val := by
  have : NormedAlgebra ℚ_[ℓ] (closureOf ℓ) :=
    inferInstanceAs (NormedAlgebra (base ℓ) (closureOf ℓ))
  exact charP_localRes _ _

lemma fix_res {g : GalAbs (base ℓ)} (hg : g ∈ localInertia (base ℓ)) (a : k ℓ) :
    g • a = a := by
  rw [← ker_residueGal] at hg
  exact DFunLike.congr_fun (show residueGal _ g = 1 from hg) _

lemma Red.unique {x : closureOf ℓ} {a b} (h : Red x a) (h' : Red x b) : a = b := by
  obtain ⟨y, rfl, rfl⟩ := h
  obtain ⟨z, he, rfl⟩ := h'
  exact congrArg _ (show z = y from Subtype.ext he).symm

lemma Red.act {x : closureOf ℓ} {a} (h : Red x a) (g : GalAbs (base ℓ)) :
    Red (g x) (g • a) := by
  obtain ⟨y, rfl, rfl⟩ := h
  exact ⟨g • y, LocalInt.coe_smul .., LocalInt.residue_smul ..⟩

def Down (x : Ω) (a : k ℓ) := Red (inc ℓ x) a

namespace Down
variable {x y : Ω} {a b : k ℓ}

lemma unique (h : Down x a) (h' : Down x b) : a = b := Red.unique h h'

lemma inertia (h : Down x a) {g : Γ} (hg : g ∈ (ratPlace ℓ).inertia) :
    Down (g x) a := by
  obtain ⟨s, hs, rfl⟩ := hg
  change Red ((pl ℓ).prolong ((pl ℓ).loc s x)) a
  rw [Place.loc_apply, ← fix_res hs a]
  exact Red.act h s

lemma frob (h : Down x a) : Down (F ℓ x) (a ^ ℓ.val) := by
  change Red ((pl ℓ).prolong ((pl ℓ).loc (localFrob (base ℓ)) x)) _
  have he := (isLocalArithFrob_iff_residue _ _).mp (localFrob_spec (base ℓ)) a
  have hc : Nat.card (LocalRes (base ℓ)) = ℓ.val := card_localRes_padic ℓ
  rw [hc] at he
  rw [Place.loc_apply, ← he]
  exact Red.act h _

lemma zero : Down 0 (0 : k ℓ) := ⟨0, by rw [map_zero, map_zero], map_zero _⟩

lemma one : Down 1 (1 : k ℓ) := ⟨1, by rw [map_one, map_one], map_one _⟩

lemma nonzero (h : Down x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl; exact ha (h.unique zero)

lemma add (h : Down x a) (h' : Down y b) : Down (x+y) (a+b) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨u+v, by rw [map_add, hu, hv, map_add], map_add ..⟩

lemma neg (h : Down x a) : Down (-x) (-a) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨-u, by rw [map_neg, hu, map_neg], map_neg ..⟩

lemma sub (h : Down x a) (h' : Down y b) : Down (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma mul (h : Down x a) (h' : Down y b) : Down (x*y) (a*b) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨u*v, by rw [map_mul, hu, hv, map_mul], map_mul ..⟩

lemma pow (h : Down x a) (n : ℕ) : Down (x^n) (a^n) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u^n, by rw [map_pow, hu, map_pow], map_pow ..⟩

lemma ofNat (n : ℕ) [n.AtLeastTwo] : Down ofNat(n) (ofNat(n) : k ℓ) :=
  ⟨ofNat(n), by rw [map_ofNat, map_ofNat], map_ofNat ..⟩

lemma inv (h : Down x a) (ha : a ≠ 0) : Down x⁻¹ a⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, rfl⟩ := (isUnit_map_iff (residue (O ℓ)) u).mp (isUnit_iff_ne_zero.mpr ha)
  refine ⟨(v⁻¹).val, ?_, ?_⟩
  · rw [map_inv₀, ← hu]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  · exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

lemma div (h : Down x a) (h' : Down y b) (hb : b ≠ 0) : Down (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (h'.inv hb)

lemma prod {I : Type} [Fintype I] {x : I → Ω} {a : I → k ℓ} (h : ∀ i, Down (x i) (a i)) :
    Down (∏ i, x i) (∏ i, a i) := by
  choose y ht hr using h
  refine ⟨∏ i, y i, ?_, ?_⟩
  · rw [map_prod, map_prod]; simp_rw [ht]
  · rw [map_prod]; simp_rw [hr]

end Down

variable {E : EC ℚ} {p : Nat.Primes}

/-- Two Frobenius lifts with different scalar squares force residue zero. -/
lemma Reduction.singular {S : Scenario} {a : ℤ} (D : Reduction E ℓ)
    (C : CM E S.χ a) (hℓ : Admissible p ℓ)
    {x : E.pts Ω} (hx : ℓ.val • x = 0) : D.red x = 0 := by
  obtain ⟨v, rfl⟩ := valV_range hx
  have h (b : ZMod ℓ) (hb : b ≠ 0) :
      D.red (valV (-(b • v))) = D.red (F ℓ • F ℓ • valV v) := by
    let f := cycMod ℚ ℓ
    obtain ⟨g, hg, he⟩ := exists_inertia_cyc ℓ (Units.mk0 b hb * (f (F ℓ))⁻¹)
    have neg : S.χ (g * F ℓ) = -1 := by
      rw [map_mul, S.away (fun e ↦ hℓ.ne_seven (congrArg _ e)) hg, S.inert hℓ, one_mul]
    have eq : (cycMod ℚ ℓ (g * F ℓ)).val = b := by
      rw [map_mul, he, inv_mul_cancel_right]; rfl
    rw [← eq, ← C.square_V _ neg, valV_ρ, sq, mul_smul, mul_smul g,
      D.inertia hg, mul_smul]
    exact D.frob (D.inertia hg _)
  have ht := lt_of_le_of_ne ℓ.prop.two_le (Ne.symm hℓ.ne_two)
  have he := (h 2 (odd_two ht)).trans (h 1 one_ne_zero).symm
  rw [two_smul, one_smul, map_neg, map_neg, map_neg, map_neg, neg_inj, map_add,
    map_add, add_eq_left] at he
  exact he

private lemma gap (u : O ℓ) (hu : algebraMap (O ℓ) (k ℓ) u = 0)
    (fixed : ∀ s ∈ localInertia (base ℓ), s • u = u) :
    (ℓ.val : O ℓ) ∣ u := by
  let i := algebraMap (O ℓ) (closureOf ℓ)
  obtain ⟨y, hy⟩ := exists_norm_eq_of_inertia_fixed (i u)
    (fun s hs ↦ (LocalInt.coe_smul s u).symm.trans (congrArg i (fixed s hs)))
  change ℚ_[ℓ] at y
  change ‖i u‖ = ‖y‖ at hy
  have hv : ‖y‖ < 1 := hy ▸ (show ‖i u‖ < 1 from LocalInt.residue_eq_zero.mp hu)
  have ne : (ℓ.val : closureOf ℓ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.prop.ne_zero
  have h : ‖y‖ ≤ ‖(ℓ.val : ℚ_[ℓ])‖ := by
    by_cases he : y = 0
    · rw [he, norm_zero]; exact norm_nonneg _
    have mono := zpow_right_strictMono₀ (show (1 : ℝ) < ℓ.val by exact_mod_cast ℓ.prop.one_lt)
    rw [Padic.norm_eq_zpow_neg_valuation he] at hv ⊢
    have hlt : -y.valuation < 0 := mono.lt_iff_lt.mp (by simpa using hv)
    rw [Padic.norm_p, ← zpow_neg_one]
    exact mono.monotone (by omega)
  change ‖y‖ ≤ ‖(ℓ.val : base ℓ)‖ at h
  rw [← norm_algebraMap' (closureOf ℓ) (ℓ.val : base ℓ), map_natCast] at h
  have hf : ‖i u / ℓ.val‖ ≤ 1 := by
    rw [norm_div, hy, div_le_one (norm_pos_iff.mpr ne)]
    exact h
  have hi : Function.Injective i := Subtype.val_injective
  refine ⟨⟨_, hf⟩, hi ?_⟩
  rw [map_mul, map_natCast]
  exact (mul_div_cancel₀ _ ne).symm

/-- A contact product bound forces one orbit on nonzero torsion. -/
lemma full_inertia (t : V E ℓ → O ℓ)
    (ht : ∀ x, algebraMap (O ℓ) (k ℓ) (t x) = 0)
    (act : ∀ (s : GalAbs (base ℓ)) x, s • t x = t ((V E ℓ).ρ ((ratPlace ℓ).loc s) x))
    (prod : ∀ {I : Type} [Fintype I] (f : I → V E ℓ), Function.Injective f → (∀ i, f i ≠ 0) →
      ∏ i, t (f i) ∣ (ℓ.val : O ℓ))
    (v w : V E ℓ) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g ∈ (ratPlace ℓ).inertia, (V E ℓ).ρ g v = w := by
  classical
  let ρ := (V E ℓ).ρ
  let H := (ratPlace ℓ).inertia
  have one (x) : ρ 1 x = x := by rw [map_one]; rfl
  have mul (g h x) : ρ g (ρ h x) = ρ (g*h) x := by rw [map_mul]; rfl
  let r := (Set.toFinite {x | ∃ g ∈ H, ρ g v = x}).toFinset
  have mem {x} : x ∈ r ↔ ∃ g ∈ H, ρ g v = x := Set.Finite.mem_toFinset _
  have nz (x) (hx : x ∈ r) : x ≠ 0 := by
    obtain ⟨g, -, rfl⟩ := mem.mp hx
    exact fun h ↦ hv (by rw [← one v, ← inv_mul_cancel g, ← mul, h, map_zero])
  have stable {g} (hg : g ∈ H) (x) (hx : x ∈ r) : ρ g x ∈ r := by
    obtain ⟨h, hh, rfl⟩ := mem.mp hx
    exact mem.mpr ⟨_, H.mul_mem hg hh, (mul ..).symm⟩
  have hd : (ℓ.val : O ℓ) ∣ ∏ x ∈ r, t x := by
    apply gap
    · rw [map_prod]
      exact Finset.prod_eq_zero (mem.mpr ⟨_, H.one_mem, one _⟩) (ht v)
    · intro s hs
      let g := (ratPlace ℓ).loc s
      have hg : g ∈ H := ⟨s, hs, rfl⟩
      change (MulSemiringAction.toRingHom _ _ s) _ = _
      rw [map_prod]
      exact Finset.prod_bij' (fun x _ ↦ ρ g x) (fun x _ ↦ ρ g⁻¹ x)
        (stable hg) (stable (H.inv_mem hg))
        (fun x _ ↦ by rw [mul, inv_mul_cancel, one])
        (fun x _ ↦ by rw [mul, mul_inv_cancel, one]) (fun x _ ↦ act s x)
  apply mem.mp
  by_contra hn
  have he : ∏ x ∈ insert w r, t x ∣ (ℓ.val : O ℓ) := by
    rw [← Finset.prod_attach]
    apply prod _ Subtype.val_injective
    rintro ⟨x,hx⟩
    rcases Finset.mem_insert.mp hx with rfl|hx'
    · exact hw
    · exact nz x hx'
  rw [Finset.prod_insert hn] at he
  have hnz : (ℓ.val : O ℓ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.prop.ne_zero
  have hf : t w ∣ 1 := by
    rw [← mul_dvd_mul_iff_right hnz, one_mul]
    exact (mul_dvd_mul_left _ hd).trans he
  have bad := map_dvd (algebraMap (O ℓ) (k ℓ)) hf
  rw [ht, map_one, zero_dvd_iff] at bad
  exact one_ne_zero bad

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
