module
import OAI.NumberTheory.Langlands.FRep.FRepRestriction

public import OAI.NumberTheory.Langlands.WeilDegree.Degree
public import OAI.NumberTheory.Langlands.Jordan.Unipotent
public import OAI.NumberTheory.Langlands.FRep.OpenKer

/-!
# Common powers in a Weil representation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open WeilDegree

variable {k : Type} {W : Type*} [Field k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
variable {G : Type*} [Group G]


/-- Action homomorphism to units. -/
def ρu (X : FRep k G) : G →* (Module.End k X)ˣ := X.ρ.toHomUnits

@[simp] theorem val_ρu (X : FRep k G) (g : G) : (X.ρu g).val = X.ρ g := rfl

theorem OpenKer.finite_image_units [TopologicalSpace G] [IsTopologicalGroup G]
    {X : FRep k G} (h : X.OpenKer) {S : Set G} (hs : IsCompact S) :
    (X.ρu '' S).Finite :=
  Set.Finite.of_finite_image (f := Units.val) (by rw [Set.image_image]; exact h.finite_image hs)
    (fun _ _ _ _ => Units.ext)

variable {X : FRep k W}

theorem OpenKer.finite_inertia (h : X.OpenKer) : (X.ρ '' (inertia W)).Finite :=
  h.finite_image compact_ker

theorem OpenKer.finite_inertia_units (h : X.OpenKer) : (X.ρu '' (inertia W)).Finite :=
  h.finite_image_units compact_ker

private theorem pigeon {S : Set G} [Fintype S] (a b : G)
    (h : ∀ n : ℕ, a ^ n / b ^ n ∈ S) :
    a ^ (Fintype.card S).factorial = b ^ (Fintype.card S).factorial := by
  have aux {i j : Fin (Fintype.card S + 1)} (hij : i < j)
      (he : a ^ i.val / b ^ i.val = a ^ j.val / b ^ j.val) :
      a ^ (Fintype.card S).factorial = b ^ (Fintype.card S).factorial := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + d := ⟨_, (Nat.add_sub_cancel' hij.le).symm⟩
    rw [hd, pow_add, pow_add, eq_div_iff_mul_eq', ← mul_assoc, div_mul_cancel,
      mul_right_inj] at he
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (show 0 < d by omega) (show d ≤ Fintype.card S by omega)
    rw [hm, pow_mul, pow_mul, he]
  obtain ⟨i, j, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card S + 1) => (⟨_, h i.val⟩ : S)) (by simp)
  rcases hn.lt_or_gt with hl | hl
  · exact aux hl (congrArg Subtype.val he)
  · exact aux hl (congrArg Subtype.val he.symm)

/-- A single positive exponent simultaneously removing finite inertia ambiguity. -/
theorem _root_.OAI.NumberTheory.Langlands.WeilDegree.exists_power_of_finite_inertia
    (φ : W →* G) (h : (φ '' (inertia W)).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ x y : W, deg x = deg y → (φ x) ^ n = (φ y) ^ n := by
  let := h.fintype
  exact ⟨_, Nat.factorial_pos _, fun x y he => pigeon (S := φ '' (inertia W)) _ _ fun m =>
    ⟨x ^ m / y ^ m, (mem_inertia W).mpr (by simp [he]), by simp⟩⟩

theorem OpenKer.exists_power_units (h : X.OpenKer) :
    ∃ n : ℕ, 0 < n ∧ ∀ x y : W, deg x = deg y → X.ρu x ^ n = X.ρu y ^ n :=
  exists_power_of_finite_inertia X.ρu h.finite_inertia_units

theorem OpenKer.exists_power (h : X.OpenKer) :
    ∃ n : ℕ, 0 < n ∧ ∀ x y : W, deg x = deg y → X.ρ x ^ n = X.ρ y ^ n := by
  obtain ⟨n, hn, he⟩ := h.exists_power_units
  exact ⟨n, hn, fun x y hd => by simpa using congrArg Units.val (he x y hd)⟩

theorem OpenKer.exists_frob_power (h : X.OpenKer) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, X.ρu x ^ n = (X.ρu (frob W) ^ deg x) ^ n := by
  obtain ⟨n, hn, he⟩ := h.exists_power_units
  exact ⟨n, hn, fun x => by rw [← map_zpow]; apply he; simp⟩

theorem OpenKer.exists_central_power_units (h : X.OpenKer) :
    ∃ n : ℕ, 0 < n ∧ ∀ x y, Commute (X.ρu x ^ n) (X.ρu y) := by
  obtain ⟨n, hn, he⟩ := h.exists_power_units
  refine ⟨n, hn, fun x y => ?_⟩
  have ha := he x (y * x * y⁻¹) (by simp)
  rwa [map_mul, map_mul, map_inv, conj_pow, ← div_eq_mul_inv, eq_div_iff_mul_eq'] at ha

theorem OpenKer.exists_central_power (h : X.OpenKer) :
    ∃ n : ℕ, 0 < n ∧ ∀ x y, Commute (X.ρ x ^ n) (X.ρ y) := by
  obtain ⟨n, hn, he⟩ := h.exists_central_power_units
  exact ⟨n, hn, fun x y => by
    simpa [Commute, SemiconjBy] using congrArg Units.val (he x y).eq⟩

section Unipotent

variable [CharZero k]

/-- Unipotent parts come from the degree. -/
theorem OpenKer.U_eq (h : X.OpenKer) (x : W) :
    Jordan.U (X.ρu x) = Jordan.U (X.ρu (frob W)) ^ deg x := by
  obtain ⟨n, hn, he⟩ := h.exists_frob_power
  rw [← Jordan.U_zpow]
  apply Jordan.pow_injective_unipotent_unit k (Jordan.unipotent_U _) (Jordan.unipotent_U _) hn
  rw [← Jordan.U_pow, ← Jordan.U_pow, he]

theorem OpenKer.U_mul (h : X.OpenKer) (x y : W) :
    Jordan.U (X.ρu (x * y)) = Jordan.U (X.ρu x) * Jordan.U (X.ρu y) := by
  rw [h.U_eq (x*y), h.U_eq x, h.U_eq y, deg_mul, zpow_add]

theorem OpenKer.commute_U (h : X.OpenKer) (x y : W) :
    Commute (Jordan.U (X.ρu x)) (X.ρu y) := by
  have he : Jordan.U (X.ρu (y * x * y⁻¹)) = Jordan.U (X.ρu x) := by
    rw [h.U_eq (y*x*y⁻¹), h.U_eq x]; simp
  have hc : (X.ρ y) * X.ρ x = X.ρ (y*x*y⁻¹) * X.ρ y := by rw [← map_mul, ← map_mul]; simp
  have hh := Jordan.semiconj_U (A := X.ρu x) (B := X.ρu _) (X.ρ y) (LinearMap.congr_fun hc)
  rw [he] at hh
  exact Units.ext (LinearMap.ext (fun v => (hh v).symm))

theorem OpenKer.S_mul (h : X.OpenKer) (x y : W) :
    Jordan.S (X.ρu (x * y)) = Jordan.S (X.ρu x) * Jordan.S (X.ρu y) := by
  have hr (g : W) : Jordan.S (X.ρu g) = X.ρu g * (Jordan.U (X.ρu g))⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff_mul_eq', Jordan.S_mul_U]
  have hc : Commute (Jordan.U (X.ρu x)) (Jordan.U (X.ρu y)) := by
    rw [h.U_eq x, h.U_eq y]
    exact ((Commute.refl _).zpow_left _).zpow_right _
  rw [hr, hr, hr, h.U_mul, hc.eq, mul_inv_rev, map_mul, ← mul_assoc, ← mul_assoc,
    mul_assoc (X.ρu x) (X.ρu y), ← (h.commute_U x y).inv_left.eq, ← mul_assoc]

theorem OpenKer.ss_mul (h : X.OpenKer) (x y : W) :
    Jordan.ss (X.ρ (x * y)) = Jordan.ss (X.ρ x) * Jordan.ss (X.ρ y) :=
  congrArg Units.val (h.S_mul x y)

theorem OpenKer.semisimple_ρ_iff (h : X.OpenKer) (x : W) :
    Module.End.IsSemisimple (X.ρ x) ↔ deg x = 0 ∨ Module.End.IsSemisimple (X.ρ (frob W)) := by
  rw [← val_ρu, ← Jordan.U_eq_one, h.U_eq]
  by_cases hx : deg x = 0
  · simp [hx]
  rw [or_iff_right hx, ← Jordan.U_zpow, Jordan.U_eq_one, Jordan.semisimple_zpow_iff _ hx, val_ρu]

end Unipotent

end OAI.NumberTheory.Langlands.FRep

/-! ## Semisimple Weil representations -/

namespace OAI.NumberTheory.Langlands.FRep

open WeilDegree

variable {k : Type} {W : Type*} [Field k]
  [Group W] [TopologicalSpace W] [WeilDegree W]


open Module End

variable {G : Type*} [Group G]

private theorem stable_zpow {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {A : (End k V)ˣ} {S : Submodule k V} (h : ∀ v ∈ S, A.val v ∈ S)
    (z : ℤ) : ∀ v ∈ S, (A ^ z).val v ∈ S := by
  have hp (n : ℕ) : ∀ v ∈ S, (A ^ n).val v ∈ S := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro v hv
      rw [pow_succ, Units.val_mul, mul_apply]
      exact ih _ (h _ hv)
  cases z with
  | ofNat n => exact hp n
  | negSucc n =>
    rw [zpow_negSucc]
    let B := A ^ (n+1)
    let f : End k S := B.val.restrict (fun v hv => hp _ v hv)
    have hi : Function.Injective f := by
      intro v w he
      have he' : B.val v = B.val w := congrArg Subtype.val he
      apply Subtype.ext
      simpa [← mul_apply] using congrArg (B⁻¹).val he'
    intro v hv
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨v, hv⟩
    have hw' : B.val w = v := congrArg Subtype.val hw
    change (B⁻¹).val v ∈ S
    rw [← hw', ← mul_apply, Units.inv_mul, one_apply]
    exact w.property

/-- Semisimplicity when the action factors through a cyclic group. -/
theorem semisimple_iff_cyclic (X : FRep k G) (g : G)
    (h : ∀ y : G, X.ρu y ∈ Subgroup.zpowers (X.ρu g)) :
    X.Semisimple ↔ IsSemisimple (X.ρ g) := by
  let up (S : Submodule k X) (hS : S ∈ invtSubmodule (X.ρ g)) : X.Subrep :=
    ⟨S, fun y v hv => by
      obtain ⟨n, hn⟩ := h y
      rw [← val_ρu, ← hn]
      exact stable_zpow (A := X.ρu g) (S := S)
        ((mem_invtSubmodule_iff_forall_mem_of_mem (X.ρ g)).mp hS) n v hv⟩
  have down (T : X.Subrep) : T.toSubmodule ∈ invtSubmodule (X.ρ g) :=
    (mem_invtSubmodule_iff_forall_mem_of_mem _).mpr fun _ hv => T.apply_mem_toSubmodule g hv
  rw [isSemisimple_iff]
  constructor
  · intro hs S hS
    obtain ⟨T, hT⟩ := hs.exists_isCompl (up S hS)
    exact ⟨_, down T, Subrepresentation.isCompl_iff_isCompl.mp hT⟩
  · intro hs
    constructor
    intro T
    obtain ⟨S, hS, hc⟩ := hs _ (down T)
    exact ⟨up S hS, Subrepresentation.isCompl_iff_isCompl.mpr hc⟩

variable [CharZero k]


theorem semisimple_iff_finite_cyclic (X : FRep k G) (g : G)
    {S : Set (End k X)ˣ} (hS : S.Finite)
    (h : ∀ y, ∃ n : ℤ, X.ρu y / X.ρu g ^ n ∈ S) :
    X.Semisimple ↔ IsSemisimple (X.ρ g) := by
  let H := (Subgroup.zpowers (X.ρu g)).comap X.ρu
  have hg : g ∈ H := Subgroup.mem_zpowers _
  choose n hn using h
  let f (y : G) : S := ⟨_, hn y⟩
  have he (x y : G) (hxy : f x = f y) : (x : G ⧸ H) = y := by
    have hu : X.ρu x / X.ρu g ^ n x = X.ρu y / X.ρu g ^ n y :=
      congrArg Subtype.val hxy
    refine QuotientGroup.eq.mpr ⟨-n x + n y, ?_⟩
    beta_reduce
    rw [map_mul, map_inv, zpow_add, zpow_neg, eq_inv_mul_iff_mul_eq,
      ← mul_assoc, ← div_eq_mul_inv, hu, div_mul_cancel]
  let := hS.fintype
  have : Finite (G ⧸ H) := Finite.of_injective (fun x => f x.out)
    (fun x y hxy => by simpa using he x.out y.out hxy)
  have : H.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  rw [← semisimple_res_iff X H]
  exact semisimple_iff_cyclic (X.comp H.subtype) ⟨g, hg⟩ (fun y => y.property)

variable {X : FRep k W}

theorem OpenKer.semisimple_iff (h : X.OpenKer) :
    X.Semisimple ↔ IsSemisimple (X.ρ (frob W)) :=
  semisimple_iff_finite_cyclic X _ h.finite_inertia_units (fun y =>
    ⟨deg y, y / frob W ^ deg y, (mem_inertia W).mpr (by simp), by simp⟩)

theorem OpenKer.semisimple_iff_of_deg_ne_zero (h : X.OpenKer) {g : W} (hg : deg g ≠ 0) :
    X.Semisimple ↔ IsSemisimple (X.ρ g) := by
  rw [h.semisimple_ρ_iff, or_iff_right hg, h.semisimple_iff]

theorem Semisimple.ρ_weil (hs : X.Semisimple) (h : X.OpenKer) (g : W) :
    IsSemisimple (X.ρ g) :=
  (h.semisimple_ρ_iff g).mpr (.inr (h.semisimple_iff.mp hs))

theorem OpenKer.semisimple_comp_iff (h : X.OpenKer) {W' : Type*}
    [Group W'] [TopologicalSpace W'] [WeilDegree W'] (f : W' →* W)
    (hf : Compatible f) : (X.comp f).Semisimple ↔ X.Semisimple :=
  (h.comp f hf.continuous).semisimple_iff.trans
    (h.semisimple_iff_of_deg_ne_zero ((hf.deg_pos (frob W')).mpr (by simp)).ne').symm

end OAI.NumberTheory.Langlands.FRep
