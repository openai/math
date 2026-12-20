module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Almanac
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Thermal

/-!
# Mass and obj API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Obj Raw)

variable {K S S' X Y I : Type} [Field K] [Finite X] [Finite Y]

lemma entry_ne {L : Layout S X} {T : X → K} : entry L T ≠ 0 ↔ T ≠ 0 := Raw.obj_ne

lemma line_ne (x y : S) : line K x y ≠ 0 := Raw.edge_ne _ _ _ _

lemma entry_res {L : Layout S X} {M : Layout S Y} {T : X → K} {U} :
    Obj.Res (entry L T) (entry M U) ↔ L.Res T M U := .rfl

lemma entry_mul (L : Layout S X) (M : Layout S Y) (T : X → K) (U) :
    entry (L.prod M) (tmul T U) = entry L T * entry M U := rfl

lemma entry_pow (L : Layout S X) (T : X → K) (n : ℕ) :
    entry (L.pow n) (tpow T n) = entry L T ^ n :=
  (Raw.of L T).power_obj _

lemma entry_pi [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    (L : ∀ i, Layout S (X i)) (T : ∀ i, X i → K) :
    entry (.pi L) (tpi T) = ∏ i, entry (L i) (T i) :=
  Raw.pi_obj (fun i => .of (L i) (T i))

lemma entry_map (f : S → S') (L : Layout S X) (T : X → K) :
    entry (L.map f) T = Obj.map f (entry L T) := rfl

lemma mapped_ne (f : S → S') {x : Obj K S} : Obj.map f x ≠ 0 ↔ x ≠ 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_ne, Raw.obj_ne]

lemma log_prod {M : Type*} [CommMonoidWithZero M] [Nontrivial M]
    [NoZeroDivisors M] (f : M → ℝ)
    (h : ∀ {x y}, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y)
    (s : Finset I) {x : I → M} (hx : ∀ i ∈ s, x i ≠ 0) :
    f (∏ i ∈ s, x i) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := h one_ne_zero one_ne_zero
    rw [mul_one] at this
    rw [Finset.prod_empty, Finset.sum_empty]
    linarith only [this]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hx
    rw [Finset.prod_insert hi, Finset.sum_insert hi, h hx.1 (Finset.prod_ne_zero_iff.mpr hx.2),
      ih hx.2]

section Cash

/-- Bookkeeping one noncold flavor. -/
structure Till (K : Type) [Field K] where
  σ : Arch K
  v : Flavor K
  hot : v ≠ .cold

namespace Till
variable (t : Till K)

omit [Finite X] in
def ν (T : X → K) := t.v.mass (t.v.emb t.σ ∘ T)

local notation "C" => t.v.tariff 1
local notation "ι" => t.v.emb t.σ

lemma coeff : (C).c ≤ 1 := by
  rw [t.v.c]; split <;> simp

lemma mass {T : X → K} (hT : T ≠ 0) : (C).mass (ι ∘ T) = ↑(t.ν T) := by
  have k : t.v.k = 1 := by obtain ⟨_,v,h⟩ := t; cases v; exact (h rfl).elim; rfl; rfl
  rw [t.v.tariff_mass _ (lift_ne _ hT), k]
  simp [ν]

lemma cap {T : X → K} {b : ℝ} (h : T ≠ 0 → t.ν T ≤ b) :
    (C).mass (ι ∘ T) ≤ ↑b := by
  by_cases hT : T = 0
  · simp [hT]
  rw [t.mass hT]; exact WithBot.coe_le_coe.mpr (h hT)

omit [Finite X] in
lemma zero : t.ν (0 : X → K) = 0 := by simp [ν, t.v.mass_zero]

lemma ν_tmul {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    t.ν (tmul T U) = t.ν T + t.ν U := by
  rw [← WithBot.coe_eq_coe, ← t.mass (OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero hT hU), WithBot.coe_add,
    ← t.mass hT, ← t.mass hU,
    show ι ∘ tmul T U = tmul (ι ∘ T) (ι ∘ U) from funext fun _ => map_mul ..]
  exact (C).mass_tmul ..

lemma equiv (e : X ≃ Y) (T : Y → K) : t.ν (T ∘ e) = t.ν T := by
  by_cases hT : T = 0
  · rw [hT]; exact (t.zero (X := X)).trans t.zero.symm
  have he : T ∘ e ≠ 0 := fun h => hT (funext fun y => by simpa using congrFun h (e.symm y))
  rw [← WithBot.coe_eq_coe, ← t.mass hT, ← t.mass he]
  exact (C).mass_equiv e (ι ∘ T)

def cost : Obj K S → ℝ :=
  Quotient.lift (fun r => t.ν r.val) (by
    rintro r s (⟨e,-,eq⟩|⟨hr,hs⟩)
    · rw [show r.val = s.val ∘ e from funext eq, t.equiv]
    · rw [hr,hs,t.zero,t.zero])

lemma cost_entry (L : Layout S X) (T) : t.cost (entry L T) = t.ν T := rfl

lemma mul {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0) :
    t.cost (x*y) = t.cost x + t.cost y := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  exact t.ν_tmul (Raw.obj_ne.mp hx) (Raw.obj_ne.mp hy)

lemma ν_tpi [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {T : ∀ i, X i → K} (hT : ∀ i, T i ≠ 0) :
    t.ν (tpi T) = ∑ i, t.ν (T i) := by
  let L (i) := Layout.atom () (X i)
  rw [← t.cost_entry (.pi L), entry_pi, log_prod t.cost t.mul _
    (fun i _ => entry_ne.mpr (hT i))]
  rfl

lemma sum [Fintype I] (T : I → X → K) (hne : ∑ i, T i ≠ 0)
    {b : ℝ} (h : ∀ i, T i ≠ 0 → t.ν (T i) ≤ b) :
    t.ν (∑ i, T i) ≤ b + Real.log (Nat.card I) := by
  rw [← WithBot.coe_le_coe, ← t.mass hne,
    show ι ∘ (∑ i, T i) = ∑ i, (ι ∘ T i) by ext; simp,
    ← one_mul (Real.log _), WithBot.coe_add, Nat.card_eq_fintype_card]
  exact (t.v.mass_sum ..).trans ((OAI.NumberTheory.HeckeWeil.T.soft_mono_width (C).c_nonneg t.coeff _).trans
    (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card zero_le_one fun i => t.cap (h i)))

lemma ones [Nonempty X] :
    t.ν (1 : X → K) ≤ Real.log (Nat.card X) := by
  let := Fintype.ofFinite X
  rw [← WithBot.coe_le_coe, ← t.mass one_ne_zero, OAI.NumberTheory.HeckeWeil.T.Tariff.mass_eq]
  simpa [Nat.card_eq_fintype_card, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const] using
    OAI.NumberTheory.HeckeWeil.T.soft_mono_width (C).c_nonneg t.coeff (fun x : X => (C).scalar (ι 1))

lemma cut {T U : X → K} (hT : T ≠ 0) (e : ∀ x, T x ≠ 0 → T x = U x) :
    t.ν T ≤ t.ν U := by
  let := Fintype.ofFinite X
  rw [← WithBot.coe_le_coe, ← t.mass hT]
  refine le_trans ?_ (t.cap (fun (_ : U ≠ 0) => le_rfl))
  rw [OAI.NumberTheory.HeckeWeil.T.Tariff.mass_eq, OAI.NumberTheory.HeckeWeil.T.Tariff.mass_eq]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono (C).c_nonneg fun x => ?_
  by_cases hx : T x = 0
  · simp [hx]
  · simp [e x hx]

end Till

end Cash

end OAI.NumberTheory.BSD.RADCOM.TPM
