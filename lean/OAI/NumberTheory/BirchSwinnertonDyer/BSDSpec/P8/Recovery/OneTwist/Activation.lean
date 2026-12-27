module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Array

/-!
# Activation: large spectrum versus low multiplicity
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

variable {ℓ : Nat.Primes} {m : Mode} {H : Type} [Group H]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {ζ : ℂ}

/-- Many distinct eigenvalues if nontrivial. -/
def Spread (ℓ : Nat.Primes) (T : End ℂ V) : Prop :=
  T ≠ 1 → ∃ s : Finset ℂ, ℓ.val - 1 ≤ s.card ∧
    ∀ a ∈ s, T.HasEigenvalue a

lemma eigen_card_le [FiniteDimensional ℂ W] {T : End ℂ V} (f : W →ₗ[ℂ] V)
    {s : Finset ℂ} (h : ∀ a ∈ s, ∃ x, T.HasEigenvector a (f x)) :
    s.card ≤ finrank ℂ W := by
  choose x hx using fun a : s => h a a.property
  have i : LinearIndependent ℂ x := .of_comp f
    (T.eigenvectors_linearIndependent' _ Subtype.val_injective _ hx)
  simpa using i.fintype_card_le_finrank

lemma Spread.trivial [FiniteDimensional ℂ V] {T : End ℂ V}
    (h : Spread ℓ T) (d : finrank ℂ V < ℓ.val - 1) : T = 1 := by
  by_contra ne
  obtain ⟨s, size, e⟩ := h ne
  exact d.not_ge (size.trans (eigen_card_le (T := T) LinearMap.id
    (fun _ ha => (e _ ha).exists_hasEigenvector)))

/-- Constraints on the action in any subspace. -/
structure Limit (ℓ : Nat.Primes) (m : Mode) (ζ : ℂ) (T : End ℂ V) : Prop where
  prime : 2 < ℓ.val
  prim : IsPrimitiveRoot ζ ℓ.val
  pow : T ^ ℓ.val = 1
  two : m = .line → ∀ a, T.HasEigenvalue a → a = 1 ∨ a = ζ
  low : m ≠ .line → ∀ a, a ≠ 1 → finrank ℂ (T.eigenspace a) < ℓ.val - 2

lemma hasEV {T : End ℂ V} {a : ℂ} {x : V} (h : x ∈ T.eigenspace a) (n : x ≠ 0) :
    T.HasEigenvalue a := by
  intro e
  exact n (Submodule.mem_bot ℂ |>.mp (e ▸ h))

lemma Limit.sub [FiniteDimensional ℂ W] {U : End ℂ W} (h : Limit ℓ m ζ U)
    {T : End ℂ V} {f : V →ₗ[ℂ] W} (i : Injective f) (e : ∀ x, f (T x) = U (f x)) :
    Limit ℓ m ζ T := by
  have sub {a} (x) (hx : x ∈ T.eigenspace a) : f x ∈ U.eigenspace a := by
    rw [End.mem_eigenspace_iff] at hx ⊢
    rw [← e, hx, map_smul]
  refine ⟨h.prime, h.prim, ?_, fun hl a ha => ?_, fun hp a ha => ?_⟩
  · refine LinearMap.ext fun x => i ?_
    have p (n : ℕ) : f ((T^n) x) = (U^n) (f x) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', End.mul_apply, e, ih, pow_succ', End.mul_apply]
    rw [p, h.pow]; rfl
  · obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
    exact h.two hl a (hasEV (sub x hx.1) (fun z => hx.2 (i (z.trans (map_zero f).symm))))
  · refine lt_of_le_of_lt ?_ (h.low hp a ha)
    exact LinearMap.finrank_le_finrank_of_injective (f := f.restrict (fun x => sub x))
      (fun _ _ eq => Subtype.ext (i (congrArg Subtype.val eq)))

namespace Color

variable (C : Color ℓ m H)

/-- Apply a linear map to each coefficient. -/
def map (f : V →ₗ[ℂ] W) : C.Arr V →ₗ[ℂ] C.Arr W where
  toFun x := ⟨f ∘ x.val, by
    intro ha
    have hx := x.property ha
    rw [total_apply] at hx ⊢
    simp only [comp_apply, ← map_sum, hx, map_zero]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul f _ _)

lemma eval_map (f : V →ₗ[ℂ] W) (x i) :
    C.eval i (C.map f x) = f (C.eval i x) := rfl

lemma map_injective {f : V →ₗ[ℂ] W} (h : Injective f) : Injective (C.map f) :=
  fun _ _ e => C.ext_arr fun i => h (congrArg (C.eval i) e)

variable {C} {ρ : Representation ℂ H V} {t : H}

structure Suitable (C : Color ℓ m H) (ρ : Representation ℂ H V) (t : H) : Prop where
  spread : Spread ℓ (ρ t)
  small : m = .line → ℓ.val ≤ 3 → ρ t = 1
  slots : C.perm t ≠ 1 → C.Cycle t

namespace Activate

variable (lim : Limit ℓ m ζ (C.amp ρ t)) (s : C.Suitable ρ t)

include lim s

lemma line (hl : m = .line) : ρ t = 1 := by
  by_cases h : ℓ.val ≤ 3
  · exact s.small hl h
  by_contra ne
  obtain ⟨S, size, spec⟩ := s.spread ne
  have sub : S ⊆ {1 / C.weight t, ζ / C.weight t} := by
    intro a ha
    obtain ⟨v, hv⟩ := (spec a ha).exists_hasEigenvector
    obtain ⟨x, hx⟩ := C.eval_surjective C.base v
    simp only [Finset.mem_insert, Finset.mem_singleton, eq_div_iff (nz _ _)]
    apply lim.two hl
    apply hasEV (x := x)
    · rw [End.mem_eigenspace_iff]
      have u := C.at_amp ρ t x C.base
      rw [C.trivial_perm hl, Equiv.Perm.one_apply] at u
      apply (C.eval_bijective hl C.base).1
      rw [u, map_smul, hx, hv.apply_eq_smul, smul_smul, mul_comm]
    · intro z; rw [z, map_zero] at hx; exact hv.2 hx.symm
  have d := size.trans ((Finset.card_le_card sub).trans (Finset.card_insert_le _ _))
  rw [Finset.card_singleton] at d; omega

variable [FiniteDimensional ℂ V]

lemma fixed (hp : m ≠ .line) (h : C.perm t = 1) : ρ t = 1 := by
  by_contra ne
  have e (x i) : C.eval i (C.amp ρ t x) = ρ t (C.eval i x) := by
    simpa only [h, Equiv.Perm.one_apply, C.plain hp, one_smul] using C.at_amp ρ t x i
  obtain ⟨S, size, spec⟩ := s.spread ne
  obtain ⟨a,ha,na⟩ : ∃ a ∈ S, a ≠ 1 := by
    by_contra! sub
    have b : S.card ≤ 1 := Finset.card_le_one.mpr fun _ u _ v => (sub _ u).trans (sub _ v).symm
    have := lim.prime; omega
  obtain ⟨v, hv⟩ := (spec a ha).exists_hasEigenvector
  let f := C.map (LinearMap.toSpanSingleton ℂ V v)
  have inj : Injective f := C.map_injective (fun _ _ h' => (smul_left_inj hv.2).mp h')
  have r : ∀ y, f y ∈ End.eigenspace (C.amp ρ t) a := by
    intro y
    exact End.mem_eigenspace_iff.mpr (C.ext_arr fun i => by
      rw [e, map_smul]
      change ρ t (C.eval i y • v) = a • C.eval i y • v
      rw [map_smul, hv.apply_eq_smul, smul_comm])
  have d := lt_of_le_of_lt (LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ r)
    (fun _ _ h' => inj (congrArg Subtype.val h'))) (lim.low hp a na)
  rw [finrank_arr, finrank_self, mul_one] at d
  have := le_degree ℓ hp
  omega

lemma pairs (hp : m ≠ .line) (cy : C.Cycle t) : ρ t = 1 := by
  have pow (v) : ρ (t ^ ℓ.val) v = v := by
    obtain ⟨x, rfl⟩ := C.eval_surjective C.base v
    have a := C.at_amp ρ (t ^ ℓ.val) x C.base
    rw [cy.pow, C.plain hp, one_smul, map_pow, lim.pow] at a
    exact a.symm
  by_contra ne
  obtain ⟨S, size, spec⟩ := s.spread ne
  let f := C.eval C.base ∘ₗ (End.eigenspace (C.amp ρ t) ζ).subtype
  have d : (S.erase ζ).card < ℓ.val - 2 := by
    refine lt_of_le_of_lt (eigen_card_le (W := End.eigenspace (C.amp ρ t) ζ) (T := ρ t) f ?_)
      (lim.low hp _ (lim.prim.ne_one ℓ.prop.one_lt))
    intro a ha
    obtain ⟨na, ma⟩ := Finset.mem_erase.mp ha
    obtain ⟨v, hv⟩ := (spec a ma).exists_hasEigenvector
    have p : a ^ ℓ.val = 1 := (smul_left_inj hv.2).mp
      (by rw [← eigen_pow hv.1, pow, one_smul])
    obtain ⟨x, hx, vx⟩ := cy.pair hp lim.prim p na hv.1
    exact ⟨⟨x, hx⟩, show End.HasEigenvector _ _ (C.eval C.base x) from vx.symm ▸ hv⟩

  have z : S.card - 1 ≤ (S.erase ζ).card := Finset.pred_card_le_card_erase
  omega

lemma trivial : ρ t = 1 := by
  by_cases hl : m = .line
  · exact line lim s hl
  by_cases h : C.perm t = 1
  · exact fixed lim s hl h
  · exact pairs lim s hl (s.slots h)

lemma live [Nontrivial V] (n : C.amp ρ t ≠ 1) : C.Live ρ t ζ := by
  have u := trivial lim s
  have rule (w : C.weight t = 1) : C.perm t ≠ 1 := by
    intro p
    apply n
    rw [← map_one (C.amp ρ)]
    exact C.amp_eq ρ (by rw [w,map_one]) (by rw [p,map_one]) (by rw [u,map_one])
  by_cases hl : m = .line
  · refine ⟨⟨lim.prim, C.line_cycle hl _, fun _ => ?_⟩, u⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : C.Arr V)
    exact (lim.two hl _ (hasEV (End.mem_eigenspace_iff.mpr (C.scalar ρ hl u x)) hx)).resolve_left
      (fun w => rule w (C.trivial_perm hl _))
  · exact ⟨⟨lim.prim, s.slots (rule (C.plain hl t)), fun h => (hl h).elim⟩, u⟩

end Activate
end Color

/-! ### Single-block calculations -/

variable {D : Type} [Group D] {φ : H →* D} {ρ : Representation ℂ H V}

variable (φ ρ) in
def read : coindV φ ρ →ₗ[ℂ] V := LinearMap.proj 1 ∘ₗ (coindV φ ρ).subtype

lemma image_val (x : coindV φ ρ) (g) : x.val (φ g) = ρ g (read φ ρ x) :=
  (by simpa only [mul_one] using x.property g 1 :
    x.val (φ g) = ρ g (x.val 1))

lemma read_act (g) (x : coindV φ ρ) :
    read φ ρ (coind φ ρ (φ g) x) = ρ g (read φ ρ x) := by
  change x.val (1 * _) = _
  rw [one_mul, image_val]

def Here (x : coindV φ ρ) : Prop := ∀ g ∉ φ.range, x.val g = 0

lemma Here.eq_of {x y : coindV φ ρ} (hx : Here x) (hy : Here y)
    (e : read φ ρ x = read φ ρ y) : x = y := by
  refine Subtype.ext (funext fun g => ?_)
  by_cases h : g ∈ φ.range
  · obtain ⟨g, rfl⟩ := h
    rw [image_val, image_val, e]
  · rw [hx _ h, hy _ h]

lemma Here.zero {x : coindV φ ρ} (hx : Here x) (e : read φ ρ x = 0) : x = 0 :=
  hx.eq_of (fun _ _ => rfl) (by rw [e, map_zero])

lemma Here.act {x : coindV φ ρ} (hx : Here x) (g) : Here (coind φ ρ (φ g) x) :=
  fun _ h => hx _ (fun k => h (by
    simpa using φ.range.mul_mem k (φ.range.inv_mem ⟨g, rfl⟩)))

lemma Here.separate {x : coindV φ ρ} {g} (hx : Here x) (n : x ≠ 0)
    (h : Here (coind φ ρ g x)) : g ∈ φ.range := by
  by_contra out
  apply n (hx.zero ?_)
  have a := h g⁻¹ (by simpa using out)
  rwa [coind_apply_apply, inv_mul_cancel] at a

variable (ρ) in
lemma single_exists (i : Injective φ) :
    ∃ f : V →ₗ[ℂ] coindV φ ρ, ∀ x, Here (f x) ∧ read φ ρ (f x) = x := by
  let e g := if h : ∃ k, φ k = g then ρ h.choose else 0
  have yes (k) : e (φ k) = ρ k := by
    have a : ∃ t, φ t = φ k := ⟨k,rfl⟩
    unfold e; rw [_root_.dite_eq_left a, i a.choose_spec]
  have off (g) (out : g ∉ φ.range) : e g = 0 := _root_.dite_eq_right out
  have ok (x) : LinearMap.pi e x ∈ coindV φ ρ := by
    intro k g
    change e _ x = ρ k (e g x)
    by_cases h : g ∈ φ.range
    · obtain ⟨g,rfl⟩ := h; rw [← map_mul, yes, yes, map_mul]; rfl
    · have u : φ k * g ∉ φ.range := fun m => h (by
        simpa using φ.range.mul_mem (φ.range.inv_mem ⟨k,rfl⟩) m)
      rw [off _ h, off _ u, LinearMap.zero_apply, map_zero]

  refine ⟨(LinearMap.pi e).codRestrict _ ok, fun x => ⟨fun g h => ?_, ?_⟩⟩
  · change e g x = 0; rw [off g h]; rfl
  · change e 1 x = x
    rw [← map_one φ, yes, map_one]; rfl

variable (ρ) (i : Injective φ)

def single : V →ₗ[ℂ] coindV φ ρ := (single_exists ρ i).choose

lemma single_here (v) : Here (single ρ i v) := ((single_exists ρ i).choose_spec v).1
lemma read_single (v) : read φ ρ (single ρ i v) = v := ((single_exists ρ i).choose_spec v).2
lemma single_inj : Injective (single ρ i) := (show LeftInverse _ _ from read_single ρ i).injective

lemma single_act (g) (v) :
    single ρ i (ρ g v) = coind φ ρ (φ g) (single ρ i v) :=
  (single_here ρ i _).eq_of ((single_here ρ i _).act g)
    (by rw [read_single, read_act, read_single])

lemma single_eigen {a : ℂ} {t : H} {x : V} (hx : x ∈ End.eigenspace (ρ t) a) :
    single ρ i x ∈ End.eigenspace (coind φ ρ (φ t)) a := by
  rw [End.mem_eigenspace_iff] at *
  rw [← single_act, hx, map_smul]

variable {ρ}
lemma read_eigen {a : ℂ} {t : H} {x : coindV φ ρ}
    (hx : x ∈ End.eigenspace (coind φ ρ (φ t)) a) :
    read φ ρ x ∈ End.eigenspace (ρ t) a := by
  rw [End.mem_eigenspace_iff] at *
  rw [← read_act, hx, map_smul]

/-! ### Ruling out moving cosets -/

lemma orbit_pow {S : Subgroup D} {x : D} (h : x ^ ℓ.val ∈ S) (n : x ∉ S)
    (k : ℕ) (hk : 0 < k) (lt : k < ℓ) : x ^ k ∉ S := by
  intro e
  apply n
  have c := ℓ.prop.coprime_iff_not_dvd.mpr (fun d => lt.not_ge (Nat.le_of_dvd hk d))
  nth_rw 1 [← zpow_one x]
  rw [show (1 : ℤ) = (ℓ.val.gcd k : ℕ) by rw [c.gcd_eq_one]; rfl,
    Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  exact S.mul_mem (S.zpow_mem h _) (S.zpow_mem e _)

include i in
lemma Limit.in_block [φ.range.FiniteIndex] [FiniteDimensional ℂ V] [Nontrivial V]
    {τ : D} (lim : Limit ℓ m ζ (coind φ ρ τ)) (size : degree ℓ m ≤ finrank ℂ V) :
    τ ∈ φ.range := by
  by_contra out
  obtain ⟨v, nv⟩ := exists_ne (0 : V)
  have p : τ ^ ℓ.val ∈ φ.range := by
    refine (single_here ρ i v).separate (fun z => nv (single_inj ρ i ?_)) ?_
    · rw [z, map_zero]
    · rw [map_pow, lim.pow]; exact single_here ρ i v

  have key (a) (ha : IsPrimitiveRoot a ℓ.val) (v : V) :
      ∃ x ∈ End.eigenspace (coind φ ρ τ) a, read φ ρ x = v := by
    refine ⟨orbitVec _ _ _ (single ρ i v), orbitVec_eigen ha (by rw [lim.pow]; rfl), ?_⟩
    rw [orbitVec_at, read_single]
    intro k hk lt
    rw [← map_pow]
    change (single ρ i v).val (1 * _) = 0
    rw [one_mul]
    exact single_here ρ i v _ (orbit_pow p out k hk lt)
  by_cases hl : m = .line
  · obtain ⟨x, hx, vx⟩ := key _ lim.prim.inv v
    have e := lim.two hl _ (hasEV hx (fun z => nv (vx.symm.trans (by rw [z,map_zero]))))
    have r := e.resolve_left (lim.prim.inv.ne_one ℓ.prop.one_lt)
    have a := mul_inv_cancel₀ (lim.prim.ne_zero ℓ.prop.pos.ne')
    rw [r, ← sq] at a
    exact lim.prime.not_ge (Nat.le_of_dvd (by decide) (lim.prim.dvd_of_pow_eq_one _ a))
  · have sur : Surjective (read φ ρ ∘ₗ (End.eigenspace (coind φ ρ τ) ζ).subtype) := by
      intro y
      obtain ⟨x,hx,xy⟩ := key _ lim.prim y
      exact ⟨⟨x,hx⟩,xy⟩
    exact (lim.low hl _ (lim.prim.ne_one ℓ.prop.one_lt)).not_ge ((Nat.sub_le_sub_left (by decide : 1 ≤ 2) _).trans
      ((le_degree _ hl).trans (size.trans (LinearMap.finrank_le_finrank_of_surjective sur))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
