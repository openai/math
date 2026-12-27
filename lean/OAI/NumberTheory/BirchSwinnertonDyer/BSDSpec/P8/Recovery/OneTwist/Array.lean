module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Color

/-!
# Twisted representation as an array
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

variable {ℓ : Nat.Primes} {m : Mode} {H : Type} [Group H]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {ζ : ℂ}
lemma eigen_pow {ρ : Representation ℂ H V} {t : H} {v : V}
    (hv : v ∈ End.eigenspace (ρ t) ζ) (k : ℕ) :
    ρ (t ^ k) v = ζ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, End.mul_apply, End.mem_eigenspace_iff.mp hv, map_smul, ih,
      smul_smul, pow_succ']

namespace Color
variable (C : Color ℓ m H) (ρ : Representation ℂ H V)

/-- Array representation without any augmentation condition. -/
def full : Representation ℂ H (C.S → V) where
  toFun g := LinearMap.pi fun i => (ρ.twist C.weight g) ∘ₗ LinearMap.proj ((C.perm g).symm i)
  map_one' := LinearMap.ext fun x => funext fun i => by
    change ρ.twist C.weight 1 (x ((C.perm 1).symm i)) = x i
    rw [map_one, map_one]; rfl
  map_mul' g k := LinearMap.ext fun x => funext fun i => by
    change ρ.twist C.weight (g*k) (x ((C.perm _).symm i)) = _
    rw [map_mul, map_mul]; rfl

lemma full_apply (g : H) (x) (i) :
    C.full ρ g x i = C.weight g • ρ g (x ((C.perm g).symm i)) := rfl

lemma at_full (g : H) (x) (i) :
    C.full ρ g x (C.perm g i) = C.weight g • ρ g (x i) := by
  rw [full_apply, Equiv.symm_apply_apply]

def total : (C.S → V) →ₗ[ℂ] V := ∑ i, LinearMap.proj i

lemma total_apply (x : C.S → V) : C.total x = ∑ i, x i := by
  simp [total, LinearMap.sum_apply]

lemma total_single (i) (v : V) : C.total (Pi.single i v) = v := by
  simp [total_apply, Pi.single_apply]

lemma total_full (g : H) (x) : C.total (C.full ρ g x) = C.weight g • ρ g (C.total x) := by
  rw [total_apply, total_apply, ← Equiv.sum_comp (C.perm g)]
  simp only [at_full, map_sum, Finset.smul_sum]

variable (V) in
def Arr : Submodule ℂ (C.S → V) where
  carrier := { x | m = .aug → C.total x = 0 }
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy h := by rw [map_add, hx h, hy h, add_zero]
  smul_mem' a x hx h := by rw [map_smul, hx h, smul_zero]

def amp : Representation ℂ H (C.Arr V) where
  toFun g := (C.full ρ g).restrict (fun x hx h => by
    rw [total_full, hx h, map_zero, smul_zero])
  map_one' := LinearMap.ext fun x => Subtype.ext (by change C.full ρ 1 x = x; rw [map_one]; rfl)
  map_mul' g k := LinearMap.ext fun x => Subtype.ext (by
    change C.full ρ (g*k) x = C.full ρ g (C.full ρ k x); rw [map_mul]; rfl)

lemma finrank_arr [FiniteDimensional ℂ V] :
    finrank ℂ (C.Arr V) = degree ℓ m * finrank ℂ V := by
  by_cases ha : m = .aug
  · have e : C.Arr V = LinearMap.ker C.total :=
      Submodule.ext fun _ => ⟨fun h => h ha, fun h _ => h⟩

    have r : LinearMap.range (C.total (V := V)) = ⊤ :=
      LinearMap.range_eq_top.mpr fun v => ⟨_, C.total_single C.base v⟩
    have d := LinearMap.finrank_range_add_finrank_ker (C.total (V := V))
    rw [r, ← e, finrank_top, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, C.card] at d
    rw [degree, _root_.ite_eq_left ha, Nat.sub_mul, one_mul]; omega
  · have e : C.Arr V = ⊤ := top_unique fun _ _ he => (ha he).elim
    rw [e, finrank_top, finrank_pi_fintype]
    simp [C.card, degree, ha]

def eval (i : C.S) : C.Arr V →ₗ[ℂ] V := LinearMap.proj i ∘ₗ (C.Arr V).subtype

lemma at_amp (g : H) (x) (i) :
    C.eval (C.perm g i) (C.amp ρ g x) = C.weight g • ρ g (C.eval i x) := C.at_full ρ g x i

lemma ext_arr {x y : C.Arr V} (h : ∀ i, C.eval i x = C.eval i y) : x = y :=
  Subtype.ext (funext h)

def diff (i j : C.S) (v : V) : C.Arr V :=
  ⟨Pi.single i v - Pi.single j v, fun _ => by rw [map_sub, total_single, total_single, sub_self]⟩

lemma diff_eq {i j} (ne : i ≠ j) (v : V) : C.eval i (C.diff i j v) = v := by
  change (Pi.single i v : C.S → V) i - (Pi.single j v : C.S → V) i = v
  simp [ne]

lemma eval_surjective (i) : Surjective (C.eval (V := V) i) := by
  intro v
  by_cases hl : m = .line
  · exact ⟨⟨fun _ => v, fun h => by simp [hl] at h⟩, rfl⟩
  · have : Nontrivial C.S := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [C.card' hl]; exact ℓ.prop.one_lt)
    obtain ⟨j, h⟩ := exists_ne i
    exact ⟨_, C.diff_eq h.symm v⟩

instance [Nontrivial V] : Nontrivial (C.Arr V) := (C.eval_surjective C.base).nontrivial

lemma eval_injective [Nontrivial V] {i j : C.S}
    (h : ∀ x : C.Arr V, C.eval i x = C.eval j x) : i = j := by
  by_contra ne
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have e := h (C.diff i j v)
  rw [diff_eq _ ne] at e
  change v = (Pi.single i v : C.S → V) j - (Pi.single j v : C.S → V) j at e
  have z : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    simpa [Ne.symm ne, ← eq_neg_iff_add_eq_zero] using e
  exact hv ((smul_eq_zero.mp z).resolve_left (by norm_num))

lemma eval_bijective (hl : m = .line) (i) : Bijective (C.eval (V := V) i) :=
  ⟨fun _ _ e => C.ext_arr fun j => (C.lone hl).elim i j ▸ e, C.eval_surjective i⟩

lemma amp_eq {g k} (hw : C.weight g = C.weight k) (hp : C.perm g = C.perm k)
    (hv : ρ g = ρ k) : C.amp ρ g = C.amp ρ k := by
  refine LinearMap.ext fun x => C.ext_arr fun i => ?_
  obtain ⟨i, rfl⟩ := (C.perm g).surjective i
  rw [at_amp, hp, at_amp, hw, hv]

lemma perm_eq [Nontrivial V] {g k} (hw : C.weight g = C.weight k) (hv : ρ g = ρ k)
    (ha : C.amp ρ g = C.amp ρ k) : C.perm g = C.perm k := by
  refine Equiv.ext fun i => C.eval_injective (V := V) fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, C.amp ρ g y = x :=
    ⟨C.amp ρ (g⁻¹) x, by rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
  rw [at_amp, ha, at_amp, hw, hv]

lemma scalar (hl : m = .line) {g} (hv : ρ g = 1) (x) :
    C.amp ρ g x = C.weight g • x := by
  refine C.ext_arr fun i => ?_
  obtain ⟨i, rfl⟩ := (C.perm g).surjective i
  rw [at_amp, hv, map_smul, C.trivial_perm hl]
  rfl

variable {C ρ} {t : H}

lemma Cycle.pair (h : C.Cycle t) (hp : m ≠ .line) (hz : IsPrimitiveRoot ζ ℓ.val)
    {α : ℂ} (ha : α ^ ℓ.val = 1) (ne : α ≠ ζ) {v}
    (hv : v ∈ End.eigenspace (ρ t) α) :
    ∃ x ∈ End.eigenspace (C.amp ρ t) ζ, C.eval C.base x = v := by
  have pow := eigen_pow hv
  let y : C.S → V := Pi.single C.base v
  have hy : (C.full ρ t ^ ℓ.val) y = y := by
    funext i
    rw [← map_pow, full_apply, h.pow, C.plain hp, one_smul]
    change ρ _ (y i) = y i
    by_cases hi : i = C.base
    · rw [show y i = v by simp [y, hi], pow, ha, one_smul]
    · simp [y, hi]
  let x := orbitVec ℓ (C.full ρ t) ζ y
  have sum : C.total x = 0 := by
    refine orbitVec_zero _ (fun k => ?_) hz ha ne
    rw [← map_pow, total_full, total_single, pow, C.plain hp, one_smul]

  refine ⟨⟨x, fun _ => sum⟩, End.mem_eigenspace_iff.mpr
    (Subtype.ext (End.mem_eigenspace_iff.mp (orbitVec_eigen hz hy))), ?_⟩
  change (LinearMap.proj C.base : (C.S → V) →ₗ[ℂ] V) x = v
  unfold x
  rw [orbitVec_at]
  · simp [y]
  intro k hk lt
  have out : (C.perm (t ^ k)).symm C.base ≠ C.base := by
    rw [Ne, Equiv.symm_apply_eq]
    intro e
    have r := (h.ne hp k 0).mp (by rw [← e, pow_zero, map_one]; rfl)
    rw [Nat.modEq_zero_iff_dvd] at r
    exact lt.not_ge (Nat.le_of_dvd hk r)
  rw [LinearMap.proj_apply, ← map_pow, full_apply]
  simp [-map_pow, y, out]

variable (C ρ) in
structure Live (t : H) (ζ : ℂ) : Prop extends C.Active t ζ where
  coeff : ρ t = 1

namespace Live
variable (h : C.Live ρ t ζ)
include h

lemma pow : C.amp ρ (t ^ ℓ.val) = 1 := by
  have w : C.weight (t ^ ℓ.val) = 1 := by
    by_cases hl : m = .line
    · rw [map_pow, h.line hl, h.prim.pow_eq_one]
    · rw [C.plain hl]
  rw [← map_one (C.amp ρ)]
  apply amp_eq
  · rw [w, map_one]
  · rw [h.cycle.pow, map_one]
  · rw [map_one, map_pow, h.coeff, one_pow]

lemma scalar (hl : m = .line) (x) : C.amp ρ t x = ζ • x := by
  rw [C.scalar ρ hl h.coeff, h.line hl]

lemma det {x : C.Arr V} {μ : ℂ} (hx : x ∈ End.eigenspace (C.amp ρ t) μ)
    (v : C.eval C.base x = 0) : x = 0 := by
  by_cases m0 : μ = 0
  · have a := End.mem_eigenspace_iff.mp hx
    rw [m0, zero_smul] at a
    have e := congrArg (C.amp ρ t⁻¹) a
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at e
    exact e
  refine C.ext_arr fun i => ?_
  obtain ⟨n, rfl⟩ := h.cycle.trans i
  have a := C.at_amp ρ (t ^ n) x C.base
  rw [eigen_pow hx, map_smul, v, map_zero, smul_zero, smul_eq_zero] at a
  rw [map_zero]
  exact a.resolve_left (pow_ne_zero _ m0)

lemma onto (v : V) : ∃ x ∈ End.eigenspace (C.amp ρ t) ζ, C.eval C.base x = v := by
  by_cases hl : m = .line
  · obtain ⟨x, hx⟩ := C.eval_surjective C.base v
    exact ⟨x, End.mem_eigenspace_iff.mpr (h.scalar hl x), hx⟩
  exact h.cycle.pair hl h.prim (one_pow _) (Ne.symm (h.prim.ne_one ℓ.prop.one_lt))
    (End.mem_eigenspace_iff.mpr (by rw [one_smul, h.coeff]; rfl))

lemma comm {g} {χ} (r : C.Realizes χ) : Commute (C.amp ρ g) (C.amp ρ t) := by
  have k := r.of_eq (g := g*t) (k := t*g) (by rw [map_mul, map_mul, mul_comm])
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  exact C.amp_eq ρ k.1 k.2 (by rw [map_mul, map_mul, h.coeff, one_mul, mul_one])

lemma recover [Nontrivial V] (c : ∀ g, Commute (C.amp ρ g) (C.amp ρ t)) :
    ∃ ψ, C.Realizes ψ ∧ ψ t = ζ := by
  apply h.toActive.recover
  intro g
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  apply C.perm_eq ρ
  · rw [map_mul, map_mul, mul_comm]
  · rw [map_mul, map_mul, h.coeff, one_mul, mul_one]
  · rw [map_mul, map_mul, (c g).eq]

lemma transport {χ} (r : C.Realizes χ) (hz : χ t = ζ) (g)
    {x} (hx : x ∈ End.eigenspace (C.amp ρ t) ζ) :
    C.eval C.base (C.amp ρ g x) = ρ.twist χ g (C.eval C.base x) := by
  obtain ⟨n, e⟩ := h.cycle.trans ((C.perm g).symm C.base)
  have k : C.perm (g * t ^ n) C.base = C.base := by rw [map_mul, Equiv.Perm.mul_apply,
    e, Equiv.apply_symm_apply]
  have w : C.weight (g * t ^ n) = χ (g * t ^ n) := by
    by_cases hl : m = .line
    · rw [r.line hl]
    · rw [C.plain hl, (r.cut hl _).mp k]
  have a := C.at_amp ρ (g * t ^ n) x C.base
  rw [k, w, map_mul, End.mul_apply, eigen_pow hx, map_smul, map_smul, map_mul, map_pow,
    hz, map_mul, map_pow, h.coeff, one_pow, mul_one, mul_comm, mul_smul] at a
  exact smul_right_injective _ (pow_ne_zero _ (h.prim.ne_zero ℓ.prop.pos.ne')) a

end Live

/-- Everything for lines; the augmentation part otherwise. -/
def accent (C : Color ℓ m H) (V : Type) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (C.Arr V) where
  carrier := { x : C.Arr V | m ≠ .line → C.total x.val = 0 }
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy hp := by
    change C.total (x.val + y.val) = 0
    rw [map_add, hx hp, hy hp, add_zero]
  smul_mem' a x hx hp := by
    change C.total (a • x.val) = 0
    rw [map_smul, hx hp, smul_zero]

lemma accent_amp (g) {x : C.Arr V} (hx : x ∈ C.accent V) :
    C.amp ρ g x ∈ C.accent V := by
  intro hp
  change C.total (C.full ρ g x.val) = 0
  rw [total_full, hx hp, map_zero, smul_zero]

lemma Live.fixed (h : C.Live ρ t ζ) {x : C.Arr V} (hx : x ∈ C.accent V)
    (e : C.amp ρ t x = x) : x = 0 := by
  by_cases hl : m = .line
  · rw [h.scalar hl] at e
    by_contra nx
    exact h.prim.ne_one ℓ.prop.one_lt ((smul_left_inj nx).mp (e.trans (one_smul ℂ _).symm))
  have he : x ∈ End.eigenspace (C.amp ρ t) 1 := End.mem_eigenspace_iff.mpr
    (by rw [e, one_smul])
  have c (i) : x.val i = x.val C.base := by
    obtain ⟨n, rfl⟩ := h.cycle.trans i
    have a := C.at_amp ρ (t ^ n) x C.base
    rw [eigen_pow he, one_pow, one_smul, C.plain hl, one_smul, map_pow ρ, h.coeff, one_pow] at a
    exact a

  have a : (Fintype.card C.S : ℂ) • x.val C.base = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
    refine (Finset.sum_congr rfl (fun i _ => (c i).symm)).trans ?_
    rw [← total_apply]
    exact hx hl
  have z := (smul_eq_zero.mp a).resolve_left (by exact_mod_cast (Fintype.card_pos (α := C.S)).ne')
  exact Subtype.ext (funext fun i => (c i).trans z)

lemma onto_motion [FiniteDimensional ℂ V] {U : Submodule ℂ V} {T : End ℂ V}
    (le : LinearMap.range (1 - T) ≤ U)
    (det : ∀ x ∈ U, T x = x → x = 0) :
    LinearMap.range (1 - T) = U := by
  refine le_antisymm le ?_
  let f : End ℂ U := (1 - T).restrict (fun x _ => le ⟨x, rfl⟩)
  have i : Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x e => ?_
    have e' := congrArg Subtype.val e
    change x.val - T x.val = 0 at e'
    exact Subtype.ext (det _ x.property (sub_eq_zero.mp e').symm)
  intro x hx
  obtain ⟨y, e⟩ := LinearMap.surjective_of_injective i ⟨x,hx⟩
  exact ⟨y.val, congrArg Subtype.val e⟩

lemma Live.accent [FiniteDimensional ℂ V] (h : C.Live ρ t ζ) :
    LinearMap.range (1 - C.amp ρ t) = C.accent V := by
  apply onto_motion
  · rintro _ ⟨x, rfl⟩ hp
    change C.total (x.val - C.full ρ t x.val) = 0
    rw [map_sub, total_full, C.plain hp, h.coeff, one_smul, End.one_apply, sub_self]
  exact fun _ => h.fixed

end Color
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
