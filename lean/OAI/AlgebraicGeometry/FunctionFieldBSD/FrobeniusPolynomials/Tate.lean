module

public import OAI.NumberTheory.Transcendence.Deep.ATower.Rat
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateBasis

/-!
# Tate modules in tower notation

We write `Tate.tower G ℓ` for the adic tower of the `ℓ^n` torsion of an abelian group `G`
(`OAI.NumberTheory.Transcendence.Modularity.TateModule.torsion G (ℓ^n)`), `Tate.T G ℓ` for its limit and
`Tate.V G ℓ` for its rational limit. The limit identifies with the explicit seed Tate
module via `Tate.limEquiv`.

Includes the criterion for finiteness of the primary torsion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tate

open Function
open OAI.NumberTheory.Transcendence.Deep OAI.NumberTheory.Transcendence.Modularity TateModule
open scoped TensorProduct

variable (G : Type*) [AddCommGroup G]
variable {H J : Type*} [AddCommGroup H] [AddCommGroup J]
variable (ℓ : ℕ) [Fact ℓ.Prime]

def down {n m : ℕ} (h : n ≤ m) : torsion G (ℓ^m) →+ torsion G (ℓ^n) where
  toFun x := ⟨ℓ^(m-n) • x.1, by
    rw [mem_torsion, ← mul_smul, ← pow_add, Nat.add_sub_of_le h]
    exact x.2⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add ..)

/-- Tower of `ℓ^n` torsion, with transition maps multiplication by powers of `ℓ`.
Like `etTowerX` etc this is an abbrev; `simp` may project e.g. `.map` to `down`,
so prefer `rw` with the tower API before simplifying.
-/
abbrev tower : ATower ℓ where
  X n := torsion G (ℓ^n)
  kill _ x := Subtype.ext x.2
  moduleInst _ := torsionModule (fun x => Subtype.ext x.2)
  map := down G ℓ
  map_self _ := Subtype.ext (by simp [down])
  map_map _ _ _ := Subtype.ext (by dsimp [down]; rw [← mul_smul, ← pow_add]; congr 2; omega)

/-- Integral Tate module. -/
abbrev T := (tower G ℓ).Lim

/-- Rational Tate module. -/
abbrev V := (tower G ℓ).Rat

omit [Fact ℓ.Prime] in
@[simp] lemma down_val {n m} (h : n ≤ m) (x : torsion G (ℓ^m)) :
    (down G ℓ h x).1 = ℓ^(m-n) • x.1 := rfl

lemma tower_map_val {n m} (h : n ≤ m) (x : tower G ℓ m) :
    ((tower G ℓ).map h x).1 = ℓ^(m-n) • x.1 := rfl

/-- Identification with the explicit sequence description. -/
def limEquiv : T G ℓ ≃ₗ[ℤ_[ℓ]] TateModule G ℓ where
  toFun x :=
    { ev := fun n => (x n).1
      ev_zero := by
        simpa only [pow_zero, one_smul] using (mem_torsion _ _).mp (x 0).2
      step := fun n => by simpa using congrArg Subtype.val (x.compat (Nat.le_succ n)) }
  invFun x :=
    { val := fun n => red n x
      compat := by
        intro n m h
        apply Subtype.ext
        change ℓ^(m-n) • x.ev m = x.ev n
        simpa only [Nat.add_sub_of_le h] using x.step_iter n (m-n) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G}

@[simp] lemma limEquiv_ev (x : T G ℓ) (n) :
    (limEquiv G ℓ x).ev n = (x n).1 := rfl

@[simp] lemma limEquiv_symm_apply (x : TateModule G ℓ) (n) :
    (limEquiv G ℓ).symm x n = red n x := rfl

def towerMap (f : G →+ H) : (tower G ℓ).Hom (tower H ℓ) where
  f n := (torMap (ℓ^n) f).toAddMonoidHom
  comm _ _ := Subtype.ext (map_nsmul f ..).symm

@[simp] lemma towerMap_f_val (f : G →+ H) (n) (x : tower G ℓ n) :
    ((towerMap ℓ f).f n x).1 = f x.1 := rfl

@[simp] lemma towerMap_id :
    towerMap ℓ (AddMonoidHom.id G) = ATower.Hom.id _ := rfl

lemma towerMap_comp (g : H →+ J) (f : G →+ H) :
    towerMap ℓ (g.comp f) = (towerMap ℓ g).comp (towerMap ℓ f) := rfl

def towerAdd : (G →+ H) →+ (tower G ℓ).Hom (tower H ℓ) where
  toFun := towerMap ℓ
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma towerAdd_apply (f : G →+ H) :
    towerAdd ℓ f = towerMap ℓ f := rfl

@[simp] lemma limEquiv_towerMap (f : G →+ H) (x : T G ℓ) :
    limEquiv H ℓ ((towerMap ℓ f).lim x) = induced ℓ f (limEquiv G ℓ x) := rfl

/-- Rational Tate module functor applied to morphisms. -/
def map : (G →+ H) →+ (V G ℓ →ₗ[ℚ_[ℓ]] V H ℓ) :=
  ATower.Hom.ratLinear.toAddMonoidHom.comp (towerAdd ℓ)

@[simp] lemma map_tmul (f : G →+ H) (q : ℚ_[ℓ]) (x : T G ℓ) :
    map ℓ f (q ⊗ₜ x) = q ⊗ₜ (towerMap ℓ f).lim x :=
  ATower.Hom.rat_tmul (towerMap ℓ f) ..

@[simp] lemma map_toRat (f : G →+ H) (x : T G ℓ) :
    map ℓ f ((tower G ℓ).toRat x) = (tower H ℓ).toRat ((towerMap ℓ f).lim x) :=
  map_tmul ℓ f 1 x

@[simp] lemma map_id :
    map ℓ (AddMonoidHom.id G) = LinearMap.id :=
  ATower.Hom.id_rat

lemma map_comp (g : H →+ J) (f : G →+ H) :
    map ℓ (g.comp f) = map ℓ g ∘ₗ map ℓ f :=
  ATower.Hom.comp_rat (towerMap ℓ g) (towerMap ℓ f)

lemma map_comm {K : Type*} [AddCommGroup K]
    {f : G →+ H} {g : H →+ J} {f' : G →+ K} {g' : K →+ J}
    (h : ∀ x, g (f x) = g' (f' x)) (x : V G ℓ) :
    map ℓ g (map ℓ f x) = map ℓ g' (map ℓ f' x) := by
  have e : g.comp f = g'.comp f' := AddMonoidHom.ext h
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← map_comp, ← map_comp, e]

def mapEnd : AddMonoid.End G →+* Module.End ℚ_[ℓ] (V G ℓ) where
  __ := map ℓ
  map_one' := map_id ℓ
  map_mul' := map_comp ℓ

@[simp] lemma mapEnd_apply (f : AddMonoid.End G) : mapEnd ℓ f = map ℓ f := rfl

variable (G)

/-- The integral module is torsion free for any group. -/
lemma torsionFree : Module.IsTorsionFree ℤ_[ℓ] (T G ℓ) := by
  have : Module.IsTorsionFree ℤ_[ℓ] (TateModule G ℓ) := by
    constructor
    intro r hr
    rw [PadicInt.unitCoeff_spec hr.ne_zero]
    exact ((Units.isUnit _).isSMulRegular _).mul (.pow _ p_injective)
  exact (limEquiv G ℓ).injective.moduleIsTorsionFree _ (limEquiv G ℓ).map_smul

open scoped nonZeroDivisors in
lemma toRat_injective : Injective (tower G ℓ).toRat := by
  have := torsionFree G ℓ
  rw [IsLocalizedModule.injective_iff_isRegular ℤ_[ℓ]⁰]
  intro c
  exact Module.IsTorsionFree.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr c.2)

lemma strict : (tower G ℓ).Strict := by
  intro n x hx
  obtain ⟨y, e⟩ := (ev_eq_zero_iff (limEquiv G ℓ x) n).mp (congrArg Subtype.val hx)
  refine ⟨(limEquiv G ℓ).symm y, (limEquiv G ℓ).injective ?_⟩
  rw [map_nsmul, LinearEquiv.apply_symm_apply, ← e]

lemma finiteT (h : Finite (torsion G ℓ)) : Module.Finite ℤ_[ℓ] (T G ℓ) := by
  have : Finite (tower G ℓ 1) := show Finite (torsion G (ℓ^1)) by rwa [pow_one]
  exact (strict G ℓ).finite

lemma finiteV (h : Finite (torsion G ℓ)) : Module.Finite ℚ_[ℓ] (V G ℓ) := by
  have := finiteT G ℓ h
  infer_instance

lemma freeT (h : Finite (torsion G ℓ)) : Module.Free ℤ_[ℓ] (T G ℓ) := by
  have := finiteT G ℓ h
  have := torsionFree G ℓ
  exact Module.free_of_finite_type_torsion_free'

lemma finite_tower (h : Finite (torsion G ℓ)) (n) : Finite (tower G ℓ n) := by
  induction n with
  | zero =>
    have s (x : tower G ℓ 0) : x = 0 := by
      have e := (tower G ℓ).kill 0 x
      rwa [pow_zero, one_smul] at e
    have : Subsingleton (tower G ℓ 0) := ⟨fun x y => (s x).trans (s y).symm⟩
    infer_instance
  | succ n ih =>
    let f := (tower G ℓ).map (Nat.le_succ n)
    have s (x : f.ker) : x.1.1 ∈ torsion G ℓ := by
      have e := congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.2)
      unfold f at e
      rw [tower_map_val, show n.succ - n = 1 by omega, pow_one] at e
      exact e
    exact f.finite_iff_finite_ker_range.mpr
      ⟨Finite.of_injective (fun x => (⟨_, s x⟩ : torsion G ℓ))
        (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : torsion G ℓ => z.1) e))),
        inferInstance⟩

/-- Finiteness criterion for primary torsion. -/
lemma finite_primary (h : Finite (torsion G ℓ)) (h0 : Subsingleton (T G ℓ)) :
    Finite (AddCommGroup.primaryComponent G ℓ) := by
  have := finite_tower G ℓ h
  obtain ⟨m, hm, stab⟩ := ATower.range_stabilizes (A := tower G ℓ) 1
  obtain _|m := m
  · omega
  have step (x : G) (hx : ℓ^(m+1) • x = 0) : ℓ^m • x = 0 := by
    obtain ⟨y, hy⟩ := stab ⟨x, hx⟩
    rw [Subsingleton.elim y 0, map_zero] at hy
    have e := congrArg Subtype.val hy.symm
    rw [tower_map_val, Nat.succ_sub_one] at e
    exact e
  have claim (n : ℕ) (x : G) (hx : ℓ^n • x = 0) : ℓ^m • x = 0 := by
    induction n generalizing x with
    | zero => rw [pow_zero, one_smul] at hx; simp [hx]
    | succ n ih => apply step; rw [pow_succ, mul_smul] at hx ⊢; exact ih _ hx
  have : AddCommGroup.primaryComponent G ℓ = torsion G (ℓ^m) :=
    AddSubgroup.ext fun x => ⟨fun ⟨n, e⟩ => claim n x e, fun e => ⟨_, e⟩⟩
  rw [this]
  exact finite_tower G ℓ h m

lemma subsingletonT (h : Subsingleton (V G ℓ)) : Subsingleton (T G ℓ) :=
  (toRat_injective G ℓ).subsingleton

lemma proj_surjective (h : Surjective (fun x : G => ℓ • x)) (n) :
    Surjective ((tower G ℓ).proj n) := by
  intro x
  obtain ⟨y, hy⟩ := red_surjective h n x
  exact ⟨(limEquiv G ℓ).symm y, hy⟩

variable {G}

lemma map_injective {f : G →+ H} (h : Injective f) : Injective (map ℓ f) :=
  (towerMap ℓ f).rat_injective fun _ _ _ e => Subtype.ext (h (congrArg Subtype.val e))

lemma map_bijective_of_tor {f : G →+ H} (h : ∀ n, Bijective (torMap (ℓ^n) f)) :
    Bijective (map ℓ f) :=
  (towerMap ℓ f).rat_bijective h

lemma map_bijective {f : G →+ H} (h : Bijective f) : Bijective (map ℓ f) := by
  apply map_bijective_of_tor
  intro n
  refine ⟨fun _ _ e => Subtype.ext (h.injective (congrArg Subtype.val e)), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := h.surjective y
  exact ⟨⟨x, h.injective (by rw [map_nsmul, map_zero]; exact hy)⟩, rfl⟩

lemma map_bijective_of_quasiInverse (f : G →+ H) (g : H →+ G)
    {n : ℕ} (hn : n ≠ 0)
    (hl : ∀ x, g (f x) = n • x) (hr : ∀ y, f (g y) = n • y) :
    Bijective (map ℓ f) := by
  have hnl : (n : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hn
  constructor
  · intro x y e
    have s := congrArg (map ℓ g) e
    have : g.comp f = n • AddMonoidHom.id _ := AddMonoidHom.ext hl
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← map_comp, this, map_nsmul, map_id] at s
    apply smul_right_injective _ hnl
    simpa [Nat.cast_smul_eq_nsmul] using s
  · intro y
    refine ⟨(n : ℚ_[ℓ])⁻¹ • map ℓ g y, ?_⟩
    have : f.comp g = n • AddMonoidHom.id _ := AddMonoidHom.ext hr
    rw [map_smul, ← LinearMap.comp_apply, ← map_comp, this, map_nsmul, map_id]
    simpa [Nat.cast_smul_eq_nsmul] using inv_smul_smul₀ hnl y

lemma map_bijective_of_bounded (f : G →+ H)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hl : ∀ x, f x = 0 → m • x = 0) (hr : ∀ y, ∃ x, f x = n • y) :
    Bijective (map ℓ f) := by
  choose u hu using hr
  have h (x y) (e : f x = n • y) : m • u y = m • x := by
    rw [← sub_eq_zero, ← smul_sub]
    exact hl _ (by rw [map_sub, hu, e, sub_self])
  let g : H →+ G :=
    { toFun y := m • u y
      map_zero' := by rw [h 0 0 (by simp)]; simp
      map_add' x y := by rw [← smul_add]; exact h _ _ (by simp [hu]) }
  apply map_bijective_of_quasiInverse ℓ f g (mul_ne_zero hm hn)
  · intro x
    rw [mul_smul]
    exact h _ _ (map_nsmul ..)
  · intro y
    change f (m • u y) = _
    rw [map_nsmul, hu, mul_smul]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tate
