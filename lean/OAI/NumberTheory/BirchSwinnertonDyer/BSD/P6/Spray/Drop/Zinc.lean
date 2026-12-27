module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The residue modules of the Laurent overfield and the geometric continuity condition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

section
variable {n : ℕ}
open scoped Topology

namespace MakeZinc

abbrev Ball (p : Nat.Primes) := LocalInt (Sea p)

structure Package (p : Nat.Primes) (n : ℕ) where
  Z : Type
  [ring : CommRing Z]
  quotient : Ball p →+* Z
  onto : Function.Surjective quotient
  ker (x) : quotient x = 0 ↔ ‖(x : Sea p)‖ ≤ ‖(p : Sea p)^n‖

private def small (p : Nat.Primes) (n : ℕ) : Ideal (Ball p) where
  carrier := { x | ‖(x : Sea p)‖ ≤ ‖(p : Sea p)^n‖ }
  zero_mem' := norm_zero.trans_le (norm_nonneg _)
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  smul_mem' a _ hx := (norm_mul _ _).trans_le
    ((mul_le_of_le_one_left (norm_nonneg _) a.property).trans hx)

opaque pkg (p : Nat.Primes) (n : ℕ) : Package p n := {
  Z := Ball p ⧸ small p n
  quotient := Ideal.Quotient.mk _
  onto := Ideal.Quotient.mk_surjective
  ker _ := Ideal.Quotient.eq_zero_iff_mem
}

end MakeZinc

/-- Integers of the Laurent overfield, modulo `p^n`. -/
def Zinc (p : Nat.Primes) (n : ℕ) : Type := (MakeZinc.pkg p n).Z

instance : CommRing (Zinc p n) := (MakeZinc.pkg p n).ring

def Zinc.quotient (n : ℕ) : LocalInt (Sea p) →+* Zinc p n :=
  (MakeZinc.pkg p n).quotient

lemma Zinc.onto : Function.Surjective (quotient (p := p) n) :=
  (MakeZinc.pkg p n).onto

lemma Zinc.ker (x : LocalInt (Sea p)) :
    quotient n x = 0 ↔ ‖(x : Sea p)‖ ≤ ‖(p : Sea p)^n‖ :=
  (MakeZinc.pkg p n).ker x

/-- Reduction on the unit ball, zero outside. -/
def snip (n : ℕ) (x : Sea p) : Zinc p n :=
  if h : ‖x‖ ≤ 1 then Zinc.quotient n ⟨x, h⟩ else 0

lemma snip_eq (n : ℕ) (x : Sea p) (hx : ‖x‖ ≤ 1) :
    snip n x = Zinc.quotient n ⟨x, hx⟩ :=
  _root_.dite_eq_left hx

lemma snip_zero : snip n (0 : Sea p) = 0 := by
  rw [snip_eq _ _ (norm_zero.trans_le zero_le_one)]
  exact map_zero _

lemma snip_one : snip n (1 : Sea p) = 1 := by
  rw [snip_eq _ _ norm_one.le]
  exact map_one _

lemma snip_neg (x : Sea p) : snip n (-x) = -snip n x := by
  by_cases h : ‖x‖ ≤ 1
  · rw [snip_eq _ _ (by simpa), snip_eq _ _ h]
    rw [← map_neg]; rfl
  · simp [snip, h]

lemma snip_natCast (k : ℕ) : snip n (k : Sea p) = k := by
  rw [snip_eq _ _ (IsUltrametricDist.norm_natCast_le_one _ _), ← map_natCast (Zinc.quotient n)]
  rfl

variable {x y : Sea p}

lemma snip_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : snip n (x+y) = snip n x + snip n y := by
  rw [snip_eq _ _ ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)),
    snip_eq _ _ hx, snip_eq _ _ hy, ← map_add]
  rfl

lemma snip_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : snip n (x-y) = snip n x - snip n y := by
  rw [sub_eq_add_neg, snip_add hx (by simpa), snip_neg, sub_eq_add_neg]

lemma snip_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : snip n (x*y) = snip n x * snip n y := by
  rw [snip_eq _ _ ((norm_mul _ _).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) hy)),
    snip_eq _ _ hx, snip_eq _ _ hy, ← map_mul]
  rfl

lemma snip_pow (hx : ‖x‖ ≤ 1) (k : ℕ) : snip n (x^k) = snip n x ^ k := by
  rw [snip_eq _ _ ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) hx)),
    snip_eq _ _ hx, ← map_pow]
  rfl

lemma snip_eq_zero (hx : ‖x‖ ≤ 1) :
    snip n x = 0 ↔ ‖x‖ ≤ ‖(p : Sea p)^n‖ := by rw [snip_eq _ _ hx, Zinc.ker]

lemma snip_eq_snip (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    snip n x = snip n y ↔ ‖x-y‖ ≤ ‖(p : Sea p)^n‖ := by
  rw [← sub_eq_zero, ← snip_sub hx hy]
  exact snip_eq_zero ((localSubring (Sea p)).sub_mem hx hy)

lemma snip_finsum {I : Type*} [Finite I] {f : I → Sea p} (h : ∀ i, ‖f i‖ ≤ 1) :
    snip n (∑ᶠ i, f i) = ∑ᶠ i, snip n (f i) := by
  cases nonempty_fintype I
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [snip_zero]
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, snip_add (h _), ih]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => h i)

lemma Zinc.lift_snip (z : Zinc p n) : ∃ x : Sea p, ‖x‖ ≤ 1 ∧ snip n x = z := by
  obtain ⟨x, rfl⟩ := Zinc.onto z
  exact ⟨x, x.property, snip_eq _ _ x.property⟩

lemma Zinc.natCast_eq_zero : ((p.val^n : ℕ) : Zinc p n) = 0 := by
  rw [← snip_natCast,
    snip_eq_zero (IsUltrametricDist.norm_natCast_le_one _ _),
    Nat.cast_pow]

def Zinc.cast : ZMod (p.val^n) →+* Zinc p n :=
  ZMod.castHom (ringChar.dvd natCast_eq_zero) _

namespace Zinc

@[no_expose]
private def move (g : Zephyr p) : LocalInt (Sea p) →+* LocalInt (Sea p) where
  toFun a := ⟨g • (a : Sea p), (Zephyr.norm_smul ..).trans_le a.property⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_one' := Subtype.ext (smul_one _)
  map_mul' _ _ := Subtype.ext (smul_mul' ..)
  map_add' _ _ := Subtype.ext (smul_add ..)

@[no_expose]
def action (g : Zephyr p) : Zinc p n →+* Zinc p n :=
  (quotient n).liftOfSurjective onto ⟨(quotient n).comp (move g), by
    intro x hx
    rw [RingHom.mem_ker, ker] at hx
    rw [RingHom.mem_ker, RingHom.comp_apply, ker]
    exact (Zephyr.norm_smul ..).trans_le hx⟩

instance : SMul (Zephyr p) (Zinc p n) := ⟨fun g => action g⟩

end Zinc

lemma smul_snip (g : Zephyr p) (x : Sea p) : g • snip n x = snip n (g • x) := by
  change Zinc.action g _ = _
  by_cases hx : ‖x‖ ≤ 1
  · rw [snip_eq _ _ hx, snip_eq _ _ ((Zephyr.norm_smul ..).trans_le hx),
      Zinc.action, RingHom.liftOfSurjective_comp_apply]
    rfl
  · simp [snip, Zephyr.norm_smul, hx]

namespace Zinc

instance : MulSemiringAction (Zephyr p) (Zinc p n) where
  one_smul x := by obtain ⟨a, -, rfl⟩ := x.lift_snip; rw [smul_snip, one_smul]
  mul_smul g h x := by obtain ⟨a, -, rfl⟩ := x.lift_snip; simp only [smul_snip, mul_smul]
  smul_zero g := map_zero (action g)
  smul_one g := map_one (action g)
  smul_add g := map_add (action g)
  smul_mul g := map_mul (action g)

lemma smul_cast (g : Zephyr p) (a : ZMod (p.val^n)) :
    g • cast a = cast a := by
  rw [← ZMod.natCast_zmod_val a, map_natCast]
  exact map_natCast (MulSemiringAction.toRingHom _ _ g) _

variable {m : ℕ}

/-- Reduce the precision. -/
@[no_expose]
def reduce (h : m ≤ n) : Zinc p n →+* Zinc p m :=
  (quotient n).liftOfSurjective onto ⟨quotient m, by
    intro x hx
    rw [RingHom.mem_ker, ker] at hx ⊢
    rw [norm_pow] at hx ⊢
    exact hx.trans (pow_le_pow_of_le_one (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ _) h)⟩

lemma reduce_snip (h : m ≤ n) (x : Sea p) : reduce h (snip n x) = snip m x := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [snip_eq _ _ hx, snip_eq _ _ hx, reduce, RingHom.liftOfSurjective_comp_apply]
  · simp [snip, hx]

lemma reduce_cast (h : m ≤ n) (a : ZMod (p.val^n)) :
    reduce h (cast a) = cast (ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val^m)) a) := by
  rw [← ZMod.natCast_zmod_val a]
  simp only [map_natCast]

lemma reduce_smul (h : m ≤ n) (g : Zephyr p) (z : Zinc p n) :
    reduce h (g • z) = g • reduce h z := by
  obtain ⟨a, -, rfl⟩ := z.lift_snip
  rw [smul_snip, reduce_snip, reduce_snip, smul_snip]

end Zinc

/-! ## The filter near identity over the geometric point -/

/-- We only need cocycles continuous on the geometric group
(in fact just locally constant there at the identity). -/
def mist (J : Subgroup (Zephyr p)) : Filter J :=
  Filter.principal {g | g.val.res = 1} ⊓
    ⨅ x : Sea p, comap (fun g => g • x) (𝓝 x)

lemma tendsto_mist {J : Subgroup (Zephyr p)} {A : Type*} {l : Filter A} {f : A → J}
    (h : ∀ᶠ a in l, (f a).val.res = 1)
    (h' : ∀ x : Sea p, Tendsto (fun a => f a • x) l (𝓝 x)) :
    Tendsto f l (mist J) := by
  refine tendsto_inf.mpr ⟨tendsto_principal.mpr h, tendsto_iInf.mpr fun x => ?_⟩
  exact tendsto_comap_iff.mpr (h' x)

lemma mist_res (J : Subgroup (Zephyr p)) : ∀ᶠ g in mist J, g.val.res = 1 :=
  tendsto_principal.mp (tendsto_inf.mp (show Tendsto id (mist J) (mist J) from tendsto_id)).1

lemma mist_smul (J : Subgroup (Zephyr p)) (x : Sea p) :
    Tendsto (fun g => g • x) (mist J) (𝓝 x) :=
  tendsto_iff_comap.mpr <| inf_le_of_right_le (iInf_le _ x)

lemma mist_fixed {J : Subgroup (Zephyr p)} {x : Sea p}
    {S : Set (Sea p)} (h : S.Finite) (hs : ∀ᶠ g in mist J, g • x ∈ S) :
    ∀ᶠ g in mist J, g • x = x := by
  have hc : (S \ {x})ᶜ ∈ 𝓝 x := h.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hs, (mist_smul J x).eventually hc] with g h₁ h₂
  exact not_not.mp fun h₃ => h₂ ⟨h₁, h₃⟩

lemma mist_inclusion {J J' : Subgroup (Zephyr p)} (h : J ≤ J') :
    Tendsto (Subgroup.inclusion h) (mist J) (mist J') :=
  tendsto_mist (mist_res J) (mist_smul J)

end
/-!
## Standard roots in the overfield
-/

variable {m n : ℕ}

def chi (n : ℕ) : Zephyr p →* ZMod (p.val ^ n) :=
  ((Units.coeHom _).comp (cycMod ℚ_[p] _)).comp Zephyr.res

lemma chi_reduce (h : m ≤ n) (g : Zephyr p) :
    ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val ^ m)) (chi n g) = chi m g :=
  (cycMod_cast ..).symm

def Zinc.chi (n : ℕ) : Zephyr p →* Zinc p n :=
  Zinc.cast.toMonoidHom.comp (Drop.chi n)

lemma Zinc.chi_smul (g h : Zephyr p) : g • chi n h = chi n h := smul_cast ..

lemma Zinc.chi_reduce (h : m ≤ n) (g : Zephyr p) :
    reduce h (chi n g) = chi m g := by
  change reduce h (cast _) = cast _
  rw [reduce_cast, Drop.chi_reduce h]

section Roots

variable (Φ : Sea p ≃+* ℂ) {K L : ℕ} [NeZero K] [NeZero L]

/-- Preferred character. -/
def tooth (a : ZMod K) : Sea p := Φ.symm (ZMod.stdAddChar a)

lemma tooth_injective : Function.Injective (tooth Φ : ZMod K → _) :=
  Φ.symm.injective.comp ZMod.injective_stdAddChar

lemma tooth_zero : tooth Φ (0 : ZMod K) = 1 := by simp [tooth]

lemma tooth_add (a b : ZMod K) :
    tooth Φ (a+b) = tooth Φ a * tooth Φ b := by simp [tooth, AddChar.map_add_eq_mul]

lemma tooth_sub (a b : ZMod K) :
    tooth Φ (a-b) = tooth Φ a / tooth Φ b := by simp [tooth, AddChar.map_sub_eq_div]

lemma tooth_natCast_mul (m : ℕ) (a : ZMod K) :
    tooth Φ ((m : ZMod K)*a) = tooth Φ a ^ m := by
  rw [← nsmul_eq_mul]
  simp only [tooth, AddChar.map_nsmul_eq_pow, map_pow]

lemma tooth_mul (a b : ZMod K) :
    tooth Φ (a*b) = tooth Φ b ^ a.val := by rw [← tooth_natCast_mul, ZMod.natCast_zmod_val]

lemma tooth_pow (a : ZMod K) : tooth Φ a ^ K = 1 := by
  rw [← tooth_natCast_mul, ZMod.natCast_self, zero_mul, tooth_zero]

lemma tooth_primitive : IsPrimitiveRoot (tooth Φ (1 : ZMod K)) K := by
  refine ⟨tooth_pow .., fun m h => ?_⟩
  rw [← tooth_natCast_mul, mul_one, ← tooth_zero (K := K) Φ, (tooth_injective Φ).eq_iff] at h
  exact (CharP.cast_eq_zero_iff (ZMod K) K m).mp h

lemma tooth_ne (a : ZMod K) : tooth Φ a ≠ 0 := by
  intro h
  simpa [h, NeZero.ne K] using tooth_pow Φ a

lemma exists_tooth {z : Sea p} (h : z ^ K = 1) : ∃ a : ZMod K, tooth Φ a = z := by
  obtain ⟨i, -, rfl⟩ := (tooth_primitive Φ).eq_pow_of_pow_eq_one h
  exact ⟨_, tooth_natCast_mul ..⟩

lemma tooth_cast (h : K ∣ L) (a : ZMod L) :
    tooth Φ (ZMod.castHom h (ZMod K) a) = tooth Φ a ^ (L / K) := by
  have aux : tooth Φ (1 : ZMod K) = tooth Φ (1 : ZMod L) ^ (L/K) := by
    have one (s : ℕ) [NeZero s] : tooth Φ (1 : ZMod s) =
        Φ.symm (Complex.exp (2 * Real.pi * Complex.I / s)) := by
      simpa [tooth] using congrArg Φ.symm (ZMod.stdAddChar_coe (N := s) 1)
    rw [one, one, ← map_pow, ← Complex.exp_nat_mul]
    congr 2
    rw [Nat.cast_div h (NeZero.ne _)]
    field_simp [NeZero.ne (L : ℂ), NeZero.ne (K : ℂ)]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, (i : ZMod L) = a := ⟨_, ZMod.natCast_zmod_val _⟩
  rw [map_natCast, ← mul_one (i : ZMod K), ← mul_one (i : ZMod L),
    tooth_natCast_mul, tooth_natCast_mul, aux, pow_right_comm]

lemma smul_pow_root {z : Sea p} (hz : z ^ K = 1) (g : Zephyr p) :
    g • z = z ^ (cycMod ℚ_[p] K g.res).val.val := by
  let j := (algebraMap (Cp p) (Sea p)).comp (algebraMap (PadicAlgCl p) (Cp p))
  have hz' : ∃ x : PadicAlgCl p, j x = z := by
    obtain ⟨y, hy⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) K
    obtain ⟨i, -, rfl⟩ := (hy.map_of_injective j.injective).eq_pow_of_pow_eq_one hz
    exact ⟨_, map_pow ..⟩
  obtain ⟨x, rfl⟩ := hz'
  have hx : x^K = 1 := j.injective (by rw [map_pow, map_one, hz])
  have hc : g.res x = _ := cycMod_spec _ hx
  change g • (algebraMap (Cp p) (Sea p) (algebraMap _ _ x)) = _
  rw [Zephyr.smul_cp, Cp.smul_algebraMap, hc]
  exact map_pow j _ _

lemma smul_tooth (g : Zephyr p) (a : ZMod (p.val ^ n)) :
    g • tooth Φ a = tooth Φ (chi n g * a) := by
  rw [tooth_mul]
  exact smul_pow_root (tooth_pow ..) g

end Roots

variable (Φ : Sea p ≃+* ℂ)

/-- The clearing period `ζ_p−1`. -/
def thorn : Sea p := tooth Φ (1 : ZMod p.val) - 1

lemma thorn_ne : thorn Φ ≠ 0 :=
  sub_ne_zero.mpr ((tooth_primitive Φ).ne_one p.2.one_lt)

lemma thorn_le : ‖thorn Φ‖ ≤ 1 := by
  apply (localSubring (Sea p)).sub_mem _ norm_one.le
  have h := congrArg norm (tooth_pow Φ (1 : ZMod p.val))
  rw [norm_pow, norm_one] at h
  by_contra! h'
  exact (one_lt_pow₀ (lt_of_not_ge h') p.2.ne_zero).ne h.symm

lemma thorn_cp : ∃ x : Cp p, algebraMap _ (Sea p) x = thorn Φ := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cp p) p.val
  obtain ⟨i, -, h⟩ := (hz.map_of_injective (algebraMap (Cp p) (Sea p)).injective
    ).eq_pow_of_pow_eq_one (tooth_pow Φ 1)
  exact ⟨z^i - 1, by rw [map_sub, map_pow, h, map_one]; rfl⟩

/-- Coherent roots. Arbitrary except for compatibility. -/
@[no_expose]
def bud : ℕ → Sea p → Sea p
  | 0, x => x
  | n+1, x => (IsAlgClosed.exists_pow_nat_eq (bud n x) p.2.pos).choose

lemma bud_zero (x : Sea p) : bud 0 x = x := by rw [bud]

lemma bud_succ (n : ℕ) (x : Sea p) : bud (n+1) x ^ p.val = bud n x := by
  rw [bud]; exact (IsAlgClosed.exists_pow_nat_eq _ p.2.pos).choose_spec

lemma bud_lower (h : m ≤ n) (x : Sea p) :
    bud n x ^ (p.val ^ n / p.val ^ m) = bud m x := by
  induction n, h using Nat.le_induction with
  | base => rw [Nat.div_self (pow_pos p.2.pos _), pow_one]
  | succ n h ih =>
    rw [pow_succ', Nat.mul_div_assoc _ (pow_dvd_pow p.val h), pow_mul, bud_succ, ih]

lemma bud_pow (n : ℕ) (x : Sea p) : bud n x ^ (p.val ^ n) = x := by
  simpa [bud_zero] using bud_lower (Nat.zero_le n) x

variable {x : Sea p}

lemma bud_ne (n : ℕ) (hx : x ≠ 0) : bud n x ≠ 0 := by
  intro h
  exact hx (by rw [← bud_pow n x, h, zero_pow (NeZero.ne _)])

def etch (n : ℕ) (z : Sea p) : ZMod (p.val ^ n) := Function.invFun (tooth Φ) z

lemma tooth_etch (h : x ^ (p.val ^ n) = 1) : tooth Φ (etch Φ n x) = x :=
  Function.invFun_eq (exists_tooth Φ h)

/-- Kummer tag for the coherent roots, indexed by the final object `x`. -/
def tag (n : ℕ) (x : Sea p) (g : Zephyr p) : ZMod (p.val ^ n) :=
  etch Φ n ((g • bud n (g⁻¹ • x)) / bud n x)

lemma tooth_tag_div (n : ℕ) (hx : x ≠ 0) (g : Zephyr p) :
    tooth Φ (tag Φ n x g) = g • bud n (g⁻¹ • x) / bud n x :=
  tooth_etch Φ (by rw [div_pow, ← smul_pow', bud_pow, bud_pow, smul_inv_smul, div_self hx])

lemma tag_root (n : ℕ) (hx : x ≠ 0) {g : Zephyr p} (hg : g • x = x) :
    g • bud n x = tooth Φ (tag Φ n x g) * bud n x := by
  rw [tooth_tag_div _ _ hx, div_mul_cancel₀ _ (bud_ne _ hx),
    (inv_smul_eq_iff.mpr hg.symm)]

lemma tag_cast (h : m ≤ n) (hx : x ≠ 0) (g : Zephyr p) :
    ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val ^ m)) (tag Φ n x g) = tag Φ m x g := by
  apply tooth_injective Φ
  rw [tooth_cast, tooth_tag_div _ _ hx, div_pow, ← smul_pow', bud_lower h, bud_lower h,
    tooth_tag_div _ _ hx]

/-- Tag promoted to `Zinc`. -/
def kappa (n : ℕ) (x : Sea p) (g : Zephyr p) : Zinc p n := Zinc.cast (tag Φ n x g)

lemma reduce_kappa (h : m ≤ n) (hx : x ≠ 0) (g : Zephyr p) :
    Zinc.reduce h (kappa Φ n x g) = kappa Φ m x g := by
  rw [kappa, Zinc.reduce_cast, tag_cast _ h hx, kappa]

lemma smul_kappa (g h : Zephyr p) : g • kappa Φ n x h = kappa Φ n x h :=
  Zinc.smul_cast ..

lemma kappa_mul (hx : x ≠ 0) {g h : Zephyr p} (hg : g • x = x) (hh : h • x = x) :
    kappa Φ n x (g*h) = kappa Φ n x g + Zinc.chi n g * kappa Φ n x h := by
  have e : tag Φ n x (g*h) = tag Φ n x g + chi n g * tag Φ n x h := by
    apply tooth_injective Φ
    apply mul_right_cancel₀ (bud_ne n hx)
    rw [← tag_root _ _ hx (by rw [mul_smul, hh, hg]), tooth_add, mul_comm (tooth _ _),
      mul_assoc, ← tag_root _ _ hx hg, ← smul_tooth, ← smul_mul', ← tag_root _ _ hx hh,
      mul_smul]
  rw [kappa, e, map_add, map_mul]
  rfl

lemma mist_zero_tag {J : Subgroup (Zephyr p)} (hx : x ≠ 0) (a : J → ZMod (p.val ^ n))
    (h : ∀ᶠ g : J in mist J, g • x = tooth Φ (a g) * x) :
    ∀ᶠ g in mist J, a g = 0 := by
  have hp : ∀ᶠ g in mist J, g • x = x :=
    mist_fixed (Set.finite_range (fun i : ZMod (p.val ^ n) => tooth Φ i * x))
      (h.mono fun _ e => ⟨_, e.symm⟩)
  filter_upwards [h, hp] with g e f
  apply tooth_injective Φ
  apply mul_right_cancel₀ hx
  rw [← e, f, tooth_zero, one_mul]

lemma mist_zero_kappa {J : Subgroup (Zephyr p)} (hx : x ≠ 0)
    (h : ∀ g : J, g • x = x) :
    ∀ᶠ g : J in mist J, kappa Φ n x g = 0 := by
  filter_upwards [mist_zero_tag Φ (bud_ne n hx) _ (Eventually.of_forall
    fun g : J => tag_root Φ n hx (g := g) (h g))] with g e
  rw [kappa, e, map_zero]

/-- Finite vertical-symbol identity needed by the ordered cup
calculation. Used at width a multiple of `p^n`, after specializing
the series variable at a `p^j`-th root of S. The twisted coboundary
is only needed on stabilizers. -/
def Vertical (n j : ℕ) (x u d : Sea p) : Prop :=
  ∃ b : Zinc p n, ∀ g : Zephyr p, g • thorn Φ = thorn Φ →
    (∀ t : Sea p, t ^ (p.val ^ j) = Sea.S p → g • t = t) →
    g • x = x → g • u = u → g • d = d →
    snip n (thorn Φ) * (kappa Φ n u g - snip n d * kappa Φ n x g) =
      Zinc.chi n g * (g • b) - b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
