module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Billow

/-!
# Projecting toric invariants
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace Detect

def tower (p : Nat.Primes) : Spire p where
  t n := bud n (Sea.S p)
  zero := bud_zero _
  succ n := bud_succ n _

local notation "T" => tower p
local notation "φ" => algebraMap (Cp p) (Sea p)

variable {n : ℕ}

lemma smul_cast {G M : Type*} [Monoid G] [Semiring M] [MulSemiringAction G M]
    (g : G) (k : ℕ) : g • (k : M) = k :=
  map_natCast (MulSemiringAction.toRingHom G M g) _

/-- Partial projection on Zinc, costing one p. -/
def Reecho (x y : Zinc p n) : Prop :=
  ∃ z ∈ (tower p).U, ‖z‖ ≤ 1 ∧ snip n z = p.val * x ∧
    y = snip n (φ ((tower p).constant z))

namespace Reecho

variable {x x' y y' : Zinc p n}

private lemma bound {z} (hz : z ∈ (T).U) (h : ‖z‖ ≤ 1) :
    ‖φ ((T).constant z)‖ ≤ 1 := by
  rw [norm_algebraMap']
  exact ((T).norm_constant_le hz).trans h

lemma unique (e : Reecho x y) (e' : Reecho x y') : y = y' := by
  obtain ⟨a, ha, na, ea, rfl⟩ := e
  obtain ⟨b, hb, nb, eb, rfl⟩ := e'
  rw [snip_eq_snip (bound ha na) (bound hb nb), ← map_sub, norm_algebraMap',
    ← Spire.constant_sub T ha hb]
  refine ((T).norm_constant_le (sub_mem ha hb)).trans ?_
  exact (snip_eq_snip na nb).mp (ea.trans eb.symm)

lemma exists_of_fixed (hx : ∀ g ∈ (T).H, g • x = x) : ∃ y, Reecho x y := by
  obtain ⟨a, na, rfl⟩ := x.lift_snip
  have hr : 0 < ‖(p.val : Sea p) ^ n‖ := norm_pos_iff.mpr (pow_ne_zero _ (NeZero.ne _))
  obtain ⟨⟨z, hz⟩, ez⟩ := (T).averageable.descend a hr (fun g =>
    (snip_eq_snip ((g.val.norm_smul _).trans_le na) na).mp
      ((smul_snip ..).symm.trans (hx g g.property)))
  change ‖z - _‖ ≤ _ at ez
  have np := IsUltrametricDist.norm_natCast_le_one (Sea p) p.val
  have np' : ‖p.val * a‖ ≤ 1 := (norm_mul ..).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) np) na)
  have nz : ‖z‖ ≤ 1 := by
    rw [← sub_add_cancel z (p.val * a)]
    refine NA.add (ez.trans ?_) np'
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) np
  refine ⟨_, z, hz, nz, ?_, rfl⟩
  rw [(snip_eq_snip nz np').mpr ez, snip_mul np na, snip_natCast]

lemma range (e : Reecho x y) : ∃ c : Cp p, ‖c‖ ≤ 1 ∧ y = snip n (φ c) := by
  obtain ⟨_, h, k, -, rfl⟩ := e
  exact ⟨_, ((T).norm_constant_le h).trans k, rfl⟩

lemma salt_reecho (n : ℕ) {a : ℚ_[p]} (ha : ‖a‖ ≤ 1) :
    Reecho (salt n a) (p.val * salt n a) := by
  rw [← salt_mul_natCast _ ha, salt, salt]
  refine ⟨algebraMap _ _ (p.val * a), ?_, ?_, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply _ (Brine p)]
    exact (T).U.algebraMap_mem _
  · rw [norm_algebraMap', norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)) ha
  · exact salt_mul_natCast _ ha
  · rw [IsScalarTower.algebraMap_apply _ (Cp p), Spire.constant_cp]

lemma zero : Reecho (0 : Zinc p n) 0 := by
  simpa only [salt_zero, mul_zero] using salt_reecho n (a := (0 : ℚ_[p])) (by simp)

lemma sub (e : Reecho x y) (e' : Reecho x' y') : Reecho (x - x') (y - y') := by
  obtain ⟨a, ha, na, ea, rfl⟩ := e
  obtain ⟨b, hb, nb, eb, rfl⟩ := e'
  exact ⟨a-b, sub_mem ha hb, NA.sub na nb,
    by rw [snip_sub na nb, ea, eb, mul_sub],
    by rw [Spire.constant_sub T ha hb, map_sub, snip_sub (bound ha na) (bound hb nb)]⟩

lemma add (e : Reecho x y) (e' : Reecho x' y') : Reecho (x + x') (y + y') := by
  simpa using e.sub (zero.sub e')

lemma scale (e : Reecho x y) (k : ℕ) : Reecho ((k : Zinc p n)*x) ((k : Zinc p n)*y) := by
  induction k with
  | zero => simpa using (zero (p := p) (n := n))
  | succ k ih => simpa [add_mul] using ih.add e

lemma chi (e : Reecho x y) (g : Zephyr p) :
    Reecho (Zinc.chi n g * x) (Zinc.chi n g * y) := by
  change Reecho (Zinc.cast (Drop.chi n g) * _) (Zinc.cast (Drop.chi n g) * _)
  rw [← ZMod.natCast_zmod_val (Drop.chi n g), map_natCast]
  exact e.scale _

lemma smul (e : Reecho x y) (g : Zephyr p) : Reecho (g • x) (g • y) := by
  obtain ⟨a, ha, na, ea, rfl⟩ := e
  obtain ⟨h, k⟩ := (T).smul_constant g ha
  exact ⟨_, h, (g.norm_smul _).trans_le na,
    by rw [← smul_snip, ea, smul_mul', smul_cast],
    by rw [smul_snip, Zephyr.smul_cp, k]⟩

lemma geometric (e : Reecho x y) (t : Billow p) : Reecho (t • x) y := by
  change Reecho (t.val • _) _
  obtain ⟨_, -, rfl⟩ := e.range
  simpa only [smul_snip, Zephyr.smul_cp, billow_res, one_smul] using e.smul t

end Reecho

/-! ## Additive characters of the toric tower -/

variable {Φ : Sea p ≃+* ℂ}

lemma exists_turn (Φ : Sea p ≃+* ℂ) (n : ℕ) :
    ∃ τ : Billow p, tag Φ n (Sea.S p) τ = 1 := by
  let N := p.val ^ n
  have : NeZero N := by unfold N; infer_instance
  let z := tooth Φ (1 : ZMod N)
  let rotated : Spire p := {
    t m := (bud m z)^N * (T).t m
    zero := by rw [bud_zero, show z^N = 1 from tooth_pow .., one_mul, Spire.zero]
    succ m := by rw [mul_pow, pow_right_comm, bud_succ, Spire.succ] }
  obtain ⟨g, hg, h⟩ := (T).transitive rotated
  refine ⟨⟨g, hg⟩, tooth_injective Φ ?_⟩
  apply mul_right_cancel₀ (bud_ne n (Sea.S_ne_zero (p:=p)))
  rw [← tag_root _ _ Sea.S_ne_zero (Zephyr.smul_S _)]
  exact (h n).trans (congrArg (· * _) (bud_pow n z))

lemma roll_H (g : Zephyr p) (t : Billow p) (ht : t.val ∈ (T).H) :
    (roll g t).val ∈ (T).H := by simpa [roll] using (T).conj_H g⁻¹ t ht

lemma kappa_H (t : Billow p) (ht : t.val ∈ (T).H) : kappa Φ n (Sea.S p) t = 0 := by
  unfold kappa
  rw [show tag Φ n (Sea.S p) t = 0 from ?_, map_zero]
  apply tooth_injective Φ
  apply mul_right_cancel₀ (bud_ne n (Sea.S_ne_zero (p:=p)))
  rw [← tag_root _ _ Sea.S_ne_zero (Zephyr.smul_S _), tooth_zero, one_mul]
  exact ht.2 _ ((T).t_mem n)

section
variable (c : Billow p → Zinc p n) (hc : ∀ s t, c (s*t) = c s + c t)
  (hc' : ∀ t : Billow p, t.val ∈ (tower p).H → c t = 0)
include hc hc'

private lemma c_rel (s t : Billow p) (h : ∀ x ∈ (T).U, s • x = t • x) : c s = c t := by
  have e := hc' (t⁻¹ * s) ⟨billow_res _, fun x hx => by
    change (t⁻¹ * s) • x = x
    rw [mul_smul, h x hx, inv_smul_smul]⟩
  rw [← add_zero (c t), ← e, ← hc, mul_inv_cancel_left]

private lemma c_pow (s : Billow p) (k : ℕ) : c (s ^ k) = k * c s := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact hc' _ (T).H.one_mem
  | succ k ih => rw [pow_succ, hc, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma c_stage (s t : Billow p) (h : s • (T).t n = t • (T).t n) : c s = c t := by
  let u := t⁻¹ * s
  have he : u • (T).t n = (T).t n := by rw [show u = _ from rfl, mul_smul, h, inv_smul_smul]
  obtain ⟨g, hg, e⟩ := (T).root_action u (billow_res _) n he
  let v : Billow p := ⟨g, hg⟩
  have hz : c u = 0 := by
    rw [← c_rel c hc hc' (v ^ (p.val ^ n)) u e, c_pow c hc hc', Zinc.natCast_eq_zero, zero_mul]
  rw [← add_zero (c t), ← hz, ← hc, show t*u = s from mul_inv_cancel_left ..]

lemma factor (τ : Billow p) (hτ : tag Φ n (Sea.S p) τ = 1) (t : Billow p) :
    c t = kappa Φ n (Sea.S p) t * c τ := by
  have act (k : ℕ) :
      τ.val ^ k • (T).t n = tooth Φ (k : ZMod (p.val ^ n)) * (T).t n := by
    induction k with
    | zero => simp [tooth_zero]
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, smul_mul', smul_tooth, billow_chi, one_mul,
        Nat.cast_add, Nat.cast_one, tooth_add, mul_assoc]
      congr 1
      rw [← hτ]
      exact tag_root _ _ Sea.S_ne_zero (Zephyr.smul_S _)
  rw [kappa, ← ZMod.natCast_zmod_val (tag ..), map_natCast, ← c_pow c hc hc']
  apply c_stage c hc hc'
  change t.val • (T).t n = τ.val ^ (_ : ℕ) • (T).t n
  rw [act, ZMod.natCast_zmod_val]
  exact tag_root _ _ Sea.S_ne_zero (Zephyr.smul_S _)

end
end Detect
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
