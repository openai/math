module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LC.LCDefs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Mixing two actions

The first action is finitely additive on clopens; we notate this
as an action on locally constant integer functions. The second
is a possibly noncommutative coefficient action. Given common
unit cut and commutation, we can mix, obtaining an action of all
locally constant functions with values in the coefficient ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open TopologicalSpace

namespace BSD.LC

variable {X M R : Type*} [TopologicalSpace X]
  [Ring M] [Ring R]

/-- Commuting clopen and coefficient actions. -/
structure Mix (X M R : Type*) [TopologicalSpace X] [Ring M] [Ring R] where
  int : LocallyConstant X ℤ →ₙ+* R
  coeff : M →ₙ+* R
  unit : int 1 = coeff 1
  commute (φ m) : Commute (int φ) (coeff m)

namespace Mix

variable (P : Mix X M R)

def proj (u : Clopens X) := P.int (indicator u 1)

lemma proj_mul (u v : Clopens X) : P.proj u * P.proj v = P.proj (u ⊓ v) := by
  simp only [proj, ← map_mul, indicator_mul_indicator, mul_one]

@[simp] lemma proj_bot : P.proj ⊥ = 0 := by simp [proj]
@[simp] lemma proj_top : P.proj ⊤ = P.int 1 := by simp [proj]; rfl

lemma proj_mul_zero {u v : Clopens X} (h : Disjoint u v) :
    P.proj u * P.proj v = 0 := by rw [proj_mul,h.eq_bot,proj_bot]

lemma proj_cut (u) : P.int 1 * P.proj u = P.proj u := by
  rw [proj, ← map_mul, one_mul]

lemma proj_commute (u m) : Commute (P.proj u) (P.coeff m) :=
  P.commute ..

lemma coeff_cut (m) : P.int 1 * P.coeff m = P.coeff m := by rw [P.unit, ← map_mul, one_mul]

variable [CompactSpace X]

/-- Mixture by clopen fibers. -/
def mix (f : LocallyConstant X M) : R :=
  ∑ m ∈ values f, P.proj (fiber f m) * P.coeff m

lemma mix_cut (f) : P.int 1 * P.mix f = P.mix f := by
  simp only [mix, Finset.mul_sum, ← mul_assoc, proj_cut]

lemma mix_commute (f φ) : Commute (P.mix f) (P.int φ) :=
  Commute.sum_left _ _ _ fun _ _ =>
    (((Commute.all _ _).map P.int).mul_left (P.commute _ _).symm)

lemma proj_mix {f : LocallyConstant X M} {u : Clopens X} {m}
    (h : ∀ x ∈ u, f x = m) :
    P.proj u * P.mix f = P.proj u * P.coeff m := by
  rw [mix, Finset.mul_sum, Finset.sum_eq_single m]
  · have hle : u ≤ fiber f m := fun x => h x
    rw [← mul_assoc, proj_mul, inf_eq_left.mpr hle]
  · intro y _ hy
    have hd : Disjoint u (fiber f y) := Clopens.coe_disjoint.mp
      (Set.disjoint_left.mpr fun x hu hm => hy ((mem_fiber.mp hm).symm.trans (h x hu)))
    rw [← mul_assoc, P.proj_mul_zero hd, zero_mul]
  · intro hn
    have hbot : u = ⊥ :=
      le_bot_iff.mp fun x hu => (hn ((mem_values ..).mpr ⟨x,h x hu⟩)).elim
    rw [hbot, proj_bot, zero_mul]

lemma mix_const (m : M) : P.mix (LocallyConstant.const _ m) = P.coeff m := by
  rw [← P.mix_cut, ← P.proj_top, P.proj_mix (m := m) (fun _ _ => rfl), P.proj_top, coeff_cut]

lemma proj_sum {ι : Type*} (f : LocallyConstant X ι) :
    ∑ i ∈ values f, P.proj (fiber f i) = P.int 1 := by
  simp only [proj, ← map_sum]
  congr 1
  ext x
  rw [sum_apply, Finset.sum_eq_single_of_mem (f x) ((mem_values ..).mpr ⟨x,rfl⟩)]
  · exact indicator_of_mem (mem_fiber.mpr rfl) _
  · exact fun i _ h => indicator_of_notMem (mt mem_fiber.mp h.symm) _

lemma fiber_ext {ι : Type*} (f : LocallyConstant X ι) {x y : R}
    (hx : P.int 1 * x = x) (hy : P.int 1 * y = y)
    (h : ∀ i, P.proj (fiber f i) * x = P.proj (fiber f i) * y) :
    x = y := by
  rw [← hx, ← hy, ← P.proj_sum f, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i

private lemma pointwise (f g : LocallyConstant X M) {x y : R}
    (hx : P.int 1 * x = x) (hy : P.int 1 * y = y)
    (h : ∀ (u : Clopens X) (a b : M), (∀ z ∈ u, f z = a) → (∀ z ∈ u, g z = b) →
      P.proj u * x = P.proj u * y) :
    x = y := by
  let pair : LocallyConstant X (M × M) :=
    ⟨_, f.isLocallyConstant.prodMk g.isLocallyConstant⟩
  refine P.fiber_ext pair hx hy (fun i => h _ i.1 i.2 (fun _ hz => ?_) (fun _ hz => ?_))
  · exact congrArg Prod.fst (mem_fiber.mp hz)
  · exact congrArg Prod.snd (mem_fiber.mp hz)

/-- Mixed action, as nonunital ring homomorphism. -/
def act : LocallyConstant X M →ₙ+* R where
  toFun := P.mix
  map_zero' := (P.mix_const 0).trans (map_zero _)
  map_add' f g := by
    refine P.pointwise f g (P.mix_cut _) (by rw [mul_add,mix_cut,mix_cut]) ?_
    intro u a b ha hb
    have h : ∀ x ∈ u, (f+g) x = a+b := fun x hx => congrArg₂ (· + ·) (ha x hx) (hb x hx)
    rw [P.proj_mix h, mul_add, P.proj_mix ha, P.proj_mix hb, map_add, mul_add]
  map_mul' f g := by
    refine P.pointwise f g (P.mix_cut _) (by rw [← mul_assoc,mix_cut]) ?_
    intro u a b ha hb
    have h : ∀ x ∈ u, (f*g) x = a*b := fun x hx => congrArg₂ (· * ·) (ha x hx) (hb x hx)
    rw [P.proj_mix h, ← mul_assoc, P.proj_mix ha, map_mul,
      ← mul_assoc, (P.proj_commute u a).eq, mul_assoc, mul_assoc, P.proj_mix hb]

lemma act_const (m : M) : P.act (LocallyConstant.const _ m) = P.coeff m := P.mix_const m

lemma act_one : P.act 1 = P.coeff 1 := P.mix_const 1

lemma proj_act {f : LocallyConstant X M} {u : Clopens X} {m}
    (h : ∀ x ∈ u, f x = m) : P.proj u * P.act f = P.proj u * P.coeff m :=
  P.proj_mix h

lemma act_int (φ : LocallyConstant X ℤ) :
    P.act (φ.map (Int.cast : ℤ → M)) = P.int φ := by
  refine P.fiber_ext φ (P.mix_cut _) (by rw [← map_mul,one_mul]) fun i => ?_
  have cut : indicator (fiber φ i) 1 * φ = i • indicator (fiber φ i) 1 := by
    apply LocallyConstant.ext; intro x
    rw [LocallyConstant.mul_apply, LocallyConstant.smul_apply]
    by_cases hx : x ∈ fiber φ i
    · rw [indicator_of_mem hx, mem_fiber.mp hx, zsmul_eq_mul, Int.cast_id, one_mul]
      exact (mul_one i).symm
    · rw [indicator_of_notMem hx, zero_mul, smul_zero]
  have hae (x) (hx : x ∈ fiber φ i) : φ.map (Int.cast : ℤ → M) x = i • 1 := by
    simp [mem_fiber.mp hx]
  rw [P.proj_act hae, proj, map_zsmul, ← P.unit, mul_smul_comm,
    ← map_mul,mul_one, ← map_mul,cut,map_zsmul]

lemma act_int_mul (φ : LocallyConstant X ℤ) (f : LocallyConstant X M) :
    P.act ((φ.map Int.cast) * f) = P.int φ * P.act f := by rw [map_mul, act_int]

lemma act_indicator (u : Clopens X) (m : M) :
    P.act (indicator u m) = P.proj u * P.coeff m := by
  have e : indicator u m =
      ((indicator u (1 : ℤ)).map Int.cast) * LocallyConstant.const _ m := by
    classical
    ext x; by_cases h : x ∈ u <;> simp [indicator_apply,h]
  rw [e, act_int_mul, act_const]; rfl

lemma commute_act {x : R} (hi : ∀ φ, Commute x (P.int φ))
    (hc : ∀ m, Commute x (P.coeff m)) (f : LocallyConstant X M) :
    Commute x (P.act f) := by
  induction f using LC.induction with
  | indicator => rw [act_indicator]; exact (hi _).mul_right (hc _)
  | add _ _ h k => rw [map_add]; exact h.add_right k

end BSD.LC.Mix

end OAI.NumberTheory.BirchSwinnertonDyer
