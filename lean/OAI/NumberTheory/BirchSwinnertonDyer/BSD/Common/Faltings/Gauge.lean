module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Sector.Turns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Sweep.Sweep

/-!
# Raynaud estimate for a field quotient

We abstract the local input. Functions on the finite vector space V
are equipped with an ultrametric gauge bounded under translations.
On inertia-invariant functions (for semilinear action) gauge values
have gaps, as for absolute values in the base field.

Suppose T ⊆ Y ⊆ V is an inertia-stable filtration step with Y/T a
finite field F as in Sector. Use the Sweep operators on functions
fixed by T translations; each step, divided by an appropriate power of π,
preserves inertia-invariants and doesn't increase their gauge (by gaps).
Compose to get the sharp power of p, then

* restrict to a nonzero mean-zero input to bound weight ≤ degree;
* conclude the bound on sum over Y in terms of sum over T.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open BSD.Modular
open scoped LocalNorm

variable {p : Nat.Primes} {V : Type} [AddCommGroup V] [Module (ZMod p) V]

abbrev Rep (p : Nat.Primes) (V : Type) [AddCommGroup V] [Module (ZMod p) V] :=
  Iq p →* Module.End (ZMod p) V

lemma bijective (ρ : Rep p V) (σ : Iq p) : Function.Bijective (ρ σ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨ρ σ⁻¹, fun x => ?_, fun x => ?_⟩ <;>
    rw [← Module.End.mul_apply, ← map_mul] <;> simp

/-- Invariance for semilinear inertia action. -/
def Fixed (ρ : Rep p V) (f : V → K p) : Prop :=
  ∀ σ x, σ.val (f x) = f (ρ σ x)

section
variable {Z : Type} [AddCommGroup Z] [Module (ZMod p) Z] (i : Z →ₗ[ZMod p] V)

/-- Invariance for translations. -/
def Still (f : V → K p) : Prop :=
  ∀ z x, f (x + i z) = f x

variable [Fintype Z]

/-- Sum over translations. -/
def collect : Module.End (K p) (V → K p) where
  toFun f x := ∑ z, f (x + i z)
  map_add' f g := funext fun x => by simp [Finset.sum_add_distrib]
  map_smul' c f := funext fun x => by simp [Finset.mul_sum]

lemma collect_apply (f : V → K p) (x : V) : collect i f x = ∑ z, f (x + i z) := rfl

lemma still_collect (f : V → K p) : Still i (collect i f) := by
  intro z x
  rw [collect_apply, collect_apply]
  simp only [add_assoc, ← map_add]
  exact Equiv.sum_comp (Equiv.addLeft z) (fun y => f (x + i y))

lemma Still.collect {i : Z →ₗ[ZMod p] V} {f} (h : Still i f) :
    Faltings.collect i f = (Fintype.card Z : K p) • f := by
  ext x
  rw [collect_apply]
  simp [h _ _]

lemma Fixed.collect {ρ : Rep p V} {f} (hf : Fixed ρ f) (r : Rep p Z)
    (h : ∀ σ z, ρ σ (i z) = i (r σ z)) : Fixed ρ (Faltings.collect i f) := by
  intro σ x
  rw [collect_apply, collect_apply, map_sum]
  simp only [hf σ, map_add, h]
  exact Equiv.sum_comp (Equiv.ofBijective _ (bijective r σ)) (fun z => f (ρ σ x + i z))

end

/-- Gauge axioms used here. -/
structure Gauge (ρ : Rep p V) where
  g : (V → K p) → ℝ
  pos (f) : f ≠ 0 → 0 < g f
  smul (c : K p) (f) : g (c • f) = ‖c‖ * g f
  add (f f') : g (f + f') ≤ max (g f) (g f')
  shift (v) (f) : g (fun x => f (x + v)) ≤ g f
  gap {f f'} : Fixed ρ f → Fixed ρ f' → g f < g f' → g f ≤ ‖(p.val : K p)‖ * g f'

namespace Gauge

variable {ρ : Rep p V} (B : Gauge ρ)

lemma zero : B.g 0 = 0 := by simpa using B.smul 0 0

lemma nonneg (f) : 0 ≤ B.g f := by
  by_cases h : f = 0
  · rw [h, B.zero]
  · exact (B.pos f h).le

lemma sum_le {ι : Type} {a : ℝ} (ha : 0 ≤ a) (f : ι → V → K p) (hf : ∀ i, B.g (f i) ≤ a)
    (s : Finset ι) : B.g (∑ i ∈ s, f i) ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [B.zero]
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (B.add _ _).trans (max_le (hf i) ih)

variable {F : Type} [Field F] [Algebra (ZMod p) F]
variable {T : Type} [AddCommGroup T] [Module (ZMod p) T]

section
variable (i : T →ₗ[ZMod p] V) (j : F →ₗ[ZMod p] V)

private def slice (f : V → K p) (x : V) (u : F) := f (x + j u)

/-- Action of a normalized convolution on invariant, T-still functions. -/
private def Runs (φ : Module.End (K p) (F → K p)) (c : K p) : Prop :=
  ∀ f, Fixed ρ f → Still i f →
    ∃ h, Fixed ρ h ∧ Still i h ∧ B.g h ≤ B.g f ∧
      ∀ x, φ (slice j f x) = c • slice j h x

private lemma runs_one : B.Runs i j 1 1 :=
  fun f hf sf => ⟨f, hf, sf, le_rfl, fun _ => (one_smul _ _).symm⟩

variable {B i j} {φ ψ : Module.End (K p) (F → K p)} {c d : K p}

private lemma Runs.mul (h : B.Runs i j φ c) (k : B.Runs i j ψ d) :
    B.Runs i j (φ * ψ) (c * d) := by
  intro f hf sf
  obtain ⟨m, hm, sm, b, e⟩ := k f hf sf
  obtain ⟨n, hn, sn, b', e'⟩ := h m hm sm
  exact ⟨n, hn, sn, b'.trans b, fun x => by
    rw [Module.End.mul_apply, e, map_smul, e', smul_smul, mul_comm]⟩

private lemma Runs.pow (h : B.Runs i j φ c) (n : ℕ) :
    B.Runs i j (φ ^ n) (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; apply runs_one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

end

variable [Fintype F]

open scoped Classical in
private lemma runs_step (i : T →ₗ[ZMod p] V) (j : F →ₗ[ZMod p] V) (u : Iq p → Fˣ)
    (hj : ∀ σ y, ∃ z, ρ σ (j y) = j ((u σ).val * y) + i z)
    (χ : Fˣ →* K p) (bχ : ∀ a, ‖χ a‖ ≤ 1)
    (hχ : ∀ (σ : Iq p) a, σ.val (χ a) = χ a)
    (n : ℕ) (c : K p) (bc : ‖(p.val : K p)‖ < ‖c‖)
    (hc : ∀ σ : Iq p, σ.val c = χ (u σ) ^ (p.val ^ n) * c) :
    B.Runs i j (Sweep.step χ p n) c := by
  intro f hf sf
  have nz : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt bc)
  let w (a : Fˣ) := χ a ^ (p.val ^ n)
  let t := ∑ y : Fˣ, w y⁻¹ • fun x => f (x + j y)
  have ht x : t x = ∑ y : Fˣ, w y⁻¹ * f (x + j y) := by simp [t]
  let g := c⁻¹ • t
  have hg : c • g = t := smul_inv_smul₀ nz _
  have eg x : c * g x = t x := congrFun hg x
  have fg : Fixed ρ g := by
    intro σ x
    apply mul_left_cancel₀ ((map_ne_zero σ.val).mpr nz)
    rw [← map_mul, eg, hc, mul_assoc, eg]
    rw [ht, ht, map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (u σ)) _ _ (fun y => ?_)
    obtain ⟨z, hz⟩ := hj σ y
    rw [map_mul, hf, map_add, hz, ← add_assoc, sf, ← mul_assoc,
      show Equiv.mulLeft (u σ) y = u σ * y from rfl, Units.val_mul]
    unfold w
    rw [map_pow, hχ, ← mul_pow, ← map_mul, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
  refine ⟨g, fg, ?_, ?_, ?_⟩
  · intro z x
    apply mul_left_cancel₀ nz
    rw [eg, eg, ht, ht]
    exact Finset.sum_congr rfl fun y _ => by rw [add_right_comm, sf]
  · by_contra! ht'
    have gap := B.gap hf fg ht'
    have bt : B.g t ≤ B.g f :=
      B.sum_le (B.nonneg _) _ (fun y => by
        rw [B.smul, norm_pow]
        exact (mul_le_of_le_one_left (B.nonneg _) (pow_le_one₀ (norm_nonneg _) (bχ _))).trans
          (B.shift _ _)) _
    rw [← hg, B.smul] at bt
    exact (bt.trans gap).not_gt (mul_lt_mul_of_pos_right bc ((B.nonneg _).trans_lt ht'))
  · intro x
    ext y
    rw [Sweep.step_apply]
    change _ = c * g _
    rw [eg, ht]
    simp [slice, w, add_assoc]

variable {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] {r : Rep p Y} {L : Radical p}
  (S : Sector L r F)

/-- Normalized sweep bound, via convolution identity. -/
private lemma error_bound (hp : 2 < p.val) (i : T →ₗ[ZMod p] V) (j : F →ₗ[ZMod p] V)
    (hj : ∀ σ y, ∃ z, ρ σ (j y) = j ((S.u σ).val * y) + i z)
    (f) (hf : Fixed ρ f) (sf : Still i f) :
    B.g (collect j f - (Fintype.card F : K p) • f) ≤ ‖(p.val : K p)‖ ^ S.weight * B.g f := by
  obtain ⟨χ, hχ, redχ⟩ := L.exists_teich S.ι.toRingHom (pow_level L S.div)
  let φ := algebraMap (O p) (K p)
  let ψ := φ.toMonoidHom.comp χ
  have run (n : ℕ) : B.Runs i j (Sweep.step ψ p n) (L.π ^ S.turn n) := by
    refine B.runs_step i j S.u hj ψ (fun u => (χ u).prop)
      (fun σ u => fixes_root σ.prop L.cop (congrArg Subtype.val (hχ u))) _ _
      (L.norm_pow_gt (S.turn_lt n)) (fun σ => ?_)
    exact L.action_teich σ (χ (S.u σ) ^ (p.val ^ n))
      (by rw [← pow_mul, mul_comm, pow_mul, hχ, one_pow])
      (S.turn n) (by rw [map_pow, redχ, S.ω_turn]; rfl)
  have sw n : B.Runs i j (Sweep.sweep ψ p n)
      (∏ a ∈ Finset.range n, (L.π ^ S.turn a) ^ (p.val - 1)) := by
    induction n with
    | zero => simpa [Sweep.sweep] using B.runs_one i j
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm]
      exact ((run n).pow _).mul ih
  let m := Module.finrank (ZMod p) F
  have hm : Fintype.card F = p.val ^ m := Sector.card
  have rwgt := sw m
  rw [S.turn_prod] at rwgt
  obtain ⟨g, -, -, bg, e⟩ := rwgt f hf sf
  have hq : 2 < Fintype.card F := by
    rw [hm]
    exact hp.trans_le (Nat.le_self_pow Module.finrank_pos.ne' _)
  have : CharP F p.val := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) F) _ p.prop.ne_zero
  obtain ⟨c, hc, formula⟩ := Sweep.sweep_formula χ φ ψ (red p) S.ι.toRingHom redχ
    Subtype.val_injective (fun _ => rfl) hq hm
  have he : φ c • (collect j f - (Fintype.card F : K p) • f) =
      (p.val : K p) ^ S.weight • g := by
    ext x
    have := congrFun (e x) 0
    rw [formula] at this
    simpa [slice, collect_apply] using this
  replace he := congrArg B.g he
  have nc : ‖φ c‖ = 1 := norm_of_red hc
  rw [B.smul, nc, one_mul, B.smul, norm_pow] at he
  exact he.trans_le (mul_le_mul_of_nonneg_left bg (by positivity))

end Gauge

section
variable (ρ : Rep p V) (U : Submodule (ZMod p) V) (h : ∀ σ, ∀ ⦃x⦄, x ∈ U → ρ σ x ∈ U)

def onSub : Rep p U where
  toFun σ := (ρ σ).restrict (h σ)
  map_one' := LinearMap.ext fun x => Subtype.ext (by change ρ 1 x.val = x.val; simp)
  map_mul' σ w := LinearMap.ext fun x => Subtype.ext
    (by change ρ (σ * w) x.val = ρ σ (ρ w x.val); rw [map_mul]; rfl)

lemma lc_onSub (hc : IsLocallyConstant ρ) : IsLocallyConstant (onSub ρ U h) := by
  rw [IsLocallyConstant.iff_eventually_eq] at hc ⊢
  intro σ
  filter_upwards [hc σ] with w e
  exact LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun e x.val)

end

namespace Sector

variable {F : Type} [Field F] [Algebra (ZMod p) F] {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
  {r : Rep p Y} {L : Radical p} (S : Sector L r F)

lemma stable (σ) {y} (hy : y ∈ S.q.ker) : r σ y ∈ S.q.ker := by
  rw [LinearMap.mem_ker] at hy ⊢
  rw [S.action, hy, mul_zero]

variable (i : Y →ₗ[ZMod p] V)

abbrev sub := i ∘ₗ S.q.ker.subtype

variable [Fintype F] [Fintype Y] [Fintype S.q.ker]

private lemma sum_iter (j : F →ₗ[ZMod p] Y) (hj : ∀ x, S.q (j x) = x)
    (f : V → K p) :
    collect (i ∘ₗ j) (collect (S.sub i) f) = collect i f := by
  let e : F × S.q.ker ≃ Y := {
    toFun x := j x.1 + x.2.val
    invFun y := ⟨S.q y, y - j (S.q y), by rw [LinearMap.mem_ker, map_sub, hj, sub_self]⟩
    left_inv := by
      rintro ⟨x, y⟩
      have h : S.q (j x + y.val) = x := by rw [map_add, hj, LinearMap.mem_ker.mp y.prop, add_zero]
      exact Prod.ext h (Subtype.ext (show j x + y.val - j (S.q (j x + y.val)) = y.val by
        rw [h, add_sub_cancel_left]))
    right_inv y := add_sub_cancel _ _ }
  ext x
  rw [collect_apply, collect_apply, ← Equiv.sum_comp e (fun y => f (x + i y)), Fintype.sum_prod_type]
  simp [collect_apply, sub, e, add_assoc]

variable {ρ : Rep p V} (B : Gauge ρ)
  (hi : ∀ σ y, ρ σ (i y) = i (r σ y))
  (inj : Function.Injective i)
  (j : F →ₗ[ZMod p] Y) (hj : ∀ x, S.q (j x) = x)
  (hp : 2 < p.val)

include hi in
omit [Fintype Y] [Fintype F] in
private lemma fixed_sub {f} (hf : Fixed ρ f) : Fixed ρ (collect (S.sub i) f) :=
  hf.collect _ (onSub r _ S.stable) (fun σ y => hi σ y.val)

include hi hj hp

omit [Fintype Y] [Fintype S.q.ker] in
private lemma bound {f} (hf : Fixed ρ f) (sf : Still (S.sub i) f) :
    B.g (collect (i ∘ₗ j) f - (Fintype.card F : K p) • f) ≤
      ‖(p.val : K p)‖ ^ S.weight * B.g f := by
  refine B.error_bound S hp _ _ (fun σ y => ?_) f hf sf
  let z := (S.u σ).val * y
  refine ⟨⟨r σ (j y) - j z, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, hj, S.action, hj, sub_self]
  · change ρ σ (i (j y)) = i (j z) + i (r σ (j y) - j z)
    rw [hi, map_sub, add_sub_cancel]

omit hp in
include inj in
private lemma test :
    ∃ f ≠ 0, Fixed ρ f ∧ Still (S.sub i) f ∧ collect (i ∘ₗ j) f = 0 := by
  classical
  let δ : V → K p := fun x => if x = 0 then 1 else 0
  have hd : Fixed ρ δ := by
    intro σ x
    simp [δ, map_eq_zero_iff _ (bijective ρ σ).1]
  let g := collect i δ
  let h := collect (S.sub i) δ
  have fg := hd.collect i r hi
  have fh := S.fixed_sub i hi hd
  refine ⟨g - (Fintype.card F : K p) • h, ?_, ?_, ?_, ?_⟩
  · intro e
    have inj' : Function.Injective (S.sub i) := inj.comp Subtype.val_injective
    have : (1 : K p) = Fintype.card F := by
      simpa [g, h, δ, collect_apply, map_eq_zero_iff i inj, map_eq_zero_iff (S.sub i) inj'] using
        congrFun (sub_eq_zero.mp e) 0
    exact (Fintype.one_lt_card (α := F)).ne (by exact_mod_cast this)
  · intro σ x
    simp [g, h, fg σ, fh σ]
  · intro y x
    have eg : g (x + S.sub i y) = g x := still_collect i δ y.val x
    have eh : h (x + S.sub i y) = h x := still_collect _ _ y x
    simp only [Pi.sub_apply, Pi.smul_apply, eg, eh]
  · have sg : Still (i ∘ₗ j) g := fun y => still_collect i δ (j y)
    rw [map_sub, map_smul, sg.collect]
    simp [h, S.sum_iter i j hj, g]

omit hj
include inj

/-- Weight bound and gauge estimate for a single sector in a filtration. -/
theorem upper :
    S.weight ≤ Module.finrank (ZMod p) F ∧
    ∀ f, Fixed ρ f → B.g (collect i f) ≤ ‖(p.val : K p)‖ ^ S.weight * B.g (collect (S.sub i) f) := by
  obtain ⟨j, hj⟩ := S.q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr S.surj)
  replace hj := fun x => DFunLike.congr_fun hj x
  have hq : ‖(Fintype.card F : K p)‖ ≤ ‖(p.val : K p)‖ ^ S.weight := by
    obtain ⟨f, hn, hf, sf, e⟩ := S.test i hi inj j hj
    have h := S.bound i B hi j hj hp hf sf
    rw [e, zero_sub, ← neg_smul, B.smul, norm_neg] at h
    exact le_of_mul_le_mul_right h (B.pos _ hn)
  constructor
  · rw [card (p := p), Nat.cast_pow, norm_pow] at hq
    by_contra! he
    exact hq.not_gt (pow_lt_pow_right_of_lt_one₀
      (norm_pos_iff.mpr (NeZero.ne _)) norm_p_lt he)
  · intro f hf
    have h := S.bound i B hi j hj hp (S.fixed_sub i hi hf) (still_collect _ _)
    rw [S.sum_iter i j hj] at h
    rw [← sub_add_cancel (collect i f) ((Fintype.card F : K p) • collect (S.sub i) f)]
    exact (B.add _ _).trans (max_le h
      ((B.smul _ _).trans_le (mul_le_mul_of_nonneg_right hq (B.nonneg _))))

end Sector
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
