module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.TallyProof

/-!
# A primitivity test

Over ℤp, with credit already deposited, a count at a single finite
precision can force not only independence but unit credit.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Function Length
open Fintype (linearCombination)

namespace Counting

variable {p : Primes} {ι L : Type} [Fintype L]

/-! ## The few knots argument -/

variable {V : Type} [AddCommGroup V] [Module ℤ_[p] V]
variable (f : (L → ℤ_[p]) →ₗ[ℤ_[p]] V)
    (z : L → Γ → ι → ℤ_[p]) (n : ℕ)

local notation "q" => p.val ^ n
local notation "red" => PadicInt.toZModPow (p := p.val) n

structure TightCount : Prop where
  mem : ∀ a y, f a = ((p : ℤ_[p]) ^ n) • y → red ∘ a ∈ knot z n
  small : Nat.card (knot z n) < q

namespace TightCount

variable {f z n}

theorem divides (h : TightCount f z n) {a y}
    (e : f a = ((p : ℤ_[p]) ^ n) • y) :
    ∃ b, a = (p : ℤ_[p]) • b := by
  suffices ∀ i, (p : ℤ_[p]) ∣ a i by
    choose b hb using this
    exact ⟨b,funext hb⟩
  intro i
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
  intro hu
  let phi (t : ZMod (p.val ^ n)) : knot z n :=
    ⟨_,Submodule.smul_mem _ t (h.mem _ _ e)⟩
  apply h.small.not_ge
  exact (Nat.card_zmod _).ge.trans <| Nat.card_le_card_of_injective phi fun t u eq =>
    ((show IsUnit (a i) from hu).map red).mul_right_cancel
      (congrFun (congrArg Subtype.val eq) i)

variable [Module.IsTorsionFree ℤ_[p] V]

theorem descend (h : TightCount f z n) (y : V) (k : ℕ) {a}
    (e : f a = ((p : ℤ_[p]) ^ n) • ((p : ℤ_[p]) ^ k) • y) :
    ∃ b, a = ((p : ℤ_[p]) ^ k) • b ∧ f b = ((p : ℤ_[p]) ^ n) • y := by
  induction k generalizing a with
  | zero => exact ⟨a,by simp,by simpa using e⟩
  | succ k ih =>
    obtain ⟨t,rfl⟩ := h.divides e
    rw [map_smul, pow_succ', mul_smul, smul_comm (_ ^ n), smul_right_inj
      (Nat.cast_ne_zero.mpr p.prop.ne_zero)] at e
    obtain ⟨b,rfl,hb⟩ := ih e
    exact ⟨b,by rw [pow_succ', mul_smul], hb⟩

theorem injective (h : TightCount f z n) : Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun a ha => funext fun i =>
    PadicInt.ext_of_toZModPow.mp fun k => ?_
  obtain ⟨b,rfl,_⟩ := h.descend 0 k (by simpa using ha)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast,
    ← Nat.cast_pow, ZMod.natCast_self, zero_mul, Pi.zero_apply, map_zero]

theorem thin (h : TightCount f z n) [Finite (Cok f)] (y : V) :
    ∃ a, f a = ((p : ℤ_[p]) ^ n) • y := by
  obtain ⟨k,hk⟩ := Tight.torsion ℤ_[p] (Cok f) p.val
  have h0 : (LinearMap.range f).mkQ
      (((p : ℤ_[p]) ^ n) • ((p : ℤ_[p]) ^ k) • y) = 0 := by
    rw [map_smul, map_smul, Module.mem_annihilator.mp hk, smul_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨_,e⟩ := h0
  exact (h.descend y k e).imp fun _ => And.right

theorem cost_le_knot (h : TightCount f z n) [Finite (Cok f)] :
    Nat.card (Cok f) ≤ Nat.card (knot z n) := by
  choose y hy using (LinearMap.range f).mkQ_surjective
  choose a ha using fun i => h.thin (y i)
  let phi (i : Cok f) : knot z n := ⟨_,h.mem _ _ (ha i)⟩
  refine Nat.card_le_card_of_injective phi fun i j e => ?_
  have div (k) : (p : ℤ_[p]) ^ n ∣ a i k - a j k := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      sub_eq_zero]
    exact congrFun (congrArg Subtype.val e) k
  choose b hb using div
  rw [← hy i, ← hy j, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨b,(smul_right_inj (pow_ne_zero (n := n)
    (show (p : ℤ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr p.prop.ne_zero))).mp ?_⟩
  rw [← map_smul, ← (show a i - a j = ((p : ℤ_[p]) ^ n) • b from funext hb), map_sub,
    ha, ha, ← smul_sub]

end TightCount

/-! ## Defect comparison -/

variable [Fintype ι] [DecidableEq ι] {z}
variable {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {h : ℤ_[p]}
variable {D : Screen ℤ_[p] (Γ × ι)}

theorem shot_le (m : Model S ρ D) [Finite (D.Defect ℤ_[p])] :
    Nat.card (Shot S ρ n) ≤ (q) ^ Fintype.card ι * Nat.card (D.Defect ℤ_[p]) := by
  let := Module.compHom (ZMod (q)) red
  rw [Nat.card_congr (m.shotEquiv n)]
  change Nat.card (D.space (ZMod (q))) ≤ _
  rw [D.card_space_defect _ m.size, Nat.card_zmod]
  let r : ℤ_[p] →ₗ[ℤ_[p]] ZMod (q) :=
    { (red).toAddMonoidHom with map_smul' := map_mul red }
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective (D.raise r)
    (D.raise_surj (ZMod.ringHom_surjective red)))

theorem estimate (dim : Fintype.card L = Fintype.card ι)
    (dep : Deposited S ρ z h) (small : Nat.card (knot z n) < q) :
    LinearIndependent ℤ_[p] (uncurry ∘ z) ∧ h ≠ 0 ∧
    p.val ^ h.valuation * Nat.card (Shot S ρ n) ≤ (q) ^ Fintype.card ι * Nat.card (knot z n) := by
  obtain ⟨P,m,c⟩ := dep.backed
  let v (j) : P.space ℤ_[p] := ⟨uncurry (z j), (m.rel _).mpr (dep.rel j)⟩
  let φ := linearCombination ℤ_[p] v
  have H : TightCount φ z n := by
    refine ⟨fun a y e => (mem_knot ..).mpr fun g i => ?_, small⟩
    have h' := congrArg red (congrFun (congrArg Subtype.val e) (g,i))
    simpa [φ, Fintype.linearCombination_apply, v, ← Nat.cast_pow] using h'
  have size : P.Size (Fintype.card L) := dim.symm ▸ m.size
  change P.Credit (fun j => (v j).val) h at c
  obtain ⟨hr,h0⟩ := (Screen.credit_li c size).mp H.injective
  refine ⟨(linearIndependent_iff_injective_fintypeLinearCombination.mpr H.injective).map'
    (P.space ℤ_[p]).subtype (by simp), h0, ?_⟩
  have hd := P.defect_short ℤ_[p] size ((P.volume_finrank size).mpr hr)
  have := (finite_length_z ..).mpr hd
  have cost := credit_alog p P size c H.injective
  rw [Algebra.norm_self, MonoidHom.id_apply] at cost
  change Module.length ℤ_[p] (Cok φ) = _ at cost
  have hc : Module.length ℤ_[p] (Cok φ) ≠ ⊤ := by rw [cost]; exact _root_.ENat.natCast_ne_top _
  have := (finite_length_z ..).mpr hc
  refine (Nat.mul_le_mul_left _ (shot_le n m)).trans ?_
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ H.cost_le_knot
  rw [card_length_z _ _ hd, card_length_z _ _ hc, cost, length_alog,
    _root_.ENat.toNat_natCast, _root_.ENat.toNat_natCast, pow_add]

end Counting

/-- From the census at one finite precision, given deposits:
independence and unit credit for each packet in the family. -/
public theorem Census.prime
    {p : Primes} {ι L B : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [Fintype B]
    {S : B → Finset Primes} {ρ : B → RepMat Γ ι ℤ_[p]}
    {z : B → L → Γ → ι → ℤ_[p]} {h : B → ℤ_[p]}
    (c : Census S ρ z) (dim : Fintype.card L = Fintype.card ι)
    (dep : ∀ b, Deposited (S b) (ρ b) (z b) (h b)) (b : B) :
    IsUnit (h b) ∧ LinearIndependent ℤ_[p] (uncurry ∘ z b) := by
  obtain ⟨n,small,big⟩ := c
  specialize big fun i => (dep i).finite_shot n
  have e i := Counting.estimate n dim (dep i)
    (by
      refine lt_of_le_of_lt ?_ small
      exact _root_.Finset.single_le_prod (f := fun i => Nat.card (knot (z i) n))
        (fun _ _ => Nat.card_pos) (Finset.mem_univ i))
  have pos : 0 < ∏ i, Nat.card (Shot (S i) (ρ i) n) :=
    lt_of_lt_of_le (Finset.prod_pos (fun _ _ =>
      mul_pos (pow_pos (pow_pos p.prop.pos _) _) Nat.card_pos)) big
  have prod : ∏ i, p.val ^ (h i).valuation ≤ 1 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [one_mul, ← Finset.prod_mul_distrib]
    exact (_root_.Finset.prod_le_prod (fun i _ => (e i).2.2)).trans big
  have v : (h b).valuation = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← Nat.pow_le_pow_iff_right p.prop.one_lt, pow_zero]
    refine le_trans ?_ prod
    exact _root_.Finset.single_le_prod (f := fun i => p.val ^ (h i).valuation)
      (fun _ _ => pow_pos p.prop.pos _) (Finset.mem_univ b)
  refine ⟨?_,(e b).1⟩
  have h0 := (e b).2.1
  rw [PadicInt.unitCoeff_spec h0, v, pow_zero, mul_one]
  exact Units.isUnit _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
