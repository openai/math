module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel.Character

/-!
# Order-p characters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

abbrev Psi (H : Level p) (ψ : J p → ZMod p) : Prop :=
  (enamel p).Psi H ψ

abbrev KernelOf (H K : Level p) (ψ : J p → ZMod p) : Prop :=
  (enamel p).KernelOf H K ψ

abbrev Surj (H : Level p) (ψ : J p → ZMod p) : Prop :=
  (enamel p).Surj H ψ

abbrev Wild (H K : Level p) (ψ : J p → ZMod p) (b : ℕ) : Prop :=
  (enamel p).Wild H K ψ b

variable {H K : Level p} {ψ : J p → ZMod p} {σ : J p} {b : ℕ}

lemma Wild.psi (h : Wild H K ψ b) : Psi H ψ := h.toPsi

lemma Wild.ker (h : Wild H K ψ b) : KernelOf H K ψ := h.kernel

lemma Wild.surj (h : Wild H K ψ b) : Surj H ψ := h.onto

lemma Psi.one (h : Psi H ψ) : ψ 1 = 0 := h.smooth.self_of_nhds

lemma Psi.inv (h : Psi H ψ) (hσ : σ ∈ H) : ψ σ⁻¹ = -ψ σ :=
  eq_neg_of_add_eq_zero_left (by rw [← h.mul (inv_mem hσ) hσ, inv_mul_cancel, h.one])

lemma Psi.pow (h : Psi H ψ) (hσ : σ ∈ H) (n : ℕ) : ψ (σ ^ n) = n * ψ σ := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h.mul (pow_mem hσ n) hσ, ih, Nat.cast_succ, add_one_mul]

lemma Psi.restrict (h : Psi H ψ) (le : K ≤ H) : Psi K ψ :=
  ⟨fun hσ hτ => h.mul (le hσ) (le hτ), h.smooth⟩

lemma Psi.surj (h : Psi H ψ) (hσ : σ ∈ H) (hne : ψ σ ≠ 0) :
    Surj H ψ :=
  fun a => ⟨_, pow_mem hσ (a / ψ σ).val, by
    rw [h.pow hσ, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hne]⟩

lemma KernelOf.le (k : KernelOf H K ψ) : K ≤ H :=
  fun _ hσ => ((k _).mp hσ).1

lemma KernelOf.zero (k : KernelOf H K ψ) (hσ : σ ∈ K) : ψ σ = 0 :=
  ((k _).mp hσ).2

lemma KernelOf.ne (k : KernelOf H K ψ) (hσ : σ ∈ H) (hn : σ ∉ K) : ψ σ ≠ 0 :=
  fun he => hn ((k _).mpr ⟨hσ, he⟩)

lemma KernelOf.notMem (k : KernelOf H K ψ) (hne : ψ σ ≠ 0) : σ ∉ K :=
  fun hs => hne (k.zero hs)

lemma Surj.exists_ne (h : Surj H ψ) : ∃ σ ∈ H, ψ σ ≠ 0 := by
  obtain ⟨σ, hs, he⟩ := h 1
  exact ⟨σ, hs, he.symm ▸ one_ne_zero⟩

lemma KernelOf.unique {K' : Level p} (k : KernelOf H K ψ) (k' : KernelOf H K' ψ) : K = K' := by
  ext σ
  exact (k _).trans (k' _).symm

lemma Psi.exists_kernel (h : Psi H ψ) : ∃ K, KernelOf H K ψ := by
  let S : Subgroup (J p) :=
    { carrier := {σ | σ ∈ H ∧ ψ σ = 0}
      one_mem' := ⟨one_mem H, h.one⟩
      mul_mem' := fun hs ht => ⟨mul_mem hs.1 ht.1,
        by rw [h.mul hs.1 ht.1, hs.2, ht.2, zero_add]⟩
      inv_mem' := fun hs => ⟨inv_mem hs.1, by rw [h.inv hs.1, hs.2, neg_zero]⟩ }
  have ho := S.isOpen_of_mem_nhds
    (inter_mem (H.isOpen.mem_nhds (one_mem H)) h.smooth)
  exact ⟨⟨S, ho⟩, fun _ => Iff.rfl⟩

private def hom (h : Psi H ψ) : H.toSubgroup →* Multiplicative (ZMod p) where
  toFun x := .ofAdd (ψ x.val)
  map_one' := congrArg Multiplicative.ofAdd h.one
  map_mul' x y := congrArg Multiplicative.ofAdd (h.mul x.2 y.2)

private lemma ker_hom (h : Psi H ψ) (k : KernelOf H K ψ) :
    (hom h).ker = K.toSubgroup.subgroupOf H.toSubgroup := by
  ext σ
  change ψ σ.val = 0 ↔ σ.val ∈ K
  exact (k _).trans (and_iff_right σ.2) |>.symm

lemma Psi.under (h : Psi H ψ) (k : KernelOf H K ψ) : Under H K :=
  ⟨k.le, (ker_hom h k) ▸ (hom h).normal_ker⟩

lemma Psi.rel_eq (h : Psi H ψ) (k : KernelOf H K ψ) (hs : Surj H ψ) :
    rel H K = p := by
  have hv : Function.Surjective (hom h) := by
    intro a
    obtain ⟨σ, hσ, he⟩ := hs a.toAdd
    exact ⟨⟨_, hσ⟩, congrArg Multiplicative.ofAdd he⟩
  rw [rel, Subgroup.relIndex, ← ker_hom h k]
  let e := QuotientGroup.quotientKerEquivOfSurjective _ hv
  exact (Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd)).trans (Nat.card_zmod _)

lemma Psi.step (h : Psi H ψ) (k : KernelOf H K ψ) (hs : Surj H ψ) : Step H K :=
  ⟨k.le, (h.under k).normal, show (rel H K).Prime from (h.rel_eq k hs).symm ▸ p.2⟩

theorem Wild.step (h : Wild H K ψ b) : Step H K :=
  h.psi.step h.ker h.surj

theorem Wild.rel_eq (h : Wild H K ψ b) : rel H K = p :=
  h.psi.rel_eq h.ker h.surj

lemma exists_psi (h : Step H K) (hrel : rel H K = p) :
    ∃ ψ, Psi H ψ ∧ KernelOf H K ψ ∧ Surj H ψ := by
  classical
  let M := K.toSubgroup.subgroupOf H.toSubgroup
  have : M.Normal := h.normal
  let e : H.toSubgroup ⧸ M ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hrel ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _))
  let g := e.toMonoidHom.comp (QuotientGroup.mk' M)
  let f (σ : J p) := if hσ : σ ∈ H then (g ⟨_, hσ⟩).toAdd else 0
  have k : KernelOf H K f := by
    intro σ
    by_cases hσ : σ ∈ H
    · rw [and_iff_right hσ, show f σ = _ from _root_.dite_eq_left hσ]
      change _ ↔ e ↑(⟨_, hσ⟩ : H.toSubgroup) = 1
      rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
      rfl
    · exact ⟨fun hk => (hσ (h.le hk)).elim, fun hk => (hσ hk.1).elim⟩
  refine ⟨f, ⟨?_, ?_⟩, k, ?_⟩
  · intro σ τ hσ hτ
    dsimp only [f]
    rw [_root_.dite_eq_left hσ, _root_.dite_eq_left hτ, _root_.dite_eq_left (mul_mem hσ hτ)]
    exact congrArg Multiplicative.toAdd (g.map_mul ⟨_, hσ⟩ ⟨_, hτ⟩)
  · filter_upwards [K.isOpen.mem_nhds (one_mem K)] with σ hs using k.zero hs
  · intro a
    obtain ⟨σ, he⟩ := (e.surjective.comp (QuotientGroup.mk'_surjective M)) (.ofAdd a)
    refine ⟨σ.val, σ.2, ?_⟩
    dsimp only [f]
    rw [_root_.dite_eq_left (show σ.val ∈ H from σ.2)]
    exact congrArg Multiplicative.toAdd he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
