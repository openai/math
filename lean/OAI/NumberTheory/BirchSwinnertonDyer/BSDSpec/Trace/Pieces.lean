module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Criterion

/-!
# Isolating the potential main term

The cyclotomic multiplicity space is a right adjoint (untwist and
then take kernel invariants). This lets us use Hom-dimensions to
control twists by finite quotient representations, in particular
after splitting off a main term.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Abelian Function
open scoped RepNotation BigOperators

variable {G D : Type} [Group G] [Group D]

namespace Rho

variable (V W : Rho G)

lemma invDim_le : V.invDim ≤ V.dim :=
  V.ρ.invariants.finrank_le

lemma invDim_zero : (zero G).invDim = 0 :=
  Nat.eq_zero_of_le_zero ((zero G).invDim_le.trans_eq dim_zero)

lemma invDim_of_triv (h : ∀ g, V.ρ g = 1) : V.invDim = V.dim := by
  have ht : V.ρ.invariants = ⊤ := top_unique fun x _ g => by rw [h]; rfl
  rw [invDim, ht, finrank_top]
  rfl

lemma invDim_triv : (triv G).invDim = 1 :=
  ((triv G).invDim_of_triv (fun _ => rfl)).trans dim_triv

lemma invDim_pull (π : D →* G) (hs : Surjective π) :
    (V.pull π).invDim = V.invDim :=
  congrArg (fun M : Submodule ℂ V => Module.finrank ℂ M) (V.ρ.invariants_pull π hs)

lemma expect_char [Fintype G] : (𝔼 g, V.char g) = V.invDim := by
  simpa [char, invDim, Finset.expect, NNRat.smul_def, Nat.card_eq_fintype_card]
    using V.ρ.character_invariants_dim

lemma expect_char_mul [Fintype G] :
    (𝔼 g, W.char g * V.char g⁻¹) = V.homDim W := by
  simpa [char, homDim, Finset.expect, NNRat.smul_def, Nat.card_eq_fintype_card]
    using V.ρ.character_hom_dim W.ρ

lemma homDim_zero_of_dim {V : Rho G} (h : V.dim = 0) (W : Rho G) :
    W.homDim V = 0 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h
  rw [homDim, Module.finrank_zero_iff]
  exact ⟨fun _ _ => DFunLike.ext _ _ fun _ => Subsingleton.elim ..⟩

lemma homDim_twist (χ : G →* ℂ) :
    (V.twist χ).homDim W = V.homDim (W.twist (invMonoidHom.comp χ)) := by
  rw [homDim_eq_invDim, homDim_eq_invDim, dual_twist, twist_tprod, tprod_twist]

lemma homDim_twist_twist (χ : G →* ℂ) :
    (V.twist χ).homDim (W.twist χ) = V.homDim W := by
  rw [homDim_twist, twist_twist_cancel]

lemma homDim_line (χ : G →* ℂ) :
    (line χ).homDim V = (V.twist (invMonoidHom.comp χ)).invDim :=
  ((triv G).homDim_twist V χ).trans (homDim_triv _)

lemma irred_line (χ : G →* ℂ) : (line χ).Irred := by
  rw [irred_iff, ← ((line χ).semisimple_iff.mp (semisimple_line χ)),
    line, homDim_twist_twist, homDim_triv, invDim_triv]

lemma irred_triv : (triv G).Irred := by rw [← line_one]; exact irred_line 1

variable {V W}

lemma Semisimple.split_of_injective (hs : V.Semisimple)
    (i : W.ρ →ᵣ V.ρ) (hi : Injective i) :
    ∃ U, V.Iso (W.prod U) := by
  let P := i.range
  have e : W.Iso (V.sub P) :=
    ⟨.ofLinearEquiv (LinearEquiv.ofInjective i.toLinearMap hi)
      (fun g x => Subtype.ext (i.comm g x))⟩
  obtain ⟨Q, hQ⟩ := Representation.IsSemisimpleRepresentation.complement hs P
  exact ⟨V.sub Q, ((e.prod (.refl _)).trans ⟨P.split Q hQ⟩).symm⟩

lemma Semisimple.split_irred (hs : V.Semisimple) (hw : W.Irred)
    (h : W.homDim V ≠ 0) :
    ∃ U, V.Iso (W.prod U) := by
  have := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero h)
  obtain ⟨f, hf⟩ := exists_ne (0 : W.ρ →ᵣ V.ρ)
  exact hs.split_of_injective f ((Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf)

lemma Semisimple.of_prod_right (hs : (V.prod W).Semisimple) : W.Semisimple :=
  hs.of_injective (.inr _ _ _) fun _ _ h => congrArg Prod.snd h

lemma Semisimple.of_prod_left (hs : (V.prod W).Semisimple) : V.Semisimple :=
  hs.of_injective (.inl _ _ _) fun _ _ h => congrArg Prod.fst h

variable (V)
variable (π : G →* D) (hπ : Surjective π)

def kerIncl : ((V.invKer π hπ).pull π).ρ →ᵣ V.ρ :=
  .ofLinearMap (V.pull π.ker.subtype).ρ.invariants.subtype (by
    intro g x
    let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
    have he : e.symm (π g) = (g : G ⧸ π.ker) := e.symm_apply_apply ↑g
    change ((V.ρ.quotientToInvariants π.ker (e.symm (π g)) x).val : V) = _
    rw [he]
    rfl)

lemma homDim_invKer (θ : Rho D) :
    θ.homDim (V.invKer π hπ) = (θ.pull π).homDim V := by
  let e : (θ.ρ →ᵣ (V.invKer π hπ).ρ) →ₗ[ℂ] ((θ.pull π).ρ →ᵣ V.ρ) := {
    toFun f := (V.kerIncl π hπ).comp (f.pullMap π)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  refine (LinearEquiv.ofBijective e ⟨?_, ?_⟩).finrank_eq
  · intro f g h
    exact DFunLike.ext _ _ fun x => Subtype.ext (DFunLike.congr_fun h x)
  · intro f
    have hf (x) : f x ∈ (V.pull π.ker.subtype).ρ.invariants := by
      intro g
      change V.ρ g (f x) = f x
      rw [← f.comm]
      change f (θ.ρ (π g) x) = _
      rw [show π g = 1 from g.2, map_one]; rfl
    refine ⟨.ofLinearMap (f.toLinearMap.codRestrict _ hf) ?_, rfl⟩
    intro y x
    obtain ⟨g, rfl⟩ := hπ y
    exact Subtype.ext ((f.comm g x).trans ((V.kerIncl π hπ).comm g ⟨_, hf x⟩).symm)

lemma invDim_invKer : (V.invKer π hπ).invDim = V.invDim := by
  rw [← homDim_triv, homDim_invKer]
  exact homDim_triv V

lemma dim_invKer :
    (V.invKer π hπ).dim = (V.pull π.ker.subtype).invDim := rfl

lemma dim_invKer_pull (θ : Rho D) : ((θ.pull π).invKer π hπ).dim = θ.dim := by
  rw [dim_invKer, invDim_of_triv]
  · rfl
  · intro g
    change θ.ρ (π g) = _
    rw [show π g = 1 from g.2, map_one]

lemma homDim_pull_tprod (θ : Rho D) :
    ((θ.pull π).tprod V).invDim = θ.dual.homDim (V.invKer π hπ) := by
  rw [homDim_invKer, pull_dual, homDim_eq_invDim]
  exact ((θ.pull π).dual_dual.tprod (.refl V)).invDim_eq.symm

end Rho

namespace Transfer

lemma m_le {α : ℝ} (hα : 0 ≤ α) : (m α : ℝ) ≤ α := by
  unfold m; split
  · exact Nat.floor_le hα
  · simpa

lemma Active.lt {α : ℝ} (h : Active α) : α < m α + (1 : ℝ)/2 := by
  rw [m, _root_.ite_eq_left h]
  unfold Active at h
  linarith

lemma active_of_close {α : ℝ} {n : ℕ} (lo : α - 1/2 < n) (hi : n ≤ α) :
    Active α ∧ m α = n := by
  have e : ⌊α⌋₊ = n := Nat.floor_eq_on_Ico _ _ ⟨hi, by linarith⟩
  have h : Active α := by rwa [Active, e]
  exact ⟨h, by rw [m, _root_.ite_eq_left h, e]⟩

lemma active_nat (n : ℕ) : Active n :=
  (active_of_close (α := n) (n := n) (by linarith) le_rfl).1

lemma m_nat (n : ℕ) : m n = n := by rw [m, _root_.ite_eq_left (active_nat n), Nat.floor_natCast]

variable {K : Type} [Field K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (α : ℝ)
    (V W : Rho (Galois K))
    (π : Galois K →* D) (hπ : Surjective π)
    (n : ℕ)

lemma invDim_untwist :
    (untwist ℓ V n).invDim = (Rho.line (cyclo K ℓ ^ n)).homDim V :=
  (V.homDim_line _).symm

lemma piece_dim_le : (piece ℓ V π hπ n).dim ≤ V.dim :=
  ((untwist ℓ V n).pull π.ker.subtype).invDim_le

lemma head_dim_le : (head ℓ α V π hπ).dim ≤ V.dim := by
  unfold head; split
  · exact piece_dim_le ..
  · simp

lemma head_invDim : (head ℓ α V π hπ).invDim = tate ℓ α V := by
  unfold head tate; split
  · rw [piece, Rho.invDim_invKer]
  · exact Rho.invDim_zero

lemma tate_le_head : tate ℓ α V ≤ (head ℓ α V π hπ).dim :=
  (head_invDim ..).symm.trans_le (Rho.invDim_le _)

lemma tate_le : tate ℓ α V ≤ V.dim := by
  unfold tate; split
  · exact (untwist ..).invDim_le
  · exact Nat.zero_le _

lemma expect_head_char [Fintype D] :
    (𝔼 g, (head ℓ α V π hπ).char g) = tate ℓ α V := by
  rw [Rho.expect_char, head_invDim]

lemma piece_tprod (θ : Rho D) :
    (Rho.line (cyclo K ℓ ^ n)).homDim ((θ.pull π).tprod V) =
      θ.dual.homDim (piece ℓ V π hπ n) := by
  rw [← invDim_untwist, piece, untwist, untwist, ← Rho.tprod_twist, ← Rho.homDim_pull_tprod]

lemma dim_piece_prod :
    (piece ℓ (V.prod W) π hπ n).dim =
      (piece ℓ V π hπ n).dim + (piece ℓ W π hπ n).dim :=
  Rho.invDim_prod ((untwist ℓ V n).pull π.ker.subtype) ((untwist ℓ W n).pull π.ker.subtype)

lemma dim_piece_pull (θ : Rho D) :
    (piece ℓ ((θ.pull π).twist (cyclo K ℓ ^ n)) π hπ n).dim = θ.dim := by
  rw [piece, untwist, Rho.twist_twist_cancel, Rho.dim_invKer_pull]

lemma dim_piece_iso {V W : Rho (Galois K)} (e : V.Iso W) :
    (piece ℓ V π hπ n).dim = (piece ℓ W π hπ n).dim :=
  ((e.twist _).pull π.ker.subtype).invDim_eq

lemma tate_iso {V W : Rho (Galois K)} (e : V.Iso W) :
    tate ℓ α V = tate ℓ α W := by
  unfold tate; split
  · exact (e.twist _).invDim_eq
  · rfl

lemma split_piece (hs : V.Semisimple) :
    ∃ U, V.Iso ((((piece ℓ V π hπ n).pull π).twist (cyclo K ℓ ^ n)).prod U) := by
  have : (untwist ℓ V n).Semisimple := hs.twist _
  obtain ⟨W, e⟩ := this.split_of_injective
    ((untwist ℓ V n).kerIncl π hπ) Subtype.val_injective
  have e' := e.twist (cyclo K ℓ ^ n)
  rw [untwist, Rho.twist_twist_cancel', Rho.prod_twist] at e'
  exact ⟨_, e'⟩

lemma split_head (hs : V.Semisimple) :
    ∃ U, V.Iso ((((head ℓ α V π hπ).pull π).twist (cyclo K ℓ ^ m α)).prod U) := by
  unfold head; split
  · exact split_piece _ _ _ _ _ hs
  · let T := ((Rho.zero D).pull π).twist (cyclo K ℓ ^ m α)
    exact hs.split_of_injective (0 : T.ρ →ᵣ V.ρ) (fun x y _ => funext fun i => i.elim)

lemma ClassFn.one : ClassFn (1 : D → ℂ) := fun _ _ => rfl

lemma ClassFn.char (U : Rho D) : ClassFn U.char := U.char_conj

variable {ℓ α V}
variable {E E' : IntermediateField ℚ ℂ}

lemma budget_one [Fintype D] : Budget E (1 : D → ℂ) (Module.finrank ℚ E) := by
  intro θ hθ hm
  classical
  have hh : θ.homDim (.triv D) ≠ 0 := by
    rw [← Nat.cast_ne_zero (R := ℂ), ← Rho.expect_char_mul]
    simpa using hm
  rw [hθ.homDim Rho.irred_triv] at hh
  have iso : θ.Iso (.triv D) := by_contra fun h => hh (_root_.ite_eq_right h)
  have he : compositum E θ = E := by
    refine sup_eq_left.mpr (IntermediateField.adjoin_le_iff.mpr ?_)
    rw [iso.char_eq]
    rintro _ ⟨x, rfl⟩
    simp
  rw [he, iso.dim_eq]
  simp

variable [NumberField K]

lemma cost_nonneg {n B : ℕ} (hα : 0 ≤ α) : 0 ≤ cost K n B α :=
  mul_nonneg (Nat.cast_nonneg _) hα

lemma cost_mono {n n' B B' : ℕ} (hn : n ≤ n') (hb : B ≤ B') (hα : 0 ≤ α) :
    cost K n B α ≤ cost K n' B' α := by unfold cost; gcongr

open Filter

variable {F : Frame K}

lemma Quality.ss (h : Quality F ℓ E α V) :
    Quality F ℓ E α V.ss :=
  ⟨h.finite, h.nonneg, V.char_ss_fun.symm ▸ h.weak,
    h.unram.mono (fun _ hv => hv.trans V.ker_le_ss), V.char_ss_fun.symm ▸ h.small⟩

lemma Quality.change_field (h : Quality F ℓ E α V) (hf : FiniteDimensional ℚ E')
    (he : ∀ᶠ v in cofinite, V.char (F.frob v) ∈ E') : Quality F ℓ E' α V := by
  obtain ⟨C, hC, hc⟩ := h.small
  exact ⟨hf, h.nonneg, h.weak, h.unram, C, hC, he.mp (hc.mono fun _ hs hx => ⟨hx, hs.2⟩)⟩

lemma Quality.enlarge (h : Quality F ℓ E α V) (he : E ≤ E') (hf : FiniteDimensional ℚ E') :
    Quality F ℓ E' α V := by
  obtain ⟨_, _, hc⟩ := h.small
  exact h.change_field hf (hc.mono fun _ hs => he hs.1)

end Transfer

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
