module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Transit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionIndex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import Mathlib.RingTheory.Filtration

/-!
# Integral Selmer limit via the Kummer sequences
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models

open CategoryTheory BSD BSD.Common BSDSpec.Abelian
open scoped TensorProduct

open Function hiding eval

/-! ## Completion -/

section
variable (p : Nat.Primes) (M : Type) [AddCommGroup M]

namespace Completion
open PadicCompletion

def φ : ℤ_[p] ⊗[ℤ] M →ₗ[ℤ_[p]] PadicCompletion p M :=
  (of p).toIntLinearMap.liftBaseChange _

lemma φ_tmul (c : ℤ_[p]) (x : M) : φ p M (c ⊗ₜ x) = c • of p x := rfl

open IsLocalRing

lemma p_mem : (p.val : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span rfl

lemma bijective [Module.Finite ℤ M] : Bijective (φ p M) := by
  constructor
  · -- compare with completing the tensor product itself; Krull intersection
    let i := (TensorProduct.mk ℤ ℤ_[p] M 1).toAddMonoidHom
    have h : (map p i).comp (φ p M) = ofₗ p := by
      apply LinearMap.ext
      intro y
      induction y with
      | add y z hy hz => rw [map_add, hy, hz, map_add]
      | tmul c x =>
        rw [LinearMap.comp_apply, φ_tmul, map_smul, map_of, ← ofₗ_apply, ← map_smul]
        simp [i, TensorProduct.smul_tmul']
    rw [injective_iff_map_eq_zero]
    intro y hy
    have e : ofₗ p y = 0 := by rw [← h, LinearMap.comp_apply, hy, map_zero]
    have ein (n : ℕ) : y ∈ maximalIdeal ℤ_[p] ^ n •
        (⊤ : Submodule ℤ_[p] (ℤ_[p] ⊗[ℤ] M)) := by
      have := congrArg (eval n) e
      rw [ofₗ_apply, eval_of, map_zero, ModPow.mk_eq_zero] at this
      obtain ⟨z, hz⟩ := this
      rw [← hz, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (p_mem p) n) trivial
    exact (Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal ℤ_[p])
      Ideal.IsPrime.ne_top').le ((Submodule.mem_iInf _).mpr ein)
  · -- the completion is still finite type; surjectivity mod p suffices
    rw [← LinearMap.range_eq_top]
    refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson _) ?_)
    intro y _
    obtain ⟨x, hx⟩ := ModPow.mk_surjective p 1 (eval 1 y)
    refine Submodule.mem_sup.mpr ⟨of p x, ⟨1 ⊗ₜ x, by rw [φ_tmul, one_smul]⟩,
      y - of p x, ?_, add_sub_cancel ..⟩
    have e : eval 1 (y - of p x) = 0 := by rw [map_sub, eval_of, hx, sub_self]
    obtain ⟨z, hz⟩ := eval_eq_zero.mp e
    rw [← hz, pow_one, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact Submodule.smul_mem_smul (p_mem p) trivial

end Completion
end

/-! ## Pass to the limit in the Kummer sequences -/

lemma tower_zero {B : Type*} [AddCommGroup B] [Finite B] (ℓ : ℕ) (f : ℕ → B)
    (hf : ∀ n, ℓ • f (n+1) = f n) (h0 : f 0 = 0) (n : ℕ) : f n = 0 := by
  -- Since finite, ℓ on the set of terms is bijective.
  let s := Set.range f
  have hs {x} (h : x ∈ s) : ℓ • x ∈ s := by
    obtain ⟨_ | n, rfl⟩ := h
    · exact ⟨0, by rw [h0, smul_zero]⟩
    · exact ⟨n, (hf n).symm⟩
  let g : s → s := fun x => ⟨_, hs x.2⟩
  have surj : Surjective g := by
    rintro ⟨_, n, rfl⟩
    exact ⟨⟨_, n+1, rfl⟩, Subtype.ext (hf n)⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    have : (⟨f (n+1), n+1, rfl⟩ : s) = ⟨0, 0, h0⟩ := by
      apply Finite.injective_iff_surjective.mpr surj
      exact Subtype.ext ((hf n).trans (ih.trans (smul_zero ℓ).symm))
    exact congrArg Subtype.val this

variable {K : Type} [Field K] [NumberField K]

section

variable [Places K] (G : GS K) [G.IsAV] (C : Completions K) (ℓ : Nat.Primes)

abbrev transMap (n : ℕ) : G.SelLev (ℓ.val ^ (n + 1)) →+ G.SelLev (ℓ.val ^ n) :=
  G.selDown (pow_succ' _ _).symm

/-- Finite-level Kummer inclusion. -/
def inc (n : ℕ) : ModPow ℓ n (G.pts K) →+ G.SelLev (ℓ.val ^ n) :=
  ModPow.lift _ _ _ (fun x => G.smul_selLev _ (G.selKummer _ x))

lemma inc_mk (n : ℕ) (x) :
    inc G ℓ n (ModPow.mk _ _ x) = G.selKummer _ x := rfl

lemma injective (n) : Injective (inc G ℓ n) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨y, rfl⟩ := ModPow.mk_surjective ℓ n x
  rw [inc_mk, G.selKummer_eq_zero, ModPow.mk_eq_zero]
  exact id

open PadicCompletion

lemma down (n : ℕ) (x) :
    transMap G ℓ n (inc G ℓ (n+1) x) = inc G ℓ n (ModPow.desc (Nat.le_succ n) x) := by
  obtain ⟨y, rfl⟩ := ModPow.mk_surjective _ _ x
  rw [inc_mk, ModPow.desc_mk, inc_mk]
  exact G.selDown_selKummer _ _

lemma limit (f : ∀ n, G.SelLev (ℓ.val ^ n)) (hf : ∀ n, transMap G ℓ n (f (n+1)) = f n) :
    ∃ x, ∀ n, inc G ℓ n (eval n x) = f n := by
  have trivial : ∀ n, G.selObsSlice _ (f n) = 0 := by
    apply tower_zero ℓ.val
    · intro n
      rw [← hf n]
      exact (G.selObs_selDown _ _).symm
    have : f 0 = 0 := by
      rw [← one_nsmul (f 0), ← pow_zero ℓ.val]
      exact G.smul_selLev _ _
    rw [this, map_zero]
  choose y hy using fun n => (G.exact_selKummer _ _).mp (trivial n)
  obtain ⟨x, hx⟩ := exists_of_approximations (p := ℓ) y fun n => by
    apply injective G ℓ n
    rw [← ModPow.desc_mk (Nat.le_succ n), ← down,
      inc_mk, inc_mk, hy, hy, hf]
  exact ⟨x, fun n => by rw [← hx, inc_mk, hy]⟩

/-! ## Match the specification -/

abbrev bridge (n : ℕ) : Level G.spec C ℓ n ≃+ G.SelLev (ℓ.val ^ n) :=
  G.specSelLev C _

def π (n : ℕ) : Limit G.spec ℓ →+ Level G.spec C ℓ n :=
  (bridge G C ℓ n).symm.toAddMonoidHom.comp <| (inc G ℓ n).comp <|
  ((eval n).comp (Completion.φ ℓ _)).toAddMonoidHom

lemma π_proj (n x) : bridge G C ℓ n (π G C ℓ n x) =
    inc G ℓ n (eval n (Completion.φ ℓ (G.pts K) x)) :=
  (bridge G C ℓ n).apply_symm_apply _

lemma π_smul (n : ℕ) (a : ℤ_[ℓ]) (x) :
    π G C ℓ n (a • x) = (PadicInt.toZModPow n a).val • π G C ℓ n x := by
  apply (bridge G C ℓ n).injective
  rw [π_proj, map_smul, map_smul, ModPow.smul_eq_toZModPow, map_nsmul, π_proj, ← map_nsmul]
  rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ.val ^ n)), ZMod.natCast_zmod_val]

lemma π_unit (n : ℕ) (x : G.pts K) :
    bridge G C ℓ n (π G C ℓ n (1 ⊗ₜ x)) = G.selKummer _ x := by
  rw [π_proj, Completion.φ_tmul, one_smul, eval_of, inc_mk]

lemma trans_iff (n) (f : Level G.spec C ℓ (n+1) →+ Level G.spec C ℓ n) :
    Sel.MapsBase (ℓ.val • 𝟙 G.spec) f ↔
      ∀ x, bridge G C ℓ n (f x) = transMap G ℓ n (bridge G C ℓ (n+1) x) :=
  G.mapsBase_down_iff (pow_succ' _ _).symm _

lemma transition (n) :
    ∃! f : Level G.spec C ℓ (n+1) →+ Level G.spec C ℓ n,
      Sel.MapsBase (ℓ.val • 𝟙 G.spec) f := by
  apply existsUnique_of_exists_of_unique
  · exact ⟨(bridge G C ℓ n).symm.toAddMonoidHom.comp <| (transMap G ℓ n).comp
      (bridge G C ℓ (n+1)).toAddMonoidHom,
      (trans_iff ..).mpr (fun _ => (bridge G C ℓ n).apply_symm_apply _)⟩
  · exact fun _ _ h h' => DFunLike.coe_injective (Sel.Maps.unique h h')

lemma π_limit (y) (hy : Compatible G.spec C ℓ y) :
    ∃! x, ∀ n, π G C ℓ n x = y n := by
  have : Module.Finite ℤ (G.pts K) := AV.mordellWeil K ⟨G, inferInstance⟩
  obtain ⟨c, hc⟩ := limit G ℓ (fun n => bridge G C ℓ n (y n)) fun n => by
    obtain ⟨f, hf⟩ := (transition G C ℓ n).exists
    rw [← (trans_iff ..).mp hf, hy n f hf]
  obtain ⟨x, rfl⟩ := (Completion.bijective ℓ (G.pts K)).surjective c
  refine ⟨x, fun n => (bridge G C ℓ n).injective ?_, fun z hz => ?_⟩
  · rw [π_proj, hc]
  apply (Completion.bijective ℓ (G.pts K)).injective
  ext n
  apply injective G ℓ n
  rw [← π_proj, hz, hc]

lemma action (i : K →+* K) (f : G.spec.bc i ⟶ G.spec) (n) :
    ∃! u : Level G.spec C ℓ n →+ Level G.spec C ℓ n, Sel.Maps i f u := by
  apply existsUnique_of_exists_of_unique _ (fun _ _ h h' =>
    DFunLike.coe_injective (Sel.Maps.unique h h'))
  obtain ⟨f, rfl⟩ := GS.spec_surjective (X := G.bc i) f
  refine ⟨(bridge G C ℓ n).symm.toAddMonoidHom.comp <| (f.onSel _).comp <|
      (G.selBc _ i).comp (bridge G C ℓ n).toAddMonoidHom, ?_⟩
  exact (G.maps_slice_iff (.lev _) i f _).mpr (fun _ =>
    (bridge G C ℓ n).apply_symm_apply _)

lemma π_action (i : K →+* K) (f : G.spec.bc i ⟶ G.spec) (n)
    (u : Level G.spec C ℓ n →+ Level G.spec C ℓ n) (h : Sel.Maps i f u) (x) :
    π G C ℓ n ((onPoints G.spec i f).baseChange ℤ_[ℓ] x) =
      u (π G C ℓ n x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    have e : π G C ℓ n (1 ⊗ₜ onPoints G.spec i f x) = u (π G C ℓ n (1 ⊗ₜ x)) := by
      obtain ⟨f, rfl⟩ := GS.spec_surjective (X := G.bc i) f
      apply (bridge G C ℓ n).injective
      rw [π_unit]
      refine Eq.trans ?_ ((G.maps_slice_iff (.lev _) i f _).mp h _).symm
      change _ = f.onSel _ (G.selBc _ i (bridge G C ℓ n _))
      rw [π_unit, GS.selBc_selKummer, GS.onSel_selKummer]
      rfl
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      map_smul, LinearMap.baseChange_tmul, π_smul, π_smul, map_nsmul, e]

lemma system : Nonempty (Models.System G.spec C ℓ) := by
  exact ⟨{
    proj := π G C ℓ
    killed := fun n y => (bridge G C ℓ n).injective
      (by rw [map_nsmul, map_zero]; exact G.smul_selLev _ _)
    scalar := π_smul G C ℓ
    kummer := fun n x y => by
      rw [← (bridge G C ℓ n).injective.eq_iff, π_unit]
      exact (G.specSel_kummer_iff _ x y).symm
    transition := transition G C ℓ
    compatible := fun x n f hf => by
      apply (bridge G C ℓ n).injective
      rw [(trans_iff ..).mp hf, π_proj, π_proj, down, desc_eval]
    limit := π_limit G C ℓ
    actions := action G C ℓ
    naturality := π_action G C ℓ
  }⟩

end

public theorem sel_limit (A : Points K) (C : Completions K) (ℓ : Nat.Primes) (h : A.IsAV) :
    Nonempty (Models.System A C ℓ) := by
  let := Places.canonical K
  exact system h.av.toGS C ℓ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models
