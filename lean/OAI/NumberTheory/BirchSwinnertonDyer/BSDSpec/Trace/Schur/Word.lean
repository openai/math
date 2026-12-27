module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur

/-!
Basic operations on words.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Abelian
open scoped RepNotation

variable {G ι : Type} [Group G] {X : ι → Rho G} {V : Rho G} {d : ℕ}

lemma Word.equiv (h : Word X d V) {U : Rho G} (e : V.Iso U) : Word X d U := by
  obtain ⟨e⟩ := e
  exact h.summand e.symm.toIntertwiningMap e.toIntertwiningMap
    (fun x => e.toLinearEquiv.apply_symm_apply x)

lemma Word.replace (h : Word X d V) {Y : ι → Rho G} (e : ∀ i, (X i).Iso (Y i)) :
    Word Y d V := by
  induction h with
  | zero => exact .zero _
  | triv => exact .triv
  | letter i => exact (Word.letter i).equiv (e i).symm
  | prod _ _ h k => exact h.prod k
  | tprod _ _ h k => exact h.tprod k
  | summand _ i p hp h => exact h.summand i p hp

lemma Word.soft [TopologicalSpace G] [CompactSpace G]
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    (h : Word X d V) (hx : ∀ i, Soft ℓ (X i)) : Soft ℓ V := by
  induction h with
  | zero => exact soft_zero _
  | triv => exact soft_triv _
  | letter i => exact hx i
  | prod _ _ h k => exact h.prod k
  | tprod _ _ h k => exact h.tprod k
  | summand _ i p hp h => exact h.of_injective i (Function.LeftInverse.injective hp)

lemma Word.ker_le (h : Word X d V) (N : Subgroup G) (hx : ∀ i, N ≤ (X i).ρ.ker) :
    N ≤ V.ρ.ker := by
  induction h with
  | zero => rw [Rho.ker_zero]; exact le_top
  | triv => rw [Rho.ker_triv]; exact le_top
  | letter i => exact hx i
  | prod _ _ h k => rw [Rho.ker_prod]; exact le_inf h k
  | tprod _ _ h k => exact le_trans (le_inf h k) (Rho.le_ker_tprod ..)
  | summand _ i p hp h =>
    intro g hg
    rw [MonoidHom.mem_ker]
    apply LinearMap.ext
    intro x
    apply Function.LeftInverse.injective hp
    rw [i.comm, MonoidHom.mem_ker.mp (h hg)]
    rfl

lemma Word.pullback {H : Type} [Group H] (h : Word X d V) (f : H →* G) :
    Word (fun i => (X i).pull f) d (V.pull f) := by
  induction h with
  | zero => exact .zero _
  | triv => exact .triv
  | letter i => exact .letter i
  | prod _ _ h k => rw [Rho.pull_prod]; exact h.prod k
  | tprod _ _ h k => rw [Rho.pull_tprod]; exact h.tprod k
  | summand _ i p hp h =>
    exact h.summand
      (.ofLinearMap i.toLinearMap (fun g x => i.comm (f g) x))
      (.ofLinearMap p.toLinearMap (fun g x => p.comm (f g) x)) hp

structure Model (X : ι → Rho G) (r : Recipe ι) (d : ℕ) (V : Rho G) : Prop where
  word : Word X d V
  character (g : G) : V.char g = r.trace (fun i n => (X i).char (g ^ n))

variable {r : Recipe ι}

lemma Model.equiv (m : Model X r d V) {U : Rho G} (e : V.Iso U) :
    Model X r d U :=
  ⟨m.word.equiv e, fun g => by rw [← e.char_eq]; exact m.character g⟩

lemma Model.replace (m : Model X r d V) {Y : ι → Rho G} (e : ∀ i, (X i).Iso (Y i)) :
    Model Y r d V := by
  refine ⟨m.word.replace e, fun g => ?_⟩
  simp_rw [m.character, fun i => (e i).char_eq]

lemma Model.pullback {H : Type} [Group H] (m : Model X r d V) (f : H →* G) :
    Model (fun i => (X i).pull f) r d (V.pull f) := by
  refine ⟨m.word.pullback f, fun g => ?_⟩
  simp_rw [Rho.char_pull, m.character, map_pow]

open scoped TensorProduct

theorem tensor_dual (V W : Rho G) :
    (V.dual.tprod W.dual).Iso (V.tprod W).dual := by
  let e := dualTensorHomEquiv ℂ V (Module.Dual ℂ W) ≪≫ₗ
    TensorProduct.lift.equiv (RingHom.id ℂ) V W ℂ
  have he (x : Module.Dual ℂ V) (y : Module.Dual ℂ W) (a : V) (b : W) :
      e (x ⊗ₜ[ℂ] y) (a ⊗ₜ[ℂ] b) = x a * y b := by
    change TensorProduct.lift (dualTensorHomEquiv ℂ V _ _) _ = _
    rw [TensorProduct.lift.tmul]
    simp
  refine ⟨.ofLinearEquiv e ?_⟩
  intro g z
  induction z using _root_.TensorProduct.inductionOn with
  | add => simp_all only [map_add]
  | tmul x y =>
    apply TensorProduct.ext
    ext a b
    change e (TensorProduct.map (V.dual.ρ g) (W.dual.ρ g) (x ⊗ₜ[ℂ] y)) (a ⊗ₜ[ℂ] b) =
      e (x ⊗ₜ[ℂ] y) (TensorProduct.map (V.ρ g⁻¹) (W.ρ g⁻¹) (a ⊗ₜ[ℂ] b))
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, he, he]
    rfl

theorem product_dual (V W : Rho G) :
    (V.dual.prod W.dual).Iso (V.prod W).dual :=
  ⟨.ofLinearEquiv (Module.dualProdDualEquivDual ℂ V W)
    (fun _ _ => LinearMap.ext fun _ => rfl)⟩

private lemma self_dual_triv (V : Rho G) (hk : V.ρ.ker = ⊤) :
    V.Iso V.dual := by
  let e : V ≃ₗ[ℂ] V.dual :=
    LinearEquiv.ofFinrankEq _ _ V.dim_dual.symm
  refine ⟨.ofLinearEquiv e (fun g x => ?_)⟩
  have hk' := V.ker_dual.trans hk
  rw [MonoidHom.mem_ker.mp (hk.ge (show g ∈ (⊤ : Subgroup G) from trivial)),
    MonoidHom.mem_ker.mp (hk'.ge (show g ∈ (⊤ : Subgroup G) from trivial))]
  rfl

lemma Word.to_dual (h : Word X d V) :
    Word (fun i => (X i).dual) d V.dual := by
  induction h with
  | zero => exact (Word.zero _).equiv (self_dual_triv _ Rho.ker_zero)
  | triv => exact Word.triv.equiv (self_dual_triv _ Rho.ker_triv)
  | letter i => exact Word.letter i
  | prod _ _ h k => exact (h.prod k).equiv (product_dual _ _)
  | tprod _ _ h k => exact (h.tprod k).equiv (tensor_dual _ _)
  | summand _ i p hp h =>
    refine h.summand p.dualIntertwining i.dualIntertwining
      (fun f => LinearMap.ext fun x => ?_)
    exact congrArg f (hp x)

lemma Model.to_dual (m : Model X r d V) :
    Model (fun i => (X i).dual) r d V.dual :=
  ⟨m.word.to_dual, fun g => by simp_rw [Rho.char_dual, m.character, inv_pow]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
