module

public import OAI.CategoryTheory.Langlands.Skew.Batch.Unit
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Depth structure descends to packet limits
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew.Batch

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}
variable [Serre.Available.{0}]

theorem χ_nat_apply (t) {X Y : B.cat U} (f : Mor X Y) (x) :
    (f ▷ₐ B.unit U t) (χ t X x) = χ t Y (f x) := by
  rw [← Mor.seq_apply, ← χ_nat, Mor.seq_apply]

theorem push_tail_le (t) {X Y : B.cat U} (f : Mor X Y) :
    f.push (tail t X) ≤ tail t Y := by
  rw [← χ_ker, ← χ_ker]
  rintro _ ⟨x, hx, rfl⟩
  rw [Mor.mem_ker, ← χ_nat_apply, Mor.mem_ker.mp hx, Mor.map_zero]

theorem push_tail (t) {X Y : B.cat U} {f : Mor X Y} (hf : f.Epic) :
    f.push (tail t X) = tail t Y := by
  refine le_antisymm (push_tail_le _ _) ?_
  rw [← χ_ker, ← χ_ker]
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  have r := (tRight_rightExact (B.unit U t) f.exact_ker hf).1
  obtain ⟨z, hz⟩ := (r (χ t X x)).mp ((χ_nat_apply ..).trans hy)
  obtain ⟨w, rfl⟩ := χ_epic _ _ z
  refine ⟨x - f.ker.incl w, ?_, ?_⟩
  · rw [Mor.mem_ker, Mor.map_sub, sub_eq_zero, ← χ_nat_apply]
    exact hz.symm
  · rw [Mor.map_sub, Mor.mem_ker.mp (f.ker.incl_mem w), sub_zero]

theorem tail_on (t) {X Y : B.cat U} (f : Mor X Y) :
    f.range.incl.push (tail t f.range.obj) = f.push (tail t X) := by
  rw [← push_tail _ f.factor_epic, ← Mor.seq_push, Mor.factor_incl]

theorem add_tail {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : B.cat U) :
    tail (s + t) X = (tail t X).incl.push (tail s (tail t X).obj) := by
  let S := fun i j => D t (X.rep i j)
  let f := (B.plan U).inclPi X S
  change _ = f.range.incl.push (tail s f.range.obj)
  rw [tail_on]
  unfold f ULPlan.inclPi tail
  rw [← ULPlan.subPi_push]
  exact congrArg _ (funext fun i => funext fun j => D_add hs ht (X.rep i j))

def kernel (t : ℝ) (X : B.cat U) : Sb X :=
  (B.plan U).subPi X fun i j => K t (X.rep i j)

omit [Serre.Available] in
private theorem balance_inf {N : Model} (e : N.w.Ω) (t) {x : N.C} (s : Sb x) :
    (N.w.ev e).sb (K t x ⊓ s) = N.w.ev e (s.obj ⊗ₒ N.w.I t) := by
  rw [← Model.h_eq, ← Length.sb_K, ← pull_K _ s.incl_monic,
    ← (N.w.ev e).sb_push_monic s.incl_monic, Mor.push_pull, Sb.range_incl]

theorem len_eq {X Y : B.cat U}
    (h : ∀ i e, size (X.rep i) e = size (Y.rep i) e) : len _ X = len _ Y :=
  tendsto_nhds_unique_of_eventuallyEq (B.tendsto_mean U X) (B.tendsto_mean U Y)
    (Eventually.of_forall fun i => integral_congr_ae (Eventually.of_forall (h i)))

theorem balance (t) {X : B.cat U} (S : Sb X) :
    (len _).sb (kernel t X ⊓ S) = len _ (S.obj ⊗ₒ B.unit U t) := by
  obtain ⟨s, rfl⟩ := (B.plan U).subPi_surjective X S
  rw [kernel, ← ULPlan.subPi_inf, Length.sb,
    ← (len _).iso ((B.plan U).srcPiIso _ _)]
  refine Eq.trans ?_ ((len _).iso ((tRight (B.unit U t)).iso ((B.plan U).srcPiIso X s)))
  exact len_eq fun i e => balance_inf e.2 t (s i e.1)

theorem le_kernel (t) {X : B.cat U} (S : Sb X) :
    S ≤ kernel t X ↔ tail t S.obj = ⊥ := by
  rw [← inf_eq_right, ← χ_ker, ← Mor.monic_iff_ker, (len_faithful _).monic_iff,
    Length.rk_epic _ (χ_epic _ _), ← balance]
  exact ⟨congrArg (len _).sb, (len_faithful _).sb_eq inf_le_right⟩

instance : Depths (B.plan U).cat where
  D := tail
  K := kernel
  D_nonpos ht X := by
    unfold tail
    simp_rw [D_nonpos ht, ULPlan.subPi_top]
  D_add := add_tail
  push_D_le := push_tail_le
  le_push_D _ {_ _ _} hf := (push_tail _ hf).ge
  le_K_iff := le_kernel

theorem h_eq (ℓ : Length (B.cat U) ℝ) (X : B.cat U) (t) :
    ℓ.h X t = ℓ (X ⊗ₒ B.unit U t) := by
  rw [← ℓ.rk_epic (χ_epic t X), ℓ.rk_eq_quot_ker, χ_ker]
  rfl

theorem torsion (X : B.cat U) : ∃ d, Killed d X := by
  obtain ⟨d, hd, h⟩ := (B.moderate U X).1
  refine ⟨d, ?_⟩
  rw [Killed, ← (len_faithful _).sb_eq_zero, Length.sb_D, h_eq, sub_eq_zero]
  refine tendsto_nhds_unique_of_eventuallyEq (B.tendsto_mean U X)
    (B.tendsto_mean U (X ⊗ₒ B.unit U d)) ?_
  filter_upwards [h] with i k
  refine integral_congr_ae (k.1.mono fun e g => ?_)
  exact ((width_iff _ _ hd).mp g).symm.trans (Model.h_eq _ _ _)

end OAI.CategoryTheory.Langlands.Skew.Batch
