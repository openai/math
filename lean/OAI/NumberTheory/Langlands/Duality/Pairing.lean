module

public import OAI.NumberTheory.Langlands.Duality.RationalLattice
public import OAI.NumberTheory.Langlands.Duality.Characters
public import OAI.GroupTheory.Langlands.GC.Perfect

/-!
# Tate pairings on coefficient modules

Abstracted with character `χ` (later cyclotomic) and dualizing module D
(later roots of unity). Compatibility with reduction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open GroupTheory.Langlands.GC (GMod)
open Function Module
open scoped Space

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Bilinear pairing transforming under χ. -/
structure Form (χ : G → ℚ_[p]) (X Y : FRep ℚ_[p] G) where
  b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]
  equiv (g : G) (x y) : b (X.ρ g x) (Y.ρ g y) = χ g * b x y

/-- Equivariant additive character identifying the Tate line modulo ℤp
with a subgroup of D. -/
structure Phase (χ : G → ℚ_[p]) (D : GMod G) where
  f : ℚ_[p] →+ D
  equiv (g : G) (x) : f (χ g * x) = D.ρ g (f x)
  ker (x) : f x = 0 ↔ ‖x‖ ≤ 1

variable {χ : G → ℚ_[p]} {X Y : FRep ℚ_[p] G} {D : GMod G}

variable {J : Type} [Group J] [TopologicalSpace J]

theorem Phase.continuous (w : Phase χ D) : Continuous w.f := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero]
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.closedBall_mem_nhds 0 one_pos] with x hx
  exact ((w.ker x).mpr (mem_closedBall_zero_iff.mp hx)).symm

def Phase.restrict (w : Phase χ D) (r : J →ₜ* G) :
    Phase (χ ∘ r) (D.res r) :=
  ⟨w.f, fun g => w.equiv (r g), w.ker⟩

def Phase.map (w : Phase χ D) {D'} (h : GMod.Hom D D') (hi : Injective h.f) :
    Phase χ D' where
  f := h.f.comp w.f
  equiv g x := by simp [w.equiv, h.comm]
  ker x := by rw [AddMonoidHom.comp_apply, ← map_zero h.f, hi.eq_iff, w.ker]

namespace Form

open GroupTheory.Langlands

variable (P : Form χ X Y) (w : Phase χ D)

def flip : Form χ Y X := ⟨P.b.flip, fun g y x => P.equiv g x y⟩

def restrict (r : J →ₜ* G) :
    Form (χ ∘ r) (X.comp r.toMonoidHom) (Y.comp r.toMonoidHom) :=
  ⟨P.b, fun g => P.equiv (r g)⟩

omit [TopologicalSpace G] in
theorem continuous : Continuous (fun x : X × Y => P.b x.1 x.2) :=
  IsModuleTopology.continuous_bilinear_of_finite_left P.b

def pair (hX : X.IsContinuous) (hY : Y.IsContinuous) (c : ℚ_[p]) :
    GMod.Pair (QMod hX) (QMod hY) D where
  mul := GC.biadd (fun x y => w.f (c * P.b x y))

    (by simp [mul_add]) (by simp [mul_add])
  cont := w.continuous.comp (continuous_const.mul P.continuous)
  comm g x y := by
    change w.f (c * P.b (X.ρ g x) (Y.ρ g y)) = D.ρ g (w.f (c * P.b x y))
    rw [P.equiv, mul_left_comm, w.equiv]

theorem pair_mul (hX hY c x y) :
    (P.pair w hX hY c).mul x y = w.f (c * P.b x y) := rfl

variable {I : Type} [Finite I]

/-- The chosen lattices have dual bases. -/
structure Dual (L : Lat X I) (M : Lat Y I) : Prop where
  left x i : P.b x (M.b i) = L.coord x i
  right y i : P.b (L.b i) y = M.coord y i

namespace Dual

variable {P} {L : Lat X I} {M : Lat Y I} (H : P.Dual L M)

theorem flip (H : P.Dual L M) : P.flip.Dual M L :=
  ⟨H.right,H.left⟩

theorem restrict (H : P.Dual L M) (r : J →ₜ* G) :
    (P.restrict r).Dual (L.restrict r) (M.restrict r) :=
  ⟨H.left,H.right⟩

include H

theorem integral (x y) : ‖P.b (L.inc x) (M.inc y)‖ ≤ 1 := by
  let := Fintype.ofFinite I
  rw [M.inc_sum, map_sum]
  refine Finset.sum_induction _ (fun x => ‖x‖ ≤ 1) ?_ (by simp) (fun i _ => ?_)
  · exact fun _ _ a b => (Padic.nonarchimedean ..).trans (max_le a b)
  · rw [map_smul, H.left, L.coord_inc, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (y i).prop).trans (x i).prop

theorem annihilator (n) (x)
    (h : ∀ y, w.f (gen p n * P.b (L.inc x) (M.inc y)) = 0) :
    reduce p I n x = 0 := by
  classical
  ext i
  obtain ⟨y,hy⟩ := M.inc_exists (M.b i) (by
    intro j
    change ‖M.b.repr _ _‖ ≤ 1
    by_cases e : i = j <;> simp [e])
  specialize h y
  rw [w.ker, hy, H.left, L.coord_inc] at h
  exact (norm_gen_mul n (x i)).mp h

theorem killed (n) (x y) :
    p^n • w.f (gen p n * P.b (L.inc x) (M.inc y)) = 0 := by
  rw [← map_nsmul, w.ker, nsmul_eq_mul, Nat.cast_pow, gen, mul_inv_cancel_left₀]
  · exact H.integral ..
  · simp [NeZero.ne p]

omit H [Finite I] in
private theorem descend_both {A : Type} [AddCommGroup A] (n)
    (b : Vec p I →+ Vec p I →+ A) (k : ∀ x y, p^n • b x y = 0) :
    ∃ c : Red p I n →+ Red p I n →+ A, ∀ x y, c (reduce p I n x) (reduce p I n y) = b x y := by
  let d := descend n b (fun x => DFunLike.ext _ _ fun y => k x y)
  have kd (y) : p^n • d.flip y = 0 := by
    ext x
    obtain ⟨x,rfl⟩ := reduce_surjective x
    simp [d, descend_reduce, k]
  exact ⟨(descend n d.flip kd).flip, fun x y => by simp [d,descend_reduce]⟩

/-- Induced nondegenerate pairing on reductions. -/
theorem finite_pair (n : ℕ) :
    ∃ e : GMod.Pair (L.red n) (M.red n) D, GC.Nondegenerate e.mul ∧
      ∀ x y, e.mul (reduce p I n x) (reduce p I n y) =
        w.f (gen p n * P.b (L.inc x) (M.inc y)) := by
  let b := GC.biadd (fun x y => w.f (gen p n * P.b (L.inc x) (M.inc y)))
    (by simp [mul_add]) (by simp [mul_add])
  obtain ⟨c,hc⟩ := descend_both n b (H.killed w n)
  change ∀ x y, c _ _ = w.f (_ * P.b (L.inc x) (M.inc y)) at hc
  have heq g x y : c ((L.red n).ρ g x) ((M.red n).ρ g y) = D.ρ g (c x y) := by
    obtain ⟨x,rfl⟩ := reduce_surjective x
    obtain ⟨y,rfl⟩ := reduce_surjective y
    change c (L.actRed n g _) (M.actRed n g _) = _
    rw [← L.reduce_act, ← M.reduce_act, hc, hc]
    change w.f (_ * P.b (L.inc (L.act g x)) (M.inc (M.act g y))) = _
    rw [L.inc_act, M.inc_act, P.equiv, mul_left_comm, w.equiv]
  refine ⟨⟨c,continuous_of_discreteTopology,heq⟩, ⟨?_,?_⟩, hc⟩
  · intro x h
    obtain ⟨x,rfl⟩ := reduce_surjective x
    exact H.annihilator w n x fun y => (hc x y).symm.trans (h _)

  · intro y h
    obtain ⟨y,rfl⟩ := reduce_surjective y
    exact H.flip.annihilator w n y fun x => (hc x y).symm.trans (h _)

end Dual

theorem exists_dual (h : Bijective P.b.flip) (unit : ∀ g, ‖χ g‖ ≤ 1)
    (L : Lat X I) (hY : Y.IsContinuous) :
    ∃ M : Lat Y I, P.Dual L M := by
  classical
  let e : Y ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] X := LinearEquiv.ofBijective P.b.flip h
  let b := L.b.dualBasis.map e.symm
  have hl x i : P.b x (b i) = L.coord x i := by
    change e (b i) x = _
    rw [show b i = e.symm _ from Basis.map_apply .., e.apply_symm_apply]
    exact L.b.dualBasis_apply ..
  have hr y i : P.b (L.b i) y = b.repr y i := by
    simp only [b, Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr]
    rfl
  have stable g i j : ‖b.repr (Y.ρ g (b j)) i‖ ≤ 1 := by
    rw [← hr, show L.b i = X.ρ g (X.ρ g⁻¹ (L.b i)) from by simp, P.equiv,
      hl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unit g)).trans (L.stable ..)
  exact ⟨⟨hY,b,stable⟩,hl,hr⟩

theorem Dual.bijective {P} {L : Lat X I} {M : Lat Y I} (H : Dual (χ := χ) P L M) :
    Bijective P.b := by
  classical
  let e : X ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] Y :=
    L.coord.trans M.b.dualBasis.equivFun.symm
  have h : (P.b : X → Module.Dual ℚ_[p] Y) = e := by
    funext x
    apply M.b.dualBasis.equivFun.injective
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    ext i
    exact (M.b.dualBasis_repr ..).trans (H.left x i)
  exact h.symm ▸ e.bijective

end Form

theorem Lat.finiteP {I : Type} [Finite I] (L : Lat X I) (n) :
    (L.red n).FiniteP p := ⟨inferInstance, inferInstance, n, pow_red⟩

end OAI.NumberTheory.Langlands.Duality
