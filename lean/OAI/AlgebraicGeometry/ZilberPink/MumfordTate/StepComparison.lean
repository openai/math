module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.BasisProbe
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.PacketPair
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast

/-!
# Bridge for Paces
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band

class JetComparison (M : World) [Arith M] [BandRules M] : Prop where
  congr {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (K : Band)
      (x y : iMat ℤ_[2] J I) (m : ★ℕ) :
      K.len ≤ m → ☆(x.map (PadicInt.toZModPow m) = y.map (PadicInt.toZModPow m)) →
      K.pMap (asMat ℤ_[2] J I x) = K.pMap (asMat ℤ_[2] J I y)
  two {J K : Band} {m : ★ℕ} : J.len = m + K.len →
    (rise (ixOf Unit) K J).comp (fall (ixOf Unit) J K) =
      J.pMap (asMat ℤ_[2] Unit Unit ✧((2 ^ m : ℤ_[2]) • 1))

lemma via_matrix_sum : ∀ᵂ M, ∀ [TwoAdic M] {i : Ix} [Finite i.E]
    {I J : Type} [FrameIx I] [FrameIx J]
    (x : ★(i.α → Matrix (⬡(ixOf I)).α (⬡(ixOf J)).α ℤ_[2]))
    (f : i.E → Matrix I J (★ℤ_[2])),
    (∀ a, f a = asMat ℤ_[2] I J ✧(x a)) →
    ∑ a, f a = asMat ℤ_[2] I J ✧(∑ a, x a) := by
  eventually M =>
  intro _ i _ I J _ _ x f h
  ext b c
  rw [Matrix.sum_apply]
  refine Eq.trans ?_ ((‡(asVec_sum ℤ_[2]) i.E ✧(fun a => x a ⬡(toIx I b) ⬡(toIx J c))).trans ?_)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [h]
    lin_transfer; rfl
  · lin_transfer; rw [Matrix.sum_apply]

section
variable [M : World] [Arith M] [BandRules M]

abbrev acts (i : Ix) (a : ★(MumfordTate.Cast i.α)) (j : i.E) :=
  asMat ℤ_[2] (i.E × i.E) i.E ✧(a.P j)

abbrev ask (i : Ix) (a : ★(MumfordTate.Cast i.α)) :=
  asMat ℤ_[2] (i.E × i.E) Unit ✧(a.q)
end

lemma blocked : ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {b : ValuedLattice (sLog k)} {r : ★ℕ}
    {B c T v : ℕ} {N : ℕ → ℕ} (W : ProbeInterval k r c T (N B)) (d : BandSelector k β v N b)
    {i : Ix} [Finite i.E] {X : Case i.E} (a : ★(MumfordTate.Cast i.α)) (g : iGL ℤ_[2] i.E),
    X.Costs k B → ☆(Catch a g) →
    ¬ Test W (acts i a) (ask i a) (mobile d W.J (asGL ℤ_[2] i.E g) X) := by
  eventually M =>
  intro _ k β b r B c T v N W d i _ X a g cost h
  obtain ⟨y,u,e⟩ : ∃ y : iMat ℤ_[2] Unit (i.E × i.E), ☆(IsUnit (y * a.q)) ∧
      ☆(∀ j, y * (a.P j * g⁻¹.val) = eye ℤ_[2] j) := by
    transfer [h]
    obtain ⟨y,u,e⟩ := h
    refine ⟨y, (Matrix.isUnit_iff_isUnit_det _).mpr ?_,fun j => ?_⟩
    · rw [det_unique]; exact u
    · ext ⟨⟩ t; rw [e,eye_apply]; simp [eq_comm]
  unfold acts ask
  refine block W d _ cost (asMat ℤ_[2] _ _ y) ?_ (fun j => ?_)
  · rw [isUnit_iff_exists_inv]
    lin_transfer [u]
    exact isUnit_iff_exists_inv.mp
  · have bridge : eye (★ℤ_[2]) j = asMat ℤ_[2] Unit i.E ✧(eye ℤ_[2] j) := by
      ext ⟨⟩ t
      rw [eye_apply]
      split
      · subst t; lin_transfer; rw [eye_apply,ite_eq_left rfl]
      · rename_i h
        lin_transfer [h]
        intro h; rw [eye_apply,ite_eq_right h]
    rw [bridge]; lin_transfer [e]
    intro h; exact h _

private lemma shell (c T r : ℕ) (z : ℤ) (h : 2^(c*r) * z.natAbs ≤ 2^(T*r)) :
    |(2:ℝ)^(((c : ℤ)-T)*r) * z| ≤ 1 := by
  rw [sub_mul,zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast,zpow_natCast,
    div_mul_eq_mul_div, abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(c*r)),
    abs_of_pos (by positivity : (0:ℝ) < 2^(T*r)), div_le_one (by positivity)]
  simpa using (Nat.cast_le (α:=ℝ)).mpr h

lemma launched : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] {k β : ★ℝ} {b : ValuedLattice (sLog k)} {r : ★ℕ}
    {B c T v : ℕ} {N : ℕ → ℕ} (W : ProbeInterval k r c T (N B)) (d : BandSelector k β v N b)
    {i : Ix} [Finite i.E] {X : Case i.E} (a : ★(MumfordTate.Cast i.α)) (g : iGL ℤ_[2] i.E),
    X.Costs k B → ☆(Send ⬡((c : ★ℕ)) ⬡((T : ★ℕ)) r a g) →
    Test W (acts i a) (ask i a) (mobile d W.J (asGL ℤ_[2] i.E g) X) := by
  eventually M =>
  intro _ _ k β b r B c T v N W d i _ X a g cost h
  obtain ⟨x,bound,eq⟩ :
      ∃ x : ★(i.α → Matrix i.α Unit ℤ), ☆(∀ i j,
        |(2:ℝ)^⬡(W.shift) * (algebraMap ℤ ℝ) (x i j ())| ≤ 1) ∧
        ☆(let f := PadicInt.toZModPow (p:=2) ⬡(W.J.len)
          (a.q * ((2 ^ ⬡((T : ★ℕ)*r) : ℤ_[2]) • (1 : Matrix Unit Unit ℤ_[2]))).map f =
          (∑ i, a.P i * g⁻¹.val * (x i).map (algebraMap ℤ ℤ_[2])).map f) := by
    transfer [h,W.eq,W.len]
    rename_i sh le
    obtain ⟨x,bnd,q⟩ := h
    rw [sh,le]
    exact ⟨x,fun i j => shell _ _ _ _ (bnd i j), by rw [Matrix.mul_smul,Matrix.mul_one]; exact q.symm⟩
  unfold acts ask
  refine launch W d _ cost (fun i => asMat ℤ _ Unit ✧(x i)) ?_ ?_
  · intro t j z
    apply (Subpower.one d.huge).of_le
    rw [Matrix.smul_apply]
    change |(2 : ★ℝ) ^ W.shift * _| ≤ 1
    unfold zReal
    lin_transfer [bound]
    rw [← abs_eq_max_neg]
    intro h; exact h _ _
  rw [Grid.Hom.comp_assoc, JetComparison.two (W.len.trans (congrArg _ W.lenH.symm)),
    ← pMap_mul, ‡(asMat_mul ℤ_[2])]
  rw [‡via_matrix_sum ✧(fun i => a.P i * g⁻¹.val * (x i).map (algebraMap ℤ ℤ_[2])) _ ?_]
  · apply JetComparison.congr _ _ _ _ le_rfl
    transfer [eq]; exact eq
  · intro t
    unfold oil; lin_transfer; rfl

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
