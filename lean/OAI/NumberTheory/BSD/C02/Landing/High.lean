module

public import OAI.NumberTheory.BSD.C02.Landing.Wing
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# High columns

For proving wing inclusions, it suffices to follow just the high columns.
Support calculus in a showcase basis. Also the wing cylinder calculation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.WOps

open Landing HeckeWeil.AR Filter

universe u
variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K}
variable {A B C E : Row I}
variable [CharZero K] [a.Air] {D : Catalog S}
variable (W : WOps a D) {R : Rack D} {s : ℝ}

/-- Columns of M supported in a showcase basis at scores ≥ s. We also
require nonnegative scores generally. -/
def High (x : W R B) (M : Mat a B A) (s : ℝ) : Prop :=
  ∃ (C : Row I) (g : Change a C B) (p : Pitch C),
    x = W.showcase R g p ∧ g.Integral ∧
    (∀ i j, 0 ≤ p i j) ∧
    ∀ i j k, (g.inv * M) i j k ≠ 0 → s ≤ p i j

variable [WCore W]

theorem high_shift (M : Mat a B A) (hs : 0 ≤ s) :
    W.High (shift (W.o R B) s) M s :=
  ⟨_, .refl _ _, .const B s, (W.showcase_const R Change.integral_refl s).symm,
    Change.integral_refl, fun _ _ => hs, fun _ _ _ _ => le_rfl⟩

omit [WCore W] in
theorem high_wing {M : Mat a C B} (hm : M.Integral)
    (N : Mat a B A) (hs : 0 ≤ s) :
    W.High (W.wing R M s) (N.pair (M * N)) s := by
  refine ⟨_, .lower M, liftPitch B C s, rfl, Change.integral_lower hm,
    fun i j => ?_, ?_⟩
  · cases j
    · exact hs
    · exact le_rfl
  · rw [Change.lower_inv, Mat.pair_mul, Mat.fst_mul_pair,
      Mat.copair_mul_pair, Mat.one_mul, Mat.neg_mul, neg_add_cancel]
    rintro i (j|j) k h
    · exact le_rfl
    · exact False.elim (h rfl)

variable {W}
theorem High.sum {x : W R B} {y : W R C} {M : Mat a B A} {N : Mat a C A}
    (hx : W.High x M s) (hy : W.High y N s) (h : Row.Match a.U B C) :
    W.High (W.sum h x y) (M.pair N) s := by
  obtain ⟨_, g, p, rfl, hg, hp, hx⟩ := hx
  obtain ⟨_, k, q, rfl, hk, hq, hy⟩ := hy
  refine ⟨_, g.sum k, p.sum q, (W.showcase_sum R _ _ h p q).symm,
    hg.sum hk, ?_, ?_⟩
  · rintro i (j|j)
    · exact hp i j
    · exact hq i j
  · rw [Change.sum_inv, Mat.block_mul_pair]
    rintro i (j|j)
    · exact hx i j
    · exact hy i j

theorem High.act {x : W R B} {M : Mat a B A} (hx : W.High x M s)
    {k : Change a B C} (hk : k.Integral) :
    W.High (W.act k x) (k.hom * M) s := by
  obtain ⟨_, g, p, rfl, hg, hp, hx⟩ := hx
  refine ⟨_, g.trans k, p, (W.showcase_trans ..).symm, hg.trans hk, hp, ?_⟩
  rwa [Change.trans_inv, Mat.mul_assoc, Change.inv_hom_cancel_left]

theorem High.perm {x : W R B} {M : Mat a B A} (hx : W.High x M s)
    (e : Row.Iso B C) :
    W.High (W.perm e x) (Mat.perm a e * M) s :=
  hx.act (Change.integral_perm _)

/-- For inclusion of a wing, test just the high columns. -/
theorem act_wing_le {M : Mat a B A} {k : Change a (A+B) C} {x : W R C}
    (hm : M.Integral) (hk : k.Integral)
    (hx : W.High x (k.hom * Mat.pair (1 : Mat a A A) M) s) :
    W.act k (W.wing R M s) ≤ x := by
  obtain ⟨_, g, p, rfl, hg, hp, hx⟩ := hx
  rw [wing, ← W.showcase_trans]
  apply W.showcase_le_of_high R ((Change.integral_lower hm).trans hk) hg
  rw [Change.trans_hom, Change.lower_hom, ← Mat.copair_pair, Mat.mul_copair,
    Mat.mul_copair]
  refine Eventually.of_forall fun i j l => ?_
  cases l
  · exact hx _ _ _
  · exact fun _ => hp _ _

variable (W) (R)

theorem showcase_repacked {g : Change a A B} {k : Change a C E}
    {p : Pitch A} {q : Pitch C} (e : Row.Iso A C) (f : Row.Iso B E)
    (he : ∀ i j l, g.hom i j l = k.hom i (f i j) (e i l))
    (hp : ∀ i j, p i j = q i (e i j)) :
    W.perm f (W.showcase R g p) = W.showcase R k q := by
  have h : g.trans (.perm _ f) = (Change.perm _ e).trans k := by
    ext i j l
    rw [Change.trans_hom, Change.trans_hom, Change.perm_hom, Change.perm_hom,
      Mat.perm_mul_apply, Mat.mul_perm_apply, he, Equiv.apply_symm_apply]
  have hz : q = p.pull (fun i => (e i).symm) := by
    ext i j
    change _ = p i ((e i).symm j)
    rw [hp, Equiv.apply_symm_apply]
  rw [perm, ← W.showcase_trans, h, W.showcase_trans, hz, showcase, showcase,
    W.steps_pull R e.symm]
  rfl

theorem wing_permuted (e : Row.Iso A C) (f : Row.Iso B E)
    {M : Mat a B A} {N : Mat a E C}
    (he : ∀ i j l, M i j l = N i (f i j) (e i l)) (s : ℝ) :
    W.perm (e.sum f) (W.wing R M s) = W.wing R N s := by
  classical
  unfold wing
  apply W.showcase_repacked R (e.sum f)
  · intro i j l
    rw [Change.lower_hom, Change.lower_hom]
    rcases j with j|j <;> rcases l with l|l
    · change (1 : Mat a A A) i j l = (1 : Mat a C C) i (e i j) (e i l)
      simp only [Mat.one_apply, Matrix.one_apply]
      exact if_congr (e i).injective.eq_iff.symm rfl rfl
    · rfl
    · exact he ..
    · change (1 : Mat a B B) i j l = (1 : Mat a E E) i (f i j) (f i l)
      simp only [Mat.one_apply, Matrix.one_apply]
      exact if_congr (f i).injective.eq_iff.symm rfl rfl
  · rintro i (j|j) <;> rfl

theorem wing_via {R T} (e : Rack.Iso R T) (M : Mat a B A) (s : ℝ) :
    W.via e (W.wing R M s) = W.wing T M s := W.showcase_via ..

theorem wing_passive (T : Rack D) (M : Mat a B A) (C : Row I) (s : ℝ) :
    W.perm (Row.sumProd A B C) (W.ten (W.wing R M s) (W.o T C)) =
      W.wing (R*T) (M.kron (1 : Mat a C C)) s := by
  rw [wing, wing, o, ← W.showcase_zero T Change.integral_refl, ← W.showcase_prod]
  apply W.showcase_repacked _ (Row.sumProd A B C)
  · intro i j l
    rw [Change.prod_hom, Change.refl_hom, Change.lower_hom, Change.lower_hom]
    rcases j with ⟨j|j,r⟩ <;> rcases l with ⟨l|l,u⟩
    · change ((1 : Mat a A A).kron (1 : Mat a C C)) i (j,r) (l,u) =
        (1 : Mat a (A*C) (A*C)) i (j,r) (l,u)
      rw [Mat.kron_one]
    · exact zero_mul _
    · rfl
    · change ((1 : Mat a B B).kron (1 : Mat a C C)) i (j,r) (l,u) =
        (1 : Mat a (B*C) (B*C)) i (j,r) (l,u)
      rw [Mat.kron_one]
  · rintro i ⟨j|j,r⟩
    · exact add_zero s
    · exact add_zero (0 : ℝ)

end OAI.NumberTheory.BSD.C02.WOps
