module
public import OAI.MathematicalPhysics.NewtonianGravity.One.Route
import OAI.MathematicalPhysics.NewtonianGravity.One.Cone
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A submersive tour

Paper I §B.1. The mixed action gives both a strict Lyapunov function
(for a tour visiting all leaves) and a source of rank-one
controllable shears. We use them to show any
greatest-rank tour has submersive matrix map. We don't track an explicit
length bound. We then prepare palindromic tours for §B.2/§M.
-/

noncomputable section

open Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM
    OAI.MathematicalPhysics.NewtonianGravity.One.FastRow

namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {p : ℕ} {m : Mass (SplitIx p)}
local notation "Row" => SiteRow (Fin p)

open RowEnd

/-! ### Strict Lyapunov function -/

@[expose] public def RowEnd.phi (x : Row) := inner ℝ x.1 x.2

@[expose] public def RowEnd.Increases (A : RowEnd p) : Prop :=
  ∀ x, x ≠ 0 → phi x < phi (A x)

namespace Leg
open SiteRow

variable (l : Leg p) (hm : m.Pos) {t : ℝ} (ht : 0 < t)
include hm ht

lemma monotone_S (x : Row) : phi x ≤ phi (l.S m t x) := by
  have hn : 0 ≤ l.flightK m t (oneDim x) := Y.kinetic_nonneg hm _
  rw [phi, phi, l.pairing_S hm ht]
  exact le_add_of_nonneg_right (mul_nonneg ht.le (mul_nonneg zero_le_two hn))

lemma fixed {x : Row} (h : phi (l.S m t x) = phi x) :
    l.S m t x = x ∧ x.2 = 0 ∧ x.1 l.leaf = 0 := by
  rw [phi, phi, l.pairing_S hm ht, add_eq_left, mul_eq_zero_iff_left ht.ne',
    mul_eq_zero_iff_left two_ne_zero, flightK, Y.kinetic_eq_zero hm, depart_oneDim] at h
  have hv (i) : vel m i (l.departS m t x) = 0 := by
    rw [← oneDim_apply (l.departS m t x) 0, ← Y.vel_row, h]
    rfl
  have hp (i) : mom i (l.departS m t x) = 0 := by
    have hi := hv i
    rwa [vel_apply, mul_eq_zero_iff_left (inv_ne_zero (hm i).ne')] at hi
  have hb (i) : mom i x = 0 := by
    rcases eq_or_ne i l.src with rfl | hi
    · rw [l.mom_src hm t, hp, hp, add_zero]
    · rw [l.mom_start hm t x hi, hp]
  have ha (i) : mom i (l.S m t x) = 0 := by
    rcases eq_or_ne i l.dst with rfl | hi
    · rw [l.mom_dst hm, hb, hp, add_zero]
    · rw [l.mom_end hm t x hi, hp]
  refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
  · ext i
    rw [← gap_some, l.gap_S hm ht, hv, hv, sub_self, mul_zero, add_zero, gap_some]
  · ext i; rw [← mom_some, ← mom_some i x, hb, ha]
  · ext i; exact hb (some i)
  · have he := (l.vel_dst hm t x).symm
    rwa [hv, hv, sub_self, endVS_apply, mul_eq_zero_iff_left (div_ne_zero l.sign_ne ht.ne')] at he

end Leg

namespace Tour
variable (U : Tour p)

lemma fixed (hm : m.Pos) (x : Row) (h : phi (U.mat m x) ≤ phi x) (i : Fin U.len) :
    x.2 = 0 ∧ x.1 (U.r i).leaf = 0 := by
  let f (j) := U.r.pre m 1 U.t j x
  have ha : f 0 = x := by unfold f; rw [Route.pre_zero]; rfl
  have he (j : Fin U.len) : f j.succ = (U.r j).S m (U.t j) (f j.castSucc) := by
    unfold f; rw [Route.pre_succ, mul_apply_eq_comp, Leg.stepS_one]
  change phi (f (Fin.last _)) ≤ _ at h
  clear_value f
  have mono : Monotone (fun j => phi (f j)) := Fin.monotone_iff_le_succ.mpr fun j => by
    rw [he]
    exact (U.r j).monotone_S hm (U.pos _) _
  have eq (j) : phi (f j) = phi x :=
    ((mono (Fin.le_last _)).trans h).antisymm ((congrArg phi ha).ge.trans (mono (Fin.zero_le _)))
  have step (j) := (U.r j).fixed hm (U.pos j) (x := f j.castSucc) (by rw [← he, eq, eq])
  have hf (j) : f j = x := by
    induction j using Fin.induction with
    | zero => exact ha
    | succ j ih => rw [he, (step j).1, ih]
  rw [← hf i.castSucc]
  exact (step i).2

public lemma increases [NeZero p] (hm : m.Pos) (hv : ∀ j, U.r.Visits j) :
    (U.mat m).Increases := by
  intro x hx
  by_contra! h
  have hh (j) : x.2 = 0 ∧ x.1 j = 0 := by
    obtain ⟨i, rfl⟩ := hv j
    exact U.fixed hm x h i
  apply hx
  exact Prod.ext (by ext j; exact (hh j).2) (hh 0).1

end Tour

/-! ### Duration Hamiltonian -/

namespace RowEnd

lemma omega_vert (x : Row) (j : Fin p) : Ω p x (vert j) = x.1 j := by
  simp only [Ω, SiteRow.omega, Symp.canon_apply, vert, inner_zero_left,
    EuclideanSpace.inner_single_right, one_mul, sub_zero]
  rfl

lemma vert_omega (x : Row) (j : Fin p) : Ω p (vert j) x = - x.1 j := by
  rw [isSymp.skew, omega_vert]

lemma logDiff_cross {S : ℝ → RowEnd p} {b : ℝ → ℝ} {t : ℝ}
    (hs : DifferentiableAt ℝ S t) (hb : DifferentiableAt ℝ b t)
    (ht : (S t).Symplectic) (x : Row)
    (he : ∀ᶠ u in 𝓝 t, Ω p (S u x) (S t x) = Ω p x x + (u-t) * b u) :
    Ω p (logDiff S t 1 x) x = b t := by
  let L := ((Ω p).flip (S t x)).comp (ContinuousLinearMap.apply ℝ _ x)
  have h₁ : HasDerivAt (fun u => Ω p (S u x) (S t x)) (Ω p (fderiv ℝ S t 1 x) (S t x)) t :=
    (L.hasFDerivAt.comp t hs.hasFDerivAt).hasDerivAt
  have h₂ : HasDerivAt (fun u => Ω p x x + (u-t) * b u) (b t) t := by
    simpa only [one_mul, sub_self, zero_mul, add_zero, Pi.mul_apply] using
      (((hasDerivAt_id' t).sub_const t).mul hb.hasDerivAt).const_add (Ω p x x)
  rw [← ht, ← mul_apply_eq_comp, mul_logDiff ht.isInvertible]
  exact h₁.unique (h₂.congr_of_eventuallyEq he)

-- Identify a shear from its quadratic form.
lemma Hamiltonian.eq_shear {X : RowEnd p} (hX : X.Hamiltonian) (c : ℝ) (v : Row)
    (he : ∀ x, Ω p (X x) x = c * (Ω p v x)^2) :
    X = c • Symp.shearLin (Ω p) v := by
  have hs := (Symp.mem_spAlg_iff_symm isSymp.skew).mp hX
  refine ContinuousLinearMap.ext fun x => isSymp.ext_right fun y => ?_
  simp only [smul_apply, Symp.shearLin_apply, map_smul, smul_eq_mul]
  have h := he (x+y)
  simp only [map_add, add_apply, he] at h
  rw [hs y x] at h
  linear_combination h / 2

end RowEnd

namespace Leg
open SiteRow

def generator (l : Leg p) (m : Mass (SplitIx p)) (t : ℝ) :=
  logDiff (l.S m) t 1

lemma omega_generator (l : Leg p) (hm : m.Pos) {t : ℝ} (ht : 0 < t) (x : Row) :
    Ω p (l.generator m t x) x = 2 * l.flightK m t (oneDim x) := by
  let v (u) := Y.vel m (l.depart m u (oneDim x))
  have hv : DifferentiableAt ℝ v t :=
    (Y.vel m).differentiableAt.comp t
      ((l.cd_depart contDiffAt_const contDiffAt_id contDiffAt_const hm ht).differentiableAt
        one_ne_zero)
  let b (u) := m.pairing (v u) (v t)
  have hb : DifferentiableAt ℝ b t := (m.pairing.flip (v t)).differentiableAt.comp t hv
  rw [flightK, Y.kinetic, Mass.two_mul_K]
  change Ω p (logDiff (l.S m) t 1 x) x = b t
  refine logDiff_cross (l.differentiableAt_S hm ht) hb (l.omega_S hm ht) x ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [Ω, ← Y.omega_oneDim, ← transfer_oneDim, ← transfer_oneDim, l.omega_transfer_cross hm hu ht,
    Y.omega_oneDim]

lemma generator_polynomial (j : Fin p) (hm : m.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ∃ a d : ℝ, ∀ u : ℝ, 0 < u →
      Ω p ((out j).generator m u⁻¹ x) x = a + c * (u * Ω p (vert j) x + d)^2 := by
  let l := out j
  refine ⟨Y.red m l.src * (l.recoil m)^2,
    mul_pos (Y.red_pos hm _) (pow_pos (l.recoil_pos hm) _), fun x => ?_⟩
  let d := vel (Y.joined m l.src) l.dst x - vel (Y.joined m l.src) l.src x
  refine ⟨2 * Y.kinetic (Y.joined m l.src) (oneDim x), -d, fun u hu => ?_⟩
  have h : l.endVS u⁻¹ x = -(u * Ω p (vert j) x) := by
    rw [endVS_apply, show l.sign = 1 from rfl, one_div, inv_inv,
        vert_omega, mul_neg, neg_neg]
    rfl
  have he : l.splitVS m u⁻¹ x ^ 2 =
      (l.recoil m)^2 * (u * Ω p (vert j) x + -d)^2 := by
    rw [splitVS_apply, mul_pow, h, ← neg_sq (u * _ + -d), neg_add, neg_neg]
  change Ω p (l.generator m _ x) x = _
  rw [l.omega_generator hm (inv_pos.mpr hu), l.flightK_src hm, norm_sq_oneDim, splitV_oneDim, he,
    mul_add, mul_div_cancel₀ _ two_ne_zero, ← mul_assoc (Y.red m _)]

end Leg

namespace RowEnd

lemma shear_by_differencing (S : Submodule ℝ (RowEnd p))
    (hs : S ≤ Symp.spAlg (Ω p))
    (v : Row) (G : ℝ → RowEnd p)
    (hg : ∀ u, 0 < u → G u ∈ S)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ x, ∃ a d : ℝ, ∀ u : ℝ, 0 < u →
      Ω p (G u x) x = a + c * (u * Ω p v x + d)^2) :
    Symp.shearLin (Ω p) v ∈ S := by
  obtain ⟨c, hc, hp⟩ := hp
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h2 := hg _ zero_lt_two
  have h := S.sub_mem (S.sub_mem (hg _ h3) h2) (S.sub_mem h2 (hg _ zero_lt_one))
  apply (S.smul_mem_iff (mul_ne_zero two_ne_zero hc.ne')).mp
  rw [← Hamiltonian.eq_shear (hs h)]
  · exact h
  · intro x
    obtain ⟨a, d, he⟩ := hp x
    simp only [sub_apply, map_sub, he _ h3, he _ zero_lt_two, he _ zero_lt_one]
    ring

end RowEnd

lemma Tour.Best.vertical {W : Tour p} (h : W.Best m) (hm : m.Pos) (j : Fin p) :
    Symp.shearLin (Ω p) (vert j) ∈ W.space m := by
  refine shear_by_differencing _ (W.r.reach_le hm Gain.pos_one W.pos) _
    (fun u => (Leg.out j).generator m u⁻¹) ?_ (Leg.generator_polynomial j hm)
  intro u hu
  have ht := inv_pos.mpr hu
  exact h.greatest hm (loop j ht) (space_loop j hm ht ⟨1, rfl⟩)

/-! ### Connected generation -/

namespace RowEnd

-- Conjugate the vertical shears by another tour. Spanning follows
-- from the fact that the universality test (start and end both
-- vertical) forces equality in Lyapunov.
def family (A : RowEnd p) : Fin p ⊕ Fin p → Row :=
  Sum.elim vert (fun j => A.inverse (vert j))

lemma transport_shear {A : RowEnd p} (ha : A.Symplectic) (v : Row) :
    transport A (Symp.shearLin (Ω p) v) = Symp.shearLin (Ω p) (A.inverse v) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [transport_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    Symp.shearLin_apply, map_smul, Symp.shearLin_apply,
    ← ha (A.inverse v) x, ha.isInvertible.self_apply_inverse]

lemma spanning {A : RowEnd p} (ha : A.Symplectic)
    (hf : ∀ x : Row, x.1 = 0 → (A x).1 = 0 → x = 0) :
    Submodule.span ℝ (Set.range (family A)) = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨y, hy, hn⟩ := isSymp.exists_orth hx
  have h (i) := Symp.mem_orth.mp hy (family A i) (Submodule.subset_span ⟨i, rfl⟩)
  suffices he : y = 0 from hn (by rw [he, map_zero, zero_apply])
  apply hf
  · ext i
    have hi : Ω p (vert i) y = 0 := h (.inl i)
    rw [vert_omega, neg_eq_zero] at hi
    exact hi
  · ext i
    have hi : Ω p (A.inverse (vert i)) y = 0 := h (.inr i)
    rw [← ha, ha.isInvertible.self_apply_inverse, vert_omega, neg_eq_zero] at hi
    exact hi

lemma connected {A : RowEnd p} (ha : A.Symplectic)
    (hb : ∀ i, SiteCone.Bright (A (vert i))) :
    Symp.PairConnected (Ω p) (family A) := by
  have hl (i j) : Ω p (family A (.inl i)) (family A (.inr j)) ≠ 0 := by
    change Ω p (vert i) (A.inverse (vert j)) ≠ 0
    rw [← ha, ha.isInvertible.self_apply_inverse, omega_vert]
    exact (hb _ _).ne'
  have hr (i j) : Ω p (family A (.inr i)) (family A (.inl j)) ≠ 0 := by
    rw [isSymp.skew]
    exact neg_ne_zero.mpr (hl _ _)
  rintro (i|i) (j|j)
  · exact .tail (.single (hl i i)) (hr _ _)
  · exact .single (hl _ _)
  · exact .single (hr _ _)
  · exact .tail (.single (hr i i)) (hl _ _)

end RowEnd

namespace Tour

lemma vertical_test (V : Tour p) (i : Fin V.len) (hm : m.Pos)
    (x : Row) (h : x.1 = 0) (ha : (V.mat m x).1 = 0) :
    x = 0 := by
  have he : phi (V.mat m x) ≤ phi x := by
    rw [phi, ha, inner_zero_left, phi, h, inner_zero_left]
  exact Prod.ext h (V.fixed hm x he i).1

lemma vertical_bright (V : Tour p) (i : Fin V.len) (hm : m.Pos)
    (j : Fin p) : SiteCone.Bright (V.mat m (vert j)) := by
  have hj : SiteCone.Nonneg (vert j) := by
    refine ⟨fun _ => le_refl 0, fun k => ?_⟩
    simp [vert]
    split <;> simp
  refine (V.r.chain hm Gain.pos_one V.pos hj).spread i (j := j) ?_
  rw [Route.pre_zero]
  change 0 < (vert j).2 j
  simp [vert]

lemma Best.full {W : Tour p} (h : W.Best m) (hm : m.Pos)
    (V : Tour p) (i : Fin V.len) :
    W.Full m := by
  have hs := V.symplectic hm
  suffices Symp.spAlg (Ω p) ≤ W.space m from full_iff.mpr this
  refine Symp.spAlg_le_of_connected isSymp
    (spanning hs (V.vertical_test i hm)) (connected hs (V.vertical_bright i hm))
    ?_ (fun _ _ => h.comm hm)
  rintro (j|j)
  · exact h.vertical hm j
  · change Symp.shearLin (Ω p) ((V.mat m).inverse (vert j)) ∈ _
    rw [← transport_shear hs]
    exact h.invariant hm V (h.vertical hm j)

/-- There is a base-to-base tour with submersive matrix map. -/
public lemma exists_full [NeZero p] (hm : m.Pos) : ∃ W : Tour p, W.Full m :=
  let ⟨W, h⟩ := exists_best m
  ⟨W, h.full hm (loop 0 zero_lt_one) (0 : Fin 2)⟩

end Tour

/-! ### Palindrome with flexible cuts

For each desired first leaf, we want to start the palindrome just
before an edge to that leaf. We arrange full control on both sides
of each of these cuts. More precisely we only need factorization of
the matrix and length of the palindrome by two tours, not literal
factorization of tours.
-/

@[expose] public section

namespace Tour

/-- Factorization at a cut. -/
structure Cut (m : Mass (SplitIx p)) (U : Tour p) (j : Fin p) (A B : Tour p) : Prop where
  fullA : A.Full m
  fullB : B.Full m
  starts : B.r.Starts j
  length : U.len = A.len + B.len
  factor : U.mat m = B.mat m * A.mat m

variable {U A B : Tour p} {j : Fin p}

lemma Cut.prepend (h : Cut m U j A B) (hm : m.Pos) (T : Tour p) :
    Cut m (T.append U) j (T.append A) B where
  fullA := T.full_append_right _ hm h.fullA
  fullB := h.fullB
  starts := h.starts
  length := by rw [len_append, len_append, h.length, Nat.add_assoc]
  factor := by rw [mat_append, mat_append, h.factor, mul_assoc]

lemma Cut.append (h : Cut m U j A B) (hm : m.Pos) (T : Tour p) :
    Cut m (U.append T) j A (B.append T) where
  fullA := h.fullA
  fullB := B.full_append_left _ hm h.fullB
  starts := h.starts.append _
  length := by rw [len_append, len_append, h.length, Nat.add_assoc]
  factor := by rw [mat_append, mat_append, h.factor, mul_assoc]

lemma cut (ha : A.Full m) (hb : B.Full m) (hj : B.r.Starts j) :
    Cut m (A.append B) j A B :=
  ⟨ha, hb, hj, len_append .., mat_append ..⟩

variable [NeZero p]

private lemma half_palindrome (hm : m.Pos) (s : Finset (Fin p)) :
    ∃ U : Tour p, U.Full m ∧
      ∀ j ∈ s, U.r.Visits j ∧ ∃ A B, Cut m U j A B := by
  obtain ⟨W, hw⟩ := exists_full hm
  induction s using Finset.induction with
  | empty =>
    exact ⟨W, hw, fun j hj => False.elim (Finset.notMem_empty j hj)⟩
  | @insert j s _ ih =>
    obtain ⟨U, hu, hc⟩ := ih
    let T := loop j zero_lt_one
    have ht : T.r.Starts j := starts_loop ..
    have hj : (T.append U).r.Starts j := ht.append _
    refine ⟨W.append (T.append U), W.full_append_left _ hm hw, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with h | h
    · subst k
      exact ⟨hj.visits.right _, _, _, cut hw (T.full_append_right _ hm hu) hj⟩
    · obtain ⟨hv, A, B, hc⟩ := hc k h
      exact ⟨(hv.right _).right _, _, _, (hc.prepend hm T).prepend hm W⟩

end Tour

/-- Properties of the matrix of a palindrome. -/
def RowEnd.Pal (S : RowEnd p) : Prop :=
  S.Symplectic ∧ S.Increases ∧
    ∃ T : RowEnd p, T.Symplectic ∧ T.Increases ∧
      S = SiteRow.rev * T.inverse * SiteRow.rev * T

namespace Tour

structure Palindrome (m : Mass (SplitIx p)) (S : Tour p) : Prop where
  pos : 0 < S.len
  mat : (S.mat m).Pal
  cut (j : Fin p) : ∃ A B, Cut m S j A B ∧ ∀ k, B.r.Visits k

lemma exists_palindrome [NeZero p] (hm : m.Pos) : ∃ S, Palindrome m S := by
  obtain ⟨T, -, hc⟩ := half_palindrome hm Finset.univ
  have hv (j) := (hc j (Finset.mem_univ _)).1
  let S := T.append T.reverse
  have hs (j) : S.r.Visits j := (hv j).left _
  refine ⟨S, (hs 0).pos, ⟨S.symplectic hm, S.increases hm hs, T.mat m,
    T.symplectic hm, T.increases hm hv, ?_⟩, fun j => ?_⟩
  · unfold S
    rw [mat_append, T.mat_reverse hm]
  · obtain ⟨A, B, hc⟩ := (hc j (Finset.mem_univ _)).2
    exact ⟨_, _, hc.append hm T.reverse, fun k => (hv k).reverse.right _⟩

end Tour
end
end OAI.MathematicalPhysics.NewtonianGravity.One
