module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Mean

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
open BSDSpec.P8.Law Function Finset
open Module (finrank)
open scoped BigOperators

namespace Engine
variable (q : ℕ) [Fact q.Prime]

/-!
### Exposing the first row of a symmetric form

We work without a full basis; the row is the linear form
`B(x,-)` for chosen nonzero first basis vector `x`.
-/

namespace Row
variable {q}
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod q) V] [Module (ZMod q) W]

/-- Pullback of a symmetric form. -/
def pull (π : V →ₗ[ZMod q] W) (b : Sym q W) : Sym q V :=
  ⟨b.val.compl₁₂ π π, fun _ _ => b.prop _ _⟩

lemma pull_apply (π : V →ₗ[ZMod q] W) (b : Sym q W) (x y : V) :
    (pull π b).val x y = b.val (π x) (π y) := rfl

def minus (b c : Sym q V) : Sym q V :=
  ⟨b.val - c.val, fun x y => congrArg₂ (· - ·) (b.prop x y) (c.prop x y)⟩

def plus (b : Sym q V) : Sym q V ≃ Sym q V where
  toFun c := ⟨b.val + c.val, fun x y => congrArg₂ (· + ·) (b.prop x y) (c.prop x y)⟩
  invFun c := minus c b
  left_inv c := Subtype.ext (add_sub_cancel_left b.val c.val)
  right_inv c := Subtype.ext (add_sub_cancel b.val c.val)

def row (x : V) (b : Sym q V) := b.val x

scoped instance : Nonempty (Sym q V) := ⟨⟨0, fun _ _ => rfl⟩⟩

lemma row_surj {x : V} (hx : x ≠ 0) : Surjective (row (q := q) x) := by
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_eq_one (ZMod q) hx
  intro a
  let c := t.smulRight a + a.smulRight t - (a x) • t.smulRight t
  have hc : ∀ y z, c y z = c z y := by
    intro y z
    simp [c]
    ring
  refine ⟨⟨c,hc⟩, ?_⟩
  ext y
  change c x y = a y
  simp [c, ht]

lemma row_balanced {x : V} (hx : x ≠ 0) : Balanced (row (q := q) x) := by
  refine Balanced.by_shift ?_
  intro a
  obtain ⟨b,rfl⟩ := row_surj hx a
  exact ⟨plus b, fun _ => rfl⟩

open scoped Pointwise

variable {x : V} {a : V →ₗ[ZMod q] ZMod q} {U : Submodule (ZMod q) V}

def restrictRow (x : V) (a : V →ₗ[ZMod q] ZMod q) (U : Submodule (ZMod q) V)
    (b : {b // row x b = a}) : Sym q U :=
  pull U.subtype b.val

open Submodule

private lemma diff_iff {A : Type*} [AddGroup A] (x y z : A) : x = y ↔ z - y + x = z :=
  (add_right_inj (z-y)).symm.trans (by rw [sub_add_cancel])

/-- Conditional uniformity of the restriction, by translating forms. -/
lemma restrict_balanced (a : V →ₗ[ZMod q] ZMod q)
    (hd : Disjoint U (ZMod q ∙ x)) :
    Balanced (restrictRow x a U) := by
  obtain ⟨H, hx, h⟩ := hd.symm.exists_isCompl
  let π := U.projectionOnto H h.symm
  have left (u : U) : π u = u := projectionOnto_apply_left _ _
  have kills : π x = 0 :=
    projectionOnto_apply_of_mem_right _ (hx (mem_span_singleton_self _))
  intro b₁ b₂
  let d := pull π (minus b₂ b₁)
  have zero : row x d = 0 := by
    ext v
    simp [d, row, pull_apply, kills]
  have fiber (b) : row x b = a ↔ row x (plus d b) = a := by
    change _ ↔ row x d + row x b = a
    rw [zero, zero_add]
  refine ⟨(plus d).subtypeEquiv fiber, fun b => ?_⟩
  rw [Subtype.ext_iff, Subtype.ext_iff]
  have step :
      (pull U.subtype (plus d b.val)).val =
      (b₂.val - b₁.val) + (restrictRow x a U b).val := by
    ext u v
    change d.val u v + _ = _
    rw [pull_apply, left, left]
    rfl
  change _ ↔ (pull U.subtype (plus d b.val)).val = _
  rw [step]
  exact diff_iff _ b₁.val b₂.val

lemma nd_sym (b : Sym q V) :
    b.val.Nondegenerate ↔ b.val.SeparatingLeft :=
  ⟨And.left, fun h => ⟨h, fun v hv => h v (fun w => (b.prop _ _).trans (hv w))⟩⟩

/-- After removing a nonsingular line or plane, nondegeneracy is tested
on `U`: inside the first-row kernel and complementary there to any
overlap with the first line. -/
lemma restrict_nd (b : Sym q V) (roweq : b.val x = a) (ha : a ≠ 0)
    (lower : U ≤ a.ker) (upper : a.ker ≤ U ⊔ ZMod q ∙ x)
    (hd : Disjoint U (ZMod q ∙ x)) :
    b.val.Nondegenerate ↔ (pull U.subtype b).val.Nondegenerate := by
  obtain ⟨z,hz⟩ := LinearMap.surjective ha 1
  have split {v} (hv : a v = 0) : ∃ (u : U) (c : ZMod q), u.val + c • x = v := by
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp (upper (LinearMap.mem_ker.mpr hv))
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    exact ⟨⟨u,hu⟩, c, rfl⟩
  rw [nd_sym, nd_sym]
  have first (u : U) : b.val x u.val = 0 := roweq ▸ lower u.prop
  constructor
  · intro nd u hu
    change ∀ v : U, b.val u.val v.val = 0 at hu
    have hx : b.val u.val x = 0 := (b.prop _ _).trans (first u)
    have kill (v) (hv : a v = 0) : b.val u.val v = 0 := by
      obtain ⟨w,c,rfl⟩ := split hv
      simp [hu, hx]
    let c := b.val u.val z
    have eqn : u.val = c • x := by
      refine sub_eq_zero.mp (nd _ fun v => ?_)
      have h := kill (v - a v • z) (by simp [hz])
      rw [map_sub, map_smul, sub_eq_zero] at h
      simp [h, roweq, c, mul_comm]
    exact Subtype.ext (disjoint_def.mp hd _ u.prop (mem_span_singleton.mpr ⟨_,eqn.symm⟩))
  · intro nd v hv
    have h : a v = 0 := by rw [← roweq, b.prop]; exact hv x
    obtain ⟨w,c,rfl⟩ := split h
    have hw : w = 0 := nd w fun u => by
      change b.val w.val u.val = 0
      simpa [first] using hv u.val
    subst w
    have hc : c = 0 := by simpa [roweq,hz] using hv z
    simp [hc]

variable [Finite V]
open Classical

lemma choose_U (hx : x ≠ 0) (ha : a ≠ 0) :
    ∃ U : Submodule (ZMod q) V,
      U ≤ a.ker ∧ a.ker ≤ U ⊔ ZMod q ∙ x ∧ Disjoint U (ZMod q ∙ x) ∧
      finrank (ZMod q) U + (if a x = 0 then 2 else 1) = finrank (ZMod q) V := by
  have r := Module.Dual.finrank_ker_add_one_of_ne_zero ha
  split
  next h =>
    let L := ZMod q ∙ x
    have hk : L ≤ a.ker := (span_singleton_le_iff_mem _ _).mpr h
    obtain ⟨W,hW⟩ := L.exists_isCompl
    let U := a.ker ⊓ W
    have hu : U ⊔ L = a.ker := by
      rw [inf_sup_assoc_of_le W hk, hW.symm.sup_eq_top, inf_top_eq]
    have hd : Disjoint U L := hW.symm.disjoint.mono_left inf_le_right
    refine ⟨U, inf_le_left, hu.ge, hd, ?_⟩
    have hr := finrank_sup_add_finrank_inf_eq U L
    have hl : finrank (ZMod q) L = 1 := finrank_span_singleton hx
    rw [hu, hd.eq_bot, finrank_bot, add_zero, hl] at hr
    omega
  next h =>
    exact ⟨a.ker, le_rfl, le_sup_left,
      disjoint_span_singleton.mpr fun hh => (h hh).elim, r⟩

omit [Finite V] in
lemma eval_balanced (hx : x ≠ 0) :
    Balanced (fun a : V →ₗ[ZMod q] ZMod q => a x) := by
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_eq_one (ZMod q) hx
  refine Balanced.by_shift fun c => ⟨Equiv.addLeft (c • t), ?_⟩
  intro a
  change ((c • t + a) _) = _
  simp [ht]

end Row

omit [Fact q.Prime] in
lemma beta_step (n : ℕ) :
    beta q (n+1) = beta q n * (if n % 2 = 0 then 1 - ((q : ℝ)^(n+1))⁻¹ else 1) := by
  unfold beta
  split
  · rw [show (n+1+1)/2 = (n+1)/2 + 1 by omega, prod_range_succ,
      show (2 * (((n+1)/2 : ℕ) : ℤ) + 1) = ((n+1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
  · rw [show (n+1+1)/2 = (n+1)/2 by omega, mul_one]

omit [Fact q.Prime] in
lemma beta_rec (m : ℕ) (hm : 0 < m) :
    beta q m = (1 - (q : ℝ)⁻¹) * beta q (m-1) +
      ((q : ℝ)⁻¹ - ((q : ℝ)^m)⁻¹) * beta q (m-2) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [beta_step, Nat.succ_sub_one]
    cases m with
    | zero => simp [mul_comm]
    | succ n =>
      rw [beta_step, Nat.succ_sub_succ, Nat.succ_sub_one, pow_succ, mul_inv_rev]
      split_ifs <;> first | omega | ring

open Row

lemma nd_av (V : Type*) [AddCommGroup V] [Module (ZMod q) V] [Finite V]
    (m : ℕ) (hm : finrank (ZMod q) V = m) :
    av (fun b : Sym q V => yes b.val.Nondegenerate) = beta q m := by
  classical
  induction m using Nat.strong_induction_on generalizing V with
  | h m ih =>
    rcases subsingleton_or_nontrivial V with hV|hV
    · subst m
      have h (b : Sym q V) : b.val.Nondegenerate :=
        (nd_sym b).mpr (fun _ _ => Subsingleton.elim _ _)
      simp [h, Module.finrank_zero_of_subsingleton, beta]
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    have hmpos : 0 < m := hm ▸ Module.finrank_pos
    have balanced := row_balanced (q := q) hx

    -- Condition on the first row.
    have fiber (a : V →ₗ[ZMod q] ZMod q) :
        av (fun b : {b // row x b = a} => yes b.val.val.Nondegenerate) =
          (1 - yes (a x = 0)) * beta q (m-1) +
          (yes (a x = 0) - yes (a = 0)) * beta q (m-2) := by
      have := balanced.inhab a
      by_cases ha : a = 0
      · have h (b : {b // row x b = a}) : ¬ b.val.val.Nondegenerate := by
          have hz : b.val.val x = 0 := b.prop.trans ha
          exact fun h => hx (h.1 x fun _ => by rw [hz]; rfl)
        subst a
        simp [h]
      obtain ⟨U, lower, upper, hd, dim⟩ := choose_U hx ha
      calc
        _ = av (fun b => yes (restrictRow x a U b).val.Nondegenerate) := by
          refine av_congr fun b => congrArg yes (propext ?_)
          exact restrict_nd b.val b.prop ha lower upper hd
        _ = av (fun b : Sym q U => yes b.val.Nondegenerate) :=
          (restrict_balanced a hd).through (fun b => yes b.val.Nondegenerate)
        _ = _ := by
          split at dim
          next h =>
            rw [ih (m-2) (by omega) _ (by omega)]
            simp [h,ha]
          next h =>
            rw [ih (m-1) (by omega) _ (by omega)]
            simp [h,ha]

    rw [balanced.av_fiber]
    simp only [fiber]
    have e := (eval_balanced (q := q) hx).hit 0
    rw [Nat.card_zmod] at e
    rw [av_add, av_mul, av_mul, av_sub, av_sub, av_const, e, av_hit, spaceCard q]
    have rank : finrank (ZMod q) (V →ₗ[ZMod q] ZMod q) = m :=
      Subspace.dual_finrank_eq.trans hm
    rw [rank]
    exact (beta_rec q m hmpos).symm

theorem nonsingular (V : Type*) [AddCommGroup V] [Module (ZMod q) V] [Finite V] :
    (Nat.card {b : Sym q V // b.val.Nondegenerate} : ℝ) / Nat.card (Sym q V) =
      beta q (finrank (ZMod q) V) := by
  rw [← av_yes]
  exact nd_av q V _ rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine
