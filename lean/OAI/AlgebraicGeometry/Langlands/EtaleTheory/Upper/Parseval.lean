module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.RootsExact
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import OAI.NumberTheory.Langlands.RootsBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.WedgeByVector
import OAI.NumberTheory.Langlands.FRep.IsContinuous.Continuous
import OAI.NumberTheory.Langlands.ExteriorSpectra
import OAI.NumberTheory.Langlands.Newton

/-!
# The moment method

The main export is `Scene.parseval`.
-/

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Langlands Extensions

/-!
## Vector spectral cut

A recursive presentation: vectors killed by polynomials split with
roots satisfying a predicate.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open Module

variable {k V W U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
  {f : End k V} {g : End k W} {h : End k U}
  {p q r : k → Prop} {x y : V}

inductive Cost (f : End k V) (p : k → Prop) : V → Prop where
  | zero : Cost f p 0
  | step {x a} : p a → Cost f p (f x - a • x) → Cost f p x

namespace Cost

theorem mono (hx : Cost f p x) (hpq : ∀ a, p a → q a) : Cost f q x := by
  induction hx with
  | zero => exact .zero
  | step ha _ ih => exact .step (hpq _ ha) ih

theorem map (hx : Cost f p x) (i : V →ₗ[k] W) (hi : ∀ x, i (f x) = g (i x)) :
    Cost g p (i x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | step ha _ ih =>
    rw [map_sub, hi, map_smul] at ih
    exact .step ha ih

theorem smul (hx : Cost f p x) (c : k) : Cost f p (c • x) :=
  hx.map (c • LinearMap.id) (fun _ => (f.map_smul _ _).symm)

theorem act (hx : Cost f p x) : Cost f p (f x) := hx.map f (fun _ => rfl)

theorem add (hx : Cost f p x) (hy : Cost f p y) : Cost f p (x+y) := by
  induction hx generalizing y with
  | zero => simpa
  | @step x a ha _ ih =>
    refine .step ha ?_
    rw [map_add, smul_add, add_sub_add_comm]
    exact ih (hy.map (f - a • LinearMap.id) (by simp))

theorem bilinear (i : V →ₗ[k] W →ₗ[k] U) (hi : ∀ x y, i (f x) (g y) = h (i x y))
    (hm : ∀ a b, p a → q b → r (a*b))
    {z : W} (hx : Cost f p x) (hz : Cost g q z) : Cost h r (i x z) := by
  induction hx generalizing z with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact .zero
  | @step x a ha _ ih =>
    induction hz with
    | zero => rw [map_zero]; exact .zero
    | @step z b hb hz ih' =>
      refine .step (hm _ _ ha hb) ?_
      have hz' : Cost g q z := .step hb hz
      have hh := (ih hz'.act).add (ih'.smul a)
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hi,
        map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel] at hh
      exact hh

theorem eigen (hx : Cost f p x) {a : k} (hx0 : x ≠ 0) (hxa : f x = a • x) : p a := by
  induction hx with
  | zero => contradiction
  | @step x b hb _ ih =>
    rcases eq_or_ne a b with rfl | hab
    · exact hb
    rw [hxa, ← sub_smul] at ih
    exact ih (smul_ne_zero (sub_ne_zero.mpr hab) hx0) (by rw [map_smul, hxa, smul_comm])

theorem functional (hx : Cost f p x) {i : V →ₗ[k] k} {a : k}
    (hi : ∀ y, i (f y) = a * i y) (hx0 : i x ≠ 0) : p a :=
  (hx.map (g := a • LinearMap.id) i hi).eigen hx0 rfl

def cut (f : End k V) (p : k → Prop) : Submodule k V where
  carrier := {x | Cost f p x}
  add_mem' := add
  zero_mem' := zero
  smul_mem' c _ hx := smul hx c

theorem mem_cut : x ∈ cut f p ↔ Cost f p x := Iff.rfl

def restriction (f : End k V) (p : k → Prop) : End k (cut f p) :=
  LinearMap.restrict f (fun _ hx => act hx)

def proj (f : End k V) (p : k → Prop) : End k (V ⧸ cut f p) :=
  Submodule.mapQ _ _ f (fun _ hx => act hx)

theorem proj_mk (x : V) : proj f p ((cut f p).mkQ x) = (cut f p).mkQ (f x) := rfl

theorem exists_eigen [FiniteDimensional k V] {a : k} (ha : a ∈ f.charpoly.roots) :
    ∃ x : V, x ≠ 0 ∧ f x = a • x := by
  obtain ⟨x, hx⟩ := ((f.hasEigenvalue_iff_isRoot_charpoly a).mpr
    (Polynomial.isRoot_of_mem_roots ha)).exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

theorem sub_root [FiniteDimensional k W]
    (i : W →ₗ[k] V) (hi : Function.Injective i) (hif : ∀ x, i (g x) = f (i x))
    (hip : ∀ x, Cost f p (i x)) {a : k} (ha : a ∈ g.charpoly.roots) :
    p a := by
  obtain ⟨x, hx, he⟩ := exists_eigen ha
  exact (hip x).eigen (fun e => hx (hi (e.trans (map_zero i).symm))) (by rw [← hif, he, map_smul])

theorem quot_root [FiniteDimensional k W]
    (i : V →ₗ[k] W) (hi : Function.Surjective i) (hif : ∀ x, i (f x) = g (i x))
    (hip : ∀ x, i x = 0 ↔ Cost f p x) {a : k} (ha : a ∈ g.charpoly.roots) :
    ¬p a := by
  obtain ⟨y, hy, he⟩ := exists_eigen ha
  obtain ⟨x, rfl⟩ := hi y
  intro h
  refine hy ((hip x).mpr (.step h ((hip _).mp ?_)))
  rw [map_sub, map_smul, hif, he, sub_self]

variable [FiniteDimensional k V] [IsAlgClosed k]

theorem quotient_packet (f : End k V) (p : k → Prop) :
    ∃ t ≤ f.charpoly.roots, t.card = finrank k (V ⧸ cut f p) ∧ ∀ a ∈ t, ¬p a := by
  refine ⟨(proj f p).charpoly.roots, ?_, ?_, ?_⟩
  · rw [LinearMap.charpoly_of_exact (restriction f p) f (proj f p) (cut f p).subtype
      (cut f p).mkQ (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (fun x => ⟨fun e => ⟨⟨_, (Submodule.Quotient.mk_eq_zero _).mp e⟩, rfl⟩,
        by rintro ⟨x, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr x.2⟩) (fun _ => rfl) (fun _ => rfl),
      Polynomial.roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
        (LinearMap.charpoly_monic _).ne_zero)]
    exact Multiset.le_add_left ..
  · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  · exact fun _ => quot_root (cut f p).mkQ (Submodule.mkQ_surjective _)
      (fun _ => rfl) (fun _ => Submodule.Quotient.mk_eq_zero _)

theorem of_roots (h : ∀ a ∈ f.charpoly.roots, p a) (x : V) : Cost f p x := by
  obtain ⟨t, ht, he, hp⟩ := quotient_packet f p
  have ht0 : t = 0 := by
    by_contra hn
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hn
    exact hp a ha (h a (Multiset.mem_of_le ht ha))
  have : Subsingleton (V ⧸ cut f p) :=
    (finrank_zero_iff ..).mp (he.symm.trans (by simp [ht0]))
  exact (Submodule.Quotient.mk_eq_zero (cut f p)).mp (Subsingleton.elim _ _)

end Cost

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

/-!
## Two-mark moment lemma
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene

open Filter Topology TensorProduct

open Extensions.Multiset (powerSum)

variable {k : Type} [Field k] {G : Type*} [Group G] {s : Scene G}

namespace Mark

variable (x : s.Mark)

theorem ne_zero : x.n ≠ 0 := x.pos.ne'

theorem power (m : ℕ) (hm : 0 < m) :
    ∃ g ∈ s.obs (x.n*m), IsConj (x.g^m) g := by
  obtain ⟨h, hh, e⟩ := x.conjugate
  obtain ⟨g, hg, e'⟩ := s.powers _ _ x.pos hm h hh
  exact ⟨g, hg, (e.pow _).trans e'⟩

def conj (a : G) : s.Mark where
  n := x.n
  pos := x.pos
  g := a * x.g * a⁻¹
  conjugate := by
    obtain ⟨h, hh, e⟩ := x.conjugate
    exact ⟨h, hh, (isConj_iff.mpr ⟨a, rfl⟩).symm.trans e⟩

variable (ι : k →+* ℂ)

def rad (a : k) : ℝ := ‖ι a‖ ^ (x.n : ℝ)⁻¹

theorem rad_nonneg (a : k) : 0 ≤ x.rad ι a :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem rad_pos {a : k} (ha : a ≠ 0) : 0 < x.rad ι a :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero _).mpr ha)) _

theorem rad_mul (a b : k) : x.rad ι (a*b) = x.rad ι a * x.rad ι b := by
  simp [rad, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

theorem rad_one : x.rad ι 1 = 1 := by simp [rad]

theorem rad_prod (t : Multiset k) : x.rad ι t.prod = (t.map (x.rad ι)).prod := by
  induction t using Multiset.induction <;> simp [rad_mul, rad_one, *]

theorem rad_exp (a : k) : x.rad ι a ^ x.n = ‖ι a‖ :=
  Real.rpow_inv_natCast_pow (norm_nonneg _) x.ne_zero

theorem rad_pow (a : k) : x.rad ι (a ^ x.n) = ‖ι a‖ := by
  rw [rad, map_pow, norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) x.ne_zero]

theorem le_rad_iff (a : k) {R : ℝ} (hR : 0 ≤ R) :
    x.rad ι a ≤ R ↔ ‖ι a‖ ≤ R ^ x.n := by
  rw [← rad_exp x, pow_le_pow_iff_left₀ (rad_nonneg ..) hR x.ne_zero]

def Bound (X : FRep k G) (R : ℝ) : Prop := ∀ a ∈ X.roots x.g, x.rad ι a ≤ R

def Pure (X : FRep k G) (R : ℝ) : Prop := ∀ a ∈ X.roots x.g, x.rad ι a = R

abbrev Cheap (X : FRep k G) (R : ℝ) (v : X) : Prop :=
  Cost (X.ρ x.g) (fun a => x.rad ι a ≤ R) v

end Mark

variable {ι : k →+* ℂ} {x y : s.Mark} {A B : ℝ} {X Y : FRep k G}

theorem Mark.Bound.cheap [IsAlgClosed k] (h : x.Bound ι X A) (v : X) :
    x.Cheap ι X A v := Cost.of_roots h v

theorem Mark.Cheap.tensor {v : X} {w : Y} (hv : x.Cheap ι X A v) (hw : x.Cheap ι Y B w) :
    x.Cheap ι (X.tensor Y) (A*B) (v ⊗ₜ w) :=
  Cost.bilinear (TensorProduct.mk k X Y) (fun _ _ => rfl)
    (fun a b ha hb => (x.rad_mul ι a b).trans_le
      (mul_le_mul ha hb (x.rad_nonneg ..) ((x.rad_nonneg ..).trans ha))) hv hw

variable (ι x y X) in
def joint (C : ℝ) : Submodule k X :=
  Submodule.span k {v | ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A*B ≤ C ∧
    x.Cheap ι X A v ∧ y.Cheap ι X B v}

variable (ι x y X) in
def Joint (C : ℝ) : Prop := joint ι x y X C = ⊤

theorem mem_joint {C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : A*B ≤ C)
    {v : X} (hx : x.Cheap ι X A v) (hy : y.Cheap ι X B v) : v ∈ joint ι x y X C :=
  Submodule.subset_span ⟨A, B, hA, hB, hC, hx, hy⟩

theorem Joint.tensor (hX : Joint ι x y X A) (hY : Joint ι x y Y B) :
    Joint ι x y (X.tensor Y) (A*B) := by
  rw [Joint, eq_top_iff]
  intro z hz; clear hz
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => exact add_mem hx hy
  | tmul v w =>
    have hv : v ∈ joint ι x y X A := by rw [hX]; trivial
    have hw : w ∈ joint ι x y Y B := by rw [hY]; trivial
    induction hv, hw using Submodule.span_induction₂ with
    | mem_mem v w hv hw =>
      obtain ⟨P, Q, hP, hQ, hPQ, hvx, hvy⟩ := hv
      obtain ⟨R, S, hR, hS, hRS, hwx, hwy⟩ := hw
      refine mem_joint (mul_nonneg hP hR) (mul_nonneg hQ hS) ?_
        (Mark.Cheap.tensor hvx hwx) (Mark.Cheap.tensor hvy hwy)
      rw [mul_mul_mul_comm]
      exact mul_le_mul hPQ hRS (mul_nonneg hR hS) ((mul_nonneg hP hQ).trans hPQ)
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ hx hy => rw [add_tmul]; exact add_mem hx hy
    | add_right _ _ _ _ _ _ hx hy => rw [tmul_add]; exact add_mem hx hy
    | smul_left _ _ _ _ _ hx => rw [← smul_tmul']; exact Submodule.smul_mem _ _ hx
    | smul_right _ _ _ _ _ hx => rw [tmul_smul]; exact Submodule.smul_mem _ _ hx

theorem Joint.functional {b : k} (hX : Joint ι x y X A)
    (hb : s.Functional X b) : ‖ι b‖ ^ 2 ≤ A := by
  by_contra! h
  obtain ⟨f, hf, he⟩ := hb
  refine hf (LinearMap.ker_eq_top.mp (top_unique ?_))
  rw [← hX]
  refine Submodule.span_le.mpr ?_
  rintro v ⟨R, S, hR, _, hRS, hx, hy⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  by_contra hv
  have h1 := Cost.functional hx (he x) hv
  have h2 := Cost.functional hy (he y) hv
  rw [Mark.rad_pow] at h1 h2
  exact h.not_ge ((sq _).trans_le ((mul_le_mul h1 h2 (norm_nonneg _) hR).trans hRS))

variable [IsAlgClosed k]

variable (ι X) in
theorem trace_power (g : G) (m : ℕ) :
    ι (X.char (g ^ m)) = powerSum ((X.roots g).map ι) m := by
  rw [← X.sum_roots, X.roots_pow]
  simp [map_multiset_sum, powerSum]

variable (ι X) in
theorem trace_power_observed (z : s.Mark) (m : ℕ) (hm : 0 < m) :
    ∃ g ∈ s.obs (z.n*m), ι (X.char g) = powerSum ((X.roots z.g).map ι) m := by
  obtain ⟨g, hg, h⟩ := z.power m hm
  refine ⟨g, hg, ?_⟩
  obtain ⟨a, rfl⟩ := isConj_iff.mp h
  rw [← trace_power, ← X.sum_roots, X.roots_conj, X.sum_roots]

omit [IsAlgClosed k] in
theorem le_Lef {n : ℕ} (h : ∀ g ∈ s.obs n, 0 ≤ (ι (X.char g)).re)
    {g : G} (hg : g ∈ s.obs n) : (ι (X.char g)).re ≤ (s.Lef ι X n).re := by
  change _ ≤ Complex.reAddGroupHom _
  rw [Lef, map_multiset_sum, Multiset.map_map]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hg
  rw [ht, Multiset.map_cons, Multiset.sum_cons]
  apply le_add_of_nonneg_right
  refine Multiset.sum_nonneg (fun _ a => ?_)
  obtain ⟨_, ha, rfl⟩ := Multiset.mem_map.mp a
  exact h _ (ht.symm ▸ Multiset.mem_cons_of_mem ha)

variable [TopologicalSpace k] [TopologicalSpace G]

theorem positive_bound (hv : s.Valid ι) (hc : X.IsContinuous)
    (hp : ∀ n : ℕ, 0 < n → ∀ g ∈ s.obs n, 0 ≤ (ι (X.char g)).re)
    (hB : 0 ≤ B) (hb : ∀ b, s.Functional X b → ‖ι b‖ ≤ B) (z : s.Mark) :
    z.Bound ι X (s.q * B) := by
  obtain ⟨t, u, eq, hu⟩ := hv X hc
  have hqB := mul_nonneg s.pos.le hB
  have hu' (a) (ha : a ∈ u) : ‖a‖ ≤ s.q * B := by
    obtain ⟨b, rfl, hf⟩ := hu a ha
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.pos.le]
    exact mul_le_mul_of_nonneg_left (hb b hf) s.pos.le

  intro a ha
  rw [Mark.le_rad_iff _ _ _ hqB]
  apply norm_le_of_powerSum (C := u.card) (pow_nonneg hqB _) _ (Multiset.mem_map_of_mem ι ha)
  filter_upwards [align_atTop (eventually_gt_atTop 0),
    powerSum_align (t.map (· ^ z.n))] with m hm ht
  rw [Multiset.powerSum_map_pow] at ht
  obtain ⟨g, hg, he⟩ := trace_power_observed ι X z m hm
  rw [← he, ← pow_mul]
  refine (le_Lef (hp _ (mul_pos z.pos hm)) hg).trans ?_
  rw [eq _ (mul_pos z.pos hm), Complex.sub_re]
  exact (sub_le_self _ ht).trans ((Complex.re_le_norm _).trans (norm_powerSum hu' _))

variable [IsTopologicalRing k]

private theorem tensor_power (h : Joint ι x y X A) (hc : X.IsContinuous)
    {g : G} {a : k} (ha : a ∈ X.roots g) {m : ℕ} (hm : 0 < m) :
    ∃ Y : FRep k G, Joint ι x y Y (A ^ m) ∧ Y.IsContinuous ∧ a ^ m ∈ Y.roots g ∧
      ∀ f, Y.char f = X.char f ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨X, by simpa, hc, by simpa, fun _ => (pow_one _).symm⟩
  | succ m _ ih =>
    obtain ⟨Y, hY, hc', ha', e⟩ := ih
    rw [pow_succ, pow_succ]
    refine ⟨Y.tensor X, hY.tensor h, hc'.tensor hc, ?_, ?_⟩
    · rw [FRep.roots_tensor, Multiset.mem_tensor]
      exact ⟨_, ha', _, ha, rfl⟩
    · intro f
      rw [FRep.char_tensor, Pi.mul_apply, e, pow_succ]

/-- If spanned by jointly cheap vectors for two marks, the geometric
mean cost bounds spectral radii for every mark. -/
theorem Joint.bound (h : Joint ι x y X A) (hA : 0 ≤ A)
    (hv : s.Valid ι) (hc : X.IsContinuous) (hr : s.RealTrace ι X)
    (z : s.Mark) {a : k} (ha : a ∈ X.roots z.g) :
    z.rad ι a ^ 2 ≤ A := by
  apply le_of_pow_bound (C := s.q) hA
  filter_upwards [align_atTop (eventually_gt_atTop 0)] with m hm
  obtain ⟨Y, hY, hc', ha', e⟩ := tensor_power h hc ha (mul_pos (by decide : 0 < 2) hm)
  have e' : z.rad ι (a ^ (2*m)) = z.rad ι a ^ (2*m) := by
    generalize 2*m = d
    induction d with
    | zero => simp [Mark.rad_one]
    | succ d ih => rw [pow_succ, Mark.rad_mul, ih, pow_succ]
  rw [← pow_mul, ← e']
  refine positive_bound hv hc' ?_ (pow_nonneg hA m) ?_ z _ ha'
  · intro n hn g hg
    have hh : ((ι (X.char g)).re : ℂ) = ι (X.char g) :=
      Complex.conj_eq_iff_re.mp (by exact Complex.conj_eq_iff_im.mpr (hr n hn g hg))
    rw [e, map_pow, ← hh, ← Complex.ofReal_pow, Complex.ofReal_re, pow_mul]
    positivity
  · intro b hb
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg hA m) (by decide : 2 ≠ 0)).mp ?_
    rw [← pow_mul']
    exact hY.functional hb

theorem uniform (hv : s.Valid ι) (hc : X.IsContinuous) (hr : s.RealTrace ι X)
    (hA : 0 ≤ A) (hx : x.Bound ι X A) (y : s.Mark) : y.Bound ι X A := by
  have hj : Joint ι x x X (A^2) :=
    top_unique fun v _ => mem_joint hA hA (sq _).symm.le (hx.cheap _) (hx.cheap _)
  exact fun a ha => (pow_le_pow_iff_left₀ (y.rad_nonneg ..) hA (by decide : 2 ≠ 0)).mp
    (hj.bound (sq_nonneg _) hv hc hr y ha)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene

/-!
## Cutting at top radius

The two-mark bound for exterior powers makes the lower-radius
spectral cut independent of the mark.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene

open Module exteriorPower

variable {k : Type} [Field k]

section

variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem wedge_span {n : ℕ} {L : Submodule k V} (hd : finrank k (V ⧸ L) < n+1)
    (W : Submodule k (⋀[k]^(n+1) V))
    (hw : ∀ v ∈ L, ∀ u, wedge k n v u ∈ W) : W = ⊤ := by
  let a := ιMulti k (n+1) (M := V)
  have hz {v : Fin (n+1) → V} (hv : v 0 ∈ L) : a v ∈ W := by
    have hh := hw _ hv (ιMulti k n (Fin.tail v))
    rw [wedge_ιMulti, Fin.cons_self_tail] at hh
    exact hh
  have any (v : Fin (n+1) → V) (i) (hv : v i ∈ L) : a v ∈ W := by
    by_cases hi : i = 0
    · exact hz (hi ▸ hv)
    rw [← W.neg_mem_iff, ← a.map_swap v hi]
    exact hz (by simpa)

  rw [eq_top_iff, ← ιMulti_span, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  change a v ∈ W
  have hdep : ¬ LinearIndependent k (fun i => L.mkQ (v i)) := by
    intro h
    exact hd.not_ge (by simpa using h.fintype_card_le_finrank)
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨r, eq, i, hi⟩ := hdep
  have hu : ∑ j, r j • v j ∈ L := by
    have : L.mkQ (∑ j, r j • v j) = 0 := by simpa using eq
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  have hh := any (Function.update v i (∑ j, r j • v j)) i (by simpa)
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    a.map_update_smul, Function.update_eq_self] at hh
  · exact (W.smul_mem_iff hi).mp hh
  · intro j _ hji
    rw [a.map_update_smul, a.map_eq_zero_of_eq _ (i := j) (j := i) _ hji, smul_zero]
    simp [hji]

end

variable {G : Type*} [Group G] {s : Scene G}
  {ι : k →+* ℂ} {X : FRep k G}

open scoped ComplexConjugate

section
variable [IsAlgClosed k]

theorem RealTrace.conj (hr : s.RealTrace ι X) (x : s.Mark) :
    ((X.roots x.g).map ι).map conj = (X.roots x.g).map ι := by
  refine Multiset.eq_of_all_powerSum_eq _ _ (fun m => ?_)
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Multiset.powerSum_zero]
  obtain ⟨g, hg, he⟩ := trace_power_observed ι X x m (Nat.pos_of_ne_zero hm)
  rw [Multiset.powerSum_map, ← he, Complex.conj_eq_iff_im]
  exact hr _ (mul_pos x.pos (Nat.pos_of_ne_zero hm)) g hg

theorem RealTrace.exterior (hr : s.RealTrace ι X) (d : ℕ) :
    s.RealTrace ι (X.exterior d) := by
  intro n hn g hg
  rw [← FRep.sum_roots, FRep.roots_exterior]
  change (ι ((X.roots g).esymm d)).im = 0
  rw [← Multiset.esymm_map, ← Complex.conj_eq_iff_im, ← Multiset.esymm_map]
  exact congrArg (fun t => Multiset.esymm t d) (hr.conj ⟨n, hn, g, g, hg, .refl _⟩)

end

theorem attains_or_zero {α : Type*} (t : Multiset α) (f : α → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ a ∈ t, f a ≤ r) ∧ (r = 0 ∨ ∃ a ∈ t, f a = r) := by
  induction t using Multiset.induction with
  | empty => exact ⟨0, le_rfl, by simp, Or.inl rfl⟩
  | cons a t ih =>
    obtain ⟨r, hr, h, he⟩ := ih
    simp only [Multiset.mem_cons]
    rcases le_total (f a) r with ha | ha
    · refine ⟨r, hr, ?_, ?_⟩
      · rintro b (rfl | hb)
        exact ha
        exact h b hb
      · rcases he with e | ⟨b, hb, e⟩
        exact Or.inl e
        exact Or.inr ⟨_, Or.inr hb, e⟩
    · refine ⟨_, hr.trans ha, ?_, Or.inr ⟨a, Or.inl rfl, rfl⟩⟩
      rintro b (rfl | hb)
      exact le_rfl
      exact (h b hb).trans ha

variable (ι X) in
structure Mark.Gap (x : s.Mark) (A R : ℝ) : Prop where
  nonneg : 0 ≤ A
  lt : A < R
  gap (a : k) : a ∈ X.roots x.g → x.rad ι a ≤ A ∨ x.rad ι a = R

variable (ι X) in
def Mark.low (x : s.Mark) (A : ℝ) : Submodule k X :=
  Cost.cut (X.ρ x.g) (fun a => x.rad ι a ≤ A)

variable {x y : s.Mark} {A B R : ℝ}

theorem Mark.Bound.exists_gap (hx : x.Bound ι X R) (hR : 0 < R) :
    ∃ A, x.Gap ι X A R := by
  classical
  obtain ⟨A, ha, hb, hc⟩ := attains_or_zero
    ((X.roots x.g).filter (fun a => x.rad ι a < R)) (x.rad ι)
  simp only [Multiset.mem_filter] at hb hc
  refine ⟨A, ha, ?_, fun a h => ?_⟩
  · rcases hc with rfl | ⟨_, ⟨_, hl⟩, rfl⟩ <;> assumption
  · exact (hx a h).lt_or_eq.imp_left (fun hl => hb a ⟨h, hl⟩)

theorem Mark.Gap.bound (h : x.Gap ι X A R) : x.Bound ι X R :=
  fun a ha => (h.gap a ha).elim (fun h' => h'.trans h.lt.le) Eq.le

variable [IsAlgClosed k]

theorem Mark.Bound.exterior (h : x.Bound ι X R) (hR : 0 ≤ R) (d : ℕ) :
    x.Bound ι (X.exterior d) (R ^ d) := by
  intro a ha
  rw [FRep.roots_exterior, Multiset.mem_map] at ha
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨hs, hd⟩ := Multiset.mem_powersetCard.mp ht
  rw [Mark.rad_prod, ← hd]
  clear hd ht
  induction t using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']

    exact mul_le_mul (h _ (Multiset.mem_of_le hs (by simp))) (ih (le_trans (Multiset.le_cons_self ..) hs))
      (by rw [← Mark.rad_prod]; exact Mark.rad_nonneg ..) hR

theorem Mark.Gap.high (h : x.Gap ι X A R) {d : ℕ}
    (hd : finrank k (X.V ⧸ x.low ι X A) = d) :
    ∃ a ∈ (X.exterior d).roots x.g, x.rad ι a = R ^ d := by
  obtain ⟨t, ht, he, hp⟩ := Cost.quotient_packet (X.ρ x.g) (fun a => x.rad ι a ≤ A)
  have hc : t.card = d := he.trans hd
  rw [FRep.roots_exterior]
  refine ⟨t.prod, Multiset.mem_map.mpr ⟨_, Multiset.mem_powersetCard.mpr ⟨ht, hc⟩, rfl⟩, ?_⟩
  have hmap : t.map (x.rad ι) = t.map (fun _ => R) := by
    refine Multiset.map_congr rfl (fun a ha => ?_)
    exact (h.gap a (Multiset.mem_of_le ht ha)).resolve_left (hp a ha)
  rw [Mark.rad_prod, hmap, Multiset.map_const', Multiset.prod_replicate, hc]

theorem Mark.Gap.cheap_wedge (h : x.Gap ι X A R) (n : ℕ) {v : X}
    (hv : v ∈ x.low ι X A) (u : X.exterior n) :
    x.Cheap ι (X.exterior (n+1)) (A * R^n) (wedge k n v u) := by
  have hu := (h.bound.exterior (h.nonneg.trans h.lt.le) n).cheap u
  refine Cost.bilinear (wedge k n) (fun v u => (LinearMap.congr_fun
      (map_comp_wedge k n (X.ρ x.g) v) u).symm)
    (fun a b ha hb => (x.rad_mul ι a b).trans_le
      (mul_le_mul ha hb (x.rad_nonneg ..) h.nonneg))
    (show x.Cheap ι X A v from hv) hu

variable [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G]

theorem low_le (hv : s.Valid ι) (hc : X.IsContinuous) (hr : s.RealTrace ι X)
    (hx : x.Gap ι X A R) (hy : y.Gap ι X B R) :
    y.low ι X B ≤ x.low ι X A := by
  by_contra hle
  let L := x.low ι X A ⊔ y.low ι X B
  have hlt : x.low ι X A < L := lt_of_le_not_ge le_sup_left
    (fun h => hle (le_trans le_sup_right h))
  have hdim : finrank k (X.V ⧸ L) < finrank k (X.V ⧸ x.low ι X A) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := L.finrank_quotient_add_finrank
    have := (x.low ι X A).finrank_quotient_add_finrank
    omega

  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hdim)
  rw [hn] at hdim
  obtain ⟨a, ha, he⟩ := hx.high hn
  have hR := hx.nonneg.trans_lt hx.lt
  let C := max A B * R^n * R^(n+1)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (hx.nonneg.trans (le_max_left ..))
    (pow_nonneg hR.le _)) (pow_nonneg hR.le _)
  have hj : Joint ι x y (X.exterior (n+1)) C := by
    refine wedge_span hdim _ ?_
    intro v hv u
    obtain ⟨a, ha', b, hb', rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, LinearMap.add_apply]
    refine add_mem ?_ ?_
    · refine mem_joint (mul_nonneg hx.nonneg (pow_nonneg hR.le _)) (pow_nonneg hR.le _) ?_
        (hx.cheap_wedge n ha' u) ((hy.bound.exterior hR.le _).cheap _)
      unfold C
      gcongr
      exact le_max_left ..
    · refine mem_joint (pow_nonneg hR.le _) (mul_nonneg hy.nonneg (pow_nonneg hR.le _)) ?_
        ((hx.bound.exterior hR.le _).cheap _) (hy.cheap_wedge n hb' u)
      unfold C
      rw [mul_comm]
      gcongr
      exact le_max_right ..
  have hb := hj.bound hC hv (hc.exterior _) (hr.exterior _) x ha
  rw [he, sq] at hb
  have hh := le_of_mul_le_mul_right hb (pow_pos hR _)
  rw [pow_succ'] at hh
  exact (max_lt hx.lt hy.lt).not_ge (le_of_mul_le_mul_right hh (pow_pos hR _))

theorem low_stable (hv : s.Valid ι) (hc : X.IsContinuous) (hr : s.RealTrace ι X)
    (hx : x.Gap ι X A R) (g : G) {v : X} (h : v ∈ x.low ι X A) :
    X.ρ g v ∈ x.low ι X A := by
  let z := x.conj g
  have hz : z.Gap ι X A R := by
    refine ⟨hx.nonneg, hx.lt, fun a ha => hx.gap a ?_⟩
    rwa [← X.roots_conj g]
  apply low_le hv hc hr hx hz
  change Cost (X.ρ (g*x.g*g⁻¹)) (fun a => x.rad ι a ≤ A) (X.ρ g v)
  refine Cost.map h _ (fun v => ?_)
  simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

section
omit [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G]

theorem low_properties (hr : s.RealTrace ι X)
    (hx : x.Gap ι X A R) (L : X.Subrep) (hL : L.toSubmodule = x.low ι X A) :
    x.Bound ι (X.sub L) A ∧ x.Pure ι (X.quot L) R ∧ (ι ((X.sub L).char x.g)).im = 0 := by
  have he := (X.ses_sub_quot L).roots x.g
  have hs : x.Bound ι (X.sub L) A := by
    intro a ha
    refine Cost.sub_root (p := fun b => x.rad ι b ≤ A)
      (f := X.ρ x.g) (X.subtype L).toLinearMap (X.subtype_injective _) (fun _ => rfl) ?_ ha
    intro v
    change v.val ∈ x.low ι X A
    rw [← hL]
    exact v.property

  have hq : x.Pure ι (X.quot L) R := by
    intro a ha
    refine (hx.gap a (by rw [he, Multiset.mem_add]; exact Or.inr ha)).resolve_left ?_
    refine Cost.quot_root (p := fun b => x.rad ι b ≤ A)
      (f := X.ρ x.g) (X.mkQ L).toLinearMap (X.mkQ_surjective _) (fun _ => rfl) ?_ ha
    intro v
    change X.mkQ L v = 0 ↔ v ∈ x.low ι X A
    rw [X.mkQ_eq_zero, ← hL]
    rfl
  refine ⟨hs, hq, ?_⟩
  let P (z : ℂ) := ‖z‖ ≤ A ^ x.n
  have hf : ((X.roots x.g).map ι).filter P = ((X.sub L).roots x.g).map ι := by
    rw [he, Multiset.map_add, Multiset.filter_add, Multiset.filter_eq_self.mpr ?_,
      add_eq_left, Multiset.filter_eq_nil]
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
      exact fun h => hx.lt.not_ge ((hq a ha).symm.trans_le
        ((x.le_rad_iff _ _ hx.nonneg).mpr h))
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
      exact (x.le_rad_iff _ _ hx.nonneg).mp (hs a ha)
  rw [← FRep.sum_roots, map_multiset_sum, ← hf, ← Complex.conj_eq_iff_im, map_multiset_sum]
  conv_rhs => rw [← hr.conj x, Multiset.filter_map]
  simp only [P, Function.comp_def, Complex.norm_conj]

end

theorem cut (hv : s.Valid ι) (hc : X.IsContinuous) (hr : s.RealTrace ι X)
    (hR : 0 < R) (hx : x.Bound ι X R) :
    ∃ (L : X.Subrep) (A : ℝ), 0 ≤ A ∧ A < R ∧ s.RealTrace ι (X.sub L) ∧
      (∀ y : s.Mark, y.Bound ι (X.sub L) A) ∧
      ∀ y : s.Mark, y.Pure ι (X.quot L) R := by
  obtain ⟨A, h⟩ := hx.exists_gap hR
  let L : X.Subrep := ⟨x.low ι X A, low_stable hv hc hr h⟩
  have hh (y : s.Mark) :
      y.Pure ι (X.quot L) R ∧ (ι ((X.sub L).char y.g)).im = 0 := by
    obtain ⟨B, hb⟩ := (uniform hv hc hr hR.le hx y).exists_gap hR
    exact (low_properties hr hb L (le_antisymm (low_le hv hc hr hb h)
      (low_le hv hc hr h hb))).2
  have hl : s.RealTrace ι (X.sub L) :=
    fun n hn g hg => (hh ⟨n, hn, g, g, hg, .refl _⟩).2
  exact ⟨L, A, h.nonneg, h.lt, hl,
    uniform hv (hc.sub L) hl h.nonneg (low_properties hr h L rfl).1, fun y => (hh y).1⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene

/-!
## Parseval moment method

Main result `Scene.parseval` (see `Scene` for hypotheses):
mean-square bound plus real envelope implies pointwise spectral bound.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene

open Filter Topology Function
open scoped ComplexConjugate

variable {k : Type} [Field k] {G : Type*} [Group G] {s : Scene G}
  {ι : k →+* ℂ} {X Y V : FRep k G} {x : s.Mark} {R : ℝ}

theorem roots_sub (h : X.Embeds Y) (g) {a} (ha : a ∈ X.roots g) : a ∈ Y.roots g := by
  obtain ⟨_, hs⟩ := h.exists_ses
  rw [hs.roots, Multiset.mem_add]
  exact Or.inl ha

theorem pure_func (h : x.Pure ι X R) [IsAlgClosed k] {b : k} (hb : s.Functional X b) :
    ‖ι b‖ = R := by
  obtain ⟨f, hf, e⟩ := hb
  have : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨v, hv⟩ := this
  rw [← x.rad_pow]
  exact (Cost.of_roots (p := fun a => x.rad ι a = R) h v).functional (e x) hv

variable [IsAlgClosed k]

theorem pure_end (h : x.Pure ι X R) :
    x.Pure ι (X.tensor X.dual) 1 := by
  intro c hc
  rw [FRep.roots_tensor, FRep.roots_dual, Multiset.mem_tensor] at hc
  obtain ⟨a, ha, d, hd, rfl⟩ := hc
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hd
  have hn : b ≠ 0 := by rintro rfl; exact X.zero_notMem_roots x.g hb
  rw [Mark.rad_mul, h a ha, ← h b hb, ← Mark.rad_mul, mul_inv_cancel₀ hn, Mark.rad_one]

theorem pure_end_trace (h : x.Pure ι X R) :
    ι ((X.tensor X.dual).char x.g) =
      ((‖ι (X.char x.g)‖ ^ 2 : ℝ) : ℂ) / ((R : ℂ)^2) ^ x.n := by
  have root (a : k) (ha : a ∈ X.roots x.g) :
      ι (a⁻¹) = conj (ι a) / ((R : ℂ)^2)^x.n := by
    rw [map_inv₀, Complex.inv_def, Complex.normSq_eq_norm_sq, ← Mark.rad_exp x,
      h a ha, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_pow, ← pow_mul, mul_comm x.n,
      pow_mul, div_eq_mul_inv]
  have dual : ι (X.dual.char x.g) = conj (ι (X.char x.g)) / ((R : ℂ)^2)^x.n := by
    rw [← FRep.sum_roots, FRep.roots_dual, map_multiset_sum, Multiset.map_map,
      ← X.sum_roots, map_multiset_sum, map_multiset_sum, Multiset.map_map]

    generalize X.roots x.g = t at *
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        add_div, comp_apply, root a (by simp), ih (fun b hb => root b (by simp [hb]))]
      rfl
  rw [FRep.char_tensor, Pi.mul_apply, map_mul, dual, ← mul_div_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem end_Lef (h : ∀ x : s.Mark, x.Pure ι X R) {n : ℕ} (hn : 0 < n) :
    s.Lef ι (X.tensor X.dual) n = s.square ι X n / ((R : ℂ)^2)^n := by
  rw [Lef, square]
  have hh (g) (hg : g ∈ s.obs n) :
      ι ((X.tensor X.dual).char g) = ((‖ι (X.char g)‖ ^ 2 : ℝ) : ℂ) / ((R : ℂ)^2)^n :=
    pure_end_trace (x := (⟨n, hn, g, g, hg, .refl _⟩ : s.Mark)) (h ⟨n, hn, g, g, hg, .refl _⟩)
  generalize s.obs n = t at *
  induction t using Multiset.induction with
  | empty => simp
  | cons g t ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      Complex.ofReal_add, add_div, hh g (by simp), ih (fun a ha => hh a (by simp [ha]))]

omit [IsAlgClosed k] in
theorem square_nonneg (s : Scene G) (ι : k →+* ℂ) (X : FRep k G) (n) :
    0 ≤ s.square ι X n :=
  Multiset.sum_nonneg fun _ h => by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h; positivity

theorem dim_zero_of_square (h : ∀ n, 0 < n → s.square ι X n = 0) (x : s.Mark) :
    X.dim = 0 := by
  have hh (m : ℕ) (hm : 0 < m) : ((X.roots x.g).map ι).powerSum m = 0 := by
    obtain ⟨g, hg, he⟩ := trace_power_observed ι X x m hm
    rw [← he]
    have hh := h _ (mul_pos x.pos hm)
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hg
    rw [square, ht, Multiset.map_cons, Multiset.sum_cons,
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (Multiset.sum_nonneg (by
        intro _ h; obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h; positivity))] at hh
    simpa using hh.1
  have he : X.roots x.g = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨m, hm, he⟩ := ((show ∀ᶠ m in align, 0 < m from
      align_atTop (eventually_gt_atTop 0)).and
        (le_powerSum (Multiset.mem_map_of_mem ι ha))).exists
    rw [hh m hm, Complex.zero_re, mul_zero] at he
    have hn : a ≠ 0 := by rintro rfl; exact X.zero_notMem_roots _ ha
    exact not_lt_of_ge he (pow_pos (norm_pos_iff.mpr ((map_ne_zero _).mpr hn)) _)
  rw [← X.card_roots x.g, he, Multiset.card_zero]

variable {A B : ℝ}

variable (s ι) in
def Mean (X : FRep k G) (B : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 0 < n → s.square ι X n ≤ C * (s.q * B^2)^n

omit [IsAlgClosed k] in
theorem Mean.mono (h : s.Mean ι X A) (hA : 0 ≤ A) (hab : A ≤ B) : s.Mean ι X B := by
  obtain ⟨C, hc⟩ := h
  refine ⟨max C 0, fun n hn => (hc n hn).trans ?_⟩
  have := s.pos
  refine mul_le_mul (le_max_left ..) ?_ (by positivity) (le_max_right ..)
  gcongr

omit [IsAlgClosed k] in
theorem square_triangle
    (h : ∀ g, X.char g = Y.char g + V.char g) (n : ℕ) :
    s.square ι V n ≤ 2 * (s.square ι X n + s.square ι Y n) := by
  unfold square
  induction s.obs n using Multiset.induction with
  | empty => simp
  | cons g t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [add_add_add_comm (‖ι (X.char _)‖ ^ 2), mul_add]
    refine add_le_add ?_ ih
    have he : ι (V.char g) = ι (X.char g) - ι (Y.char g) := by rw [h, map_add, add_sub_cancel_left]
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans
    nlinarith [sq_nonneg (‖ι (X.char g)‖ - ‖ι (Y.char g)‖)]

theorem Mean.ses (hx : s.Mean ι X B) (hy : s.Mean ι Y B) (h : Y.SES X V) :
    s.Mean ι V B := by
  obtain ⟨C, hc⟩ := hx
  obtain ⟨D, hd⟩ := hy
  refine ⟨2 * (C+D), fun n hn =>
    (square_triangle (X := X) (Y := Y) (fun g => ?_) n).trans ?_⟩
  · rw [← X.sum_roots, h.roots, Multiset.sum_add, Y.sum_roots, V.sum_roots]
  · rw [mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hc n hn) (hd n hn)) (by norm_num)

theorem mean_of_bound (hB : 0 ≤ B) (h : ∀ x : s.Mark, x.Bound ι X B) :
    s.Mean ι X B := by
  refine ⟨X.dim ^ 2, fun n hn => ?_⟩
  have hh (g) (hg : g ∈ s.obs n) :
      ‖ι (X.char g)‖ ^ 2 ≤ (X.dim * B^n)^2 := by
    let z : s.Mark := ⟨n, hn, g, g, hg, .refl _⟩
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have h' (a) (ha : a ∈ (X.roots g).map ι) : ‖a‖ ≤ B ^ n := by
      obtain ⟨a, ha', rfl⟩ := Multiset.mem_map.mp ha
      exact (z.le_rad_iff _ _ hB).mp (h z a ha')
    have h1 := norm_powerSum h' 1
    rw [← X.sum_roots, map_multiset_sum]
    simpa [Multiset.powerSum_one] using h1

  calc
    _ ≤ (s.obs n).card * (X.dim * B^n)^2 := by
      unfold square
      generalize s.obs n = t at *
      induction t using Multiset.induction with
      | empty => simp
      | cons g t ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
          Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
        exact add_le_add (hh g (by simp)) (ih (fun a ha => hh a (by simp [ha])))
    _ ≤ s.q ^ n * (X.dim * B^n)^2 := by
      exact mul_le_mul_of_nonneg_right (s.card n hn) (sq_nonneg _)
    _ = _ := by ring

variable [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G] [ContinuousInv G]

theorem pure_obstruction (hv : s.Valid ι) (x : s.Mark)
    (hc : X.IsContinuous) (hp : ∀ x : s.Mark, x.Pure ι X R)
    (hB : 0 ≤ B) (hBR : B < R) (hm : s.Mean ι X B) : X.dim = 0 := by
  obtain ⟨C, hm⟩ := hm
  have hR := hB.trans_lt hBR
  have hq := s.pos
  obtain ⟨t, u, he, hu⟩ := hv _ (hc.tensor hc.dual)
  have he' (n : ℕ) (hn : 0 < n) :
      u.powerSum n - t.powerSum n = ((s.square ι X n / (R ^ 2)^n : ℝ) : ℂ) := by
    rw [← he n hn, end_Lef hp hn]
    push_cast; rfl
  have hm' (n) : 0 ≤ s.square ι X n / (R ^ 2)^n :=
    div_nonneg (square_nonneg ..) (by positivity)

  have hb : s.q * B^2 / R^2 < s.q := by
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hBR hB (by decide)) hq
  refine dim_zero_of_square (ι := ι) (fun n hn => ?_) x
  have hz : u.powerSum n = t.powerSum n := by
    refine powerSum_cancel (C := C) (by positivity) hb ?_ ?_ ?_ n hn
    · intro a ha
      obtain ⟨b, rfl, hf⟩ := hu a ha
      rw [norm_mul, pure_func (pure_end (hp x)) hf, Complex.norm_real,
        Real.norm_of_nonneg hq.le, mul_one]
    · intro m hm
      rw [← sub_nonneg, ← Complex.sub_re, he' m hm, Complex.ofReal_re]
      exact hm' m
    · intro m hpos
      rw [he' m hpos, Complex.norm_real, Real.norm_of_nonneg (hm' m),
        div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hm m hpos) (by positivity)
  have hzero : s.square ι X n / (R ^ 2)^n = 0 :=
    Complex.ofReal_injective (by rw [← he' n hn, hz, sub_self, Complex.ofReal_zero])
  exact (div_eq_zero_iff.mp hzero).resolve_right (by positivity)

theorem shrink (hv : s.Valid ι) (x : s.Mark)
    (hi : X.Embeds V) (hc : V.IsContinuous)
    (hB : 0 ≤ B) (hBR : B < R) (hm : s.Mean ι X B)
    (L : V.Subrep) (hA : 0 ≤ A) (hAR : A < R)
    (hL : ∀ y : s.Mark, y.Bound ι (V.sub L) A)
    (hQ : ∀ y : s.Mark, y.Pure ι (V.quot L) R) :
    X.Embeds (V.sub L) := by
  obtain ⟨i, hi⟩ := hi
  let f := (V.mkQ L).comp i
  let Y := (V.quot L).sub f.range
  have hker : (X.sub f.ker).Embeds (V.sub L) := by
    let j := i.comp (X.subtype f.ker)
    have hj (v : X.sub f.ker) : j v ∈ L := by
      rw [← V.mkQ_eq_zero]
      exact v.property
    refine ⟨FRep.Hom.codRestrict j L hj, fun v w e => ?_⟩
    exact Subtype.ext (hi (congrArg Subtype.val e))
  have hk : s.Mean ι (X.sub f.ker) A :=
    mean_of_bound hA (fun y a ha => hL y _ (roots_sub hker _ ha))
  have hy : s.Mean ι Y (max B A) :=
    (hm.mono hB (le_max_left ..)).ses (hk.mono hA (le_max_right ..))
      (FRep.Hom.ses_ker_range f)

  have hz : Y.dim = 0 :=
    pure_obstruction hv x ((hc.quot L).sub _)
      (fun y a ha => hQ y a (roots_sub ((V.quot L).embeds_sub _) _ ha))
      (hB.trans (le_max_left ..)) (max_lt hBR hAR) hy
  have hd : X.dim = (X.sub f.ker).dim + Y.dim :=
    (FRep.Hom.ses_ker_range f).dim
  rw [hz, add_zero] at hd
  exact ((X.embeds_sub _).iso_of_dim hd.symm).symm.embeds.trans hker

theorem parseval_aux (hv : s.Valid ι)
    (hi : X.Embeds V) (hc : V.IsContinuous) (hr : s.RealTrace ι V)
    (hB : 0 ≤ B) (hm : s.Mean ι X B)
    (x : s.Mark) : x.Bound ι X B := by
  induction V using (measure FRep.dim).wf.induction with
  | h V ih =>
    obtain ⟨R, hR, hb, ha⟩ := attains_or_zero (V.roots x.g) (x.rad ι)
    rcases le_or_gt R B with h | h
    · exact fun _ he => (hb _ (roots_sub hi _ he)).trans h
    have hRpos := hB.trans_lt h
    obtain ⟨a, ha, e⟩ := ha.resolve_left hRpos.ne'
    obtain ⟨L, A, hA, hAR, hr', hL, hQ⟩ := cut hv hc hr hRpos hb
    have hi' := shrink hv x hi hc hB h hm L hA hAR hL hQ
    refine ih _ (V.dim_sub_lt ?_) hi' (hc.sub L) hr'
    rintro rfl
    have := hL x a (roots_sub (V.sub_top.symm.embeds) _ ha)
    exact hAR.not_ge (e.symm.trans_le this)

/-- Abstract Parseval consequence of the moment method. -/
public theorem parseval (hv : s.Valid ι) : s.Parseval ι := by
  intro X V hi hc hr B C hB hm n hn g hg a ha
  let x : s.Mark := ⟨n, hn, g, g, hg, .refl _⟩
  exact (x.le_rad_iff ι a hB).mp (parseval_aux hv hi hc hr hB ⟨C, hm⟩ x a ha)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Scene
