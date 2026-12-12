module

import Mathlib.Order.CompactlyGenerated.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Continuation
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTile

/-!
# Pinning calibration

We deal with the fact that we did not demand CM points dense
for analytic topology in each patch. Instead we know that
there is a CM point in some patch, and CM points are dense enough
for *germ* uniqueness there.

Choosing finitely many, and using overlap constraints, suffices.
For an assignment Q satisfying all constraints in all patches,
`P⁻¹ Q` is an analytic matrix on the base, agreeing on overlaps.
Flag agreement of P and Q is a fixed list of entry vanishings
in that matrix; thus we get agreement everywhere from the germ.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

abbrev Values := X.patch → GroupGL X

def Covering (Q : (i → ℂ) → Values X) : Prop :=
  (∀ j, ∃ g, ∀ x ∈ X.U j, Q x j = g * X.P j x) ∧
  ∀ x j k, x ∈ X.U j → x ∈ X.U k → seam X j k x = Q x k * (Q x j)⁻¹

variable {X} {Q : (i → ℂ) → Values X}

lemma parabolic_iff (p g : GroupGL X) :
    g.val ∈ parabolic (flag X p) ↔ flag X (g*p) = flag X p := by
  change FlagInterpolation.Maps (flag X p) (flag X p) g.val ↔ _
  rw [← FlagInterpolation.push_le, ← flag_mul]
  exact ⟨flag_le X,le_of_eq⟩

lemma flag_ratio (p q : GroupGL X) :
    flag X q = flag X p ↔
      ∀ k l, X.grade l < X.grade k → (p⁻¹*q).val l k = 0 := by
  have e : flag X q = flag X p ↔ flag X (p⁻¹*q) = flag X 1 :=
    ⟨fun h => by rw [flag_mul,h,← flag_mul,inv_mul_cancel],
     fun h => by rw [← mul_inv_cancel_left p q, flag_mul,h,← flag_mul,mul_one]⟩
  rw [e,flag_test]
  simp [flag,FlagInterpolation.mem_std]

open scoped Matrix.Norms.Operator in
lemma exists_ratio (h : X.Good) (hq : Covering X Q) :
    ∃ r : (i → ℂ) → Matrix X.n X.n ℂ,
      (∀ x ∈ X.base, ∃ g, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[X.base] x] r) ∧
      (∀ x j, x ∈ X.U j → r x = ((X.P j x)⁻¹ * Q x j).val) := by
  have a (x) : ∃ r, ∀ j, x ∈ X.U j → r = ((X.P j x)⁻¹ * Q x j).val := by
    by_cases hx : x ∈ X.base
    · obtain ⟨j,hj⟩ := h.cover x hx
      refine ⟨((X.P j x)⁻¹ * Q x j).val, fun k hk => congrArg Units.val ?_⟩
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← seam,hq.2 x j k hj hk]
      group
    · exact ⟨0,fun _ hj => (hx (h.subset_base _ hj)).elim⟩
  choose r e using a
  refine ⟨r, fun x hx => ?_,e⟩
  obtain ⟨j,hj⟩ := h.cover x hx
  obtain ⟨f,t,c,-⟩ := h.P_inv_jet hj
  obtain ⟨u,v,b,-⟩ := h.P_jet hj
  obtain ⟨g,m⟩ := hq.1 j
  refine ⟨fun x => f x * (g.val * u x), t.mul (analyticAt_const.mul v), ?_⟩
  filter_upwards [patch_nhds h hj,
    mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp (c.and b))] with y hy he
  rw [e y j hy,m y hy,(he hy).1,(he hy).2]
  rfl

def pinned (k : X.patch) (S : Set (i → ℂ)) (x : i → ℂ) (v : Values X) : Prop :=
  x ∈ S → flag X (v k) = flag X (X.P k x)

lemma thin (k : X.patch) (S : Set (i → ℂ)) (s : S ⊆ X.U k) :
    ∃ S₀ ⊆ S, S₀.Finite ∧ ∀ Q, Covering X Q →
      (∀ x, pinned k S₀ x (Q x)) → ∀ x, pinned k S x (Q x) := by
  let V (x : S) := parabolic (flag X (X.P k x))
  have e : IsCompactElement (OrderDual.toDual (⨅ x, V x)) :=
    isSupFiniteCompact_iff_all_elements_compact.mp
      WellFoundedGT.isSupFiniteCompact _
  obtain ⟨J,b⟩ := e.exists_finset_of_le_iSup (fun x => OrderDual.toDual (V x)) le_rfl
  change (⨅ x ∈ J, V x) ≤ ⨅ x, V x at b
  refine ⟨Subtype.val '' (J : Set S), image_subset_iff.mpr (fun x _ => x.prop), J.finite_toSet.image _,
    fun Q hc a x hx => ?_⟩
  obtain ⟨g,m⟩ := hc.1 k
  rw [m x (s hx), ← parabolic_iff]
  apply (b.trans (iInf_le V ⟨x,hx⟩))
  simp only [Submodule.mem_iInf]
  intro y hy
  have n := a y ⟨_,hy,rfl⟩
  rwa [m _ (s y.prop), ← parabolic_iff] at n

structure ValidCalibration (k : X.patch) (S : Set (i → ℂ)) : Prop where
  finite : S.Finite
  subset : S ⊆ X.U k
  algebraic : ∀ x ∈ S, AG.QPt x ∧ ∀ d,
    DefinedOver qbar (SetLike.coe (flag X (X.P k x) d))
  force : ∀ Q, Covering X Q → (∀ x, pinned k S x (Q x)) →
    ∀ j, ∀ x ∈ X.U j, flag X (Q x j) = flag X (X.P j x)

lemma first_cm {T : Tile} (s : T.Spec) (b : (T.base 1).Nonempty) :
    ∃ x, T.special 1 {x} := by
  obtain ⟨a,ha⟩ := b
  have p := (s.least AG.zi_singleton (singleton_subset_iff.mpr ha)).1.1
  have m := (s.irr p).nonempty
  by_contra! e
  rw [← s.dense p] at m
  simp [e,AG.zcl_empty] at m

open scoped Matrix.Norms.Operator in
lemma exists_pins {T : Tile} {X : AffineSystem (T.ipow 1)} (s : T.Spec)
    (h : X.Good) (t : DegreeEstimates.Tuned T X) :
    ∃ k : X.patch, ∃ S, ValidCalibration k S := by
  have b {x} (hx : T.special 1 {x}) : x ∈ X.base := t.base ▸ s.sub hx rfl
  obtain ⟨a,ha⟩ := first_cm s (t.base ▸ X.base_nonempty)
  obtain ⟨k,hk⟩ := h.cover _ (b ha)
  obtain ⟨S,sub,fin,m⟩ := thin k {x ∈ X.U k | T.special 1 {x}} (fun _ => And.left)
  refine ⟨k,S,fin,(fun _ hx => (sub hx).1), ?_, ?_⟩
  · intro x hx
    obtain ⟨hy,c⟩ := sub hx
    refine ⟨AG.defined_singleton.mp (s.defined c), ?_⟩
    rw [show flag X (X.P k x) = (X.V.fiber (X.lift k x)).F from (h.F _).symm]
    apply cm_defined
    rwa [← t.cm, h.section_lift _ _ hy]
  · intro Q hc hp j x hx
    obtain ⟨r,an,e⟩ := exists_ratio h hc
    rw [flag_ratio, ← e x j hx]
    intro i l il
    let L : Matrix X.n X.n ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ l i)
    have p (y) (hy : y ∈ X.base) : ∃ g, AnalyticAt ℂ g y ∧ g =ᶠ[𝓝[X.base] y] L ∘ r := by
      obtain ⟨_,ag,eg⟩ := an y hy
      exact ⟨_, (L.analyticAt _).comp ag, eg.fun_comp _⟩
    refine persist h _ p a (b ha) ?_ x (h.subset_base j hx)
    obtain ⟨g,ag,eg⟩ := p a (b ha)
    have v := t.germ a ha g ag (by
      filter_upwards [eventually_nhdsWithin_iff.mp (eg.and (patch_nhds h hk))] with y hy c
      obtain ⟨u,w⟩ := hy (b c)
      change g y = r y l i at u
      rw [u,e y k w]
      exact (flag_ratio ..).mp (m Q hc hp y ⟨w,c⟩) i l il)
    rw [← t.base] at v
    exact eg.symm.trans v

end OAI.AlgebraicGeometry.ZilberPink.Listing
