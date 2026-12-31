module

public import OAI.NumberTheory.Langlands.AG.KBase
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic
import OAI.NumberTheory.Langlands.AG.BComplex.BaseChange
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis

/-!
# Perfect maps at directed limits

A canal is a directed system of rings with colimit. At a fixed stage let Q be
perfect, and take its strict base change Q' to the limit. Maps up to homotopy
into Q' (from perfect P over another ring mapping into that stage) come from
some stage, and equality holds eventually.

Here we lay groundwork with strict maps. Lift a semilinear map in one go;
reflect finitely many equations (chain map or homotopy) later.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Filter

namespace Net.K
variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable (k ι) in
/-- Directed system of algebras with colimit. -/
structure Canal where
  R (i : ι) : CommAlgCat.{0} k
  top : CommAlgCat.{0} k
  map {i j : ι} (a : i ≤ j) : R i ⟶ R j
  ιmap (i : ι) : R i ⟶ top
  trans {i j l} (a : i ≤ j) (b : j ≤ l) : map a ≫ map b = map (a.trans b)
  comm {i j} (a : i ≤ j) : map a ≫ ιmap j = ιmap i
  lift (x : top) : ∃ i y, ιmap i y = x
  eq {i} (x y : R i) (e : ιmap i x = ιmap i y) :
    ∃ j, ∃ a : i ≤ j, map a x = map a y

variable {A B C : CommAlgCat.{0} k}

lemma split_bc {ω : A ⟶ C} {P : BComplex A} {R : BComplex C}
    {h : Map (ring ω) P R} (t : IsBC h.m)
    (φ : A ⟶ B) (ψ : B ⟶ C) (e : φ ≫ ψ = ω) :
    ∃ (Q : BComplex B) (f : Map (ring φ) P Q) (g : Map (ring ψ) Q R),
      IsBC f.m ∧ IsBC g.m ∧ (∀ x, g.m (f.m x) = h.m x) ∧
        hit φ f ≫ₐ hit ψ g = hit ω h := by
  subst ω
  obtain ⟨Q, f, hf⟩ := exists_bc P (ring φ)
  obtain ⟨g, e⟩ := bc_lift hf (ring ψ) h
  subst h
  let : RingHomCompTriple (ring φ) (ring ψ) (ring (φ ≫ ψ)) := ⟨rfl⟩
  exact ⟨Q, f, g, hf, hf.of_comp t, fun _ => rfl, hit_comp ..⟩

namespace Canal
variable {c : Canal k ι} {i : ι} {P : BComplex A} {Q : BComplex (c.R i)}
  {Y : BComplex c.top} {u : Map (ring (c.ιmap i)) Q Y}

lemma ev_lift (c : Canal k ι) (x : c.top) : ∀ᶠ j in atTop, ∃ y, c.ιmap j y = x := by
  obtain ⟨i, y, rfl⟩ := c.lift x
  filter_upwards [eventually_ge_atTop i] with j a
  exact ⟨c.map a y, ConcreteCategory.congr_hom (c.comm a) y⟩

lemma ev_eq (c : Canal k ι) {x y : c.R i} (e : c.ιmap i x = c.ιmap i y) :
    ∀ᶠ j in atTop, ∀ a : i ≤ j, c.map a x = c.map a y := by
  obtain ⟨j, a, w⟩ := c.eq _ _ e
  filter_upwards [eventually_ge_atTop j] with l b _
  rw [← c.trans a b]
  change c.map b (c.map a x) = c.map b (c.map a y)
  rw [w]

lemma reflect (t : IsBC u.m) (hq : Q.IsPerf)
    {x y : Q.M} (e : u.m x = u.m y) :
    ∀ᶠ j in atTop, ∀ (a : i ≤ j) (Z : BComplex (c.R j))
      (v : Map (ring (c.map a)) Q Z), v.m x = v.m y := by
  obtain ⟨n, w, d, b⟩ := hq.exists_dual_basis
  have hd (l : Fin n) : c.ιmap i (d l x) = c.ιmap i (d l y) := by
    let p : Q.M →ₛₗ[ring (c.ιmap i)] c.top :=
      ((ring (c.ιmap i)).toSemilinearMap).comp (d l)
    exact (t.lift_apply p x).symm.trans (by rw [e, t.lift_apply]; rfl)
  filter_upwards [eventually_all.mpr (fun l => c.ev_eq (hd l))] with j k a _ v
  rw [← b x, ← b y, map_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smulₛₗ, map_smulₛₗ]
    exact congrArg (· • _) (k l a)

variable {φ : A ⟶ c.R i}

lemma reflect_map (t : IsBC u.m) (hp : P.IsPerf) (hq : Q.IsPerf)
    (x y : P.M →ₛₗ[ring φ] Q.M) (e : ∀ m, u.m (x m) = u.m (y m)) :
    ∀ᶠ j in atTop, ∀ (a : i ≤ j) (Z : BComplex (c.R j))
      (v : Map (ring (c.map a)) Q Z) (m), v.m (x m) = v.m (y m) := by
  obtain ⟨n, w, d, b⟩ := hp.exists_dual_basis
  filter_upwards [eventually_all.mpr (fun l => reflect t hq (e (w l)))] with j k a Z v m
  rw [← b m]
  simp_rw [map_sum, map_smulₛₗ, fun l => k l a Z v]

lemma reflect_proj (t : IsBC u.m) (hp : P.IsPerf) (hq : Q.IsPerf)
    (x : P.M →ₛₗ[ring φ] Q.M) (l : ℤ)
    (e : ∀ n m, Y.p n (u.m (x m)) = u.m (x (P.p (n + l) m))) :
    ∀ᶠ j in atTop, ∀ (a : i ≤ j) (Z : BComplex (c.R j))
      (v : Map (ring (c.map a)) Q Z) (n : ℤ) (m),
        Z.p n (v.m (x m)) = v.m (x (P.p (n + l) m)) := by
  obtain ⟨p, r, f⟩ := P.bound
  obtain ⟨q, s, g⟩ := Q.bound
  let S := Set.Icc (min (p - l) q) (max (r - l) s)
  filter_upwards [eventually_all.mpr fun n : S =>
    reflect_map t hp hq ((Q.p n).comp x) (x.comp (P.p (n + l)))
      (fun m => (u.p_m n _).symm.trans (e n m))] with j k a Z v n m
  rw [v.p_m]
  by_cases h : n ∈ S
  · exact k ⟨n, h⟩ a Z v m
  · change ¬(_ ≤ n ∧ n ≤ _) at h
    rw [f _ (by omega), g _ (by omega), map_zero x]

lemma ev_element (t : IsBC u.m) (y : Y.M) :
    ∀ᶠ j in atTop, ∀ (a : i ≤ j) (Z : BComplex (c.R j))
      (v : Map (ring (c.map a)) Q Z) (w : Map (ring (c.ιmap j)) Z Y),
        (∀ x, w.m (v.m x) = u.m x) → ∃ z, w.m z = y := by
  induction y using t.inductionOn with
  | mem m => exact Eventually.of_forall fun _ _ _ v _ e => ⟨v.m m, e m⟩
  | add x y hx hy =>
    filter_upwards [hx, hy] with j f g a Z v w e
    obtain ⟨r, rfl⟩ := f a Z v w e
    obtain ⟨s, rfl⟩ := g a Z v w e
    exact ⟨r+s, map_add _ _ _⟩
  | smul r x hx =>
    filter_upwards [c.ev_lift r, hx] with j f g a Z v w e
    obtain ⟨r, rfl⟩ := f
    obtain ⟨z, rfl⟩ := g a Z v w e
    exact ⟨r • z, w.m.map_smulₛₗ _ _⟩

variable [IsDirectedOrder ι]

set_option backward.isDefEq.respectTransparency.types false in
lemma lift_linear (t : IsBC u.m) (hp : P.IsPerf)
    (f : P.M →ₛₗ[ring (φ ≫ c.ιmap i)] Y.M) :
    ∃ (j : ι) (a : i ≤ j) (Z : BComplex (c.R j)) (v : Map (ring (c.map a)) Q Z)
      (w : Map (ring (c.ιmap j)) Z Y) (g : P.M →ₛₗ[ring (φ ≫ c.map a)] Z.M),
      IsBC v.m ∧ IsBC w.m ∧ (∀ m, w.m (v.m m) = u.m m) ∧
        hit _ v ≫ₐ hit _ w = hit _ u ∧ ∀ x, w.m (g x) = f x := by
  obtain ⟨n, p, d, b⟩ := hp.exists_dual_basis
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, a, h⟩ := ((eventually_ge_atTop i).and
    (eventually_all.mpr fun l => ev_element t (f (p l)))).exists
  obtain ⟨Z, v, w, hv, hw, e, r⟩ := split_bc t _ _ (c.comm a)
  choose z hz using fun l => h l a Z v w e
  refine ⟨j, a, Z, v, w, {
    toFun := fun x => ∑ l, ring (φ ≫ c.map a) (d l x) • z l
    map_add' := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by simp [smul_eq_mul, mul_smul, Finset.smul_sum] },
    hv, hw, e, r, fun x => ?_⟩
  change w.m (∑ l, _ • z l) = _
  simp_rw [map_sum, map_smulₛₗ, hz]
  refine Eq.trans ?_ (congrArg f (b x))
  simp_rw [map_sum, map_smulₛₗ]
  exact Finset.sum_congr rfl fun l _ => congrArg (· • f (p l))
    (ConcreteCategory.congr_hom (c.comm a) (φ (d l x)))

end Canal

lemma hit_ext' {P : BComplex A} {Q : BComplex B} {φ ψ : A ⟶ B}
    (e : φ = ψ) {f : Map (ring φ) P Q} {g : Map (ring ψ) P Q}
    (h : ∀ x, f.m x = g.m x) : hit φ f = hit ψ g := by
  subst ψ
  exact congrArg (hit φ) (Map.ext (LinearMap.ext h))

lemma bc_cart {P : BComplex A} {Q : BComplex B} {φ : A ⟶ B}
    {f : Map (ring φ) P Q} (h : IsBC f.m) : Cart (hit φ f) :=
  (hit_cart ..).mpr (isCart_of_isBC h)

namespace Canal
variable [IsDirectedOrder ι]
  {c : Canal k ι} {i : ι} {P : BComplex A} {Q : BComplex (c.R i)}
  {Y : BComplex c.top} {u : Map (ring (c.ιmap i)) Q Y} {φ : A ⟶ c.R i}

lemma chain (t : IsBC u.m) (hp : P.IsPerf) (hq : Q.IsPerf)
    (f : Map (ring (φ ≫ c.ιmap i)) P Y) :
    ∃ (l : ι) (a : i ≤ l) (Z : BComplex (c.R l))
      (v : ArrK Q Z) (w : ArrK Z Y) (x : ArrK P Z),
      Cart v ∧ ⌊v⌋ₐ = c.map a ∧ ⌊w⌋ₐ = c.ιmap l ∧ ⌊x⌋ₐ = φ ≫ c.map a ∧
      v ≫ₐ w = hit _ u ∧ x ≫ₐ w = hit _ f := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, a, Z, v, w, g, hv, hw, -, r, hg⟩ := lift_linear t hp f.m
  have hz := hq.baseChange hv
  obtain ⟨l, b, p, d⟩ := ((eventually_ge_atTop j).and (Eventually.and
    (reflect_proj hw hp hz g 0 fun n m => by rw [hg, hg, f.p_m, add_zero])
    (reflect_map hw hp hz (Z.d.comp g) (g.comp P.d) fun m => by
      change w.m (Z.d _) = w.m (g _)
      rw [← w.d_m, hg, hg, f.d_m]))).exists
  obtain ⟨U, m, n, hm, -, em, h⟩ := split_bc hw _ _ (c.comm b)
  let ψ := φ ≫ c.map a
  let : RingHomCompTriple (ring ψ) (ring (c.map b)) (ring (ψ ≫ c.map b)) := ⟨rfl⟩
  let x : Map (ring (ψ ≫ c.map b)) P U := ⟨m.m.comp g,
    fun k z => by have e := p b _ m k z; rw [add_zero] at e; exact e,
    fun z => (m.d_m _).trans (d b _ m z)⟩
  have ec : ψ ≫ c.map b = φ ≫ c.map (a.trans b) := by
    rw [← c.trans a b, ← Category.assoc]
  refine ⟨l, a.trans b, U, hit _ v ≫ₐ hit _ m, hit _ n, hit _ x,
    (bc_cart hv).comp (bc_cart hm), c.trans a b, rfl, ec,
    by erw [Fluid.assoc, h, r], ?_⟩
  rw [hit_comp]
  exact hit_ext' (by rw [ec, Category.assoc, c.comm]) (fun z => (em (g z)).trans (hg z))

set_option backward.isDefEq.respectTransparency.types false in
lemma homotopy (t : IsBC u.m) (hp : P.IsPerf) (hq : Q.IsPerf)
    (f g : Map (ring φ) P Q) (e : u.comp f ≈ₕ u.comp g) :
    ∃ (l : ι) (a : i ≤ l) (Z : BComplex (c.R l)) (v : ArrK Q Z),
      Cart v ∧ ⌊v⌋ₐ = c.map a ∧ hit φ f ≫ₐ v = hit φ g ≫ₐ v := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨r, pr, dr⟩ := e
  obtain ⟨j, a, Z, v, w, s, hv, hw, ew, -, hs⟩ := lift_linear (φ := φ) t hp r
  have hz := hq.baseChange hv
  let ψ := φ ≫ c.map a
  let h : P.M →ₛₗ[ring ψ] Z.M := (v.comp f).m - (v.comp g).m
  obtain ⟨l, b, p, d⟩ := ((eventually_ge_atTop j).and (Eventually.and
    (reflect_proj hw hp hz s 1 fun n m => by rw [hs, hs]; exact pr n m)
    (reflect_map hw hp hz h (Z.d.comp s + s.comp P.d) fun m => by
      change w.m (v.m _ - v.m _) = w.m (Z.d (s m) + s _)
      rw [map_sub, ew, ew, map_add, ← w.d_m, hs, hs]
      exact dr m))).exists
  obtain ⟨U, m, hm⟩ := exists_bc Z (ring (c.map b))
  refine ⟨l, a.trans b, U, hit _ v ≫ₐ hit _ m, (bc_cart hv).comp (bc_cart hm),
    c.trans a b, ?_⟩
  let : RingHomCompTriple (ring ψ) (ring (c.map b)) (ring (ψ ≫ c.map b)) := ⟨rfl⟩
  rw [← Fluid.assoc, ← Fluid.assoc, hit_comp, hit_comp, hit_comp, hit_comp, hit_eq]
  refine ⟨show P.M →ₛₗ[ring (ψ ≫ c.map b)] U.M from m.m.comp s, p b _ m, fun z => ?_⟩
  have w := d b _ m z
  change m.m (v.m _ - v.m _) = m.m (Z.d _ + _) at w
  rw [map_sub, map_add, ← m.d_m] at w
  exact w

variable {w : ArrK Q Y}

/-- Equality over the limit reflects, eventually after scalar change. -/
lemma detect (hp : P.IsPerf) (hq : Q.IsPerf)
    (bw : ⌊w⌋ₐ = c.ιmap i) (cw : Cart w) {x y : ArrK P Q}
    (h : ⌊x⌋ₐ = ⌊y⌋ₐ) (e : x ≫ₐ w = y ≫ₐ w) :
    ∀ᶠ j in atTop, ∀ (a : i ≤ j) {Z : BComplex (c.R j)} (z : ArrK Q Z),
      ⌊z⌋ₐ = c.map a → x ≫ₐ z = y ≫ₐ z := by
  obtain ⟨U, u, t⟩ := exists_bc Q (ring (c.ιmap i))
  obtain ⟨r, -, hr⟩ := cw.lift (𝟙 _) (hit _ u) (by rw [bw]; rfl)
  obtain ⟨φ, f, rfl⟩ := hit_repr x
  obtain ⟨g, rfl⟩ := exists_hit y (φ := φ) h.symm
  have d : u.comp f ≈ₕ u.comp g := by
    refine (hit_eq (φ ≫ c.ιmap i)).mp ?_
    erw [ ← hit_comp, ← hit_comp, ← hr,
      ← Fluid.assoc, ← Fluid.assoc, e]
  obtain ⟨l, a, Z, v, cv, bv, ev⟩ := homotopy t hp hq f g d
  filter_upwards [eventually_ge_atTop l] with j b _ Z' z bz
  obtain ⟨s, -, rfl⟩ := cv.lift (c.map b) z (by rw [bv, bz, c.trans])
  erw [← Fluid.assoc, ← Fluid.assoc, ev]

set_option backward.isDefEq.respectTransparency.types false in
/-- Lift an arrow, eventually along any compatible pair. -/
lemma lift_map (hp : P.IsPerf) (hq : Q.IsPerf)
    (bw : ⌊w⌋ₐ = c.ιmap i) (cw : Cart w)
    {x : ArrK P Y} (bx : ⌊x⌋ₐ = φ ≫ c.ιmap i) :
    ∀ᶠ j in atTop, ∀ (a : i ≤ j) {Z : BComplex (c.R j)} (z : ArrK Q Z) (y : ArrK Z Y),
      ⌊z⌋ₐ = c.map a → ⌊y⌋ₐ = c.ιmap j → z ≫ₐ y = w →
      ∃ m, ⌊m⌋ₐ = φ ≫ c.map a ∧ m ≫ₐ y = x := by
  obtain ⟨U, u, t⟩ := exists_bc Q (ring (c.ιmap i))
  obtain ⟨r, br, hr⟩ := cw.lift (𝟙 _) (hit _ u) (by rw [bw]; rfl)
  obtain ⟨s, bs, rs, -⟩ := (cw.of_comp (by rw [hr]; exact bc_cart t)).inverse br
  obtain ⟨f, hf⟩ := exists_hit (x ≫ₐ r) (φ := φ ≫ c.ιmap i) (by simp [bx, br])
  obtain ⟨l, a, V, v, n, g, cv, bv, bn, bg, hv, hg⟩ := chain t hp hq f
  filter_upwards [eventually_ge_atTop l] with j b _ Z z y bz by' hz
  obtain ⟨m, bm, hm⟩ := cv.lift (c.map b) z (by rw [bv, bz, c.trans])
  have d : m ≫ₐ y = n ≫ₐ s := by
    apply cv.ext (by simp [bm, by', c.comm, bn, bs])
    rw [← Fluid.assoc, hm, hz, ← Fluid.assoc, hv, ← hr, Fluid.assoc, rs, Fluid.comp_id]
  exact ⟨g ≫ₐ m, by simp [bg, bm, c.trans], by
    rw [Fluid.assoc, d, ← Fluid.assoc, hg, ← hf, Fluid.assoc, rs, Fluid.comp_id]⟩

end Canal
end Net.K
end OAI.NumberTheory.Langlands.AG
