import OAI.Geometry.Manifold.PlanarMulticurve.AnnularCoordinates
import OAI.Geometry.Manifold.PlanarMulticurve.EndParity

/-!
Nesting and the enclosed punctures determine the labels and parity of parallel circles.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

variable {n : ℕ} {c d : Set ℂ} {k : CurveClass}
namespace EssentialCurve

lemma enclosedPunctures_closedRegion (p : EssentialCurve n c) :
    enclosedPunctures n (isotopyClass n c) = punctures n ∩ closedRegion c := by
  rw [enclosedPunctures_isotopyClass]; ext x
  exact ⟨fun h => ⟨h.1, h.2.1⟩,
    fun h => ⟨h.1, h.2, fun m => p.sub m h.1⟩⟩

lemma enclosedPunctures_mono (p : EssentialCurve n c) (q : EssentialCurve n d)
    (l : c ⊆ innerRegion d) :
    enclosedPunctures n (isotopyClass n c) ⊆ enclosedPunctures n (isotopyClass n d) := by
  rw [p.enclosedPunctures_closedRegion, enclosedPunctures_isotopyClass]
  exact inter_subset_inter_right _ (p.smoothJordanCurve.closedRegion_le_innerRegion
      q.smoothJordanCurve l)

lemma infiniteAnnulus (p : EssentialCurve n c) (q : EssentialCurve n d) (sep : Disjoint c d)
    (l : enclosedPunctures n (isotopyClass n c) ⊆ enclosedPunctures n (isotopyClass n d)) :
    c ⊆ innerRegion d ∨ d ⊆ innerRegion c := by
  rcases p.smoothJordanCurve.disjoint_cases q.smoothJordanCurve sep with m|m|m
  · exact .inl (p.smoothJordanCurve.subset_closedRegion.trans m)
  · exact .inr (q.smoothJordanCurve.subset_closedRegion.trans m)
  obtain ⟨x, u⟩ := p.essentialClass.enclosedPunctures_nonempty
  have v := l u
  rw [p.enclosedPunctures_closedRegion] at u
  rw [q.enclosedPunctures_closedRegion] at v
  exact (disjoint_left.mp m u.2 v.2).elim

lemma annulus_sub (q : EssentialCurve n d)
    (e : enclosedPunctures n (isotopyClass n d) ⊆ enclosedPunctures n (isotopyClass n c)) :
    closedRegion d \ innerRegion c ⊆ puncturedPlane n := by
  rw [q.enclosedPunctures_closedRegion, enclosedPunctures_isotopyClass] at e
  exact fun _ h m => h.2 (e ⟨m, h.1⟩).2

lemma parallel (p : EssentialCurve n c) (q : EssentialCurve n d)
    (l : c ⊆ innerRegion d)
    (e : enclosedPunctures n (isotopyClass n d) ⊆ enclosedPunctures n (isotopyClass n c)) :
    isotopyClass n c = isotopyClass n d :=
  isotopyClass_eq.mpr (parallel_isotopicWithin p.smoothJordanCurve q.smoothJordanCurve l
      (open_puncturedPlane n) (q.annulus_sub e))

lemma same (p : EssentialCurve n c) (q : EssentialCurve n d) (sep : Disjoint c d)
    (e : enclosedPunctures n (isotopyClass n c) = enclosedPunctures n (isotopyClass n d)) :
    isotopyClass n c = isotopyClass n d :=
  (p.infiniteAnnulus q sep e.le).elim (fun l => p.parallel q l e.ge)
    (fun l => (q.parallel p l e.le).symm)

lemma point_iff (p : EssentialCurve n c) (q : EssentialCurve n d) (sep : Disjoint c d)
    (ne : isotopyClass n c ≠ isotopyClass n d) {x : ℂ} (hx : x ∈ c) :
    x ∈ innerRegion d ↔ enclosedPunctures n (isotopyClass n c) ⊆ enclosedPunctures n
      (isotopyClass n d) := by
  refine ⟨fun m => p.enclosedPunctures_mono q (q.smoothJordanCurve.in_innerRegion
        p.smoothJordanCurve.connected.isPreconnected
    (disjoint_left.mp sep) ⟨x, hx, m⟩), fun e => ?_⟩
  rcases p.infiniteAnnulus q sep e with m|m
  · exact m hx
  exact (ne (q.parallel p m e).symm).elim

variable {U : Set ℂ}
open Metric

lemma to_small (p : EssentialCurve n c) {x : ℂ}
    (e : enclosedPunctures n (isotopyClass n c) = {x}) (o : IsOpen U)
    (s : closedRegion c ∩ puncturedPlane n ⊆ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsotopicWithin ComplexPlane U c (sphere x r : Set ℂ) := by
  have m := e.symm.subset (mem_singleton x)
  rw [enclosedPunctures_isotopyClass] at m
  obtain ⟨d, k, l⟩ := Metric.isOpen_iff.mp p.smoothJordanCurve.open_innerRegion _ m.2
  filter_upwards [Ioo_mem_nhdsGT k] with r hr
  refine (parallel_isotopicWithin (sphere_smoothJordanCurve x hr.1) p.smoothJordanCurve
    (fun _ h => l ((mem_sphere.mp h).trans_lt hr.2)) o ?_).symm
  have t : closedRegion c \ innerRegion (sphere x r) ⊆ puncturedPlane n := by
    apply p.annulus_sub
    rw [e, enclosedPunctures_isotopyClass, sphere_innerRegion x hr.1]
    exact singleton_subset_iff.mpr ⟨m.1, mem_ball_self hr.1⟩
  exact fun _ h => s ⟨h.1, t h⟩

lemma to_large (p : EssentialCurve n c)
    (e : enclosedPunctures n (isotopyClass n c) = punctures n) (o : IsOpen U)
    (s : puncturedPlane n \ innerRegion c ⊆ U) :
    ∀ᶠ r in (atTop : Filter ℝ), IsotopicWithin ComplexPlane U c (sphere 0 r : Set ℂ) := by
  obtain ⟨d, l⟩ := p.smoothJordanCurve.compact.isBounded.subset_ball 0
  rw [enclosedPunctures_isotopyClass] at e
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop d] with r pos hr
  exact parallel_isotopicWithin p.smoothJordanCurve (sphere_smoothJordanCurve 0 pos)
    (by rw [sphere_innerRegion 0 pos]; exact l.trans (ball_subset_ball hr))
    o (fun _ h => s ⟨fun m => h.2 (e.symm.subset m).2, h.2⟩)

end EssentialCurve

namespace Classification

lemma perimeter (b : OneToThree n) (t : EssentialClass n k) (i : Option (Fin n))
    (e : enclosedPunctures n k = enclosedPunctures n (boundaryClass i)) :
    k = boundaryClass i := by
  obtain ⟨c, p, rfl⟩ := t
  obtain ⟨d, q, r⟩ := peripheral_essentialClass b i
  suffices D :
      IsotopicWithin ComplexPlane (puncturedPlane n) c d from (isotopyClass_eq.mpr D).trans r
  cases i with
  | none =>
    obtain ⟨x, h, g⟩ := ((p.to_large (e.trans (enclosedPunctures_none b.2))
      (open_puncturedPlane n) sdiff_subset).and
      (q.to_large (by rw [r,enclosedPunctures_none b.2]) (open_puncturedPlane n) sdiff_subset)).exists
    exact h.trans g.symm
  | some i =>
    obtain ⟨x, h, g⟩ := ((p.to_small (e.trans (enclosedPunctures_some b.2 i))
      (open_puncturedPlane n) inter_subset_right).and
      (q.to_small (x:=i.val) (by rw [r,enclosedPunctures_some b.2]) (open_puncturedPlane n) inter_subset_right)).exists
    exact h.trans g.symm

lemma two (b : OneToThree n) (h : NonperipheralClass n k) :
    n = 3 ∧ (enclosedPunctures n k).ncard = 2 :=
  two_of_nonperipheralClass b h (perimeter b h.essentialClass)

lemma class_eq_of_disjoint (b : OneToThree n) (p : EssentialCurve n c) (q : EssentialCurve n d)
    (sep : Disjoint c d)
    (h : NonperipheralClass n (isotopyClass n c)) (g : NonperipheralClass n (isotopyClass n d)) :
    isotopyClass n c = isotopyClass n d := by
  obtain ⟨r, s⟩ := two b h
  have t := (two b g).2
  apply p.same q sep
  rcases p.smoothJordanCurve.disjoint_cases q.smoothJordanCurve sep with m|m|m
  · exact eq_of_subset_of_ncard_le (p.enclosedPunctures_mono q
        (p.smoothJordanCurve.subset_closedRegion.trans m))
      (t.trans s.symm).le (enclosedPunctures_finite ..)
  · exact (eq_of_subset_of_ncard_le (q.enclosedPunctures_mono p
          (q.smoothJordanCurve.subset_closedRegion.trans m))
      (s.trans t.symm).le (enclosedPunctures_finite ..)).symm
  have l :
      Disjoint (enclosedPunctures n (isotopyClass n c)) (enclosedPunctures n
          (isotopyClass n d)) := by
    rw [p.enclosedPunctures_closedRegion, q.enclosedPunctures_closedRegion]
    exact m.mono inter_subset_right inter_subset_right
  have z := ncard_le_ncard (union_subset
    (enclosedPunctures_sub n (isotopyClass n c)) (enclosedPunctures_sub n (isotopyClass n d))) (finite_punctures n)
  rw [hole_ncard, ncard_union_eq l (enclosedPunctures_finite ..) (enclosedPunctures_finite ..), s,
      t, r] at z
  contradiction

lemma label_ok (b : OneToThree n) {γ} (a : Multicurve n γ) :
    CompatibleClasses n (label n γ) := by
  refine ⟨fun _ h => a.label_essentialClass h, ?_⟩
  intro k l m r
  obtain ⟨c, h, p, rfl⟩ := a.label_support.mp m
  obtain ⟨d, g, q, rfl⟩ := a.label_support.mp r
  by_cases e : c = d
  · rw [e]; exact fun _ _ => rfl
  exact class_eq_of_disjoint b p q (component_sep h g e)

section
open Classical

private lemma sum_insideParity {γ : Set ℂ} (p : Multicurve n γ) {x : ℂ}
    (V : ClassMultiplicity →+ ZMod 2) {L : Set (Set ℂ)} (sub : L ⊆ components γ)
    (w : ∀ c ∈ components γ,
      (if x ∈ innerRegion c then (1 : ZMod 2) else 0) =
        V (curveLabel n c) + (if c ∈ L then 1 else 0)) :
    insideParity γ x = V (label n γ) + L.ncard := by
  have e : (L.ncard : ZMod 2) =
      ∑ c ∈ p.finite_components.toFinset, if c ∈ L then 1 else 0 := by
    rw [← Finset.sum_filter]
    have h :
        (p.finite_components.toFinset.filter (· ∈ L)) =
          (p.finite_components.subset sub).toFinset := by
      ext c; simp only [Finset.mem_filter, Finite.mem_toFinset]
      exact and_iff_right_of_imp fun h => sub h
    rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, ← ncard_eq_toFinset_card _
        (p.finite_components.subset sub)]
  rw [insideParity, label, finsum_mem_eq_finite_toFinset_sum _ p.finite_components,
    finsum_mem_eq_finite_toFinset_sum _ p.finite_components, e, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c m => w c (p.finite_components.mem_toFinset.mp m)

variable {ι : Type} (C : DisjointAnnuli n ι)

private lemma side {i j : ι} (ne : i ≠ j) (θ : Circle) (t r : ℝ) :
    C i (θ, t) ∈ innerRegion ((C j).levelCircle r) ↔ enclosedPunctures n (C i).curveClass ⊆
      enclosedPunctures n (C j).curveClass := by
  rw [← (C i).isotopyClass_levelCircle t, ← (C j).isotopyClass_levelCircle r]
  exact ((C i).essentialCurve_iff.mpr (C.essentialClass i)).point_iff
    ((C j).essentialCurve_iff.mpr (C.essentialClass j))
    ((C.sep ne).mono ((C i).levelCircle_sub t) ((C j).levelCircle_sub r))
    (by rw [AnnularChart.isotopyClass_levelCircle, AnnularChart.isotopyClass_levelCircle]; exact C.inj.ne ne)
    ⟨θ, rfl⟩

private lemma via [Finite ι] {D : ι → Set ℝ} (d : ∀ i, (D i).Finite)
    (i : ι) (θ : Circle) {t : ℝ} (tD : t ∉ D i)
    (V : ClassMultiplicity →+ ZMod 2)
    (own : V (Finsupp.single (C i).curveClass 1) = if (C i).PointsOutward then 1 else 0)
    (elsewhere : ∀ j, i ≠ j → V (Finsupp.single (C j).curveClass 1) =
      if enclosedPunctures n (C i).curveClass ⊆ enclosedPunctures n (C j).curveClass then 1 else 0) :
    insideParity (C.union D) (C i (θ, t)) =
      V (C.classMultiplicity (fun j => (D j).ncard)) + (D i ∩ Iio t).ncard := by
  let L := (C i).levelCircle '' (D i ∩ Iio t)
  have sub : L ⊆ components (C.union D) := by
    rintro _ ⟨r, h, rfl⟩; exact (C.components_union d).mpr ⟨i, r, h.1, rfl⟩
  have inj : Injective (C i).levelCircle :=
    fun _ _ e => ((C i).levelCircle_iff (θ := 1)).mp (e.subset ⟨1, rfl⟩)
  rw [← C.label_union d, ← show L.ncard = _ from inj.injOn.ncard_image]
  apply sum_insideParity (C.essentialMulticurve d).toMulticurve V sub
  intro c m
  rw [curveLabel, ite_eq_left ((C.essentialMulticurve d).essentialCurve m)]
  obtain ⟨j, r, h, rfl⟩ := (C.components_union d).mp m
  rw [AnnularChart.isotopyClass_levelCircle]
  by_cases e : i = j
  · subst j
    have u : (C i).levelCircle r ∈ L ↔ r < t :=
      (inj.mem_set_image).trans (and_iff_right h)
    have ne : t ≠ r := fun e => tD (e.symm ▸ h)
    rw [AnnularChart.innerRegion_iff, u, own]
    rcases lt_or_gt_of_ne ne with m|m <;> by_cases o : (C i).PointsOutward <;>
      simp only [m, m.not_gt, o] <;> decide
  have m : (C j).levelCircle r ∉ L := by
    rintro ⟨s, -, k⟩
    apply C.inj.ne e
    rw [← (C i).isotopyClass_levelCircle s, k, AnnularChart.isotopyClass_levelCircle]
  rw [ite_eq_right m, add_zero, side C e, elsewhere j e]

private lemma larger (b : OneToThree n) {i j : ι}
    (h : NonperipheralClass n (C i).curveClass) (ne : i ≠ j) :
    enclosedPunctures n (C i).curveClass ⊆ enclosedPunctures n (C j).curveClass ↔
    (C j).curveClass = boundaryClass (none : Option (Fin n)) := by
  constructor
  · intro l
    obtain ⟨r, s⟩ := two b h
    have lt : 2 < (enclosedPunctures n (C j).curveClass).ncard := by
      by_contra! k
      have e := eq_of_subset_of_ncard_le l (k.trans s.ge) (enclosedPunctures_finite ..)
      apply C.inj.ne ne
      exact ((C i).essentialCurve_iff.mpr (C.essentialClass i)).same
        ((C j).essentialCurve_iff.mpr (C.essentialClass j))
        ((C.sep ne).mono ((C i).levelCircle_sub 0) ((C j).levelCircle_sub 0)) e
    apply perimeter b (C.essentialClass j) none
    rw [enclosedPunctures_none b.2]
    exact eq_of_subset_of_ncard_le (enclosedPunctures_sub ..)
      (by rw [hole_ncard]; omega) (finite_punctures n)
  · intro e; rw [e, enclosedPunctures_none b.2]; exact enclosedPunctures_sub ..

end

lemma parityFormula (b : OneToThree n) {ι : Type} [Finite ι] (C : DisjointAnnuli n ι)
    (D : ι → Set ℝ) (d : ∀ i, (D i).Finite) :
    let a := C.classMultiplicity (fun i => (D i).ncard)
    EvenAtPunctures n a → ∀ i θ t, t ∉ D i →
    insideParity (C.union D) (C i (θ, t)) =
      initialClassParity n a (C i).curveClass + (D i ∩ Iio t).ncard := by
  classical
  intro a hush i θ t ht
  let k := boundaryClass (none : Option (Fin n))
  rw [initialClassParity]
  split
  · rename_i h
    have ne : (C i).curveClass ≠ k := h.notPeripheral none
    let V : ClassMultiplicity →+ ZMod 2 :=
      { toFun := fun a => a (C i).curveClass + a k
        map_zero' := by simp
        map_add' := by intros; simp only [Finsupp.add_apply,Nat.cast_add]; abel }
    apply via C d i θ ht V
    · rw [ite_eq_left ((C.preferred i).mpr ne)]
      dsimp only [V, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne.symm]
      simp
    · intro j e
      rw [larger C b h e]
      dsimp only [V, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finsupp.single_eq_of_ne (C.inj.ne e), Finsupp.single_apply]
      change _ = if (C j).curveClass = k then 1 else 0
      split <;> simp
  rename_i g
  by_cases e : (C i).curveClass = k
  · have l : enclosedPunctures n (C i).curveClass = punctures n :=
      e ▸ enclosedPunctures_none b.2
    apply via C d i θ ht 0
    · rw [ite_eq_right (show ¬ (C i).PointsOutward from fun h => (C.preferred i).mp h e)]
      rfl
    · intro j ne
      rw [l, ite_eq_right]
      · rfl
      intro m
      apply C.inj.ne ne
      exact e.trans (perimeter b (C.essentialClass j) none (by
        rw [enclosedPunctures_none b.2]; exact Subset.antisymm (enclosedPunctures_sub ..) m)).symm
  obtain ⟨j, r⟩ := (C.essentialClass i).cases.resolve_right g
  cases j with
  | none => exact (e r).elim
  | some j =>
    let x : ℂ := j.val
    have l : enclosedPunctures n (C i).curveClass = {x} :=
      r ▸ enclosedPunctures_some b.2 j
    let V : ClassMultiplicity →+ ZMod 2 :=
      { toFun := fun a => classParity n a x
        map_zero' := classParity_zero ..
        map_add' := fun _ _ => classParity_add .. }
    rw [← show V a = 0 from hush x (cast_hole j)]
    apply via C d i θ ht V
    · change classParity n _ x = _
      rw [ite_eq_left ((C.preferred i).mpr e), classParity_single, l, ite_eq_left (mem_singleton x)]
      simp
    · intro w _
      change classParity n _ x = _
      rw [classParity_single, l, singleton_subset_iff]
      simp

end Classification

end

end OAI.Geometry.Manifold.PlanarMulticurve

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

namespace Classification

variable {n : ℕ} {a : ClassMultiplicity} {k : CurveClass} {o : Bool}
  {c d γ η : Set ℂ}

inductive Anchor (n : ℕ) (k : CurveClass) (a : ClassMultiplicity) : Bool → Prop
  | inner (x : ℂ) (e : enclosedPunctures n k = {x}) : Anchor n k a false
  | outer (e : enclosedPunctures n k = punctures n) : Anchor n k a true
  | only (u : ∀ l ∈ a.support, l = k) : Anchor n k a false

lemma Anchor.mono (A : Anchor n k a o) {a' : ClassMultiplicity} (s : a' ≤ a) :
    Anchor n k a' o := by
  cases A with
  | inner x e => exact .inner x e
  | outer e => exact .outer e
  | only u => exact .only (fun l m => u l (Finsupp.support_mono s m))

lemma exists_anchor (b : OneToThree n) (g : CompatibleClasses n a) (ne : a.support.Nonempty) :
    ∃ k ∈ a.support, ∃ o, Anchor n k a o := by
  by_cases h : ∃ i : Option (Fin n), boundaryClass i ∈ a.support
  · obtain ⟨i, m⟩ := h
    refine ⟨_, m, ?_⟩
    cases i with
    | none => exact ⟨_,.outer (enclosedPunctures_none b.2)⟩
    | some i => exact ⟨_,.inner _ (enclosedPunctures_some b.2 i)⟩
  have t k (m : k ∈ a.support) : NonperipheralClass n k :=
    ⟨g.essentialClass m, fun i e => h ⟨i, e ▸ m⟩⟩
  obtain ⟨k, m⟩ := ne
  exact ⟨_, m, _, .only (fun l r => g.uniq r m (t _ r) (t _ m))⟩

def LiesOnSide (c γ : Set ℂ) : Bool → Prop
  | false => γ ⊆ outerRegion c
  | true => γ ⊆ innerRegion c

lemma LiesOnSide.go (h : LiesOnSide c γ o) (f : Topology.Schoenflies.PlaneDiffeomorph) :
    LiesOnSide (f '' c) (f '' γ) o := by
  cases o
  · rw [LiesOnSide, ← diffeo_outerRegion]; exact image_mono h
  · rw [LiesOnSide, ← diffeo_innerRegion]; exact image_mono h

lemma not_reverse (p : SmoothJordanCurve c) (q : SmoothJordanCurve d) (l : c ⊆ innerRegion d) :
    ¬ closedRegion d ⊆ closedRegion c := by
  obtain ⟨x, h⟩ := q.connected.nonempty
  exact fun m => (p.closedRegion_le_innerRegion q l (m (q.subset_closedRegion h))).2 h

lemma Anchor.pick (A : Anchor n k (label n γ) o)
    (h : EssentialMulticurve n γ) (m : k ∈ (label n γ).support) :
    ∃ c ∈ components γ, isotopyClass n c = k ∧ LiesOnSide c (γ \ c) o := by
  let R := {c ∈ components γ | isotopyClass n c = k}
  have f : R.Finite := h.finite_components.subset fun _ => And.left
  have ne : R.Nonempty :=
    let ⟨c, g, _, e⟩ := h.label_support.mp m
    ⟨c, g, e⟩
  cases o with
  | false =>
    obtain ⟨c, ⟨hc, e⟩, low⟩ := f.exists_minimalFor closedRegion R ne
    refine ⟨c, hc, e, ?_⟩
    rintro y ⟨yγ, yc⟩ yi
    obtain ⟨d, hd, yd⟩ := component_exists yγ
    have p := h.essentialCurve hc
    have q := h.essentialCurve hd
    have sep := component_sep hd hc fun s => yc (s ▸ yd)
    have l := p.smoothJordanCurve.in_innerRegion q.smoothJordanCurve.connected.isPreconnected
      (disjoint_left.mp sep) ⟨y, yd, yi, yc⟩
    have eq : isotopyClass n d = k := by
      cases A with
      | only u => exact u _ (h.support_of hd)
      | inner x t =>
        refine Eq.trans (q.parallel p l ?_) e
        obtain ⟨z, m⟩ := q.essentialClass.enclosedPunctures_nonempty
        have g := q.enclosedPunctures_mono p l m
        rw [e, t] at g ⊢
        exact singleton_subset_iff.mpr ((mem_singleton_iff.mp g) ▸ m)
    exact not_reverse q.smoothJordanCurve p.smoothJordanCurve l (low ⟨hd, eq⟩
      ((q.smoothJordanCurve.closedRegion_le_innerRegion p.smoothJordanCurve l).trans sdiff_subset))
  | true =>
    obtain ⟨c, ⟨hc, e⟩, high⟩ := f.exists_maximalFor closedRegion R ne
    refine ⟨c, hc, e, ?_⟩
    rintro y ⟨yγ, yc⟩
    obtain ⟨d, hd, yd⟩ := component_exists yγ
    have p := h.essentialCurve hc
    have q := h.essentialCurve hd
    have sep := component_sep hd hc fun s => yc (s ▸ yd)
    have w : enclosedPunctures n (isotopyClass n d) ⊆ enclosedPunctures n (isotopyClass n c) := by
      cases A with | outer t => rw [e,t]; exact enclosedPunctures_sub ..
    rcases q.infiniteAnnulus p sep w with l|l
    · exact l yd
    have eq := (p.parallel q l w).symm.trans e
    exact (not_reverse p.smoothJordanCurve q.smoothJordanCurve l (high ⟨hd, eq⟩
      ((p.smoothJordanCurve.closedRegion_le_innerRegion q.smoothJordanCurve l).trans sdiff_subset))).elim

lemma enclosed (p : EssentialCurve n c) (q : EssentialCurve n d)
    {e} (r : EssentialCurve n e)
    (c₁ : isotopyClass n c = isotopyClass n e) (d₁ : isotopyClass n d = isotopyClass n e)
    (c₂ : e ⊆ outerRegion c) (d₂ : e ⊆ outerRegion d) :
    IsotopicWithin ComplexPlane (puncturedPlane n ∩ innerRegion e) c d := by
  have inside {x} (h : EssentialCurve n x) (x₁ : isotopyClass n x = isotopyClass n e)
      (x₂ : e ⊆ outerRegion x) : x ⊆ innerRegion e := by
    have sep : Disjoint e x :=
      disjoint_left.mpr (x₂.trans h.smoothJordanCurve.avoids)
    rcases h.infiniteAnnulus r sep.symm (by rw [x₁]) with m|m
    · exact m
    obtain ⟨z, M⟩ := r.smoothJordanCurve.connected.nonempty
    exact (x₂ M (m M).1).elim
  obtain ⟨f, w, i, s⟩ := r.smoothJordanCurve.boundedDomain.enclose
    (p.smoothJordanCurve.compact.union q.smoothJordanCurve.compact)
    (union_subset (inside p c₁ c₂) (inside q d₁ d₂))
  have D {x} (h : EssentialCurve n x) (x₁ : isotopyClass n x = isotopyClass n e)
      (l : x ⊆ innerRegion f) :
      IsotopicWithin ComplexPlane (puncturedPlane n ∩ innerRegion e) x f :=
    parallel_isotopicWithin h.smoothJordanCurve w l ((open_puncturedPlane n).inter r.smoothJordanCurve.open_innerRegion)
      (fun _ m => ⟨r.annulus_sub (c := x) (by rw [x₁]) ⟨(s m.1).1, m.2⟩, s m.1⟩)
  exact (D p c₁ (subset_union_left.trans i)).trans
    (D q d₁ (subset_union_right.trans i)).symm

lemma Anchor.slot (A : Anchor n k (label n γ) o)
    (h : EssentialMulticurve n γ)
    (p : EssentialCurve n c) (q : EssentialCurve n d)
    (ck : isotopyClass n c = k) (dk : isotopyClass n d = k)
    (x : LiesOnSide c γ o) (y : LiesOnSide d γ o) :
    IsotopicWithin ComplexPlane (puncturedPlane n \ γ) c d := by
  have w := (open_puncturedPlane n).sdiff h.closed
  cases A with
  | inner z e =>
    obtain ⟨_, l, r⟩ := ((p.to_small (ck ▸ e) w
      (fun _ m => ⟨m.2, fun a => x a m.1⟩)).and
      (q.to_small (dk ▸ e) w (fun _ m => ⟨m.2, fun a => y a m.1⟩))).exists
    exact l.trans r.symm
  | outer e =>
    obtain ⟨_, l, r⟩ := ((p.to_large (ck ▸ e) w
      (fun _ m => ⟨m.1, fun a => m.2 (x a)⟩)).and
      (q.to_large (dk ▸ e) w (fun _ m => ⟨m.1, fun a => m.2 (y a)⟩))).exists
    exact l.trans r.symm
  | only u =>
    rcases γ.eq_empty_or_nonempty with rfl|⟨z,m⟩
    · rw [sdiff_empty]
      exact isotopyClass_eq.mp (ck.trans dk.symm)
    have mk : k ∈ (label n γ).support := by
      obtain ⟨g, hg, -⟩ := component_exists m
      have t := h.support_of hg
      rwa [← u _ t]
    obtain ⟨e, g, r, dock⟩ := Anchor.pick (.only u) h mk
    apply (enclosed p q (h.essentialCurve g) (ck.trans r.symm) (dk.trans r.symm)
      ((component_sub g).trans x) ((component_sub g).trans y)).mono
    exact fun _ m => ⟨m.1, fun a => dock ⟨a, m.2.2⟩ m.2.1⟩

lemma match_essentialMulticurve (b : OneToThree n)
    (g : EssentialMulticurve n γ) (h : EssentialMulticurve n η)
    (e : label n γ = label n η) : IsotopicWithin ComplexPlane (puncturedPlane n) γ η := by
  induction γ using component_induct generalizing η with
  | _ γ ih =>
    rcases γ.eq_empty_or_nonempty with rfl|⟨x,m⟩
    · rw [h.empty_of_label_zero (e.symm.trans (label_empty n))]
      exact .refl
    obtain ⟨_, r, -⟩ := component_exists m
    obtain ⟨k, mk, o, A⟩ := exists_anchor b (label_ok b g.toMulticurve) ⟨_, g.support_of r⟩
    obtain ⟨c, hc, ck, x⟩ := A.pick g mk
    rw [e] at mk A
    obtain ⟨d, hd, dk, y⟩ := A.pick h mk
    rw [g.label_component hc, h.label_component hd, ck, dk] at e
    obtain ⟨p, w, l⟩ := ih _ (g.smaller hc) (g.erase hc) (h.erase hd)
      (add_right_cancel e)
    let f : Topology.Schoenflies.PlaneDiffeomorph := p.f 1
    have D : IsotopicWithin ComplexPlane (puncturedPlane n) c (f '' c) := ⟨p, w, rfl⟩
    have fx : LiesOnSide (f '' c) (η \ d) o := l ▸ x.go f
    have A' := A.mono ((h.erase hd).label_mono h.toMulticurve sdiff_subset)
    have R := A'.slot (h.erase hd) ((g.essentialCurve hc).isotopicWithin D) (h.essentialCurve hd)
      ((isotopyClass_eq.mpr D).symm.trans ck) dk fx y
    rw [← union_sdiff_cancel (component_sub hc), ← union_sdiff_cancel (component_sub hd)]
    refine IsotopicWithin.trans ?_ ((R.union (v := η \ d) (fun _ a m => m.2 a)).mono sdiff_subset)
    exact ⟨p, w, by rw [image_union, l]; rfl⟩

variable {U : Set ℂ}
open Metric

lemma realizeTogether_disk (o : IsOpen U) (m : (puncturedPlane n ∩ U).Nonempty)
    (cl : IsClosed γ) (s : γ ⊆ U)
    (h : SmoothJordanCurve c) (w : closedRegion c ⊆ puncturedPlane n \ γ) :
    ∃ t : Set ℂ, IsotopicWithin ComplexPlane (puncturedPlane n \ γ) c t ∧ t ⊆ U := by
  obtain ⟨x, e⟩ := h.connected_closedRegion.nonempty
  let V := connectedComponentIn (puncturedPlane n \ γ) x
  have v : IsOpen V := ((open_puncturedPlane n).sdiff cl).connectedComponentIn
  have sub : V ⊆ puncturedPlane n \ γ := connectedComponentIn_subset ..
  have pc : IsPreconnected V := isPreconnected_connectedComponentIn
  have xv : x ∈ V := mem_connectedComponentIn (w e)
  have meet : (V ∩ U).Nonempty := by
    by_contra no
    have d : closure V ⊆ Uᶜ :=
      closure_minimal (fun _ a b => no ⟨_, a, b⟩) o.isClosed_compl
    have k : closure V ∩ puncturedPlane n ⊆ V :=
      (pc.subset_closure
        (subset_inter subset_closure (sub.trans sdiff_subset)) inter_subset_left
      ).subset_connectedComponentIn ⟨subset_closure xv, (w e).1⟩
        (fun _ g => ⟨g.2, fun y => d g.1 (s y)⟩)
    have a := (connected_puncturedPlane n).isPreconnected.subset_of_closure_inter_subset v
      ⟨x, (w e).1, xv⟩ k
    exact no (m.mono (inter_subset_inter_left _ a))
  obtain ⟨y, yv, yu⟩ := meet
  obtain ⟨d, p, l⟩ := Metric.isOpen_iff.mp o _ yu
  obtain ⟨r, D, t⟩ := ((disk_round h v pc
    (h.connected_closedRegion.isPreconnected.subset_connectedComponentIn e w) yv).and
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 d from Ioo_mem_nhdsGT p)).exists
  exact ⟨_, D.mono sub, fun _ a => l ((mem_sphere.mp a).trans_lt t.2)⟩

lemma realizeTogether (b : OneToThree n) (p : Multicurve n γ) (q : EssentialMulticurve n η)
    (e : label n γ = label n η)
    (o : IsOpen U) (m : (puncturedPlane n ∩ U).Nonempty) (g : η ⊆ U) :
    ∃ t : Set ℂ, IsotopicWithin ComplexPlane (puncturedPlane n) γ t ∧ t ⊆ U := by
  revert e
  apply Multicurve.disk_induct (g := p)
    (motive := fun γ => label n γ = label n η →
      ∃ t : Set ℂ, IsotopicWithin ComplexPlane (puncturedPlane n) γ t ∧ t ⊆ U)
  · exact fun _ w e => ⟨η, match_essentialMulticurve b w q e, g⟩
  intro δ c r h s d ih e
  rw [r.label_union (multicurve_smoothJordanCurve h (h.subset_closedRegion.trans s))
    (d.mono_right h.subset_closedRegion), disk_label h s, add_zero] at e
  obtain ⟨_, ⟨a, w, rfl⟩, l⟩ := ih e
  let f : Topology.Schoenflies.PlaneDiffeomorph := a.f 1
  have cl : IsClosed (f '' δ) := (r.compact.image f.continuous).isClosed
  have sub : closedRegion (f '' c) ⊆ puncturedPlane n \ f '' δ := by
    rw [← diffeo_closedRegion]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨w.maps 1 (s hx), ?_⟩
    rintro ⟨y, hy, z⟩
    exact disjoint_left.mp d hy (f.injective z ▸ hx)
  obtain ⟨t, k, i⟩ := realizeTogether_disk o m cl l (h.diffeo f) sub
  refine ⟨t ∪ f '' δ, IsotopicWithin.trans ?_ ((k.union (fun _ y x => x.2 y)).mono sdiff_subset),
    union_subset i l⟩
  exact ⟨a, w, by rw [image_union, union_comm]; rfl⟩

end Classification

end

end OAI.Geometry.Manifold.PlanarMulticurve

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

lemma ambientIsotopies_together {m} {A : OpenManifold m} {ι : Type} [Finite ι]
    {U : ι → Set A.X} (sep : Pairwise (Disjoint on U))
    {V : Set A.X} (l : ∀ i, U i ⊆ V)
    (p : ι → CompactIsotopy A) (w : ∀ i, (p i).Within (U i)) :
    ∃ q : CompactIsotopy A, q.Within V ∧ ∀ i t, EqOn (q.f t) ((p i).f t) (U i) := by
  classical
  have h (S : Finset ι) : ∃ q : CompactIsotopy A, q.Within (⋃ i ∈ S, U i) ∧
      ∀ i ∈ S, ∀ t, EqOn (q.f t) ((p i).f t) (U i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,CompactIsotopy.within_refl,by simp⟩
    | @insert i S e ih =>
      obtain ⟨q, g, r⟩ := ih
      rw [Finset.set_biUnion_insert]
      refine ⟨_, (g.mono subset_union_right).trans
        ((w i).mono subset_union_left), ?_⟩
      intro j hj t x hx
      change (p i).f t (q.f t x) = _
      rcases Finset.mem_insert.mp hj with ji|k
      · subst j
        rw [g.fixed _]
        · rfl
        · intro m
          obtain ⟨j, k, a⟩ := mem_iUnion₂.mp m
          exact disjoint_left.mp (sep (show i ≠ j from fun z => e (z ▸ k))) hx a
      rw [r j k t hx]
      exact (w i).fixed _ (disjoint_left.mp
        (sep (show j ≠ i from fun z => e (z ▸ k))) ((w j).maps _ hx))
  let := Fintype.ofFinite ι
  obtain ⟨q, g, r⟩ := h Finset.univ
  exact ⟨q, g.mono (iUnion₂_subset (fun i _ => l i)), fun i => r i (Finset.mem_univ _)⟩

namespace Classification
variable {n : ℕ} {ι : Type} [Finite ι]

lemma band (B C : AnnularChart n) (core : B.levelCircle 0 = C.levelCircle 0)
    (sense : B.PointsOutward ↔ C.PointsOutward)
    (a b : ℝ) :
    ∃ p q : CompactIsotopy ComplexPlane, p.Within (range B) ∧ q.Within (range C) ∧
      ∀ t ∈ Icc a b, ∀ θ, p.f 1 (B (θ, t)) = q.f 1 (C (θ, t)) := by
  obtain ⟨r, w, e⟩ := Cylinder.slide B C core sense B.open_range (B.levelCircle_sub _)
  obtain ⟨U, o, s, h⟩ := mem_nhdsSet_iff_exists.mp e
  obtain ⟨_, V, _, v, g, l, m⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton o s
  obtain ⟨x, y, ⟨xt, ty⟩, k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (v.mem_nhds (l (mem_singleton _)))
  obtain ⟨z, u⟩ := exists_gt (max a b)
  obtain ⟨j, hx, hy⟩ := Collars.IncreasingDiffeo.through
    (show a-1 < z from (sub_lt_self _ zero_lt_one).trans (max_lt_iff.mp u).1)
    (xt.trans ty)
  obtain ⟨p, pw, pe⟩ := B.ambientIsotopy_range (R₀ := Icc a b) isCompact_Icc j
  obtain ⟨q, qw, qe⟩ := C.ambientIsotopy_range (R₀ := Icc a b) isCompact_Icc j
  refine ⟨_, q, pw.trans w, qw, fun t ht θ => ?_⟩
  have jt : j t ∈ Ioo x y := by
    rw [← hx, ← hy]
    exact ⟨j.strict ((sub_lt_self _ zero_lt_one).trans_le ht.1),
      j.strict (ht.2.trans_lt (max_lt_iff.mp u).2)⟩
  change r.f 1 (p.f 1 _) = _
  rw [pe t ht, qe t ht]
  exact h (m (show (θ, j t) ∈ _ from ⟨g trivial, k jt⟩))

lemma aligned_band (B C : ι → AnnularChart n)
    (sb : Pairwise (fun i j => Disjoint (range (B i)) (range (B j))))
    (sc : Pairwise (fun i j => Disjoint (range (C i)) (range (C j))))
    (core : ∀ i, (B i).levelCircle 0 = (C i).levelCircle 0)
    (sense : ∀ i, (B i).PointsOutward ↔ (C i).PointsOutward)
    (a b : ℝ) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within (puncturedPlane n) ∧
      ∀ i, ∀ t ∈ Icc a b, ∀ θ, p.f 1 (B i (θ, t)) = C i (θ, t) := by
  choose p q w z e using fun i => band (B i) (C i) (core i) (sense i) a b
  obtain ⟨r, g, v⟩ := ambientIsotopies_together (A := ComplexPlane) (U := fun i => range (B i)) sb
    (fun i => (B i).range_sub) p w
  obtain ⟨s, h, k⟩ := ambientIsotopies_together (A := ComplexPlane) (U := fun i => range (C i)) sc
    (fun i => (C i).range_sub) q z
  refine ⟨_, g.trans h.symm, fun i t ht θ => ?_⟩
  change (s.f 1).symm (r.f 1 _) = _
  rw [v i _ (mem_range_self _), e i t ht, ← k i _ (mem_range_self _),
    (s.f 1).symm_apply_apply]

lemma core_ambientIsotopy (b : OneToThree n) (C D : DisjointAnnuli n ι)
    (same : ∀ i, (C i).curveClass = (D i).curveClass) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within (puncturedPlane n) ∧
      ∀ i, p.f 1 '' (C i).levelCircle 0 = (D i).levelCircle 0 := by
  let L (_ : ι) := ({0} : Set ℝ)
  have d (i) : (L i).Finite := finite_singleton _
  have eq : label n (C.union L) = label n (D.union L) := by
    rw [C.label_union d, D.label_union d]
    simp only [DisjointAnnuli.classMultiplicity, same]
  obtain ⟨p, w, e⟩ :=
    match_essentialMulticurve b (C.essentialMulticurve d) (D.essentialMulticurve d) eq
  refine ⟨p, w, fun i => ?_⟩
  let f : Topology.Schoenflies.PlaneDiffeomorph := p.f 1
  have m : f '' (C i).levelCircle 0 ∈ components (D.union L) :=
    (D.essentialMulticurve d).component_of (((C i).smoothJordanCurve 0).diffeo f)
      (e ▸ image_mono (C.levelCircle_union L (mem_singleton 0)))
  obtain ⟨j, t, ht, k⟩ := (D.components_union d).mp m
  obtain rfl : t = 0 := ht
  have s : (C i).curveClass = (D j).curveClass :=
    isotopyClass_eq.mpr ⟨p, w, k.symm⟩
  obtain rfl : i = j := D.inj ((same i).symm.trans s)
  exact k.symm

lemma align (brief : OneToThree n) (C D : DisjointAnnuli n ι)
    (same : ∀ i, (C i).curveClass = (D i).curveClass)
    (a b : ℝ) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within (puncturedPlane n) ∧
      ∀ i, ∀ t ∈ Icc a b, ∀ θ, p.f 1 (C i (θ, t)) = D i (θ, t) := by
  obtain ⟨p, w, e⟩ := core_ambientIsotopy brief C D same
  let f : Topology.Schoenflies.PlaneDiffeomorph := p.f 1
  let B (i) : AnnularChart n :=
    { toFun := f ∘ C i
      sub := fun z => w.maps 1 ((C i).sub z)
      inj := f.injective.comp (C i).inj
      oriented := (C i).oriented.comp (Cylinder.ambientIsotopy_oriented p 1) }
  have core (i) : (B i).levelCircle 0 = f '' (C i).levelCircle 0 :=
    range_comp f (fun θ => C i (θ, 0))
  have sense (i) : (B i).PointsOutward ↔ (D i).PointsOutward := by
    have v : (C i).PointsOutward ↔ (D i).PointsOutward := by
      have v := C.preferred i
      unfold AnnularChart.Preferred at v
      rw [v, same]
      exact Iff.symm (D.preferred i)
    rw [← v, AnnularChart.PointsOutward, core, ← diffeo_innerRegion]
    exact (show Injective f from f.injective).mem_set_image
  have sep : Pairwise (fun i j => Disjoint (range (B i)) (range (B j))) := by
    intro i j ne
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact disjoint_left.mp (C.sep ne) (mem_range_self x)
      ⟨y, f.injective h⟩
  obtain ⟨r, z, k⟩ := aligned_band B D sep D.sep
    (fun i => (core i).trans (e i)) sense a b
  exact ⟨_, w.trans z, k⟩

end Classification

instance instClassification : BoundaryClassification where
  perimeter b := Classification.perimeter b
  label_ok := Classification.label_ok
  isotopic_of_equal_class b := Classification.match_essentialMulticurve b
  realizeTogether b := Classification.realizeTogether b
  align b := Classification.align b
  parityFormula := Classification.parityFormula

end

end OAI.Geometry.Manifold.PlanarMulticurve
