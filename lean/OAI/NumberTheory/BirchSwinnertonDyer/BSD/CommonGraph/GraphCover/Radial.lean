module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph.GraphCover.Cover
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Radial contraction for finite branched covers of the plane
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph
open Set Filter Topology

namespace GraphCover
open scoped unitInterval

variable {X : Type} [TopologicalSpace X]

/-- Finite branched cover with possible branch set D. -/
public structure FiniteCover (p : X → ℂ) (D : Set ℂ) : Prop where
  proper : IsProperMap p
  finite : ∀ z, (p ⁻¹' {z}).Finite
  cov : IsCoveringMap (Dᶜ.restrictPreimage p)

namespace FiniteCover

def rad (c : ℂ) (t : I) (z : ℂ) := c + (1-(t:ℝ)) • (z-c)

@[simp] theorem rad_zero (c z) : rad c 0 z = z := by simp [rad]
@[simp] theorem rad_one (c z) : rad c 1 z = c := by simp [rad]

variable {p : X → ℂ} {D B : Set ℂ} (P : FiniteCover p D) {c : ℂ}


omit [TopologicalSpace X] in
theorem rad_mem (cv : Convex ℝ B) (hc : c ∈ B) (x : (p ⁻¹' B)) (t) :
    rad c t (p x) ∈ B :=
  cv.add_smul_sub_mem hc x.prop ⟨sub_nonneg.mpr t.prop.2,sub_le_self _ t.prop.1⟩

structure Ray (c : ℂ) (F : I × (p ⁻¹' B) → X) : Prop where
  start : ∀ x, F (0,x) = x.val
  proj : ∀ t, t < 1 → ∀ x, p (F (t,x)) = rad c t (p x)
  center : ∀ x : (p ⁻¹' B), p x = c → ∀ t, t < 1 → F (t,x) = x
  cont : ∀ t, t < 1 → ∀ x : (p ⁻¹' B), p x ≠ c → ContinuousAt F (t,x)

include P in
theorem exists_ray (cv : Convex ℝ B) (hc : c ∈ B) (sparse : B ∩ D ⊆ {c}) :
    ∃ F : I × (p ⁻¹' B) → X, Ray c F := by
  classical
  have pc := P.proper.continuous
  let A := {z : I × (p ⁻¹' B) | z.1 < 1 ∧ p z.2 ≠ c}
  have op : IsOpen A := (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)
  have avoid (x : (p ⁻¹' B)) (hx : p x ≠ c) (t : I) (ht : t < 1) :
      rad c t (p x) ∈ Dᶜ := by
    intro bad
    have e : _ = c := sparse ⟨rad_mem cv hc x t,bad⟩
    exact hx (sub_eq_zero.mp (smul_eq_zero.mp (add_eq_left.mp e) |>.resolve_left
      (sub_pos.mpr (show (t:ℝ) < 1 from ht)).ne'))
  let f : C(↥A,↥(p ⁻¹' Dᶜ)) := ⟨fun z ↦
    ⟨z.val.2,fun bad ↦ z.prop.2 (sparse ⟨z.val.2.prop,bad⟩)⟩,by fun_prop⟩
  let H : C(I × ↥A, ↥(Dᶜ)) := ⟨fun z ↦
    ⟨_,avoid z.2.val.2 z.2.prop.2 (z.1*z.2.val.1)
      (lt_of_le_of_lt unitInterval.mul_le_right z.2.prop.1)⟩,
      by unfold rad; fun_prop⟩
  have init : ∀ a, H (0,a) = Dᶜ.restrictPreimage p (f a) := by
    intro a; apply Subtype.ext; change rad _ (0*_) _ = p _; rw [zero_mul,rad_zero]; rfl
  let L := P.cov.liftHomotopy H f init
  have l0 (a) : L (0,a) = f a := P.cov.liftHomotopy_zero ..
  have lproj (t) (a : A) :
      Dᶜ.restrictPreimage p (L (t,a)) = H (t,a) :=
    congrFun (P.cov.liftHomotopy_lifts H f init) _
  let F (z : I × (p ⁻¹' B)) := if h : z ∈ A then (L (1,⟨z,h⟩)).val else z.2.val
  refine ⟨F,?_,?_,?_,?_⟩
  · intro x
    unfold F
    split
    · next h =>
        let a : A := ⟨_,h⟩
        have e : (fun t ↦ L (t,a)) = fun _ ↦ f a := by
          refine P.cov.eq_of_comp_eq (by fun_prop) continuous_const ?_ 0 (l0 _)
          funext t
          apply (lproj t a).trans
          apply Subtype.ext
          change rad _ (t*0) _ = p _
          rw [mul_zero,rad_zero]
          rfl
        exact congrArg Subtype.val (congrFun e 1)
    · rfl
  · intro t ht x
    by_cases h : p x = c
    · simp [F,A,rad,h]
    have ha : (t,x) ∈ A := ⟨ht,h⟩
    unfold F; rw [_root_.dite_eq_left ha]
    exact (congrArg Subtype.val (lproj 1 ⟨_,ha⟩)).trans
      (show rad _ (1*t) _ = _ by rw [one_mul])
  · intro x h; simp [F,A,h]
  · have cont : ContinuousOn F A := by
      rw [_root_.continuousOn_iff_continuous_domRestrict,
        show A.domRestrict F = fun a ↦ (L (1,a)).val by funext a; exact _root_.dite_eq_left a.prop]
      fun_prop
    exact fun t ht x hx ↦ cont.continuousAt (op.mem_nhds ⟨ht,hx⟩)

def ClusterEnd (c : ℂ) (F : I × (p ⁻¹' B) → X) :=
  ∀ x : (p ⁻¹' B), p (F (1,x)) = c ∧
    MapClusterPt (F (1,x)) (𝓝[<] (1:I)) (fun t ↦ F (t,x))

include P in
theorem with_end {F : I × (p ⁻¹' B) → X} (R : Ray c F) :
    ∃ G : I × (p ⁻¹' B) → X, Ray c G ∧ ClusterEnd c G := by
  have : (𝓝[<] (1:I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,by norm_num⟩
  have cl (x : (p ⁻¹' B)) :
      MapClusterPt c (map (fun t ↦ F (t,x)) (𝓝[<] (1:I))) p := by
    have co : Continuous (fun t ↦ rad c t (p x)) := by unfold rad; fun_prop
    apply Tendsto.mapClusterPt
    rw [tendsto_map'_iff]
    exact (show Tendsto (fun t ↦ rad c t (p x)) _ _ by
      simpa [ContinuousWithinAt] using (co.continuousWithinAt (s:=Iio 1) (x:=1))).congr'
      (eventually_mem_nhdsWithin.mono fun t ht ↦ (R.proj t ht x).symm)
  choose y hy hc using fun x ↦ P.proper.clusterPt_of_mapClusterPt (cl x)
  let G (z : I × (p ⁻¹' B)) := if z.1 < 1 then F z else y z.2
  have e (z : I × (p ⁻¹' B)) (h : z.1 < 1) : F z = G z := (_root_.ite_eq_left h).symm
  refine ⟨G,⟨fun x ↦ ?_,fun t ht x ↦ ?_,fun x hx t ht ↦ ?_,fun t ht x hx ↦ ?_⟩,?_⟩
  · rw [← e _ (show (0:I) < 1 by norm_num),R.start]
  · rw [← e _ ht,R.proj _ ht]
  · rw [← e _ ht,R.center x hx _ ht]
  · exact (R.cont t ht x hx).congr
      ((continuous_fst.continuousAt.eventually (gt_mem_nhds ht)).mono e)
  · intro x
    rw [show G (1,x) = y x by simp [G]]
    refine ⟨hy x,?_⟩
    rw [MapClusterPt, ← map_congr (show (fun t ↦ F (t,x)) =ᶠ[𝓝[<] 1] (fun t ↦ G (t,x))
      from eventually_mem_nhdsWithin.mono fun _ h ↦ e _ h)]
    exact hc x

variable {F : I × (p ⁻¹' B) → X} (R : Ray c F) (E : ClusterEnd c F)
include R E

omit R E in
theorem high (t : I) : t ≤ 1 := t.prop.2

theorem image_eq (t) (x) : p (F (t,x)) = rad c t (p x) := by
  rcases (high t).lt_or_eq with h|rfl
  · exact R.proj t h x
  · rw [rad_one]; exact (E x).1

theorem tail_connected (x) (s : I) (hs : s < 1) :
    IsPreconnected ((fun t ↦ F (t,x)) '' Ici s) := by
  have con : ContinuousOn (fun t ↦ F (t,x)) (Ico s 1) := by
    by_cases h : p x = c
    · exact continuousOn_const.congr fun _ ht ↦ R.center _ h _ ht.2
    · intro t ht
      exact ((R.cont t ht.2 x h).comp (f:=fun t ↦ (t,x))
        (show ContinuousAt (fun t ↦ (t,x)) t by fun_prop)).continuousWithinAt
  refine (isPreconnected_Ico.image _ con).subset_closure
    (image_mono Ico_subset_Ici_self) (image_subset_iff.mpr ?_)
  intro t ht
  rcases (high t).lt_or_eq with h|rfl
  · exact subset_closure (mem_image_of_mem _ ⟨ht,h⟩)
  apply mem_closure_iff.mpr
  intro u o m
  obtain ⟨r,mr,hr⟩ := (((E x).2.frequently (o.mem_nhds m)).and_eventually
    (Ico_mem_nhdsLT hs)).exists
  exact ⟨_,mr,mem_image_of_mem _ hr⟩

open Metric

theorem propagate {u v : Set X} (ou : IsOpen u) (ov : IsOpen v) (dj : Disjoint u v)
    {r} (cov : p ⁻¹' ball c r ⊆ u ∪ v)
    {s} (hs : s < 1) {x} (near : p (F (s,x)) ∈ ball c r)
    {t} (ht : s ≤ t) (anchor : F (t,x) ∈ u) :
    ∀ t', s ≤ t' → F (t',x) ∈ u := by
  refine image_subset_iff.mp ((tail_connected R E x s hs).subset_left_of_subset_union
    ou ov dj (image_subset_iff.mpr ?_) ⟨_,⟨_,ht,rfl⟩,anchor⟩)
  intro j hj
  apply cov
  simp only [mem_preimage,image_eq R E,mem_ball,rad,dist_eq_norm,
    add_sub_cancel_left,norm_smul] at near ⊢
  rw [Real.norm_of_nonneg (sub_nonneg.mpr j.prop.2)]
  rw [Real.norm_of_nonneg (sub_nonneg.mpr s.prop.2)] at near
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left hj _) (norm_nonneg _)) near

variable [T3Space X]
include P

omit R E in
theorem trap {y : X} (c : ℂ) {N} (hN : N ∈ 𝓝 y) :
    ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ Disjoint u v ∧ y ∈ u ∧ u ⊆ N ∧
      ∃ r > 0, p ⁻¹' ball c r ⊆ u ∪ v := by
  obtain ⟨t,ht,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hN (((P.finite c).sdiff (t:={y})).isClosed.isOpen_compl.mem_nhds
      (fun bad ↦ bad.2 rfl)))
  have my := mem_interior_iff_mem_nhds.mpr ht
  refine ⟨interior t,tᶜ,isOpen_interior,cl.isOpen_compl,
    disjoint_compl_right.mono_left interior_subset,my,
    interior_subset.trans (sub.trans inter_subset_left),?_⟩
  have op := (P.proper.isClosedMap _
    ((isOpen_interior (s:=t)).union cl.isOpen_compl).isClosed_compl).isOpen_compl
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp op (x:=c) (by
    rintro ⟨x,hx,e⟩
    apply hx
    by_cases h : x ∈ t
    · have : x = y := by_contra fun ne ↦ (sub h).2 ⟨e,ne⟩
      exact Or.inl (this.symm ▸ my)
    exact Or.inr h)
  exact ⟨r,hr,fun _ hx ↦ by_contra fun bad ↦ h hx ⟨_,bad,rfl⟩⟩

theorem ray_cont : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  by_cases bad : p x = c ∨ t = 1
  swap
  · exact R.cont t ((high t).lt_of_ne (fun h ↦ bad (.inr h))) x (fun h ↦ bad (.inl h))
  intro N hN
  obtain ⟨u,v,ou,ov,dj,m,sub,r,hr,cov⟩ := trap P c hN
  obtain ⟨s,hs,earlier,near,cont⟩ :
      ∃ s : I, s < 1 ∧ (∀ᶠ t' in 𝓝 t, s ≤ t') ∧ p (F (s,x)) ∈ ball c r ∧
        ContinuousAt (fun z ↦ F (s,z)) x := by
    by_cases ctr : p x = c
    · refine ⟨0,by norm_num,Eventually.of_forall (fun t ↦ t.prop.1),?_,?_⟩
      · simpa [R.start,ctr] using hr
      · simp only [R.start]; fun_prop
    have := bad.resolve_left ctr
    subst t
    have co : Continuous (fun s ↦ p (F (s,x))) := by
      simp only [image_eq R E]
      unfold rad
      fun_prop
    have ev := co.continuousAt (x:=1)
      |>.eventually (isOpen_ball.mem_nhds (show p (F (1,x)) ∈ ball c r by simpa [(E x).1] using hr))
    have : (𝓝[<] (1:I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,by norm_num⟩
    obtain ⟨s,near,hs⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s:=Iio 1))).exists
    exact ⟨s,hs,le_mem_nhds hs,near,(R.cont s hs x ctr).comp (by fun_prop)⟩
  have good := propagate R E ou ov dj cov hs near earlier.self_of_nhds m s le_rfl
  have joint : ContinuousAt (fun z : I × (p ⁻¹' B) ↦ F (s,z.2)) (t,x) :=
    cont.comp (f:=Prod.snd) (x:=(t,x)) continuous_snd.continuousAt
  have inner : ∀ᶠ z in 𝓝 (t,x), F (s,z.2) ∈ u ∩ p ⁻¹' ball c r :=
    joint ((ou.inter (isOpen_ball.preimage P.proper.continuous)).mem_nhds ⟨good,near⟩)
  change ∀ᶠ z in 𝓝 (t,x), F z ∈ N
  filter_upwards [inner,continuous_fst.continuousAt.eventually earlier] with z h hz
  exact sub (propagate R E ou ov dj cov hs h.2 le_rfl h.1 z.1 hz)

omit R E

public theorem deforms (cv : Convex ℝ B) (sp : (B ∩ D).Subsingleton) :
    Deforms (p ⁻¹' B) := by
  rcases B.eq_empty_or_nonempty with rfl|ne
  · rw [preimage_empty]
    let f : C(↥(∅ : Set X),X) := ⟨Subtype.val,continuous_subtype_val⟩
    exact ⟨f,.refl _,finite_range _,fun z ↦ z.2.prop.elim⟩
  obtain ⟨c,hc,sparse⟩ : ∃ c ∈ B, B ∩ D ⊆ {c} := by
    rcases (B ∩ D).eq_empty_or_nonempty with eq|⟨c,hc⟩
    · exact ⟨_,ne.some_mem,by rw [eq]; exact empty_subset _⟩
    · exact ⟨c,hc.1,fun _ h ↦ sp h hc⟩
  obtain ⟨G,hG⟩ := P.exists_ray cv hc sparse
  obtain ⟨F,R,E⟩ := P.with_end hG
  have co := P.ray_cont R E
  refine ⟨⟨fun x ↦ F (1,x),by fun_prop⟩,
    ⟨⟨F,co⟩,R.start,fun _ ↦ rfl⟩,
    (P.finite c).subset (range_subset_iff.mpr (fun x ↦ (E x).1)), ?_⟩
  rintro ⟨t,x⟩
  change p (F (t,x)) ∈ B
  rw [image_eq R E]
  exact rad_mem cv hc _ _

end FiniteCover

/-! ## Dividing into strips -/

theorem separates {D : Set ℂ} (fin : D.Finite) :
    ∃ u : ℂ →L[ℝ] ℝ, InjOn u D := by
  have : Finite D := fin
  let k (p : D × D) :=
    (p.2.val.re - p.1.val.re) / (p.1.val.im - p.2.val.im)
  obtain ⟨t,ht⟩ := (finite_range k).exists_notMem
  refine ⟨Complex.reCLM + t • Complex.imCLM, ?_⟩
  intro x hx y hy eq
  change x.re + t*x.im = y.re + t*y.im at eq
  by_cases e : x.im = y.im
  · exact Complex.ext (by simpa [e] using eq) e
  exact (ht ⟨(⟨x,hx⟩,⟨y,hy⟩),(div_eq_iff (sub_ne_zero.mpr e)).mpr (by linarith)⟩).elim

namespace Strips

variable (u : ℂ →L[ℝ] ℝ) {S : Set ℝ}

def band (i : S) :=
  (⋂ j : {j : S // j < i}, {z | j.val.val < u z}) ∩
  (⋂ j : {j : S // i < j}, {z | u z < j.val.val})

theorem cv (i : S) : Convex ℝ (band u i) := by
  have l : IsLinearMap ℝ u := ⟨map_add u,map_smul u⟩
  exact (convex_iInter fun _ ↦ convex_halfSpace_gt l _).inter
    (convex_iInter fun _ ↦ convex_halfSpace_lt l _)

theorem op [Finite S] (i : S) : IsOpen (band u i) :=
  (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const u.continuous).inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_lt u.continuous continuous_const)

theorem mem (z) (i : S) :
    z ∈ band u i ↔
      (∀ j : S, j < i → j.val < u z) ∧ (∀ j : S, i < j → u z < j.val) := by
  simp [band,Subtype.forall]

theorem cover (fin : S.Finite) (ne : S.Nonempty) (z) :
    ∃ i : S, z ∈ band u i := by
  obtain ⟨a,ha,h⟩ := fin.isCompact.exists_isMinOn ne
    (f:=fun a ↦ |a-u z|) (by fun_prop)
  refine ⟨⟨a,ha⟩,(mem ..).mpr ⟨?_,?_⟩⟩
  · intro j (hj : _ < a)
    have l : |a-u z| ≤ |j.val-u z| := h j.prop
    by_contra! n
    linarith [le_abs_self (a-u z), abs_of_nonneg (sub_nonneg.mpr n)]
  · intro j (hj : a < _)
    have l : |a-u z| ≤ |j.val-u z| := h j.prop
    by_contra! n
    linarith [neg_le_abs (a-u z), abs_of_nonpos (sub_nonpos.mpr n)]

def color (i : S) : Bool := decide ((Iio i).ncard % 2 = 0)

lemma flip [Finite S] {z} {i j : S}
    (hi : z ∈ band u i) (hj : z ∈ band u j) (h : i < j) :
    color i ≠ color j := by
  have e : Iio j = insert i (Iio i) := by
    ext k
    rw [mem_insert_iff, mem_Iio, mem_Iio]
    constructor
    · intro l
      rcases lt_trichotomy i k with lt | eq | lt
      · rw [mem] at hi hj
        exact False.elim (lt_asymm (hi.2 k lt) (hj.1 k l))
      · exact .inl eq.symm
      · exact .inr lt
    · rintro (rfl | lt)
      · exact h
      · exact lt.trans h
  simp [color, show (Iio j).ncard = (Iio i).ncard + 1 by
    rw [e, ncard_insert_of_notMem (show i ∉ Iio i by simp)]]
  omega

lemma same [Finite S] {z} {i j : S}
    (hi : z ∈ band u i) (hj : z ∈ band u j) (h : color i = color j) : i = j :=
  le_antisymm (not_lt.mp fun l => flip u hj hi l h.symm) (not_lt.mp fun l => flip u hi hj l h)

theorem mark {z} {i : S} (hz : z ∈ band u i) (h : u z ∈ S) :
    u z = i.val := by
  rw [mem] at hz
  by_contra n
  rcases lt_or_gt_of_ne n with l|l
  · exact lt_irrefl _ (hz.1 ⟨_,h⟩ l)
  · exact lt_irrefl _ (hz.2 ⟨_,h⟩ l)

end Strips

open Strips

/-- A strip cover from a finite branched cover of the plane. -/
public theorem finite_strips [T2Space X]
    {p : X → ℂ} {D} (P : FiniteCover p D) (fin : D.Finite) :
    HasStrips X := by
  have : WeaklyLocallyCompactSpace X :=
    ⟨fun x ↦ by
      obtain ⟨s,h,k⟩ := exists_compact_mem_nhds (p x)
      exact ⟨_,P.proper.isCompact_preimage h,P.proper.continuous.continuousAt k⟩⟩
  obtain ⟨u,hu⟩ := separates fin
  let S := insert 0 (u '' D)
  have f : S.Finite := (fin.image _).insert _
  have : Finite S := f
  refine ⟨S, inferInstance, inferInstance, (fun i : S ↦ p ⁻¹' band u i), color,
    (fun i ↦ (op _ i).preimage P.proper.continuous),
    (fun x ↦ cover _ f (insert_nonempty ..) (p x)), ?_, ?_⟩
  · intro x i j hi hj
    exact same u hi hj
  · intro i j
    rw [← preimage_inter]
    refine P.deforms ((cv _ i).inter (cv _ j)) ?_
    intro x hx y hy
    exact hu hx.2 hy.2
      ((mark u hx.1.1 (.inr ⟨_,hx.2,rfl⟩)).trans
        (mark u hy.1.1 (.inr ⟨_,hy.2,rfl⟩)).symm)

end GraphCover

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph
