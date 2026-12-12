import OAI.Geometry.ExoticSphere.Sweep.GapPerturbation
import OAI.Geometry.Skein.FramedFamily.FramedPoints

/-!
Construct collars on transverse cuts and use them to refine gaps in annular sweeps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep.GapPerturbation
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open Skein
open TopologicalSpace (Opens)
open Manifold.Collars.InteriorCuts (openPart openInclusion)
open scoped ContDiff
open Manifold.Surface (smoothCircle)

section

variable {A : OpenManifold 3} {b : Frame A} {h : A.X → ℝ} {u : Set A.X}

abbrev supportedHalf (b : Frame A) (h : A.X → ℝ) (u : Set A.X) :=
  {x | x ∈ u ∧ 0 ≤ h x ∧ x ∈ TangleCategory.support b}

abbrev supportedBoundary (b : Frame A) (h : A.X → ℝ) (u : Set A.X) :=
  {x | x ∈ u ∧ h x = 0 ∧ x ∈ TangleCategory.support b}

lemma supportedBoundary_fin (ch : Continuous h) (s : TransverseBoundary A b h)
    (k : IsCompact (supportedHalf b h u)) : (supportedBoundary b h u).Finite := by
  have kw : IsCompact (supportedBoundary b h u) := by
    rw [show supportedBoundary b h u = supportedHalf b h u ∩ {x | h x = 0} from
      ext fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b.ge, c⟩, b⟩,
        fun ⟨⟨a, _, c⟩, b⟩ => ⟨a, b, c⟩⟩]
    exact k.inter_right (isClosed_eq ch continuous_const)
  apply kw.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨g, hg, ng⟩ := s _ hx.2.1 hx.2.2
  obtain ⟨D, hd, i⟩ := hg.inj
  obtain ⟨V, hv, o, xv⟩ := mem_nhds_iff.mp (inter_mem hd ng)
  refine ⟨V, o, ext fun y => ⟨?_, by rintro rfl; exact ⟨xv, hx⟩⟩⟩
  rintro ⟨v, yu, z, b⟩
  exact i (hv v).1 (hv xv).1
    (Prod.ext (((hv v).2.1.mpr b).trans ((hv xv).2.1.mpr hx.2.2).symm) (z.trans hx.2.1.symm))

open scoped Classical in
private def pointFrame : Frame (TangleCategory.Euclidean 2) :=
  fun x => if x = 0 then ContinuousLinearMap.id _ _ else 0

private lemma pointFrame_at {x : Skein.Euclidean 2} (hx : x = 0) :
    Surjective (pointFrame x) ∧ derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) id
      x = pointFrame x := by
  rw [pointFrame, ite_eq_left hx]
  exact ⟨fun x => ⟨x, rfl⟩, d_id⟩

private lemma pointFrame_supp {x : Skein.Euclidean 2} :
    x = 0 ↔ x ∈ TangleCategory.support pointFrame :=
  ⟨fun hx => surjective_nonzero (pointFrame_at hx).1,
    fun m => by_contradiction fun n => m (ite_eq_right n)⟩

private lemma pointFrame_nice (x) : RegularFrameAt (TangleCategory.Euclidean 2) pointFrame x :=
  ⟨id, smoothAt_id, Eventually.of_forall fun _ =>
    ⟨pointFrame_supp, fun m => pointFrame_at (pointFrame_supp.mpr m)⟩⟩

def TransverseChart (b : Frame A) (h : A.X → ℝ) (u : Set A.X)
    {D : OpenManifold 2} (c : Frame D) (f : D.X × ℝ → A.X)
    (x : D.X × ℝ) :=
  LocalDiffeoAt (D.prod R) A f x ∧ f x ∈ u ∧ h (f x) = x.2 ∧
  pullFrame (D.prod R) f b x = pullFrame (D.prod R) Prod.fst c x

private lemma supportPair_one (s : TransverseBoundary A b h) (o : IsOpen u) {x}
    (hx : x ∈ supportedBoundary b h u) :
    ∃ f : Skein.Euclidean 2 × ℝ → A.X, f (0, 0) = x ∧
      ∀ᶠ z in 𝓝 (0, 0), TransverseChart b h u pointFrame f z := by
  obtain ⟨g, hg, ng⟩ := s _ hx.2.1 hx.2.2
  have e : (g x, h x) = (0, 0) :=
    Prod.ext (ng.self_of_nhds.1.mpr hx.2.2) hx.2.1
  rw [← e]
  refine ⟨hg.inv, hg.at_inv, ?_⟩
  filter_upwards [hg.tendsto_inv (o.mem_nhds hx.1),
    hg.localDiffeoAt_inv.near, hg.right.eventually_nhds, hg.tendsto_inv.eventually ng,
    hg.tendsto_inv.eventually hg.near] with z m l nz hz v
  refine ⟨l, m, congrArg Prod.snd nz.self_of_nhds, ?_⟩
  have eq : (g ∘ hg.inv) =ᶠ[𝓝 z] Prod.fst :=
    nz.mono fun _ a => congrArg Prod.fst a
  rw [← pullFrame_germ pointFrame eq, ← l.smoothAt.pullFrame_comp v.smoothAt.fst pointFrame]
  apply pullFrame_mono
  rw [pullFrame_eq, pointFrame]
  split
  · rename_i pos
    exact (hz.2 (hz.1.mp pos)).symm
  · rename_i neg
    exact not_not.mp (mt hz.1.mpr neg)

lemma supportPair [T2Space A.X] (ch : Continuous h) (s : TransverseBoundary A b h)
    (k : IsCompact (supportedHalf b h u)) (o : IsOpen u) :
    ∃ (D : OpenManifold 2) (c : Frame D) (f : D.X × ℝ → A.X),
      T2Space D.X ∧ SecondCountableTopology D.X ∧
      (∀ x, RegularFrameAt D c x) ∧ IsCompact (TangleCategory.support c) ∧
      BijOn f (TangleCategory.support c ×ˢ {0}) (supportedBoundary b h u) ∧
      ∀ᶠ x in 𝓝ˢ (TangleCategory.support c ×ˢ ({0} : Set ℝ)), TransverseChart b h u c f x := by
  let W := supportedBoundary b h u
  have : Finite W := (supportedBoundary_fin ch s k).to_subtype
  choose g hg sg using fun x : W => supportPair_one s o x.property
  let D := DiscreteProduct.manifold W (TangleCategory.Euclidean 2)
  let p : D.X → Skein.Euclidean 2 := Prod.snd
  let c := pullFrame D p pointFrame
  let l := Prod.map p (id : ℝ → ℝ)
  let f := fun y : D.X × ℝ => g y.1.1 (l y)
  have hp (x) : LocalDiffeoAt D (TangleCategory.Euclidean 2) p x :=
    DiscreteProduct.snd_local W (TangleCategory.Euclidean 2).atlas x
  have hs : TangleCategory.support c = (univ : Set W) ×ˢ {(0 : Skein.Euclidean 2)} :=
    ext fun x => (hp x).supp_iff.trans
      (pointFrame_supp.symm.trans ⟨fun e => ⟨trivial, e⟩, fun e => e.2⟩)
  refine ⟨D, c, f, inferInstanceAs (T2Space (W × Skein.Euclidean 2)),
    inferInstanceAs (SecondCountableTopology (W × Skein.Euclidean 2)),
    fun x => (hp x).pull (pointFrame_nice _), ?_, ?_, ?_⟩
  · rw [hs]; exact isCompact_univ.prod isCompact_singleton
  · rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨y, _⟩, _⟩ ⟨⟨_, rfl⟩, rfl⟩
      change g y (0, 0) ∈ _
      rw [hg]
      exact y.2
    · rintro ⟨⟨y, _⟩, _⟩ ⟨⟨_, rfl⟩, rfl⟩ ⟨⟨z, _⟩, _⟩ ⟨⟨_, rfl⟩, rfl⟩ e
      obtain rfl : y = z := Subtype.ext ((hg y).symm.trans (e.trans (hg z)))
      rfl
    · intro x hx
      exact ⟨((⟨x, hx⟩, 0), 0), ⟨⟨trivial, rfl⟩, rfl⟩, hg ⟨x, hx⟩⟩
  have hl x : LocalDiffeoAt (D.prod R) ((TangleCategory.Euclidean 2).prod R) l x :=
    (hp _).prod localDiffeoAt_id
  rw [hs]
  refine mem_nhdsSet_iff_forall.mpr ?_
  rintro ⟨⟨y, _⟩, _⟩ ⟨⟨_, rfl⟩, rfl⟩
  let z : D.X × ℝ := ((y, 0), 0)
  have e : f =ᶠ[𝓝 z] g y ∘ l := by
    have ct : Continuous (fun x : D.X × ℝ => x.1.1) := continuous_fst.fst
    filter_upwards [ct.tendsto z ((isOpen_discrete ({y} : Set W)).mem_nhds rfl)] with x
      (ex : x.1.1 = y)
    simp only [f, ex]; rfl
  change ∀ᶠ x in 𝓝 z, TransverseChart b h u c f x
  filter_upwards [e.eventually_nhds, (hl z).continuous.eventually (sg y)] with x ex gx
  change f =ᶠ[𝓝 x] g y ∘ l at ex
  obtain ⟨here, mem, eq, tag⟩ := gx
  refine ⟨(here.comp (hl x)).congr ex.symm,by rw [ex.self_of_nhds]; exact mem,
    by rw [ex.self_of_nhds]; exact eq,?_⟩
  have fst := smoothAt_fst (A := D) (B := R) (z := x)
  erw [pullFrame_germ (A := D.prod R) b ex, ← (hl x).smoothAt.pullFrame_comp here.smoothAt,
      pullFrame_mono (A := D.prod R) tag,
    (hl x).smoothAt.pullFrame_comp smoothAt_fst]
  exact (fst.pullFrame_comp (hp x.1).smoothAt pointFrame).symm

variable {D : OpenManifold 2}

structure AdaptedCollar (b : Frame A) (h : A.X → ℝ) (u : Set A.X) {D : OpenManifold 2}
    (c : Frame D) (f : D.X × ℝ → A.X) : Prop where
  nice (x) : RegularFrameAt D c x
  compact : IsCompact (TangleCategory.support c)
  local_at (x : D.X × ℝ) : x.2 ∈ Icc (-1 : ℝ) 1 →
    LocalDiffeoAt (D.prod R) A f x ∧
    f x ∈ u ∧ (0 < h (f x) ↔ 0 < x.2) ∧
    pullFrame (D.prod R) f b x = pullFrame (D.prod R) Prod.fst c x
  inj : InjOn f {x | x.2 ∈ Icc (-1:ℝ) 1}
  covers : supportedBoundary b h u ⊆ f '' (univ ×ˢ {0})
  proper (d : ℝ) : 0 ≤ d → d ≤ 1 → ∃ L, IsCompact L ∧
    ∀ x, 0 < h x → (x ∈ L ↔ x ∈ f '' (univ ×ˢ Ioc 0 d))

private lemma taper_here {a : D.X → ℝ} {x : D.X × ℝ}
    (sa : SmoothAt D R a x.1) (pos : 0 < a x.1) :
    LocalDiffeoAt (D.prod R) (D.prod R) (fun z : D.X × ℝ => (z.1, a z.1 * z.2)) x := by
  have p := Manifold.Orientation.positive_real (f := fun t => a x.1 * t) (by fun_prop) (by intro y; simpa using pos)
  exact ((sa.comp (smoothAt_fst (z := x) (B := R))).mul smoothAt_snd).localDiffeoAt_over
    (p.regular _)

theorem adaptedCollar [T2Space A.X] (ch : Continuous h) (s : TransverseBoundary A b h)
    (k : IsCompact (supportedHalf b h u)) (o : IsOpen u) :
    ∃ (D : OpenManifold 2) (c : Frame D) (f : D.X × ℝ → A.X), AdaptedCollar b h u c f := by
  obtain ⟨D, c, f, _, _, nc, kc, bf, lf⟩ := supportPair ch s k o
  obtain ⟨V, nV, inj⟩ := immersion_inj_near (A := D.prod R) (B := A)
    (kc.prod (isCompact_singleton (X := ℝ) (x := 0)))
    (f := f) (fun _ m => (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp lf _ m)).1.immersionAt) bf.injOn
  obtain ⟨v, ov, cv, sub⟩ := mem_nhdsSet_iff_exists.mp (inter_mem lf nV)
  obtain ⟨i, j, oi, oj, ci, zj, sv⟩ := generalized_tube_lemma kc
    (t := {(0 : ℝ)}) isCompact_singleton ov cv
  have := locallyCompact D
  obtain ⟨L, kL, cL, Li⟩ := exists_compact_between kc oi ci
  obtain ⟨ε, pos, small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oj.mem_nhds (zj rfl))
  obtain ⟨p, sp, hp, p0, p1⟩ := bump D (isOpen_interior.isClosed_compl)
    kc.isClosed (disjoint_compl_left.mono_right cL)
  let a := fun x => ε * p x
  have sa (x) : SmoothAt D R a x := (smoothAt_const (B := R) ε).mul (sp x)
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun x => (sa x).continuous
  have bounds x : a x ∈ Icc 0 ε :=
    ⟨mul_nonneg pos.le (hp x).1, mul_le_of_le_one_right pos.le (hp x).2⟩
  let P : Opens D.X := ⟨_, isOpen_lt (continuous_const (y := 0)) ca⟩
  have pl : (P : Set D.X) ⊆ L := by
    intro x hx
    by_contra n
    have z := p0.self_of_nhdsSet (x := x) (fun m => n (interior_subset m))
    exact (show 0 < ε * p x from hx).ne' ((congrArg (ε * ·) z).trans (mul_zero ε))
  have cp : TangleCategory.support c ⊆ P := by
    intro x hx
    change 0 < ε * p x
    rw [show p x = 1 from p1.self_of_nhdsSet hx, mul_one]
    exact pos
  let l (x : D.X × ℝ) := (x.1, a x.1 * x.2)
  have lv {x : D.X × ℝ} (mx : x.1 ∈ L) (tx : x.2 ∈ Icc (-1 : ℝ) 1) :
      l x ∈ v := by
    apply sv
    refine ⟨Li mx, small ?_⟩
    change dist (a x.1 * x.2) 0 ≤ ε
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (bounds x.1).1]
    exact (mul_le_of_le_one_right (bounds x.1).1 (abs_le.mpr tx)).trans (bounds x.1).2
  let D' := D.restrict P
  let e : D'.X → D.X := Subtype.val
  let c' := pullFrame D' e c
  let m : D'.X × ℝ → D.X × ℝ := l ∘ Prod.map e id
  have he x : LocalDiffeoAt D' D e x := localDiffeoAt_val P x
  have mv {x : D'.X × ℝ} (tx : x.2 ∈ Icc (-1 : ℝ) 1) : m x ∈ v :=
    lv (pl x.1.2) tx
  refine ⟨D', c', f ∘ m, fun x => (he x).pull (nc _), ?_, ?_, ?_, ?_, ?_⟩
  · apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have ic : e '' TangleCategory.support c' = TangleCategory.support c := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩; exact (he x).supp_iff.mp hx
      intro x hx
      exact ⟨⟨x, cp hx⟩, (he _).supp_iff.mpr hx, rfl⟩
    exact ic.symm ▸ kc
  · intro x tx
    have posx : 0 < a (e x.1) := x.1.2
    have hm : LocalDiffeoAt (D'.prod R) (D.prod R) m x :=
      (taper_here (x := Prod.map e id x) (sa _) posx).comp ((he _).prod localDiffeoAt_id)
    obtain ⟨hf, mem, eq, tag⟩ := (sub (mv tx)).1
    refine ⟨hf.comp hm, mem, ?_, ?_⟩
    · rw [comp_apply, eq]
      exact mul_pos_iff_of_pos_left posx
    rw [← hm.smoothAt.pullFrame_comp hf.smoothAt, pullFrame_mono tag,
        hm.smoothAt.pullFrame_comp smoothAt_fst]
    exact ((smoothAt_fst (A := D') (B := R) (z := x)).pullFrame_comp (he x.1).smoothAt c).symm
  · rintro ⟨x, t⟩ xt ⟨y, r⟩ yr eq
    have eq' := inj (sub (mv xt)).2 (sub (mv yr)).2 eq
    obtain rfl : x = y := Subtype.ext (congrArg Prod.fst eq')
    have xpos : 0 < a (e x) := x.2
    exact Prod.ext rfl (mul_left_cancel₀ xpos.ne' (congrArg Prod.snd eq'))
  · intro x hx
    obtain ⟨⟨y, _⟩, ⟨hy, rfl⟩, ey⟩ := bf.surjOn hx
    refine ⟨(⟨y, cp hy⟩, 0), ⟨trivial, rfl⟩, ?_⟩
    change f (y, a y * 0) = _
    rwa [mul_zero]
  · intro d d0 d1
    have narrow : Icc 0 d ⊆ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (by norm_num) d1
    have cl : Continuous l :=
      continuous_fst.prodMk ((ca.comp continuous_fst).mul continuous_snd)
    refine ⟨(f ∘ l) '' (L ×ˢ Icc 0 d), (kL.prod isCompact_Icc).image_of_continuousOn ?_, ?_⟩
    · intro x hx
      exact ((sub (lv (x := x) hx.1 (narrow hx.2))).1.1.continuous.comp
          cl.continuousAt).continuousWithinAt
    intro x posx
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      rw [comp_apply, (sub (lv (x := (y, t)) hy (narrow ht))).1.2.2.1] at posx
      have ay : 0 < a y :=
        pos_of_mul_pos_left (show 0 < a y * t from posx) ht.1
      exact ⟨(⟨y, ay⟩, t), ⟨trivial, (mul_pos_iff_of_pos_left ay).mp posx, ht.2⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨_, ht⟩, rfl⟩
      exact ⟨(e y, t), ⟨pl y.2, ht.1.le, ht.2⟩, rfl⟩

variable {c : Frame D} {f : D.X × ℝ → A.X} {X : Manifold.Collars.OrientedManifold 3} {i : X.X → A.X}

private def embPos (D : OpenManifold 2) : D.X × OpenUnit → D.X × ℝ :=
  Prod.map id Subtype.val

private lemma regPos (x) :
    LocalDiffeoAt (D.prod openUnitInterval) (D.prod R) (embPos D) x :=
  localDiffeoAt_id.prod (show LocalDiffeoAt openUnitInterval R _
      _ from Manifold.Orientation.positive_pos_val.regular _)

private lemma inPos (x) : (embPos D x).2 ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_trans (by norm_num) x.2.2.1.le, x.2.2.2.le⟩

lemma AdaptedCollar.inducedChart [T2Space A.X] (g : AdaptedCollar b h u c f)
    (hi : ∀ x, LocalDiffeoAt X.toOpenManifold A i x)
    (inj : Injective i) (ri : range i = {x | x ∈ u ∧ 0 < h x}) :
    ∃ e : Manifold.Collars.InteriorCuts.OpenCollar D X, ∀ x, i (e.innerCollar x) = f (x.1, x.2.val) := by
  have lift (x) : f (embPos D x) ∈ range i := by
    rw [ri]
    obtain ⟨_, m, pos, _⟩ := g.local_at _ (inPos x)
    exact ⟨m, pos.mpr x.2.2.1⟩
  choose r er using lift
  refine ⟨⟨r, ?_, ?_, ?_⟩, er⟩
  · intro x y eq
    have e := g.inj (inPos x) (inPos y) (by rw [← er, ← er, eq])
    exact (injective_id.prodMap Subtype.val_injective) e
  · intro x
    have h : LocalDiffeoAt (D.prod openUnitInterval) A (i ∘ r) x := by
      rw [show i ∘ r = f ∘ embPos D from funext er]
      exact (g.local_at _ (inPos x)).1.comp (regPos x)
    have iv := hi (r x)
    have ivh : LocalDiffeoAt A X.toOpenManifold iv.inv ((i ∘ r) x) := iv.localDiffeoAt_inv
    exact (LocalDiffeoAt.comp (A := D.prod openUnitInterval) (f := i ∘ r) (x := x) ivh h).congr
      (f' := r)
      (by
        filter_upwards [h.continuous.eventually iv.right] with y eq
        exact inj eq)
  · intro d
    obtain ⟨L, kL, sL⟩ := g.proper d d.2.1 d.2.2.le
    have mem x : i x ∈ L ↔ _ := sL _ (by
      have m := mem_range_self (f := i) x
      rw [ri] at m
      exact m.2)
    have eq : r '' {x | x.2.val ≤ d.val} = i ⁻¹' L := by
      ext x
      rw [mem_preimage, mem]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨embPos D y, ⟨trivial, y.2.2.1, hy⟩, (er y).symm⟩
      · rintro ⟨⟨y, t⟩, ⟨_, pos, le⟩, e⟩
        exact ⟨(y, ⟨t, pos, le.trans_lt d.2.2⟩), le, inj ((er _).trans e)⟩
    rw [eq]
    exact kL.isClosed.preimage (continuous_iff_continuousAt.mpr fun x => (hi x).continuous)

lemma AdaptedCollar.collared (g : AdaptedCollar b h u c f)
    (hi : ∀ x, LocalDiffeoAt X.toOpenManifold A i x)
    (e : Manifold.Collars.InteriorCuts.OpenCollar D X) (he : ∀ x, i (e.innerCollar x) = f (x.1, x.2.val)) :
    Collared e.collaredPiece (pullFrame X.toOpenManifold i b) c := by
  refine ⟨⟨1/2, by constructor <;> norm_num⟩, fun x _ => ?_⟩
  show pullFrame (D.prod openUnitInterval) e.cell.manifold.innerCollar
    (pullFrame X.toOpenManifold i b) x =
    pullFrame (D.prod openUnitInterval) Prod.fst c x
  have re : LocalDiffeoAt (D.prod openUnitInterval) X.toOpenManifold e.innerCollar x := e.regular _
  obtain ⟨rf, _, _, tag⟩ := g.local_at _ (inPos x)
  rw [e.innerCollar_cell, re.smoothAt.pullFrame_comp (hi _).smoothAt,
    show i ∘ e.innerCollar = f ∘ embPos D from funext he,
    ← (regPos x).smoothAt.pullFrame_comp rf.smoothAt, pullFrame_mono tag, (regPos x).smoothAt.pullFrame_comp smoothAt_fst]
  rfl

lemma AdaptedCollar.bound (g : AdaptedCollar b h u c f)
    (k : IsCompact (supportedHalf b h u))
    (hi : ∀ x, LocalDiffeoAt X.toOpenManifold A i x)
    (inj : Injective i) (ri : range i = {x | x ∈ u ∧ 0 < h x})
    (e : Manifold.Collars.InteriorCuts.OpenCollar D X) (he : ∀ x, i (e.innerCollar x) = f (x.1, x.2.val)) :
    ∃ K, IsCompact K ∧ e.interiorInclusion '' TangleCategory.support (pullFrame X.toOpenManifold i b) ⊆ K := by
  let v : Set (D.X × ℝ) := Prod.snd ⁻¹' Ioo (-(1/2)) (1/2)
  have lt : (1:ℝ)/2 < 1 := by norm_num
  have narrow {z} (m : z ∈ v) : z.2 ∈ Icc (-1 : ℝ) 1 :=
    ⟨(neg_le_neg lt.le).trans m.1.le, m.2.le.trans lt.le⟩
  have o : IsOpen (f '' v) :=
    LocalDiffeoAt.isOpen_image (A := D.prod R) (B := A) v
      (isOpen_Ioo.preimage continuous_snd) (fun _ m => (g.local_at _ (narrow m)).1)
  let L := supportedHalf b h u \ f '' v
  have li : L ⊆ range i := by
    rintro x ⟨⟨m, nonneg, bx⟩, nf⟩
    rw [ri]
    refine ⟨m, nonneg.lt_of_ne' (fun z => nf ?_)⟩
    obtain ⟨⟨y, _⟩, ⟨_, rfl⟩, eq⟩ := g.covers ⟨m, z, bx⟩
    exact ⟨_, show (0 : ℝ) ∈ Ioo _ _ by constructor <;> norm_num, eq⟩
  have emb := SmoothStructure.LocalDiffeo.isOpenEmbedding (A := X.atlas) (B := A.atlas) hi inj
  have KL : IsCompact (e.interiorInclusion '' (i ⁻¹' L)) := by
    refine IsCompact.image ?_ e.interiorInclusion_embedding.continuous
    rw [emb.isEmbedding.isCompact_iff, image_preimage_eq_of_subset li]
    exact k.diff o
  let P := {t : Half | t.val ≤ 1/2}
  have KP : IsCompact P := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have eq : Subtype.val '' P = Icc (0 : ℝ) (1/2) := by
      apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩; exact ⟨t.2.1, ht⟩
      · rintro t ⟨ht, l⟩
        exact ⟨⟨_, ht, l.trans_lt lt⟩, l, rfl⟩
    rw [eq]
    exact isCompact_Icc
  refine ⟨_, KL.union ((g.compact.prod KP).image e.collar_embedding.continuous), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have ix := mem_range_self (f := i) x
  rw [ri] at ix
  have bi := (hi x).supp_iff.mp hx
  by_cases m : i x ∈ f '' v
  swap
  · exact .inl ⟨x, ⟨⟨ix.1, ix.2.le, bi⟩, m⟩, rfl⟩
  obtain ⟨⟨y, t⟩, mt, fy⟩ := m
  obtain ⟨hf, _, pos, tag⟩ := g.local_at _ (narrow mt)
  let z : D.X × OpenUnit := (y, ⟨t, pos.mp (by rw [fy]; exact ix.2), mt.2.trans lt⟩)
  have eq : e.innerCollar z = x := inj ((he z).trans fy)
  refine .inr ⟨Manifold.Collars.InteriorCuts.OpenCollar.inc z, ⟨?_, mt.2.le⟩, (e.deep z).trans (congrArg _ eq)⟩
  change c y ≠ 0
  have mb : pullFrame (D.prod R) f b (y, t) ≠ 0 := hf.supp_iff.mpr (by rw [fy]; exact bi)
  intro n
  apply mb
  rw [tag, pullFrame_fst]
  dsimp only
  rw [n]
  rfl

end

theorem exists_collaredCut :
  ∀ (A : OpenManifold 3) [T2Space A.X] (b : Frame A) (h : A.X → ℝ) (u : Set A.X)
    (X : Manifold.Collars.OrientedManifold 3) (i : X.X → A.X),
    (∀ x, RegularFrameAt A b x) → Continuous h → TransverseBoundary A b h → IsOpen u →
    IsCompact {x | x ∈ u ∧ 0 ≤ h x ∧ x ∈ TangleCategory.support b} →
    (∀ x, LocalDiffeoAt X.toOpenManifold A i x) → Injective i →
    range i = {x | x ∈ u ∧ 0 < h x} →
    ∃ (D : OpenManifold 2) (c : Manifold.Collars.InteriorCuts.OpenCollar D X)
      (p : BoundaryPoints c.collaredPiece) (t : Tangle c.collaredPiece p),
        pullFrame X.toOpenManifold i b = t.w := by
  intro A _ b h u X i nice ch s o k hi inj ri
  obtain ⟨D, c, f, g⟩ := adaptedCollar ch s k o
  obtain ⟨e, he⟩ := g.inducedChart hi inj ri
  obtain ⟨p, eq⟩ := mk_spot g.nice g.compact
  have cl : Collared e.collaredPiece (pullFrame X.toOpenManifold i b) p.w := by
    rw [eq]
    exact g.collared hi e he
  exact ⟨D, e, p, ofRegularFrameAt (fun x => (hi x).pull (nice _)) cl
    (g.bound k hi inj ri e he), rfl⟩

variable {M : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}
variable {w : Frame M.inside.toOpenManifold}

abbrev cylinderOf (U : Manifold.Collars.OrientedManifold 2) := U.toOpenManifold.prod R

def liftedChart (c : AnnularChart U M) : (cylinderOf U).X → M.inside.X :=
  c.f ∘ Prod.map id spin

lemma liftedChart_here (c : AnnularChart U M) (x) :
    LocalDiffeoAt (cylinderOf U) M.inside.toOpenManifold (liftedChart c) x :=
  (annularChart_here c _).comp (localDiffeoAt_id.prod (spin_here x.2))

lemma collaredStrip_of_transverseBoundary (c : AnnularChart U M) (s : RegularFrame M w)
    {h : U.X → ℝ} (ch : Continuous h) (kh : IsCompact {x | 0 ≤ h x})
    (shore : TransverseBoundary (cylinderOf U) (pullFrame (cylinderOf U) (liftedChart c) w)
        (h ∘ Prod.fst))
    {p : Manifold.Collars.OrientedEmbedding V U} (rp : range p.f = {x | 0 < h x}) (slimV : LowCohomologyVanishes V.cylinder)
    {k : Interval} (hk : k.Short)
    (off : ∀ x, 0 ≤ h x → w (liftedChart c (x, k.lo)) = 0 ∧ w (liftedChart c (x, k.hi)) = 0) :
    (c.pre p).CollaredStrip w k := by
  let b := pullFrame (cylinderOf U) (liftedChart c) w
  have nice x : RegularFrameAt (cylinderOf U) b x := (liftedChart_here c x).pull (s _)
  have cl : IsClosed (TangleCategory.support b) :=
    isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x => (nice x).off)
  let zone := {z : U.X × ℝ | z.2 ∈ k.openBall}
  have o : IsOpen zone := (k.openBall_real.symm ▸ isOpen_Ioo : IsOpen k.openBall).preimage
    continuous_snd
  have compact : IsCompact {z | z ∈ zone ∧ 0 ≤ h z.1 ∧ z ∈ TangleCategory.support b} := by
    suffices {z | z ∈ zone ∧ 0 ≤ h z.1 ∧ z ∈ TangleCategory.support b} =
        ({x | 0 ≤ h x} ×ˢ Icc k.lo k.hi) ∩ TangleCategory.support b by
      rw [this]
      exact (kh.prod isCompact_Icc).inter_right cl
    unfold zone
    rw [k.openBall_real]
    refine Subset.antisymm (fun _ hz =>
      ⟨⟨hz.2.1, hz.1.1.le, hz.1.2.le⟩, hz.2.2⟩) ?_
    rintro ⟨x, y⟩ ⟨⟨hx, l, r⟩, hb⟩
    have m := (liftedChart_here c (x, y)).supp_iff.mp hb
    refine ⟨⟨l.lt_of_ne ?_, r.lt_of_ne ?_⟩, hx, hb⟩
    · rintro (rfl : k.lo = y)
      exact m (off x hx).1
    rintro (rfl : y = k.hi)
    exact m (off x hx).2
  let i := Prod.map p.f (k.f ∘ fun z : Band => z.val)
  have hi (x) : LocalDiffeoAt V.cylinder.inside.toOpenManifold (cylinderOf U) i x :=
    (place_here p _).prod (show LocalDiffeoAt openBand R _ x.2 from
      (Manifold.Orientation.positive_band_val.comp k.positive).regular _)
  have inj : Injective i := p.inj.prodMap (k.inj.comp Subtype.val_injective)
  have ri : range i = {z | z ∈ zone ∧ 0 < h z.1} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      have m : p.f x ∈ {x | 0 < h x} := rp ▸ mem_range_self x
      exact ⟨k.band_mem y, m⟩
    rintro ⟨x, y⟩ ⟨hy, hx⟩
    obtain ⟨v,rfl⟩ : x ∈ range p.f := by rw [rp]; exact hx
    refine ⟨(v, ⟨(k⁻¹).f y, abs_lt.mp ((Real.norm_eq_abs _).symm.trans_lt hy)⟩), Prod.ext rfl ?_⟩
    change k.f ((k⁻¹).f y) = y
    rw [← Interval.mul_f, mul_inv_cancel, Interval.one_f]
  have : T2Space (cylinderOf U).X := inferInstanceAs (T2Space (U.X × ℝ))
  obtain ⟨_, cool, d, t, e⟩ :=
    exists_collaredCut (cylinderOf U) b (h ∘ Prod.fst) zone V.cylinder.inside i
      nice (ch.comp continuous_fst) shore o compact hi inj ri
  refine ⟨cool.collaredPiece, .refl _, d, t, (c.pre p).slot k, slimV, surjective_id, rfl, ?_⟩
  refine Eq.trans ?_ e
  have slot : ((c.pre p).slot k).f = liftedChart c ∘ i := funext ((c.pre p).slot_f hk)
  rw [slot]
  exact funext fun x => ((hi x).smoothAt.pullFrame_comp (liftedChart_here c _).smoothAt w).symm

theorem exists_collaredGap (c : AnnularChart U M) (s : RegularFrame M w)
    {K : Set U.X} {u : Opens U.X} {i : Interval}
    (k : IsCompact K) (thin : Dense Kᶜ) (sub : K ⊆ u) (dry : c.RelativelyCompactGap w
        (openInclusion U u) i) :
    ∃ v : Opens U.X, K ⊆ v ∧ (c.pre (openInclusion U v)).CollaredGap w i := by
  obtain ⟨D, cl, dis, mark⟩ := regularCut thin
  obtain ⟨f, sf, _, bot, top⟩ := bump U.toOpenManifold (u.isOpen.isClosed_compl.union cl)
    k.isClosed (disjoint_left.mpr fun _ h hx =>
      h.elim (fun n => n (sub hx)) (fun m => disjoint_left.mp dis m hx))
  have sb x := (liftedChart_here c x).pull (s _)
  have : SecondCountableTopology (cylinderOf U).X :=
    inferInstanceAs (SecondCountableTopology (U.X × ℝ))
  have sh := generic_transverseBoundary sb (f ∘ Prod.fst)
    (fun x => (smoothAt_fst (z := x) (A := U.toOpenManifold) (B := R)).comp_smoothMap (sf _))
  obtain ⟨t, shore, ht⟩ := ((haarAE_frequently sh (1/2)).and_eventually
    (isOpen_Ioo.eventually_mem (show (1:ℝ)/2 ∈ Ioo 0 1 by constructor <;> norm_num))).exists
  let h := fun x => f x - t
  have cf : Continuous (f : U.X → ℝ) := continuous_iff_continuousAt.mpr fun x => (sf x).continuous
  have ch : Continuous h := cf.sub continuous_const
  have stays x (hx : 0 ≤ h x) : x ∈ u ∧ x ∉ D := by
    have n : f x ≠ 0 := (ht.1.trans_le (sub_nonneg.mp hx)).ne'
    exact ⟨by_contradiction fun hx => n (bot.self_of_nhdsSet (.inl hx)),
      fun hx => n (bot.self_of_nhdsSet (.inr hx))⟩
  have in_cl : {x | 0 ≤ h x} ⊆ closure (range (openInclusion U u).f) :=
    fun x hx => subset_closure ⟨⟨_, (stays x hx).1⟩, rfl⟩
  have kh : IsCompact {x | 0 ≤ h x} :=
    dry.compact.of_isClosed_subset (isClosed_le continuous_const ch) in_cl
  let v : Opens U.X := ⟨_, isOpen_lt (continuous_const (y := 0)) ch⟩
  let p := openInclusion U v
  have rp : range p.f = {x | 0 < h x} := Subtype.range_val
  have slimV : LowCohomologyVanishes (openPart U v).cylinder := lowCohomologyVanishes p (by
    intro x
    obtain ⟨y, hy, dy⟩ := mark x
    rw [rp]
    exact ⟨y, hy, fun (pos : 0 < h y) => (stays y pos.le).2 dy⟩)
  have kv : K ⊆ v := by
    intro x hx
    exact sub_pos.mpr (ht.2.trans_eq (top.self_of_nhdsSet hx).symm)
  refine ⟨v, kv, dry.short, ?_, slimV, ?_⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    change w (((c.pre p).slot i).f (x, y)) = _
    rw [AnnularChart.slot_f _ dry.short]
    have hx : 0 < h (p.f x) := x.2
    have hy := i.band_mem y
    rw [i.openBall_real] at hy
    exact dry.off _ (in_cl hx.le) _ ⟨hy.1.le, hy.2.le⟩
  intro j hj lo hi
  refine collaredStrip_of_transverseBoundary c s ch kh shore rp slimV hj ?_
  rw [i.openBall_real] at lo hi
  intro x hx
  have l := dry.off _ (in_cl hx) _ ⟨lo.1.le, lo.2.le⟩
  have e : spin (j.lo + 1) = spin j.lo := by simpa using Manifold.PlanarIsotopy.spin_z j.lo 1
  rw [e] at l
  exact ⟨l, dry.off _ (in_cl hx) _ ⟨hi.1.le, hi.2.le⟩⟩

end Sweep.GapPerturbation

namespace Sweep

theorem gapExistence : GapExistence where
  dense := GapPerturbation.dense
  loopFamily c _ _ d := GapPerturbation.loopFamily c d
  based c _ _ _ g s := GapPerturbation.based c s (GapPerturbation.exists_collaredGap c s) g
  unique {_ _ _ _} _ {c} _ _ _ s :=
    GapPerturbation.unique s (GapPerturbation.admitsPerturbation c s)

end Sweep

end

end OAI.Geometry.ExoticSphere
