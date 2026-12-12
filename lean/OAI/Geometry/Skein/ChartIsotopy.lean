import OAI.Geometry.Skein.ParallelTori

/-!
A finite family of disjoint moving charts extends near a compact set to an ambient isotopy. Adapted
normal coordinates specialize the result to framed tori.
-/

namespace OAI.Geometry.Skein.ChartIsotopy

noncomputable section

open scoped ContDiff _root_.Topology _root_.Manifold Function Classical
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

variable {S : Ambient}
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {V K : Set M} {A : Set S.X}
    {b : ChartFamily S E M V}

lemma eventually_image_subset (hk : IsCompact K) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y]
    (f : X → M → Y) {s : Set Y} {t : X} (o : IsOpen s) (h : f t '' K ⊆ s)
    (e : ∀ x ∈ K, ContinuousAt (uncurry f) (t, x)) : ∀ᶠ u in 𝓝 t, f u '' K ⊆ s := by
  let U := interior (uncurry f ⁻¹' s)
  have j : ({t} : Set X)×ˢ K ⊆ U := by
    rintro ⟨w, x⟩ ⟨(m : w = t), g⟩; subst w; exact mem_interior_iff_mem_nhds.mpr ((e x g) (o.mem_nhds (show uncurry f (t, x) ∈ s from h (mem_image_of_mem _ g))))
  obtain ⟨L, P, m, _, a, d, y⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior j
  filter_upwards [m.mem_nhds (a rfl)] with w hw x hx
  obtain ⟨k, g, rfl⟩ := hx; exact @interior_subset (X×M) _ _ (w, k) (y ⟨hw, d g⟩)
-- Shift also with support. starting K.
private lemma eventually_exists_extension (t : ℝ) (o : IsOpen A) (k : IsCompact K) (e : K ⊆ V)
    (s : b.chart t '' K ⊆ A) : ∀ᶠ u in 𝓝 t, ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ ∀ x ∈ K,
      m.chart ∘ b.chart t =ᶠ[𝓝 x] b.chart u := by
  let U := A ∩ (b.chart t '' V)
  let P := b.chart t '' K
  have p : IsClosed P :=
    (k.image_of_continuousOn ((b.chart t).continuousOn.mono (e.trans (b.subset_source _)))).isClosed
  obtain ⟨ρ, r, _, w, f⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) (o.inter (b.target t)).isClosed_compl p
    (Set.disjoint_left.mpr fun _ a j => a (And.intro (s j) (image_mono e j)))
  have l (x : S.X) (d : x ∉ b.chart t '' V) : ∀ᶠ y in 𝓝 x, ρ y = 0 := w x (by rintro ⟨_, i⟩; contradiction)
  have E := @FamilyInverse.exists_local_route S (b.near t ρ) t
  filter_upwards [E (fun _ => Eventually.of_forall (b.near_sm r l))
      (fun _ => b.near_id t _ (Or.inl rfl))] with u y
  obtain ⟨γ, a, m⟩ := y
  refine ⟨γ.step 1, SmoothFamily.isotopicIn a (fun x i => ?_), ?_⟩
  · filter_upwards [w x (by rintro ⟨b, _⟩; contradiction)] with y j v
    rw [m]; exact b.near_id _ _ (Or.inr j)
  intro x hx
  have hy : b.chart t x ∈ P := mem_image_of_mem _ hx
  filter_upwards [(b.chart t).continuousAt (b.subset_source t (e hx))|>.eventually (f _ hy),
      b.isOpen.mem_nhds (e hx)] with y l q
  change (γ.step 1).f (b.chart t y) = b.chart u y
  simp only [m, smoothInterpolate_one, ChartFamily.near, ite_eq_left (mem_image_of_mem _ q), l,
      towards, (b.chart t).symm_apply_apply (b.subset_source t q)]
  ring_nf

variable {I : Type} {V : I→Set M} (B : ∀ i, ChartFamily S E M (V i))
    {t s r : ℝ}

def TransportsGerms (t s : ℝ) (K : Set M) (m : PositiveDiffeomorph S) (i : I) :=
  ∀ x ∈ K, m.chart ∘ (B i).chart t =ᶠ[𝓝 x] (B i).chart s

private abbrev JointlyIsotopic (t s : ℝ) (A : Set S.X) (K : Set M) :=
  ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ ∀ i, TransportsGerms B t s K m i

variable (k : IsCompact K) (o : IsOpen A)
    (e : ∀ i, K ⊆ V i)
    (P : ∀ (t : ℝ) i, (B i).chart t '' K ⊆ A) (D : ∀ t,
        Pairwise (Disjoint on fun i => (B i).chart t '' K))
    {m n : PositiveDiffeomorph S}

lemma TransportsGerms.symm {i} (g : TransportsGerms B t s K m i) :
    TransportsGerms B s t K m.symm i :=
  fun x v => (g x v).mono (fun _ (d : m.f _ = _) => (congrArg m.f.symm d.symm).trans
      (m.f.symm_apply_apply _))

lemma TransportsGerms.trans {i} (h : TransportsGerms B t s K m i)
    (g : TransportsGerms B s r K n i) :
    TransportsGerms B t r K (m.trans n) i :=
  fun x i => ((h _ i).fun_comp (n.chart : S.X→S.X)).trans (g x i)

lemma TransportsGerms.refl (u : ℝ) {i} : TransportsGerms B u u K (PositiveDiffeomorph.refl S) i :=
  fun _ _ => EventuallyEq.rfl

variable {B}

lemma TransportsGerms.symm' {i} (g : TransportsGerms B t s K m i) :
    TransportsGerms B s t K m.symm i :=
  TransportsGerms.symm B g

lemma TransportsGerms.trans' {i} (h : TransportsGerms B t s K m i)
    (g : TransportsGerms B s r K n i) :
    TransportsGerms B t r K (m.trans n) i :=
  TransportsGerms.trans B h g

include e in
lemma transportsGerms_of_disjoint {i t} (tA : Disjoint A ((B i).chart t '' K))
    (z : m.SupportedIn A) :
    TransportsGerms B t t K m i := fun x a =>
  ((B i).chart t).continuousAt ((B i).subset_source t (e i a)) |>.eventually
    (z ((B i).chart t x) (fun j => (Set.disjoint_left.mp tA) j (mem_image_of_mem _ a)))

variable [fI : Finite I]
include o k e P D fI
private lemma eventually_can_move_one (i : I) (t : ℝ) : ∀ᶠ s in 𝓝 t, ∃ m : PositiveDiffeomorph S,
    m.IsotopicIn A ∧ TransportsGerms B t s K m i ∧ ∀ j ≠ i, TransportsGerms B t t K m j ∧
      TransportsGerms B s s K m j := by
  have h :=
    fun i : I => (k.image_of_continuousOn (((B i).chart t).continuousOn.mono
          ((e i).trans ((B i).subset_source t))))
  let L := ⋃ g : {j // j ≠ i}, (B g.val).chart t '' K
  have l : IsCompact L := isCompact_iUnion fun g => h g.val
  obtain ⟨U, W, v, w, k₁, k₂, f⟩ :=
    SeparatedNhds.of_isCompact_isCompact (h i) l (Set.disjoint_left.mpr (by
    intro x hx y; obtain ⟨j, g⟩ := mem_iUnion.mp y; exact Set.disjoint_left.mp (D t j.prop) g hx))
  have d (j : {j // j ≠ i}) : ∀ᶠ s in 𝓝 t, (B j.val).chart s '' K ⊆ W :=
    eventually_image_subset k (fun s x => (B j.val).chart s x) w
      ((subset_iUnion_of_subset j Subset.rfl).trans k₂) fun x m => ((B j.val).smooth t x
        (e _ m)).continuousAt
  filter_upwards [eventually_exists_extension t (v.inter o) k (e i) (subset_inter k₁ (P t i)),
      eventually_all.mpr d] with s f' w'
  obtain ⟨m, j₁, j₂⟩ := f'; refine ⟨m, j₁.mono inter_subset_right, j₂, fun j p => ⟨transportsGerms_of_disjoint e ?_ j₁.within, transportsGerms_of_disjoint e ?_ j₁.within⟩⟩
  · exact f.mono inter_subset_left ((subset_iUnion_of_subset (⟨j, p⟩ : {j//j ≠ i}) Subset.rfl).trans
        k₂)
  exact f.mono inter_subset_left (w' ⟨j, p⟩)

private lemma eventually_jointlyIsotopic (t : ℝ) : ∀ᶠ s in 𝓝 t, JointlyIsotopic B t s A K := by
  filter_upwards [eventually_all.mpr (fun i => eventually_can_move_one k o e P D i t)] with s h
  have g (v : Finset I) :
      ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ ∀ j, (j ∈ v → TransportsGerms B t s K m j) ∧
        (j ∉ v → TransportsGerms B t t K m j ∧ TransportsGerms B s s K m j) := by
    induction v using Finset.induction with
    | empty=> exact ⟨PositiveDiffeomorph.refl S,PositiveDiffeomorph.isotopicIn_refl,fun j=> ⟨fun y=> (Finset.notMem_empty j y).elim,fun _=> ⟨TransportsGerms.refl B t,TransportsGerms.refl B s⟩⟩⟩
    | insert i _ u g=>
      obtain ⟨n, e, z⟩ := g; obtain ⟨m, q, r, f⟩ := h i
      refine ⟨n.trans m, e.trans q, fun j => ?_⟩
      constructor
      · intro p
        rcases Finset.mem_insert.mp p with a | a
        · subst j; exact ((z i).2 u).1.trans' r
        exact ((z j).1 a).trans' ((f j (fun h => u (h ▸ a))).2)
      intro p
      have ⟨x, y⟩ := (z j).2 (fun r => p (Finset.mem_insert_of_mem r))
      have ⟨d, w⟩ := f j (fun r => p (r ▸ Finset.mem_insert_self ..))
      exact ⟨x.trans' d, y.trans' w⟩
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨m, d, f⟩ := g Finset.univ
  exact ⟨m, d, fun i => (f i).1 (Finset.mem_univ _)⟩

theorem exists_ambient_isotopy (t s : ℝ) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ ∀ (i : I) x, x ∈ K → m.f ∘
      (B i).chart t =ᶠ[𝓝 x] (B i).chart s := by
  let H := {u | JointlyIsotopic B t u A K}; have f {y z} (i : y∈H) (h:JointlyIsotopic B y z A K) : z∈ H :=
    let ⟨m, r, p⟩ := i; let ⟨n, w, e⟩ := h; ⟨m.trans n, r.trans w, fun x => (p x).trans' (e x)⟩
  have a : IsClopen H := by
    refine ⟨isOpen_compl_iff.mp ?_, isOpen_iff_mem_nhds.mpr
        (fun u i => (eventually_jointlyIsotopic k o e P D u).mono (fun _ => f i))⟩
    apply isOpen_iff_mem_nhds.mpr; intro y d
    filter_upwards [eventually_jointlyIsotopic k o e P D y] with x hx hx'
    obtain ⟨m, r, g⟩ := hx; exact d (f hx' ⟨m.symm, r.symm, fun i => (g i).symm'⟩)
  exact (Set.mem_of_subset_of_mem (a.eq_univ ⟨t,
          (eventually_jointlyIsotopic k o e P D t).self_of_nhds⟩).ge trivial : s ∈ H)

end

end OAI.Geometry.Skein.ChartIsotopy

namespace OAI.Geometry.Skein.ChartIsotopy

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function Classical
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut Isotopy Isotopy.ParallelTori

section record
variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]
  {c : ParallelTori.TubeChart X}

abbrev affineNormalMap (a : FramedSlice c) : TorusTube→TorusTube :=
  fun x => (x.1, a.center + a.frame x.2)
local notation "Iu"=> 𝓘(ℝ,TubeModel)
local notation "Is"=> ModelWithCorners.prod 𝓘(ℝ,TorusModel) (𝓡 2)

def affineNormalDiffeomorph (a : FramedSlice c) : Diffeomorph Iu Iu TorusTube TorusTube ∞ where
  toFun := affineNormalMap a
  invFun x := (x.1, a.frame.symm (x.2-a.center))
  left_inv x := by simp
  right_inv x := by simp only [affineNormalMap,ContinuousLinearEquiv.apply_symm_apply]; rw [add_sub_cancel]
  contMDiff_toFun := by
    have i : ContMDiff Is Is ∞ (affineNormalMap a) := contMDiff_fst.prodMk (contMDiff_const.add (a.frame.contDiff.contMDiff.comp contMDiff_snd)); rw [← modelWithCornersSelf_prod] at i; exact i
  contMDiff_invFun := by
    have i : ContMDiff Is Is ∞ (fun x : TorusTube => (x.1, a.frame.symm (x.2-a.center))) := contMDiff_fst.prodMk (a.frame.symm.contDiff.contMDiff.comp (contMDiff_snd.sub contMDiff_const)); rw [← modelWithCornersSelf_prod] at i; exact i

def adaptedChart (a : FramedSlice c) : ParallelTori.TubeChart X :=
  (affineNormalDiffeomorph a).toPartialDiffeomorph.trans c

lemma zero_mem_source (p : FramedSlice c) (z : Torus) : (z, 0) ∈ (adaptedChart p).source := by
  refine ⟨trivial, ?_⟩; change affineNormalMap p _ ∈ c.source; simpa [affineNormalMap] using p.mem_source z

lemma affineNormalMap_zero (p : FramedSlice c) (z : Torus) :
    affineNormalMap p (z, 0) = (z, p.center) := by
  simp [affineNormalMap]

lemma adaptedChart_zero (p : FramedSlice c) (z : Torus) : adaptedChart p (z, 0) = p.param z :=
  congrArg c (affineNormalMap_zero ..)

abbrev zeroSection := (univ×ˢ {0} : Set TorusTube)

lemma image_zeroSection (p : FramedSlice c) : adaptedChart p '' zeroSection = p.sheet.support := by
  rw [p.support_eq_range]; ext x; constructor
  · rintro ⟨⟨z, u⟩, ⟨_, (h : u = 0)⟩, rfl⟩; subst u; exact ⟨z, (adaptedChart_zero ..).symm⟩
  rintro ⟨z, rfl⟩; exact ⟨(z, 0), ⟨trivial, rfl⟩, adaptedChart_zero ..⟩

lemma frame_tangent_adaptedChart (p : FramedSlice c) (z : Torus) (x : TubeModel) :
    p.sheet.frame (p.param z) ((adaptedChart p).tangent (z, 0) x) = x.2 := by
  let f := (affineNormalDiffeomorph p).toPartialDiffeomorph
  let q := (z, (0 : Euclidean 2)); let n (x) := p.center+p.frame x
  rw [adaptedChart, f.tangent_trans (ψ := c) (zero_mem_source p z), ContinuousLinearMap.comp_apply]
  rw [show c.tangent ((affineNormalDiffeomorph p).toPartialDiffeomorph q) =
      c.tangent (z, p.center) from congrArg _ (affineNormalMap_zero ..), p.frame_apply]
  have e :=
    normal_component (g := (affineNormalDiffeomorph p)) (f := n)
      ((affineNormalDiffeomorph p).isLocalDiffeomorph.contMDiff.contMDiffAt.mdifferentiableAt
        (by simp) (x := q))
    ((contDiff_const.add p.frame.contDiff).contDiffAt) (p := q) (EventuallyEq.rfl) x
  rw [(p.frame.hasFDerivAt.const_add p.center).fderiv] at e
  exact (congrArg p.frame.symm e).trans (p.frame.symm_apply_apply x.2)

structure SmoothMotion (p : ℝ → FramedSlice c) : Prop where
  smooth_center : ContDiff ℝ ∞ (fun t => (p t).center)
  smooth_frame : ContDiff ℝ ∞ (fun t => (p t).frame.toContinuousLinearMap)
  eq_start : ∀ t, t ≤ 0 → p t = p 0
  eq_end : ∀ t, 1 ≤ t → p t = p 1

lemma SmoothMotion.smooth_affineNormalMap {p : ℝ → FramedSlice c} (d : SmoothMotion p) :
    ContMDiff (TimeProductModel TubeModel) Iu ∞ (fun x : ℝ×TorusTube => affineNormalMap
        (p x.1) x.2) := by
  have i : ContMDiff (𝓘(ℝ, ℝ).prod Is) Is ∞ (fun x : ℝ×TorusTube => affineNormalMap (p x.1) x.2) :=
    contMDiff_snd.fst.prodMk ((d.smooth_center.contMDiff.comp contMDiff_fst).add ((d.smooth_frame.contMDiff.comp contMDiff_fst).clm_apply contMDiff_snd.snd))
  rw [← modelWithCornersSelf_prod (F := NormalPlane)] at i; exact i

lemma SmoothMotion.exists_common_source {p : ℝ → FramedSlice c} (d : SmoothMotion p) :
    ∃ V, IsOpen V ∧ zeroSection ⊆ V ∧ ∀ t, V ⊆ (adaptedChart (p t)).source := by
  let T : Set (ℝ×TorusTube) := {x | affineNormalMap (p x.1) x.2∈ c.source}; have a:IsOpen T:= c.open_source.preimage d.smooth_affineNormalMap.continuous
  have ts : Icc (0:ℝ) 1 ×ˢ zeroSection⊆ T := by rintro ⟨s,z,u⟩ ⟨_,_,(h:u=0)⟩; subst u; exact (zero_mem_source (p s) z).2
  obtain ⟨P, V, _, v, m, n, t⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_univ.prod isCompact_singleton) a ts
  have l (i : ℝ) (e : i ∈ Icc (0 : ℝ) 1) : V ⊆ (adaptedChart (p i)).source :=
    fun x g => ⟨trivial, t (a := (i, x)) (And.intro (m e) g)⟩
  refine ⟨V,v,n,fun s=>?_⟩; rcases le_total 0 s with r|r; rcases le_total s 1 with f|f; apply l s ⟨r,f⟩
  rw [d.eq_end s f]; exact l 1 (by simp)
  rw [d.eq_start s r]; exact l 0 (by simp)

end record

variable {S : Ambient}
    {I : Type} {c : I→ParallelTori.TubeChart S.X} {p : (i : I)→ℝ→FramedSlice (c i)}

lemma exists_isotopy_tori [Finite I] {A : Set S.X}
    (o : IsOpen A) (h : ∀ i, SmoothMotion (p i)) (e : ∀ i t, (p i t).sheet.support ⊆ A)
    (d : ∀ t, Pairwise (Disjoint on fun i => (p i t).sheet.support)) (t s : ℝ) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ ∀ i, (p i t).sheet.pushforward m.chart =
      (p i s).sheet := by
  choose V Vₒ v v' using fun i => (h i).exists_common_source
  let b (i : I) : ChartFamily S TubeModel TorusTube (V i) := {
    chart t := adaptedChart (p i t), subset_source := v' i, isOpen := Vₒ i, smooth := fun u x a =>
      (contMDiffAt _ (((v' i u) a).2)).comp (f := fun r : ℝ×TorusTube => affineNormalMap (p i r.1) r.2) (u, x) (SmoothMotion.smooth_affineNormalMap (h i) (u, x)) }
  have k i t : (b i).chart t '' zeroSection = (p i t).sheet.support := image_zeroSection _
  obtain ⟨m, v', g⟩ := exists_ambient_isotopy (B := b) (isCompact_univ.prod isCompact_singleton) o v
    (fun t i => k i t ▸ e i t) (fun t => by unfold onFun; simp_rw [k]; exact d t) t s
  refine ⟨m, v', fun i => ?_⟩; let y := p i s; let w := p i t
  have he (z : Torus) : m.chart (w.param z) = y.param z :=
    (show m.chart (w.param z) = _ from congrArg m.chart (adaptedChart_zero w z).symm) |>.trans
      (((g i (z, 0) ⟨trivial, rfl⟩).self_of_nhds).trans (adaptedChart_zero ..))
  have f : (w.sheet.pushforward m.chart).support = y.sheet.support := by
    rw [FramedSubmanifold.pushforward_diff_support .., w.support_eq_range, y.support_eq_range,
        ← Set.range_comp]
    exact congrArg Set.range (funext he)
  apply FramedSubmanifold.ext f; intro x hx; obtain ⟨z, rfl⟩ := (y.support_eq_range ▸ (show x ∈ y.sheet.support from f ▸ hx) : x ∈ range y.param)
  change (w.sheet.pushforward m.chart).frame (y.param z) = y.sheet.frame (y.param z); ext u : 1
  obtain ⟨v, rfl⟩ := ((adaptedChart y).tangentIso (zero_mem_source y z)).surjective u
  have j :
      (adaptedChart y).tangent (z, 0) = (m.chart.tangent (w.param z)).comp
        ((adaptedChart w).tangent (z, 0)) := by
    rw [← adaptedChart_zero w z, ← tangent_trans (adaptedChart w) m.chart ⟨zero_mem_source w z, trivial⟩]; exact tangent_congr _ _ (g i (z, 0) ⟨trivial, rfl⟩).symm
  rw [tangentIso_apply, frame_tangent_adaptedChart, ← he, j, ContinuousLinearMap.comp_apply]
  exact (w.sheet.pushforward_frame_apply m.chart trivial _).trans (frame_tangent_adaptedChart ..)

end

end OAI.Geometry.Skein.ChartIsotopy
