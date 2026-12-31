module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Tab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.LocalUnq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Pair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Clocks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Approximation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Building atlases and gluing tabs

Charts witnessing metric smoothness, wherever possible, form a partial
smooth atlas. We use Whitney-type approximation (`Atlas.Good.modify`)
to find coordinates compatible with that atlas but extending in lower
regularity to larger sets, with specific control of what changes and
what doesn't (germs or jets).

For gluing, we go
matched Cauchy data → coherent gluing germs → collar isometry →
topological gluing with margin → atlas and metric gluing.
The topological middle steps are in `Glue.Topology`.

Provides `Lor.WhitneyAPI` and `SpliceAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {M N : Mfd 4} {k : ℕ∞ω} {g : Lor M} {h : Lor N} {x : M} {e d : Coord M}
  {U : Set M}

private lemma two (hk : 1 ≤ k) : 2 ≤ k+1 :=
  add_le_add_left hk 1

private lemma infy (hk : k ≤ ∞) : k+1 ≤ ∞ :=
  add_le_add_left hk 1

private structure Nice (g : Lor M) (k : ℕ∞ω) (e : Coord M) : Prop where
  chart : IsChart M (k+1) e
  smooth : (g.inChart e).Regular ∞ e.target

private lemma restr {U : Set M} (ho : IsOpen U) (he : IsChart M k e) :
    IsChart M k (e.restrOpen U ho) :=
  ⟨he.1.mono inter_subset_left, he.2.mono inter_subset_left⟩

private lemma find_nice [CurvatureAPI] (hg : g.Regular k U) (hk : k ≤ ∞)
    (hs : g.TrueSmooth x) (hx : x ∈ U) :
    ∃ e : Coord M, x ∈ e.source ∧ e.source ⊆ U ∧ Nice g k e := by
  obtain ⟨d, hx', hd, smooth⟩ := hs
  let e := d.restrOpen U hg.isOpen
  have nice : (g.inChart e).Regular ∞ e.target :=
    smooth.mono e.open_target inter_subset_left
  have iso := (g.isoEmb_chart (k := 1) (restr hg.isOpen hd)).toLocalIso.upgrade
    ((lt_of_le_of_lt hk (by decide)).ne) (hg.mono e.open_source inter_subset_right)
    (nice.of_le hk)
  exact ⟨e, ⟨hx', hx⟩, inter_subset_right, ⟨iso.cd, iso.symm.cd⟩, nice⟩

private lemma change_iso (g : Lor M) (he : IsChart M (k+1) e) (hd : IsChart M (k+1) d) :
    (g.inChart d).LocalIso (g.inChart e) k (d.symm.trans e).source e.target (e ∘ d.symm) :=
  (g.isoEmb_chart he).toLocalIso.comp <|
    (g.isoEmb_chart_symm hd).toLocalIso.mono (d.symm.trans e).open_source
      inter_subset_left (fun _ hx => hx.2)

private lemma Nice.compat [CurvatureAPI] (he : Nice g k e) (hd : Nice g k d) (hk : 1 ≤ k)
    (hx : x ∈ e.source) (hx' : x ∈ d.source) :
    ContDiffAt ℝ ∞ (e ∘ d.symm) (d x) := by
  have iso := ((change_iso g he.chart hd.chart).of_le hk).upgrade
    (k := ∞) (by decide)
    (hd.smooth.mono (d.symm.trans e).open_source inter_subset_left) he.smooth
  exact cdAt_flat_iff.mp (iso.cdAt ⟨d.map_source hx', show d.symm (d x) ∈ e.source from
    (d.left_inv hx').symm ▸ hx⟩)

private lemma nice_atlas [CurvatureAPI] (g : Lor M) (hk : 1 ≤ k) :
    Atlas.Good {e | Nice g k e} (k+1) :=
  ⟨fun _ he => Nice.chart he,
    fun _ he _ hx _ hd => Nice.compat he hd hk hx⟩

private lemma regular_via {W : Set N} {f : M → N}
    (hf : g.LocalIso h k U W f) (hr : Reg M 2)
    (cd : ∀ x ∈ U, CdAt M N ∞ f x)
    (hh : h.Regular ∞ W) :
    g.Regular ∞ U :=
  (show g.LocalIso h ∞ U W f from { hf with
    cd := fun x hx => (cd x hx).cdWithinAt }).regular hh hr

private lemma Nice.transfer (he : Nice g k e)
    {f : N → M} (hf : h.LocalIso g k univ univ f) (hr : Reg N 2)
    (cd : ∀ x, f x ∈ e.source → CdAt N (flat 4) ∞ (e ∘ f) x) :
    h.Regular ∞ (f ⁻¹' e.source) :=
  regular_via ((g.isoEmb_chart he.chart).toLocalIso.comp (hf.mono
    (e.open_source.preimage (continuousOn_univ.mp hf.continuousOn))
    (subset_univ _) (fun _ hx => hx))) hr cd he.smooth

private lemma move_metric (h : Lor N) {f : OpenPartialHomeomorph M N}
    (hf : CdOn M N (k+1) f f.source) (hf' : CdOn N M (k+1) f.symm f.target) :
    (h.pullback M f).LocalIso h k f.source f.target f := by
  apply Lor.localIso_pullback f.open_source (fun _ hx => f.map_source hx) hf
  intro x hx
  have j := jac_comp x
    ((hf'.cdAt (f.open_target.mem_nhds (f.map_source hx))).of_le le_add_self)
    ((hf.cdAt (f.open_source.mem_nhds hx)).of_le le_add_self)
  rw [jac_congr (show f.symm ∘ f =ᶠ[𝓝 x] id from f.eventually_left_inverse hx), jac_id] at j
  intro hz
  have jd := congrArg Matrix.det j
  rw [Matrix.det_one, Matrix.det_mul, hz, mul_zero] at jd
  exact one_ne_zero jd

public theorem whitney [CurvatureAPI] : Lor.WhitneyAPI where
  smooth_model {M g k} hg hk hk' hs := by
    let A : Atlas M := {e | Nice g k e}
    have ha : A.Good (k+1) := nice_atlas g ((by decide : (1:ℕ∞ω) ≤ 2).trans hk)
    have cover x : x ∈ A.cover := by
      obtain ⟨e, hx, -, he⟩ := find_nice hg.toRegular hk' (hs x) trivial
      exact ⟨e, he, hx⟩
    let D := ha.maker cover
    have hr := D.reg.of_le (by decide : (2:ℕ∞ω) ≤ ∞)
    obtain ⟨cd, cd'⟩ := ha.swap cover (infy hk')
    let f : OpenPartialHomeomorph D.model M := .refl _
    let h := g.pullback D.model f
    have hi : h.LocalIso g k f.source f.target f :=
      move_metric g cd'.cdOn cd.cdOn
    have smooth : h.Regular ∞ univ := Lor.regular_of_locally hr isOpen_univ (by
      intro x _
      obtain ⟨e, he, hx⟩ := cover x
      exact ⟨_, hx, Nice.transfer he hi hr (fun _ hy => (D.chart he).cdAt hy)⟩)
    exact ⟨D.model, h, id, ⟨⟨smooth, (hi.ricciFlat hk hg.toRicciFlat hr).ricci⟩, hg.connected⟩,
      hi.symm, Function.surjective_id⟩

  exists_chart_smooth {M g U x k} hg hk hk' hx := by
    have ha := nice_atlas g ((by decide : (1:ℕ∞ω) ≤ 2).trans hk)
    obtain ⟨e, src, atlas, -⟩ := ha.modify le_add_self (infy hk')
      (isChart_restrOpen x hg.isOpen hg.reg)
      isClosed_empty (empty_subset _) fun _ hx => hx.1.elim
    have he := atlas.chart e (mem_insert ..)
    have sub : e.source ⊆ U := by rw [src]; exact inter_subset_right
    refine ⟨e, src.symm ▸ show _ from ⟨M.mem x, hx⟩, sub, he, hg.inChart he sub, ?_⟩
    apply Lor.regular_of_locally reg_flat
      (e.symm.continuousOn.isOpen_inter_preimage e.open_target g.isOpen_trueSmooth)
    rintro y ⟨hy, hs⟩
    obtain ⟨d, hd, -, hn⟩ := find_nice hg hk' hs (sub (e.map_target hy))
    refine ⟨(e.symm.trans d).source, ⟨hy, hd⟩, regular_via (change_iso g hn.chart he) reg_flat ?_ hn.smooth⟩
    intro z hz
    have cd := atlas.compat d (Or.inr hn) (e.symm z) hz.2 e (mem_insert ..) (e.map_target hz.1)
    rw [e.right_inv hz.1] at cd
    exact cdAt_flat_iff.mpr cd

/-! ## Carrying along working regularity -/

namespace Tab

variable {X Y Z : Tab} {Λ : ℝ} {K : Set X.N} {L : Set Y.N}

private lemma region_open (ho : IsOpen K) (cd : ∀ x ∈ K, CdAt X.N line 2 X.Ω x) :
    IsOpen (X.Region K) :=
  (show ContinuousOn X.Ω K from fun _ hx =>
    (cd _ hx).continuousAt.continuousWithinAt).isOpen_inter_preimage ho isOpen_Ioi

private lemma ok_global [Lor.PushAPI] (hk : 30 ≤ k) (hk' : k ≤ ∞) (hr : Reg X.N (k+1))
    (loc : ∀ x, ∃ U, x ∈ U ∧ X.Ok Λ k U) : X.Ok Λ k univ := by
  have good : X.h.GoodOn univ := Lor.goodOn_of_locally (by
    intro x _
    obtain ⟨U, hx, h⟩ := loc x
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hx), h.good⟩)
  have cd : ∀ x ∈ (univ : Set X.N), CdAt X.N line 2 X.Ω x := by
    intro x _
    obtain ⟨U, hx, h⟩ := loc x
    exact h.cd x hx
  refine ⟨hk, hk', hr, isOpen_univ, good, Lor.PushAPI.of_locally good ?_, cd,
    Lor.einstein_of_locally (hr.of_le ((by decide : (2:ℕ∞ω) ≤ 30).trans
      (hk.trans le_self_add))) (region_open isOpen_univ cd) ?_⟩
  · intro x _
    obtain ⟨U, hx, h⟩ := loc x
    exact ⟨U, h.isOpen.mem_nhds hx, h.push⟩
  · intro x hx
    obtain ⟨U, hxu, h⟩ := loc x
    exact ⟨X.Region U, ⟨hxu, hx.2⟩, h.einstein⟩

private lemma Copy.ok [CurvatureAPI] [Lor.PathCalc] {f : OpenPartialHomeomorph X.N Y.N}
    (hf : X.Copy Y k f) (hr : Reg X.N (k+1)) (hy : Y.Ok Λ k L) (sub : f.target ⊆ L) :
    X.Ok Λ k f.source := by
  have hk : 2 ≤ k := (by decide : (2:ℕ∞ω) ≤ 30).trans hy.min
  have hi := hf.iso.toLocalIso
  have cd (x) (hx : x ∈ f.source) : CdAt X.N line 2 X.Ω x := by
    refine ((hy.cd _ (sub (f.map_source hx))).comp _
      ((hi.cdAt hx).of_le (hk.trans le_self_add))).congr_of_eventuallyEq ?_
    filter_upwards [f.open_source.mem_nhds hx] with _ hz
    exact (hf.omega _ hz).symm
  refine ⟨hy.min, hy.max, hr, hi.isOpen, hi.goodOn (hy.good.mono sub), ?_, cd, ?_⟩
  · intro S ho hs
    let p := f.restrOpen S ho
    have hS : S = p.source := (inter_eq_self_of_subset_right hs).symm
    rw [hS]
    have hp := (hf.restrOpen S ho).iso.toLocalIso
    have back {a b} (ha : a ∈ p.source) (hb : b ∈ p.source)
        (hab : Y.h.Chron p.target (p a) (p b)) : X.h.Chron p.source a b :=
      p.left_inv ha ▸ p.left_inv hb ▸ hp.symm.toLocalIso.map_chron hab
    have push := hy.push p.target p.open_target (inter_subset_left.trans sub)
    exact ⟨fun h c => back h.left_mem c.right_mem
        (push.left (hp.map_chron h) (hp.map_causal c)),
      fun c h => back c.left_mem h.right_mem (push.right (hp.map_causal c) (hp.map_chron h))⟩

  · have iso := hf.phys.toLocalIso.mono (region_open hi.isOpen cd) (fun _ hx => hx.1)
      (W' := Y.Region L) fun _ hx => ⟨sub (f.map_source hx.1),
        (hf.omega _ hx.1).symm ▸ hx.2⟩
    exact iso.einstein hk hy.einstein (hr.of_le (hk.trans le_self_add))

/-! ## Atlas correction -/

private def Partial (X : Tab) (k : ℕ∞ω) (B : Set X.N) : Atlas X.N :=
  {a | Disjoint a.source B ∧
    ((Nice X.g k a ∧ a.source ⊆ X.Region univ) ∨
     (Nice X.h k a ∧ CdOn (flat 4) line ∞ (X.Ω ∘ a.symm) a.target))}

private lemma wall_nice (h : X.Ok Λ k univ) {a : Coord X.N}
    (ha : Nice X.h k a) (cd : CdOn (flat 4) line ∞ (X.Ω ∘ a.symm) a.target) :
    Nice X.g k (a.restrOpen _ h.einstein.isOpen) := by
  let p := a.restrOpen _ h.einstein.isOpen
  have ch := restr h.einstein.isOpen ha.chart
  have hg := h.einstein.toRegular.inChart ch inter_subset_right
  refine ⟨ch, Lor.regular_flat.mpr ⟨hg.toGoodOn, hg.isOpen, ?_⟩⟩
  have co : ContDiffOn ℝ ∞ (X.Ω ∘ p.symm) p.target :=
    fun z hz => (((cd.cdAt (a.open_target.mem_nhds hz.1)).linear_target z trivial)).contDiffWithinAt
  have pos (z) (hz : z ∈ p.target) : 0 < X.Ω (p.symm z) := hz.2.2
  have smooth : (X.h.inChart p).Regular ∞ p.target :=
    ha.smooth.mono p.open_target inter_subset_left
  apply (((co.pow 2).inv (fun z hz => (sq_pos_of_pos (pos z hz)).ne')).smul
    smooth.contDiffOn).congr
  intro z hz
  unfold Lor.mat Lor.inChart Lor.pullback
  dsimp only
  rw [g_cone, ite_eq_left (pos z hz), Cone.pull_scale]
  rfl

variable {a : Coord X.N} {B : Set X.N}

section
variable [CurvatureAPI]

private lemma partial_read (h : X.Ok Λ k univ) (ha : Nice X.g k a)
    {x} (hx : x ∈ a.source) (pos : x ∈ X.Region univ) :
    (Partial X k B).Reads ∞ a x := by
  have hk : 1 ≤ k := (by decide : (1:ℕ∞ω) ≤ 30).trans h.min
  rintro d ⟨-, (⟨hd, -⟩ | ⟨hd, cd⟩)⟩ hx'
  · exact ha.compat hd hk hx hx'
  · exact ha.compat (d := d.restrOpen _ h.einstein.isOpen) (wall_nice h hd cd) hk hx ⟨hx', pos⟩

private lemma partial_good (h : X.Ok Λ k univ) :
    (Partial X k B).Good (k+1) := by
  have hk : 1 ≤ k := (by decide : (1:ℕ∞ω) ≤ 30).trans h.min
  constructor
  · intro a ha
    exact ha.2.elim (fun hi => hi.1.chart) (fun hi => hi.1.chart)
  · rintro a ⟨-, (⟨ha, sub⟩ | ⟨ha, cd⟩)⟩ x hx
    · exact partial_read h ha hx (sub hx)
    rintro d ⟨-, (⟨hd, pos⟩ | ⟨hd, -⟩)⟩ hx'
    · exact (wall_nice h ha cd).compat hd hk ⟨hx, pos hx'⟩ hx'
    · exact ha.compat hd hk hx hx'

end

variable {c : Coord X.N}

private lemma not_bad {x} (hx : x ∈ K \ X.bad c K) :
    ∃ U, c x ∈ U ∧ (X.g.inChart c).Regular ∞ U :=
  by_contradiction (fun h => hx.2 ⟨hx.1, h⟩)

private lemma bad_closed (hk : IsClosed K) (hs : K ⊆ c.source) :
    IsClosed (X.bad c K) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases h : x ∈ K
  · obtain ⟨U, hu, hg⟩ := not_bad ⟨h, hx⟩
    exact mem_of_superset (c.continuousAt (hs h) (hg.isOpen.mem_nhds hu))
      fun _ hy b => b.2 ⟨U, hy, hg⟩
  · exact mem_of_superset (hk.isOpen_compl.mem_nhds h) fun _ hy b => hy b.1

private lemma partial_good_point [CurvatureAPI] (h : X.Ok Λ k univ) (hc : IsChart X.N (k+1) c)
    (hp : c.source ⊆ X.Region univ) (hs : K ⊆ c.source) {x} (hx : x ∈ K \ X.bad c K) :
    x ∈ (Partial X k (X.bad c K)).cover ∧
    ∀ᶠ y in 𝓝 x, (Partial X k (X.bad c K)).Reads ∞ c y := by
  obtain ⟨U, hu, hg⟩ := not_bad hx
  have ho := c.continuousOn.isOpen_inter_preimage c.open_source hg.isOpen
  let d := c.restrOpen _ ho

  have hd : Nice X.g k d := ⟨restr ho hc, hg.mono d.open_target (by
    intro z hz
    rw [← d.right_inv hz]
    exact hz.2.2)⟩
  have hxd : x ∈ d.source := ⟨hs hx.1, hs hx.1, hu⟩
  refine ⟨⟨d, ⟨?_, Or.inl ⟨hd, inter_subset_left.trans hp⟩⟩, hxd⟩, ?_⟩
  · exact disjoint_left.mpr fun _ hy b => b.2 ⟨U, hy.2.2, hg⟩
  · filter_upwards [d.open_source.mem_nhds hxd] with y hy
    exact partial_read h hd hy (hp hy.1)

private lemma nice_of_iso {l : Lor (flat 4)} (hl : l.Regular ∞ e.target)
    (hi : l.LocalIso g k e.target univ e.symm) :
    Nice g k e := by
  have hi2 := hi.symm (e := e.symm) (g := l) (h := g)
  exact ⟨⟨hi2.cd, hi.cd⟩, hl.congr (fun y hy => hi.cone y hy)⟩

private lemma correct [CurvatureAPI] [Lor.PathCalc]
    (hx : X.Ok Λ k univ) (hc : IsChart X.N (k+1) c)
    (hp : c.source ⊆ X.Region univ) (hk : IsClosed K)
    (hs : K ⊆ c.source) :
    ∃ (Y : Tab), ∃ e c', Y.Ok Λ k univ ∧ X.Correction Y k e K c c' := by
  have ki := infy hx.max
  obtain ⟨q, src, good, eq, jac, germ⟩ :=
    (partial_good (B := X.bad c K) hx).modify le_add_self ki hc hk hs (by
      rintro x ⟨h, d, hd, hx'⟩
      exact (partial_good_point hx hc hp hs ⟨h, disjoint_left.mp hd.1 hx'⟩).2)
  obtain ⟨A, sub, ha, cover⟩ := good.extend le_add_self ki hx.reg
  let D := ha.maker cover
  let Y : Tab := ⟨D.model, X.h.pullback D.model id, X.Ω⟩
  obtain ⟨cd, cd'⟩ := ha.swap cover ki
  let f : OpenPartialHomeomorph Y.N X.N := .refl _
  have hf : Y.Copy X k f :=
    ⟨⟨move_metric (M := Y.N) (f := f) X.h cd'.cdOn cd.cdOn, f.injOn⟩, fun _ _ => rfl⟩
  have patch : X.Patch Y k univ f.symm :=
    ⟨hf.symm, Subset.rfl, show IsClosed (id '' (univ : Set X.N)) from by simp⟩

  refine ⟨Y, f.symm, q, hf.ok (D.reg.of_le ki) hx (subset_univ _),
    patch, rfl, D.reg, ?_, ?_, src.trans (image_id _).symm, D.chart (sub (mem_insert ..)), eq,
    (fun x h => germ x ⟨h.1, (partial_good_point hx hc hp hs h).1⟩), jac⟩
  · intro y pos smooth nb
    have sm := (hf.phys.toLocalIso.trueSmooth_iff
      ((by decide : (1:ℕ∞ω) ≤ 30).trans hx.min) (x := y) trivial).mpr smooth
    have rg := hx.einstein.toRegular.mono
      (hx.einstein.isOpen.inter (bad_closed hk hs).isOpen_compl) inter_subset_left
    obtain ⟨e, hy, dom, he⟩ := find_nice rg hx.max sm
      ⟨⟨trivial, pos⟩, fun b => nb (mem_image_of_mem _ b)⟩
    have ch := D.chart (sub (Or.inr (show e ∈ Partial X k (X.bad c K) from
      ⟨disjoint_left.mpr (fun _ h => (dom h).2), Or.inl ⟨he, dom.trans inter_subset_left⟩⟩)))
    exact ⟨f ⁻¹' e.source, hy, he.transfer hf.phys.toLocalIso (D.reg.of_le (by decide))
      (fun _ h => ch.cdAt h)⟩
  · intro a ch smooth cd dis
    have hi := hf.iso.toLocalIso.comp
      ((Y.h.isoEmb_chart_symm ch).toLocalIso.maps (fun _ _ => trivial))
    have hn : Nice X.h k a := nice_of_iso smooth hi
    have hd : Disjoint a.source (X.bad c K) :=
      disjoint_left.mpr fun _ hy b => disjoint_left.mp dis hy (mem_image_of_mem _ b)
    exact D.chart (sub (Or.inr ⟨hd, Or.inr ⟨hn, cd⟩⟩))

/-! ## Sticking two tabs -/

open TopologicalSpace

variable {p : OpenPartialHomeomorph X.N Y.N}

private lemma stick [CurvatureAPI] [Lor.PathCalc] [Lor.PushAPI]
    (hx : X.Margin Λ k K) (hy : Y.Margin Λ k L)
    (hk : K.Nonempty) (hl : L.Nonempty) (he : X.Copy Y k p)
    {A : Set X.N} (ha : A ⊆ K) (hb : MapsTo p A L) (hs : A ⊆ p.source)
    (ha' : closure A ∩ K ⊆ A) (hb' : closure (p '' A) ∩ L ⊆ p '' A)
    (only : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ K → p y ∈ L → y ∈ A) :
    ∃ (Z : Tab) (f : OpenPartialHomeomorph X.N Z.N)
      (g : OpenPartialHomeomorph Y.N Z.N),
      Z.Ok Λ k univ ∧ X.Patch Z k K f ∧ Y.Patch Z k L g ∧
      (∀ x ∈ A, f =ᶠ[𝓝 x] g ∘ p) ∧ f '' K ∩ g '' L = f '' A := by
  obtain ⟨U, hx, kU, ck⟩ := hx
  obtain ⟨W, hy, lW, cl⟩ := hy
  obtain ⟨S, ho, seam_eq⟩ :=
    restrict_seam (fun _ h => ⟨ha h, hs h, hb h⟩) only
  let e := p.restrOpen S ho
  obtain ⟨T, top, sc, t2, f, g, hh, fu, gw⟩ :=
    adhesion_rel hx.isOpen hy.isOpen kU lW ck cl hk hl e
      (by
        rw [seam_eq]
        exact fun _ h => ha' ⟨h.1, ck ⟨closure_mono ha h.1, h.2⟩⟩)

      (by
        rw [← image_seam, seam_eq]
        exact fun _ h => hb' ⟨h.1, cl ⟨closure_mono hb.image_subset h.1, h.2⟩⟩)
  have hp : X.Copy Y k (f.trans g.symm) := (he.restrOpen S ho).subset (fun _ => hh.overlap)
  obtain ⟨_, D, h, Ω, left, right⟩ := combine hx.reg hy.reg hp hh.cover
  let Z : Tab := ⟨D.mfd, h, Ω⟩
  have ok : Z.Ok Λ k univ := ok_global hx.min hx.max D.reg (by
    intro z
    rcases hh.cover z with hz | hz
    · exact ⟨_, hz, left.symm.ok D.reg hx fu⟩
    · exact ⟨_, hz, right.symm.ok D.reg hy gw⟩)
  rw [← seam_eq]
  exact ⟨Z, f, g, ok, ⟨left, hh.left, hh.closed_left⟩,
    ⟨right, hh.right, hh.closed_right⟩, fun _ hx => hh.germ hx, hh.inter⟩

/-! ## Constructing the collar isometry -/

variable {m : V 3 → X.N} {n : V 3 → Y.N} {z : V 3} {A : Set (V 3)}

private structure Candidate (p : OpenPartialHomeomorph X.N Y.N) (k : ℕ∞ω)
    (m : V 3 → X.N) (n : V 3 → Y.N) (z : V 3) (q : OpenPartialHomeomorph X.N Y.N) :
    Prop extends X.Copy Y k q where
  mem : m z ∈ q.source
  along : q ∘ m =ᶠ[𝓝 z] n
  alt : q = p ∨ 0 < X.Ω (m z)

private lemma candidate_eventually {q} (hq : Candidate p k m n z q) (hm : ContinuousAt m z)
    (hc : ContinuousAt X.Ω (m z)) :
    ∀ᶠ w in 𝓝 z, Candidate p k m n w q := by
  have alt : ∀ᶠ w in 𝓝 z, q = p ∨ 0 < X.Ω (m w) :=
    hq.alt.elim (fun e => .of_forall fun _ => .inl e)
      fun pos => (hm.eventually (hc.eventually (eventually_gt_nhds pos))).mono fun _ => Or.inr
  filter_upwards [hm (q.open_source.mem_nhds hq.mem), hq.along.eventually_nhds, alt]
    with _ h e a
  exact ⟨hq.toCopy, h, e, a⟩

variable {S : Set X.N} {R : Set Y.N}

private lemma candidate_unique [SurfaceAPI] [Lor.GeoAPI]
    (hx : X.Ok Λ k S) (hy : Y.Ok Λ k R) (xs : m z ∈ S) (ys : n z ∈ R)
    (hm : CdAt (flat 3) X.N 1 m z) (hp : (X.h.first (flat 3) m z).PosDef)
    {a b} (ha : Candidate p k m n z a) (hb : Candidate p k m n z b) :
    a =ᶠ[𝓝 (m z)] b := by
  by_cases pos : 0 < X.Ω (m z)
  swap
  · rw [ha.alt.resolve_right pos, hb.alt.resolve_right pos]
  have hk : 2 ≤ k := (by decide : (2:ℕ∞ω) ≤ 30).trans hx.min
  have hk' : 1 ≤ k := (by decide : (1:ℕ∞ω) ≤ 2).trans hk
  have along := ha.along.trans hb.along.symm
  have eq : a (m z) = b (m z) := along.self_of_nhds
  have ar : a (m z) ∈ R := (show a (m z) = _ from ha.along.self_of_nhds).symm ▸ ys
  have jac := ha.iso.jac_eq_of_slice hb.iso.toLocalIso (hy.good.good _ ar)
    hm ha.mem hb.mem hp along
  have y : a (m z) ∈ Y.Region R := ⟨ar, (ha.omega _ ha.mem).symm ▸ pos⟩
  obtain ⟨W, sub, ho, mem⟩ := mem_nhds_iff.mp (inter_mem
    (hx.einstein.isOpen.mem_nhds ⟨xs, pos⟩)
    (inter_mem
      (inter_mem (a.open_source.mem_nhds ha.mem)
        (a.continuousAt ha.mem (hy.einstein.isOpen.mem_nhds y)))

      (inter_mem (b.open_source.mem_nhds hb.mem)
        (b.continuousAt hb.mem (hy.einstein.isOpen.mem_nhds (eq ▸ y))))))
  have ia : X.g.LocalIso Y.g 1 W (Y.Region R) a :=
    (ha.phys.toLocalIso.of_le hk').mono ho (fun _ h => (sub h).2.1.1)
      (fun _ h => (sub h).2.1.2)
  have ib : X.g.LocalIso Y.g 1 W (Y.Region R) b :=
    (hb.phys.toLocalIso.of_le hk').mono ho (fun _ h => (sub h).2.2.1)
      (fun _ h => (sub h).2.2.2)
  exact ia.rigid ib ((hx.einstein.toRegular.of_le hk).mono ho (fun _ h => (sub h).1))
    (hy.einstein.toRegular.of_le hk) (singleton_subset_iff.mpr mem) isPreconnected_singleton
    (mem_singleton _) eq jac (mem_singleton _)

private lemma candidate_data [SurfaceAPI] [PDE.LocalUnq]
    (hx : X.Ok Λ k S) (hy : Y.Ok Λ k R) (xs : m z ∈ S) (ys : n z ∈ R)
    {d : Data} (hm : X.DataAt m d z) (hn : Y.DataAt n d z) :
    ∃ q, Candidate p k m n z q := by
  obtain ⟨U, ux, ou, xu⟩ := mem_nhds_iff.mp (inter_mem
    (hx.einstein.isOpen.mem_nhds (hm.region xs)) hm.omega)
  obtain ⟨W, wy, ow, yw⟩ := mem_nhds_iff.mp (inter_mem
    (hy.einstein.isOpen.mem_nhds (hn.region ys)) hn.omega)
  have gu := hx.einstein.mono ou (fun _ h => (ux h).1)
  have gw := hy.einstein.mono ow (fun _ h => (wy h).1)
  obtain ⟨D, sub, od, zd⟩ := mem_nhds_iff.mp (inter_mem
    (inter_mem (hm.eventually hx xs) (hn.eventually hy ys))
    (inter_mem (hm.cd.continuousAt (ou.mem_nhds xu)) (hn.cd.continuousAt (ow.mem_nhds yw))))
  have eq : EqOn (X.g.data m) (Y.g.data n) D :=
    fun _ h => ((sub h).1.1.eq.trans (sub h).1.2.eq.symm).self_of_nhds
  obtain ⟨L, F, hz, lu, iso, along⟩ := PDE.LocalUnq.exists_isoEmbΛ hx.min hx.max gu gw od
    (fun _ h => (sub h).1.1.cd.cdWithinAt) (fun _ h => (sub h).1.2.cd.cdWithinAt)
    (fun _ h => (sub h).2.1) (fun _ h => (sub h).2.2)

    (fun _ h => (sub h).1.1.space)
    (fun _ h => congrArg Prod.fst (eq h)) (fun _ h => congrArg Prod.snd (eq h)) zd
  have same : X.h.IsoEmb Y.h k L W F :=
    iso.congr_cone (fun _ h => (g_eq (ux (lu h)).2).symm) (fun _ h => (g_eq (wy h).2).symm)
  have : Nonempty X.N := ⟨m z⟩
  exact ⟨same.toOpenPartialHomeomorph,
    ⟨same.maps (fun _ h => mem_image_of_mem _ h),
      fun _ h => (wy (same.mapsTo h)).2.trans (ux (lu h)).2.symm⟩,
    hz, along, Or.inr (hm.region xs).2⟩

private lemma unify [SurfaceAPI] [Lor.GeoAPI] (hx : X.Margin Λ k K) (hy : Y.Margin Λ k L)
    (hm : X.Surface K m A) (hn : Y.Surface L n A)
    (hex : ∀ z ∈ A, ∃ q, Candidate p k m n z q) :
    ∃ F : X.N → Y.N, ∀ z ∈ A, ∀ q, Candidate p k m n z q → F =ᶠ[𝓝 (m z)] q := by
  obtain ⟨S, hx, ks, -⟩ := hx
  obtain ⟨R, hy, lr, -⟩ := hy
  let P (x : X.N) (f : X.N → Y.N) :=
    ∃ z ∈ A, m z = x ∧ ∃ q, Candidate p k m n z q ∧ f = q
  have un x f g (hf : P x f) (hg : P x g) : f =ᶠ[𝓝 x] g := by
    obtain ⟨z, hz, rfl, q, hq, rfl⟩ := hf
    obtain ⟨w, hw, eq, q', hq', rfl⟩ := hg
    obtain rfl := hm.inj hz hw eq.symm
    exact candidate_unique hx hy (ks (hm.maps hz)) (lr (hn.maps hz))
      (hm.cd z hz) (hm.space z hz) hq hq'
  have : Nonempty Y.N := ⟨n 0⟩
  obtain ⟨F, h⟩ := glue_germs (S := m '' A) P (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq⟩ := hex z hz
    refine ⟨q, ?_⟩
    have ev := candidate_eventually hq (hm.cd z hz).continuousAt
      (hx.cd _ (ks (hm.maps hz))).continuousAt

    filter_upwards [hm.localize hz ev]
    rintro _ good ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl, q, good w hw rfl, rfl⟩)
    (fun x _ => un x)
  refine ⟨F, fun z hz q hq => ?_⟩
  obtain ⟨g, hg, eq⟩ := h _ (mem_image_of_mem _ hz)
  exact eq.trans (un _ _ _ hg ⟨z, hz, rfl, q, hq, rfl⟩)

private lemma collar [SurfaceAPI] [Lor.GeoAPI] (hx : X.Margin Λ k K) (hy : Y.Margin Λ k L)
    (hm : X.Surface K m A) (hn : Y.Surface L n A)
    (hex : ∀ z ∈ A, ∃ q, Candidate p k m n z q) :
    ∃ e, X.Copy Y k e ∧ m '' A ⊆ e.source ∧
      (∀ z ∈ A, e ∘ m =ᶠ[𝓝 z] n) ∧
      ∀ z ∈ A, ∀ q, Candidate p k m n z q → e =ᶠ[𝓝 (m z)] q := by
  obtain ⟨F, hF⟩ := unify hx hy hm hn hex
  have match_germ z (hz : z ∈ A) : F ∘ m =ᶠ[𝓝 z] n := by
    obtain ⟨q, hq⟩ := hex z hz
    exact ((hF z hz q hq).comp_tendsto (hm.cd z hz).continuousAt).trans hq.along
  let U : Set X.N := {x | ∃ q, X.Copy Y k q ∧ x ∈ q.source ∧ F =ᶠ[𝓝 x] q}
  have sub : m '' A ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq⟩ := hex z hz
    exact ⟨q, hq.toCopy, hq.mem, hF z hz q hq⟩
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨q, hq, mem, eq⟩
    filter_upwards [q.open_source.mem_nhds mem, eq.eventually_nhds]
      with y hy he using ⟨q, hq, hy, he⟩

  have : Nonempty X.N := ⟨m 0⟩
  have val z (hz : z ∈ A) : F (m z) = n z := (match_germ z hz).self_of_nhds
  obtain ⟨e, src, eu, rfl⟩ := exists_oph (f := F) ho sub (by
    intro x hx
    obtain ⟨q, -, mem, eq⟩ := sub hx
    exact ⟨q, mem, eq.symm⟩) (by
    rintro _ ⟨z, hz, rfl⟩ s hs
    rw [val z hz]
    filter_upwards [hn.localize hz ((hm.cd z hz).continuousAt hs)]
    rintro y good _ ⟨w, hw, rfl⟩ eq
    exact good w hw ((val w hw).symm.trans eq))
  have iso : X.h.LocalIso Y.h k e.source univ e := by
    apply Lor.localIso_of_locally e.open_source
    intro x hx
    obtain ⟨q, hq, mem, eq⟩ := eu hx
    obtain ⟨V, hv, o, xv⟩ := mem_nhds_iff.mp (inter_mem (q.open_source.mem_nhds mem) eq)
    exact ⟨V, xv, (hq.iso.toLocalIso.mono o (fun _ h => (hv h).1)
      (fun _ _ => mem_univ _)).congr (fun _ h => (hv h).2)⟩
  refine ⟨e, ⟨⟨iso.maps (fun _ h => e.map_source h), e.injOn⟩, ?_⟩, src, match_germ, hF⟩
  intro x hx
  obtain ⟨q, hq, mem, eq⟩ := eu hx
  exact (congrArg Y.Ω eq.self_of_nhds).trans (hq.omega x mem)

/-! ## The seam -/

private lemma seam_closed (hm : X.Surface K m A) : closure (m '' A) ∩ K ⊆ m '' A := by
  rintro x ⟨xs, hx⟩
  obtain ⟨z, hz, rfl, -⟩ := hm.proper x hx univ (by rwa [inter_univ])
  exact mem_image_of_mem _ hz

private lemma seam_only [Lor.PathCalc]
    (hm : X.Below K m A) (hn : Y.Above L n A) (good : Y.h.GoodOn L)
    (hp : X.Copy Y k p) (src : m '' A ⊆ p.source)
    (along : ∀ z ∈ A, p ∘ m =ᶠ[𝓝 z] n) :
    ∀ x ∈ m '' A, ∀ᶠ y in 𝓝 x, y ∈ K → p y ∈ L → y ∈ m '' A := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hs, left⟩ := hm.clock z hz
  obtain ⟨t, ht, right⟩ := hn.clock z hz
  have mem := src (mem_image_of_mem _ hz)
  have hs' := (hs.map hp mem (hm.cd z hz).continuousAt).congr (along z hz).symm
  have sign := hs'.agree ht (hn.cd z hz) (hn.space z hz) (good.good _ (hn.maps hz))
  have eq w (hw : w ∈ A) : p (m w) = n w := (along w hw).self_of_nhds
  have c : Tendsto p (𝓝 (m z)) (𝓝 (n z)) := by
    rw [← eq z hz]; exact p.continuousAt mem

  filter_upwards [p.open_source.mem_nhds mem, left, c.eventually right, c.eventually sign]
    with y hy sl tr agree hk hl
  have le : t (p y) ≤ 0 := agree.1.mp (by
    rw [Function.comp_apply, p.left_inv hy]; exact sl hk)
  obtain ⟨w, hw, e⟩ := (tr hl).2 (le.antisymm (tr hl).1)
  exact ⟨w, hw, p.injOn (src (mem_image_of_mem _ hw)) hy ((eq w hw).trans e)⟩

public theorem splice_provider [Lor.PathCalc] [Lor.PushAPI] [CurvatureAPI] [SurfaceAPI]
    [Lor.GeoAPI] [PDE.LocalUnq] : SpliceAPI where
  stick hx hy hk hl _ he _ ha := stick hx hy hk hl he ha
  correct hx _ hc hp _ hk := correct hx hc hp hk
  clock_sign := Clock.agree
  splice_with {X Y K L Λ k m n A} hx hy hm hn ha {e} he B explicit data := by
    have hx' := hx
    have hy' := hy
    obtain ⟨U, hu, ku, -⟩ := hx'
    obtain ⟨W, hw, lw, -⟩ := hy'
    have candidate z (hz : z ∈ A ∩ B) : Candidate e k m n z e :=
      ⟨he, (explicit z hz).1, (explicit z hz).2, Or.inl rfl⟩
    have hex z (hz : z ∈ A) : ∃ q, Candidate e k m n z q := by
      by_cases zb : z ∈ B
      · exact ⟨e, candidate z ⟨hz, zb⟩⟩
      obtain ⟨d, dm, dn⟩ := data z ⟨hz, zb⟩
      exact candidate_data hu hw (ku (hm.maps hz)) (lw (hn.maps hz)) dm dn
    obtain ⟨p, hp, src, along, same⟩ := collar hx hy hm.toSurface hn.toSurface hex
    have image : p '' (m '' A) = n '' A := by
      rw [← image_comp]
      exact EqOn.image_eq (fun z hz => (along z hz).self_of_nhds)
    have maps : MapsTo p (m '' A) L := by
      apply image_subset_iff.mp
      rw [image]
      exact hn.maps.image_subset

    obtain ⟨Z, f, g, ok, left, right, germ, inter⟩ :=
      stick hx hy ⟨_, hm.maps ha.some_mem⟩ ⟨_, hn.maps ha.some_mem⟩ hp hm.maps.image_subset maps
        src (seam_closed hm.toSurface) (by rw [image]; exact seam_closed hn.toSurface)
        (seam_only hm hn (hw.good.mono lw) hp src along)
    rw [← image_comp] at inter
    refine ⟨Z, f, g, ok, ⟨left, right, hm.maps, ?_, inter⟩, ?_⟩
    · intro z hz
      exact ((germ _ (mem_image_of_mem _ hz)).comp_tendsto
        (hm.cd z hz).continuousAt).trans ((along z hz).fun_comp g)
    · intro z hz
      exact (germ _ (mem_image_of_mem _ hz.1)).trans ((same z hz.1 e (candidate z hz)).fun_comp g)

end Tab
end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.whitney SmoothBranching.Glue.Tab.splice_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
