module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Statement
public import OAI.MathematicalPhysics.NewtonianGravity.Two.FSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Inject
import OAI.MathematicalPhysics.NewtonianGravity.Two.Shooting.SliceGeometry
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.RegAlgebra

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.SA

open D Set Filter Symp Triple Final Metric
open scoped Topology ContDiff FastNormed FastBox FastBoxCLM
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {d : ℕ}

/-- Input: the D supply realized by forward physical passages.
We need the domain connected only later. -/
def Physical (m : M) (h δ : ℝ) (s : Size d) (t : Token) : Prop :=
  ∃ j ∈ Ioo 0 δ, ∃ Ψ, Transversal m h j (t.slice s).cut Ψ ∧
    Travels m (t.slice s).src Ψ (t.slice s).step

/-! ## Transversals from epoch coordinates -/

open Shooting in
theorem regular_epoch (he : EpochAPI) (hd : d = 2 ∨ d = 3)
    {c : EpochCut} {p : Param} {h : ℝ} {x : PC d} (hx : c.Valid (h, p, x)) :
    Regular p.mass h (p.1 • north d) (c.state (h, p, x)) := by
  have hf := (he.atDim hd).facts hx
  refine ⟨hf.dom, hf.H, hf.J, ?_⟩
  -- Use joint regularity of reduced slices from Base, in the ordinary chart.
  let A (v : ℝ × PC d) := c.slice (p.mass, h, v)
  let z := c.state (h, p, x)
  have hz : z ∈ (sys p.mass d).ordinary :=
    (Split.A.reg_ordinary _ _).symm ▸ hf.dom
  have hA : SliceAt ω p.mass h (std d) A (p.1, x) :=
    ((he.atDim hd).slice hx).slice
  have ht : turned A p.1 (x, 0) = (sys p.mass d).ofOrd z := by
    simp only [turned, yaw, azimuth_zero, mapR_one]; rfl
  have has : (turned A p.1 (x, 0)).Has none := ht.symm ▸ RegSys.ordinary_ofOrd hz
  have surj := (turned_geometry hA has).2
  rw [readAt, ht, RegSys.read_ofOrd hz] at surj
  rw [← fderiv_sub_const (h, 0)]
  simp only [Prod.mk_sub_mk, sub_zero]
  exact surj

theorem transversal_epoch (he : EpochAPI) (hd : d = 2 ∨ d = 3)
    {c : EpochCut} {p : Param} {cut : Set (PC d)} (h : ∀ x ∈ cut, c.At (p, x)) :
    Transversal p.mass (-1 / 2) p.1 cut (fun x => c.here (p, x)) := by
  let F (x : PC d) : EpochLoc d := (-1 / 2, p, x)
  have hv {x} (hx : x ∈ cut) : c.Valid (F x) := h x hx
  have hF (x) : AnalyticAt ℝ F x :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have ha {x} (hx : x ∈ cut) : AnalyticAt ℝ c.state (F x) := by
    obtain ⟨ha, _⟩ := ((he.atDim hd).facts (hv hx)).nc
    exact ha
  change Transversal _ _ _ _ (c.state ∘ F)
  refine ⟨fun x hx => regular_epoch he hd (h x hx),
    fun x hx => ((ha hx).comp (hF x)).contDiffAt, ⟨1, one_pos, ?_⟩, ?_⟩
  · intro x hx
    rw [one_smul, fderiv_comp _ (ha hx).differentiableAt (hF x).differentiableAt]
    have hdF := (hasFDerivAt_const (𝕜 := ℝ) (-1 / 2 : ℝ) x).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) p x).prodMk (hasFDerivAt_id x))
    change HasFDerivAt F _ x at hdF
    rw [hdF.fderiv]
    intro v w
    exact ((he.atDim hd).facts (hv hx)).form_eq (0, 0, v) (0, 0, w) rfl rfl
  · intro x hx y hy g hg hxy
    obtain ⟨e, eg⟩ := (he.atDim hd).state_inj_rot (hv hx) (hv hy) rfl hg hxy
    exact ⟨congrArg (fun z => z.2.2) e, eg⟩

/-! ## Physical supply in normalized units -/

theorem wet_physical (he : EpochAPI) {T : Setup} (hm : T.m.Pos)
    (hm1 : T.m.total = 1) (hh : T.h = -1 / 2) {u δ : ℝ} (hj : T.spin u ∈ Ioo 0 δ)
    {c : EpochCut} {t : Token} (ht : t.Valid) (hw : t.Wet T u c)
    (s : Size d) : Physical T.m T.h δ s t := by
  have hd : d = 2 ∨ d = 3 := by cases s <;> simp
  have hs := ht.slice s
  let p := T.param u
  have em : p.mass = T.m := Param.mass_ofMass _ hm1
  have hcut x (hx : x ∈ (t.slice s).cut) : c.At (p, x) := hw.slice_at he hx
  obtain ⟨ε, hε⟩ := hw.slice_goes he ht hm hm1 hh s 1
  rw [← em, hh] at hε ⊢
  have hm : p.mass.Pos := em.symm ▸ hm
  have hf := transversal_epoch he hd hcut
  refine ⟨T.spin u, hj, _, hf, ε, fun x hx => ?_⟩
  obtain ⟨hc, _, hp, hop⟩ := hε _ _ (hs.goes_step hx)
  refine ⟨?_, hp Nat.zero_lt_one, ?_⟩
  · -- Upgrade elapsed time and yaw from continuous to analytic.
    let A (v : ℝ × PC d) := c.slice (p.mass, -1 / 2, v)
    have hA {x} (hx : x ∈ (t.slice s).cut) : SliceAt ω p.mass (-1 / 2) (std d) A (p.1, x) :=
      ((he.atDim hd).slice (hcut x hx)).slice
    have hj : CAt ω (fun _ => p.1) x := .const
    have start : CAt ω (fun y => A (p.1, y)) x :=
      (hA (hs.src_sub hx)).cAt.comp x (hj.prodMk .id)
    have aim := (hA (hs.maps hx)).aim hj
    refine (aim.cAt start (hs.analytic x hx).continuousAt hc ?_).2.contDiffAt
    filter_upwards [hs.src_open.mem_nhds hx] with y hy
    exact (hε _ _ (hs.goes_step hy)).2.2.2
  · have hr := hf.regular _ (hs.src_sub hx)
    apply (hop_ord_iff hm hd hr.dom (hf.regular _ (hs.maps hx)).dom hr.energy).mp
    rw [c.station_ordA hm, c.station_ordA hm] at hop
    exact hop

theorem supply_mono {A B : Token → Prop} (ha : Supply A)
    (h : ∀ t, t.Valid → A t → B t) : Supply B := by
  intro l
  obtain ⟨R, h₁, h₂, ha⟩ := ha l
  refine ⟨R, h₁, h₂, fun q hq => (ha q hq).mono ?_⟩
  intro K hK θ hθ
  obtain ⟨w, hA, hw⟩ := hK θ hθ
  exact ⟨w, h _ hw.valid hA, hw⟩

theorem supply_normalized (he : EpochAPI) (hf : F.Spec)
    {m : M} (hm : m.Pos) (hm1 : m.total = 1) (hmono : Monotone m)
    {δ : ℝ} (hδ : 0 < δ) (s : Size d) : Supply (Physical m (-1 / 2) δ s) := by
  obtain ⟨S, σs, em, eh, _, hσ, _, hf⟩ := hf m hm hm1 (hmono (by decide)) (hmono (by decide))
    ∅ isCompact_empty (empty_subset _)
  obtain ⟨R, hR⟩ := hf.exists
  obtain ⟨n, ⟨_, hT, _⟩, hn⟩ := (hR.and (hσ.tendsto.eventually (gt_mem_nhds hδ))).exists
  let T := S.setup (σs n) R
  have hj : T.spin ⁻¹' Ioo 0 δ ∈ 𝓝 1 := by
    have hj : T.spin 1 = σs n := mul_one _
    have hc : ContinuousAt T.spin 1 := continuousAt_const.mul continuousAt_id
    exact hc (isOpen_Ioo.mem_nhds (hj.symm ▸ ⟨hσ.pos n, hn⟩))
  change T.m = _ at em
  change T.h = _ at eh
  rw [← em] at hm hm1
  rw [← em, ← eh]
  refine supply_mono (hT _ hj) ?_
  rintro t ht ⟨u, hu, _, c, hw⟩
  exact wet_physical he hm hm1 eh hu ht hw s

/-! ## Unit conversion -/

section
variable {m : M} {h j δ : ℝ} {u : Triple.Scale}

theorem Regular.scale {j : Biv d} {x : Pt d} (hx : Regular m h j x) (hm : m.Pos) (hu : u.Pos) :
    Regular (u.mass • m) (u.energy * h) (u.action • j) (u.pt x) where
  dom := (Split.A.pt_mem_dom m hu).mpr hx.dom
  energy := by rw [Split.H_pt _ _ hu, hx.energy]
  mom := by rw [Scale.J_pt hu, hx.mom]
  rank := by
    let L := (scaleCLE ℝ _ hu.energy.ne').prodCongr (scaleCLE (Biv d) _ hu.action.ne')
    let F (m : M) (z : Pt d) := (Split.A.H m z, J z)
    let m' := u.mass • m
    have eq : F m' ∘ u.pt = L ∘ F m :=
      funext fun z => Prod.ext (Split.H_pt _ _ hu _) (Scale.J_pt hu _)
    obtain ⟨ha, _⟩ := ncAt_J (u.pt x)
    have df : DifferentiableAt ℝ (F m') (u.pt x) :=
      (Split.A.hasFDerivAt_H (hu.mass_smul hm)
        ((Split.A.pt_mem_dom m hu).mpr hx.dom)).differentiableAt.prodMk
          ha.differentiableAt
    have surj : Function.Surjective (fderiv ℝ (F m' ∘ u.pt) x) := by
      rw [eq, L.comp_fderiv]
      exact L.surjective.comp hx.rank
    rw [fderiv_comp x df u.pt.differentiableAt] at surj
    exact Function.Surjective.of_comp surj

theorem Transversal.scale {cut : Set (PC d)} {Ψ : PC d → Pt d}
    (hΨ : Transversal m h j cut Ψ) (hm : m.Pos) (hu : u.Pos) :
    Transversal (u.mass • m) (u.energy * h) (u.action * j) cut (u.pt ∘ Ψ) where
  regular x hx := by
    rw [mul_smul]
    exact (hΨ.regular x hx).scale hm hu
  analytic x hx := u.pt.contDiff.contDiffAt.comp x (hΨ.analytic x hx)
  pull := by
    obtain ⟨c, hc, h⟩ := hΨ.pull
    refine ⟨u.action * c, mul_pos hu.action hc, fun x hx => ?_⟩
    have hp : Preserves (u.action • form d) (form d) u.pt := Scale.form_pt hu
    have hf : CanAt (c • std d) (form d) Ψ x := ⟨hΨ.analytic x hx, h x hx⟩
    exact ((CanAt.linear hp _).comp_scaled hf).preserves
  freeInj x hx y hy R hR he := by
    rw [Function.comp_apply, Function.comp_apply, ← Scale.pt_mapPt] at he
    have linv : Function.LeftInverse (u.inverse.pt (d := d)) u.pt := Scale.inverse_pt_pt hu
    exact hΨ.freeInj x hx y hy R hR (linv.injective he)

theorem physical_scale {t : Token} {s : Size d}
    (hm : m.Pos) (hu : u.Pos) (hp : Physical m h (δ / u.action) s t) :
    Physical (u.mass • m) (u.energy * h) δ s t := by
  obtain ⟨j, hj, Ψ, hΨ, ε, hε⟩ := hp
  refine ⟨u.action * j, ⟨mul_pos hu.action hj.1, (lt_div_iff₀' hu.action).mp hj.2⟩, _, hΨ.scale hm hu,
    fun x => (u.time * (ε x).1, (ε x).2), fun x hx => ?_⟩
  obtain ⟨hc, hp, ht⟩ := hε x hx
  refine ⟨(contDiffAt_const.mul hc.fst).prodMk hc.snd, mul_pos hu.time hp, ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← Scale.pt_mapPt]
  exact (Split.A.pass_pt_iff hm hu).mpr ht

theorem supply (he : EpochAPI) (hf : F.Spec)
    (hm : m.Pos) (hmono : Monotone m) (hh : h < 0) (hδ : 0 < δ)
    (s : Size d) : Supply (Physical m h δ s) := by
  have ht : 0 < m.total := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  let u : Triple.Scale := (m.total, Real.sqrt (-2 * h / m.total))
  let μ : M := m.total⁻¹ • m
  have hu : u.Pos := ⟨ht, by
    change 0 < Real.sqrt (-2 * h / m.total)
    est [ht, hh]⟩
  have e : u.energy * (-1 / 2) = h := by
    change m.total * Real.sqrt (-2 * h / m.total) ^ 2 * _ = _
    est [ht, hh]
  have hμ : μ.Pos := hu.inverse.mass_smul hm
  have hμ1 : μ.total = 1 := by
    change ∑ i, m.total⁻¹ * m i = _
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  have hm' : Monotone μ := fun _ _ h => mul_le_mul_of_nonneg_left (hmono h) (inv_pos.mpr ht).le
  apply supply_mono (supply_normalized he hf hμ hμ1 hm' (div_pos hδ hu.action) s)
  intro t _ hp
  rw [← show u.mass • μ = m from smul_inv_smul₀ ht.ne' _, ← e]
  exact physical_scale hμ hu hp

end

/-! ## Restrict to univalent branches -/

def Branch (m : M) (h δ : ℝ) (s : Size d) (t : Token) : Prop :=
  ∃ j ∈ Ioo 0 δ, ∃ Ψ, ReturnBranch m h j (t.slice s).cut (t.slice s).src Ψ (t.slice s).step

variable {m : M} {h j δ : ℝ}

theorem Transversal.mono {cut cut' : Set (PC d)} {Ψ : PC d → Pt d}
    (hΨ : Transversal m h j cut Ψ) (sub : cut' ⊆ cut) :
    Transversal m h j cut' Ψ where
  regular z hz := hΨ.regular z (sub hz)
  analytic z hz := hΨ.analytic z (sub hz)
  pull := by obtain ⟨c, hc, hp⟩ := hΨ.pull; exact ⟨c, hc, fun z hz => hp z (sub hz)⟩
  freeInj x hx y hy := hΨ.freeInj x (sub hx) y (sub hy)

theorem Travels.mono {src src' : Set (PC d)} {Ψ : PC d → Pt d} {R}
    (hp : Travels m src Ψ R) (sub : src' ⊆ src) : Travels m src' Ψ R := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨f, fun z hz => hf z (sub hz)⟩

theorem supply_branch {s : Size d} (hav : Supply (Physical m h δ s)) :
    Supply (Branch m h δ s) := by
  apply hav.restrict
  rintro t t' ⟨j, hj, Ψ, hΨ, hR⟩ ht hres
  have r := hres s
  have hv := ht.slice s
  refine ⟨j, hj, Ψ, hv.cut_open, r.cut_conn, r.cut_compact, hΨ.mono r.cut_sub,
    hv.src_open, r.src_conn, hv.src_sub, hv.maps, r.injOn, hv.analytic, hv.preserves, ?_⟩
  rw [r.step_eq]
  exact hR.mono r.src_sub

/-! ## Apply D and read in the new chart -/

theorem ReturnBranch.conjugate {C : PC d ≃ PC d} {a : ℝ} (ha : 0 < a)
    (hc : IsChart (std d) (std d) C a)
    {cut src : Set (PC d)} {Ψ : PC d → Pt d} {R : PC d → PC d}
    (b : ReturnBranch m h j cut src Ψ R) :
    ReturnBranch m h j (C ⁻¹' cut) (C ⁻¹' src) (Ψ ∘ C) (C.symm ∘ R ∘ C) := by
  have hf := hc.analytic.continuous
  let e : PC d ≃ₜ PC d :=
    ⟨C, hf, (hc.symm (isSymp_std d)).analytic.continuous⟩
  have hcl : MapsTo C (closure (C ⁻¹' cut)) (closure cut) :=
    MapsTo.closure (fun _ hz => hz) hf
  obtain ⟨c, hc₀, hp⟩ := b.trans.pull
  have trans (z) (hz : z ∈ closure (C ⁻¹' cut)) :
      CanAt ((c * a) • std d) (form d) (Ψ ∘ C) z :=
    CanAt.comp_scaled ⟨b.trans.analytic _ (hcl hz), hp _ (hcl hz)⟩ (hc.canAt z)
  have step z (hz : C z ∈ src) : CanAt (std d) (std d) (C.symm ∘ R ∘ C) z :=
    CanAt.conjugate ⟨b.analytic _ hz, b.symplectic _ hz⟩ hc (isSymp_std d)
  exact {
    cut_open := b.cut_open.preimage hf
    cut_conn := e.isConnected_preimage.mpr b.cut_conn
    cut_precompact :=
      (e.isCompact_preimage.mpr b.cut_precompact).of_isClosed_subset isClosed_closure hcl
    trans := {
      regular := fun _ hz => b.trans.regular _ (hcl hz)
      analytic := fun z hz => (trans z hz).analytic
      pull := ⟨c * a, mul_pos hc₀ ha, fun z hz => (trans z hz).preserves⟩
      freeInj x hx y hy g hg heq := by
        have t := b.trans.freeInj _ (hcl hx) _ (hcl hy) _ hg heq
        exact ⟨C.injective t.1, t.2⟩
    }
    src_open := b.src_open.preimage hf
    src_conn := e.isConnected_preimage.mpr b.src_conn
    sub := preimage_mono b.sub
    maps := fun z hz => by
      change C (C.symm (R (C z))) ∈ cut
      rw [C.apply_symm_apply]
      exact b.maps hz
    injOn := fun _ hx _ hy h => C.injective (b.injOn hx hy (C.symm.injective h))
    analytic := fun z hz => (step z hz).analytic
    symplectic := fun z hz => (step z hz).preserves
    travels := by
      obtain ⟨g, hg⟩ := b.travels
      refine ⟨g ∘ C, fun z hz => ?_⟩
      obtain ⟨hcont, hp, hpass⟩ := hg _ hz
      refine ⟨hcont.comp _ hc.analytic.contDiffAt, hp, ?_⟩
      simpa only [Function.comp_apply, C.apply_symm_apply] using hpass
  }

/-- Place a spare gate box outside a compact set. -/
theorem spare {A B : Set (PC d)} (ha : IsCompact A) (hb : IsCompact B)
    (s : Size d) : ∃ z : PC d, Disjoint (Equiv.addRight z '' A) B := by
  have : NoncompactSpace (PC d) := by cases s <;> infer_instance
  let f : PC d × PC d → PC d := fun p => p.1 - p.2
  have h : f '' (B ×ˢ A) ≠ univ :=
    ((hb.prod ha).image (continuous_fst.sub continuous_snd)).ne_univ
  obtain ⟨z, hz⟩ := nonempty_compl.mpr h
  refine ⟨z, disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hy
  exact hz ⟨(x + z, x), ⟨hy, hx⟩, add_sub_cancel_left x z⟩

theorem realize (hs : Spec)
    (s : Size d) (hav : Supply (Physical m h δ s))
    {ι : Type} [Finite ι] (B : ι → Set (PC d)) (g : ι → PC d → PC d)
    (sep : Pairwise fun i j => Disjoint (B i) (B j)) (hp : Patches (std d) B g)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) {K : Set (PC d)} (hK : IsCompact K) :
    ∃ j ∈ Ioo 0 δ, ∃ cut src Ψ R,
      ReturnBranch m h j cut src Ψ R ∧ K ⊆ cut ∧ Approximates B g k ε src R := by
  -- Extend to a gate test.
  let A : Set (Rn d) := closedBall 0 2
  have hk : IsCompact A := isCompact_closedBall ..
  have hv : Convex ℝ A := convex_closedBall ..
  have hn : A ∈ 𝓝 0 := closedBall_mem_nhds _ zero_lt_two
  have hBi i := (hp.patch i).compact
  have himg i : IsCompact (g i '' B i) :=
    (hBi i).image_of_continuousOn fun x hx =>
      ((hp.patch i).smooth.self_of_nhdsSet x hx).continuousAt.continuousWithinAt
  obtain ⟨v, hv₁⟩ := spare (hk.prod hk) (isCompact_iUnion hBi) s
  obtain ⟨w, hw₁⟩ := spare (hk.prod hk) (isCompact_iUnion himg) s
  have tbox z : PatchEmb (std d) (A ×ˢ A) (Equiv.addRight z) :=
    IsChart.patch (IsChart.addRight ..) (hk.prod hk) (hv.prod hv)
  let G : GateTest d := {
    ι := ι
    K := B
    g := fun _ => id
    h := g
    inputs :=
      ⟨fun i => IsChart.patch (IsChart.refl _) (hBi i) (hp.patch i).convex, fun i j ne =>
        by simpa only [image_id] using sep ne⟩
    outputs := hp
    D := A
    A := A
    D_compact := hk
    A_compact := hk
    D_convex := hv
    A_convex := hv
    D_nhds := hn
    A_nhds := hn
    exit := Equiv.addRight v
    entry := Equiv.addRight w
    exit_patch := tbox v
    entry_patch := tbox w
    exit_disjoint i := by rw [image_id]; exact hv₁.mono_right (subset_iUnion _ i)
    entry_disjoint i := hw₁.mono_right (subset_iUnion (fun a => g a '' B a) i)
  }
  have hrad : BoxRadius G 1 := by
    refine ⟨zero_lt_one, le_rfl, ?_⟩
    rw [mul_one]
    intro x hx
    exact max_le_iff.mp (show max (dist x.1 0) (dist x.2 0) ≤ 2 from hx)

  -- Apply D, then rechart.
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨t, ⟨j, hj, Ψ, hb⟩, _, C, n, ⟨q, _, hq, _, _, _, hc⟩, realizes⟩ :=
    hs (supply_branch hav) s G k ε 1 r hε hrad
  let S := t.slice s
  let R := C.symm ∘ S.step ∘ C
  have semi : Function.Semiconj C R S.step := fun _ => C.apply_symm_apply _
  refine ⟨j, hj, C ⁻¹' S.cut, C ⁻¹' S.src, Ψ ∘ C, R,
    hb.conjugate (sq_pos_of_pos hq) hc,
    fun _ hx => realizes.cut (hr hx), n, realizes.pos, ?_⟩
  intro i
  constructor
  · intro z hz l hl
    rw [mem_preimage, semi.iterate_right l]
    exact (realizes.dom i hz).2 l hl
  · have e : R^[n] = C.symm ∘ S.step^[n] ∘ C := by
      ext z : 1
      exact C.injective ((semi.iterate_right n z).trans (C.apply_symm_apply _).symm)
    rw [e]
    exact realizes.approx i

/-- Assembly of the Symplectic approximation theorem. -/
public theorem from_spec (hf : F.Spec) (he : EpochAPI) (hs : D.Spec) :
    SymplecticApproximation := by
  intro d hd m h hm hm' hh ι _ B g sep hp k ε δ hε hδ K hK
  have : Nonempty (Size d) := by
    rcases hd with rfl | rfl
    · exact ⟨.plane⟩
    · exact ⟨.space⟩
  obtain ⟨s⟩ := this
  exact realize hs s (supply he hf hm hm' hh hδ s) B g sep hp k hε hK

end OAI.MathematicalPhysics.NewtonianGravity.Two.SA
