module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntFieldDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy

-- internal

/-!
# Local Sobolev bounds on sequences

`LDom` is `HDom` on some neighborhood of an ordinary point. Local
estimates (with room to spare) can be assembled into estimates on
compact sets.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology
open scoped Accelerate FastAdditive

open Gauge

variable {d n : ℕ} {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {f : ℋ (X d → E)} {g : ℋ (X d → F)} {x : X d}
  {a b : ℋ ℝ}

/-- Uniform Sobolev bound near an ordinary point. -/
def LDom (n : ℕ) (f : ℋ (X d → E)) (x : X d) (a : ℋ ℝ) : Prop :=
  ∃ s ∈ 𝓝 x, HDom n f s a

theorem RDom.toLocal {s : Set (X d)} (h : HDom n f s a) (hs : s ∈ 𝓝 x) :
    LDom n f x a := /-impl-/
  ⟨_, hs, h⟩

theorem exists_hGeom_ball (x : X d) {r : ℝ} (hr : 0 < r) :
    ∃ L, HGeom (Metric.ball x r) L := /-impl-/
  (lipDomain_ball x hr).hGeom Metric.isBounded_ball

namespace LDom

theorem small (h : LDom n f x a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), HDom n f (Metric.ball x r) a := /-impl-/ by
  obtain ⟨s, hs, hf⟩ := h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)] with r' h'
  exact hf.hMono (Ev.const_iff.mpr ((Metric.ball_subset_ball h').trans hsub))

theorem of_small (h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    0 < r → HDom n f (Metric.ball x r) a) : LDom n f x a := /-impl-/ by
  obtain ⟨r, hr, h⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact (h hr).toLocal (Metric.ball_mem_nhds _ hr)

theorem geom (h : LDom n f x a) :
    ∃ s ∈ 𝓝 x, ∃ L, IsOpen s ∧ HGeom s L ∧ HDom n f s a := /-impl-/ by
  obtain ⟨r, hr, h⟩ := (eventually_mem_nhdsWithin.and h.small).exists
  obtain ⟨L, hL⟩ := exists_hGeom_ball x hr
  exact ⟨_, Metric.ball_mem_nhds x hr, L, Metric.isOpen_ball, hL, h⟩

theorem hasAt (h : LDom n f x a) : Ev (HAt n f x) := /-impl-/
  let ⟨s, hs, hf⟩ := h
  hf.hHas.mono fun hh => ⟨s, hs, hh⟩

theorem const {f : X d → E} (hf : HAt n f x) : LDom n f x 1 := /-impl-/
  let ⟨_, hs, h⟩ := hf
  ⟨_, hs, RDom.const h⟩

theorem trans (h : LDom n f x a) (hab : ordinary.Dom a b) : LDom n f x b := /-impl-/
  let ⟨_, hs, hf⟩ := h
  ⟨_, hs, hf.trans hab⟩

theorem lower (h : LDom n f x a) {m : ℕ} (hm : m ≤ n) : LDom m f x a := /-impl-/
  let ⟨_, hs, hf⟩ := h
  ⟨_, hs, hf.hLower hm⟩

variable {f' : ℋ (X d → E)}

theorem congr (h : LDom n f x a) (he : Ev (f = f')) : LDom n f' x a := /-impl-/
  let ⟨_, hs, hf⟩ := h
  ⟨_, hs, hf.congr he⟩

theorem congr_right (h : LDom n f x a) (he : Ev (a = b)) : LDom n f x b := /-impl-/
  let ⟨_, hs, hf⟩ := h
  ⟨_, hs, hf.congr_right he⟩

theorem zero : LDom n (0 : ℋ (X d → E)) x a := /-impl-/
  ⟨_, univ_mem, RDom.zero⟩

theorem neg (h : LDom n f x a) : LDom n (-f) x a := /-impl-/
  let ⟨_, hs, hf⟩ := h
  ⟨_, hs, hf.neg⟩

theorem congr_cv (h : LDom n f x a)
    (he : ∀ y : ℋ (X d), Cv y x → Ev (f y = f' y)) :
    LDom n f' x a := /-impl-/ by
  obtain ⟨s, hs, he⟩ := Spillover.uniform (fun y => f y = f' y) he
  obtain ⟨t, ht, h⟩ := h
  refine ⟨s ∩ t, inter_mem hs ht,
    (h.hMono (Ev.const_iff.mpr inter_subset_right)).hEq ?_⟩
  evt [he]
  exact fun y hy => he y hy.1

theorem smul {c : ℋ ℝ} (h : LDom n f x a) (hc : ordinary.Dom c b) :
    LDom n (c • f) x (b * a) := /-impl-/
  let ⟨_, hs, hf⟩ := h
  ⟨_, hs, hf.smul hc⟩

theorem smul_one {c : ℋ ℝ} (h : LDom n f x a) (hc : ordinary.Dom c 1) :
    LDom n (c • f) x a := /-impl-/
  (h.smul hc).congr_right (Ev.all (one_mul _))

theorem add (h : LDom n f x a) (h' : LDom n f' x a) :
    LDom n (f + f') x a := /-impl-/
  of_small ((h.small.and h'.small).mono fun _ hr _ => hr.1.add hr.2)

theorem sub (h : LDom n f x a) (h' : LDom n f' x a) :
    LDom n (f - f') x a := /-impl-/
  of_small ((h.small.and h'.small).mono fun _ hr _ => hr.1.sub hr.2)

theorem clm (h : LDom n f x a) (A : E →L[ℝ] F) :
    LDom n (fun y => A (f y)) x a := /-impl-/
  let ⟨_, hs, hf⟩ := h
  ⟨_, hs, hf.hClm A⟩

theorem pair (h : LDom n f x a) (hg : LDom n g x a) :
    LDom n (fun y => (f y, g y)) x a := /-impl-/
  of_small ((h.small.and hg.small).mono fun _ hr _ => hr.1.hPair hr.2)

theorem pi {ι : Type} [Fintype ι] {f : ℋ (ι → X d → E)}
    (h : ∀ i, LDom n (f i) x a) : LDom n (fun y i => f i y) x a := /-impl-/ by
  apply of_small
  filter_upwards [eventually_all.mpr (fun i => (h i).small)] with r hr
  exact fun _ => RDom.hPi hr

theorem vclm {A : ℋ (E →L[ℝ] F)} (h : LDom n f x a) (hA : ordinary.Dom A b) :
    LDom n (fun y => A (f y)) x (b * a) := /-impl-/ by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨_, hs, (RDom.of_bd ?_).trans (hA.norm.mul_real h.hNormDom)⟩
  evt [h.hHas] with hf
  exact ⟨hf.clm A, hf.mem.norm_clm A⟩

theorem constant {v : ℋ E} (hv : ordinary.Dom v a) : LDom n (fun _ => v) x a := /-impl-/ by
  let A : ℋ (ℝ →L[ℝ] E) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have ha : ordinary.Dom A a := hv.mono_left (Ev.all (by intro; simp [A]))
  have h : LDom n (fun _ => (1 : ℝ)) x 1 := .const (CAt.hAt contDiffAt_const)
  exact ((h.vclm ha).congr_right (Ev.all (mul_one _))).congr
    (Ev.all (by intro; funext; exact one_smul ..))

/-- Local control implies norm control on a compact set. -/
theorem compact {K : Set (X d)} (hk : IsCompact K)
    (h : ∀ x ∈ K, LDom n f x a) : HDom n f K a := /-impl-/ by
  choose! U hu hd using h
  obtain ⟨t, ht, hcov⟩ := hk.elim_nhds_subcover (fun x => interior (U x))
    (fun x hx => interior_mem_nhds.mpr (hu x hx))
  have hc (x) (hx : x ∈ K) : ∃ i ∈ t, U i ∈ 𝓝[K] x := by
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨i, hi, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hm)⟩
  have he : Ev (∀ i ∈ t, HOn n f (U i)) :=
    (eventually_all_finset _).mpr fun i hi => (hd i (ht i hi)).hHas
  refine (RDom.of_bd ?_).trans (Dom.sum (f := fun i => hNorm n f (U i)) t
    (fun i hi => (hd i (ht i hi)).hNormDom))
  evt [he]
  exact ⟨hOn_cover hc he, hNorm_cover_nhds hc (fun i hi => (he i hi).mem)⟩

variable {y : ℋ (X d)}

theorem cAt (h : LDom n f x a) (hy : Cv y x) {k : ℕ} (hk : d + 2*k < 2*n) :
    Ev (CAt k f y) := /-impl-/ by
  obtain ⟨s, hs, hd⟩ := h
  have he : Ev (y ∈ interior s) := hy.ev (interior_mem_nhds.mpr hs)
  evt [he, hd.hHas] with he hf
  exact hf.cOn hk y he

theorem pds_dom (h : LDom n f x a) (hy : Cv y x) {w : List (Fin d)}
    (hw : d + 2*w.length < 2*n) : ordinary.Dom (pds w f y) a := /-impl-/ by
  obtain ⟨s, hs, L, -, hg, hd⟩ := h.geom
  have he : Ev (y ∈ interior s) := hy.ev (interior_mem_nhds.mpr hs)
  refine (Dom.of_const (C := hExtCost E d n L) ?_).trans hd.hNormDom
  evt [he, hd.hHas] with he hf
  rw [abs_of_nonneg (hNorm_nonneg ..)]
  exact hf.pds_le hg hw he

theorem eval (h : LDom n f x a) (hy : Cv y x) (hn : d < 2*n) : ordinary.Dom (f y) a := /-impl-/
  h.pds_dom hy (w := []) (by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero])

theorem pder (h : LDom n f x a) (hn : d + 2 < 2*n) (i : Fin d) :
    LDom (n-1) (pd i f) x a := /-impl-/ by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨s, hs, _, ho, -, hd⟩ := h.geom
    refine ⟨_, hs, hd.hPd (hd.hHas.mono fun hf => ?_) i⟩
    exact ho.interior_eq ▸ hf.cOn (k := 1) hn

theorem bil (h : LDom n f x a) (h' : LDom n g x b)
    (hn : d < 2*n) (B : E →L[ℝ] F →L[ℝ] H) :
    LDom n (fun y => B (f y) (g y)) x (a * b) := /-impl-/ by
  have hk : d + 2*n < 2*(n+n) := by omega
  obtain ⟨N, C, -, hc⟩ := hNorm_bilinear E F H d n n n le_rfl le_rfl hk
  apply of_small
  filter_upwards [h.small, h'.small] with r hf hg hr
  obtain ⟨L, hL⟩ := exists_hGeom_ball x hr
  refine (RDom.of_bd ?_).trans
    ((hf.hNormDom.const_mul (C * L ^ N * ‖B‖)).mul_real hg.hNormDom)
  evt [hf.hHas, hg.hHas] with f' g'
  exact ⟨f'.bilinear g' hL B le_rfl le_rfl hk, hc B hL f'.mem g'.mem⟩

theorem comp (h : LDom n f x 1) (hn : d + 2 < 2*n)
    {p : E → F} (hp : ContDiff ℝ n p) :
    LDom n (fun y => p (f y)) x 1 := /-impl-/ by
  obtain ⟨s, hs, L, -, hL, hf⟩ := h.geom
  obtain ⟨R, -, he⟩ := hf.exists_const
  obtain ⟨C, -, hc⟩ := hNorm_postcomp_ball hL hn hp R
  refine ⟨_, hs, RDom.of_const (C := C) ?_⟩
  evt [he]
  simp only [abs_one, mul_one] at he ⊢
  have hm : HOn n f s := he.has
  exact ⟨hm.postcomp hL hn (fun _ _ => hp.contDiffAt), hc hm he.le⟩

theorem comp_at (h : LDom n f x 1) (hn : d + 2 < 2*n)
    {z : E} (hz : ∀ y : ℋ (X d), Cv y x → Cv (f y) z)
    {p : E → F} (hp : CAt n p z) :
    LDom n (fun y => p (f y)) x 1 := /-impl-/ by
  obtain ⟨g, hg, he⟩ := hp.extend_nat
  exact (h.comp hn hg).congr_cv (fun y hy => (hz y hy).eventually he.symm)

/-- Jointly Cⁿ fields give local Sobolev bounds along converging parameters. -/
theorem param (hn : d + 2 < 2*n) {z : ℋ E} {z₀ : E} (hz : Cv z z₀)
    {p : E × X d → F} (hp : CAt n p (z₀, x)) :
    LDom n (fun y => p (z, y)) x 1 := /-impl-/
  ((constant hz.dom).pair (const (CAt.hAt contDiffAt_id))).comp_at hn
    (fun _ hy => hz.prodMk_nhds hy) hp

theorem dilate {c : ℋ ℝ} {c₀ : ℝ} (h : LDom n f (c₀ • x) a)
    (hc : Cv c c₀) (hc₀ : c₀ ≠ 0) :
    LDom n (fun y => f (c • y)) x a := /-impl-/ by
  obtain ⟨u, hu, hf⟩ := h
  obtain ⟨s, hs, he⟩ := Spillover.uniform (l := 𝓝 x) (fun y => c • y ∈ u)
    (fun y hy => (hc.smul hy).eventually hu)
  let p (r : ℝ) := Real.sqrt (|r|⁻¹ ^ d) * max 1 |r| ^ n
  have hc' : Cv (p c) (p c₀) :=
    (((hc.abs.inv₀ (abs_ne_zero.mpr hc₀)).pow d).sqrt).mul ((cv_const.max hc.abs).pow n)
  have hd : ordinary.Dom (p c * hNorm n f u) a :=
    (hc'.dom.mul_real hf.hNormDom).congr_right (Ev.all (one_mul _))
  have hz : Ev (c ≠ 0) := hc.eventually (eventually_ne_nhds hc₀)
  refine ⟨_, hs, (RDom.of_bd ?_).trans hd⟩
  evt [hz, he, hf.hHas] with hz he h
  exact ⟨h.dilate hz (fun _ => he _), h.mem.norm_dilate hz (fun y hy => he y (interior_subset hy))⟩

end LDom

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
