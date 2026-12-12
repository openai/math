import OAI.Geometry.Skein.EnhancedSewing.PhasedPoints
import OAI.Geometry.Skein.FramedFamily.RegularFamilies
import OAI.Topology.HermitianLine.Homotopy

/-!
The phase of a regular framing determines a line bundle and, for a compact framing, a compactly
supported cohomology class in degree two.
-/

/-! Ratio lemma for meridian phases of two definitions of a family regular value. -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open TangleCategory
open SeparatingCut.Phases (unitDirection unitDirection_near contAt_unitDirection)

variable {k l m n : ℕ} {P : OpenManifold k} {A : OpenManifold l} {B : OpenManifold m}
  {Q : OpenManifold n}

theorem strict_bound {f : A.X → Skein.Euclidean n} {x : A.X}
    (h : ContMDiffAt A.atlas.I (TangleCategory.Euclidean n).atlas.I 1 f x)
    {r : ℝ} (hr : 0 < r) :
    let c := extChartAt A.atlas.I x
    ∀ᶠ p in 𝓝 (x, x),
      ‖f p.1 - f p.2 - (show Skein.Euclidean n from derivAt A (TangleCategory.Euclidean n) f x
          (c p.1 - c p.2))‖ ≤
      r * ‖c p.1 - c p.2‖ := by
  intro c
  let F := writtenInExtChartAt A.atlas.I (TangleCategory.Euclidean n).atlas.I x f
  have s := (contMDiffAt_iff.mp h).2
  have j := ((h.mdifferentiableAt (by simp)).hasMFDerivAt).2
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at s
  rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at j
  have t : HasStrictFDerivAt F (derivAt A (TangleCategory.Euclidean n) f x) (c x) := by
    change ContDiffAt ℝ 1 F (c x) at s
    have hh := s.hasStrictFDerivAt (by simp)
    rw [j.fderiv] at hh
    exact hh
  have u : Tendsto c (𝓝 x) (𝓝 (c x)) := continuousAt_extChartAt _
  have e : ∀ᶠ y in 𝓝 x, F (c y) = f y := by
    filter_upwards [extChartAt_source_mem_nhds (I := A.atlas.I) x] with y hy
    change f (c.symm (c y)) = _
    rw [c.left_inv hy]
  rw [nhds_prod_eq]
  filter_upwards [((u.comp tendsto_fst).prodMk_nhds (u.comp tendsto_snd)).eventually
    (t.isLittleO.def hr), tendsto_fst.eventually e, tendsto_snd.eventually e]
    with p hp h₁ h₂
  rw [← h₁, ← h₂]
  exact hp

abbrev COneAt (A : OpenManifold l) (B : OpenManifold m) (f : A.X → B.X) :=
  ContMDiffAt A.atlas.I B.atlas.I 1 f

theorem strict_scale {f : A.X × Skein.Euclidean n → Skein.Euclidean n} {x : A.X}
    (h : COneAt (A.prod (TangleCategory.Euclidean n)) (TangleCategory.Euclidean n) f (x, 0))
    (dj : derivAt (TangleCategory.Euclidean n) (TangleCategory.Euclidean n) (f ∘ Prod.mk x) 0 =
        .id ℝ _)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (x, (0 : Skein.Euclidean n)), ‖f p - f (p.1, 0) - p.2‖ ≤ r * ‖p.2‖ := by
  let c :=
    extChartAt (M := (A.prod (TangleCategory.Euclidean n)).X)
      (A.prod (TangleCategory.Euclidean n)).atlas.I (x, (0 : Skein.Euclidean n))
  have t :
      Tendsto (fun p : A.X × Skein.Euclidean n => (p, (p.1, (0 : Skein.Euclidean n)))) (𝓝 (x, 0))
        (𝓝 ((x, 0), (x, 0))) :=
    (continuous_id.prodMk (continuous_fst.prodMk continuous_const)).continuousAt
  have j :
      derivAt (TangleCategory.Euclidean n) (TangleCategory.Euclidean n) (f ∘ Prod.mk x)
        (0 : Skein.Euclidean n) =
      (derivAt (A.prod (TangleCategory.Euclidean n)) (TangleCategory.Euclidean n) f (x, 0)).comp (derivAt (TangleCategory.Euclidean n) (A.prod (TangleCategory.Euclidean n)) (Prod.mk x) 0) :=
    mfderiv_comp (M' := (A.prod (TangleCategory.Euclidean n)).X) _ (h.mdifferentiableAt (by simp)) smoothAt_slice.diff
  rw [dj] at j
  filter_upwards [t.eventually (strict_bound h hr)] with p hp
  have e : c p - c (p.1, 0) = (0, p.2) := by
    apply Prod.ext
    · exact sub_self _
    exact sub_zero _
  have i := DFunLike.congr_fun j.symm p.2
  erw [ContinuousLinearMap.comp_apply, d_slice_apply] at i
  erw [e, i, show ‖((0 : ModelSpace A), p.2)‖ = ‖p.2‖ by simp [Prod.norm_def]] at hp
  exact hp

theorem turn_ratio {f g : A.X → Skein.Euclidean 2} {x : A.X} {U : Set A.X}
    {r : A.X × Skein.Euclidean 2 → A.X}
    (hr : SmoothAt (A.prod (TangleCategory.Euclidean 2)) A r (x, 0))
    (hf : ContinuousAt f x) (fz : f x = 0)
    (fix : ∀ᶠ y in 𝓝 x, r (y, f y) = y)
    (hg : ContMDiffAt A.atlas.I (TangleCategory.Euclidean 2).atlas.I 1 g x)
    (dg : derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) (g ∘ r ∘ Prod.mk x) 0 =
        .id ℝ _)
    (gone : ∀ᶠ y in 𝓝[U] x, g (r (y, 0)) = 0)
    (hx : x ∈ U) :
    ContinuousWithinAt ((unitDirection ∘ g) / (unitDirection ∘ f)) U x := by
  have rz : r (x,0) = x := by rw [← fz]; exact fix.self_of_nhds
  have gz : g x = 0 := (congrArg g rz.symm).trans (gone.self_of_nhdsWithin hx)
  change Tendsto _ _ (𝓝 (unitDirection (g x) / unitDirection (f x)))
  rw [gz, fz, div_self', Metric.tendsto_nhds]
  intro ε hε
  have δ : 0 < ε / 3 := by positivity
  have t : Tendsto (fun y => (y, f y)) (𝓝[U] x) (𝓝 (x, (0 : Skein.Euclidean 2))) :=
    fz ▸ (tendsto_id.prodMk_nhds hf).mono_left nhdsWithin_le_nhds
  have gc :=
    ContMDiffAt.comp (show (A.prod (TangleCategory.Euclidean 2)).X from (x,
          (0 : Skein.Euclidean 2)))
    (by rw [rz]; exact hg : ContMDiffAt _ (TangleCategory.Euclidean 2).atlas.I 1 g _)
    (hr.atPoint.of_le (by simp))

  filter_upwards [t.eventually (strict_scale gc dg δ), gone,
      fix.filter_mono nhdsWithin_le_nhds] with y hy gy fy
  have w : ‖g y - f y‖ ≤ (ε / 3) * ‖f y‖ := by
    simpa only [comp_apply, fy, gy, sub_zero] using hy
  exact (unitDirection_near δ w).trans_lt (by linarith)

private theorem chain_cOneAt {f : A.X → B.X} {g : B.X → Q.X} {x : A.X}
    (hf : COneAt A B f x) (hg : COneAt B Q g (f x)) :
    derivAt A Q (g ∘ f) x = (derivAt B Q g (f x)).comp (derivAt A B f x) :=
  mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))

theorem SmoothAt.cOneAt {f : A.X → B.X} {x} (h : SmoothAt A B f x) : COneAt A B f x :=
  h.atPoint.of_le (by simp)

theorem COneAt.after {f : A.X → B.X} {g : B.X → Q.X} {x}
    (h : COneAt B Q g (f x)) (hf : SmoothAt A B f x) : COneAt A Q (g ∘ f) x :=
  h.comp x hf.cOneAt

theorem COneAt.vert {f : P.X × A.X → B.X} {p x}
    (h : COneAt (P.prod A) B f (p, x)) : COneAt A B (f ∘ Prod.mk p) x :=
  h.after smoothAt_slice

theorem SmoothAt.reset {f : P.X × A.X → B.X} {z} (h : SmoothAt (P.prod A) B f z)
    (sur : Surjective (derivAt A B (f ∘ Prod.mk z.1) z.2)) :
    ∃ r : (P.X × A.X) × B.X → A.X, SmoothAt ((P.prod A).prod B) A r (z, f z) ∧
      (∀ᶠ y in 𝓝 z, r (y, f y) = y.2) ∧
      ∀ᶠ p in 𝓝 (z, f z), f (p.1.1, r p) = p.2 := by

  obtain ⟨g, hg⟩ := h.slice.split sur
  let D := (TangleCategory.Euclidean (l-m)).prod B
  have s : SmoothAt (P.prod A) (TangleCategory.Euclidean (l-m)) (g ∘ Prod.snd) z :=
    hg.smoothAt.fst.comp smoothAt_snd
  have e := (s.pair h).localDiffeoAt_over hg
  let reset (p : (P.X × A.X) × B.X) := (p.1.1, (g p.1.2, p.2))
  have hr : SmoothAt ((P.prod A).prod B) (P.prod D) reset (z, f z) :=
    smoothAt_fst.fst.pair ((s.comp (A := (P.prod A).prod B) (x := (z, f z)) (f := Prod.fst) smoothAt_fst).pair smoothAt_snd)
  refine ⟨_, (e.localDiffeoAt_inv.smoothAt.comp (A := (P.prod A).prod B) (B := P.prod D)
        (x := (z, f z)) (f := reset) hr).snd, ?_, ?_⟩
  · exact e.left.mono fun _ i => congrArg Prod.snd i
  · filter_upwards [hr.continuous.eventually e.right] with p i
    have j := congrArg Prod.fst i
    change (e.inv (reset p)).1 = p.1.1 at j
    rw [← j]
    exact congrArg (fun t => t.2.2) i

variable {f g : P.X × A.X → Skein.Euclidean 2} {z : P.X × A.X}
variable {w : P.X → Frame A} {s : Set P.X}

theorem turn_family
    (hf : SmoothAt (P.prod A) (TangleCategory.Euclidean 2) f z) (fz : f z = 0)
    (hg : COneAt (P.prod A) (TangleCategory.Euclidean 2) g z)
    (jet : derivAt A (TangleCategory.Euclidean 2) (f ∘ Prod.mk z.1) z.2 =
        derivAt A (TangleCategory.Euclidean 2) (g ∘ Prod.mk z.1) z.2)
    (sur : Surjective (derivAt A (TangleCategory.Euclidean 2) (f ∘ Prod.mk z.1) z.2))
    (v : ∀ᶠ y in fiberNhds s z, f y = 0 → g y = 0)
    (hz : z.1 ∈ s) :
    ContinuousWithinAt ((unitDirection ∘ g) / (unitDirection ∘ f)) (Prod.fst ⁻¹' s) z := by
  obtain ⟨r, hr, fix, hit⟩ := hf.reset sur
  rw [fz] at hr hit
  have rz : r (z,0) = z.2 := by rw [← fz]; exact fix.self_of_nhds
  let R (p : (P.X × A.X) × Skein.Euclidean 2) := (p.1.1, r p)
  have hs : SmoothAt ((P.prod A).prod (TangleCategory.Euclidean 2)) (P.prod A) R (z, 0) :=
    smoothAt_fst.fst.pair hr
  apply turn_ratio hs hf.continuous fz (fix.mono fun _ e => Prod.ext rfl e) hg _ _ hz
  · let k := r ∘ Prod.mk z
    have fk : (f ∘ Prod.mk z.1) ∘ k =ᶠ[𝓝 0] id :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hit

    have e : k 0 = z.2 := rz
    change derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) ((g ∘ Prod.mk z.1) ∘
        k) 0 = _
    have hf' := hf.cOneAt.vert
    have hg' := hg.vert
    rw [← e] at hf' hg'
    rw [chain_cOneAt (f := k) hr.cOneAt.vert hg', e, ← jet, ← e,
      ← chain_cOneAt (f := k) hr.cOneAt.vert hf', d_congr fk, d_id]
  · have lt : Tendsto (fun y => (y, (0 : Skein.Euclidean 2))) (fiberNhds s z) (𝓝 (z, 0)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    have hz' : R (z, 0) = z := Prod.ext rfl rz
    have lt' : Tendsto (fun y => R (y, 0)) (fiberNhds s z) (fiberNhds s z) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have a := hs.continuous.tendsto.comp lt
        rwa [hz'] at a,
        self_mem_nhdsWithin⟩
    filter_upwards [lt'.eventually v, lt.eventually hit] with _ a b using a b

end

end OAI.Geometry.Skein.FramedFamily

/-! Phase line of a family. -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology _root_.Manifold
open Function hiding support
open scoped ContDiff
open TangleCategory
open SeparatingCut.Phases (unitDirection unitDirection_near contAt_unitDirection)

variable {k l m n : ℕ} {P : OpenManifold k} {A : OpenManifold l} {B : OpenManifold m}
  {Q : OpenManifold n}

open OAI.Topology.HermitianLine

open Classical in
private def localPhase (P : OpenManifold k) (A : OpenManifold l) (s : Set P.X)
    (w : P.X → Frame A) (z : P.X × A.X) : P.X × A.X → Circle :=
  if z.2 ∈ support (w z.1) then
    if h : RegularFamilyAt P A s w z then unitDirection ∘ h.choose else 1
  else 1

def familyPhaseLine (P : OpenManifold k) (A : OpenManifold l) (s : Set P.X)
    (w : P.X → Frame A) : Line (P.X × A.X) :=
  Line.model (localPhase P A s w)

section
variable {s : Set P.X} {w w' : P.X → Frame A} {z : P.X × A.X}
  {f g : P.X × A.X → Skein.Euclidean 2} {U : Set (P.X × A.X)}

theorem view_familyPhaseLine_off (hz : z.2 ∉ support (w z.1)) :
    Line.view U z (familyPhaseLine P A s w) = 1 := by
  rw [familyPhaseLine, Line.view_model, localPhase, ite_eq_right hz, map_one]

theorem familyPhaseLine_off (hz : z.2 ∉ support (w z.1)) :
    (familyPhaseLine P A s w).SectionAt 1 z := by
  unfold Line.SectionAt Line.SectionWithinAt
  rw [map_one, view_familyPhaseLine_off hz]

theorem familyPhaseLine_off_eqOn (h : ∀ z ∈ U, z.2 ∉ support (w z.1)) :
    (familyPhaseLine P A s w).EqOn 1 U :=
  fun _ hz => (view_familyPhaseLine_off (h _ hz)).trans (map_one _).symm

theorem RegularFamilyAt.phase
    (hw : RegularFamilyAt P A s w z) (hz : z.1 ∈ s) (mem : z.2 ∈ support (w z.1))
    (hf : COneAt (P.prod A) (TangleCategory.Euclidean 2) f z)
    (v : ∀ᶠ y in fiberNhds s z, y.2 ∈ support (w y.1) → f y = 0)
    (dj : derivAt A (TangleCategory.Euclidean 2) (f ∘ Prod.mk z.1) z.2 = w z.1 z.2) :
    (familyPhaseLine P A s w).SectionWithinAt (unitDirection ∘ f) (Prod.fst ⁻¹' s) z := by
  rw [Line.SectionWithinAt, familyPhaseLine, Line.view_model, localPhase, ite_eq_left mem,
      dite_eq_left hw, germ_eq]
  have h : DefinesFamilyAt P A s w hw.choose z := hw.choose_spec
  obtain ⟨sr, j⟩ := h.jet hz mem
  refine turn_family h.1 ((h.test hz).2 mem) hf (j.trans dj.symm) ?_ ?_ hz
  · exact j.symm ▸ sr
  filter_upwards [v, self_mem_nhdsWithin, h.near.filter_mono nhdsWithin_le_nhds]
    with y vy hy hh
  exact vy ∘ (hh.test hy).1

theorem DefinesFamilyAt.phase (h : DefinesFamilyAt P A s w f z) (hz : z.1 ∈ s) :
    (familyPhaseLine P A s w).SectionWithinAt (unitDirection ∘ f) (Prod.fst ⁻¹' s) z := by
  by_cases mem : z.2 ∈ support (w z.1)
  · refine RegularFamilyAt.phase ⟨f, h⟩ hz mem h.1.cOneAt ?_ (h.jet hz mem).2
    filter_upwards [self_mem_nhdsWithin, h.near.filter_mono nhdsWithin_le_nhds]
      with y hy hh using (hh.test hy).2

  · refine ((familyPhaseLine_off mem).within _).sectionWithinAt_iff_ratio.mpr ?_
    rw [div_one]
    exact ((contAt_unitDirection (mt (h.test hz).1 mem)).comp h.1.continuous).continuousWithinAt

theorem familyPhaseLine_bundleOn (hs : ∀ z ∈ U, z.1 ∈ s)
    (hw : ∀ z ∈ U, RegularFamilyAt P A s w z) :
    (familyPhaseLine P A s w).LocallyTrivialOn U := by
  intro z hz
  obtain ⟨f, h⟩ := hw _ hz
  refine ⟨unitDirection ∘ f, {y | DefinesFamilyAt P A s w f y} ∩ U,
    inter_mem (mem_nhdsWithin_of_mem_nhds h.near) self_mem_nhdsWithin,
    fun y hy => ?_⟩
  exact ((show DefinesFamilyAt _ _ _ _ _ _ from hy.1).phase (hs _ hy.2)).mono
    (fun _ hm => hs _ hm.2)

theorem RegularFamily.bundleOn (h : RegularFamily P A s w) :
    (familyPhaseLine P A s w).LocallyTrivialOn (Prod.fst ⁻¹' s) := familyPhaseLine_bundleOn
      (fun _ => id) h

theorem RegularFamilyAt.view_congr {t : Set P.X}
    (h : RegularFamilyAt P A s w z) (hz : z.1 ∈ t) (hs : s ∈ 𝓝[t] z.1)
    (e : ∀ᶠ y in fiberNhds t z, w y.1 y.2 = w' y.1 y.2)
    (hU : Prod.fst ⁻¹' t ∈ 𝓝[U] z) :
    Line.view U z (familyPhaseLine P A s w) = Line.view U z (familyPhaseLine P A t w') := by
  obtain ⟨f, h⟩ := h

  have l : Prod.fst ⁻¹' s ∈ fiberNhds t z :=
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)) hs
  exact (((h.phase (mem_of_mem_nhdsWithin hz hs)).enlarge l).enlarge hU).symm.trans
    ((((h.mono hs).congr e).phase hz).enlarge hU)

theorem RegularFamilyAt.familyPhaseLine_reparam
    {i : Q.X → P.X} {t : Set Q.X} {q : Q.X × A.X} {a : Q.X → Frame A}
    {V : Set (Q.X × A.X)}
    (hw : RegularFamilyAt P A s w (i q.1, q.2))
    (hq : q.1 ∈ t) (hi : SmoothGermWithin Q P i t q.1) (hs : ∀ᶠ y in 𝓝[t] q.1, i y ∈ s)
    (e : ∀ᶠ y in fiberNhds t q, w (i y.1) y.2 = a y.1 y.2)
    (hV : Prod.fst ⁻¹' t ∈ 𝓝[V] q) :
    Line.view V q ((familyPhaseLine P A s w).pull fun y => (i y.1, y.2)) =
    Line.view V q (familyPhaseLine Q A t a) := by
  let g (y : Q.X × A.X) := (i y.1, y.2)
  obtain ⟨f, h⟩ := hw
  have fst : Tendsto (fun y : Q.X × A.X => y.1) (fiberNhds t q) (𝓝[t] q.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ => id)

  have gt : Tendsto g (fiberNhds t q) (fiberNhds s (g q)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((hi.continuous hq).tendsto.comp fst).prodMk_nhds continuous_snd.continuousWithinAt,
        fst.eventually hs⟩
  refine (((h.phase (hs.self_of_nhdsWithin hq)).pull' (p := g) (y := q) gt).enlarge hV).symm.trans
    ?_
  obtain ⟨j, hj, d⟩ := hi
  let b (y : Q.X × A.X) := (j y.1, y.2)
  have hb : SmoothAt (Q.prod A) (P.prod A) b q :=
    (hj.comp (f := Prod.fst) (x := q) smoothAt_fst).pair smoothAt_snd
  rw [← d.eq_of_nhdsWithin hq] at h
  have cut : DefinesFamilyAt Q A t a (f ∘ b) q := by
    apply DefinesFamilyAt.congr (w := w ∘ i) _ e
    refine ⟨SmoothAt.comp (B := P.prod A) h.1 hb, ?_⟩
    filter_upwards [hb.continuous.eventually h.2,
      continuous_fst.continuousAt.eventually (eventually_nhdsWithin_iff.mp (hs.and d))]
      with y hye hyd hy
    simp only [comp_apply, ← (hyd hy).2]
    exact hye (by change j y.1 ∈ s; rw [(hyd hy).2]; exact (hyd hy).1)
  refine ((cut.phase hq).congr' hq ?_).enlarge hV
  exact (fst.eventually d).mono fun y i => congrArg (unitDirection ∘ f) (Prod.ext i.symm rfl)

end

theorem RegularFamilyAt.familyPhaseLine_pull
    {s : Set P.X} {w : P.X → Frame B} {a : P.X → Frame A}
    {F : P.X × A.X → B.X} {z} {U}

    (hw : RegularFamilyAt P B s w (FramedFamily.over F z))
    (hz : z.1 ∈ s) (hF : SmoothGermWithin (P.prod A) B F (Prod.fst ⁻¹' s) z)
    (trans : F z ∈ support (w z.1) → Surjective (pullFamily A B F w z.1 z.2))
    (e : ∀ᶠ y in fiberNhds s z, pullFamily A B F w y.1 y.2 = a y.1 y.2)
    (hU : Prod.fst ⁻¹' s ∈ 𝓝[U] z) :
    Line.view U z ((familyPhaseLine P B s w).pull (FramedFamily.over F)) =
    Line.view U z (familyPhaseLine P A s a) := by
  obtain ⟨f, h⟩ := hw
  refine (((h.phase hz).pull' (hF.over_tends hz)).enlarge hU).symm.trans ?_
  obtain ⟨G, hG, d⟩ := hF
  have r := pullFamily_germ d w
  rw [← d.eq_of_nhdsWithin hz, ← r.self_of_nhdsWithin hz] at trans
  have eq : FramedFamily.over G z = FramedFamily.over F z := Prod.ext rfl (d.eq_of_nhdsWithin hz)
  rw [← eq] at h
  have cut := (h.pull hz hG trans).congr (EventuallyEq.trans r e)
  refine ((cut.phase hz).congr' hz ?_).enlarge hU
  exact d.mono fun y i => congrArg (unitDirection ∘ f) (Prod.ext rfl i.symm)

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology _root_.Manifold
open Function hiding support
open scoped ContDiff
open TangleCategory
open SeparatingCut.Phases (unitDirection unitDirection_near contAt_unitDirection)

variable {k l m n : ℕ} {P : OpenManifold k} {A : OpenManifold l} {B : OpenManifold m}
  {Q : OpenManifold n}

open OAI.Topology.HermitianLine EnhancedSewing

def phaseLine (A : OpenManifold l) (a : Frame A) : Line A.X :=
  (familyPhaseLine R A univ (fun _ => a)).pull (Prod.mk (0 : ℝ))

variable {a a' : Frame A} {b : Frame B} {x : A.X} {U : Set A.X}

theorem phaseLine_off (h : x ∉ support a) : (phaseLine A a).SectionAt 1 x :=
  (familyPhaseLine_off (P := R) (w := fun _ => a) (s := univ) (z := ((0 : ℝ), x)) h).pullAt
    (p := Prod.mk (0 : ℝ)) (continuous_const.prodMk continuous_id).continuousAt

theorem view_phaseLine_off (h : x ∉ support a) : Line.view U x (phaseLine A a) = 1 :=
  ((phaseLine_off h).within U).symm.trans (map_one _)

theorem phaseLine_off_eqOn (h : ∀ x ∈ U, x ∉ support a) :
    (phaseLine A a).EqOn 1 U :=
  fun _ hx => (view_phaseLine_off (h _ hx)).trans (map_one _).symm

theorem phaseLine_zero (A : OpenManifold l) : phaseLine A 0 = 1 :=
  Line.eqOn_univ.mp (phaseLine_off_eqOn (fun _ _ h => h rfl))

theorem phaseLine_bundleOn (h : ∀ x ∈ U, RegularFrameAt A a x) :
    (phaseLine A a).LocallyTrivialOn U :=
  (familyPhaseLine_bundleOn (P := R) (w := fun _ => a) (s := univ) (U := Prod.snd ⁻¹' U)
      (fun _ _ => trivial)
    (fun _ hy => (h _ hy).family)).pull
    ((continuous_const.prodMk continuous_id).continuousOn) (fun _ => id)

theorem phaseLine_bundle (h : ∀ x, RegularFrameAt A a x) : (phaseLine A a).LocallyTrivial :=
  phaseLine_bundleOn (fun _ _ => h _)

theorem RegularFrameAt.normal (h : RegularFrameAt A a x) (hx : x ∈ support a) :
    ∃ f, NormalEquation a x f :=
  let ⟨f, s, c⟩ := h
  ⟨f, s.cOneAt, c.mono (fun _ q => q.1.mpr), (c.self_of_nhds.2 hx).2⟩

theorem RegularFrameAt.phase (h : RegularFrameAt A a x) (hx : x ∈ support a)
    {f : A.X → Skein.Euclidean 2} (hf : NormalEquation a x f) :
    (phaseLine A a).SectionAt (unitDirection ∘ f) x := by
  let z := ((0 : ℝ), x)
  have hp : RegularFamilyAt R A univ (fun _ => a) z := h.family
  have n : COneAt A (TangleCategory.Euclidean 2) f x := hf.1
  exact (hp.phase trivial hx
    (n.after (A := R.prod A) (x := z) (f := Prod.snd) smoothAt_snd)
    ((show Tendsto Prod.snd (fiberNhds univ z) (𝓝 x) from continuous_snd.continuousWithinAt).eventually hf.2.1) hf.2.2).pull
    (p := Prod.mk (0 : ℝ)) (y := x)
    (continuous_const.prodMk continuous_id).continuousWithinAt (fun _ _ => trivial)

theorem compatiblePhase_lit_iff (h : ∀ x ∈ U, x ∈ support a → RegularFrameAt A a x)
    {u : A.X → Circle} :
    CompatiblePhase .lifted a U u ↔ (phaseLine A a).SectionOn u U := by
  constructor
  · intro g x hx
    by_cases mem : x ∈ support a
    · obtain ⟨f, hf⟩ := (h _ hx mem).normal mem
      exact (((h _ hx mem).phase mem hf).within U).sectionWithinAt_iff_ratio.mpr
        (g.onSheet rfl x hx mem f hf)

    · apply ((phaseLine_off mem).within U).sectionWithinAt_iff_ratio.mpr
      rw [div_one]
      exact g.off _ hx mem
  · intro g
    refine ⟨by simp, fun x hx off => ?_, fun _ x hx mem f hf =>
      (g x hx).continuous (((h x hx mem).phase mem hf).within U)⟩
    simpa only [div_one] using (g x hx).continuous ((phaseLine_off off).within U)

theorem compatiblePhase_bare_iff {u : A.X → Circle} : CompatiblePhase .bare a U u ↔ u = 1 :=
  ⟨fun h => h.bare_eq_one rfl, by
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => continuousWithinAt_const,by simp⟩⟩

theorem compatiblePhase_iff {h : PhaseMode} (hu : ∀ x ∈ U, x ∈ support a → RegularFrameAt A a x)
    {u : A.X → Circle} :
    CompatiblePhase h a U u ↔
      (h = .bare → u = 1) ∧ (h = .lifted → (phaseLine A a).SectionOn u U) := by
  cases h <;> simp [compatiblePhase_bare_iff, compatiblePhase_lit_iff hu]

theorem RegularFrameAt.view_congr (h : RegularFrameAt A a x) (e : a =ᶠ[𝓝 x] a') :
    Line.view U x (phaseLine A a) = Line.view U x (phaseLine A a') := by
  have iff' : x ∈ support a ↔ x ∈ support a' := by simp [support,e.eq_of_nhds]
  by_cases mem : x ∈ support a
  · obtain ⟨f, hf⟩ := h.normal mem
    refine ((h.phase mem hf).within U).symm.trans
      (((h.congr e).phase (iff'.mp mem) ?_).within U)
    refine ⟨hf.1, ?_, hf.2.2.trans e.eq_of_nhds⟩

    filter_upwards [hf.2.1, e] with y hy ey
    simpa only [support, ey] using hy
  · rw [view_phaseLine_off mem, view_phaseLine_off (iff'.not.mp mem)]

variable {s : Set P.X} {w : P.X → Frame A} {z : P.X × A.X}

theorem RegularFrameAt.familyPhaseLine_const {V : Set (P.X × A.X)} (h : RegularFrameAt A a z.2)
    (hz : z.1 ∈ s) (hV : Prod.fst ⁻¹' s ∈ 𝓝[V] z) :
    Line.view V z (familyPhaseLine P A s (fun _ => a)) =
      Line.view V z ((phaseLine A a).pull Prod.snd) := by
  let T : P.X × A.X → ℝ × A.X := fun y => (0, y.2)
  have h' : RegularFamilyAt R A univ (fun _ => a) (T z) := h.family (P := R) (z := T z)
  rw [phaseLine, ← Line.pull_comp _ _ continuous_snd]
  exact (h'.familyPhaseLine_reparam (q := z) (Q := P) (P := R) (a := fun _ => a) (s := univ)
      (i := fun _ => (0 : ℝ)) hz (smoothAt_const _).smoothGermWithin
    (.of_forall fun _ => trivial) (.of_forall fun _ => rfl) hV).symm

theorem RegularFamilyAt.phaseLine_slice {p : P.X} (h : RegularFamilyAt P A s w (p, x))
    (hp : p ∈ s) :
    Line.view U x ((familyPhaseLine P A s w).pull (Prod.mk p)) =
      Line.view U x (phaseLine A (w p)) := by
  obtain ⟨f, hf⟩ := h
  refine ((hf.phase hp).pull (p := Prod.mk p)
    (continuous_const.prodMk continuous_id).continuousWithinAt
    (fun _ _ => hp)).symm.trans ?_

  by_cases mem : x ∈ support (w p)
  · have hv := RegularFamilyAt.slice ⟨_, hf⟩ hp
    refine (hv.phase (f := f ∘ Prod.mk p) mem ?_).within U
    exact ⟨hf.1.slice.cOneAt,
      ((continuous_const.prodMk continuous_id).continuousAt.eventually hf.2).mono
        (fun _ hy => (hy hp).1.mpr), (hf.jet hp mem).2⟩
  · change (phaseLine A _).SectionWithinAt (unitDirection ∘ (f ∘ Prod.mk p)) U x
    apply ((phaseLine_off mem).within U).sectionWithinAt_iff_ratio.mpr
    rw [div_one]
    exact ((contAt_unitDirection (mt (hf.test hp).mp mem)).comp (f := f ∘ Prod.mk p)
        (x := x) hf.1.slice.continuous).continuousWithinAt

theorem RegularFrameAt.familyPhaseLine_phaseLine
    {F : P.X × A.X → B.X} {V : Set (P.X × A.X)}
    (hw : RegularFrameAt B b (F z))
    (hz : z.1 ∈ s) (hF : SmoothGermWithin (P.prod A) B F (Prod.fst ⁻¹' s) z)
    (trans : F z ∈ support b → Surjective (pullFamily A B F (fun _ => b) z.1 z.2))
    (e : ∀ᶠ y in fiberNhds s z, pullFamily A B F (fun _ => b) y.1 y.2 = w y.1 y.2)
    (hV : Prod.fst ⁻¹' s ∈ 𝓝[V] z) :
    Line.view V z ((phaseLine B b).pull F) =
    Line.view V z (familyPhaseLine P A s w) := by
  rw [← RegularFamilyAt.familyPhaseLine_pull hw.family hz hF trans e hV]
  let g := (phaseLine B b).repr (F z)

  have hx : (familyPhaseLine P B s (fun _ => b)).SectionWithinAt (g ∘ Prod.snd)
      (Prod.fst ⁻¹' s) (FramedFamily.over F z) := by
    rw [Line.SectionWithinAt, hw.familyPhaseLine_const (z := FramedFamily.over F z) hz self_mem_nhdsWithin]
    rfl
  exact (hx.pull' (hF.over_tends hz)).enlarge hV

theorem RegularFrameAt.phaseLine_pull {f : A.X → B.X}
    (h : RegularFrameAt B b (f x))
    (hf : SmoothAt A B f x)
    (trans : f x ∈ support b → Surjective (pullFrame A f b x))
    (e : pullFrame A f b =ᶠ[𝓝 x] a) :
    Line.view U x ((phaseLine B b).pull f) = Line.view U x (phaseLine A a) := by
  let g := (phaseLine B b).repr (f x)
  change (phaseLine A a).SectionWithinAt (g ∘ f) U x
  let F : R.X × A.X → B.X := f ∘ Prod.snd
  have hF : SmoothAt (R.prod A) B F ((0 : ℝ), x) :=
    hf.comp smoothAt_snd
  have E := h.familyPhaseLine_phaseLine (P := R) (z := ((0 : ℝ), x)) (F := F) (w := fun _ => a)
    (s := univ) trivial hF.smoothGermWithin trans
    ((show Tendsto Prod.snd (fiberNhds univ ((0 : ℝ), x)) (𝓝 x) from continuous_snd.continuousWithinAt).eventually e) (V := univ) (by simp)
  have j : (familyPhaseLine R A univ (fun _ => a)).SectionAt (g ∘ F) ((0 : ℝ), x) := E
  exact j.pull (p := Prod.mk (0 : ℝ))
    (continuous_const.prodMk continuous_id).continuousWithinAt
    (mapsTo_univ ..)

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
variable {m n : ℕ}

structure CompactFraming (M : OpenManifold m) (w : Frame M) : Prop where
  frameRegularity : ∀ x, RegularFrameAt M w x
  compact : IsCompact (support w)

variable {M : OpenManifold m} {N : OpenManifold n}

/-- Charge of frame via the phase line. -/
def cohomologyClass (M : OpenManifold m) [T2Space M.X] (w : Frame M) : Hc M.X 2 :=
  open Classical in
  if h : (phaseLine M w).LocallyTrivial ∧ (phaseLine M w).CompactlySupported then lineClass _ h.1
    h.2 else 0

variable {w : Frame M}

lemma CompactFraming.pic [T2Space M.X] (h : CompactFraming M w) :
    IsLineClass (phaseLine M w) (cohomologyClass M w) := by
  have b := phaseLine_bundle h.frameRegularity
  have c : (phaseLine M w).CompactlySupported :=
    .of_compact h.compact (phaseLine_off_eqOn fun _ => id)
  rw [cohomologyClass, dite_eq_left ⟨b, c⟩]
  exact lineClass_spec ..

lemma of_pic [T2Space M.X] {u} (h : IsLineClass (phaseLine M w) u) : cohomologyClass M w = u := by
  rw [cohomologyClass, dite_eq_left ⟨h.locallyTrivial, h.tail⟩]
  exact (lineClass_spec ..).uniq h

lemma cohomologyClass_zero (M : OpenManifold m) [T2Space M.X] : cohomologyClass M 0 = 0 :=
  of_pic (by rw [phaseLine_zero]; exact IsLineClass.one)

lemma zero_of_off {x} (hx : x ∉ support w) : w x = 0 := not_not.mp hx

lemma supp_join {v : Frame M} (d : Disjoint (support w) (support v)) :
    support (w+v) = support w ∪ support v := by
  ext x
  change w x + v x ≠ 0 ↔ w x ≠ 0 ∨ v x ≠ 0
  by_cases h : w x = 0
  · simp [h]
  simp [h, zero_of_off (Set.disjoint_left.mp d h)]

lemma CompactFraming.zero (M : OpenManifold m) : CompactFraming M 0 :=
  ⟨fun _ => regularFrameAt_zero, by simp [support]⟩

namespace CompactFraming
variable {v : Frame M}

lemma add_left (w : Frame M) (k : CompactFraming M v) {x} (hx : x ∉ support v) :
    w =ᶠ[𝓝 x] w + v :=
  ((k.frameRegularity x).off hx).mono fun _ hy => by rw [Pi.add_apply, zero_of_off hy, add_zero]

lemma add_right (v : Frame M) (h : CompactFraming M w) {x} (hx : x ∉ support w) :
    v =ᶠ[𝓝 x] w + v := by rw [add_comm]; exact h.add_left v hx

lemma add (h : CompactFraming M w) (k : CompactFraming M v) (d : Disjoint (support w) (support v)) :
    CompactFraming M (w+v) where
  frameRegularity x := by
    by_cases hx : x ∈ support w
    · exact (h.frameRegularity x).congr (k.add_left w (Set.disjoint_left.mp d hx))
    exact (k.frameRegularity x).congr (h.add_right v hx)
  compact := by rw [supp_join d]; exact h.compact.union k.compact

lemma normalMap_add (h : CompactFraming M w) (k : CompactFraming M v)
    (d : Disjoint (support w) (support v)) :
    phaseLine M (w+v) = phaseLine M w * phaseLine M v := by
  apply Line.eqOn_univ.mp
  intro x _
  rw [map_mul]
  by_cases hx : x ∈ support w
  · have q := Set.disjoint_left.mp d hx
    rw [view_phaseLine_off q, mul_one]
    exact ((h.frameRegularity x).view_congr (k.add_left w q)).symm
  rw [view_phaseLine_off hx, one_mul]
  exact ((k.frameRegularity x).view_congr (h.add_right v hx)).symm

lemma cohomologyClass_add [T2Space M.X] (h : CompactFraming M w) (k : CompactFraming M v)
    (d : Disjoint (support w) (support v)) :
    cohomologyClass M (w+v) = cohomologyClass M w + cohomologyClass M v :=
  of_pic (by rw [h.normalMap_add k d]; exact h.pic.mul k.pic)

end CompactFraming

lemma cohomologyClass_path [T2Space M.X] [LocallyCompactSpace M.X] [SecondCountableTopology M.X]
    {P : OpenManifold n} {s : Set P.X} {w : P.X → Frame M} (h : CompactFamily P M s w)
    {r : unitInterval → P.X} (c : Continuous r) (hr : ∀ t, r t ∈ s) (a b : unitInterval) :
    cohomologyClass M (w (r a)) = cohomologyClass M (w (r b)) := by
  let i := fun z : unitInterval × M.X => (r z.1, z.2)
  let L := (familyPhaseLine P M s w).pull i
  have ct : Continuous i := (c.comp continuous_fst).prodMk continuous_snd
  have d : L.LocallyTrivial := h.1.bundleOn.pull ct.continuousOn fun _ _ => hr _
  have k : L.CompactlySupported := by
    obtain ⟨K, cK, q⟩ := h.2
    have p : (familyPhaseLine P M s w).EqOn 1 (s ×ˢ Kᶜ) :=
      familyPhaseLine_off_eqOn fun _ hz h => hz.2 (q _ hz.1 h)
    apply Line.CompactlySupported.of_compact (isCompact_univ.prod cK)
    rw [← Line.pull_one ct]
    exact p.pull ct.continuousOn fun _ hz => ⟨hr _, fun g => hz ⟨trivial, g⟩⟩
  have u (t : unitInterval) :
      cohomologyClass M (w (r t)) = pull (proper_slice t) 2 (lineClass L d k) := by
    apply of_pic
    have e : L.pull (Prod.mk t) = phaseLine M (w (r t)) := by
      unfold L
      rw [← Line.pull_comp _ i (q := Prod.mk t) (continuous_const.prodMk continuous_id)]
      exact Line.eqOn_univ.mp fun x _ => (h.1 (r t, x) (hr t)).phaseLine_slice (hr t)
    rw [← e]
    exact (lineClass_spec L d k).pull (proper_slice t)
  rw [u, u, slice_eq a b]

end

end OAI.Geometry.Skein.FramedCurve
