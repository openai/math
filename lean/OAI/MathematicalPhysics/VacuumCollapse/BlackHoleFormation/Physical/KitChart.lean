module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitTools
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump

/-!
# Gauges in a chart
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter SmoothBranching.Glue
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Interpolating two conformal gauges in a chart

Use a determinant length ratio for the metric interpolation; along
positive-defining-function points this ratio is already known from
the gauge, and also extends to the exterior. We can interpolate
linearly for defining functions (which are potentially more regular).
Time orientation uses any vector timelike for both metrics.
-/

@[expose] public section

namespace Mix
open SmoothBranching.Cone.Extensions SmoothBranching.Extensions

def lerp (t x y : ℝ) := (1 - t) * x + t * y

def size (g : Mat 4 4) := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (g.det ^ 2))))

def factor (c d : Cone 4) := size d.g / size c.g

def mat (t : ℝ) (c d : Cone 4) : Mat 4 4 :=
  lerp t 1 (factor c d) • ((1 - t) • c.g + (t / factor c d) • d.g)

def both (c d : Cone 4) :=
  Classical.epsilon (fun v => c.time v ∧ d.time v)

def cone (t : ℝ) (c d : Cone 4) : Cone 4 :=
  if t = 0 then c else if t = 1 then d else Cone.ofTime (mat t c d) (both c d)

@[simp] lemma lerp_zero (x y) : lerp 0 x y = x := by simp [lerp]

@[simp] lemma lerp_one (x y) : lerp 1 x y = y := by simp [lerp]

@[simp] lemma zero (c d) : cone 0 c d = c := ite_eq_left rfl

@[simp] lemma one (c d) : cone 1 c d = d := by simp [cone]

variable {c d : Cone 4} {t : ℝ}

lemma lerp_mem {S : Set ℝ} (h : Convex ℝ S) (ht : t ∈ Icc 0 1)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : lerp t x y ∈ S :=
  h hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

lemma lerp_pos (ht : t ∈ Icc 0 1) {x y} (hx : 0 < x) (hy : 0 < y) : 0 < lerp t x y :=
  lerp_mem (convex_Ioi _) ht hx hy

lemma size_pos (hc : c.Good) : 0 < size c.g := by
  unfold size
  have := sq_pos_of_ne_zero hc.det_ne
  positivity

lemma size_cd {k : ℕ∞ω} (hc : c.Good) : ContDiffAt ℝ k size c.g := by
  have := sq_pos_of_ne_zero hc.det_ne
  exact ((((contDiffAt_id.matrix_det.pow 2).sqrt this.ne').sqrt
    (by dsimp; positivity)).sqrt (by dsimp; positivity)).sqrt (by dsimp; positivity)

lemma factor_pos (hc : c.Good) (hd : d.Good) : 0 < factor c d :=
  div_pos (size_pos hd) (size_pos hc)

lemma factor_eq (hc : c.Good) {r : ℝ} (hr : 0 ≤ r) (e : d.g = r ^ 2 • c.g) :
    factor c d = r := by
  apply (div_eq_iff (size_pos hc).ne').mpr
  unfold size
  rw [e, Matrix.det_smul, Fintype.card_fin, mul_pow,
    show ((r ^ 2) ^ 4) ^ 2 = (((r ^ 2) ^ 2) ^ 2) ^ 2 by ring]
  repeat' rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

lemma mat_zero (c d) : mat 0 c d = c.g := by simp [mat]

lemma mat_one (hc : c.Good) (hd : d.Good) : mat 1 c d = d.g := by
  simp [mat, smul_inv_smul₀ (factor_pos hc hd).ne']

lemma matrix (t) (hc : c.Good) (hd : d.Good) : (cone t c d).g = mat t c d := by
  unfold cone
  split_ifs with h h
  · rw [h, mat_zero]
  · rw [h, mat_one hc hd]
  · rfl

lemma bil_neg (hc : c.Good) (hd : d.Good) (ht : t ∈ Icc 0 1)
    {v w} (vc : c.time v) (vd : d.time v) (wc : c.time w) (wd : d.time w) :
    bil (mat t c d) v w < 0 := by
  have h := factor_pos hc hd
  rw [mat, smul_bil, add_bil, smul_bil, smul_bil, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_neg_of_pos_of_neg (lerp_pos ht one_pos h)
    (lerp_mem (convex_Iio _) ht (hc.bil_time vc wc)
      (div_neg_of_neg_of_pos (hd.bil_time vd wd) h))

lemma both_time (hc : c.Good) (hd : d.Good) (ht : t ∈ Icc 0 1)
    {v} (vc : c.time v) (vd : d.time v) (hl : Lorentz (mat t c d)) :
    (cone t c d).Good ∧ (cone t c d).time v := by
  have hw : c.time (both c d) ∧ d.time (both c d) :=
    Classical.epsilon_spec (show ∃ w, c.time w ∧ d.time w from ⟨v, vc, vd⟩)
  unfold cone
  split_ifs
  · exact ⟨hc, vc⟩
  · exact ⟨hd, vd⟩
  · exact ⟨hl.good_ofTime (bil_neg hc hd ht hw.1 hw.2 hw.1 hw.2),
      bil_neg hc hd ht vc vd vc vd, bil_neg hc hd ht hw.1 hw.2 vc vd⟩

lemma scale (hc : c.Good) (ht : t ∈ Icc 0 1)
    {r} (hr : 0 < r) (e : d = c.scale (r ^ 2)) :
    cone t c d = c.scale ((lerp t 1 r) ^ 2) := by
  have hd := e.symm ▸ hc.scale (sq_pos_of_pos hr)
  have good := hc.scale (sq_pos_of_pos (lerp_pos ht one_pos hr))
  have eq : mat t c d = (c.scale ((lerp t 1 r) ^ 2)).g := by
    rw [mat, factor_eq hc hr.le (by rw [e]; rfl), e, Cone.scale_g, Cone.scale_g, smul_smul,
      ← add_smul, smul_smul, sq r, ← mul_assoc (t / r), div_mul_cancel₀ _ hr.ne']
    simp [lerp, sq]
  obtain ⟨v, hv⟩ := hc.exists_time
  obtain ⟨h, vt⟩ := both_time hc hd ht hv (by rw [e]; exact hv) (eq.symm ▸ good.toLorentz)
  exact h.eq_of_time good ((matrix t hc hd).trans eq) vt hv

lemma refit {u v} (h : Refit c u d v) (hc : c.Good) (ht : t ∈ Icc 0 1) :
    Refit c u (cone t c d) (lerp t u v) where
  good hu := by
    obtain ⟨r, hr, rfl, e⟩ := h.good hu
    exact ⟨_, lerp_pos ht one_pos hr, by unfold lerp; ring, scale hc ht hr e⟩
  exterior hu := lerp_mem (convex_Iio _) ht hu (h.exterior hu)

structure Reg (k : ℕ∞ω) (C : V 4 → Cone 4) (x : V 4) : Prop where
  good : (C x).Good
  cont : ContinuousAt C x
  cd : ContDiffAt ℝ k (fun z => (C z).g) x

variable {k : ℕ∞ω} {C D : V 4 → Cone 4} {x : V 4} {f : V 4 → ℝ}

lemma Reg.congr (h : Reg k C x) (e : D =ᶠ[𝓝 x] C) : Reg k D x :=
  ⟨by rw [e.self_of_nhds]; exact h.good, h.cont.congr e.symm,
    h.cd.congr_of_eventuallyEq (e.fun_comp _)⟩

lemma factor_cd (hc : Reg k C x) (hd : Reg k D x) :
    ContDiffAt ℝ k (fun y => factor (C y) (D y)) x := by
  have comp {E : V 4 → Cone 4} (h : Reg k E x) :
      ContDiffAt ℝ k (size ∘ fun z => (E z).g) x :=
    ContDiffAt.comp x (size_cd h.good) h.cd
  exact (comp hd).div (comp hc) (size_pos hc.good).ne'

lemma lerp_cd {u v : V 4 → ℝ} (hf : ContDiffAt ℝ k f x)
    (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => lerp (f y) (u y) (v y)) x :=
  ((contDiffAt_const.sub hf).mul hu).add (hf.mul hv)

local notation "B" => fun y => cone (f y) (C y) (D y)

lemma matrix_cd (hc : Reg k C x) (hd : Reg k D x) (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun y => (B y).g) x := by
  have r := factor_cd hc hd
  have h : ContDiffAt ℝ k (fun y => mat (f y) (C y) (D y)) x :=
    (lerp_cd hf contDiffAt_const r).smul (((contDiffAt_const.sub hf).smul hc.cd).add
      ((hf.div r (factor_pos hc.good hd.good).ne').smul hd.cd))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc.cont.tendsto.eventually_good hc.good, hd.cont.tendsto.eventually_good hd.good]
    with _ a b
  exact matrix _ a b

lemma regular (hc : ∀ᶠ y in 𝓝 x, Reg k C y) (hd : ∀ᶠ y in 𝓝 x, Reg k D y)
    (hf : ∀ᶠ y in 𝓝 x, f y ∈ Icc 0 1 ∧ ContDiffAt ℝ k f y)
    {r : ℝ} (hr : 0 < r) (e : D x = (C x).scale (r ^ 2)) :
    ∀ᶠ y in 𝓝 x, Reg k B y := by
  have cg := hc.self_of_nhds.good
  have t := hf.self_of_nhds.1
  obtain ⟨v, hv⟩ := cg.exists_time
  have ec := hc.self_of_nhds.cont.tendsto.eventually_time_const hv
  have ed := hd.self_of_nhds.cont.tendsto.eventually_time_const (show (D x).time v by rw [e]; exact hv)
  have cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (fun z => (B z).g) y := by
    filter_upwards [hc, hd, hf] with y a b h using matrix_cd a b h.2
  have lor : Lorentz (B x).g := by
    dsimp only
    rw [scale cg t hr e]
    exact (cg.scale (sq_pos_of_pos (lerp_pos t one_pos hr))).toLorentz
  have el := cd.self_of_nhds.continuousAt.tendsto.eventually_lorentz lor (by
    filter_upwards [hc, hd] with y a b
    rw [matrix _ a.good b.good]
    exact (((a.good.isSymm.smul _).add (b.good.isSymm.smul _)).smul _))
  have ev : ∀ᶠ y in 𝓝 x, (B y).Good ∧ (B y).time v := by
    filter_upwards [hc, hd, hf, ec, ed, el] with y a b h p q l
    exact both_time a.good b.good h.1 p q (by rw [← matrix _ a.good b.good]; exact l)
  filter_upwards [cd, ev.eventually_nhds] with y c h
  obtain ⟨g, tv⟩ := h.self_of_nhds
  exact ⟨g, (g.tendsto_iff tv).mpr ⟨c.continuousAt, h.mono (fun _ => And.left),
    h.mono (fun _ => And.right)⟩, c⟩

/-- Upgrade matrix matching on an interior to compatibility for the blend.
Boundary density extends metric conformality. Orientation need only be
checked at the basepoint since orientation agreement is open. -/
lemma agree {u v : V 4 → ℝ} {I : Set (V 4)}
    (hc : ∀ᶠ y in 𝓝 x, Reg k C y) (hd : ∀ᶠ y in 𝓝 x, Reg k D y)
    (hx : 0 ≤ u x)
    (side : ∀ᶠ y in 𝓝 x, (u y < 0 ∧ v y < 0) ∨
      (u y = 0 ∧ v y = 0 ∧ y ∈ closure I) ∨ y ∈ I)
    (met : ∀ᶠ y in 𝓝 x, y ∈ I →
        ∃ r : ℝ, 0 < r ∧ v y = r * u y ∧ (D y).g = r ^ 2 • (C y).g)
    (orient : ∀ a : ℝ, 0 < a → (D x).g = a • (C x).g → D x = (C x).scale a) :
    ∀ᶠ y in 𝓝 x, Refit (C y) (u y) (D y) (v y) := by
  let r y := factor (C y) (D y)
  let P y := v y = r y * u y ∧ (D y).g = r y ^ 2 • (C y).g
  have rp : ∀ᶠ y in 𝓝 x, 0 < r y := by
    filter_upwards [hc, hd] with _ a b using factor_pos a.good b.good
  have inside : ∀ᶠ y in 𝓝 x, y ∈ I → P y := by
    filter_upwards [hc, met] with y c h hy
    obtain ⟨_, hp, hv, e⟩ := h hy
    simpa only [P, r, factor_eq c.good hp.le e] using And.intro hv e
  have both : ∀ᶠ y in 𝓝 x, (u y < 0 ∧ v y < 0) ∨ P y := by
    filter_upwards [side, hc, hd, inside.eventually_nhds] with y s c d h
    apply s.imp_right
    rintro (⟨hu, hv, hy⟩ | hy)
    · refine ⟨by rw [hu, hv, mul_zero], ?_⟩
      have := mem_closure_iff_nhdsWithin_neBot.mp hy
      exact tendsto_nhds_unique_of_eventuallyEq
        d.cd.continuousAt.continuousWithinAt
        (((factor_cd c d).continuousAt.pow 2).smul c.cd.continuousAt).continuousWithinAt
        (eventually_nhdsWithin_iff.mpr (h.mono fun _ hz hi => (hz hi).2))
    · exact h.self_of_nhds hy
  have eq := orient _ (sq_pos_of_pos rp.self_of_nhds)
    (both.self_of_nhds.resolve_left (fun h => h.1.not_ge hx)).2
  obtain ⟨v, hv⟩ := hc.self_of_nhds.good.exists_time
  filter_upwards [hc, hd, rp, both, hc.self_of_nhds.cont.tendsto.eventually_time_const hv,
    hd.self_of_nhds.cont.tendsto.eventually_time_const (show (D x).time v by rw [eq]; exact hv)]
    with y c d hp h vc vd
  rcases h with ⟨hu, hw⟩ | ⟨e, g⟩
  · exact ⟨fun h => (hu.not_ge h).elim, fun _ => hw⟩
  · exact ⟨fun _ => ⟨_, hp, e,
      d.good.eq_of_time (c.good.scale (sq_pos_of_pos hp)) g vd vc⟩,
      fun h => e.trans_lt (mul_neg_of_pos_of_neg hp h)⟩

end Mix

end

/-!
## A local conformal gauge change
-/

section

variable {X : Tab} {p : OpenPartialHomeomorph (V 4) X.N} {z : V 4}

@[expose] public def window (X : Tab) (p : V 4 → X.N) (z : V 4) : Cone 4 :=
  (X.h.cone (p z)).pull (jac (flat 4) X.N p z)

public structure Cozy (X : Tab) (x : X.N) : Prop where
  warm : ∃ U, x ∈ U ∧ X.h.Regular 1 U
  cd : ∀ᶠ y in 𝓝 x, CdAt X.N line 2 X.Ω y

namespace Cozy

public lemma of_warm {K U : Set X.N} (ok : X.Ok 0 40 U)
    (sub : K ⊆ U) (w : Warm X K) {x} (hx : x ∈ K) : Cozy X x :=
  ⟨w _ hx, mem_of_superset (ok.isOpen.mem_nhds (sub hx)) (fun _ hy => ok.cd _ hy)⟩

public lemma in_chart (ch : IsChart X.N 41 p.symm) (hz : z ∈ p.source) (h : Cozy X (p z)) :
    ∀ᶠ y in 𝓝 z, Mix.Reg 1 (window X p) y ∧ ContDiffAt ℝ 2 (X.Ω ∘ p) y := by
  obtain ⟨U, hx, reg⟩ := h.warm
  have c := ch.of_le (show (1 + 1 : ℕ∞ω) ≤ 41 by decide)
  have win := reg.inChartOn c
  obtain ⟨g, o, cd⟩ := Lor.regular_flat.mp win
  filter_upwards [o.mem_nhds ⟨hz, hx⟩, (p.continuousAt hz).eventually h.cd] with y hy hc
  exact ⟨⟨g.good _ hy, (Lor.goodOn_flat.mp g).2.continuousAt (o.mem_nhds hy),
      cd.contDiffAt (o.mem_nhds hy)⟩,
    (cdAt_iff_contDiffAt (flat 4) line).mp (hc.comp _ (c.symm_cdAt hy.1))⟩

lemma from_chart (reg : Reg X.N (40 + 1))
    (ch : IsChart X.N 41 p.symm) (hz : z ∈ p.source)
    (h : ∀ᶠ y in 𝓝 z, Mix.Reg 1 (window X p) y ∧ ContDiffAt ℝ 2 (X.Ω ∘ p) y) :
    Cozy X (p z) := by
  have c := ch.of_le (show (1 + 1 : ℕ∞ω) ≤ 41 by decide)
  constructor
  · obtain ⟨U, sub, o, mem⟩ := mem_nhds_iff.mp (inter_mem (p.open_source.mem_nhds hz) h)
    have r : (X.h.inChart p.symm).Regular 1 U :=
      Lor.regular_flat.mpr
        ⟨Lor.goodOn_flat.mpr ⟨fun _ hy => (sub hy).2.1.good,
          fun _ hy => (sub hy).2.1.cont.continuousWithinAt⟩, o,
          fun _ hy => (sub hy).2.1.cd.contDiffWithinAt⟩
    exact ⟨p '' U, mem_image_of_mem _ mem,
      ((X.h.isoEmb_chart_symm c).toLocalIso.restrict o
        (fun _ hy => (sub hy).1)).regular_image r (reg.of_le (by decide))⟩
  · have t : Tendsto p.symm (𝓝 (p z)) (𝓝 z) := by
      simpa [ContinuousAt, p.left_inv hz] using p.continuousAt_symm (p.map_source hz)
    filter_upwards [t.eventually h, p.open_target.mem_nhds (p.map_source hz)] with y hy hm
    refine (((cdAt_iff_contDiffAt (flat 4) line).mpr hy.2).comp _ (c.cdAt hm)).congr_of_eventuallyEq ?_
    filter_upwards [p.open_target.mem_nhds hm] with _ h
    exact congrArg X.Ω (p.right_inv h).symm

lemma congr {r : Reset X} {x} (h : Cozy X x)
    (eq : ∀ᶠ y in 𝓝 x, r.h.cone y = X.h.cone y ∧ r.Ω y = X.Ω y) :
    Cozy r.tab x := by
  constructor
  · obtain ⟨U, mem, reg⟩ := h.warm
    obtain ⟨V, sub, o, v⟩ := mem_nhds_iff.mp (inter_mem (reg.isOpen.mem_nhds mem) eq)
    exact ⟨V, v, (reg.mono o (fun _ hy => (sub hy).1)).congr fun _ hy => (sub hy).2.1⟩
  · filter_upwards [eq.eventually_nhds, h.cd] with y e c
    exact c.congr_of_eventuallyEq (e.mono fun _ => And.right)

end Cozy

public lemma window_eq (X : Tab) (p : V 4 → X.N) (z : V 4) :
    window X p z = (X.h.cone (p z)).pull (jac (flat 4) X.N p z) := rfl

namespace Reset

lemma realize (c : IsChart X.N 41 p.symm)
    (D : V 4 → Cone 4) (v : V 4 → ℝ) :
    ∃ r : Reset X,
      (∀ z ∈ p.source, window r.tab p z = D z ∧ r.Ω (p z) = v z) ∧
      ∀ x ∉ p.target, r.h.cone x = X.h.cone x ∧ r.Ω x = X.Ω x := by
  classical
  refine ⟨⟨⟨fun x => if x ∈ p.target then
      (D (p.symm x)).pull (jac X.N (flat 4) p.symm x) else X.h.cone x⟩,
      fun x => if x ∈ p.target then v (p.symm x) else X.Ω x⟩, ?_,
      fun _ hx => ⟨ite_eq_right hx, ite_eq_right hx⟩⟩
  intro z hz
  have e := (c.of_le (by decide)).jac_right_inv (p.map_source hz)
  rw [p.left_inv hz] at e
  constructor
  · rw [window_eq]
    change ((if p z ∈ p.target then _ else X.h.cone _) : Cone 4).pull (jac (flat 4) X.N p z) = _
    erw [ite_eq_left (p.map_source hz), p.left_inv hz, ← Cone.pull_mul, e, Cone.pull_one]
  · exact (ite_eq_left (p.map_source hz)).trans (congrArg v (p.left_inv hz))

local notation "C" => window X p

public lemma patch (reg : Reg X.N (40 + 1)) {K : Set X.N}
    (cozy : ∀ x ∈ K, Cozy X x) (nn : ∀ x ∈ K, 0 ≤ X.Ω x)
    (c : IsChart X.N 41 p.symm)
    {A : Set (V 4)} (ac : IsCompact A) (sp : A ⊆ p.source) (mp : MapsTo p A K)
    {D : V 4 → Cone 4} {v : V 4 → ℝ}
    (match_germ : ∀ a ∈ A, ∀ᶠ z in 𝓝 a,
      Mix.Reg 1 D z ∧ ContDiffAt ℝ 2 v z ∧ Refit (C z) (X.Ω (p z)) (D z) (v z)) :
    ∃ r : Reset X, r.Good K ∧ ∀ a ∈ A, ∀ᶠ z in 𝓝 a,
      r.Ω (p z) = v z ∧ window r.tab p z = D z := by
  let u := X.Ω ∘ p
  let U := interior {z ∈ p.source | (Mix.Reg 1 C z ∧ ContDiffAt ℝ 2 u z) ∧
    Mix.Reg 1 D z ∧ ContDiffAt ℝ 2 v z ∧ Refit (C z) (u z) (D z) (v z)}
  have su : A ⊆ U := fun a ha => mem_interior_iff_mem_nhds.mpr
    (inter_mem (p.open_source.mem_nhds (sp ha))
      (((cozy _ (mp ha)).in_chart c (sp ha)).and (match_germ a ha)))
  have o := p.isOpen_image_of_subset_source (show IsOpen U from isOpen_interior)
    (fun _ hz => (interior_subset hz).1)
  obtain ⟨f, cd, val, one, supp⟩ := X.N.exists_cutoff
    (ac.image_of_continuousOn (p.continuousOn.mono sp)).isClosed
    ((image_mono su).trans (interior_maximal Subset.rfl o))
  let t := f ∘ p
  have tc z (hz : z ∈ p.source) : ContDiffAt ℝ 2 t z :=
    (cdAt_iff_contDiffAt (flat 4) line).mp
      ((cd.cdAt ((reg _).of_le (by decide)) (by decide)).comp _
        ((c.of_le (by decide)).symm_cdAt hz))
  obtain ⟨r, eq, out⟩ := realize c (fun z => Mix.cone (t z) (C z) (D z))
    (fun z => Mix.lerp (t z) (u z) (v z))
  refine ⟨r, ?_, fun a ha => ?_⟩
  swap
  · filter_upwards [p.open_source.mem_nhds (sp ha), (p.continuousAt (sp ha)).eventually
      (one _ (mem_image_of_mem _ ha))] with z hz hf
    have tt : t z = 1 := hf
    rw [(eq z hz).1, (eq z hz).2, tt, Mix.one, Mix.lerp_one]
    exact ⟨rfl, rfl⟩
  have det z (hz : z ∈ p.source) : (jac (flat 4) X.N p z).det ≠ 0 :=
    (X.h.isoEmb_chart_symm (k := 40) c).det _ hz
  have off x (hx : x ∉ tsupport f) : r.h.cone x = X.h.cone x ∧ r.Ω x = X.Ω x := by
    by_cases hx' : x ∈ p.target
    swap
    · exact out x hx'
    obtain ⟨z, hz, rfl⟩ : x ∈ p '' p.source := ⟨_, p.map_target hx', p.right_inv hx'⟩
    have tt : t z = 0 := not_not.mp fun he => hx (subset_tsupport f he)
    have e := eq z hz
    rw [tt, Mix.zero, Mix.lerp_zero] at e
    exact ⟨(Cone.pull_eq_iff (det z hz)).mp e.1, e.2⟩
  have rf x : Refit (X.h.cone x) (X.Ω x) (r.h.cone x) (r.Ω x) := by
    by_cases hx : x ∈ tsupport f
    swap
    · rw [(off x hx).1, (off x hx).2]
      exact .refl
    obtain ⟨z, hz, rfl⟩ := supp hx
    obtain ⟨mem, ⟨ch, -⟩, -, -, h⟩ := interior_subset hz
    apply Refit.unpull _ (det z mem)
    change Refit (C z) (u z) (window r.tab p z) _
    rw [(eq z mem).1, (eq z mem).2]
    exact Mix.refit h ch.good (val _)
  have warm x (hx : x ∈ K) : Cozy r.tab x := by
    by_cases hs : x ∈ tsupport f
    swap
    · exact (cozy x hx).congr (mem_of_superset
        ((isClosed_tsupport f).isOpen_compl.mem_nhds hs) (fun y => off y))
    obtain ⟨z, hz, rfl⟩ := supp hs
    obtain ⟨k, hk, -, e⟩ := (interior_subset hz).2.2.2.2.good (nn _ hx)
    have eu := mem_interior_iff_mem_nhds.mp hz
    have ev := Mix.regular (k := 1)
      (mem_of_superset eu fun _ h => h.2.1.1)
      (mem_of_superset eu fun _ h => h.2.2.1)
      (mem_of_superset eu fun _ h => ⟨val _, (tc _ h.1).of_le (by decide)⟩)
      hk e
    refine Cozy.from_chart reg c (interior_subset hz).1 ?_
    filter_upwards [eu, ev] with y hy hm
    exact ⟨hm.congr (mem_of_superset (p.open_source.mem_nhds hy.1) (fun _ h => (eq _ h).1)),
      (Mix.lerp_cd (tc _ hy.1) hy.2.1.2 hy.2.2.2.1).congr_of_eventuallyEq
        (mem_of_superset (p.open_source.mem_nhds hy.1) (fun _ h => (eq _ h).2))⟩
  exact ⟨rf, fun x hx => (warm x hx).warm, fun x hx => (warm x hx).cd⟩

end Reset

end

/-!
## Two charts on the same physical spacetime
-/

@[expose] public section

variable {X : Tab} {p q : V 4 → X.N} {χ : V 4 → V 4} {x : V 4}

lemma Cozy.window_reg (h : Cozy X (p x)) (hp : Here X.N 41 p x) (r : Reg X.N 41) :
    ∀ᶠ y in 𝓝 x, Mix.Reg 1 (window X p) y := by
  obtain ⟨e, s, rfl, c⟩ := hp.realize r
  exact (h.in_chart c s).mono fun _ => And.left

lemma window_congr (h : p =ᶠ[𝓝 x] q) : window X p x = window X q x := by
  rw [window_eq, window_eq, h.eq_of_nhds, jac_congr h]

lemma window_comp (hp : Here X.N 41 p (χ x)) (c : Here (flat 4) 41 χ x) :
    window X (p ∘ χ) x = (window X p (χ x)).pull (jacmat χ x) := by
  rw [window_eq, jac_comp _ (hp.cd.of_le (by decide)) (c.cd.of_le (by decide)), Cone.pull_mul]
  rfl

def view (X : Tab) (p : V 4 → X.N) (x : V 4) : Cone 4 :=
  (X.g.cone (p x)).pull (jac (flat 4) X.N p x)

lemma view_comp (hp : Here X.N 41 p (χ x)) (c : Here (flat 4) 41 χ x) :
    view X (p ∘ χ) x = (view X p (χ x)).pull (jacmat χ x) := by
  rw [view, jac_comp _ (hp.cd.of_le (by decide)) (c.cd.of_le (by decide)), Cone.pull_mul]
  rfl

def clear (c : Cone 4) (u : ℝ) := c.scale (u ^ 2)⁻¹

lemma view_eq (hx : 0 < X.Ω (p x)) :
    view X p x = clear (window X p x) (X.Ω (p x)) := by
  rw [view, Tab.g_cone, ite_eq_left hx, Cone.pull_scale]
  rfl

variable {c d : Cone 4} {u v : ℝ}

lemma Refit.clear_eq (h : Refit c u d v) (hu : 0 < u) :
    clear c u = clear d v := by
  obtain ⟨a, ha, rfl, rfl⟩ := h.good hu.le
  rw [clear, clear, Cone.scale_scale, mul_pow, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), mul_one]

lemma fit_mat (hu : 0 < u) (hv : 0 < v) (e : (clear c u).g = (clear d v).g) :
    ∃ r : ℝ, 0 < r ∧ v = r * u ∧ d.g = r ^ 2 • c.g := by
  rw [clear, clear, Cone.scale_g, Cone.scale_g] at e
  exact ⟨_, div_pos hv hu, (div_mul_cancel₀ _ hu.ne').symm,
    by rw [div_pow, div_eq_mul_inv, mul_smul, e, smul_inv_smul₀ (pow_ne_zero _ hv.ne')]⟩

lemma orient {τ w : V 4} (hc : c.Good) (hd : d.Good)
    (t : ∀ v, c.time v → 0 ≤ τ ⬝ᵥ v) (hw : 0 < τ ⬝ᵥ w) (fw : d.causal w)
    (a : ℝ) (ha : 0 < a) (e : d.g = a • c.g) : d = c.scale a := by
  have g := hc.scale ha
  refine hd.eq_of_causal g e fw ?_ (by rintro rfl; simp at hw)
  have n : bil (c.scale a).g w w ≤ 0 := by rw [Cone.scale_g, ← e]; exact fw.1
  refine (g.causal_or_neg n).resolve_right fun bw => hw.not_ge ?_
  simpa only [dotProduct_neg, neg_nonneg] using g.mono_iff_forall_time.mpr t _ bw

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
