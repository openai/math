module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.ContinueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Box
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveReduced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.APSpinRep
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnSmooth
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Ingredients for spatial continuation

Strip and solution notions, and gluing (including restoration of smooth equivariance).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Continue

set_option autoImplicit false

noncomputable section

open Set Filter
open AP hiding Pt Box
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Partial solutions with equivariance
-/

public section

variable {D P : Pt → Prop} {s : Raw}

lemma restrict (h : Works D s) (sub : ∀ p, P p → D p) : Works P s where
  cd p hp := h.cd p (sub p hp)
  full p hp := h.full p (sub p hp)
  equiv p hp := h.equiv p (sub p hp)

variable {w : Wing} {A : ℝ} {seed : Seed} {b c : Box}

lemma inside (h : ValidBox w A b) (ha : 0 < A) {p : Pt} (hp : b.Within w p) :
    w.domain A p :=
  hp.domain h.box ha h.lo

lemma smaller (h : Partial w A seed b s) (v : ValidBox w A c)
    (sub : ∀ p, c.Within w p → b.Within w p) :
    Partial w A seed c s where
  box := v.box
  lo := v.lo
  works := restrict h.works sub
  band p hp := h.band p (sub p hp)
  foot p hp := h.foot p (sub p hp)
  equiv := h.equiv

variable {p : Pt}

lemma past_right (b : Box) (x : ℝ) : b.right .past x = b.hi := add_zero _

lemma past_within (h : b.Ok .past) :
    b.Within .past p ↔
      p.x ∈ Icc 0 b.stop ∧ p.t ∈ Icc b.lo b.hi ∧ p.q ≠ 0 := by
  rw [Box.Within, past_right, ← h.past_depths]

lemma future_within (h : b.Ok .future) :
    b.Within .future p ↔
      p.x ∈ Icc b.stop 1 ∧ p.t ∈ Icc b.lo (b.right .future p.x) ∧ p.q ≠ 0 := by
  rw [← h.future_depths]
  rfl

lemma width (h : b.Ok w) : b.lo + 1 ≤ b.hi := by
  have hb : w.base ∈ b.depths w := left_mem_uIcc
  have : b.right w w.base = b.hi := by
    cases w
    · exact past_right ..
    · simp [Box.right, Wing.offset, Wing.base]
  exact (h.right_lower hb).trans this.le

end

public section

lemma ap_w (p : Pt) : p.ap.w = p.x / p.ap.v := by
  change p.x * Real.exp (-p.t) = p.x / Real.exp p.t
  rw [Real.exp_neg, div_eq_mul_inv]

variable {D : Pt → Prop} {s : Raw} {p : Pt}

lemma safe_point (h : Safe D s) (hp : D p) :
    -(3/4) * p.x ≤ (s p.ap).speed p.ap.w 1 * p.ap.v^2 := by
  have eq : Real.exp (-2 * p.t) = (p.ap.v^2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, sq]
    rfl
  have hv : 0 < p.ap.v := Real.exp_pos p.t
  rw [← div_le_iff₀ (sq_pos_of_pos hv), div_eq_mul_inv, ← eq]
  exact (h p hp).2

end

/-!
## Local transfer of the full equations
-/

section

/-- AP support. -/
public abbrev imageD (D : Pt → Prop) : Set AP.Pt := Pt.ap '' {p | D p}

variable {D : Pt → Prop} {p : Pt}

public lemma memD {p : Pt} (hp : D p) : p.ap ∈ imageD D := ⟨_, hp, rfl⟩

public lemma near_ap {P : AP.Pt → Prop}
    (h : ∀ᶠ q in 𝓝 p, D q → P q.ap) :
    ∀ᶠ q in 𝓝 p.ap, q ∈ imageD D → P q := by
  filter_upwards [eventually_ap (C := {q | D q}) (D := {q | P q.ap}) h] with q hq
  intro hm
  obtain ⟨r, h, rfl⟩ := hq hm
  exact h

/-- Transfer full equations from `s` to `t` by value agreement
within a cylinder set, locally. -/
public lemma full_local (uniq : UniqueDiffOn ℝ {p | D p}) {s t : Raw}
    (hp : D p) (cs : ContDiffAt ℝ ∞ s p.ap) (ct : ContDiffAt ℝ ∞ t p.ap)
    (hs : FullAt 1 (fun _ => 1) s p.ap)
    (h : ∀ᶠ q in 𝓝 p, D q → s q.ap = t q.ap) :
    FullAt 1 (fun _ => 1) t p.ap := by
  have ds := cs.differentiableAt (by simp)
  have dt := ct.differentiableAt (by simp)
  have ew : s =ᶠ[𝓝[imageD D] p.ap] t :=
    eventually_nhdsWithin_iff.mpr (near_ap h)
  have eq := h.self_of_nhds hp
  refine hs.congr_fderiv ds dt (differentiableAt_const _) (differentiableAt_const _) eq ?_ rfl rfl
  exact (uniqueDiffOn_ap uniq _ (memD hp)).eq ds.hasFDerivAt.hasFDerivWithinAt
    (dt.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ew eq)

end

/-!
## Gluing smooth germs

Locally smooth restrictions admit a representative smooth on
a neighborhood. Standard partition of unity; the open set on
which to apply it is the union of the good neighborhoods.
-/

section

open TopologicalSpace Function
open scoped Manifold

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma smooth_representative {D : Set E} {f : E → F}
    (loc : ∀ x ∈ D, ∃ g : E → F, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ (y ∈ D → g y = f y)) :
    ∃ g : E → F, EqOn g f D ∧ ∀ x ∈ D, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y := by
  let R (g : E → F) (y : E) := ContDiffAt ℝ ∞ g y ∧ (y ∈ D → g y = f y)
  let U : Opens E := ⟨{x | ∃ g, ∀ᶠ y in 𝓝 x, R g y}, isOpen_iff_mem_nhds.mpr (by
    rintro x ⟨g, hg⟩
    exact ((eventually_eventually_nhds (p := R g)).mpr hg).mono fun _ h => ⟨g, h⟩)⟩
  have sub : D ⊆ U := fun x hx => loc x hx
  let t (x : U) := {v | (x:E) ∈ D → v = f x}
  have ct : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw a b _ _ h hx
    rw [hv hx, hw hx, ← add_smul, h, one_smul]
  have hloc : ∀ x : U, ∃ V ∈ 𝓝 x, ∃ g : U → F,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g V ∧ ∀ y ∈ V, g y ∈ t y := by
    intro x
    obtain ⟨g, hg⟩ := x.property
    refine ⟨{y | R g y}, continuous_subtype_val.continuousAt.eventually hg,
      (fun y => g y), ?_, fun _ hy => hy.2⟩
    intro y hy
    exact (contMDiffAt_subtype_iff.mpr hy.1.contMDiffAt).contMDiffWithinAt
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) ct hloc
  let G := Subtype.val.extend g (0 : E → F)
  have eq : (fun y : U => G y) = g := extend_comp Subtype.val_injective g 0
  refine ⟨G, fun x hx => ?_, fun x hx => ?_⟩
  · exact (congrFun eq ⟨x, sub hx⟩).trans (hg _ hx)
  · filter_upwards [U.isOpen.mem_nhds (sub hx)] with y hy
    apply contMDiffAt_iff_contDiffAt.mp
    apply (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).mp
    rw [eq]
    exact g.contMDiff _

end

/-!
## Gluing spatial solutions

Gluing by values on a cylinder set D of unique differentiability.
The representative obtained can be taken globally equivariant and
still smooth near D (viewed in AP coordinates): extend smoothly
first, then project back to equivariance.

-/

section
open SmoothBranching.Extensions

/-- Through all nonzero spinors; no zero spinor. -/
public structure Product (D : Pt → Prop) : Prop where
  ne {p} : D p → p.q ≠ 0
  add {p} : D p → ∀ u, u ≠ 0 → D (p.1, u)

public lemma product_domain (w : Wing) (A : ℝ) : Product (w.domain A) :=
  ⟨fun h => h.2.2, fun h _ hu => ⟨h.1, h.2.1, hu⟩⟩

public lemma product_band (w : Wing) (A : ℝ) : Product (w.band A) := by
  refine ⟨fun h => h.1.2.2, ?_⟩
  intro p hp u hu
  refine ⟨(product_domain w A).add hp.1 u hu, ?_⟩
  cases w <;> exact hp.2

public lemma product_box (w : Wing) (b : Box) : Product (b.Within w) :=
  ⟨fun h => h.2.2, fun h _ hu => ⟨h.1, h.2.1, hu⟩⟩

variable {ι : Type} {D : Pt → Prop} {P : ι → Pt → Prop}

lemma raw_values {s : ι → Raw}
    (agree : ∀ i j p, D p → P i p → P j p → s i p.ap = s j p.ap) :
    ∃ f : Raw, ∀ i p, D p → P i p → f p.ap = s i p.ap := by
  refine ⟨fun q => Classical.epsilon (fun x => ∀ i, P i (fromAP q) → x = s i q),
    fun i p hp hi => ?_⟩
  dsimp only
  rw [fromAP_ap]
  have : ∃ x, ∀ j, P j p → x = s j p.ap := ⟨_, fun j => agree i j p hp hi⟩
  exact Classical.epsilon_spec this i hi

/-- Gluing lemma used both in a single step of continuation and
for the final exhaustion. -/
public theorem paste {s : ι → Raw}
    (hd : Product D)
    (uniq : UniqueDiffOn ℝ {p | D p})
    (hp : ∀ i, Product (P i))
    (works : ∀ i, Works (P i) (s i))
    (cover : ∀ p, D p → ∃ i, ∀ᶠ q in 𝓝 p, D q → P i q)
    (agree : ∀ i j p, D p → P i p → P j p → s i p.ap = s j p.ap) :
    ∃ t, Works D t ∧ IsEquiv t ∧ ∀ i p, D p → P i p → t p.ap = s i p.ap := by
  obtain ⟨f, hf⟩ := raw_values agree
  obtain ⟨g, hg, cg⟩ := smooth_representative (D := imageD D) (f := f) (by
    rintro _ ⟨p, h, rfl⟩
    obtain ⟨i, hi⟩ := cover p h
    exact ⟨s i, ((works i).cd p (hi.self_of_nhds h)).and <| near_ap
      (hi.mono fun q hq hd => (hf i q hd (hq hd)).symm)⟩)

  let R : SpinRep State := ⟨State.turnL, State.turn_one,
    fun _ _ => State.turn_mul _ _, fun _ => State.contDiffAt_turnL⟩
  let f y u := g (y, u)
  let t : Raw := fun p => R.proj (f p.1) p.u
  have eqv : IsEquiv t := fun p hu _ hn => R.proj_smul hn hu _
  have value (i p) (h : D p) (hi : P i p) : t p.ap = s i p.ap := by
    refine R.proj_eq (hd.ne (p := p) h) ?_
    intro d hn _
    have hu := smul_ne_zero hn (hd.ne (p := p) h)
    have h₁ := hd.add h _ hu
    have h₂ := (hp i).add hi _ hu
    exact (hg (memD h₁)).trans <| (hf i _ h₁ h₂).trans <| (works i).equiv p hi d hn

  have cd (p) (h : D p) : ∀ᶠ q in 𝓝 p.ap, ContDiffAt ℝ ∞ t q := by
    have h' : ∀ᶠ y in 𝓝 p.ap.1, ∀ u ∈ {u | qsq u = 1}, ContDiffAt ℝ ∞ g (y, u) := by
      apply isCompact_qsq.eventually_all
      intro u hu
      rw [← nhds_prod_eq]
      exact cg _ (memD (hd.add h u (by rintro rfl; simp at hu)))
    have hn : p.ap.u ≠ 0 := hd.ne (p := p) h
    filter_upwards [continuousAt_fst.eventually h', continuousAt_snd.eventually_ne hn] with q hq ne
    exact R.contDiffAt_proj (f := f) ne le_rfl (fun _ _ hu => hq _ hu)

  refine ⟨t, ⟨cd, ?_, fun p h => eqv p.ap (hd.ne (p := p) h)⟩, eqv, value⟩
  intro p h
  obtain ⟨i, hi⟩ := cover p h
  have hpi := hi.self_of_nhds h
  exact full_local uniq h ((works i).cd p hpi).self_of_nhds (cd p h).self_of_nhds
    ((works i).full p hpi)
    (hi.mono fun q hq hd => (value i q hd (hq hd)).symm)

end

/-!
## Step geometry

Use a fixed target box `b`. We solve successively on stages, i.e.
boxes obtained by stopping before the end. Order is that of
`sign w * x` (forward in the evolution).
-/

@[expose] public section

def sign : Wing → ℝ
  | .past => 1
  | .future => -1

lemma sign_ne (w : Wing) : sign w ≠ 0 := by cases w <;> simp [sign]

def cut (b : Box) (c : ℝ) : Box := { b with stop := c }

def stages (w : Wing) (b : Box) : Set ℝ :=
  {x | sign w * x ∈ Ioc (sign w * w.base) (sign w * b.stop)}

variable {w : Wing} {b : Box} {A x c : ℝ} {p : Pt}

lemma past_stages : stages .past b = Ioc 0 b.stop := by
  ext; simp [stages, sign, Wing.base]

lemma future_stages : stages .future b = Ico b.stop 1 := by
  ext; simp [stages, sign, Wing.base, and_comm]

lemma stop_stage (ok : b.Ok w) : b.stop ∈ stages w b := by
  cases w
  · rw [past_stages]; exact ⟨ok.1, le_rfl⟩
  · rw [future_stages]; exact ⟨le_rfl, ok.2.2.1 rfl⟩

lemma depth_iff (ok : b.Ok w) : x ∈ b.depths w ↔
    sign w * x ∈ Icc (sign w * w.base) (sign w * b.stop) := by
  cases w
  · simp [ok.past_depths, sign, Wing.base]
  · simp [ok.future_depths, sign, Wing.base, and_comm]

lemma stage_depth (ok : b.Ok w) (h : c ∈ stages w b) : c ∈ b.depths w :=
  (depth_iff ok).mpr ⟨h.1.le, h.2⟩

lemma ok_cut (ok : b.Ok w) (h : c ∈ stages w b) : (cut b c).Ok w :=
  ok.shrink (stage_depth ok h) (by rintro rfl; exact lt_irrefl _ h.1)

lemma valid_cut (ok : ValidBox w A b) (h : c ∈ stages w b) : ValidBox w A (cut b c) :=
  ⟨ok_cut ok.box h, ok.lo⟩

lemma stage_pos (ok : b.Ok w) (h : c ∈ stages w b) : 0 < c :=
  (ok_cut ok h).1

lemma in_cut (ok : b.Ok w) (h : c ∈ stages w b) :
    (cut b c).Within w p ↔ b.Within w p ∧ sign w * p.x ≤ sign w * c := by
  rw [Box.Within, Box.Within, depth_iff ok, depth_iff (ok_cut ok h)]
  exact ⟨fun hp => ⟨⟨⟨hp.1.1, hp.1.2.trans h.2⟩, hp.2⟩, hp.1.2⟩,
    fun hp => ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩⟩

/-- Ready for propagation, with slightly relaxed speed. -/
structure Live (s : Raw) (p : Pt) : Prop where
  cd : ∀ᶠ q in 𝓝 p.ap, ContDiffAt ℝ ∞ s q
  red : ReducedAt 1 (fun _ => 1) s p.ap
  equiv : EquivAt s p.ap
  speed : -(7/8) * p.x ≤ (s p.ap).speed p.ap.w 1 * p.ap.v^2

/-- A step from stage c to d, entering from just behind c (at a). -/
structure Step (w : Wing) (A : ℝ) (seed : Seed) (b : Box) (a c d : ℝ)
    (s : Raw) : Prop where
  ha : 0 < A
  ok : seed.Ok w A
  v : ValidBox w A b
  entry : a ∈ stages w b
  src : c ∈ stages w b
  dst : d ∈ stages w b
  ac : sign w * a < sign w * c
  cd : sign w * c ≤ sign w * d
  small : w = .past →
    d / Real.exp (Real.log (2*A) / 8) < a / Real.exp (b.lo/8)
  old : Partial w A seed (cut b c) s

/-- A reduced solution on the strip from a to d, with agreement
at entry. (We won't use the whole strip in the past case.) -/
structure Strip (w : Wing) (b : Box) (a d : ℝ) (s t : Raw) : Prop where
  live (p : Pt) : (cut b d).Within w p → sign w * a ≤ sign w * p.x → Live t p
  agree (p : Pt) : b.Within w p → p.x = a → t p.ap = s p.ap

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Continue
