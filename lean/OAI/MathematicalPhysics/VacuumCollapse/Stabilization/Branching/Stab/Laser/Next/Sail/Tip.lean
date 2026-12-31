module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNextJoints
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Metadata
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail

/-!
# Variations of a WKB representative

Tools for reading and making variations of the apron's WKB data.
Variation formulas are as in `Exterior` (cf. `Perform`), but
needed at *finite* differentiability here. We also need to work
in the opposite direction: Taylor error estimates for passing
from a derivative to an actual pair of representatives, including
when there's no literal varying path (twisted channels).
Also some jet calculus.

* `Wisp`: local jet smallness.
* `Bend`: variation of the representative, with derivative formulas.
* `tip_*`: Taylor estimates.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open scoped SmoothBranching.Ultra.Grow

open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior Filter

variable {P X Y E F : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {b : Budget} {m n : ℕ} {A B : Hy ℝ} {x : Hy X} {y : Hy Y}
  {f g : Hy (X → E)}

def Wisp (b : Budget) (n : ℕ) (A : Hy ℝ) (f : Hy (X → E)) (x : Hy X) : Prop :=
  Ev (ContDiffAt ℝ n f x) ∧ jnorm n f x ≺[b] A

abbrev Thin (n : ℕ) := Wisp (X := X) (E := E) .base n
abbrev Fleck (n : ℕ) := Wisp (X := X) (E := E) pulse.poly n 1

namespace Wisp

theorem mk (h : JetAt b n B f x) (hs : B ≺[b] A) : Wisp b n A f x :=
  ⟨h.cd, fun hx => hs (hx.trans h.bound)⟩

theorem pay (h : AtCost n B f x) (hs : B ≺[b] A) : Wisp b n A f x :=
  mk (h.mono_budget b.base_le) hs

theorem find (h : Wisp b n A f x) : ∃ C : Hy ℝ, C ≺[b] A ∧ AtCost n C f x :=
  ⟨_, h.2, h.1, Budget.bound_base.mpr (.refl _)⟩

theorem jet (h : Wisp b n A f x) : AtCost n A f x :=
  ⟨h.1, Budget.bound_base.mpr h.2.strict.bound⟩

theorem mono (h : Wisp b n A f x) (hAB : A ≲[b] B) : Wisp b n B f x :=
  ⟨h.1, fun hx => h.2 (hAB.trans hx)⟩

theorem thin (h : Wisp b n A f x) : Thin n A f x :=
  ⟨h.1, Budget.strict_base.mpr h.2.strict⟩

theorem lower (h : Wisp b n A f x) (le : m ≤ n) : Wisp b m A f x :=
  let ⟨_, hs, h⟩ := h.find
  pay (h.less le) hs

theorem germ (h : Wisp b n A f x) (he : Ev (f =ᶠ[𝓝 x] g)) : Wisp b n A g x :=
  let ⟨_, hs, h⟩ := h.find
  pay (h.congr (he.mono fun h => h.symm)) hs

theorem zero (hA : Ev (A ≠ 0)) : Wisp b n A (0 : Hy (X → E)) x :=
  pay (B := 0) .zero (by ugrow [hA])

theorem neg (h : Wisp b n A f x) : Wisp b n A (-f) x :=
  let ⟨_, hs, h⟩ := h.find
  pay h.neg hs

theorem both {g : Hy (Y → F)} (h : Wisp b n A f x) (k : Wisp b m A g y) :
    ∃ C : Hy ℝ, C ≺[b] A ∧ AtCost n C f x ∧ AtCost m C g y := by
  obtain ⟨c, hc, h⟩ := h.find
  obtain ⟨d, hd, k⟩ := k.find
  rcases Budget.base.total c d with he|he
  · exact ⟨d, hd, h.mono he, k⟩
  · exact ⟨c, hc, h, k.mono he⟩

theorem add (h : Wisp b n A f x) (k : Wisp b n A g x) : Wisp b n A (f+g) x :=
  let ⟨_, hs, h, k⟩ := h.both k
  pay (h.add k) hs

theorem sub (h : Wisp b n A f x) (k : Wisp b n A g x) : Wisp b n A (f-g) x :=
  let ⟨_, hs, h, k⟩ := h.both k
  pay (h.sub k) hs

theorem offset (h : Wisp b n A (f-g) x) (k : Wisp b n A g x) : Wisp b n A f x := by
  simpa only [sub_add_cancel] using h.add k

theorem fst {f : Hy (X → E × F)} (h : Wisp b n A f x) : Wisp b n A (Prod.fst ∘ f) x :=
  let ⟨_, hs, h⟩ := h.find
  pay h.fst hs

theorem snd {f : Hy (X → E × F)} (h : Wisp b n A f x) : Wisp b n A (Prod.snd ∘ f) x :=
  let ⟨_, hs, h⟩ := h.find
  pay h.snd hs

theorem mask {q : Hy (X → ℝ)} (h : Wisp b n A f x) (hq : AtCost n 1 q x) :
    Wisp b n A (q • f) x := by
  obtain ⟨_, hs, h⟩ := h.find
  exact pay (hq.smul h (.const _)) (by simpa only [one_mul])

theorem scale {δ : Hy ℝ} (h : Wisp b n A f x) (hd : Ev (δ ≠ 0)) :
    Wisp b n (δ * A) (δ • f) x := by
  obtain ⟨_, hs, h⟩ := h.find
  exact pay (h.const_smul (Budget.bound_base.mpr (.refl _))) (by ugrow [hs, hd])

theorem small (h : Wrap.Small n A f x) : Thin n A f x :=
  ⟨h.1, Budget.strict_base.mpr h.2⟩

end Wisp

/-! ## Working jointly -/

abbrev Swing (b : Budget) (n : ℕ) (f : Hy (X → E)) (x : Hy X) :=
  JetAt b n 1 (fun y => f y - f x) x

theorem swing (h : JetAt b n 1 f x) : Swing b n f x :=
  h.sub (.const h.val)

theorem swing_id : Swing b n id x := by
  let L := ContinuousLinearMap.id ℝ X
  refine (JetAt.of_hasFDerivAt (k := n) (JetAt.const (c := L) (.const _)) ?_ ?_).of_le
    (.of_forall (Nat.le_succ _))
  · simp only [id, sub_self, norm_zero]
    exact .zero
  · exact .of_forall (Eventually.of_forall fun _ => L.hasFDerivAt.sub_const _)

theorem swing_const (c : Hy E) : Swing b n (fun _ => c) x := by
  simp only [Swing, sub_self]
  exact .zero

theorem swing_fst {z : Hy (X × Y)} : Swing b n Prod.fst z := swing_id.fst
theorem swing_snd {z : Hy (X × Y)} : Swing b n Prod.snd z := swing_id.snd

theorem swing_pair {g : Hy (X → F)} (h : Swing b n f x) (k : Swing b n g x) :
    Swing b n (fun z => (f z, g z)) x := h.prodMk k

theorem follow {u : Hy (Y → X)} (hu : Swing b n u y) (h : JetAt b n A f (u y)) :
    JetAt b n A (f ∘ u) y :=
  h.comp_centered hu (.const _)

theorem Wisp.follow {u : Hy (Y → X)} (h : Wisp b n A f (u y)) (hu : Swing .base n u y) :
    Wisp b n A (f ∘ u) y :=
  let ⟨_, hs, h⟩ := h.find
  pay (Sail.follow hu h) hs

theorem head {z : Hy (X × Y)} (h : JetAt b n A f z.1) :
    JetAt b n A (f ∘ Prod.fst) z := follow swing_fst h

theorem tail {z : Hy (Y × X)} (h : JetAt b n A f z.2) :
    JetAt b n A (f ∘ Prod.snd) z := follow swing_snd h

section

variable {p q : Hy P} {f : Hy (P × X → E)}

theorem freeze (h : JetAt b n A f (p, x)) :
    JetAt b n A (fun y => f (p, y)) x :=
  follow (swing_pair (swing_const p) swing_id) h

theorem Wisp.freeze (h : Wisp b n A f (p, x)) :
    Wisp b n A (fun y => f (p, y)) x :=
  h.follow (swing_pair (swing_const p) swing_id)

private theorem pair_seg {p q : P} {x : X} {z : P × X}
    (hz : z ∈ segment ℝ (p, x) (q, x)) :
    z.1 ∈ segment ℝ p q ∧ (z.1, x) = z := by
  rcases hz with ⟨a, b, ha, hb, h, rfl⟩
  exact ⟨⟨_, _, ha, hb, h, rfl⟩, Prod.ext rfl (by change x = a • x + b • x; rw [←add_smul, h, one_smul])⟩

theorem on_line {f : Hy (P × X → E)}
    (h : ∀ r : Hy P, Ev (r ∈ segment ℝ p q) → JetAt b n A f (r, x))
    (z : Hy (P × X)) (hz : Ev (z ∈ segment ℝ (p, x) (q, x))) : JetAt b n A f z :=
  (h z.1 (hz.mono fun h => (pair_seg h).1)).congr_point (hz.mono fun h => (pair_seg h).2)

variable [CompleteSpace E]

theorem span_cost
    (h : ∀ r : Hy P, Ev (r ∈ segment ℝ p q) → JetAt b (n+1) 1 f (r, x))
    (hd : ‖p-q‖ ≲[b] A) :
    JetAt b n A (fun y => f (p, y) - f (q, y)) x := by
  have hu : JetAt b n A (fun _ => p-q) x := .const hd
  have hv : JetAt b n A (fun y => y-y) x := by
    simp only [sub_self]; exact .zero
  simpa only [one_mul] using JetAt.comp_sub_centered
    (f := fun y => (p, y)) (g := fun y => (q, y)) (hu.prodMk hv)
    (swing_pair (swing_const p) swing_id)
    (swing_pair (swing_const q) swing_id)
    (on_line h) (.const _)

/-- Quadratic Taylor remainder in parameter, uniformly in space jets. -/
theorem span_second
    (h : ∀ r : Hy P, Ev (r ∈ segment ℝ p q) → JetAt b (n+2) 1 f (r, x))
    (hd : ‖p-q‖ ≲[b] A) :
    JetAt b n (A*A)
      (fun y => f (p, y) - f (q, y) - fderiv ℝ f (q, y) (p-q, 0)) x := by
  let c : Hy (P × X → (P × X) →L[ℝ] E) := fun z => chord f (z, (q, z.2))
  have hc (r : Hy P) (hr : Ev (r ∈ segment ℝ p q)) :
      JetAt b (n+1) 1 c (r, x) := by
    refine follow (swing_pair swing_id (swing_pair (swing_const q) swing_snd))
      (.chord (on_line ?_))
    intro s hs
    exact h s ((hr.and hs).mono fun ⟨hr, hs⟩ =>
      (convex_segment ..).segment_subset hr (right_mem_segment ..) hs)
  have hc1 : Ev (∀ z ∈ segment ℝ (p, x) (q, x), ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => (on_line h _ hz).cd.mono fun hz =>
      hz.of_le (by exact_mod_cast (by omega : 1 ≤ n+2))
  have hz : ‖(p-q, (0:X))‖ ≲[b] A := by simpa
  refine ((span_cost hc hd).clm_apply_const hz).congr ?_
  filter_upwards [hc1] with _ hi
  have ct : ContinuousAt (fun y => ((p, y), (q, y))) x :=
    (continuousAt_const.prodMk continuousAt_id).prodMk (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [ct.eventually (eventually_chord_apply_sub hi)] with y he
  simp only [Prod.mk_sub_mk, sub_self] at he
  simp only [c, sub_apply, he, chord_diag]

end

/-! ## First variations -/

def Runs (f : ℝ → X → E) (g : X → E) (x : X) :=
  ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f t y) (g y) 0

private theorem chain {f : ℝ → E} {v} {H : E → F}
    (h : HasDerivAt f v 0) (hk : DifferentiableAt ℝ H (f 0)) :
    HasDerivAt (H ∘ f) (fderiv ℝ H (f 0) v) 0 :=
  hk.hasFDerivAt.comp_hasDerivAt 0 h

section

variable {x : X} {f : ℝ → X → E}

theorem scalar_run (hf : DifferentiableAt ℝ (Function.uncurry f) (0, x)) :
    HasDerivAt (fun t => f t x) (fderiv ℝ (Function.uncurry f) (0, x) (1, 0)) 0 :=
  chain (f := fun t => (t, x)) ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..)) hf

theorem joint_near (hf : ContDiffAt ℝ n (Function.uncurry f) (0, x)) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n (Function.uncurry f) (0, y) :=
  (continuousAt_const.prodMk continuousAt_id).eventually (hf.eventually (by simp))

private theorem Runs.arrow {g} (h : Runs f g x) (c : ℝ)
    (hf : ContDiffAt ℝ (n+1 : ℕ) (Function.uncurry f) (0, x)) :
    (fun y => fderiv ℝ (Function.uncurry f) (0, y) (c, 0)) =ᶠ[𝓝 x] c • g := by
  filter_upwards [h, joint_near hf] with y hd hy
  rw [Pi.smul_apply, hd.unique (scalar_run (hy.differentiableAt (by simp))), ←map_smul]
  simp

end

section

variable {f : Hy (ℝ → X → E)}

theorem Wisp.velocity (h : Wisp b (n+1) A (Function.uncurry f) (0, x))
    (hr : Ev (Runs f g x)) : Wisp b n A g x := by
  obtain ⟨_, hs, h⟩ := h.find
  have hj := (Sail.freeze (n := n) h.fderiv).clm_apply_const
    (c := ((1:ℝ), (0:X))) (.const _)
  simp only [one_mul] at hj
  refine (pay hj hs).germ ?_
  filter_upwards [hr, h.cd] with _ hh hd
  simpa only [one_smul] using hh.arrow 1 hd

variable [CompleteSpace E]

/-- A separation of super-polynomial smallness. -/
structure Hop (δ : Hy ℝ) : Prop where
  pos : Ev (0 < δ)
  tiny : δ ≺[pulse.poly] 1

theorem hop_below {t : Hy ℝ} (ht : Ev (0 < t)) :
    ∃ δ : Hy ℝ, Hop δ ∧ Ev (δ ∈ Ioo 0 t) := by
  obtain ⟨d, hd, hp⟩ := pulse.poly.exists_eps
  let δ : Hy ℝ := min d (t/2)
  have hh : Ev (δ ∈ Ioo 0 t) :=
    (hp.and ht).mono fun ⟨hd, ht⟩ =>
      ⟨lt_min hd (half_pos ht), (min_le_right ..).trans_lt (half_lt_self ht)⟩
  have h0 : Ev (0 < δ) := hh.mono fun h => h.1
  have h1 : Ev (δ ≤ d) := .of_forall (min_le_left ..)
  exact ⟨δ, ⟨h0, by ugrow [h0, h1, hd]⟩, hh⟩

theorem Hop.nz {δ : Hy ℝ} (h : Hop δ) : Ev (δ ≠ 0) := h.pos.mono fun h => h.ne'

theorem remainder {δ : Hy ℝ} (hd : Hop δ)
    (hf : ∀ t : Hy ℝ, t ≺ 1 → JetAt pulse.poly (n+2) 1 (Function.uncurry f) (t, x))
    (hr : Ev (Runs f g x)) :
    Wisp pulse.poly n δ (f δ - f 0 - δ • g) x := by
  have hz : (0 : Hy ℝ) ≺ 1 := by ugrow []
  have hseg (t : Hy ℝ) (ht : Ev (t ∈ segment ℝ δ 0)) :
      JetAt pulse.poly (n+2) 1 (Function.uncurry f) (t, x) := by
    have hh : Ev (t ∈ Icc 0 δ) :=
      (ht.and hd.pos).mono fun ⟨h, hp⟩ => by
        rw [segment_symm, segment_eq_Icc hp.le] at h
        exact h
    exact hf t (by ugrow [hh.mono fun h => h.1, hh.mono fun h => h.2, hd.tiny])
  have hw := Wisp.mk (span_second hseg (A := δ) (by simp only [sub_zero]; ugrow []))
    (A := δ) (by ugrow [hd.nz, hd.tiny])
  simp only [sub_zero] at hw
  refine hw.germ ?_
  filter_upwards [hr, (hf 0 hz).cd] with _ hh hf
  exact (EventuallyEq.refl _ (f δ - f 0)).sub (hh.arrow δ hf)

end

/-- An ordinary scalar path with given initial velocity, in a germ. -/
structure Turn (f : ℝ → X → E) (g : X → E) (x : X) : Prop where
  cd : ContDiffAt ℝ 3 (Function.uncurry f) (0, x)
  runs : Runs f g x

namespace Turn

variable {x : X} {f : ℝ → X → E} {g : X → E}

theorem nearby (h : Turn f g x) : ∀ᶠ y in 𝓝 x, Turn f g y := by
  have he : ∀ᶠ y in 𝓝 x, Runs f g y := eventually_eventually_nhds.mpr h.runs
  filter_upwards [he, joint_near (n := 3) h.cd] with y hr hc
  exact ⟨hc, hr⟩

theorem here (h : Turn f g x) : HasDerivAt (fun t => f t x) (g x) 0 :=
  h.runs.self_of_nhds

theorem cont (h : Turn f g x) : ContinuousAt (f 0) x :=
  h.cd.continuousAt.comp (f := fun y => (0, y)) (continuousAt_const.prodMk continuousAt_id)

theorem step {y : ℝ → X} {v} (h : Turn f g (y 0)) (hy : HasDerivAt y v 0) :
    HasDerivAt (fun t => f t (y t)) (g (y 0) + fderiv ℝ (f 0) (y 0) v) 0 := by
  let J := fderiv ℝ (Function.uncurry f) (0, y 0)
  have hf := h.cd.differentiableAt (by decide)
  have hz : HasFDerivAt (f 0) (J.comp (.inr ℝ ℝ X)) (y 0) :=
    hf.hasFDerivAt.comp (f := fun z => (0, z)) _ (ContinuousLinearMap.inr ℝ ℝ X).hasFDerivAt
  rw [h.here.unique (scalar_run hf), hz.fderiv]
  change HasDerivAt _ (J (1, 0) + J (0, v)) _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact chain ((hasDerivAt_id' (0:ℝ)).prodMk hy) hf

theorem linear {k : X → E} (hk : ContDiffAt ℝ 3 k x) (hg : ContDiffAt ℝ 3 g x) :
    Turn (fun t => k + t • g) g x where
  cd := (hk.comp _ (f := Prod.snd) contDiffAt_snd).add
    (contDiffAt_fst.smul (hg.comp _ (f := Prod.snd) contDiffAt_snd))
  runs := .of_forall fun y => by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (g y)).const_add (k y)

end Turn

structure Bend (r : ℝ → Rep) (s : Rep) (z : Pad) : Prop where
  slow : Turn (fun t => (r t).g) s.g z.1
  amp : Turn (fun t => (r t).amp) s.amp z
  phase : Turn (fun t => (r t).φ) s.φ z.1

theorem reads_grad : ReadsJet (grad (n := 4) (E := ℝ)) :=
  ReadsJet.pi fun i => ReadsJet.first (Pi.single i 1)

namespace Bend

variable {r : ℝ → Rep} {s : Rep} {z : Pad} {K : ℝ}

theorem nearby (h : Bend r s z) : ∀ᶠ y in 𝓝 z, Bend r s y := by
  filter_upwards [h.amp.nearby, continuousAt_fst.eventually
    (h.slow.nearby.and h.phase.nearby)] with y ha hh
  exact ⟨hh.1, ha, hh.2⟩

private abbrev hasDerivative (f : ℝ → X) (v : X) := HasDerivAt f v 0

private theorem pairD {f : ℝ → X} {g : ℝ → Y} {x y}
    (hx : hasDerivative f x) (hy : hasDerivative g y) :
    hasDerivative (fun t => (f t, g t)) (x, y) := hx.prodMk hy

private theorem stop (x : X) : hasDerivative (fun _ => x) 0 := hasDerivAt_const _ _

private theorem cd_del (a : QForm.Args Reduced.Param SymIx)
    (h0 : Reduced.Good a.1.2.2.1.1)
    (h1 : Reduced.Good (a.1.2.2.1.1 + a.1.1 • a.2.2.1.1.1)) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) Reduced.qform.Del a :=
  Reduced.qform.cd_Del a.1.1 a.1.2 a.2.1 a.2.2
    (Reduced.qform_smooth h0) (Reduced.qform_smooth h1)

theorem del_run (m : EnvFn) {p : ℝ} (h : Bend r s z)
    (h0 : Reduced.Good ((r 0).g z.1))
    (h1 : Reduced.Good ((r 0).g z.1 + p • (r 0).amp z)) :
    Runs (fun t => del p m (r t)) (dDel p m 0 (r 0) s) z := by
  have ct := h.slow.cont.comp (x := z) continuousAt_fst
  have ca := ct.add (h.amp.cont.const_smul p)
  filter_upwards [h.nearby, ct.eventually (Reduced.isOpen_good.mem_nhds h0),
    ca.eventually (Reduced.isOpen_good.mem_nhds h1)] with y h h0 h1
  have hd : hasDerivative (fun t => delArgs p m (r t) y) (delArgs 0 0 s y) :=
    pairD (pairD (stop p) (pairD (stop (m y.1))
      (reads_j2.variation h.slow.cd h.slow.runs)))
      (pairD (reads_jCov.variation h.phase.cd h.phase.runs)
        (reads_jFast.variation h.amp.cd h.amp.runs))
  have cd : DifferentiableAt ℝ Reduced.qform.Del (delArgs p m (r 0) y) :=
    (cd_del (delArgs p m (r 0) y) h0 h1).differentiableAt (by decide)
  exact chain hd cd

theorem eik_run (h : Bend r s z)
    (h0 : Reduced.Good ((r 0).g z.1)) :
    Runs (fun t => eik (r t)) (dEik (r 0) s) z.1 := by
  filter_upwards [h.slow.nearby, h.phase.nearby,
    h.slow.cont.eventually (Reduced.isOpen_good.mem_nhds h0)] with y hg hp h0
  have hd : HasDerivAt (fun t => eikArgs (r t) y) (eikArgs s y) 0 :=
    hg.here.prodMk (reads_grad.variation hp.cd hp.runs)
  have cd : DifferentiableAt ℝ GlobalK.eik (eikArgs (r 0) y) :=
    (GlobalK.eik_cd h0).differentiableAt (by decide)
  exact chain hd cd

private theorem eval_here {x} (h : Bend r s (WJ.angle (r 0).φ K⁻¹ x)) (hK : K ≠ 0) :
    HasDerivAt (fun t => (r t).eval K x) (dEval K (r 0) s x) 0 := by
  let p := K⁻¹
  let y t := WJ.angle (r t).φ p x
  have hy : HasDerivAt y (0, p⁻¹ * s.φ x) 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk (h.phase.here.const_mul p⁻¹)
  let J := fderiv ℝ (r 0).amp (y 0)
  suffices dEval K (r 0) s x =
      s.g x + p • (s.amp (y 0) + J (0, p⁻¹ * s.φ x)) by
    rw [this]
    exact h.slow.here.add ((h.amp.step hy).const_smul p)
  rw [smul_add, ← map_smul]
  have : p • ((0, p⁻¹ * s.φ x) : Pad) = s.φ x • (0, 1) := by
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero,
      smul_eq_mul, smul_eq_mul, mul_one, mul_inv_cancel_left₀ (inv_ne_zero hK)]
  rw [this, map_smul]
  rfl

theorem eval_run {x} (h : Bend r s (WJ.angle (r 0).φ K⁻¹ x)) (hK : K ≠ 0) :
    Runs (fun t => (r t).eval K) (dEval K (r 0) s) x := by
  have ct : ContinuousAt (WJ.angle (r 0).φ K⁻¹) x :=
    continuousAt_id.prodMk (continuousAt_const.mul h.phase.cont)
  exact (ct.eventually h.nearby).mono fun _ h => h.eval_here hK

end Bend

def HasRoom (v : Hy (Ten ℝ)) :=
  ∃ u, Near (𝓝 u) v ∧ Reduced.Good u

namespace HasRoom

variable {u v : Hy (Ten ℝ)} {p : Hy ℝ}

theorem good {a} (h : HasRoom u) (hn : Near (𝓝 a) u) : Reduced.Good a :=
  let ⟨_, he, hg⟩ := h
  he.unique hn ▸ hg

theorem ev (h : HasRoom u) : Ev (Reduced.Good u) :=
  let ⟨_, he, hg⟩ := h
  he.ev (Reduced.isOpen_good.mem_nhds hg)

theorem shift (h : HasRoom u) (hd : ‖v-u‖ ≺ 1) : HasRoom v := by
  obtain ⟨_, hn, hg⟩ := h
  have ne : Near (𝓝 0) (v-u) := near_nhds_iff.mpr (by simpa)
  exact ⟨_, by simpa only [zero_add, sub_add_cancel] using ne.add hn, hg⟩

theorem drift (h : HasRoom u) (hp : p ≺ 1) (hv : ‖v‖ ≲ 1) :
    HasRoom (u + p • v) := by
  apply h.shift
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  ugrow [hp, hv]

theorem fast (h : HasRoom u) (hv : ‖v‖ ≲ 1) : HasRoom (u + pulse.K⁻¹ • v) :=
  h.drift (by ugrow [pulse.K_sub]) hv

end HasRoom

/-! ## Envelope of Taylor profile -/

theorem stripe {t : Hy ℝ} (hf : AtCost n A f x) (hg : AtCost n A g x)
    (ht : t ≲ 1) :
    AtCost n A (fun z => f z.2 + z.1 • g z.2) (t, x) := by
  have h : AtCost n 1 id t :=
    .of_clm (L := .id ℝ ℝ) (.const _) (Budget.of_bound _ (by change ‖t‖ ≲ 1; ugrow [ht]))
  have h' : AtCost n 1 Prod.fst (t, x) := head (f := id) h
  apply (tail hf).add
  simpa only [one_mul] using! h'.smul (tail hg) (.const _)

structure Breezy (n : ℕ) (r : Hy Rep) (z : Hy Sp) : Prop where
  slow : AtCost n 1 r.g z
  amp (θ : Hy ℝ) : AtCost n 1 r.amp (z, θ)
  phase : AtCost n 1 r.φ z

theorem Breezy.lower {r : Hy Rep} {z : Hy Sp} (h : Breezy n r z) (le : m ≤ n) :
    Breezy m r z :=
  ⟨h.slow.less le, fun θ => (h.amp θ).less le, h.phase.less le⟩

structure Ribbon (n : ℕ) (r : Hy (ℝ → Rep)) (t : Hy ℝ) (x : Hy Sp) : Prop where
  slow : AtCost n 1 (fun z => (r z.1).g z.2) (t, x)
  amp (θ : Hy ℝ) : AtCost n 1 (fun z => (r z.1).amp z.2) (t, x, θ)
  phase : AtCost n 1 (fun z => (r z.1).φ z.2) (t, x)
  room : HasRoom ((r t).g x)

namespace Ribbon

variable {r : Hy (ℝ → Rep)} {x : Hy Sp} {t : Hy ℝ}

theorem eval_cost (h : Ribbon n r t x) :
    JetAt pulse.poly n 1 (fun z => (r z.1).eval pulse.K z.2) (t, x) := by
  have low := (h.phase.mono_budget pulse.poly.base_le).const_smul
    (show (pulse.K⁻¹)⁻¹ ≲[pulse.poly] 1 by simpa only [inv_inv] using pulse.K_poly.1)
  simp only [one_mul, smul_eq_mul] at low
  have ang : Swing pulse.poly n
      (fun z => (z.1, WJ.angle (r z.1).φ pulse.K⁻¹ z.2)) (t, x) :=
    swing_pair swing_fst (swing_pair swing_snd (swing low))
  apply (h.slow.mono_budget pulse.poly.base_le).add
  have hh := follow ang ((h.amp _).mono_budget pulse.poly.base_le)
  have hh := hh.const_smul (show pulse.K⁻¹ ≲[pulse.poly] 1 by ugrow [pulse.K_sub])
  simp only [one_mul] at hh
  exact hh

theorem eik_cost (h : Ribbon (n+2) r t x) :
    AtCost n 1 (fun z => eik (r z.1) z.2) (t, x) := by
  have hh : AtCost n 1 (fun z => eikArgs (r z.1) z.2) (t, x) :=
    (h.slow.less (Nat.le_add_right _ _)).prodMk
      (reads_grad.family.jetAt h.phase)
  obtain ⟨a, ha⟩ := Appears.of_bound hh
  have hg := h.room.good (a := a.1) (ha.near.map_nhds continuousAt_fst)
  exact (ha.comp (contDiffAt_infty.mp (GlobalK.eik_cd hg) _)).jet

private theorem lift {g : Hy (P × X → E)} {z : Hy (P × X × Y)}
    (h : AtCost n A g (z.1, z.2.1)) :
    AtCost n A (fun z => g (z.1, z.2.1)) z :=
  follow (swing_pair swing_fst swing_snd.fst) h

private theorem args_cost (h : Ribbon (n+2) r t x)
    {m : Hy EnvFn} (hm : AtCost n 1 m x) (θ : Hy ℝ) :
    AtCost n 1 (fun z => delArgs pulse.K⁻¹ m (r z.1) z.2) (t, x, θ) := by
  have hg : AtCost n 1 (fun z => (pulse.K⁻¹, m z.2, j2 (r z.1).g z.2)) (t, x) :=
    JetAt.prodMk (.const (Budget.of_bound _ (by ugrow [pulse.K_sub])))
      ((tail hm).prodMk (reads_j2.family.jetAt h.slow))
  have hp : AtCost n 1 (fun z => jCov (r z.1).φ z.2) (t, x) :=
    reads_jCov.family.jetAt h.phase
  have ha : AtCost n 1 (fun z => jFast (r z.1).amp z.2) (t, x, θ) :=
    reads_jFast.family.jetAt (h.amp θ)
  exact (lift hg).prodMk ((lift hp).prodMk ha)

-- Size for properness of the product jet.

set_option synthInstance.maxSize 2000 in
theorem del_cost (h : Ribbon (n+2) r t x)
    {m : Hy EnvFn} (hm : AtCost n 1 m x) (θ : Hy ℝ) :
    AtCost n 1 (fun z => del pulse.K⁻¹ m (r z.1) z.2) (t, x, θ) := by
  obtain ⟨a, ha⟩ := Appears.of_bound (h.args_cost hm θ)
  have hg := h.room.good (a := a.1.2.2.1.1)
    (ha.near.map_nhds continuousAt_fst.snd.snd.fst.fst)
  have he : a.1.1 = 0 :=
    (ha.near.map_nhds continuousAt_fst.fst).unique
      (near_nhds_iff.mpr (by
        change dist pulse.K⁻¹ 0 ≺ 1
        simp only [dist_zero_right]
        ugrow [pulse.K_sub]))
  have hs : ContDiffAt ℝ n Reduced.qform.Del a :=
    contDiffAt_infty.mp (Bend.cd_del a hg
      (by rw [he, zero_smul, add_zero]; exact hg)) n
  exact (ha.comp hs).jet

end Ribbon

/-- A pair: representative and velocity, both bounded through high order,
and with clearance (so equation calculations are regular). The velocity
need not be an actual derivative.

For such a pair we'll use the *line* with given initial value and velocity.
By the `Bend` lemmas read on this line, we compute first derivatives of
all errors. We also have high joint bounds on the line at all small times
(`Ribbon` lemmas). Then Taylor (`remainder`) gives actual pairs of
representatives encoding the variation: for errors negligible *at first
order* we get negligible secants too (`tip_*` lemmas). -/
structure Tipping (n : ℕ) (r s : Hy Rep) (x : Hy Sp) : Prop where
  cost : Breezy n r x
  velocity : Breezy n s x
  room : HasRoom (r.g x)

namespace Tipping

variable {r s : Hy Rep} {x : Hy Sp} {δ : Hy ℝ}

theorem lower (h : Tipping n r s x) (le : m ≤ n) : Tipping m r s x :=
  ⟨h.cost.lower le, h.velocity.lower le, h.room⟩

theorem ribbon (h : Tipping n r s x) {t : Hy ℝ} (ht : t ≺ 1) :
    Ribbon n (fun t => r+t • s) t x where
  slow := stripe h.cost.slow h.velocity.slow ht.bound
  amp θ := stripe (h.cost.amp θ) (h.velocity.amp θ) ht.bound
  phase := stripe h.cost.phase h.velocity.phase ht.bound
  room := h.room.drift ht h.velocity.slow.cost

theorem bend (h : Tipping 3 r s x) (θ : Hy ℝ) :
    Ev (Bend (fun t => r+t • s) s (x, θ)) := by
  filter_upwards [h.cost.slow.cd, h.velocity.slow.cd,
    (h.cost.amp θ).cd, (h.velocity.amp θ).cd,
    h.cost.phase.cd, h.velocity.phase.cd] with _ a b c d e f
  exact ⟨Turn.linear a b, Turn.linear c d, Turn.linear e f⟩

end Tipping

structure Bending (w : Hy (ℝ → Rep)) (r s : Hy Rep) (x : Hy Sp) : Prop where
  center : Ev (w 0 = r)
  bend (θ : Hy ℝ) : Ev (Bend w s (x, θ))
  cost : Breezy 0 r x
  room : HasRoom (r.g x)

namespace Bending

variable {w : Hy (ℝ → Rep)} {r s : Hy Rep} {x : Hy Sp}

theorem del_step (h : Bending w r s x) (m : Hy EnvFn) (θ : Hy ℝ) :
    Ev (Runs (fun t => del pulse.K⁻¹ m (w t)) (dDel pulse.K⁻¹ m 0 r s) (x, θ)) := by
  filter_upwards [h.center, h.bend θ, h.room.ev, (h.room.fast (h.cost.amp θ).cost).ev]
    with _ he hb hg ha
  rw [← he] at hg ha ⊢
  exact hb.del_run _ hg ha

theorem eik_step (h : Bending w r s x) :
    Ev (Runs (fun t => eik (w t)) (dEik r s) x) := by
  filter_upwards [h.center, h.bend 0, h.room.ev] with _ he hb hg
  rw [← he] at hg ⊢
  exact hb.eik_run hg

theorem eval_step (h : Bending w r s x) :
    Ev (Runs (fun t => (w t).eval pulse.K) (dEval pulse.K r s) x) := by
  filter_upwards [h.center, h.bend (WJ.angle (w 0).φ pulse.K⁻¹ x).2, pulse.K_pos]
    with _ he hb hk
  rw [← he]
  exact Bend.eval_run hb hk.ne'

end Bending

namespace Tipping

variable {r s : Hy Rep} {x : Hy Sp} {δ : Hy ℝ}

theorem bending (h : Tipping (n+4) r s x) :
    Bending (fun t => r+t • s) r s x :=
  ⟨.of_forall (by intros; rw [zero_smul, add_zero]), (h.lower (by omega)).bend,
    h.cost.lower (Nat.zero_le _), h.room⟩

private theorem strike {x : Hy X} (hd : Hop δ) (he : Wisp pulse.poly n δ (f - δ • g) x)
    (hg : Fleck n g x) : Wisp pulse.poly n δ f x :=
  he.offset (by simpa only [mul_one] using hg.scale hd.nz)

theorem tip_del {m : Hy EnvFn} (h : Tipping (n+4) r s x)
    (hm : AtCost (n+2) 1 m x) (hd : Hop δ) {θ : Hy ℝ}
    (he : Fleck n (dDel pulse.K⁻¹ m 0 r s) (x, θ)) :
    Wisp pulse.poly n δ (del pulse.K⁻¹ m (r+δ • s) - del pulse.K⁻¹ m r) (x, θ) := by
  refine strike hd ?_ he
  simpa only [zero_smul, add_zero] using remainder hd
    (fun _ ht => ((h.ribbon ht).del_cost hm θ).mono_budget pulse.poly.base_le)
    (h.bending.del_step m θ)

theorem tip_eik (h : Tipping (n+4) r s x) (hd : Hop δ) (he : Fleck n (dEik r s) x) :
    Wisp pulse.poly n δ (eik (r+δ • s) - eik r) x := by
  refine strike hd ?_ he
  simpa only [zero_smul, add_zero] using remainder hd
    (fun _ ht => (h.ribbon ht).eik_cost.mono_budget pulse.poly.base_le)
    h.bending.eik_step

theorem tip_eval (h : Tipping (n+4) r s x) (hd : Hop δ) {u : Hy TenField}
    (he : Fleck n (u - dEval pulse.K r s) x) :
    Wisp pulse.poly n δ (δ • u - ((r+δ • s).eval pulse.K - r.eval pulse.K)) x := by
  have w := remainder hd
    (fun _ ht => ((h.lower (Nat.le_add_right (n+2) 2)).ribbon ht).eval_cost)
    h.bending.eval_step
  simp only [zero_smul, add_zero] at w
  have e := he.scale hd.nz
  simp only [mul_one, smul_sub] at e
  simpa only [sub_sub_sub_cancel_right] using e.sub w

end Tipping

/-! ## Germs and amplitude-free regions -/

def Same (x : Sp) (r s : Rep) :=
  r.g =ᶠ[𝓝 x] s.g ∧
  (∀ᶠ y in 𝓝 x, ∀ θ, r.amp (y, θ) = s.amp (y, θ)) ∧
  r.φ =ᶠ[𝓝 x] s.φ

def Dry (x : Sp) (r : Rep) := ∀ᶠ y in 𝓝 x, ∀ θ, r.amp (y, θ) = 0

namespace Same

variable {x : Sp} {r r' s s' : Rep}

theorem symm (h : Same x r s) : Same x s r :=
  ⟨h.1.symm, h.2.1.mono fun _ h t => (h t).symm, h.2.2.symm⟩

theorem nearby (h : Same x r s) : ∀ᶠ y in 𝓝 x, Same y r s :=
  (eventually_eventually_nhds.mpr h.1).and
    ((eventually_eventually_nhds.mpr h.2.1).and (eventually_eventually_nhds.mpr h.2.2))

theorem amp (h : Same x r s) (θ) :
    r.amp =ᶠ[𝓝 (x, θ)] s.amp :=
  (continuousAt_fst.eventually h.2.1).mono fun z hz => hz z.2

theorem args (h : Same x r s) (p : ℝ) (m : EnvFn) (θ) :
    delArgs p m r (x, θ) = delArgs p m s (x, θ) := by
  simp only [delArgs, WJ.j2_congr h.1, jCov_congr h.2.2, jFast_congr (h.amp θ)]

theorem del_eq (h : Same x r s) (p : ℝ) (m : EnvFn) (θ) :
    del p m r =ᶠ[𝓝 (x, θ)] del p m s :=
  (continuousAt_fst.eventually h.nearby).mono fun z hz =>
    congrArg Reduced.qform.Del (hz.args p m z.2)

theorem dDel_eq (h : Same x r s) (k : Same x r' s') (p : ℝ) (m : EnvFn) (θ) :
    dDel p m 0 r r' =ᶠ[𝓝 (x, θ)] dDel p m 0 s s' := by
  filter_upwards [continuousAt_fst.eventually (h.nearby.and k.nearby)] with ⟨y, t⟩ ⟨h, k⟩
  rw [dDel, dDel, h.args, k.args]

theorem eik_args (h : Same x r s) :
    eikArgs r x = eikArgs s x := by
  refine Prod.ext h.1.self_of_nhds ?_
  change grad r.φ x = _
  exact congrArg Prod.fst (jCov_congr h.2.2)

theorem eik_eq (h : Same x r s) : eik r =ᶠ[𝓝 x] eik s :=
  h.nearby.mono fun _ h => congrArg GlobalK.eik h.eik_args

theorem dEik_eq (h : Same x r s) (k : Same x r' s') :
    dEik r r' =ᶠ[𝓝 x] dEik s s' := by
  filter_upwards [h.nearby, k.nearby] with _ h k
  rw [dEik, dEik, h.eik_args, k.eik_args]

theorem eval_eq (h : Same x r s) (K : ℝ) : r.eval K =ᶠ[𝓝 x] s.eval K := by
  filter_upwards [h.1, h.2.1, h.2.2] with _ hg ha hp
  simp only [Rep.eval, Pi.add_apply, Pi.smul_apply, Function.comp_apply, WJ.angle, hg, hp, ha]

theorem dEval_eq (h : Same x r s) (k : Same x r' s') (K : ℝ) :
    dEval K r r' =ᶠ[𝓝 x] dEval K s s' := by
  filter_upwards [h.nearby, k.1, k.2.1, k.2.2] with y h hg ha hp
  have hd (θ) := (dTheta_congr (h.amp θ)).self_of_nhds
  simp only [dEval, WJ.angle, h.2.2.self_of_nhds, hg, ha, hp, hd]

end Same

namespace Dry

variable {x : Sp} {r s : Rep}

theorem nearby (h : Dry x r) : ∀ᶠ y in 𝓝 x, Dry y r :=
  eventually_eventually_nhds.mpr h

theorem amp (h : Dry x r) (θ) : r.amp =ᶠ[𝓝 (x, θ)] 0 := by
  unfold Dry at h
  exact (continuousAt_fst.eventually h).mono fun z hz => hz z.2

theorem fast (h : Dry x r) (θ) : jFast r.amp (x, θ) = 0 := by
  rw [jFast_congr (h.amp θ), jFast_zero]

theorem eval_eq (h : Dry x r) (K : ℝ) : r.eval K =ᶠ[𝓝 x] r.g := by
  unfold Dry at h
  filter_upwards [h] with _ ha
  simp only [Rep.eval, Pi.add_apply, Pi.smul_apply, Function.comp_apply, WJ.angle, ha,
    smul_zero, add_zero]

theorem dEval_eq (h : Dry x r) (k : Dry x s) (K : ℝ) :
    dEval K r s =ᶠ[𝓝 x] s.g := by
  unfold Dry at k
  filter_upwards [h.nearby, k] with y h k
  have hd (θ) : dTheta r.amp (y, θ) = 0 := by
    rw [(dTheta_congr (h.amp θ)).self_of_nhds]
    simp [dTheta]
  simp only [dEval, WJ.angle, k, hd, smul_zero, add_zero]

variable [Reduced.ReducedAPI]

theorem del_eq (h : Dry x r) (p : ℝ) (m : EnvFn) (θ) :
    del p m r =ᶠ[𝓝 (x, θ)] ress m r.g ∘ Prod.fst := by
  filter_upwards [continuousAt_fst.eventually h.nearby] with ⟨y, t⟩ h
  rw [del, delArgs, h.fast, QForm.Del_no_amp, Reduced.qform_one]
  rfl

theorem dDel_eq (h : Dry x r) (k : Dry x s)
    (hg : ∀ᶠ y in 𝓝 x, Reduced.Good (r.g y)) (p : ℝ) (m : EnvFn) (θ) :
    dDel p m 0 r s =ᶠ[𝓝 (x, θ)] dRess m 0 r.g s.g ∘ Prod.fst := by
  filter_upwards [continuousAt_fst.eventually
    (h.nearby.and (k.nearby.and hg))] with ⟨y, t⟩ ⟨h, k, hg⟩
  rw [dDel, delArgs, delArgs, h.fast, k.fast, QForm.dDel_no_amp, Reduced.qform_one]
  · rfl
  · exact Reduced.qform_smooth hg

end Dry

/-! ### Shifting a negligible error in the slow equation -/

theorem Wisp.read {op : (X → E) → X → F} (h : Wisp b (n+2) A (f-g) x)
    (hf : AtCost (n+2) 1 f x) (ho : ReadsJet op) :
    Wisp b n A (op f - op g) x := by
  obtain ⟨_, hs, h⟩ := h.find
  refine (pay (ho.jetAt h) hs).germ ?_
  filter_upwards [h.cd, hf.cd] with _ hd hf
  have hg : ContDiffAt ℝ (n+2:ℕ) g x := by
    simpa only [Pi.sub_apply, sub_sub_cancel] using hf.sub hd
  have le : 2 ≤ ((n+2:ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 n
  filter_upwards [(hf.of_le le).eventually (by decide), (hg.of_le le).eventually (by decide)]
    with _ hf hg
  exact ho.sub hf hg

private abbrev Inputs := Reduced.Param × Jet2 (Ten ℝ)
private def slowMap (a : Inputs × Inputs) :=
  (Reduced.form.resid a.1, fderiv ℝ Reduced.form.resid a.1 a.2)

theorem Wisp.reverse (h : Wisp b n A (f-g) x) : Wisp b n A (g-f) x := by
  simpa only [neg_sub] using h.neg

-- For the product of two such jets.

set_option synthInstance.maxSize 2500 in
private theorem slow_cd {a : Inputs × Inputs} (h : Reduced.Good a.1.2.1.1) :
    ContDiffAt ℝ n slowMap a := by
  have hc : ContDiffAt ℝ ((n:WithTop ℕ∞)+1) Reduced.form.resid a.1 :=
    Reduced.form_resid_cd contDiffAt_id h
  exact ((hc.of_le (le_add_of_nonneg_right zero_le_one)).comp _ contDiffAt_fst).prodMk
    (((hc.fderiv_right le_rfl).comp _ contDiffAt_fst).clm_apply contDiffAt_snd)

theorem Wisp.prod {g : Hy (X → F)}
    (h : Wisp b n A f x) (k : Wisp b n A g x) :
    Wisp b n A (fun y => (f y, g y)) x :=
  let ⟨_, hs, h, k⟩ := h.both k
  pay (h.prodMk k) hs

section

variable {x : Hy Sp} {r s : Hy Rep} {m : Hy EnvFn} {u v : Hy TenField}
  (ht : Tipping (n+2) r s x)
  (hm : AtCost n 1 m x)
  (h0 : Fleck (n+2) (u - r.g) x)
  (h1 : Fleck (n+2) (v - s.g) x)

include ht hm h0 h1

-- For the product of two such jets.

set_option synthInstance.maxSize 2500 in
private theorem slow_change :
    Fleck n (ress m u - ress m r.g) x ∧
    Fleck n (dRess m 0 u v - dRess m 0 r.g s.g) x := by
  let pair : Hy (TenField → TenField → Sp → Inputs × Inputs) := fun g w y =>
    ((m y, WJ.j2 g y), (0, WJ.j2 w y))
  have hh : AtCost n 1 (pair r.g s.g) x :=
    (hm.prodMk (reads_j2.jetAt ht.cost.slow)).prodMk
      (JetAt.prodMk .zero (reads_j2.jetAt ht.velocity.slow))
  obtain ⟨a, ha⟩ := Appears.of_bound hh
  have hg := ht.room.good (a := a.1.2.1.1) (ha.near.map_nhds continuousAt_fst.snd.fst.fst)
  have diff : Fleck n (pair u v - pair r.g s.g) x := by
    have hz : Fleck n (0 : Hy EnvFn) x := Wisp.zero (.of_forall one_ne_zero)
    have hd : Fleck n (m-m) x := by simpa only [sub_self]
    have hd' : Fleck n ((0:EnvFn)-0) x := by simpa only [sub_self]
    exact (hd.prod (h0.reverse.read ht.cost.slow reads_j2).reverse).prod
      (hd'.prod (h1.reverse.read ht.velocity.slow reads_j2).reverse)
  obtain ⟨_, hs, diff⟩ := diff.find
  have ht := Wisp.pay ((ha.shift diff hs.strict).lip ha diff (slow_cd hg)) hs
  exact ⟨ht.fst, ht.snd⟩

variable [Reduced.ReducedAPI]

theorem dry_region (hr : Ev (Dry x r)) (hs : Ev (Dry x s))
    (hu : Fleck n (ress m u) x) (hv : Fleck n (dRess m 0 u v) x)
    (p θ : Hy ℝ) :
    Fleck n (del p m r) (x, θ) ∧ Fleck n (dDel p m 0 r s) (x, θ) := by
  obtain ⟨a, b⟩ := slow_change ht hm h0 h1
  constructor
  · refine ((a.reverse.offset hu).follow (u := Prod.fst) (y := (x, θ)) swing_fst).germ ?_
    exact hr.mono fun h => (h.del_eq ..).symm
  · refine ((b.reverse.offset hv).follow (u := Prod.fst) (y := (x, θ)) swing_fst).germ ?_
    filter_upwards [hr, hs, ht.cost.slow.cd, ht.room.ev] with _ hr hs hc hg
    exact (hr.dDel_eq hs (hc.continuousAt.eventually
      (Reduced.isOpen_good.mem_nhds hg)) p m θ).symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail
