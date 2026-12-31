module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Fan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVIrisTriFlow
import Mathlib.Analysis.Calculus.Deriv.Abs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment

open Stabilization

/-!
# Smearing through perturbed media

Push compatible densities, narrowly supported about the same sky point,
through the three media. This gives spatially periodic sends with the
prescribed differentiability. In addition we get the two-tier comparison:
smoothly small difference from base to intermediate; negligible difference
from intermediate to perturbed, through the available finite regularity.

The comparison can be made before the final momentum and duration
integration, at `drop`. Away from the macroscopic ray arc at given
duration, `drop` vanishes locally. Otherwise all three pushes have a
joint description locally via backward flow (even if some vanish there),
and we can use triple calculus and the local travel estimates.

This file also derives freshness of a base packet, simply taking constant
media and constant density triple.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow
open Stabilization.Branching Stabilization.Branching.Stab
open Set Filter MeasureTheory
open Ultra SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
## Local comparison along one compact ray

`Tide` bundles data of the three media; `Pool` gives where they are
compatible. At a segment in this region, compare local sky travel.
There is no assumption about the actual media away from the track.

`travel` applies the perturbation lemma `Tri.travel`.
-/

open Tri Tri.Layer

local notation "State" => V 4 → Ten ℝ

structure Tide where
  σ : Laser.Scale
  δ : Hy ℝ
  tiny : δ ≺[σ.sub] 1
  n : ℕ
  g₀ : Met
  g₁ : Hy Met
  g₂ : Hy Met
  q₀ : State
  q₁ : Hy (State)
  q₂ : Hy (State)

namespace Tide
open SmoothBranching.Extensions

variable (c : Tide)

def g : Triple Met := trio c.g₀ c.g₁ c.g₂
def q : Triple (State) := trio c.q₀ c.q₁ c.q₂

def order : Layer → ℕ∞
 | lo | mid => ⊤
 | hi => c.n

structure Pool (x : V 4) : Prop where
  local₀ : x ∈ region ⊤ c.g₀ c.q₀
  halo : Halo c.σ c.δ (c.n + 2) c.q x
  reads (i : Layer) (y : Hy (V 4)) : Near (𝓝 x) y → Ev (c.g i y = Reduced.decode (c.q i y))

def Wades (d : ℝ) (z : Sky) :=
  z.ThroughTo c.g₀ {x | c.Pool x} (z.t + d)

def drift : Triple (ℝ × Sky → Sky) := fun i => Function.uncurry (move (c.g i))

variable {c} {x : V 4} {y : Hy (V 4)}

namespace Pool

variable (h : c.Pool x)
include h

lemma start : Damp ⊤ c.g₀ c.q₀ x :=
  (region_iff.mp h.local₀).self_of_nhds

lemma near_q (hy : Near (𝓝 x) y) (i) : Near (𝓝 (c.q₀ x)) (c.q i y) :=
  (h.halo y hy).near c.tiny (hy.map_nhds h.start.cd.continuousAt) i

lemma damp (hy : Near (𝓝 x) y) (i) : Ev (Damp (c.order i) (c.g i) (c.q i) y) := by
  have hs : Ev (Damp ⊤ c.g₀ c.q₀ y) := hy (region_iff.mp h.local₀)
  have hd : Ev (ContDiffAt ℝ (c.order i + 1 + 1 : WithTop ℕ∞) (c.q i) y) := by
    cases i
    · exact hs.mono Damp.cd
    · simpa [order] using! (h.halo y hy).smooth
    · simpa [order, add_assoc, ← one_add_one_eq_two] using ((h.halo y hy).jet hi).cd
  filter_upwards [hs, (h.near_q hy i).open Reduced.isOpen_good h.start.good, hd, h.reads i y hy]
    with _ hs hg hd he
  exact ⟨hs.small, hg, he, hd⟩

lemma wetPoint (hy : Near (𝓝 x) y) (i) :
    Ev (y ∈ region (c.order i) (c.g i) (c.q i)) :=
  (germ (p := Damp (c.order i) (c.g i) (c.q i)) hy (fun _ hy => h.damp hy i)).mono region_iff.mpr

lemma metric : Halo c.σ c.δ (c.n + 2) c.g x :=
  Halo.congr (fun y hy => (h.halo y hy).post c.tiny (h.near_q hy lo)
    (g := Reduced.decode) (.of_forall fun _ => Reduced.decode_cd contDiffAt_id)) h.reads

end Pool

variable {d e : ℝ} {z : Sky}

namespace Wades

variable (h : c.Wades d z)
include h

lemma sky : z.ThroughTo c.g₀ {x | c.Pool x} (z.t + d) := h

lemma base : Wet ⊤ c.g₀ c.q₀ d z := h.sky.mono (fun _ hx => Pool.local₀ hx)

lemma start : c.Pool z.1 := h.sky.start

lemma rev : c.Wades (-d) (move c.g₀ d z) := by
  simpa only [Wades, move, Sky.t_atTime, add_neg_cancel_right] using h.sky.rev

lemma on (he : e ∈ Icc 0 d) : c.Wades e z :=
  h.sky.sub (Sky.LivesFor.elapsed_mem.mpr (Icc_subset_uIcc he))

end Wades

private lemma regular {k : ℕ∞} {m : Met} {q : State} (h : x ∈ region k m q) :
    Regular m x := by
  refine ⟨(cd_region h).of_le (by simp [add_assoc, one_add_one_eq_two]), ?_⟩
  filter_upwards [region_iff.mp h] with _ hx
  rw [hx.decode]
  exact (Reduced.sliced_decode _).mpr hx.good

local notation "M" => Mat 4 4

private def medium (d : (M × (V 4 →L[ℝ] M)) × V 3) : Phase :=
  (Bichar.vel d.1.1 d.2, fun i => -hamVar d.1.1 d.2 (d.1.2 (tx 0 (Pi.single i 1))))

private lemma cd_medium {m p} (hm : Sliced m) (hp : p ≠ (0 : V 3)) (l) :
    ContDiffAt ℝ ω medium ((m, l), p) := by
  refine (cda (cd_vel (n := ω) hm hp) ((m, l), p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
    (contDiffAt_pi.mpr fun i => ?_)
  exact (cda (cd_hamVar hm hp) ((m, l), p) (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk
    (contDiffAt_fst.snd.clm_apply contDiffAt_const)))).neg

private def space (u : ℝ × Phase) := tx u.1 u.2.1

private lemma cd_space : ContDiff ℝ ∞ space := contDiff_fst.tx contDiff_snd.fst

private lemma medium_eq {m : Met} {u} (hu : u ∈ domain m) :
    field m u = medium ((m (space u), fderiv ℝ m (space u)), u.2.2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simpa only [dotProduct_single, mul_one] using! hu.1.force hu.2 (Pi.single i 1)

variable {u : ℝ × Phase} {v : Hy (ℝ × Phase)}

private lemma member (h : c.Pool (space u)) (hn : u.2.2 ≠ 0) (hv : Near (𝓝 u) v) (i) :
    Ev (v ∈ domain (c.g i)) :=
  ((h.wetPoint (hv.map_nhds cd_space.continuous.continuousAt) i).mono regular).and
    (hv.snd.snd (eventually_ne_nhds hn))

private lemma field_halo (h : c.Pool (space u)) (hn : u.2.2 ≠ 0) :
    Halo c.σ c.δ (c.n + 1) (fun i => field (c.g i)) u := by
  refine Halo.congr (f := fun i => fun v =>
    medium ((c.g i (space v), fderiv ℝ (c.g i) (space v)), v.2.2)) ?_
    fun i v hv => (member h hn hv i).mono medium_eq
  have hr := regular h.local₀
  intro v hv
  have hx := hv.map_nhds cd_space.continuous.continuousAt
  have hm := h.metric _ hx
  have a := ((hm.of_le (by omega)).prodMk hm.fderiv).pre (g := space)
    (.of_near (.of_forall fun _ => cd_space.contDiffAt) hv)
  have b := a.prodMk (At.standard hv (.of_forall fun _ => contDiffAt_snd.snd))
  have hmn := hx.map_nhds hr.cd.continuousAt
  have hdn := hx.map_nhds (hr.cd.continuousAt_fderiv (by simp))
  exact b.post c.tiny ((hmn.prodMk hdn).prodMk hv.snd.snd)
    (((cd_medium hr.sliced hn _).eventually (by simp)).mono fun _ hz => hz.of_le le_top)

private def pack (p : ℝ × Sky) := (p.2.t, p.2.phase, p.2.t + p.1)

private lemma cd_pack : ContDiff ℝ ∞ pack := by unfold pack; fun_prop

lemma travel (h : c.Wades d z) {p : Hy (ℝ × Sky)} (hp : Near (𝓝 (d, z)) p) :
    (∀ i, Ev (runs (c.g i) p.1 p.2)) ∧ At c.σ c.δ (c.n + 1) c.drift p := by
  have hp' := hp.map_nhds cd_pack.continuous.continuousAt
  obtain ⟨hm, hf⟩ := Tri.travel c.tiny (Nat.succ_pos c.n)
    (fun i => domain (c.g i)) (fun i => field (c.g i)) h.sky.livesTo.raw
    (Ev.of_forall ⟨rfl, rfl⟩) (fun _ => Ev.of_forall (Bichar.good _))
    (fun t ht v hv => by
      have hr := h.sky.sub ht
      have hn := hr.livesTo.raw.finish.2
      have hx : c.Pool (space (t, ray c.g₀ z.t z.phase t)) := hr.finish
      exact ⟨member hx hn hv, field_halo hx hn _ hv⟩)
    hp'
  have ha := hf.pre (g := pack) (.of_near (.of_forall fun _ => cd_pack.contDiffAt) hp)
  have hb := (At.standard hp (.of_forall fun _ => cd_pack.contDiffAt.snd.snd)).prodMk ha
  exact ⟨fun i => (hm i).1, hb.map Sky.phaseCLE.symm.toContinuousLinearMap⟩

namespace Wades

variable (h : c.Wades d z)
include h

variable {p : Hy (ℝ × Sky)} (hp : Near (𝓝 (d, z)) p)

lemma drift : Halo c.σ c.δ (c.n + 1) c.drift (d, z) :=
  fun _ hp => (travel h hp).2

include hp

lemma runs (i) : Ev (Pigment.runs (c.g i) p.1 p.2) :=
  (travel h hp).1 i

lemma near (i) : Near (𝓝 (move c.g₀ d z)) (c.drift i p) :=
  (h.drift p hp).near c.tiny (hp.map h.base.runs.cont) i

omit hp

lemma wet (hd : 0 < d) {w : Hy Sky} (hw : Near (𝓝 z) w) (i) :
    Ev (Wet (c.order i) (c.g i) (c.q i) d w) := by
  simp only [wet_iff, uIcc_of_le hd.le]
  refine (h.runs ((Near.const d).prodMk hw) i).and (ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_)
  obtain ⟨e, he, hnt⟩ := isCompact_Icc.exists_near ht
  exact (h.on he).rev.start.wetPoint ((h.on he).near (hnt.prodMk hw) i).fst i

end Wades

lemma wades (s : Stroke c.g₀ c.q₀ z d)
    (p : ∀ x ∈ track c.g₀ z d, Halo c.σ c.δ (c.n + 2) c.q x ∧
      ∀ i (y : Hy (V 4)), Near (𝓝 x) y → Ev (c.g i y = Reduced.decode (c.q i y))) :
    c.Wades d z := by
  refine Sky.throughTo_iff.mpr ⟨s.lives, fun u hu => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, z.t + e = u := ⟨u - z.t, by ring⟩
  have he := Sky.LivesFor.elapsed_mem.mp hu
  rw [uIcc_of_le s.pos.le] at he
  obtain ⟨a, b⟩ := p _ ⟨e, he, rfl⟩
  exact ⟨(s.wet.on he).sky.finish, a, b⟩

end Tide

/-! ## Density transport -/

namespace Tide

local notation "X" => ℝ × Sky
local notation "Paint" => Triple (Sky → ℝ)
local notation "G" => Ten ℝ

variable (c : Tide)

/-- Hypotheses for passage. -/
structure Flood (d : ℝ) (z : Sky) (ρ : Paint) : Prop where
  pos : 0 < d
  wades : c.Wades d z
  narrow (i : Layer) : Narrow z (ρ i)
  smooth : Ev (ContDiff ℝ ∞ (ρ lo))
  halo : Halo c.σ c.δ c.n ρ z

def sends (d : ℝ) (ρ : Paint) : Triple (Ground G) :=
  fun i => Pigment.send (c.g i) (c.q i) d (ρ i)

/-- Absolute determinant of the sky block. -/
private def jac (L : (X) →L[ℝ] Sky) : ℝ :=
  |(L.comp (ContinuousLinearMap.inr ℝ ℝ Sky)).det|

private lemma jac_eq {g : Met} {u : X}
    (hd : DifferentiableAt ℝ (Function.uncurry (move g)) u) :
    jac (fderiv ℝ (Function.uncurry (move g)) u) =
      |(fderiv ℝ (move g u.1) u.2).det| := by
  have hh := (hasFDerivAt_const u.1 u.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id u.2)
  have e := (hd.hasFDerivAt.comp _ hh).fderiv
  exact congrArg (fun L : Sky →L[ℝ] Sky => |L.det|) e.symm

private lemma jac_cd {L} (h : jac L ≠ 0) :
    ∀ᶠ A in 𝓝 L, ContDiffAt ℝ ∞ jac A := by
  have cd : ContDiff ℝ ∞
      (fun L : (X) →L[ℝ] Sky => (L.comp (ContinuousLinearMap.inr ℝ ℝ Sky)).det) :=
    cd_det.comp (contDiff_id.clm_comp contDiff_const)
  exact (cd.continuous.continuousAt.eventually_ne (abs_ne_zero.mp h)).mono
    fun _ ha => cd.contDiffAt.abs ha

variable {c} {d e : ℝ} {z : Sky} {ρ : Paint}

private lemma Wades.stress (h : c.Wades d z) (e : ℝ) :
    Halo c.σ c.δ c.n (fun i => Function.uncurry (Pigment.stress (c.g i) (c.q i))) (e, z) := by
  have model : Halo c.σ c.δ c.n (fun i => fun p : X => stressModel (p.1, c.q i p.2.1, p.2.2))
      (e, z) := by
    intro p hp
    have ident := At.standard (σ := c.σ) (δ := c.δ) (k := c.n) hp
      (.of_forall fun _ => contDiffAt_id)
    have qh := ident.snd.fst.andThen c.tiny hp.snd.fst (h.start.halo.of_le (by simp))
    have sm := (cd_model (d := e) h.start.start.good h.base.ne).eventually (by simp)
    exact (ident.fst.prodMk (qh.prodMk ident.snd.snd)).post c.tiny
      (hp.fst.prodMk ((h.start.near_q hp.snd.fst lo).prodMk hp.snd.snd))
      (sm.mono fun _ H => H.of_le le_top)
  exact model.congr fun i _ hp =>
    (h.start.reads i _ hp.snd.fst).mono fun he => stress_eq he

private lemma Wades.slide (h : c.Wades d z) (hρ : Halo c.σ c.δ c.n ρ (move c.g₀ d z)) :
    Halo c.σ c.δ c.n (fun i => fun p : X => Pigment.slide (c.g i) (ρ i) (-p.1) p.2) (d, z) := by
  have main : Halo c.σ c.δ c.n (fun i => fun p =>
      jac (fderiv ℝ (c.drift i) p) * ρ i (c.drift i p)) (d, z) := by
    intro p hp
    have cd := h.base.cd
    have df := cd.differentiableAt (by simp)
    have cp := hp.map_nhds ((cd.fderiv_right le_rfl).continuousAt)
    have hj := (h.drift p hp).fderiv.post c.tiny cp (jac_cd (by
      rw [jac_eq df]
      exact abs_ne_zero.mpr h.base.runs.det_ne))
    exact hj.mul (((h.drift p hp).of_le (Nat.le_succ _)).andThen c.tiny (h.near hp lo) hρ)
  refine main.congr fun i p hp => ?_
  filter_upwards [h.runs hp i, ((h.drift p hp).jet i).cd] with _ hr hd
  rw [Pigment.slide, neg_neg, ite_eq_left hr, Tide.drift,
    jac_eq (hd.differentiableAt (by simp))]
  rfl

namespace Flood

variable (h : c.Flood d z ρ)
include h

local notation "D" => Icc 0 d
local notation "pl" i:arg => plume (c.g i) d (ρ i)
local notation "wash" => fun i => drop (c.g i) (c.q i) (ρ i)

private lemma drop_beside (he : e ∈ D) :
    Halo c.σ c.δ c.n wash (e, move c.g₀ e z) := by
  have hw := h.wades.on he
  have sl := hw.rev.slide (ρ := ρ) (by rw [hw.base.runs.back]; exact h.halo)
  intro p hp
  have ident := At.standard (σ := c.σ) (δ := c.δ) (k := c.n) hp
    (.of_forall fun _ => contDiffAt_id)
  have hs : At c.σ c.δ c.n (fun i => fun p : X => slide (c.g i) (ρ i) p.1 p.2) p := by
    simpa only [id_eq, neg_neg] using
      (ident.fst.neg.prodMk ident.snd).andThen c.tiny (hp.fst.neg.prodMk hp.snd) sl
  exact hs.smul (hw.rev.stress e p hp)

lemma spray (i : Layer) : Ev (Spray (c.order i) (c.g i) (c.q i) d (ρ i)) := by
  have wet := (h.narrow i).transfer
    (P := Wet (c.order i) (c.g i) (c.q i) d) (fun _ hw => h.wades.wet h.pos hw i)
  have cd := (h.narrow i).transfer (P := ContDiffAt ℝ (c.order i) (ρ i)) (fun y hy => ?_)
  · filter_upwards [wet, cd, (h.narrow i).compact] with _ hw hc hk
    exact ⟨h.pos, Fiber.cd_of_support (Subset.refl _) hc, hk, hw _⟩
  · cases i
    · exact h.smooth.mono ContDiff.contDiffAt
    · exact (h.halo y hy).smooth
    · simpa [order] using ((h.halo y hy).jet hi).cd

private lemma drop_at {p : Hy (ℝ × Sky)} (hp : Ev (p.1 ∈ D)) : At c.σ c.δ c.n wash p := by
  obtain ⟨e, he, hp₁⟩ := isCompact_Icc.exists_near hp
  by_cases hn : Near (𝓝 (move c.g₀ e z)) p.2
  · exact h.drop_beside he p (hp₁.prodMk hn)
  refine At.zero.congr fun i => ?_
  have hout : Ev (p.2 ∉ belt (c.g i) (ρ i) p.1) := by
    rw [ev_not]
    intro hbad
    obtain ⟨w, hw⟩ := ev_exists.mp hbad
    have nw := (h.narrow i).near (ev_and.mp hw).1
    exact hn (((h.wades.on he).near (hp₁.prodMk nw) i).congr (ev_and.mp hw).2)
  filter_upwards [h.spray i, hp, hout] with _ s hp hx
  exact s.outside hp hx

private lemma plume_near (i) {w : Hy Sky} (hw : Ev (w ∈ pl i)) :
    ∃ t ∈ D, Near (𝓝 (move c.g₀ t z)) w := by
  obtain ⟨p, hp⟩ := ev_exists.mp hw
  obtain ⟨⟨ht, hy⟩, he⟩ : (Ev (p.1 ∈ D) ∧ Ev (p.2 ∈ tsupport (ρ i))) ∧
      Ev (c.drift i p = w) :=
    (ev_and.mp hp).imp ev_and.mp id
  obtain ⟨t, ht, nt⟩ := isCompact_Icc.exists_near ht
  exact ⟨t, ht, ((h.wades.on ht).near (nt.prodMk ((h.narrow i).near hy)) i).congr he⟩

private lemma fst_near (i) {x : Hy (V 4)} (hx : Ev (x ∈ Prod.fst '' pl i)) :
    ∃ y ∈ track c.g₀ z d, Near (𝓝 y) x := by
  obtain ⟨w, hw⟩ := ev_exists.mp hx
  obtain ⟨t, ht, hn⟩ := h.plume_near i (ev_and.mp hw).1
  exact ⟨_, ⟨t, ht, rfl⟩, hn.fst.congr (ev_and.mp hw).2⟩

private lemma shape :
    ∃ S, IsCompact S ∧ ∀ i, Ev (Prod.snd '' pl i ⊆ S) := by
  have ct : ContinuousOn (fun t => (move c.g₀ t z).2) D :=
    fun t ht => (((h.wades.on ht).base.runs.cont.comp (f := fun t => (t, z))
      (continuousAt_id.prodMk continuousAt_const)).snd).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ct
  refine ⟨_, isCompact_closedBall (0 : V 3) (C + 1), fun i => ?_⟩
  simp only [image_subset_iff]
  change Ev (∀ w ∈ pl i, w.2 ∈ Metric.closedBall 0 (C + 1))
  refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
  obtain ⟨t, ht, hn⟩ := h.plume_near i hw
  exact hn.snd.mem (Metric.closedBall_mem_nhds_of_mem (by
    simpa using (hC t ht).trans_lt (lt_add_one C)))

private lemma smear_at {x : Hy (V 4)} {y} (hx : Near (𝓝 y) x) :
    At c.σ c.δ c.n (fun i => smear (c.g i) (c.q i) d (ρ i)) x := by
  obtain ⟨S, hS, hs⟩ := h.shape
  let f : Triple ((V 4 × ℝ) × V 3 → G) :=
    fun i => fun w => (wash) i (w.1.2, w.1.1, w.2)
  refine (At.integrate (f := fun i => fun w => ∫ p in S, f i (w, p))
    (μ := volume) (K := D) isCompact_Icc (fun t ht =>
      At.integrate hS (fun p hp => ?_))).congr (fun i =>
        (hs i).mono (fun h => Filter.Eventually.of_forall
          (congrFun (smear_eq (q := c.q i) h))))
  obtain ⟨_, _, nt⟩ := isCompact_Icc.exists_near ht
  obtain ⟨_, _, np⟩ := hS.exists_near hp
  exact (h.drop_at (p := (t, x, p)) ht).pre
    (x := ((x, t), p)) (g := fun w => (w.1.2, w.1.1, w.2))
    (JAt.of_near (.of_forall fun _ => by fun_prop) ((hx.prodMk nt).prodMk np))

lemma jets (x : Hy (V 4)) :
    At c.σ c.δ c.n (fun i => (c.sends d ρ i).uncurry) x := by
  obtain ⟨k, hk⟩ := ev_exists.mp (show Ev (∃ k, sp (PDE.latt4 k + x) ∈ Ha.cube) from
    .of_forall (fun [UIdx] => by
      obtain ⟨k, he⟩ := PDE.exists_reduce4 x
      exact ⟨k, by simpa [add_comm _ x, ← he, Ha.cube] using PDE.norm_reduce_le (sp x)⟩))
  let a : Hy (V 4) := PDE.latt4 k
  have ct : Ev (ContinuousAt (a + ·) x) :=
    .of_forall (fun [UIdx] => continuousAt_const.add continuousAt_id)
  have loc (i) : Ev ((c.sends d ρ i).uncurry =ᶠ[𝓝 x]
      fun u => smear (c.g i) (c.q i) d (ρ i) (a + u)) := by
    filter_upwards [hk, h.spray i, ct] with _ hk s ct
    refine (ct.eventually (s.central_ev hk)).mono fun u he => Eq.trans ?_ he
    rw [add_comm a, send_add]
    rfl
  by_cases hy : ∃ y, Near (𝓝 y) (a + x)
  · obtain ⟨y, hy⟩ := hy
    exact ((h.smear_at hy).pre (x := x) (g := (a + ·))
      (JAt.comp_add_left a (JAt.of_near (.of_forall fun _ => contDiffAt_id) hy))).congr loc
  · refine At.zero.congr fun i => ?_
    have off : Ev (a + x ∉ Prod.fst '' pl i) := ev_not.mpr fun hm =>
      (h.fst_near i hm).elim fun y H => hy ⟨y, H.2⟩
    filter_upwards [off, loc i, ct, h.spray i] with _ off loc ct s
    exact loc.trans (ct.eventually
      (notMem_tsupport_iff_eventuallyEq.mp (fun hm => off (s.support hm))))

lemma profile (i) : Ev (Ha.Profile (c.order i) (c.sends d ρ i)) :=
  (h.spray i).mono Spray.profile

private lemma plume_in (i) {U} (hu : IsOpen U) (hk : track c.g₀ z d ⊆ U) :
    Ev (Prod.fst '' pl i ⊆ U) := by
  change Ev (∀ y ∈ Prod.fst '' pl i, y ∈ U)
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨_, hx, hn⟩ := h.fst_near i hy
  exact hn.open hu (hk hx)

lemma support (i U) (hu : IsOpen U) (hk : track c.g₀ z d ⊆ U) :
    Ev (Ha.footprint (c.sends d ρ i) ⊆ U) :=
  ((h.spray i).and (h.plume_in i hu hk)).mono fun ⟨s, p⟩ => s.footprint.trans p

lemma duration (i) (P : ℝ) (hp : |z.t| ≤ P) :
    Ev (∀ t, P + d + 1 < |t| → c.sends d ρ i t = 0) := by
  have hs : track c.g₀ z d ⊆ {x | |x 0| < P + d + 1} := by
    rintro _ ⟨t, ht, rfl⟩
    change |(move c.g₀ t z).t| < P + d + 1
    rw [move, Sky.t_atTime]
    exact (abs_add_le _ _).trans_lt
      ((add_le_add hp (show |t| ≤ d from (abs_of_nonneg ht.1).symm ▸ ht.2)).trans_lt (lt_add_one _))
  filter_upwards [h.spray i, h.plume_in i
    (isOpen_lt (continuous_apply 0).abs continuous_const) hs] with _ s h t ht
  exact s.silent fun _ hx => ne_of_apply_ne _ ((lt_trans (h hx) ht).ne)

lemma base_fresh : Fresh c.σ (track c.g₀ z d) (c.sends d ρ lo) := by
  have hp := h.profile lo
  refine ⟨hp, ⟨hp.mono Ha.Profile.cd, fun x => (h.jets x).base⟩, h.support lo, ?_, ?_⟩
  · intro t ht
    filter_upwards [h.spray lo,
      h.plume_in lo (isOpen_lt continuous_const (continuous_apply 0)) ht] with _ s h u hu
    exact s.silent fun _ hx => ne_of_gt (hu.trans_lt (h hx))
  · intro t ht
    filter_upwards [h.spray lo,
      h.plume_in lo (isOpen_lt (continuous_apply 0) continuous_const) ht] with _ s h u hu
    exact s.silent fun _ hx => ne_of_lt (lt_of_lt_of_le (h hx) hu)

end Flood
end Tide

lemma Fresh.transfer {σ : Laser.Scale} {K : Set (V 4)} {F F' : Hy (Ground (Ten ℝ))}
    (h : Fresh σ K F) (he : Ev (F' = F)) : Fresh σ K F' := by
  have lift (P : Ground (Ten ℝ) → Prop) (hp : Ev (P F)) : Ev (P F') :=
    (he.and hp).mono fun ⟨e, p⟩ => e.symm ▸ p
  have hp := lift _ h.profile
  refine ⟨hp, ⟨hp.mono Ha.Profile.cd, fun x => (h.tame.jets x).congr
    (he.mono fun e => by rw [e])⟩, fun U hu hk => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact lift (fun f => Ha.footprint f ⊆ U) (h.support U hu hk)
  · exact lift (fun f => ∀ s ≤ t, f s = 0) (h.past t ht)
  · exact lift (fun f => ∀ s ≥ t, f s = 0) (h.future t ht)

lemma RawPacket.fresh {σ : Laser.Scale} {g q} {a : Node} {T c F}
    (h : Stroke g q (a.spot g 0) T) (p : RawPacket σ g q a T c F) :
    Fresh σ (track g (a.spot g 0) T) F := by
  obtain ⟨ρ, i, he⟩ := p
  let t : Tide := ⟨σ, 0, by ugrow [], 0, g, g, g, q, q, q⟩
  have st : t.q = fun _ [UIdx] => q := by funext l; cases l <;> rfl
  have sw : t.Wades T (a.spot g 0) := Tide.wades h (by
    intro x hx
    rw [st]
    have r := h.path hx
    refine ⟨fun _ hy => At.standard hy (r.mono fun _ h => h.2.2.2), ?_⟩
    intro l y hy
    cases l <;> exact hy (r.mono fun _ h => h.2.2.1))
  have hf : t.Flood T (a.spot g 0) (fun _ => ρ) :=
    ⟨h.pos, sw, fun _ => i.support, i.tame.cd, fun y _ => At.same
      ⟨i.tame.jets y, fun _ => i.tame.cd.mono ContDiff.contDiffAt⟩⟩
  exact hf.base_fresh.transfer he

theorem api : API where
  packet := Fiber.packet
  fresh := RawPacket.fresh

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Pigment.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment
