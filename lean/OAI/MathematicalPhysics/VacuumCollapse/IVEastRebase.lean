module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Retraction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Automatic gauge choice

Rebasing changes only the zeroth-order target of the harmonic gauge; it fixes
all settings controlling stabilization. The X sensor can read the metric to
modify the gauge; importantly this reading does **not** itself see the choice
of target. The C sensor can see the target but feeds back only into the
stress, not the gauge.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground (Ten ℝ)

namespace SmoothBranching.Ha.Setup
open Stabilization.Branching.Ha.Setup

open SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Branching.EAlg.Reduced

local notation "X" => Vec ℝ

/-- Add to the target. -/
def retarget (s : Setup) (c : Ground X) : Setup :=
  { s with localS := s.localS + fun t x => PDE.Ein.target (c t x) }

abbrev plain (s : Setup) (a : ℝ) : Scene := ⟨s,Paint.basic a,0⟩

/- The constraint offset has a costly reduction. Bundle its formula
   propositionally so defeq tests on the rebased setup (even on fields
   unchanged by the operation) never need to unfold the constraint. -/

opaque recenterSource :
    {f : Setup → ℝ → Ground G → Ground X // f = fun s a u => -(s.plain a).C u} :=
  ⟨_,rfl⟩

/-- Rebase the target to impose the gauge exactly. -/
def recenter (s : Setup) (a : ℝ) (u : Ground G) : Setup :=
  s.retarget (recenterSource.val s a u)

section
variable (s : Setup) (a : ℝ) (u : Ground G)

theorem recenter_def : s.recenter a u = s.retarget (-(s.plain a).C u) := by
  rw [recenter, recenterSource.property]

theorem recenter_localS : (s.recenter a u).localS =
    s.localS + fun t x => PDE.Ein.target (-(s.plain a).C u t x) := by
  rw [recenter_def]
  rfl

end

private theorem C_change {p q : Param} (j : Jet1 G) {b : X}
    (h : q.1.1 = p.1.1 + PDE.Ein.target b)
    (e : q.2.1.1 = p.2.1.1) : C (q,j) = C (p,j) + b := by
  have st : state (q,j) = state (p,j) := state_basic rfl e
  simp only [C, m0, m1_congr st, st, PDE.Ein.gauge, h]
  rw [gaugeBase_add_target, ← add_assoc]

private theorem settings (D : Doctrine) (s : Scene) (u : Ground G) (t : ℝ) (x : V 3) :
    (D.env s u t x).1.1 =
      s.setup.localS t x +
      PDE.Ein.target (push s.setup.span s.setup.nx s.setup.sendX
        (senses s.setup.span s.setup.recvX u) t x) :=
  D.env_S s u t x

private theorem dell (D : Doctrine) (s : Scene) (u : Ground G) (t : ℝ) (x : V 3) :
    (D.env s u t x).2.1.1 =
      s.paint.dell t x +
      poke s.setup.span s.paint.send (s.readScale u - s.paint.bias) t x :=
  D.env_dell s u t x

theorem C_plain_retarget (s : Setup) (a : ℝ) (c : Ground X) (u : Ground G) :
    ((s.retarget c).plain a).C u = (s.plain a).C u + c := by
  funext t x
  refine C_change _ ?_ ?_
  · rw [settings, settings]
    exact add_right_comm (s.localS t x) _ _
  · rw [dell, dell]
    rfl

theorem C_recenter (s : Setup) (a : ℝ) (u : Ground G) :
    ((s.recenter a u).plain a).C u = 0 := by
  rw [recenter_def, C_plain_retarget, add_neg_cancel]

theorem recenter_retarget (s : Setup) (a : ℝ) (c : Ground X) (u : Ground G) :
    (s.retarget c).recenter a u = s.recenter a u := by
  rw [recenter_def, recenter_def, C_plain_retarget]
  unfold retarget
  congr 1
  funext t x
  let b := (s.plain a).C u t x
  change s.localS t x + Scene.targetL (c t x) + Scene.targetL (-(b + c t x)) =
    s.localS t x + Scene.targetL (-b)
  rw [add_assoc, ← map_add, neg_add_rev, add_neg_cancel_left]

/-! Expansion aliases. -/

abbrev rebase (s : Setup) (u : Ground G) : Setup := s.recenter 1 u

variable (s : Setup) (u : Ground G)

theorem C_rebase :
    ((s.rebase u).expand 0).C u = 0 :=
  s.C_recenter 1 u

theorem rebase_def : s.rebase u = s.retarget (-(s.expand 0).C u) :=
  s.recenter_def 1 u

theorem rebase_localS : (s.rebase u).localS =
    s.localS + fun t x => PDE.Ein.target (-(s.expand 0).C u t x) :=
  s.recenter_localS 1 u

theorem rebase_rebase (v : Ground G) :
    (s.rebase u).rebase v = s.rebase v :=
  s.recenter_retarget 1 _ v

end SmoothBranching.Ha.Setup

/-! Periodicity and profile regularity when rebasing. -/

namespace SmoothBranching.Ha

variable {u : U} {γ : ℕ}

theorem Ready.Cfull [ClipAPI] (h : Ready γ univ u) (s : Scene) :
    (clip γ).Cfull s u = s.C u := by
  have m := ClipAPI.match_ready h (s := s) (fun _ _ => trivial)
  funext _ _
  exact m.C (h _ _ trivial)

namespace Setup
open Stabilization.Branching.Ha.Setup

variable {s : Setup} {c : Ground (Vec ℝ)} {P : ℝ} {k : ℕ∞}

theorem Periodic.retarget (hs : s.Periodic P) (hp : Function.Periodic c P) :
    (s.retarget c).Periodic P := by
  refine { hs with localS := hs.localS.add ?_ }
  intro t
  simp only [hp t]

theorem RightE.retarget (hs : s.RightE k P) (hc : Profile k c)
    (hp : Function.Periodic c P) : (s.retarget c).RightE k P where
  smooth := { hs.smooth with localS := hs.smooth.localS.add (hc.clm Scene.targetL) }
  periodic := hs.periodic.retarget hp
  timed := by obtain ⟨p,hp,h⟩ := hs.timed; exact ⟨p,hp,{h with}⟩
  supp := hs.supp

theorem RightI.retarget (hs : s.RightI k P) (hc : Profile k c)
    (hp : Function.Periodic c P) : (s.retarget c).RightI k P where
  smooth := { hs.smooth with localS := hs.smooth.localS.add (hc.clm Scene.targetL) }
  periodic := hs.periodic.retarget hp
  timed := by obtain ⟨p,hp,h⟩ := hs.timed; exact ⟨p,hp,{h with}⟩
  no_alloc := hs.no_alloc
  supp := hs.supp

theorem Periodic.plain (hs : s.Periodic P) (a : ℝ) : (s.plain a).Periodic P :=
  ⟨hs, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, valid_zero⟩

private theorem Periodic.negC (hs : s.Periodic P) (hp : Function.Periodic u P) (a : ℝ) :
    Function.Periodic (-(s.plain a).C u) P :=
  fun t => congrArg Neg.neg ((hs.plain a).Cfull orthodox hp t)

private theorem negC [ClipAPI] {sc : Scene} (hs : Shape (k+1) sc)
    (hr : Ready γ univ u) (hu : Profile (k+1) u) :
    Profile k (-(sc.C u)) := by
  rw [← hr.Cfull]
  exact (((hs.env (clip γ) u).prodMk hu.j1).comp
    ((ClipAPI.C_cd γ).of_le (by simp))).neg

theorem RightI.recenter [ClipAPI] (hs : s.RightI (k+1) P) (hr : Ready γ univ u)
    (hu : Profile (k+1) u) (hp : Function.Periodic u P) :
    (s.recenter (-1) u).RightI k P := by
  rw [recenter_def]
  exact (hs.of_le le_self_add).retarget (negC hs.shape hr hu) (hs.periodic.negC hp _)

theorem RightE.rebase [ClipAPI] (hs : s.RightE (k+1) P) (hr : Ready γ univ u)
    (hu : Profile (k+1) u) (hp : Function.Periodic u P) :
    (s.rebase u).RightE k P := by
  rw [rebase_def]
  exact (hs.of_le le_self_add).retarget (negC (hs.shape 0) hr hu) (hs.periodic.negC hp _)

end Setup

end SmoothBranching.Ha

/-!
## A saturating encoder

We extend matrix fields from a chamber without asking for hyperbolicity outside.
After extending, a fixed smooth pointwise capture encodes the data and ensures
hyperbolicity (in fact margin to one clip) globally.
-/

namespace Stabilization.East

open Stabilization.Branching.EAlg.Reduced

local notation "M" => Mat 4 4

structure Capture where
  γ : ℕ
  snap : M → G

namespace Capture

variable (c : Capture)

structure Valid : Prop where
  cd : ContDiff ℝ ∞ c.snap
  safe : ∀ g, Safe c.γ (c.snap g)

/-- Open set where no saturation occurs. -/
def Sharp (g : M) : Prop :=
  (g.IsSymm → Sliced g) ∧ c.snap =ᶠ[𝓝 g] encode

theorem isOpen_sharp : IsOpen {g | c.Sharp g} := by
  have op : IsOpen {g : M | g.IsSymm → Sliced g} := isOpen_sliced
  refine isOpen_iff_mem_nhds.mpr fun g hg =>
    (Filter.Eventually.and (op.eventually_mem hg.1) hg.2.eventually_nhds).mono fun _ h => ⟨h.1,h.2⟩

variable {c} {g : M}

theorem Sharp.eq (h : c.Sharp g) : c.snap g = encode g :=
  h.2.self_of_nhds

theorem Sharp.decode (h : c.Sharp g) (hs : g.IsSymm) : decode (c.snap g) = g := by
  rw [h.eq]
  exact decode_encode_sliced (h.1 hs)

theorem exists_sharp [ClipAPI] {K : Set M} (hc : IsCompact K)
    (hs : ∀ g ∈ K, Sliced g) :
    ∀ᶠ γ in atTop, ∃ c : Capture, c.γ = γ ∧ c.Valid ∧ ∀ g ∈ K, c.Sharp g := by
  let O : Set M := {g | ContDiffAt ℝ ⊤ encode g}
  have ho : IsOpen O := isOpen_iff_mem_nhds.mpr fun _ h =>
    ContDiffAt.eventually h (by simp)
  have sub : K ⊆ O := fun _ hg => encode_cd (n := ⊤) contDiffAt_id (hs _ hg)
  obtain ⟨χ,cd,_,one,zero⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    hc.isClosed ho.isClosed_compl (disjoint_compl_right.mono_left sub)
  let f : M → G := fun g => χ g • encode g
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun g => by
    by_cases hg : g ∈ O
    · exact cd.contDiffAt.smul ((show ContDiffAt ℝ ⊤ encode g from hg).of_le le_top)
    · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
      filter_upwards [zero.filter_mono (nhds_le_nhdsSet (show g ∈ Oᶜ from hg))] with _ h
      simp [f, h]
  have fe (g : M) (hg : g ∈ K) : f =ᶠ[𝓝 g] encode := by
    filter_upwards [one.filter_mono (nhds_le_nhdsSet hg)] with _ h
    simp [f, h]
  have good : ∀ q ∈ f '' K, Reduced.Good q := by
    rintro _ ⟨g,hg,rfl⟩
    rw [(fe g hg).self_of_nhds]
    exact good_encode (hs g hg)
  obtain ⟨r,rd,re,rc,rg⟩ := clip_compact (hc.image hf.continuous) good
  refine (ClipAPI.eventually_safe rc (by rintro _ ⟨q,rfl⟩; exact rg q)).mono fun γ h =>
    ⟨⟨γ,r ∘ f⟩,rfl,⟨rd.comp hf,fun _ => h _ (mem_range_self _)⟩,fun g hg =>
      ⟨fun _ => hs g hg,?_⟩⟩
  exact ((re _ ⟨g,hg,rfl⟩).comp_tendsto hf.continuous.continuousAt).trans (fe g hg)

end Capture

/-- One capture for a compact parameter family of periodic fields. -/
theorem Capture.uniform [ClipAPI] {X : Type} [TopologicalSpace X] {K : Set X}
    (hx : IsCompact K) {P : ℝ} (hp : 0 < P) (g : ℝ → X → Mat 4 4)
    (hc : ContinuousOn (Function.uncurry g) (univ ×ˢ K))
    (per : Function.Periodic g P) (hs : ∀ t x, x ∈ K → Sliced (g t x)) :
    ∀ᶠ γ in atTop, ∃ c : Capture, c.γ = γ ∧ c.Valid ∧
      ∀ t x, x ∈ K → c.Sharp (g t x) := by
  have hm : IsCompact (Function.uncurry g '' (Icc 0 P ×ˢ K)) :=
    (isCompact_Icc.prod hx).image_of_continuousOn
      (hc.mono (prod_mono (subset_univ _) Subset.rfl))
  filter_upwards [exists_sharp hm (by rintro _ ⟨_,hy,rfl⟩; exact hs _ _ hy.2)] with γ h
  obtain ⟨c,e,v,h⟩ := h
  refine ⟨c,e,v,fun t x hx => h _ ?_⟩
  obtain ⟨n,hn⟩ := (existsUnique_add_zsmul_mem_Ico hp t 0).exists
  rw [zero_add] at hn
  exact ⟨(t+n•P,x), ⟨Ico_subset_Icc_self hn,hx⟩, congrFun (per.zsmul n t) x⟩

end Stabilization.East

end
end

end OAI.MathematicalPhysics.VacuumCollapse
