module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Capsule
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Clip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.JP
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

open scoped Names

open_stabilization_methods

/-!
# Principal playback comparisons and primer

Interface results about the frame-aligned playback used at a wedge. The
primer is an auxiliary cutoff extension of the fields from the lower
side to globally smooth fields. It reproduces the lens data at the seam,
so it may also be used in place of the actual rough fields as input to
playback; after subtracting primer and playback the fields are pure to high
order. The playback itself is compared to an explicit principal transport
(basis matrix applied to a self-similar tape derivative).

Results divided in two settings:

* At a station: `PrimerAPI`, `ProbeAPI`. Probe estimates on arbitrary
  tapes, including linearization.
* In a parametric family: `Capsule.HeadAPI`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Wedge
open Branching.Stab SmoothBranching.Stab Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Set
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

variable {θ : Turf}

local notation "Field" => Ground (Ten ℝ)

/-! ## Primer: a choice of smooth stems -/

namespace Mold
open SmoothBranching.Wedge.Mold

variable (M : Mold) (τ : Take θ)

def primerRegion : Set (V 4) :=
  M.dip τ.view 2 2 (M.lo + 1) .tip M.d₀

def primerIndex : ℕ :=
  sInf {n : ℕ | Roomy (n + 1 : ℝ)⁻¹ (M.primerRegion τ) ∧
    ∀ x ∈ M.primerRegion τ, Ha.Safe n (τ.u.uncurry x)}

def primerDress : Field →ₗ[ℝ] Field where
  toFun f := Ground.curry (dress (M.primerIndex τ + 1 : ℝ)⁻¹ τ.P (M.primerRegion τ) f.uncurry)
  map_add' f g := by
    rw [show (f + g).uncurry = f.uncurry + g.uncurry from rfl, map_add]; rfl
  map_smul' c f := by
    rw [show (c • f).uncurry = c • f.uncurry from rfl, map_smul]; rfl

def primer : Cusp.Input θ :=
  (τ.tip.r, τ.tip.s,
    fun t x => Ha.clipValue (M.primerIndex τ) (M.primerDress τ τ.u t x),
    τ.tip.q)

def primerSong : Song θ →ₗ[ℝ] Cusp.Input θ where
  toFun w := (w.rates, 0, M.primerDress τ w.u, w.slots)
  map_add' w z := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact (add_zero _).symm
    · exact map_add _ _ _
  map_smul' c w := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact (smul_zero c).symm
    · exact map_smul _ _ _

end Mold

structure PrimerMatch (B : Budget) (τ : Hy (Take θ)) (M : Mold)
    (A : Hy (ℝ → ℝ)) (u cusp stem : Hy Field) : Prop where
  smooth : WSmooth B univ A stem.uncurry
  lower : Ev (EqOn (stem.uncurry ∘ Frame.chart τ.frame) (u.uncurry ∘ Frame.chart τ.frame)
    (M.core τ.view 2).lower)
  tail : WPure B (M.core τ.view 2) A (θ.prominence + 1000)
    ((u - cusp - stem).uncurry ∘ Frame.chart τ.frame)

structure PrimerStats [Cusp.Engine] (τ : Take θ) (M : Mold) : Prop where
  well : (M.primer τ).Well τ.cut univ
  motion : (M.primer τ).Motion univ
  periodic : (M.primer τ).Periodic τ.P
  lens : (M.primer τ).lens (Cusp.focus θ) = τ.tip.lens (Cusp.focus θ)
  play : (M.primer τ).play τ.cut τ.P = τ.tip.play τ.cut τ.P
  per : (M.primer τ).u.Per univ
  per_song (w) : (M.primerSong τ w).u.Per univ
  echo (f t) : M.primerDress τ f (t + τ.P) = M.primerDress τ (fun z => f (z + τ.P)) t

structure PrimerSongStats [Cusp.Engine] (τ : Take θ) (M : Mold) (w : Song θ) : Prop where
  motion : (M.primer τ).DMotion (M.primerSong τ w) univ
  lens : (M.primer τ).dlens (M.primerSong τ w) (Cusp.focus θ) =
    τ.tip.dlens (songTip w) (Cusp.focus θ)
  dplay : (M.primer τ).dplay (M.primerSong τ w) τ.cut τ.P =
    τ.tip.dplay (songTip w) τ.cut τ.P

structure Primed [Cusp.Engine] [Tracks] (τ : Hy (Take θ)) (M : Mold) : Prop where
  stats : Ev (PrimerStats τ M)
  safe : ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ u ∈ K, Reduced.Good u) ∧
    Ev (∀ t x, (M.primer τ).u t x ∈ K)
  base : PrimerMatch .base τ M 1 τ.u τ.cusp (M.primer τ).u
  song {B : Budget} {A : Hy (ℝ → ℝ)} {w : Hy (Song θ)} (hw : WInput B τ M.lo w A) :
    Ev (PrimerSongStats τ M w) ∧
    PrimerMatch B τ M A w.u (songCusp τ w) (M.primerSong τ w).u

class PrimerAPI [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  primed {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold} (h : Vocal s τ M) : Primed τ M

namespace Vocal

export PrimerAPI (primed)
end Vocal

lemma PrimerMatch.contDiff {B : Budget} {τ : Hy (Take θ)} {M : Mold}
    {A : Hy (ℝ → ℝ)} {u cusp : Hy Field} {stem : Field}
    (h : PrimerMatch B τ M A u cusp stem) : ContDiff ℝ ∞ stem.uncurry :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_infty.mpr fun k =>
    ev_const.mp (h.smooth x (.of_forall (mem_univ _)) k).cd

lemma PrimerStats.echo_song [Cusp.Engine] {τ : Take θ} {M : Mold}
    (h : PrimerStats τ M) (w : Song θ) (t) :
    (M.primerSong τ w).u (t + τ.P) =
      (M.primerSong τ (Song.shift τ.P 1 w)).u t := by
  rw [show (M.primerSong τ w).u = M.primerDress τ w.u from rfl, h.echo]
  have e : (Song.shift τ.P 1 w).u = fun z => w.u (z + τ.P) := by ext; simp
  rw [← e]; rfl

/-! ## Comparing playback to a free JP -/

namespace Capsule

section
variable (c : Capsule) (g v : Packet θ)

/-- Leading term. -/
def head : V 4 → Ten ℝ :=
  JP c.S.r c.P g.i.J (fun k => Weyl.Dv θ.L (g.tape k))

/-- Variation of leading term at fixed rates. -/
def dhead : V 4 → Ten ℝ :=
  JP c.S.r c.P (g.i.dJ v.i) (fun k => Weyl.Dv θ.L (g.tape k)) +
  JP c.S.r c.P g.i.J (fun k => Weyl.Dv θ.L (v.tape k))

end

variable [Cusp.Engine]

/-- Comparison with principal transport, in capsule coordinates. -/
class HeadAPI : Prop where
  head {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {θ : Turf} {c : Capsule} {B : Budget} {U : Hy (Set X)} {g : Hy (X → Packet θ)}
      (hg : c.Ready B U g)
      {p : Hy X} (hp : Ev (p ∈ U)) :
      (∀ t : Hy ℝ, ‖(g p).i.J t‖ ≲[B] 1) ∧
      ∀ x : Hy (V 4), Ev (x ∈ c.S.band) →
        ‖c.cusp (g p) ((g p).chart x) - c.head (g p) x‖ ≲[B]
          c.S.ρ (sp x) ^ (c.lead + 0.17 * θ.α)
  dhead {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {θ : Turf} {c : Capsule} {B : Budget} {U : Hy (Set X)} {A : Hy (ℝ → ℝ)}
      {g v : Hy (X → Packet θ)}
      (hg : c.Ready B U g)
      (hv : c.Variation B U A g v)
      {p : Hy X} (hp : Ev (p ∈ U)) :
      (∀ t : Hy ℝ, ‖(g p).i.dJ (v p).i t‖ ≲[B] A t) ∧
      ∀ x : Hy (V 4), Ev (x ∈ c.S.band) →
        ‖c.followCusp (g p) (v p) x - c.dhead (g p) (v p) x‖ ≲[B]
          A (x 0) * c.S.ρ (sp x) ^ (c.lead + 0.17 * θ.α)

namespace Ready

export HeadAPI (head dhead)
end Ready

end Capsule

/-! ## Probe tapes at stations -/

namespace Probe

local notation "Wave" => V 4 → Ten ℝ

section
variable (τ : Take θ) (w : Song θ) (p dp : ℤ → Page)

def head : Wave :=
  JP τ.rates τ.P τ.tip.J (fun k => Weyl.Dv θ.L (p k))

def dhead : Wave :=
  JP τ.rates τ.P (τ.tip.dJ (songTip w)) (fun k => Weyl.Dv θ.L (p k)) +
  JP τ.rates τ.P τ.tip.J (fun k => Weyl.Dv θ.L (dp k))

def reached (x : V 4) : Prop :=
  ∃ j, τ.rates.dil (j * τ.P - x 0) * τ.view.coord x ∈ tsupport (p j)

variable [Cusp.Engine]

abbrev play : Wave := (τ.tip.play τ.cut τ.P p).uncurry
abbrev dplay : Wave := (τ.tip.dplay (songTip w) τ.cut τ.P p dp).uncurry

abbrev aligned : Wave := play τ p ∘ Frame.chart τ.frame

def follow : Wave :=
  fun x => dplay τ w p dp (Frame.chart τ.frame x) +
    fderiv ℝ (play τ p) (Frame.chart τ.frame x)
      (tx 0 (((songTip w).frame (x 0)).X (sp x)))

end

variable [Cusp.Engine]

structure Estimates (B : Budget) (τ : Hy (Take θ)) (M : Mold) (p : Hy (ℤ → Page)) : Prop where
  reached : Ev (∀ x, ‖sp x‖ ≤ 0.51 → play τ p x ≠ 0 → reached τ p x)
  away (x : Hy (V 4)) : Ev (‖sp x‖ ≤ 0.51) → 1 ≲[B] ‖τ.view.coord x‖ →
    AllJetAt B 1 (play τ p) x
  pure : WPure B (M.core τ.view 2) 1 τ.rates.m (aligned τ p)
  head : WPure B (M.core τ.view 2) 1 (τ.rates.m + 0.30 * θ.α)
    (aligned τ p - head τ p)
  wave : WPure B (M.core τ.view 2) 1 θ.prominence
    (applyLC τ.tip.alc (aligned τ p))

structure DEstimates (B : Budget) (τ : Hy (Take θ)) (M : Mold)
    (A : Hy (ℝ → ℝ)) (ν : Hy ℝ) (w : Hy (Song θ)) (p dp : Hy (ℤ → Page)) : Prop where
  reached : Ev (∀ x, ‖sp x‖ ≤ 0.51 → dplay τ w p dp x ≠ 0 →
    reached τ p x ∨ reached τ dp x)
  away (x : Hy (V 4)) : Ev (‖sp x‖ ≤ 0.51) → 1 ≲[B] ‖τ.view.coord x‖ →
    AllJetAt B (A (x 0)) (dplay τ w p dp) x
  pure : WPure B (M.core τ.view 2) A (τ.rates.m - max 0 ν) (follow τ w p dp)
  head : WPure B (M.core τ.view 2) A (τ.rates.m + 0.29 * θ.α - ν)
    (follow τ w p dp - dhead τ w p dp)
  wave : WPure B (M.core τ.view 2) A θ.prominence
    (applyLC τ.tip.alc (follow τ w p dp) +
      applyLC (τ.tip.dalc (songTip w)) (aligned τ p))

end Probe

class ProbeAPI [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  probe {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M)
      {B : Budget} {p : Hy (ℤ → Page)}
      (hp : Taped B τ.rates M.lo 1 p) :
      Probe.Estimates B τ M p
  probe_song {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M)
      {B : Budget} {p dp : Hy (ℤ → Page)} {w : Hy (Song θ)} {ν : Hy ℝ} {A : Hy (ℝ → ℝ)}
      (hp : Taped B τ.rates M.lo 1 p)
      (hdp : Taped B τ.rates M.lo (fun j _ => A (j * τ.P)) dp)
      (hw : WInput B τ M.lo w A)
      (hr : Ev (w.rates = 0))
      (hn : Ev (ν ∈ Icc (-(0.01 * θ.α)) θ.B))
      (ha : Ev (∀ t, A t = Real.exp (ν * τ.rates.κ * t))) :
      Probe.DEstimates B τ M A ν w p dp

namespace Vocal

export ProbeAPI (probe probe_song)
end Vocal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
