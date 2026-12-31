module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.PulseStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Linear solver interface for single pulses

Here are the contracts used in the inner-model construction and
nonlinear curved construction. In flat space we solve with forcing
of the basic radiating order and get an exact equation. In the
patch we take forcing that comes with vertex gain and solve up to a
smooth residual. There's a special gain in quiet angles, and in the
strong mode of the curved solve also an axial gain.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-- Field estimate at level B. `w` is width, `α` frame size,
`q` indicates quiet (regular estimates), `a` calls for axial gain. -/
structure Signal (β : Budget) (w α : Hy ℝ) (z : Hy X) (q a : Prop)
    (B : Hy ℝ) (f : Hy Fabric) : Prop where
  polar : Polar β w (B / α) f z
  quiet : q → Pulse.Reg β w (B / α) f z
  ax : a → Ax β w (B / α) f z

/-- TT projection in a cone. -/
def illuminated (h : Half) (f : Fabric) : Fabric :=
  fun z => tt (bearing h z) *ᵥ f z

/-- Forcing estimate at level B. -/
structure Drive (β : Budget) (w α : Hy ℝ) (z : Hy X) (q a : Prop)
    (B : Hy ℝ) (f : Hy Fabric) : Prop where
  thin : Thin β w (B / (R w z * d w z * α^3)) f z
  quiet : q → Pulse.Reg β w (B / (R w z ^ 2 * α^3)) f z
  axis : a → ∀ {h : Hy Half} {σ : Hy ℝ}, Ev (OnCone h w z) → Ev (Aperture h w z σ) →
    ThinAt β w σ (B * σ^2 / (R w z * d w z * α^3)) (illuminated h f) z

/-- Angular plan for one pulse. In strong, the beam component isn't used. -/
structure Plan where
  side : Half
  beam : Beam

def seatPlan (A : Lot) (t : Seat) : Plan :=
  ⟨(useKit A t).quiet t.2, (useKit A t).beam t.2⟩

def Plan.quiet (weak : Bool) (δ : ℝ) (p : Plan) (L : ℝ) (h : Half) : Set (V 3) :=
  let margin := (1 + L) * δ / 8
  if weak then (p.beam.sector margin)ᶜ
  else match p.side, h with
    | .past, .past => {n | rad (n - axis) ≤ 0.002 - margin}
    | .past, .future => (Beam.both.sector margin)ᶜ
    | .future, .past => ∅
    | .future, .future => (Beam.strong.sector margin)ᶜ

def Quiet [Bench] (w : Hy ℝ) (z : Hy X) (p : Hy Plan) (L : ℝ) : Prop :=
  Ev (∃ h, OnCone h w z ∧ bearing h z ∈ p.quiet weak δ L h)

def Steady {I : Type} [TopologicalSpace I] (K : Hy (Set I)) (p : Hy (I → Plan)) : Prop :=
  Ev (∀ t ∈ K, ∀ᶠ s in 𝓝[K] t, p s = p t)

/-- Quiet sets shrink a little during a solve. -/
structure Fades (L M : ℝ) : Prop where
  zero : 0 ≤ L
  lt : L < M
  one : M ≤ 1

/-! ## Solver contracts -/

section

variable [Zoom] [Bench]

abbrev FlatSignal (p : Hy Plan) (L : ℝ) (z : Hy X) :=
  Signal (Pulse.flat z) 1 1 z (Quiet 1 z p L)

abbrev FlatDrive (p : Hy Plan) (L : ℝ) (z : Hy X) :=
  Drive (Pulse.flat z) 1 1 z (Quiet 1 z p L)

variable [Depth]

abbrev SkySignal (A : Hy Lot) (t : Hy Seat) (L : ℝ) (z : Hy X) :=
  Signal subp r (tail r z) z (Quiet r z (seatPlan A t) L)

abbrev SkyDrive (A : Hy Lot) (t : Hy Seat) (L : ℝ) (z : Hy X) :=
  Drive subp r (tail r z) z (Quiet r z (seatPlan A t) L)

/-- Allowed remainder, curved solver. -/
def Scraps (c : Hy ℝ) (f : Hy Fabric) (z : Hy X) : Prop :=
  if weak then Thin subp r (c * ε z / tail r z ^ 3) f z
  else ∀ n : ℕ, Pulse.Reg subp r (c * r * R r z ^ n / tail r z ^ 3) f z

end

/-- Special flat source (weak arrangement only needs this case). -/
def QuadraticStart [Zoom] (p : Hy Plan) (c : Hy ℝ) (f : Hy Fabric) : Prop :=
  ∃ g : Hy Profile, Band g ∧ Ev (Profile.Support g p.beam.area ∧
    f = c • Quad 1 (Profile.wave g))

class SolverTheory : Prop where
  solve_flat [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
    {I : Type} [TopologicalSpace I] [FirstCountableTopology I]
    {K : Hy (Set I)} (hK : Ev (IsCompact K))
    {p : Hy (I → Plan)} (hp : Steady K p)
    {L M : ℝ} (hl : Fades L M) {c : Hy ℝ} (hc : Ev (0 < c))
    {f : Hy (I → Fabric)} (hf : Streams K f)
    (hs : ∀ t : Hy I, Ev (t ∈ K) → ∀ z : Hy X,
      FlatDrive (p t) L z False (c / R 1 z) (f t))
    (hq : weak = true → ∀ t : Hy I, Ev (t ∈ K) → QuadraticStart (p t) c (f t)) :
    ∃ u : Hy (I → Fabric), Streams K u ∧ ∀ t : Hy I, Ev (t ∈ K) →
      Ev (Lin 1 (u t) = f t) ∧
      ∀ z : Hy X, FlatSignal (p t) M z False (c / R 1 z) (u t)

  solve_curved [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
    (hK : Std 0 Depth.K) {A : Hy Lot} (ha : Sweep A)
    {L M : ℝ} (hl : Fades L M) {c : Hy ℝ} (hc : Ev (0 < c))
    {f : Hy (Seat → Fabric)} (hf : journey A f)
    (hs : ∀ t : Hy Seat, Ev (t ∈ seats A) → ∀ z : Hy X, Ev (z ∈ patchSet A t) →
      SkyDrive A t L z (weak = false) (c * recoil (R r z) * ε z) (f t)) :
    ∃ u : Hy (Seat → Fabric), journey A u ∧
      ∀ t : Hy Seat, Ev (t ∈ seats A) → ∀ z : Hy X, Ev (z ∈ patchSet A t) →
        SkySignal A t M z (weak = false) (c * recoil (R r z) * ε z) (u t) ∧
        Scraps c (f t - Lin (cloth A t) (u t)) z

/-! ## Elementary rules -/

variable {β β' : Budget} {w α : Hy ℝ} {z : Hy X}
  {q a q' a' : Prop} {B C : Hy ℝ} {f g : Hy Fabric}

namespace Signal

lemma thin (hf : Signal β w α z q a B f) : Thin β w (B / α) f z := hf.polar.thin

lemma cd (hf : Signal β w α z q a B f) (hw : Ev (0 < w)) (n : ℕ) :
    Ev (ContDiffAt ℝ n f z) :=
  hf.thin.cd hw n

lemma zero (hw : Ev (0 < w)) : Signal β w α z q a B 0 :=
  let h : Pulse.Reg β w (B / α) 0 z := (Seen.zero : Seen β _ _ (fun _ => (0 : H)))
  ⟨h.polar hw, fun _ => h, fun _ => h.ax hw⟩

lemma congr (hf : Signal β w α z q a B f) (he : Ev (g =ᶠ[𝓝 z] f)) :
    Signal β w α z q a B g :=
  ⟨hf.polar.congr he, fun h => (hf.quiet h).congr he, fun h => (hf.ax h).congr he⟩

lemma attenuate (hf : Signal β w α z q a B f) (hq : q' → q) (ha : a' → a) :
    Signal β w α z q' a' B f :=
  ⟨hf.polar, fun h => hf.quiet (hq h), fun h => hf.ax (ha h)⟩

lemma change (hf : Signal β w α z q a B f) {α' : Hy ℝ} (h : B / α ≲[β] C / α') :
    Signal β w α' z q a C f :=
  ⟨hf.polar.mono h, fun e => (hf.quiet e).mono h, fun e => (hf.ax e).mono h⟩

lemma mono (hf : Signal β w α z q a B f) (h : B ≲[β] C) :
    Signal β w α z q a C f :=
  hf.change (by ugrow [h])

lemma mono_budget (hf : Signal β w α z q a B f) (hb : β ≤ β') :
    Signal β' w α z q a B f :=
  ⟨hf.polar.mono_budget hb, fun e => (hf.quiet e).mono_budget hb, fun e => (hf.ax e).mono_budget hb⟩

lemma add (hf : Signal β w α z q a B f) (hg : Signal β w α z q a B g)
    (hw : Ev (0 < w)) : Signal β w α z q a B (f + g) :=
  ⟨hf.polar.add hg.polar hw, fun e => (hf.quiet e).add (hg.quiet e), fun e => (hf.ax e).add (hg.ax e) hw⟩

lemma sub (hf : Signal β w α z q a B f) (hg : Signal β w α z q a B g)
    (hw : Ev (0 < w)) : Signal β w α z q a B (f - g) :=
  ⟨hf.polar.sub hg.polar hw, fun e => (hf.quiet e).sub (hg.quiet e), fun e => (hf.ax e).sub (hg.ax e) hw⟩

lemma neg (hf : Signal β w α z q a B f) (hw : Ev (0 < w)) :
    Signal β w α z q a B (-f) :=
  ⟨hf.polar.neg hw, fun e => (hf.quiet e).neg, fun e => (hf.ax e).neg hw⟩

lemma smul (hf : Signal β w α z q a B f) {p : Hy (X → ℝ)} (hp : Pulse.Reg β w C p z)
    (hw : Ev (0 < w)) :
    Signal β w α z q a (C * B) (p • f) :=
  let h : C * (B / α) ≲[β] C * B / α := by ugrow []
  ⟨(hf.polar.smul hp hw).mono h,
    fun e => (hp.smul (hf.quiet e)).mono h,
    fun e => ((hf.ax e).smul hp hw).mono h⟩

lemma const_smul (hf : Signal β w α z q a B f) {c : Hy ℝ} (hc : c ≲[β] C)
    (hw : Ev (0 < w)) :
    Signal β w α z q a (C * B) (c • f) :=
  hf.smul (p := fun _ => c) (.const (by ugrow [hc])) hw

end Signal

lemma Reg.signal (hf : Pulse.Reg β w (B / α) f z) (hw : Ev (0 < w)) :
    Signal β w α z q a B f :=
  ⟨hf.polar hw, fun _ => hf, fun _ => hf.ax hw⟩

section

variable (h : Half)

lemma illuminated_add (f g : Fabric) :
    illuminated h (f + g) = illuminated h f + illuminated h g := by
  funext z; exact mulVec_add ..

lemma illuminated_sub (f g : Fabric) :
    illuminated h (f - g) = illuminated h f - illuminated h g := by
  funext z; exact mulVec_sub ..

lemma illuminated_neg (f : Fabric) :
    illuminated h (-f) = -illuminated h f := by
  funext z; exact mulVec_neg ..

lemma illuminated_smul (p : X → ℝ) (f : Fabric) :
    illuminated h (p • f) = p • illuminated h f := by
  funext z; exact mulVec_smul _ (p z) (f z)

lemma illuminated_zero :
    illuminated h 0 = 0 := by
  funext z; exact mulVec_zero ..

end

namespace Drive

lemma cd (hf : Drive β w α z q a B f) (hw : Ev (0 < w)) (n : ℕ) :
    Ev (ContDiffAt ℝ n f z) :=
  hf.thin.cd hw n

lemma zero : Drive β w α z q a B 0 :=
  ⟨.zero, fun _ => .zero, fun _ _ _ _ _ => by simp only [illuminated_zero]; exact .zero⟩

lemma congr (hf : Drive β w α z q a B f) (he : Ev (g =ᶠ[𝓝 z] f)) :
    Drive β w α z q a B g where
  thin := hf.thin.congr he
  quiet e := (hf.quiet e).congr he
  axis e _ _ hc hs := (hf.axis e hc hs).congr (he.mono fun he => he.mono fun y hy => by
    rw [illuminated,illuminated,hy])

lemma attenuate (hf : Drive β w α z q a B f) (hq : q' → q) (ha : a' → a) :
    Drive β w α z q' a' B f :=
  ⟨hf.thin, fun h => hf.quiet (hq h), fun h => hf.axis (ha h)⟩

lemma change (hf : Drive β w α z q a B f) {α' : Hy ℝ}
    (h : B / α^3 ≲[β] C / α'^3) :
    Drive β w α' z q a C f where
  thin := hf.thin.mono (by ugrow [h])
  quiet e := (hf.quiet e).mono (by ugrow [h])
  axis e _ _ hc hs := (hf.axis e hc hs).mono (by ugrow [h])

lemma mono (hf : Drive β w α z q a B f) (h : B ≲[β] C) :
    Drive β w α z q a C f :=
  hf.change (by ugrow [h])

lemma mono_budget (hf : Drive β w α z q a B f) (hb : β ≤ β') :
    Drive β' w α z q a B f where
  thin := hf.thin.mono_budget hb
  quiet e := (hf.quiet e).mono_budget hb
  axis e _ _ hc hs := (hf.axis e hc hs).mono_budget hb

lemma add (hf : Drive β w α z q a B f) (hg : Drive β w α z q a B g) :
    Drive β w α z q a B (f + g) where
  thin := hf.thin.add hg.thin
  quiet e := (hf.quiet e).add (hg.quiet e)
  axis e _ _ hc hs := by
    simp only [illuminated_add]
    exact (hf.axis e hc hs).add (hg.axis e hc hs)

lemma sub (hf : Drive β w α z q a B f) (hg : Drive β w α z q a B g) :
    Drive β w α z q a B (f - g) where
  thin := hf.thin.sub hg.thin
  quiet e := (hf.quiet e).sub (hg.quiet e)
  axis e _ _ hc hs := by
    simp only [illuminated_sub]
    exact (hf.axis e hc hs).sub (hg.axis e hc hs)

lemma neg (hf : Drive β w α z q a B f) : Drive β w α z q a B (-f) where
  thin := hf.thin.neg
  quiet e := (hf.quiet e).neg
  axis e _ _ hc hs := by
    simp only [illuminated_neg]
    exact (hf.axis e hc hs).neg

lemma smul (hf : Drive β w α z q a B f) {p : Hy (X → ℝ)} (hp : Pulse.Reg β w C p z)
    (hw : Ev (0 < w)) :
    Drive β w α z q a (C * B) (p • f) where
  thin := ((hp.thin hw).smul hf.thin).mono (by ugrow [])
  quiet e := (hp.smul (hf.quiet e)).mono (by ugrow [])
  axis e _ _ hc hs := by
    simp only [illuminated_smul]
    exact (((hp.thin hw).narrow hw (opens β hs).upper).smul (hf.axis e hc hs)).mono (by ugrow [])

lemma const_smul (hf : Drive β w α z q a B f) {c : Hy ℝ} (hc : c ≲[β] C) :
    Drive β w α z q a (C * B) (c • f) where
  thin := (hf.thin.const_smul hc).mono (by ugrow [])
  quiet e := ((hf.quiet e).const_smul hc).mono (by ugrow [])
  axis e h σ hg hs := by
    refine (((hf.axis e hg hs).const_smul hc).mono (by ugrow [])).congr ?_
    exact .of_forall (Filter.Eventually.of_forall fun y => congrFun (illuminated_smul h (fun _ => c) f) y)

end Drive

lemma ThinAt.illuminate {σ : Hy ℝ} {h : Hy Half} (hf : ThinAt β w σ B f z)
    (hw : Ev (0 < w)) (hs : σ ≲[β] 1) (hc : Ev (OnCone h w z)) :
    ThinAt β w σ B (illuminated h f) z := by
  unfold illuminated
  pjet [hf, ((reg_tt β hw hc).thin hw).narrow hw hs]

lemma Thin.illuminate {h : Hy Half} (hf : Thin β w B f z) (hw : Ev (0 < w))
    (hc : Ev (OnCone h w z)) :
    Thin β w B (illuminated h f) z :=
  ThinAt.illuminate hf hw (by ugrow []) hc

lemma Thin.drive (hf : Thin β w (B / (R w z ^ 2 * α^3)) f z)
    (hw : Ev (0 < w)) :
    Drive β w α z False a B f where
  thin := hf.mono (by ugrow [sizes hw z])
  quiet e := e.elim
  axis _ _ _ hc hs := by
    have s := opens β hs
    exact ((hf.illuminate hw hc).narrow hw s.upper).mono (by ugrow [sizes hw z,s.thick])

lemma Reg.drive (hf : Pulse.Reg β w (B / (R w z ^ 2 * α^3)) f z)
    (hw : Ev (0 < w)) :
    Drive β w α z q a B f :=
  let h := (hf.thin hw).drive (a := a) hw
  ⟨h.thin, fun _ => hf, h.axis⟩

variable {w' c : Hy ℝ}

lemma signal_blow (hc : Ev (0 < c)) (he : Ev (w' = c * w))
    (hf : Signal β w' α (c • z) q a B f) :
    Signal β w α z q a B (blow c f) where
  polar := (hf.polar.congr_point he (.of_forall rfl)).blow hc
  quiet e := ((hf.quiet e).congr_point he (.of_forall rfl)).blow hc
  ax e := ((hf.ax e).congr_point he (.of_forall rfl)).blow hc

lemma homogeneity (hc : Ev (0 < c)) (he : Ev (w' = c * w)) (z : Hy X) :
    Ev (R w' (c • z) = c * R w z ∧ d w' (c • z) = c * d w z) := by
  filter_upwards [hc,he] with i hc he
  rw [he,R_smul hc,d_smul hc]
  trivial

lemma drive_blow (hc : Ev (0 < c)) (he : Ev (w' = c * w))
    (hf : Drive β w' α (c • z) q a B f) :
    Drive β w α z q a (B/c^2) (blow c f) where
  thin := (Thin.blow (hf.thin.congr_point he (.of_forall rfl)) hc).mono
    (by ugrow [homogeneity hc he z])
  quiet e := (((hf.quiet e).congr_point he (.of_forall rfl)).blow hc).mono
    (by ugrow [homogeneity hc he z])
  axis e h σ hz hs := by
    have hz' : Ev (OnCone h w' (c • z)) := by
      filter_upwards [he,cone_smul hz hc] with i he h; rwa [he]
    have hs' : Ev (Aperture h w' (c • z) σ) := by
      filter_upwards [hc,he,hs] with i hc he hs; rwa [he,aperture_smul hc]
    refine ((((hf.axis e hz' hs').congr_point he (.of_forall rfl)).blow hc).mono
      (by ugrow [homogeneity hc he z])).congr ?_
    exact hc.mono fun hc => .of_forall fun y => by
      simp only [blow,illuminated,bearing_smul hc]

/-! ## Quiet angles -/

variable {L M : ℝ}

lemma Fades.split (h : Fades L M) : ∃ x, Fades L x ∧ Fades x M :=
  let ⟨x,l,r⟩ := exists_between h.lt
  ⟨x,⟨h.zero,l,r.le.trans h.one⟩, h.zero.trans l.le,r,h.one⟩

namespace Plan
open scoped SmoothBranching.RealArith

local notation "N" => V 3

variable {p : Plan} {h : Half} {x y : N}

lemma margin {weak : Bool} {δ : ℝ} (hx : x ∈ p.quiet weak δ M h)
    (hd : rad (y - x) ≤ (M-L) * δ / 8) : y ∈ p.quiet weak δ L h := by
  have f (g : Beam) (hx : x ∉ g.sector ((1+M)*δ/8)) : y ∉ g.sector ((1+L)*δ/8) := by
    intro hy
    apply hx
    refine Beam.sector_of_near hy ?_
    rw [rad_sub_comm]
    rarith [hd]
  cases weak
  · unfold quiet at *
    cases hs : p.side <;> rw [hs] at hx <;> cases h
    · change rad (x - axis) ≤ _ at hx
      change rad (y - axis) ≤ _
      rw [show y - axis = y-x + (x-axis) by abel]
      rarith [rad_add_le (y-x) (x-axis),hd,hx]
    · exact f _ hx
    · exact hx.elim
    · exact f _ hx
  · exact f _ hx

def origin (weak : Bool) (p : Plan) : Beam :=
  if weak then p.beam else Beam.strong

variable {δ : ℝ} (hd : 0 < δ) (hd' : δ < 0.00001)

include hd

lemma quiet_mono {weak : Bool} (hle : L ≤ M) :
    p.quiet weak δ M h ⊆ p.quiet weak δ L h :=
  fun _ hx => margin hx (by
    rw [sub_self,rad_zero]
    have := sub_nonneg.mpr hle
    positivity)

lemma opposite (p : Plan) :
    Disjoint (p.quiet false δ 0 .past) (p.quiet false δ 0 .future) := by
  unfold quiet
  cases p.side
  · refine disjoint_left.mpr fun v hp hf => hf ?_
    change min (_ : ℝ) _ < _
    refine min_lt_iff.mpr (.inl ?_)
    change rad (v - axis) ≤ _ at hp
    change rad (v - axis) < 0.004 + _
    linarith only [hp,hd]
  · exact empty_disjoint _

include hd'

omit hd in
private lemma far (hx : rad (x - axis) ≤ 0.01) :
    x ∉ Beam.strong.sector δ := by
  have h := rad_sub_le (x - -axis) (x - axis)
  rw [show (x - -axis) - (x-axis) = (2 : ℝ) • axis by module,rad_smul,
      rad_axis, abs_of_pos (by norm_num)] at h
  change ¬ min (rad (x - -axis)) (rad (x - -axis)) < 0.002 + δ
  rw [min_self]
  linarith only [hx,h,hd']

lemma side_quiet (p : Plan) (hx : rad (x - axis) ≤ 0.0015) :
    x ∈ p.quiet false δ 1 p.side := by
  unfold quiet
  cases p.side
  · change rad (x - axis) ≤ _
    linarith only [hx,hd']
  · exact fun h => far hd' (by linarith only [hx]) (Beam.sector_mono _ (by linarith only [hd]) h)

omit hd hd' in
lemma strong_sector (a : ℝ) : Beam.strong.sector a ⊆ Beam.both.sector a := by
  intro x hx
  change min (rad (x - -axis)) (rad (x - -axis)) < 0.002 + a at hx
  change min (rad (x - axis)) (rad (x - -axis)) < 0.004 + a
  rw [min_self] at hx
  exact min_lt_iff.mpr (.inr (hx.trans (by gcongr; norm_num)))

lemma miss {weak : Bool} (hx : x ∈ p.quiet weak δ 0 h) :
    x ∉ (origin weak p).sector (δ/8) := by
  unfold quiet at hx
  simp only [add_zero,one_mul] at hx
  cases weak
  · cases hs : p.side <;> rw [hs] at hx <;> cases h
    · change rad (x - axis) ≤ _ at hx
      exact fun g => far hd' (by linarith only [hd,hx]) (Beam.sector_mono _ (by rarith [hd]) g)
    · exact fun g => hx (strong_sector _ g)
    · exact hx.elim
    · exact hx
  · exact hx

omit hd' in
lemma fills {weak : Bool} (hx : x ∉ p.quiet weak δ 1 h) :
    x ∈ p.beam.wing weak ((1/2)*δ) h := by
  unfold quiet at hx
  have e : (1+1)*δ/8 ≤ (1/2)*δ := by rarith [hd]
  cases weak
  · cases h
    · trivial
    · apply Beam.sector_mono Beam.both e
      cases hs : p.side <;> rw [hs] at hx
      · exact not_not.mp hx
      · exact strong_sector _ (not_not.mp hx)
  · exact Beam.sector_mono p.beam e (not_not.mp hx)

end Plan

section

variable [Bench] {p : Hy Plan}

lemma quiet_scale (hc : Ev (0 < c)) (he : Ev (w' = c * w)) :
    Quiet w' (c • z) p L ↔ Quiet w z p L :=
  ev_iff.mp (by
    filter_upwards [hc,he] with i hc he
    simp only [he,onCone_smul hc,bearing_smul hc])

variable [Brief]

lemma Quiet.mono (hle : L ≤ M) : Quiet w z p M → Quiet w z p L :=
  fun hq => (hq.and δ_pos).mono fun ⟨⟨_,hz,hb⟩,hd⟩ => ⟨_,hz,Plan.quiet_mono hd hle hb⟩

lemma Signal.fade (hf : Signal β w α z (Quiet w z p L) a B f) (hle : L ≤ M) :
    Signal β w α z (Quiet w z p M) a B f :=
  hf.attenuate (Quiet.mono hle) id

lemma Drive.fade (hf : Drive β w α z (Quiet w z p L) a B f) (hle : L ≤ M) :
    Drive β w α z (Quiet w z p M) a B f :=
  hf.attenuate (Quiet.mono hle) id

end

lemma seatPlan_steady [Zoom] [Depth] [Bench] {A : Hy Lot} (ha : Sweep A) :
    Steady (seats A) (seatPlan A) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  exact (ha.seat_fixed ht).mono fun hu => hu.mono fun _ he => by
    simp only [seatPlan, he.1, he.2.1]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
