module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.PolarReefInlet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar

/-!
# Polar transport engine: single patch

The common transport solvers for the two through-focus constructions.
Each works on either side of a polar patch (incoming or outgoing).
Data recorded on the dome, or prescribed on the incoming seam.

* `Cove.stream` is the ordinary transport operator from a dome screen.
* `Pier.Signal`, `Pier.Broadcast` etc. are the quality classes on an
  open patch, quantified via NSA.
* `Passages` includes driven phases; `Transit` driven waves,
  homogeneous waves, and propagation of the TT pairing and intensity
  from the dome via the (ordinary) flux.
* Our solvers need to be applicable not just to one pier at a time
  but jointly across slots, consistently. To this end all the solution
  operators are deterministic and *ordinary*.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

open SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg GlobalK SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Stab.Port

namespace Stream

abbrev MatAmp := Matrix SymIx SymIx ℝ

def spoke (s : Half) (u : SkyPt) (r : ℝ) : Pnt := (u.1, s.sign * r, u.2)

def Past (P : ℝ → Prop) : Prop := ∀ t u, t ≤ u → P u → P t

def darkWave (d : ℝ) (P : ℝ → Prop) (w : WaveFn) : Prop :=
  ∀ z, punct d z → P (z 0) → ∀ θ, w (z, θ) = 0

def darkPhase (d : ℝ) (P : ℝ → Prop) (ψ : PhaseFn) : Prop :=
  ∀ z, punct d z → P (z 0) → ψ z = 0

end Stream

open Polar.Stream

namespace Reef
open scoped SmoothBranching.Ultra.JGrow

/-! ## Stream operator -/

namespace Cove

variable (c : Cove) (s : Half)

def path (u : SkyPt) (r : ℝ) : Pnt :=
  c.cone.route (spoke s u r)

/-- Eulerian position derivative along the route is lag times the transport
vector. Here `p` is the signed polar point. -/
def lag (p : Pnt) : ℝ :=
  s.sign * c.cone.factor p / (2 * c.psScale (c.image p))

/-- Smooth rate matrix for **rescaled** transport (`r*wave`). -/
def regularRate (p : Pnt) : MatAmp :=
  (s.sign * c.cone.boxRem p / 2) • (1 : MatAmp) +
    lag c s p •
      (c.lc (c.image p)).phasePot (c.cone.k p, 0)

/-- Fundamental matrix. -/
def liftMatrix (u : SkyPt) (r : ℝ) : MatAmp :=
  (ode univ (fun q => regularRate c s (path c s u q.1) * q.2)).flow 0 1 r

/-- Wave transport from a screen. -/
def stream : Screen →ₗ[ℝ] WaveFn where
  toFun b z := (rz z.1)⁻¹ • (liftMatrix c s (origin c s z.1) (rz z.1) *ᵥ
    b (origin c s z.1, z.2))
  map_add' _ _ := by
    funext z
    rw [Pi.add_apply, Pi.add_apply, Matrix.mulVec_add, smul_add]
  map_smul' c _ := by
    funext z
    rw [Pi.smul_apply, Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul, smul_comm _ c]

section

variable {c s} {d : ℝ}
  {z : V 4} {θ : ℝ} {b : Screen}

theorem stream_apply :
    stream c s b (z, θ) =
      (rz z)⁻¹ • (liftMatrix c s (origin c s z) (rz z) *ᵥ b (origin c s z, θ)) :=
  rfl

theorem stream_zero (g : c.Core) (hd : c.Range d)
    (h : ∀ u, Dome d u → ∀ θ, b (u, θ) = 0) (hz : Polar.diamond d z) :
    stream c s b (z, θ) = 0 := by
  rw [stream_apply]
  rcases (show 0 ≤ rz z from rad_nonneg _).eq_or_lt with he|hr
  · rw [← he, inv_zero, zero_smul]
  · rw [h _ (g.origin_dome hd.top.le ⟨hz, hr⟩), Matrix.mulVec_zero, smul_zero]

end

attribute [irreducible] stream

def domeCov (u : SkyPt) : V 4 :=
  (jacmat c.chart (tx u.1 0))⁻¹ᵀ *ᵥ tx 1 (-u.2)

theorem stream_music {c : Cove} {s : Half} {b : Screen} {z : V 4} {m n : ℕ}
    (h : Musical m n (fun θ => b (c.origin s z, θ))) :
    Musical m n (fun θ => c.stream s b (z, θ)) := by
  simp only [stream_apply]
  let L : Ten ℝ →L[ℝ] Ten ℝ :=
    (c.liftMatrix s (c.origin s z) (rz z)).mulVecLin.toContinuousLinearMap
  exact (h.clm L).const_smul (rz z)⁻¹

end Cove

/-! ## Screens, waves and wave sources -/

namespace Pier

variable (p : Pier)

structure ScreenOK (β : Budget) (d : ℝ) (n : ℕ) (b : Hy Screen) : Prop where
  musical : ∃ m : ℕ, Ev (∀ u, Dome d u → Musical m n (fun θ => b (u, θ)))
  tame (θ : ℝ) : DomeTame β d (fun u => b (u, θ))
  support (u : Hy SkyPt) : Ev (Dome d u) → ¬p.Spotted u → Ev (∀ θ, b (u, θ) = 0)

structure Signal (s : Half)
    (β : Budget) (d : ℝ) (n : ℕ) (f : Hy WaveFn) : Prop where
  musical : ∃ m : ℕ, Ev (∀ z, punct d z → Musical m n (fun θ => f (z, θ)))
  axis (θ : ℝ) : Axis β d (fun z => rz z ^ 2 • f (z, θ))
  support (z : Hy (V 4)) : Ev (punct d z) → ¬p.Active s z → Ev (∀ θ, f (z, θ) = 0)

structure Broadcast (s : Half)
    (β : Budget) (d : ℝ) (n : ℕ) (w : Hy WaveFn) : Prop where
  musical : ∃ m : ℕ, Ev (∀ z, punct d z → Musical m n (fun θ => w (z, θ)))
  axis (θ : Hy ℝ) : Axis β d (fun z => rz z • w (z, θ))
  support (z : Hy (V 4)) : Ev (punct d z) → ¬p.Active s z → Ev (∀ θ, w (z, θ) = 0)
  vertex : Ev (∀ z, diamond d z → rz z = 0 → ∀ θ, w (z, θ) = 0)

namespace ScreenOK

variable {p} {β : Budget} {d : ℝ} {n : ℕ} {b c : Hy Screen}

theorem add (hb : ScreenOK p β d n b) (hc : ScreenOK p β d n c) :
    ScreenOK p β d n (b + c) where
  musical := by
    obtain ⟨m, hm⟩ := hb.musical
    obtain ⟨m', hm'⟩ := hc.musical
    refine ⟨max m m', ?_⟩
    filter_upwards [hm, hm'] with k hm hm' u hu
    exact ((hm u hu).mono (le_max_left ..)).add ((hm' u hu).mono (le_max_right ..))
  tame θ u hu := (hb.tame θ u hu).add (hc.tame θ u hu)
  support u hu hs := by
    filter_upwards [hb.support u hu hs, hc.support u hu hs] with k hb hc t
    rw [Pi.add_apply, hb, hc, add_zero]

theorem zero : ScreenOK p β d n 0 where
  musical := ⟨0, .of_forall (fun _ _ => .zero)⟩
  tame _ _ _ := .zero
  support _ _ _ := .of_forall (fun _ => rfl)

theorem smul (hb : ScreenOK p β d n b) {h : Hy ℝ} (hh : h ≲[β] 1) :
    ScreenOK p β d n (h • b) where
  musical := by
    obtain ⟨m, hm⟩ := hb.musical
    exact ⟨m, hm.mono fun hm u hu => (hm u hu).const_smul h⟩
  tame θ u hu := by
    change TameAt β (fun u => h • b (u, θ)) u
    jgrow [hh, hb.tame θ u hu]
  support u hu hs := (hb.support u hu hs).mono fun hb θ => by
    rw [Pi.smul_apply, hb, smul_zero]

theorem sum {ι : Type*} {b : Hy (ι → Screen)} {s : Finset ι}
    (hb : ∀ j ∈ s, ScreenOK p β d n (b j)) :
    ScreenOK p β d n (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hb j (Finset.mem_insert_self ..)).add (ih fun k hk => hb k (Finset.mem_insert_of_mem hk))

theorem mono_budget (hb : ScreenOK p β d n b) {β' : Budget} (h : β ≤ β') :
    ScreenOK p β' d n b :=
  ⟨hb.musical, fun θ u hu => (hb.tame θ u hu).mono_budget h, hb.support⟩

theorem mono (hb : ScreenOK p β d n b) {d' : ℝ} (h : d' ≤ d) :
    ScreenOK p β d' n b := by
  have he {u} (hu : Dome d' u) : Dome d u := ⟨hu.1.trans_le h, hu.2⟩
  obtain ⟨m, hm⟩ := hb.musical
  exact ⟨⟨m, hm.mono fun hm u hu => hm u (he hu)⟩,
    fun θ u hu => hb.tame θ u (hu.mono he), fun u hu => hb.support u (hu.mono he)⟩

end ScreenOK

structure Streams (s : Half) (β : Budget)
    (d : ℝ) (n : ℕ) (b : Hy Screen) (w : Hy WaveFn) : Prop where
  regular : Broadcast p s β d n w
  homogeneous : Ev (∀ z, punct d z → ∀ θ, p.c.waveOp s w z θ = 0)
  strong : Ev (∀ z, punct d z →
    let x := p.c.chart z
    ∀ θ, (p.c.lc x).transport (jCov (p.c.φ s) x)
      (j1 (fun y => p.c.waveE w (y, θ)) x) = 0)
  face (θ : Hy ℝ) : Axis β d (fun z => w (z, θ) - (rz z)⁻¹ • b (sight s z, θ))
  limit : Ev (∀ t, |t| < d → ∀ v : V 3, rad v = 1 → ∀ θ,
    Tendsto (fun r => r • w (tx t (r • v), θ)) (𝓝[>] (0 : ℝ))
      (𝓝 (b ((t, s.sign • v), θ))))
  bound (z : Hy (V 4)) (θ : Hy ℝ) : Ev (punct d z) →
    ‖rz z • w (z, θ) - b (sight s z, θ)‖ ≲[β] rz z
  past : s = .out → Ev (∀ P : ℝ → Prop, Past P →
    (∀ u, Dome d u → P u.1 → ∀ θ, b (u, θ) = 0) → darkWave d P w)

end Pier

/-! ## Aperture uniqueness (ordinary form) -/

def laneRegion (q : Inlet) (d : ℝ) (s : Half) : Set (V 4) :=
  q.overlap d ∩ q.lane s 10

class TramLite : Prop where
  phase_unique {q : Inlet} (G : q.Core) {d} (hd : q.c.Range d) {s : Half} {f g : PhaseFn}
      (hf : ∀ x ∈ laneRegion q d s, ContDiffAt ℝ ∞ f x)
      (hg : ∀ x ∈ laneRegion q d s, ContDiffAt ℝ ∞ g x)
      (he : ∀ x ∈ laneRegion q d s, q.c.D (q.c.φ s) f x = q.c.D (q.c.φ s) g x)
      (hs : ∀ l, q.size l < 10 → f (q.seam s l) = g (q.seam s l)) :
    EqOn f g (laneRegion q d s)
  wave_unique {q : Inlet} (G : q.Core) {d} (hd : q.c.Range d) {s : Half}
      {m n m' n' : ℕ} {v w : WaveFn}
      (hv : ∀ z : V 4 × ℝ, z.1 ∈ laneRegion q d s → ContDiffAt ℝ ∞ v z)
      (hw : ∀ z : V 4 × ℝ, z.1 ∈ laneRegion q d s → ContDiffAt ℝ ∞ w z)
      (hv' : ∀ x ∈ laneRegion q d s, Musical m n (fun θ => v (x, θ)))
      (hw' : ∀ x ∈ laneRegion q d s, Musical m' n' (fun θ => w (x, θ)))
      (he : ∀ z : V 4 × ℝ, z.1 ∈ laneRegion q d s →
        q.c.W (q.c.φ s) v z = q.c.W (q.c.φ s) w z)
      (hs : ∀ l, q.size l < 10 →
        ∀ θ, v (q.seam s l, θ) = w (q.seam s l, θ)) :
    EqOn v w {z | z.1 ∈ laneRegion q d s}

/-! ## Phase solver -/

def Follows (op : Cove → Half → ℝ → PhaseFn → PhaseFn) : Prop :=
  ∀ {p : Pier} {β : Budget} {d : ℝ}
    (s) (_ : p.Core) (_ : p.Range d)
    {f : Hy PhaseFn} (_ : Axis β d f),
  let ψ : Hy PhaseFn := op p.c s d f
  Axis β d (fun z => ψ z / rz z) ∧
    Ev (∀ z, punct d z → p.c.phaseOp s ψ z = f z) ∧
    (s = .out → Ev (∀ P, Past P → darkPhase d P f → darkPhase d P ψ))

def Marks (op : Inlet → (Label → ℝ) → SkyPt → ℝ) : Prop :=
  ∀ {h : Harbor} {β : Budget} {d : ℝ}
    (_ : h.Core) (_ : h.Range d) {e : Hy (Label → ℝ)}
    (_ : ∀ l : Hy Label, Ev (h.q.size l < 11) → TameAt β e l)
    (_ : 1 ≲[β] h.q.spread),
  let y : Hy (SkyPt → ℝ) := op h.q e
  DomeTame β d y ∧
    Ev (∀ l, h.q.size l < 10 → y (domePoint l) = e l)

def Primitives (op : ℝ → PhaseFn → PhaseFn) : Prop :=
  ∀ {β : Budget} {d : ℝ}
    (_ : 0 < d) {f : Hy PhaseFn} (_ : Far β d (fun z => kap 1 z * f z)),
  let g : Hy PhaseFn := op d f
  Far β d g ∧ Ev (∀ z, slab d z →
    (1 < rz z → fderiv ℝ g z (tx 0 (dir (sp z))) = f z) ∧
    ((∀ x, f (tx (z 0) x) = 0) → g z = 0))

/-- Phase increment driven from zero at the vertex. -/
@[irreducible] def Cove.follow (c : Cove) (s : Half) (d : ℝ) (f : PhaseFn) : PhaseFn :=
  Classical.epsilon Follows c s d f

/-- Dome profile marked by a given value on an aperture. -/
@[irreducible] def Inlet.mark (q : Inlet) (e : Label → ℝ) : SkyPt → ℝ :=
  Classical.epsilon Marks q e

/-- Radial primitive at the far face in inner coordinates. -/
@[irreducible] def farPrim (d : ℝ) (f : PhaseFn) : PhaseFn :=
  Classical.epsilon Primitives d f

class Passages : Prop where
  solve : Follows Cove.follow
  marking : Marks Inlet.mark
  far_primitive : Primitives farPrim
  /-- Phase shift. The difference quotient can include a radial cutoff on
  the sight term, e.g. to remove it from an overlap. -/
  shift {p : Pier} {β : Budget} {d : ℝ}
      (s) (g : p.Core) (hd : p.Range d)
      {y : Hy (SkyPt → ℝ)} (hy : DomeTame β d y) :
    Axis β d (fun z => y (p.c.origin s z)) ∧
    Ev (∀ z, punct d z → p.c.phaseOp s (fun u => y (p.c.origin s u)) z = 0) ∧
    Axis β d (fun z => y (sight s z)) ∧
    (s = .out → Ev (∀ P, Past P → (∀ u, Dome d u → P u.1 → y u = 0) →
      darkPhase d P (fun z => y (p.c.origin s z)))) ∧
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → χ 0 = 1 →
      Axis β d (fun z => (y (p.c.origin s z) - χ (rz z) * y (sight s z)) / rz z)
  phase_edge {h : Harbor} {β : Budget} {d : ℝ}
      (s) (G : h.Core) (hd : h.Range d) {T : ℝ} (hT : h.Range T) (hlt : T < d)
      {ψ : Hy PhaseFn} (hψ : Axis β d ψ) :
    Fenced β (h.q.overlap T ∩ h.q.lane s 12) (h.q.c.phaseE ψ)
  section_tame {h : Harbor} {β : Budget} {d : ℝ}
      (s) (G : h.Core) (hd : h.Range d)
      {ψ : Hy PhaseFn} (hψ : Axis β d ψ)
      (l : Hy Label) (hl : Ev (l ∈ h.q.labels)) :
    TameAt β (fun a => h.q.c.phaseE ψ (h.q.seam s a)) l
  read_short {h : Harbor} {β : Budget} {d : ℝ}
      (G : h.Core) (hd : h.Range d) {ψ : Hy PhaseFn}
      (hψ : Axis β d (fun z => ψ z / rz z)) :
    Ev (∀ w : MeanFn,
      (∀ z, punct d z →
        h.q.c.phaseOp .back ψ z = -h.q.c.h (h.q.c.φ .back) w (h.q.c.chart z)) →
      ∀ l ∈ h.q.labels, h.q.Edible w l →
        h.q.c.phaseE ψ (h.q.seam .back l) = -h.q.readShort w l)

/-! ## Wave solver -/

abbrev SeamData := Label × ℝ → Ten ℝ

structure Harbor.Record (h : Harbor) (β : Budget) (n : ℕ) (m : Hy SeamData) : Prop where
  musical : ∃ k : ℕ, Ev (∀ l ∈ h.q.labels, Musical k n (fun θ => m (l, θ)))
  tame (l : Hy Label) (θ : ℝ) : Ev (l ∈ h.q.labels) → TameAt β m (l, θ)
  support (l : Hy Label) : Ev (l ∈ h.q.labels) → Ev (∃ θ, m (l, θ) ≠ 0) →
    Near (𝓝 0) (h.q.size l)

def Sends (op : Cove → ℝ → ℕ → WaveFn → WaveFn) : Prop :=
  ∀ {p : Pier} {β : Budget} {d : ℝ} {n : ℕ}
    (_ : p.Core) (_ : p.Range d) {f : Hy WaveFn}
    (_ : p.Signal .out β d n f),
  let w : Hy WaveFn := op p.c d n f
  p.Broadcast .out β d n w ∧
    Ev (∀ z, punct d z → ∀ θ, p.c.waveOp .out w z θ = f (z, θ)) ∧
    Ev (∀ P, Past P → darkWave d P f → darkWave d P w)

def Receives (op : Inlet → ℝ → ℕ → WaveFn → SeamData → WaveFn) : Prop :=
  ∀ {h : Harbor} {β : Budget} {d : ℝ} {n : ℕ}
    (_ : h.Core) (_ : h.Range d)
    {f : Hy WaveFn} (_ : h.pier.Signal .back β d n f)
    {m : Hy SeamData} (_ : h.Record β n m)
    (_ : 1 ≲[β] h.q.spread),
  let w : Hy WaveFn := op h.q d n f m
  h.pier.Broadcast .back β d n w ∧
    Ev (∀ z, punct d z → ∀ θ, h.q.c.waveOp .back w z θ = f (z, θ)) ∧
    Ev (∀ l ∈ h.q.labels, ∀ θ, h.q.c.waveE w (h.q.seam .back l, θ) = m (l, θ)) ∧
    Ev (∀ P, Past P → P (-2 * h.L) → darkWave d P f →
      (∀ l ∈ h.q.labels, ∀ θ, m (l, θ) = 0) → darkWave d P w)

/-- Driven outgoing wave. -/
@[irreducible] def Cove.send (c : Cove) (d : ℝ) (n : ℕ) (f : WaveFn) : WaveFn :=
  Classical.epsilon Sends c d n f

/-- Driven incoming wave from given seam data. -/
@[irreducible] def Inlet.receive (q : Inlet) (d : ℝ) (n : ℕ) (f : WaveFn) (m : SeamData) : WaveFn :=
  Classical.epsilon Receives q d n f m

class Transit : Prop where
  outgoing : Sends Cove.send
  incoming : Receives Inlet.receive
  edge {h : Harbor} {s : Half} {β : Budget} {d : ℝ} {n : ℕ}
      (G : h.Core) (hd : h.Range d) {T : ℝ} (hT : h.Range T) (hlt : T < d)
      {w : Hy WaveFn} (hw : h.pier.Broadcast s β d n w) :
    h.WaveAt T n β s (h.q.c.waveE w)
  smooth {p : Pier} {s : Half} {β : Budget} {d : ℝ} {n : ℕ}
      {w : Hy WaveFn} (hw : p.Broadcast s β d n w) :
    Ev (∀ z : V 4 × ℝ, punct d z.1 → ContDiffAt ℝ ∞ w z)
  homogeneous {p : Pier} {β : Budget} {d : ℝ} {n : ℕ}
      (s) (G : p.Core) (hd : p.Range d)
      {b : Hy Screen} (hb : p.ScreenOK β d n b) :
    p.Streams s β d n b (p.c.stream s b)
  transport_tt {q : Inlet} {s : Half} {d : ℝ}
      (g : q.Core) (hf : q.FluxOK) (hd : q.c.Range d) {l : Label} {z : V 4}
      (hz : punct d z) (ha : q.On s l (q.c.chart z))
      (b c : Screen) (hb : Continuous (fun θ => b (domePoint l, θ)))
      (hc : Continuous (fun θ => c (domePoint l, θ))) :
    let u := q.c.base (q.c.center l.1)
    let k := q.c.domeCov (domePoint l)
    let B := harmon 1 (fun θ => b (domePoint l, θ))
    let C := harmon 1 (fun θ => c (domePoint l, θ))
    let x := q.c.chart z
    let u' := q.c.base x
    let k' := q.c.k s x
    let B' := harmon 1 (fun θ => q.c.stream s b (z, θ))
    let C' := harmon 1 (fun θ => q.c.stream s c (z, θ))
    lorOK u k B → lorOK u k C →
      lorOK u' k' B' ∧ lorOK u' k' C' ∧
      (pairTT u B C = 0 → pairTT u' B' C' = 0) ∧
      ∀ Z, intensity u B C = skyDir l.2 2 * Z →
        intensity u' B' C' = q.flux x * Z

/-! ## Restriction of an overlap wave to the seam -/

def Inlet.sectionWave (q : Inlet) (s : Half) (B : WaveFn) : SeamData :=
  fun z => B (q.seam s z.1, z.2)

namespace Harbor
open scoped SmoothBranching.Ultra.Grow

lemma record_of_overlap [Tram] {h : Harbor} {β : Budget} {n : ℕ} {s : Half}
    (G : h.Core) {d} (hd : h.Range d) {B : Hy WaveFn}
    (tame : ∀ z : Hy (V 4 × ℝ), Ev (z.1 ∈ h.q.overlap d) → TameAt β B z)
    (musical : ∃ m : ℕ, Ev (∀ x ∈ h.q.overlap d, Musical m n (fun t => B (x, t))))
    (support : ∀ z : Hy (V 4 × ℝ), Ev (z.1 ∈ h.q.overlap d) → Ev (B z ≠ 0) →
      ∃ l : Hy Label, Near (𝓝 0) (h.q.size l) ∧ Ev (h.q.On s l z.1)) :
    h.Record β n (h.q.sectionWave s B) := by
  have hm (l : Hy Label) (hl : Ev (l ∈ h.q.labels)) : Ev (h.q.seam s l ∈ h.q.overlap d) := by
    filter_upwards [G.core, G.range hd, hl] with i g d h using Tram.seam_overlap g s d h
  constructor
  · obtain ⟨m, e⟩ := musical
    refine ⟨m, ?_⟩
    filter_upwards [G.core, G.range hd, e] with i g d e l hl
    exact e _ (Tram.seam_overlap g s d hl)
  · intro l θ hl
    have b : ‖l‖ ≲ 1 := by
      refine Bound.of_le (.of_forall (norm_nonneg _)) ?_
      filter_upwards [G.core, hl] with i g hl
      have t := g.small
      unfold Cove.maxT at t
      exact max_le (show |l.1| ≤ 1 by linarith only [g.short hl, t])
        ((norm_le_rad _).trans ((g.narrow hl).le.trans (by norm_num)))
    have u : TameAt β (fun z => (h.q.seam s z.1, z.2)) (l, θ) := by
      have v : ‖(l, θ)‖ ≲ 1 := by
        have e : Ev (0 ≤ ‖(l, θ)‖ ∧ ‖(l, θ)‖ ≤ ‖l‖+‖θ‖) :=
          .of_forall ⟨norm_nonneg _, max_le (by simp) (by simp)⟩
        ugrow [b, e]
      jgrow [v, Tram.seam_tame G s β hl]
    exact u.comp_left (tame _ (hm _ hl))
  · intro l hl hn
    obtain ⟨θ, hθ⟩ := ev_exists.mp hn
    obtain ⟨k, hk, he⟩ := support (h.q.seam s l, θ) (hm _ hl) hθ
    refine hk.congr ?_
    filter_upwards [G.core, hl, he] with i g hl he
    exact congrArg _ (g.unique he (Tram.seam_on g s hl)).2

lemma WaveAt.record [Tram] {h : Harbor} {β : Budget} {n : ℕ} {s : Half}
    {d} {B : Hy WaveFn} (hw : h.WaveAt d n β s B)
    (G : h.Core) (hd : h.Range d) :
    h.Record β n (h.q.sectionWave s B) :=
  record_of_overlap G hd hw.regular.tame hw.musical hw.support

end Harbor

end Reef

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar
