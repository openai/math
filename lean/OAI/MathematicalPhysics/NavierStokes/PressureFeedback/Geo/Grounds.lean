module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.ReceiptProof
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
public import OAI.Analysis.AsymptoticField.Pushforward
public import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard

/-!
# Recovering the common geometry

* `relight`: use temperate weather to reboot motion time rates near trajectories.
* Basic ledger / chronology and common consequences of the Euler launch.
* `Scene.keeps`: via the plate's clearance, motion retains each yard image.
* `Scene.honors`: assemble rates, pose bounds and Lip bounds into a `Hero`, pricing
  a slice. Also `Scene.low`: early rates with the cheaper program.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Set Filter Function
open PressureFeedback
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology FastMatrix

local notation "ST" => 𝓡 × AsymptoticVector3

open Playbill Cadence ReferenceMotion Ports HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder
  (Day Hall Appointment Dates Signal)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)

variable [Scale]

/-! ### Relighting -/

section
open Repinning

local notation "PathY" => ST → AsymptoticVector3

variable {Y : PathY} {Ω : Set AsymptoticVector3} {t : 𝓡} {r P : ℝ}

/-- Reboot at temporal width r, working cost K, delivered price P.
The temperate region should cover tubes of radius 1/K about
occupied positions over the time-ball. -/
theorem relight [RebootTheory]
    {S W U : Set ST} {h : PathY} {d : 𝓡 → ℝ} {w A : ℝ} {b : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (euler : MovingDomain.Euler S W Y h 0)
    (temp : Temperate U d w b A) (K : ℝ)
    (pos : 0 < r) (big : 1 < K) (short : r ≤ (K ^ 64)⁻¹) (price : K ^ 64 ≤ P)
    (cost : A ≤ K) (tube : K⁻¹ ≤ w)
    (slice : ∀ s ∈ Metric.ball t r, MovingDomain.fibre S s = Ω)
    (ready : ∀ q ∈ S, q.1 ∈ Metric.ball t r →
      r ≤ d q.1 ∧ (∀ z : AsymptoticVector3, ‖z - Y q‖ < K⁻¹ → (q.1, z) ∈ U) ∧
      h q = b q.1 (Y q) ∧ ‖Y q‖ ≤ K ∧ ‖MovingDomain.curlY Y (MovingDomain.dot Y) q‖ ≤ K) :
    Catch Y Ω t r P := by
  have mem {q} (g : q ∈ Metric.ball t r ×ˢ Ω) : q ∈ S :=
    (slice _ g.1).symm.subset g.2
  have fatten {q : ST} (g : q ∈ fat (MovingDomain.along Y '' (Metric.ball t r ×ˢ Ω)) K⁻¹) :
      q ∈ U ∧ r ≤ d q.1 := by
    obtain ⟨s, z⟩ := q
    obtain ⟨y, ⟨p, hp, e⟩, n⟩ := g
    cases e
    exact ⟨(ready _ (mem hp) hp.1).2.1 z n, (ready _ (mem hp) hp.1).1⟩
  refine (RebootTheory.reboot (H := Function.uncurry b) pos big short euler slice ?_
    (fun _ g => (ready _ (mem g) g.1).2.2.1)
    (fun _ g => (ready _ (mem g) g.1).2.2.2.1)
    (fun _ g => (ready _ (mem g) g.1).2.2.2.2)).mono le_rfl price
  refine ⟨temp.reg.mono (fun _ g => (fatten g).1), fun q g => ?_,
    fun q g => (temp.time q (fatten g).1).trans cost⟩
  exact ((temp.jet q (fatten g).1).mono cost).mono_set
    (fun _ h => ⟨h.1.trans (fatten g).2, h.2.trans tube⟩)

end

namespace Fees

lemma hasLineExtensionBound_pair {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {S : MovingDomain.Sheet X} {F G : X → AsymptoticMatrix3}
    (a : MovingDomain.HasLineExtensionBound S F) (b : MovingDomain.HasLineExtensionBound S G) (d) :
    MovingDomain.HasLineExtensionBound S (fun p => bar₂ d (F p, G p)) :=
  ((a.loan.matMul (.const ..)).prod (b.loan.matMul (.const ..))).filed

section
variable {S : MovingDomain.Sheet ST} {Y : ST → AsymptoticVector3}

lemma hasLineExtensionBound_pose (h : S.OK) (f : MovingDomain.HasLineExtensionBound S Y) (d : ℝ) :
    MovingDomain.HasLineExtensionBound S (fun p => bar₂ d (reel Y p)) := by
  have a := PortEnvironment.frame_hasLineExtensionBound h f
  have b : MovingDomain.HasLineExtensionBound S (MovingDomain.frame (MovingDomain.dot Y)) :=
    PortEnvironment.frame_hasLineExtensionBound h (f.cd h _)
  exact hasLineExtensionBound_pair a b d

lemma hasLineExtensionBound_strain (h : S.OK) (f : MovingDomain.HasLineExtensionBound S Y)
    (det : ∀ p ∈ S.dom, (MovingDomain.frame Y p).det = 1) :
      MovingDomain.HasLineExtensionBound S (strain Y) := by
  have b : MovingDomain.HasLineExtensionBound S (MovingDomain.frame (MovingDomain.dot Y)) :=
    PortEnvironment.frame_hasLineExtensionBound h (f.cd h _)
  exact (b.loan.matMul
    ((PortEnvironment.frame_hasLineExtensionBound h f).loan.inv_unit_det det)).filed

end

-- Work in stage sections (groups of class parameters) from here.

variable [p : Params]

variable {i j : ℕ} {t u : 𝓡} {x : AsymptoticVector3}
variable {L : Chair}
variable {r P T w : ℝ}

/-! ### Timeline -/

section
wvariable GridOK

lemma onDeck (hi : i ≤ nodeN) : i ≤ t1.m := hi.trans GridOK.n.lt.le

lemma Nstar : nodeStar ≤ nodeN := GridOK.star_n.le

variable [Depth₁]

lemma deep (hi : i ≤ nodeN) (t) : 1 ≤ d₁ i t := Depth₁.line.one_le (onDeck hi) t

lemma deep_pos (hi : i ≤ nodeN) (t) : 0 < d₁ i t := zero_lt_one.trans_le (deep hi t)

variable [FarApart]

omit [Day] [Hall] [Encore] [Act] [GridOK] [Depth₁] in
lemma short (ht : t ∈ hours) : rate t < collar := by
  unfold rate; trop [reach_le_one ht]

lemma deep_near (hi : i ≤ nodeN) (ht : t ∈ hours) (hu : ‖u - t‖ ≤ rate t) :
    d₁ i u = d₁ i t :=
  Depth₁.line.nearby (onDeck hi) (hu.trans_lt (short ht))

variable [JoinedLayer.Page] [Days]

omit [Depth₁] [FarApart] in
lemma scr_near (hi : i ≤ nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hu : ‖u - t‖ ≤ rate t) :
    u ∈ (LaunchDepth.Track.screen t1) i :=
  (Days.card (onDeck hi)).stable ht hu

/-- At the station, or on a common suffix. -/
structure Here (i j : ℕ) (t : 𝓡) : Prop where
  ij : i ≤ j
  jn : j ≤ nodeN
  at_i : t ∈ (LaunchDepth.Track.screen t1) i
  same : i = j ∨ t ∈ common j

omit [Depth₁] [FarApart] in
lemma Here.at_j (h : Here i j t) : t ∈ (LaunchDepth.Track.screen t1) j :=
  h.same.elim (fun e => e ▸ h.at_i) (fun x => (Days.card (onDeck h.jn)).common_subset x)

omit [FarApart] [JoinedLayer.Page] [Days] in
lemma Here.depth (h : Here i j t) : d₁ i t = d₁ j t :=
  h.same.elim (fun e => by rw [e]) (fun ht => Depth₁.line.same h.ij (onDeck h.jn) ht.2)

omit [Depth₁] [FarApart] in
lemma Here.stable (h : Here i j t) (hu : ‖u - t‖ ≤ rate t) : Here i j u :=
  ⟨h.ij, h.jn, scr_near (h.ij.trans h.jn) h.at_i hu, h.same.imp_right
    fun ht => (Days.card (onDeck h.jn)).common_stable ht hu⟩

omit [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] in
lemma late_one [BufferedCylinder.Dates] : (1 : 𝓡) ∈ common t1.m :=
  exposure_subset_common le_rfl ExposureLaw.one

omit [Depth₁] [FarApart] in
lemma at_late (hi : i ≤ nodeN) (ht : t ∈ common t1.m) : t ∈ (LaunchDepth.Track.screen t1) i :=
  (Days.card (onDeck hi)).common_subset (Days.nest (onDeck hi) le_rfl ht)

omit [FarApart] [JoinedLayer.Page] [Days] in
lemma late_depth (hi : i ≤ nodeN) (ht : t ∈ common t1.m) : d₁ i t = 1 :=
  shallow (onDeck hi) ht.2

wvariable Routes

omit [GridOK] [Depth₁] [FarApart] [JoinedLayer.Page] [Days] in
/-- Distinguish suffix-price from early-price. -/
lemma split (hij : i ≤ j) (hj : j ≤ nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Here i j t ∨ i < j ∧ t ∈ (LaunchDepth.Track.toGate t1) j := by
  rcases hij.eq_or_lt with he | hlt
  · exact .inl ⟨hij, hj, ht, .inl he⟩
  rcases Routes.routes₁.split j t with he | he
  · exact .inr ⟨hlt, he⟩
  exact .inl ⟨hij, hj, ht, .inr ⟨ht.1, he⟩⟩

omit [Depth₁] [FarApart] [JoinedLayer.Page] [Days] in
lemma N_early : (LaunchDepth.Track.toGate t1) nodeN ⊆ (LaunchDepth.Track.early t1) :=
  Routes.routes₁.to_mono (onDeck le_rfl) le_rfl

end

section
wvariable YardLaws

lemma op_house : IsOpen house := (YardLaws.region 8).isOpen

wvariable BufferedCylinder.Day BufferedCylinder.Hall

lemma op_floor (i) : IsOpen (floor i) := (LaunchDepth.Track.open_screen t1 _).isOpen.prod op_house

end

/-! ### Day rates -/

section
wvariable Theatre

lemma zero_width (L : Chair) (t) : 0 ∈ L.dial.width t :=
  Or.inl (by rw [norm_zero]; exact (Theatre.dial L).base_pos _)

lemma distance {Y Z P} (h : Playbill.Near L Y Z t P) (hx : x ∈ house) :
    ‖Y (t, x) - Z (t, x)‖ ≤ P ∧ ‖MovingDomain.dot Y (t, x) - MovingDomain.dot Z (t, x)‖ ≤ P := by
  constructor
  · simpa using (h.pos x hx 0 (zero_width L t)).bound MovingDomain.zero_mem_slit
  · simpa using (h.vel x hx 0 (zero_width L t)).bound MovingDomain.zero_mem_slit

wvariable FarApart

lemma width_rate (L : Chair) (t) : L.dial.span t < rate t :=
  ((Theatre.dial L).span_sharp t).trans (by unfold rate; trop [reach_pos t])

omit [FarApart] in
lemma reach_span (load : L.dial.load ≤ T) (t) : reach t / T ≤ L.dial.span t :=
  have d := Theatre.dial L
  (div_le_div_of_nonneg_left (reach_pos _).le d.load_pos load).trans (d.base_le_span t)

variable [Encore] [Act] [GridOK] [Depth₁]

/-- Turn a ledger-filing certificate and real size bound at a given
depth into a CJet on the anisotropic cone. -/
lemma seat_jet {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    {f : ST → E} (ok : (seat r L i).OK)
    (hi : i ≤ nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (rp : 0 < r) (hw : w ≤ r⁻¹) (load : L.dial.load ≤ T)
    (file : MovingDomain.HasLineExtensionBound (seat r L i) f)
    (size : ∀ u ∈ (LaunchDepth.Track.screen t1) i, d₁ i u = d₁ i t → ∀ x ∈ house, ‖f (u, x)‖ ≤ P) :
    ∀ x ∈ house, JetBound (Geo.cone (d₁ i t) (reach t / T) w) f (t, x) P := by
  intro x hx
  refine ((file.day t).cjet_day ok ht ?_ (ok.day_mem ⟨ht, hx⟩)).mono_set ?_
  · rintro ⟨u, x⟩ ⟨⟨hu, hx⟩, h⟩
    exact size u hu (deep_near hi ht.1 (h.trans (width_rate L t).le)) x hx
  · intro v hv
    have hd := deep hi t
    exact ⟨hv.1.trans (reach_span load t),
      (StressInverse.cap_le rp (by trop [rp, hd])).mpr
        ⟨hv.2.1.trans hw, hv.2.2.trans (by trop [rp, hd, hw])⟩⟩

end

/-! ### Dynamics on a section -/

wvariable Material.Farm BufferedCylinder.Day BufferedCylinder.Hall
wvariable Plate LaunchLabels.Address BufferedCylinder.Signal
  Repinning.Base Return.Baseline CoupledStages.StageGeometry

abbrev exitNode : Chair → NonlinearStack.Node 16
  | .Ghost => roundE
  | _ => full

/-- Work uniformly on the Ghost or final stage. -/
structure Scene (L : Chair) (s : Show) : Prop
    extends Staged L CoupledStages.banner (exitNode L) s where
  chair : L = Playbill.ghost ∨ L = duo

abbrev winds (s : Show) (i : ℕ) := s.x.shorter t1 i

abbrev seed (L : Chair) (s : Show) (ξ : Playbill.Ang) :=
  WaveMatch.spin (LayerMatching.potential CoupledStages.banner (exitNode L) s.c ξ)

variable {s : Show}

namespace Scene
variable (a : Scene L s)
include a

lemma motion (hi : i ≤ nodeN) (ξ) :
    MovingDomain.Euler (floor i) (LaunchDepth.Track.screen t1 i ×ˢ yard L.edge)
      (s.y ξ i) (SupplementaryPaths.recv (winds s i) (s.y ξ i)) 0 :=
  ((a.journey ξ).tour hi).euler

lemma move (hi : i ≤ nodeN) (ξ) : MovingDomain.Move (floor i) (s.y ξ i) := (a.motion hi ξ).move

lemma regAt (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    RegularAt (s.y ξ i) (t, x) :=
  (a.move hi ξ).regAt ⟨ht, hx⟩

lemma det (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    (MovingDomain.frame (s.y ξ i) (t, x)).det = 1 :=
  (a.move hi ξ).vol _ ⟨ht, hx⟩

lemma place (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    MovingDomain.Place house (MovingDomain.freeze (s.y ξ i) t) :=
  MovingDomain.fibre_prod_of_mem ht house ▸ (a.move hi ξ).place t

lemma cauchy (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    vortex (s.y ξ i) (t, x) = MovingDomain.frame (s.y ξ i) (t, x) *ᵥ seed L s ξ x :=
  ((a.journey ξ).tour hi).cauchy (LaunchDepth.Track.ord_screen t1 i) _ ⟨ht, hx⟩

lemma spin_eq (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    spin (reel (s.y ξ i) (t, x)) = seed L s ξ x :=
  ((a.journey ξ).tour hi).seed_eq (LaunchDepth.Track.ord_screen t1 i) ⟨ht, hx⟩

lemma cage (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    ‖s.y ξ i (t, x)‖ ≤ 1 :=
  ((a.journey ξ).tour hi).size _ ⟨ht, hx⟩

lemma level (hi : i ≤ nodeN) (ξ) : Level (s.y ξ i) i := by
  intro t ht x hx
  rw [a.spin_eq hi ξ ht hx]
  exact ⟨SupplementaryPaths.spin_up _ _, (a.cauchy hi ξ ht hx).symm, fun _ hu => a.spin_eq hi ξ hu hx⟩

lemma pin : Repinning.Pin L.dial s.x := (a.resident 0).balanced.pin

wvariable GridOK Days YardLaws

lemma sync (h : Here i j t) (ξ) (hx : x ∈ house) : s.y ξ i =ᶠ[𝓝 (t, x)] s.y ξ j := by
  rcases h.same with rfl | ht
  · rfl
  exact eventually_of_mem
    (((Days.card (onDeck h.jn)).common_open.isOpen.prod op_house).mem_nhds ⟨ht, hx⟩)
    fun _ hu => (a.journey ξ).sync i j h.ij h.jn hu

lemma same (h : Here i j t) (ξ) (hx : x ∈ house) :
    reel (s.y ξ i) (t, x) = reel (s.y ξ j) (t, x) :=
  reel_congr (a.sync h ξ hx)

/-! ### Programs early, ordinary forecasts -/

omit [GridOK] [JoinedLayer.Page] [Days] [YardLaws] in
lemma chair_t1 : L.track = t1 ∧ L.node = nodeN := by
  rcases a.chair with rfl | rfl <;> exact ⟨rfl, rfl⟩

wvariable FarApart Routes Calendar Depth₁ Theatre BufferedCylinder.Dates Repinning.Weather

omit [Depth₁] [JoinedLayer.Page] [Days] [YardLaws] in
lemma fair (hi : i ≤ nodeN) :
    Repinning.Fair L.dial (Repinning.patch (LaunchDepth.Track.path t1 i))
      (winds s i) (PolarPhase.pr 300) := by
  unfold winds
  rw [← a.chair_t1.1]
  exact L.fair (Theatre.dial _) (Dial.Sub.refl _) a.pin (a.resident 0).cheap
    (a.chair_t1.2.symm ▸ hi)

-- On the early gate use the program with cheap static spatial
-- prices and temporal width; the pin ensures we can read it here.
omit [Theatre] [JoinedLayer.Page] [Days] [YardLaws] [Depth₁] in
lemma clear (hi : i ≤ nodeN) :
    Repinning.Temperate (Repinning.patch
      (LaunchDepth.Track.path t1 i ∩ (LaunchDepth.Track.toGate t1) nodeN))
      (fun _ => Repinning.clear⁻¹) 1 (winds s i) Repinning.clear := by
  apply Repinning.Weather.one.early (LaunchDepth.Track.open_toGate t1 _).isOpen N_early _ (onDeck hi)
  have incl := L.pinned (Nat.zero_le _)
  rw [a.chair_t1.1, a.chair_t1.2] at incl
  exact fun u hu => Repinning.Weather.held a.pin
    ⟨incl hu, (Calendar.one.before (N_early hu.2) : u < 0.31).trans (by norm_num)⟩

/-! ### Retention -/

variable [Plate.Room]

omit [Routes] [Calendar] [Dates] [Repinning.Weather] [JoinedLayer.Page] [Days] in
lemma keeps (hi : i ≤ nodeN) (ξ)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) : Retains (s.y ξ i) i t := by
  intro r hr
  have g := ((a.place hi ξ ht).mono (YardLaws.region _) (yard_mono hr)).toIsChange
  exact Plate.Room.keep (onDeck hi) ht (hr.trans_lt (by norm_num)) _
    g.reg g.det fun _ hx =>
      (distance (a.near hi ξ t ht) (yard_mono hr hx)).1.trans <|
        div_le_div_of_nonneg_right (by tfast) (deep_pos hi _).le

variable [Plate.Clear]

omit [Routes] [Calendar] [Dates] [Repinning.Weather] [JoinedLayer.Page] [Days] in
lemma region (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    (t, s.y ξ i (t, x)) ∈ Repinning.region := by
  obtain ⟨x', hx', e⟩ := (a.keeps hi ξ ht 8 le_rfl).subset (mem_image_of_mem _ hx)
  change _ = s.y ξ i (t, x) at e
  rw [← e]
  have h := Plate.Clear.label (onDeck hi) t ht x' (yard8_band hx')
  exact ⟨ht.1, h.here, fun ht => h.cavity (.inr ht)⟩

/-! ### Capture time rates -/

variable [RebootTheory]
open Repinning

omit [Encore] [Act] [GridOK] [JoinedLayer.Page] [Days] [YardLaws] [FarApart] [Routes]
  [Calendar] [Depth₁] [Theatre] [Dates] [Weather] [Plate.Room] [Plate.Clear] in
private lemma boot (hi : i ≤ nodeN) {ξ} {S R w P K Q r}
    (temp : Temperate S R w (winds s i) P)
    (rp : 0 < r) (one : 1 < K) (size : r ≤ (K ^ 64)⁻¹)
    (pK : P ≤ K) (kQ : K ^ 64 ≤ Q) (space : K⁻¹ ≤ w)
    (bank : ∀ u, ‖u - t‖ < r →
      u ∈ (LaunchDepth.Track.screen t1) i ∧ r ≤ R u ∧
      ∀ x ∈ house, ‖vortex (s.y ξ i) (u, x)‖ ≤ K ∧
        ∀ y, ‖y - s.y ξ i (u, x)‖ < K⁻¹ → (u, y) ∈ S) :
    Catch (s.y ξ i) house t r Q := by
  have ready u (hu : u ∈ Metric.ball t r) := bank u (by rwa [← dist_eq_norm])
  refine relight (a.motion hi ξ) temp K rp one size kQ pK space
    (fun u hu => MovingDomain.fibre_prod_of_mem (ready u hu).1 _) ?_
  intro q h hu
  have g := ready _ hu
  exact ⟨g.2.1, (g.2.2 _ h.2).2, rfl, (a.cage hi ξ g.1 h.2).trans one.le, (g.2.2 _ h.2).1⟩

/-- Temporal recovery at an ordinary price, given real vorticity
prices and a budget for the weather. Used on all paths. -/
lemma ordinary (hi : i ≤ nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    {ξ} {K} (pK : PolarPhase.pr 300 ≤ K) (kT : K ^ 64 ≤ T) (load : L.dial.load ≤ T)
    (vtx : ∀ u ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ house, ‖vortex (s.y ξ i) (u, x)‖ ≤ K) :
    Catch (s.y ξ i) house t (reach t / T) T := by
  have d := Theatre.dial L
  have k : 1 < K := by trop [pK]
  have sp : K⁻¹ ≤ leeway := by trop [pK]
  refine a.boot hi (a.fair hi).toTemperate (div_pos (reach_pos _) (d.load_pos.trans_le load))
    k (by trop [k, kT, reach_le_one ht.1]) pK kT sp ?_
  intro u hu
  have hs := hu.trans_le (reach_span load t)
  have hm := scr_near hi ht (hs.trans (width_rate L t)).le
  refine ⟨hm, ?_, fun x hx => ⟨vtx u hm x hx, ?_⟩⟩
  · rw [← reach_eq (hs.trans (d.span_lt_reach _))]
    exact reach_span load u
  · intro y hy
    refine ⟨?_, hm.2⟩
    simpa using region_move (a.region hi ξ hm hx) (hy.le.trans sp)

omit [Theatre] [Plate.Room] [Plate.Clear] [JoinedLayer.Page] [Days] [YardLaws] in
/-- Cheap temporal recovery on the early gate when vorticity
prices at this depth are excellent. -/
lemma low (hi : i ≤ nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (he : t ∈ (LaunchDepth.Track.toGate t1) nodeN)
    {ξ}
    (vtx : ∀ u ∈ (LaunchDepth.Track.screen t1) i, d₁ i u = d₁ i t → ∀ x ∈ house,
      ‖vortex (s.y ξ i) (u, x)‖ ≤ 1) :
    Catch (s.y ξ i) house t Final.lowTime Final.lowPrice := by
  let K := Real.exp (p.S 209.4)
  have k : 1 < K := by trop []
  refine a.boot hi (a.clear hi) (Real.exp_pos _) k (by tfast) (by tfast) (by tfast) (by tfast) ?_
  intro u hu
  have h : ‖u - t‖ < collar := hu.trans (by tfast)
  have hu : u ∈ (LaunchDepth.Track.path t1) i := mem_thicken_of_close ht.2 h
  have hue : u ∈ (LaunchDepth.Track.toGate t1) nodeN := mem_thicken_of_close he h
  have lt : u < 1 := (Calendar.one.before (N_early hue) : u < 0.31).trans (by norm_num)
  have us : u ∈ (LaunchDepth.Track.screen t1) i :=
    ⟨Icc_subset_hours ⟨le_trans (by norm_num) (Calendar.one.margin (onDeck hi) hu).le,
      lt.le.trans Slot.one_lt_last.le⟩, hu⟩
  refine ⟨us, by tfast, fun x hx =>
    ⟨(vtx u us (Depth₁.line.nearby (onDeck hi) h) x hx).trans k.le,
      fun y hy => ⟨⟨us.1, ?_, fun hn => (lt.not_ge hn).elim⟩, hu, hue⟩⟩⟩
  change ‖y‖ ≤ 1
  trop [hy, a.cage hi ξ us hx]

/-! ### Heroes -/

/-- Ordinary temporal rates, physical geometry and normalized poses. -/
abbrev Reward (Y : ST → AsymptoticVector3) (i t P T w) :=
  Catch Y house t (reach t / T) T ∧
  Hero Y house t (d₁ i t) P (reach t / T) w ∧
  ∀ x ∈ house, JetBound (Geo.cone (d₁ i t) (reach t / T) w)
    (fun p => bar₂ (d₁ i t) (reel Y p)) (t, x) P

/-- The prices need only be set for the particular path. -/
lemma honors (v : View r L s) (hi : i ≤ nodeN) (ξ) (K : ℝ)
    (limits : 0 < r ∧ w ≤ r⁻¹ ∧ PolarPhase.pr 300 ≤ K ∧ K ^ 64 ≤ T ∧ T ≤ P ∧ L.dial.load ≤ T)
    (vtx : ∀ u ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ house, ‖vortex (s.y ξ i) (u, x)‖ ≤ K / d₁ i u)
    (size : ∀ u ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈
      house, ‖bar₂ (d₁ i u) (reel (s.y ξ i) (u, x))‖ ≤ P)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Reward (s.y ξ i) i t P T w := by
  obtain ⟨rp, hw, pK, kT, tP, load⟩ := limits
  have ok := v.seat_ok hi
  have file := v.sectionFiled hi ξ
  have get u (hu : u ∈ (LaunchDepth.Track.screen t1) i) := a.ordinary hi hu pK kT load
    (fun u hu x hx => (vtx u hu x hx).trans (by trop [deep hi u, pK]))
  have g u hu := (get u hu).mono le_rfl tP
  have vel : MovingDomain.HasLineExtensionBound (seat r L i)
    (MovingDomain.dot (s.y ξ i)) := file.cd ok.sheet _
  have acc : MovingDomain.HasLineExtensionBound (seat r L i)
    (MovingDomain.dot (MovingDomain.dot (s.y ξ i))) := vel.cd ok.sheet _
  have grad := hasLineExtensionBound_strain ok.sheet file (a.move hi ξ).vol
  have slope : MovingDomain.HasLineExtensionBound (seat r L i)
    (MovingDomain.dot (strain (s.y ξ i))) := grad.cd ok.sheet _
  have pose := seat_jet ok hi ht rp hw load (hasLineExtensionBound_pose ok.sheet file (d₁ i t))
    (fun u hu he x hx => he ▸ size u hu x hx)
  have kp : K ≤ P := by trop [pK, kT, tP]
  exact ⟨get t ht, {
    margin := fun x hx y hy => YardLaws.stable hx (by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le.trans (by trop [pK, kp]))
    place := a.place hi ξ ht
    position := seat_jet ok hi ht rp hw load file fun u hu _ x hx => ((g u hu).position x hx).norm
    velocity := seat_jet ok hi ht rp hw load vel fun u hu _ x hx => ((g u hu).velocity x hx).norm
    accel := seat_jet ok hi ht rp hw load acc fun u hu _ x hx => ((g u hu).accel x hx).norm
    grad := seat_jet ok hi ht rp hw load grad fun u hu _ x hx => ((g u hu).grad x hx).norm
    dotGrad := seat_jet ok hi ht rp hw load slope fun u hu _ x hx => ((g u hu).dotGrad x hx).norm
    frame := fun x hx => (pose x hx).fst
    curl := fun x hx => (norm_axial_eq _).symm.le.trans ((vtx t ht x hx).trans
      (div_le_div_of_nonneg_right kp (deep_pos hi t).le))
    lip := fun x hx y hy => ((g t ht).pair x hx y hy).norm
  }, pose⟩

end Scene
end PressureFeedback.Geo.Fees

end

end OAI.MathematicalPhysics.NavierStokes
