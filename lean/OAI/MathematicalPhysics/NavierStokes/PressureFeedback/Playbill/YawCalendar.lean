module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Semiplay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.BanderChart
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Regular
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Chorus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AggregatingAngularProfiles
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Grounds


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Playbill

open Analysis.AsymptoticField Set MovingDomain PressureFeedback PolarPhase NonlinearStack
open SupplementaryPaths Cadence
open Material (Farm)
open BufferedCylinder (Day Hall Signal)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open Filter Topology
open scoped FastCol Matrix.Norms.Elementwise

section

variable [Scale] [p : Params]

/-- `yaw` below is the actual yaw; `cut` requests an arbitrary old EP offset.
If `playP` is false then `cut` skips reading P angles, appropriate when
blind to them; `loc` and `free` let us vary time by adding it to X. -/
structure Camera (X : Type) where
  playP : Bool
  offset : Ang
  loc : X → AsymptoticVector3
  free : X → pAng

namespace Camera

variable {X Y : Type} (c : Camera X)

def angles (a : Ang) (w : pAng) : Ang :=
  Sum.elim (fun i => a (.inl i) + c.offset (.inl i))
    (fun i => if c.playP then a (.inr i) + c.offset (.inr i) else w i)

def read (z : X) : Banner.Z K :=
  (c.loc z, c.angles (EP.plan.theta (c.loc z)) (c.free z))

def cut (playP : Bool) (ξ : Ang) : Camera AsymptoticVector3 :=
  ⟨playP, ξ, id, fun _ => 0⟩

def yaw : Camera (Banner.Z KP) := ⟨false, 0, Prod.fst, Prod.snd⟩

lemma read_yaw : yaw.read = projectZ := by
  funext z
  refine Prod.ext rfl ?_
  funext k
  cases k <;> simp [read, angles, yaw, projectZ, projectAngles]

variable [CoupledStages.StageGeometry] [Material.Farm] [CoupledStages.HasStageBounds]

variable {X₀ Y₀ : ℕ → Type}
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma subst {Ω a} (ch : CoupledStages.banner.Chart Ω a) {x} (hx : x ∈ Ω) (w)
    {f : Ang → Y} (hf : NearlyInternal f) (hl : ∀ θ k, f (θ + Pi.single k 1) = f θ) :
    f (c.angles (EP.plan.theta x) w) = f (c.angles (a x) w) := by
  apply Banner.lattice_eq hf hl

  rw [← CoupledStages.HasStageBounds.surface.uses.theta]
  rintro (k | k)
  · simpa [angles] using ch.lattice _ hx (.inl k)
  · cases h : c.playP
    · simp [angles, h]
    · simpa [angles, h] using ch.lattice _ hx (.inr k)

/-! ## Joint regularity -/

variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

lemma regular {D : Set X} (ho : IsOpen D) (hx : Regular c.loc) (hw : Regular c.free)
    (hm : MapsTo c.loc D CoupledStages.banner.W)
    {f : X × Ang → Y} (hr : RegularOn f (D ×ˢ univ))
    (hl : ∀ z ∈ D, ∀ θ k, f (z, θ + Pi.single k 1) = f (z, θ)) :
    RegularOn (fun z => f (z, (c.read z).2)) D := by
  refine CoupledStages.HasStageBounds.facts.ok.reg_of_charts ho hx.ni hm ?_
  intro Ω a ch
  let U := D ∩ c.loc ⁻¹' Ω
  have ha : RegularOn (fun z => a (c.loc z)) U :=
    ch.reg.comp (hx.mono (subset_univ _)) (fun _ hz => hz.2)
  have hg : RegularOn (fun z => c.angles (a (c.loc z)) (c.free z)) U := by
    apply RegularOn.pi
    rintro (k | k)
    · exact (ha.apply (.inl k)).add (.const _)
    · simp only [angles, Sum.elim_inr]
      split
      · exact (ha.apply (.inr k)).add (.const _)
      · exact (hw.apply k).mono (subset_univ _)
  refine (hr.comp (RegularOn.id.prod hg) (fun _ hz => ⟨hz.1, trivial⟩)).congr ?_
  intro z hz
  exact c.subst ch hz.2 _ (hr.holdLeft hz.1).ni (hl _ hz.1)

/-! ## Width calculation

To play E we charge a fixed [431] label rate; to play P as well
we charge [484]. At this width, the phase-chart derivatives (at
every order) cost inverse angle rate. -/

variable [Separated p]

abbrev bill (playP : Bool) := if playP then pr 484 else pr 431

abbrev aperture (playP : Bool) : Set AsymptoticVector3 := {x | ‖x‖ ≤ (bill playP)⁻¹}

omit [Scale] [Material.Farm] [CoupledStages.StageGeometry] [CoupledStages.HasStageBounds] in
lemma bill_ge (playP) : pr 431 ≤ bill playP := by
  unfold bill; split <;> trop

abbrev limit (k : K) : Set 𝓡 :=
  {u | ‖u‖ ≤ ‖EP.plan.da k‖⁻¹}

lemma phase_price (playP : Bool) (k : K) (hk : k.isRight → playP) {v : AsymptoticVector3}
    (hv : v ∈ aperture playP) :
    pr 291 / ‖CoupledStages.banner.ell (CoupledStages.banner.slot k).castSucc‖ * ‖v‖ ≤
      ‖EP.plan.da k‖⁻¹ := by
  rw [CoupledStages.HasStageBounds.surface.uses.ell, CoupledStages.HasStageBounds.surface.uses.slot]
  change pr 291 / ‖EP.plan.waveLength k‖ * _ ≤ _
  rw [← CoupledStages.HasStageBounds.surface.uses.da]
  obtain ⟨lo, hd⟩ := CoupledStages.HasStageBounds.facts.da k
  replace hv := show ‖v‖ ≤ (bill playP)⁻¹ from hv
  cases k with
  | inl k =>
    rw [EP.len_E, E.norm_ell]
    trop [bill_ge playP, lo, hd, hv, E.rungs (E.slot k)]
  | inr k =>
    rw [bill, ite_eq_left (hk rfl)] at hv
    rw [EP.len_P]
    change pr 291 / ‖P.ell (P.slot k).castSucc‖ * _ ≤ _
    rw [P.norm_ell]
    trop [lo, hd, hv, P.rungs (P.slot k).castSucc]

lemma phase {Ω a} (ch : CoupledStages.banner.Chart Ω a)
    {x} (hx : x ∈ Ω) (hb : x ∈ CoupledStages.banner.W)
    (playP : Bool) (k : K) (hk : k.isRight → playP) :
    PositiveOrderJetBound (aperture playP) (fun y => a y k) x (limit k) := by
  have cost := CoupledStages.HasStageBounds.facts.grad k x hb
  have cheap : aperture playP ⊆ elbow :=
    fun v (hv : ‖v‖ ≤ _) => mem_closedBall_zero_iff.mpr (by trop [bill_ge playP, hv])
  have reg := (ch.reg.regAt (ch.isOpen.mem_nhds hx)).apply k
  suffices h : JetBound (aperture playP) (fun y => a y k - a x k) x ‖EP.plan.da k‖⁻¹ by
    simpa using h.map.add_const (a x k)
  refine JetBound.of_dirDerivWithin (reg.sub (.const _)) (by simp) fun v hv =>
    (((cost.mono_set cheap).dot (JetBound.const v)).mono (phase_price playP k hk hv)).congr ?_
  filter_upwards [ch.isOpen.mem_nhds hx] with y hy
  rw [dirDerivWithin_univ, fderiv_sub_const, ← dirDerivWithin_univ,
    (ch.reg.regAt (ch.isOpen.mem_nhds hy)).cdr.dirDerivWithin_apply, ch.cd y hy]
  rfl

abbrev fast := {θ : Ang | ‖EP.plan.da * θ‖ ≤ 1}
abbrev narrow := {θ : pAng | ‖P.plan.da * θ‖ ≤ 1}

omit [Separated p] in
lemma da_ne (k : K) : EP.plan.da k ≠ 0 := by
  rw [← CoupledStages.HasStageBounds.surface.uses.da]
  exact (CoupledStages.HasStageBounds.facts.ok.da k).ne'

omit [Separated p] in
lemma limit_iff (k : K) (u) :
    u ∈ limit k ↔ ‖EP.plan.da k * u‖ ≤ 1 := by
  simp only [limit, mem_ofPred_eq, norm_mul]
  rw [← one_div, le_div_iff₀' (norm_pos_iff.mpr (da_ne k))]

/-- A camera meets the width requirements, from target directions Γ
into a field with label widths Δ (and with standard angle widths). -/
structure Tight (Γ : Set X) (Δ : Set AsymptoticVector3) : Prop where
  loc (z) : PositiveOrderJetBound Γ c.loc z (Δ ∩ aperture c.playP)
  free (z) : PositiveOrderJetBound Γ c.free z narrow

variable {Γ : Set X} {Δ : Set AsymptoticVector3}

section
omit [ModelVectorSpace X X₀]

lemma pay (h : c.Tight Γ Δ) {z} (hb : c.loc z ∈ CoupledStages.banner.W)
    {Ω a} (ch : CoupledStages.banner.Chart Ω a) (hx : c.loc z ∈ Ω) :
    PositiveOrderJetBound Γ
      (fun y => (c.loc y, c.angles (a (c.loc y)) (c.free y))) z (Δ ×ˢ fast) := by
  have phase' (k : K) (hk : k.isRight → c.playP) :
      PositiveOrderJetBound Γ (fun y => a (c.loc y) k + c.offset k) z (limit k) :=
    ((phase ch hx hb c.playP k hk).comp ((h.loc _).mono inter_subset_right)
      (fun _ hx _ hy => um_add hx hy)).add_const _

  have want (k : K) :
      PositiveOrderJetBound Γ (fun y => c.angles (a (c.loc y)) (c.free y) k) z (limit k) := by
    cases k with
    | inl _ => exact phase' _ (by simp)
    | inr k =>
      simp only [angles, Sum.elim_inr]
      split
      · exact phase' _ (fun _ => ‹_›)
      · refine ((h.free z).mono ?_).apply (R := fun k => limit (.inr k)) k
        exact fun w hw j => (limit_iff _ _).mpr ((norm_le_pi_norm (P.plan.da * w) j).trans hw)
  refine ((h.loc z).mono inter_subset_left).prod ((PositiveOrderJetBound.pi want).mono ?_)
  exact fun _ hw => (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun k => (limit_iff _ _).mp (hw k)

/-- Local width price, keeping cost. -/
lemma jet (h : c.Tight Γ Δ) {z} (hb : c.loc z ∈ CoupledStages.banner.W) {A : ℝ}
    {f : Banner.Z K → Y} (hr : RegularOn f CoupledStages.banner.S)
    (hl : ∀ x ∈ CoupledStages.banner.W, ∀ θ k, f (x, θ + Pi.single k 1) = f (x, θ))
    (hj : JetBound (Δ ×ˢ fast) f (c.read z) A) :
    JetBound Γ (f ∘ c.read) z A := by
  have ok := CoupledStages.HasStageBounds.facts.ok
  obtain ⟨Ω, a, hx, ch, eq⟩ := ok.chart_at hb
  rw [CoupledStages.HasStageBounds.surface.uses.theta] at eq
  rw [read, ← eq] at hj
  let g y := (c.loc y, c.angles (a (c.loc y)) (c.free y))
  refine (hj.comp (f := g) (c.pay h hb ch hx)).congr ?_
  have t := (h.loc z).reg.diff.continuousAt
  filter_upwards [t (ch.isOpen.mem_nhds hx), t (ok.open_W.mem_nhds hb)] with y hy hyb
  exact c.subst ch hy _ (hr.holdLeft hyb).ni (hl _ hyb)

end

/-! ## Cameras on ledger fields -/

abbrev room (m : X → X) := {w : X | ‖m w‖ ≤ 1}

omit [Scale] p [CoupledStages.StageGeometry] [Material.Farm]
  [CoupledStages.HasStageBounds] [Separated p] in
lemma prod_room {U V : Type} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (m : U → U) (n : V → V) :
    room (fun w : U × V => (m w.1, n w.2)) = room m ×ˢ room n := by
  ext; simp [room, Prod.norm_def]

lemma filed [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]
    (hx : Regular c.loc) (hw : Regular c.free)
    {L : MovingDomain.Ledger AsymptoticVector3} {f : Pt → Y}
    (hd : L.dom = L.clock.dom ×ˢ CoupledStages.banner.W)
    (ho : (Ledger.turn L EP.plan.da).OK)
    (ht : CoupledStages.banner.Tag L.dom f)
    (hf : MovingDomain.HasLineExtensionBound (Ledger.turn L EP.plan.da) f)
    {M : MovingDomain.Ledger X} (hm : M.OK) (e : M.clock = L.clock)
    (h : ∀ t ∈ L.clock.dom, c.Tight (room (M.cap t)) (room (L.cap t)))
    (hb : ∀ q ∈ M.dom, c.loc q.2 ∈ CoupledStages.banner.W) :
    MovingDomain.HasLineExtensionBound M.sheet (fun q => f (q.1, c.read q.2)) := by
  obtain ⟨A, hf⟩ := hf
  have hr := hf.reg ho.sheet
  have mem {t x} (h : t ∈ M.clock.dom) (g : x ∈ CoupledStages.banner.W) : (t, x) ∈ L.dom := by
    rw [hd, ← e]; exact ⟨h, g⟩
  have get q (hq : q ∈ M.dom) := mem (hm.time hq) (hb _ hq)
  have reg : RegularOn (fun q => f (q.1, c.read q.2)) M.dom := by
    let d : Camera (𝓡 × X) :=
      ⟨c.playP, c.offset, c.loc ∘ Prod.snd, c.free ∘ Prod.snd⟩

    exact d.regular hm.open_dom (hx.comp RegularOn.id.snd (fun _ _ => trivial))
      (hw.comp RegularOn.id.snd (fun _ _ => trivial))
      (fun _ => hb _) (f := fun z => f (z.1.1, c.loc z.1.2, z.2))
      (hr.comp (RegularOn.id.fst.fst.prod ((hx.comp RegularOn.id.fst.snd (fun _ _ => trivial)).prod
        RegularOn.id.snd)) (fun _ hz => get _ hz.1))
      (fun _ hz => ht.loops _ _ (get _ hz))
  refine ⟨A, LineExtensionBound.of_slice hm hf.nonneg reg.ni ?_ ?_⟩
  · intro t htt
    refine ⟨A, LineExtensionBound.slice_of_cjet hm htt hf.nonneg
      (reg.comp ((RegularOn.const t).prod .id) (fun _ hz => hz)) ?_⟩
    intro z hz
    have tt := e ▸ htt
    refine c.jet (h t tt) (hb (t, z) hz) (f := fun w => f (t, w))
      (hr.comp ((RegularOn.const t).prod .id) (fun _ hw => mem htt hw.1))
      (fun _ hy => ht.loops t _ (mem htt hy)) ?_
    rw [show room (L.cap t) ×ˢ fast = room ((Ledger.turn L EP.plan.da).cap t) from
      (prod_room _ _).symm]
    exact (hf.slice ho tt).cjet_slice ho tt (get (t, z) hz)
  · intro q hq w hw
    rw [e] at hw
    exact hf.timely ho (q.1, c.read q.2) (get q hq) w hw

end Camera

/-! ## Instantiation -/

namespace Camera

lemma tight_cut (playP) (ξ) {Γ Δ : Set AsymptoticVector3} (h0 : 0 ∈ Γ)
    (h : Γ ⊆ Δ ∩ aperture playP) :
    (cut playP ξ).Tight Γ Δ where
  loc _ := PositiveOrderJetBound.id (h h0) h
  free _ := PositiveOrderJetBound.const _ (by simp [narrow])

lemma tight_yaw {Γ Δ : Set AsymptoticVector3} (h0 : 0 ∈ Γ) (h : Γ ⊆ Δ ∩ aperture false) :
    yaw.Tight (Γ ×ˢ narrow) Δ where
  loc _ := positiveOrderJetBound_fst (h h0) (fun _ hw => h hw.1)
  free _ := positiveOrderJetBound_snd (by simp [narrow]) (fun _ hw => hw.2)

abbrev node (playP : Bool) := if playP then full else roundE

lemma cut_agree (playP) (ξ) (x) :
    Agree (node playP) (EP.plan.theta x + ξ) ((cut playP ξ).read x).2 := by
  cases playP
  · exact .atE (fun _ => rfl)
  · rintro (_ | _) _ <;> rfl

end Camera

/-! ## Static widths and projection -/

namespace Project

open Camera

lemma shift (z : Banner.Z KP) (k) (t : 𝓡) :
    projectZ (z + t • Banner.e k) = projectZ z + t • Banner.e (.inr k) := by
  simp [projectZ, Banner.e, projectAngles_add]
  funext i
  cases i <;> simp [pAngles, Pi.single_apply]

lemma map_e (z : Banner.Z KP) (k) :
    projectZ (z + Banner.e k) = projectZ z + Banner.e (.inr k) := by
  simpa using shift z k 1

section
variable [CoupledStages.StageGeometry] [RP.BannerID]

lemma mem [CoupledStages.Coupled] {z} (hz : z ∈ RP.banner.S) : projectZ z ∈ CoupledStages.banner.S :=
  ⟨CoupledStages.Coupled.paired.space ▸ hz.1, trivial⟩

lemma gated [CoupledStages.Coupled] {f} (h : CoupledStages.banner.Gated f) :
    RP.banner.Gated (f ∘ projectZ) := by
  intro z hz i a g
  have e := h _ (mem hz) _ _ (CoupledStages.Coupled.paired.gate hz g)
  simpa [projectZ, projectAngles_add] using e

end

variable [CoupledStages.StageGeometry]

omit p in
lemma loops {f} (h : CoupledStages.banner.Nice f) (x) (hx : x ∈ CoupledStages.banner.W) (θ) (k) :
    f (x, θ + Pi.single k 1) = f (x, θ) := by
  simpa [Banner.e] using h.loops k (x, θ) ⟨hx, trivial⟩

variable [Material.Farm] [CoupledStages.HasStageBounds]

lemma source_dirs : CoupledStages.banner.dirs = CoupledStages.banner.xdirs ×ˢ fast := by
  unfold fast
  rw [← CoupledStages.HasStageBounds.surface.uses.da]
  exact prod_room _ _

lemma aperture_subset [Separated p] (playP) : aperture playP ⊆ CoupledStages.banner.xdirs := by
  intro x hx
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  change ‖CoupledStages.banner.dx i * x i‖ ≤ 1
  have hd := (CoupledStages.HasStageBounds.facts.dx i).2
  change ‖x‖ ≤ (bill playP)⁻¹ at hx
  trop [bill_ge playP, hd, hx, norm_le_pi_norm x i]

variable [RP.BannerID] [RP.Ink]

lemma early {f i} (h : CoupledStages.banner.Early (EP.pNode i) f) :
    RP.banner.Early i (f ∘ projectZ) := by
  intro x hx θ φ eq
  rw [RP.Ink.W, ← CoupledStages.HasStageBounds.W] at hx
  rw [RP.Ink.surface.uses.slot] at eq
  apply h x hx
  rw [CoupledStages.HasStageBounds.surface.uses.slot]
  exact Agree.atYaw (fun _ => rfl) eq

variable [Separated p]

lemma static : yaw.Tight RP.banner.dirs CoupledStages.banner.xdirs := by
  have dirs : RP.banner.dirs = RP.banner.xdirs ×ˢ narrow := by
    unfold narrow
    rw [← RP.Ink.surface.uses.da]
    exact prod_room _ _
  rw [dirs]
  refine tight_yaw (by simp [Banner.xdirs]) ?_
  refine (show RP.banner.xdirs ⊆ aperture false from ?_).trans
    (subset_inter (aperture_subset _) Subset.rfl)
  intro x hx
  refine Banner.xdirs_le (Real.exp_pos _) (fun i => ?_) hx
  trop [(RP.Ink.facts.dx i).1]

lemma nice [CoupledStages.Coupled] {f} (h : CoupledStages.banner.Nice f) :
    RP.banner.Nice (f ∘ projectZ) where
  reg := by
    rw [← read_yaw]
    exact yaw.regular (RP.Ink.facts.ok.open_W.prod isOpen_univ) RegularOn.id.fst RegularOn.id.snd
      (fun _ hz => (mem hz).1) (f := fun z => f (z.1.1, z.2))
      (h.reg.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ hz => mem hz.1))
      (fun _ hz => loops h _ (mem hz).1)
  loops k z hz := by
    rw [Function.comp_apply, map_e]
    exact h.loops _ _ (mem hz)
  jet := by
    obtain ⟨A, hj⟩ := h.jet
    refine ⟨A, fun z hz => ?_⟩
    rw [← read_yaw]
    refine yaw.jet static (mem hz).1 h.reg (loops h) ?_
    rw [read_yaw, ← source_dirs]
    exact hj _ (mem hz)

end Project

/-! ## Asking for the shows

After E substitution the E prefix of the total launch potential
is treated as a new slow seed. For P the remaining voices are
re-used, projecting them through the same camera. All the launch
tests follow, *before* projecting any motions. We then transport the fields
of the motions themselves with the same camera, on all paths.
-/

open Camera

omit p in
lemma ground_nice {I : Type} [Fintype I] [DecidableEq I]
    {J} {b : Banner I J} {seed S d r cost} (h : Ground S d r cost seed)
    (hd : 0 < d) (hr : 0 < r) (u : ∀ i, tariffRate d r i ≤ ‖b.dx i‖) :
    b.Nice (fun z => seed z.1) :=
  Banner.nice_label (h.reg.mono (subset_univ _))
    ⟨_, fun x _ => (h.jet x).mono_set (fun _ => cap_widths hd hr u)⟩

variable [Material.Farm]

lemma held [CoupledStages.StageGeometry] [BufferedCylinder.Day] [BufferedCylinder.Hall]
    [ReferenceMotion.Plate] [LaunchLabels.Address] [BufferedCylinder.Signal] [Repinning.Base]
    [Return.Baseline] {L s n} (a : Staged L CoupledStages.banner n s) (ξ) :
    Holds (yard L.edge) (LayerMatching.potential CoupledStages.banner n s.c ξ) :=
  LaunchedMotion.tight ((a.journey ξ).tour le_rfl) (a.journey ξ).holds

section Queries
variable [CoupledStages.StageGeometry]

section Mark

/-! ## The prefix chord through a camera cut -/

variable [CoupledStages.HasStageBounds] {s : Show}

abbrev note (s : Show) (n) := CoupledStages.banner.chord s.c.m n

abbrev line (s : Show) (n) (ξ : Ang) :=
  fun x => note s n (x, CoupledStages.banner.theta x + ξ)

lemma line_regular {n} (v : CoupledStages.banner.Voices s.c.m n) (ξ) :
    Regular (line s n ξ) :=
  v.slice_regular CoupledStages.HasStageBounds.facts.ok
    CoupledStages.HasStageBounds.surface.annulus.region
    CoupledStages.HasStageBounds.surface.annulus.inset _

lemma note_eq {n} (v : CoupledStages.banner.Voices s.c.m n)
    (x) {θ φ} (e : Agree n θ φ) : note s n (x, θ) = note s n (x, φ) := by
  by_cases hx : x ∈ CoupledStages.banner.W
  · exact (v.tone CoupledStages.HasStageBounds.facts.ok).early x hx θ φ
      (by rw [CoupledStages.HasStageBounds.surface.uses.slot]; exact e)
  · exact (Banner.chord_off _ _ (fun h => hx h.1)).trans
      (Banner.chord_off _ _ (fun h => hx h.1)).symm

lemma throughP (v : CoupledStages.banner.Voices s.c.m roundE) (ξ) :
    LayerMatching.potential CoupledStages.banner roundE s.c (pAngles ξ) = s.seed := by
  funext x
  refine congrArg (s.c.π x + ·) (note_eq v x ?_)
  exact .atE (fun _ => rfl)

variable [Separated p]

lemma line_jet (playP : Bool) (h : CoupledStages.banner.Loud s.c.m (node playP) (pr 404)) (ξ x) :
    JetBound (aperture playP) (line s (node playP) ξ) x (pr 414) := by
  by_cases hx : x ∈ CoupledStages.banner.W
  · have nice := h.voices.nice CoupledStages.HasStageBounds.facts.ok
    have e : line s (node playP) ξ = note s (node playP) ∘ (cut playP ξ).read :=
      funext fun y => note_eq h.voices y (by
        rw [CoupledStages.HasStageBounds.surface.uses.theta]
        exact cut_agree playP ξ y)
    rw [e]
    refine (cut playP ξ).jet (tight_cut _ _ ?_ (subset_inter (Project.aperture_subset playP)
      Subset.rfl)) hx nice.reg (Project.loops nice) ?_
    · exact show ‖(0 : AsymptoticVector3)‖ ≤ _ from by trop [bill_ge playP]
    rw [← Project.source_dirs]
    exact nice.cjet CoupledStages.HasStageBounds.facts.ok
      (fun z _ => h.chord_bound (Real.exp_pos _).le (fun i _ => by
        rw [CoupledStages.HasStageBounds.surface.uses.ell]
        change ‖EP.terms.ell _‖ * _ ≤ _
        rw [EP.norm_ell]
        trop [EP.rungs i.castSucc]) z)
      ⟨hx, trivial⟩
  · exact ((JetBound.const _).mono (by simp [(Real.exp_pos _).le])).congr
      (h.voices.section_zero CoupledStages.HasStageBounds.surface.annulus.inset hx ξ)

variable [ReferenceMotion.Plate] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [JoinedLayer.Page] [LaunchLabels.Address] [Plate.OnScreen]

abbrev h₀ (playP : Bool) := if playP then pr 484 else pr 435
abbrev d₀ (playP : Bool) := if playP then Real.sqrt (pr 484) else pr 437

lemma ground (playP : Bool) (h : CoupledStages.banner.Loud s.c.m (node playP) (pr 404))
    (g : Ground PortEnvironment.shelf (Real.sqrt (pr 412)) H (pr 414) s.c.π) (ξ) :
    Ground PortEnvironment.shelf (d₀ playP) (h₀ playP) (h₀ playP)
      (LayerMatching.potential CoupledStages.banner (node playP) s.c ξ) where
  reg := g.reg.add (line_regular h.voices ξ)
  supp := by
    have sub : CoupledStages.banner.W ⊆ PortEnvironment.shelf := by
      rw [CoupledStages.HasStageBounds.W]
      exact PortEnvironment.Shelf.yard8
    intro x ne
    by_contra hx
    have h₁ : s.c.π x = 0 := not_ne_iff.mp (fun nz => hx (g.supp nz))
    have h₂ : line s (node playP) ξ x = 0 := Banner.chord_off _ _ (fun h => hx (sub h.1))
    exact ne (by change s.c.π x + line _ _ _ x = _; rw [h₁, h₂, add_zero])
  jet x := by
    let Γ := WaveMatch.widths (d₀ playP) (h₀ playP)
    have a : Γ ⊆ WaveMatch.widths (Real.sqrt (pr 412)) H :=
      widths_antitone (by positivity) (by positivity) (by unfold d₀; split <;> trop)
        (by unfold h₀; split <;> trop)
    have b : Γ ⊆ aperture playP := by
      intro v hv
      exact mem_closedBall_zero_iff.mp (widths_ball (by trop [bill_ge playP])
        (by unfold bill h₀; split <;> trop) (by unfold bill d₀; split <;> trop) hv)
    exact (((g.jet x).mono_set a).add ((line_jet playP h ξ x).mono_set b)).mono (by
      rw [max_self]; unfold h₀; split <;> trop)

end Mark

/-! ## The new cast -/

section New

omit [CoupledStages.StageGeometry] [Material.Farm] in
lemma fold (f) (l : List KP) (z) :
    l.foldr Banner.avgOne (f ∘ projectZ) z =
      (l.map Sum.inr).foldr Banner.avgOne f (projectZ z) := by
  induction l generalizing z with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldr, Banner.avgOne, List.map_cons]
    exact congrArg (Analysis.AsymptoticField.intervalIntegral 0 1)
      (funext fun _ => by rw [ih, Project.shift])

variable [RP.BannerID] [CoupledStages.Coupled]

omit [Material.Farm] in
lemma perm (i : PS) :
    ((RP.banner.angles i).toList.map Sum.inr).Perm (CoupledStages.banner.angles (embP i)).toList := by
  refine (List.perm_ext_iff_of_nodup
    (List.Nodup.map Sum.inr_injective (Finset.nodup_toList _)) (Finset.nodup_toList _)).mpr ?_
  simp only [Banner.angles, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, CoupledStages.Coupled.paired.ep.uses.slot,
      CoupledStages.Coupled.paired.rp.uses.slot]
  rintro (k | k)
  · change _ ↔ embE (E.slot k) = embP i
    simp
    apply ne_of_lt
    exact Fin.mk_lt_mk.mpr ((E.slot k).isLt.trans_le (Nat.le_add_right 11 i.val))
  · change _ ↔ embP (P.slot k) = embP i
    simp [embP, Fin.ext_iff]
    rfl

variable {s : Show}

omit [Material.Farm] in
lemma extend (s : Show) (z) (j : Node 5) :
    CoupledStages.banner.total s.c.π s.c.m (EP.pNode j) (projectZ z) =
      CoupledStages.banner.total s.c.π s.c.m roundE (projectZ z) + RP.banner.chord s.mP j z := by
  induction j using Fin.induction with
  | zero => rw [Banner.chord_zero, Pi.zero_apply, add_zero]
  | succ i ih =>
    by_cases hz : z ∈ RP.banner.S
    · simp only [Banner.total] at ih ⊢
      rw [← EP.succ_embP, Banner.chord_succ _ _ (Project.mem hz), EP.node_embP,
        ← add_assoc, ih, Banner.chord_succ _ _ hz, add_assoc,
        CoupledStages.Coupled.paired.ep.uses.ell, CoupledStages.Coupled.paired.rp.uses.ell]
      change _ + (_ + EP.terms.ell _ * _) = _
      rw [EP.ell_P]
      rfl
    · have hn : projectZ z ∉ CoupledStages.banner.S :=
        fun h => hz ⟨CoupledStages.Coupled.paired.space.symm ▸ h.1, trivial⟩
      rw [Banner.total, Banner.total, Banner.chord_off _ _ hn, Banner.chord_off _ _ hn,
        Banner.chord_off _ _ hz, add_zero, add_zero]

variable [CoupledStages.HasStageBounds]

lemma recast (v : CoupledStages.banner.Voices s.c.m roundE) (ξ) :
    s.mint ξ = LayerMatching.potential RP.banner through s.castP ξ := by
  funext x
  let z := (x, RP.banner.theta x + ξ)
  have e : (x, CoupledStages.banner.theta x + pAngles ξ) = projectZ z :=
    Prod.ext rfl (CoupledStages.Coupled.paired.theta x ξ).symm
  rw [Show.mint, LayerMatching.potential, e, show full = EP.pNode through from rfl,
    extend, ← e, ← LayerMatching.potential, throughP v]
  rfl

variable [RP.Ink] [Separated p]

lemma voice {f i} (h : CoupledStages.banner.Voice (embP i) f) :
    RP.banner.Voice i (f ∘ projectZ) where
  toNice := Project.nice h.toNice
  gated := Project.gated h.gated
  early := Project.early h.early
  compact z hz hx := h.compact _ (Project.mem hz) fun hb => hx (by
    rw [CoupledStages.HasStageBounds.core] at hb
    rw [RP.Ink.core]
    exact yard_mono (by norm_num : (6.28:ℝ) ≤ 7) hb)
  mean z hz := by
    rw [Banner.avg, fold]
    exact (Banner.foldr_avgOne_perm h.reg.ni (perm i) (Project.mem hz)).trans
      (h.mean _ (Project.mem hz))

lemma loud (h : CoupledStages.banner.Loud s.c.m full (pr 404)) :
    RP.banner.Loud s.mP through (pr 404) where
  nonneg := h.nonneg
  voices _ _ := voice (h.voices _ (Fin.castSucc_lt_last _))
  bound _ _ _ hz := h.bound _ (Fin.castSucc_lt_last _) _ (Project.mem hz)

end New

end Queries

lemma tag [BufferedCylinder.Day] [BufferedCylinder.Hall] [RP.BannerID]
    [CoupledStages.StageGeometry] [CoupledStages.Coupled] [RP.Ink]
    {s : Show} {i} (h : CoupledStages.banner.Tag (floor i) (s.Y i)) :
    RP.banner.Tag (floor i) (s.YP i) where
  loops t x hx θ k := by
    have e := congrArg Prod.snd (Project.map_e (x, θ) k)
    simp [projectZ, Banner.e] at e
    change s.Y _ (_, _, projectAngles _ _) = _
    rw [e]
    exact h.loops t x hx _ _
  gate t x hx θ j u g := by
    have hw : x ∈ RP.banner.W := by rw [RP.Ink.W]; exact hx.2
    change s.Y _ (_, _, projectAngles _ _) = _
    rw [projectAngles_add]
    exact h.gate _ _ hx _ _ _ (CoupledStages.Coupled.paired.gate (z := (x, θ)) ⟨hw, trivial⟩ g)

/-! ## Yawing the ledger -/

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

abbrev rate (playP : Bool) := if playP then pr 485 else pr 431

abbrev src (L : Chair) (i) := shutter L i H (fun t => Z * d₁ i t ^ 3)
abbrev dst (L : Chair) (i playP) := seat (rate playP) L i

lemma dom [CoupledStages.StageGeometry] [CoupledStages.HasStageBounds] (L i) :
    (src L i).dom = (src L i).clock.dom ×ˢ CoupledStages.banner.W := by
  rw [CoupledStages.HasStageBounds.W]; rfl

variable [Separated p]

/-- Seat directions fit in the old widths and pay for the phase substitution. -/
lemma paid [Depth₁] (L i playP t) :
    let Γ := room ((dst L i playP).cap t)
    0 ∈ Γ ∧ Γ ⊆ room ((src L i).cap t) ∩ aperture playP := by
  let r := rate playP
  have d : 1 ≤ d₁ i t := Depth₁.gear.one_le _
  have ge := bill_ge playP
  have hi : bill playP ≤ r := by unfold r rate bill; split <;> trop
  have lo : pr 431 ≤ r := ge.trans hi
  have more : r ≤ r * d₁ i t ^ 3 := by trop [d, lo]
  constructor
  · change ‖StressInverse.cap _ _ 0‖ ≤ 1
    rw [(StressInverse.cap_linear ..).map_zero, norm_zero]; exact zero_le_one
  intro x hx
  exact ⟨(StressInverse.cap_mono_both (by positivity) (by trop [d]) more (by trop [lo])
    (by trop [d, lo]) x).trans hx,
    ((StressInverse.cap_le (by trop [lo]) more).mp hx).1.trans (by trop [ge, hi])⟩

variable [Encore] [Act] [GridOK] [Theatre]

lemma ok (L) {i} (hi : i ≤ nodeN) (playP) : (dst L i playP).OK :=
  Theatre.cubic L (hi.trans GridOK.n.lt.le) (by unfold rate; split <;> trop) le_rfl

variable [CoupledStages.StageGeometry] [CoupledStages.HasStageBounds] [Depth₁]
variable [ReferenceMotion.Plate] [LaunchLabels.Address]
  [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline] {s : Show}

lemma view {L} {playP} (a : Staged L CoupledStages.banner (node playP) s) :
    View (rate playP) L s where
  seat_ok hi := ok L hi playP
  sectionFiled {i} hi ξ :=
    ((cut playP ξ).filed RegularOn.id (.const _) (dom L i)
      (Theatre.row L hi) (a.tag hi) (a.filed hi) (ok L hi playP) rfl
      (fun t _ => let h := paid L i playP t; tight_cut _ _ h.1 h.2)
      (by rw [CoupledStages.HasStageBounds.W]; exact fun _ hz => hz.2)).congr
      (fun q hq => a.blind hi _ _ hq _ _ (.inl (cut_agree playP ξ q.2)))

lemma aisle_hasLineExtensionBound (a : Staged duo CoupledStages.banner full s) {i} (hi : i ≤ nodeN) :
    MovingDomain.HasLineExtensionBound (aisle duo i) (s.YP i) := by
  unfold Show.YP project
  rw [← read_yaw]
  refine yaw.filed RegularOn.id.fst RegularOn.id.snd (dom duo i)
    (Theatre.row duo hi) (a.tag hi) (a.filed hi)
    (Ledger.OK.turn (ok duo hi false) (fun k => da_ne (.inr k))) rfl ?_ ?_
  · intro t _
    rw [show room ((aisle duo i).cap t)
      = room ((dst duo i false).cap t) ×ˢ narrow from prod_room _ _]
    have h := paid duo i false t
    exact tight_yaw h.1 h.2
  · rw [CoupledStages.HasStageBounds.W]; exact fun _ hz => hz.2

variable [RP.BannerID] [RP.Ink] [CoupledStages.Coupled]

/-! ## Both views -/

lemma result [JoinedLayer.Page] [Plate.OnScreen] [YardLaws] :
    Semiplay where
  theta := RP.Ink.surface.uses.theta
  ghost a := ⟨view (playP := false) a, ground false a.loud a.ground⟩
  duo {s} a := by
    have low := a.loud.mono (Fin.le_last roundE)
    have base := ground false low a.ground 0
    refine {
      toView := view (playP := true) a
      filed := aisle_hasLineExtensionBound a
      tag hi := tag (a.tag hi)
      base := base
      nice := by
        refine ground_nice base (by change 0 < pr 437; positivity)
          (by change 0 < pr 435; positivity) fun i => ?_
        rw [RP.Ink.surface.uses.dx]
        change tariffRate (pr 437) (pr 435) i ≤ ‖spatial 435 440 i‖
        rw [norm_spatial, tariffRate]
        split <;> trop
      holds := ?_
      ground := fun _ => ground true a.loud a.ground _
      holdsAt := fun _ => held a _
      launch := recast low.voices
      loud := loud a.loud
    }
    -- The new seed holds at the larger edge because the old
    -- seed does and E voices are sealed.
    refine a.holds.add ?_ a.ground.reg (line_regular low.voices 0)
    refine holds_closed ?_ (YardLaws.isClopen 6.28).isClosed
    intro x hx
    by_contra hy
    exact hx (low.voices.zero_off (by rw [CoupledStages.HasStageBounds.core]; exact hy))

end

public theorem semiplay :
    WStep (YardLaws Depth₁ GridOK Theatre Plate.OnScreen
           Return.Baseline Repinning.Base BufferedCylinder.Signal
           CoupledStages.HasStageBounds RP.Ink CoupledStages.Coupled) (: Semiplay) := by
  filter_upwards [eventually_isSeparated]
  intros
  exact result

/-! ## Ghost spin

At the static banner rates, even the seed is licensed. Compute
the spin symbol by differentiating (total chord + seed) in
curved calculus and slicing the symbol at start time.
-/

section

open SymbolAlgebra

variable [Scale] [p : Params] [Material.Farm]
  [CoupledStages.StageGeometry] [CoupledStages.HasStageBounds]

local notation "bₑ" => CoupledStages.banner
local notation "wₑ" => CoupledStages.banner.player

local notation "sₑ" => (CoupledStages.banner.score wₑ 1)

lemma realize {f} (u : (wₑ).Sym) (hu : (sₑ).stack.pref roundE u)
    (e : ∀ z ∈ (bₑ).S, f z = u ((wₑ).here ((wₑ).start, z))) :
    (bₑ).Ratchet (embP 0) f := by
  have ok := CoupledStages.HasStageBounds.facts.ok
  have fit := ok.fits
  refine ⟨(fit.slice u (fun _ => le_rfl) fit.world.start).congr ok (fun _ => e _), ?_, ?_⟩

  · intro z hz i a g
    rw [e z hz, e (z.1, z.2+a) ⟨hz.1, trivial⟩]
    exact hu.2 _ (fit.start_mem hz) i a g
  · intro x hx θ φ he
    have hm (w) : (x, w) ∈ CoupledStages.banner.S := ⟨hx, trivial⟩
    rw [e _ (hm θ), e _ (hm φ)]
    exact fit.world.early_iff.mp hu.1 _ (fit.start_mem (hm φ)) θ he

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [ReferenceMotion.Plate]
  [LaunchLabels.Address] [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]

lemma feather {s} (a : Ghost bₑ s) (j) :
    (bₑ).Ratchet (embP 0) (fun z => s.spin z j) := by
  have ok := CoupledStages.HasStageBounds.facts.ok
  have fit := ok.fits
  have score := fit.score zero_lt_one
  let f := (bₑ).total s.c.π s.c.m roundE
  let g := (wₑ).printZ f
  have ch := a.loud.voices.tone ok
  have nice : (bₑ).Nice f := by
    refine Banner.Nice.add (ground_nice a.ground (by positivity) (by positivity) ?_) ch.toNice
    intro i
    rw [CoupledStages.HasStageBounds.surface.uses.dx]
    change tariffRate _ _ i ≤ ‖spatial 407 412 i‖
    rw [norm_spatial, tariffRate, Real.sq_sqrt (Real.exp_pos _).le]
  have pref : (sₑ).stack.pref roundE g :=
    ⟨(fit.early _ nice).mpr fun x hx θ φ he =>
        congrArg (s.c.π x + ·) (ch.early x hx θ φ he),
      (fit.gated _ nice).mpr fun z hz i u h =>
        congrArg (s.c.π z.1 + ·) (ch.gated z hz i u h)⟩
  let d i := (sₑ).phase.d i g
  have hp (i) : (sₑ).stack.pref roundE (d i) :=
    (score.phase.curved score.world i).pref score pref
  let eval i (z : Banner.Z K) := d i ((wₑ).here ((wₑ).start, z))
  have spin z (hz : z ∈ (bₑ).S) : s.spin z = ![eval 1 z, -eval 0 z, 0] := by
    let ξ := z.2 - EP.plan.theta z.1
    have cd (i) : dirDerivWithin univ (asymptoticUnitVec i)
      (LayerMatching.potential bₑ roundE s.c ξ) z.1 = eval i z := by
      refine (fit.section_dirDerivWithin nice 1 i hz.1 ξ).trans ?_
      rw [CoupledStages.HasStageBounds.surface.uses.theta,
        show EP.plan.theta z.1 + ξ = z.2 from add_sub_cancel ..]
    exact (spin_formula (LayerMatching.potential bₑ roundE s.c ξ) z.1).trans (by rw [cd, cd])
  fin_cases j
  · refine realize _ (hp 1) fun z hz => ?_
    rw [spin _ hz]
    rfl
  · refine realize _ (Score.pref_neg (hp 0)) fun z hz => ?_
    rw [spin _ hz, A.neg_apply]
    rfl
  · refine realize _ ((sₑ).pref_const _ 0) fun z hz => ?_
    rw [spin _ hz]
    rfl

variable [RP.BannerID] [RP.Ink] [CoupledStages.Coupled] [Separated p]

lemma replay : Playback := by
  have ratchet {i x} (h : (bₑ).Ratchet (embP i) x) : RP.banner.Ratchet i (x ∘ projectZ) :=
    ⟨Project.nice h.toNice, Project.gated h.gated, Project.early h.early⟩
  refine ⟨?_, ?_⟩
  · intro s a
    refine ⟨?_, feather a, fun j => ratchet (feather a j)⟩
    intro i hi t ht x hx θ
    let ξ := θ - EP.plan.theta x
    have scene : Geo.Fees.Scene ghost s := ⟨a, .inl rfl⟩
    exact scene.spin_eq hi ξ ht hx
  · intro i x h
    obtain ⟨r, hr, g⟩ := h.small
    exact ⟨ratchet h.toRatchet, r, hr, fun _ hz => g _ (Project.mem hz)⟩

end

public theorem playback :
    WStep (BufferedCylinder.Day BufferedCylinder.Hall LaunchLabels.Address
      ReferenceMotion.Plate Return.Baseline Repinning.Base BufferedCylinder.Signal
           CoupledStages.HasStageBounds RP.Ink CoupledStages.Coupled) (: Playback) := by
  filter_upwards [eventually_isSeparated]
  intros
  exact replay

end PressureFeedback.Playbill

end

end OAI.MathematicalPhysics.NavierStokes
