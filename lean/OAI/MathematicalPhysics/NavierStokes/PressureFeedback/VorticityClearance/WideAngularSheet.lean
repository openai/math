module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.BanderChart


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance
open Analysis.AsymptoticField MovingDomain NonlinearStack Set
open scoped FastCol Asymptotic.FastAngles


namespace Optical

variable [Scale]

-- Speed up the frequent binder.
abbrev FD (E : Type) [NormedAddCommGroup E] [NormedSpace 𝓡 E] :=
  FiniteDimensional 𝓡 E

variable [p : Params] [HarmonicTransfer.FarApart]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {b : Banner I J} {W : Set AsymptoticVector3} {Z : ℝ}

/-! ## Sheet geometry -/

abbrev dirs (I : Type) [Fintype I] (Z : ℝ) := step Z ×ˢ yaw I

/-- Measure a direction's cost by this anisotropic norm (norm after `charge`). -/
def charge (Z : ℝ) (v : Banner.Z I) : Banner.Z I :=
  (StressInverse.cap H Z v.1, Geo.rod angularRate • v.2)

omit [Scale] [HarmonicTransfer.FarApart] in
lemma hp : 0 < H := Real.exp_pos _
omit [Scale] [HarmonicTransfer.FarApart] in
lemma dp : 0 < angularRate := Real.exp_pos _

omit [DecidableEq I] [HarmonicTransfer.FarApart] in
lemma zero_yaw : (0 : Yaw I) ∈ yaw I :=
  show ‖_‖ < angularRate⁻¹ by rw [norm_zero]; exact inv_pos.mpr dp

omit [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma charge_linear : IsLinearMap 𝓡 (charge (I := I) Z) :=
  ⟨fun _ _ => Prod.ext ((StressInverse.cap_linear _ _).map_add ..) (smul_add ..),
    fun _ _ => Prod.ext ((StressInverse.cap_linear _ _).map_smul ..) (smul_comm ..)⟩

/-- Single-frame hypotheses of `Optics.lens`, named for method notation. -/
structure Frame (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ) : Prop where
  t : Ticket b
  w : Width b W Z

namespace Frame
variable (a : Frame b W Z)
include a

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma op : IsOpen W := a.w.region.isOpen
section

omit [Fintype I] [DecidableEq I]

lemma wide : H ≤ Z := by trop [a.w.tall]
lemma pos : 0 < Z := hp.trans_le a.wide

lemma zero_step : (0 : AsymptoticVector3) ∈ step Z :=
  ⟨by trop [], by simp [a.pos]⟩

end

section

omit [DecidableEq I]

lemma dirs_eq : dirs I Z = {v | ‖charge Z v‖ < 1} := by
  ext v
  change _ ∧ ‖v.2‖ < angularRate⁻¹ ↔ max ‖StressInverse.cap H Z v.1‖ ‖Geo.rod angularRate • v.2‖ < 1
  rw [max_lt_iff, StressInverse.cap_lt hp a.wide,
    norm_smul, Geo.norm_rod dp, ← lt_div_iff₀' dp, one_div]
  rfl

lemma closed_eq : seatDirs I Z = {v | ‖charge Z v‖ ≤ 1} := by
  ext v
  change _ ∧ ‖v.2‖ ≤ angularRate⁻¹ ↔ max ‖StressInverse.cap H Z v.1‖ ‖Geo.rod angularRate • v.2‖ ≤ 1
  rw [max_le_iff, StressInverse.cap_le hp a.wide,
    norm_smul, Geo.norm_rod dp, ← le_div_iff₀' dp, one_div]
  rfl

lemma desk_eq : desk I W Z = MovingDomain.plate (W ×ˢ univ)
    {v | ‖charge Z v‖ < 1} := by rw [← a.dirs_eq]; rfl

lemma sheet : (MovingDomain.plate (W ×ˢ univ) (dirs I Z)).OK := by
  rw [a.dirs_eq]
  apply MovingDomain.plate_ok_cap charge_linear
  intro x hx v hv
  have d : v ∈ dirs I Z := a.dirs_eq.symm ▸ hv
  exact ⟨a.w.move _ hx.1 _ d.1, trivial⟩

lemma dil : MovingDomain.Dilates (dirs I Z)
    (dirs I Z) := by rw [a.dirs_eq]; exact MovingDomain.cap_dilates charge_linear

end

end Frame

omit [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma in_closed : dirs I Z ⊆ seatDirs I Z :=
  fun _ d => ⟨⟨d.1.1.le, d.1.2.le⟩, (show ‖_‖ < angularRate⁻¹ from d.2).le⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FD E]

/-! ## Periods and the independent-angle lift -/

def Cycle (W : Set AsymptoticVector3) (g : Banner.Z I → E) : Prop :=
  ∀ x ∈ W, ∀ θ k, g (x, θ + Pi.single k 1) = g (x, θ)

/-- Full (hyperinteger) periods. -/
def Same (θ φ : Yaw I) : Prop := ∀ k, θ k - φ k ∈ cInt

namespace Same
variable {θ φ ψ : Yaw I}

section

omit p [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I]

lemma refl (θ : Yaw I) : Same θ θ := fun _ => by simp

lemma symm (h : Same θ φ) : Same φ θ := fun k => by simpa using cInt.neg_mem (h k)

lemma trans (h : Same θ φ) (i : Same φ ψ) : Same θ ψ :=
  fun k => by simpa using cInt.add_mem (h k) (i k)

end

omit p [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma add (h : Same θ φ) {x y : Yaw I} (i : Same x y) : Same (θ + x) (φ + y) := fun k => by
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact cInt.add_mem (h k) (i k)

omit p [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma sub (h : Same θ φ) {x y : Yaw I} (i : Same x y) : Same (θ - x) (φ - y) := fun k => by
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
  exact cInt.sub_mem (h k) (i k)

omit p [HarmonicTransfer.FarApart] in
lemma once (θ : Yaw I) (k) : Same (θ + Pi.single k 1) θ := by
  intro j
  by_cases e : j = k <;> simp [e]

end Same

omit p [HarmonicTransfer.FarApart] [FD E] in
lemma Cycle.same {g : Banner.Z I → E} (h : Cycle W g) (n : NearlyInternalOn g (W ×ˢ univ))
    {x : AsymptoticVector3} (hx : x ∈ W) {θ φ : Yaw I} (s : Same θ φ) : g (x, θ) = g (x, φ) :=
  Banner.lattice_eq (n.comp ((NearlyInternalOn.const x).prod .id)
    (fun _ _ => ⟨hx, trivial⟩)) (h x hx) s

omit p [HarmonicTransfer.FarApart] [FD E] in
/-- Undo phase shifts. Periods allow countable branch gluing.
Formulated also for extra parameters (even just NI). -/
lemma ni_unshift {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FD X]
    (t : b.OK) {x : X → AsymptoticVector3} (hn : NearlyInternal x) {D : Set X} (hd : MapsTo x D b.W)
    {θ} (nt : NearlyInternalOn θ D) (g : X → Yaw I → E)
    (hg : NearlyInternalOn (fun p => g p.1 p.2) (D ×ˢ univ))
    (loop : ∀ q ∈ D, ∀ σ k, g q (σ + Pi.single k 1 - b.theta (x q)) =
      g q (σ - b.theta (x q))) :
    NearlyInternalOn (fun p => g p (θ p - b.theta (x p))) D := by
  obtain ⟨d, cover, hc⟩ := t.charts
  apply niOn_of_cover (fun n => (hc n).1.preimage hn)
  · rw [← preimage_iUnion]
    exact fun _ hp => cover (hd hp)
  intro n
  obtain ⟨u, c⟩ := (hc n).2
  have m : MapsTo x (D ∩ x ⁻¹' d n) (d n ∩ b.W) := fun _ hp => ⟨hp.2, hd hp.1⟩
  have nu := c.reg.ni.comp (hn.mono (subset_univ _)) m
  refine (hg.comp (NearlyInternalOn.id.prod ((nt.mono inter_subset_left).sub nu))
    (fun _ hp => ⟨hp.1, trivial⟩)).congr fun p hp => ?_
  symm
  refine Banner.lattice_eq
    (hg.comp ((NearlyInternalOn.const p).prod .id) (fun _ _ => ⟨hp.1, trivial⟩)) ?_
    (fun k => by simpa using c.lattice _ (m hp) k)
  intro σ k
  simpa [add_sub_right_comm] using loop p hp.1 (σ + b.theta (x p)) k

namespace Frame
variable (a : Frame b W Z) {f : Field I E}
include a

/-! ## Basic calculus of good fields -/

omit [HarmonicTransfer.FarApart] [FD E] in
lemma seat_ni (loop : Cycle W (seat b f))
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (univ ×ˢ W)) :
    NearlyInternalOn (seat b f) (W ×ˢ univ) := by
  refine ni_unshift a.t.ok NearlyInternalOn.id.fst (fun _ hp => a.w.sub hp.1) NearlyInternalOn.id.snd
    (fun p σ => f σ p.1) ?_ (fun _ hp => loop _ hp.1)
  exact hn.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.fst)
    (fun _ hp => ⟨trivial, hp.1.1⟩)

lemma via_seat {A} (tag : b.TagSlice W (seat b f)) (r : RegularOn (seat b f) (W ×ˢ univ))
    (jet : ∀ z ∈ W ×ˢ univ, JetBound (dirs I Z) (seat b f) z A) :
    Good b W Z f :=
  ⟨tag, (MovingDomain.lineExtensionBound_plate_of_cjet a.sheet a.dil (le_max_left 0 A) r
    (fun z hz => (jet z hz).mono (le_max_right ..))).filed⟩

lemma seat_reg (h : Good b W Z f) : RegularOn (seat b f) (W ×ˢ univ) :=
  h.filed.reg a.sheet

lemma joint (h : Good b W Z f) : RegularOn (fun p => f p.1 p.2) (univ ×ˢ W) := by
  have r := (a.t.ok.reg_slice_iff a.op a.w.sub h.tag.loops).mpr (a.seat_reg h)
  simp only [slice_seat] at r
  exact r.comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ hp => ⟨hp.2, trivial⟩)

lemma reg (h : Good b W Z f) (σ) : RegularOn (f σ) W :=
  (a.joint h).comp ((RegularOn.const σ).prod .id) (fun _ hx => ⟨trivial, hx⟩)

lemma period (h : Good b W Z f) {x} (hx : x ∈ W) {θ φ} (s : Same θ φ) :
    seat b f (x, θ) = seat b f (x, φ) :=
  Cycle.same h.tag.loops (a.seat_reg h).ni hx s

lemma readout (h : Good b W Z f) {x} (hx : x ∈ W)
    {σ θ} (s : Same (b.theta x + σ) θ) : f σ x = seat b f (x, θ) := by
  simpa [seat] using a.period h hx s

lemma roundtrip (h : Good b W Z f) {x} (hx : x ∈ W)
    {σ τ} (s : Same σ τ) : f σ x = f τ x := by
  simpa [seat] using a.period h hx ((Same.refl (b.theta x)).add s)

lemma improve_lineExtensionBound (h : Good b W Z f) {A} (ha : 0 ≤ A)
    (hb : ∀ σ, ∀ x ∈ W, ‖f σ x‖ ≤ A) :
    MovingDomain.LineExtensionBound (desk I W Z) (seat b f) A :=
  h.filed.improve_plate a.sheet a.dil ha (fun _ hz => hb _ _ hz.1)

omit [DecidableEq I] in
lemma seatJet {g : Banner.Z I → E} {A} (h : MovingDomain.LineExtensionBound (desk I W Z) g A)
    {z} (hz : z ∈ W ×ˢ univ) : JetBound (seatDirs I Z) g z A := by
  rw [a.closed_eq]
  have s : (desk I W Z).OK := a.sheet
  rw [a.desk_eq] at h s
  exact h.cjet_cap s charge_linear hz

/-- Interval integration preserves goodness, given joint near-internality
and uniform amplitude bound; these can be checked on sections. -/
lemma integrate {l r} {g : 𝓡 → Field I E} {A : ℝ}
    (hn : NearlyInternalOn (fun p => g p.1 p.2.1 p.2.2) (uIcc l r ×ˢ (univ ×ˢ W)))
    (h : ∀ s ∈ uIcc l r, Good b W Z (g s))
    (hb : ∀ s ∈ uIcc l r, ∀ σ, ∀ x ∈ W, ‖g s σ x‖ ≤ A) :
    Good b W Z (fun σ x => intervalIntegral l r fun s => g s σ x) := by
  constructor
  · exact .of_flick fun _ hx _ _ hf =>
      intervalIntegral_congr fun s hs => (h s hs).tag.flick hx hf
  · apply LineExtensionBound.filed
    apply LineExtensionBound.ci (A := max 0 A) (f := fun z s => seat b (g s) z)
    · refine ni_unshift a.t.ok NearlyInternalOn.id.fst.fst
        (fun _ hp => a.w.sub hp.1.1) NearlyInternalOn.id.fst.snd
        (fun p σ => g p.2 σ p.1.1) ?_ (fun _ hp => (h _ hp.2).tag.loops _ hp.1.1)
      exact hn.comp (NearlyInternalOn.id.fst.snd.prod
        (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.fst.fst))
        (fun _ hp => ⟨hp.1.2, trivial, hp.1.1.1⟩)
    · exact fun s hs => a.improve_lineExtensionBound (h s hs) (le_max_left ..)
        (fun σ x hx => (hb s hs σ x hx).trans (le_max_right ..))

/-- The good class is closed in sup norm. -/
lemma approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Good b W Z g ∧ ∀ σ, ∀ x ∈ W, ‖f σ x - g σ x‖ ≤ ε) :
    Good b W Z f := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  constructor
  · apply Banner.TagSlice.of_approx
    intro ε he
    obtain ⟨g, hg, p⟩ := h ε he
    exact ⟨_, hg.tag, fun _ hz => p _ _ hz.1⟩
  · obtain ⟨g, hg, hfg⟩ := h 1 zero_lt_one
    obtain ⟨A, hA, u⟩ := hg.bound
    refine ⟨max 1 A, LineExtensionBound.of_approx ?_⟩
    intro ε he
    obtain ⟨v, hv, hfv⟩ := h (min ε 1) (by positivity)
    refine ⟨seat b v, (a.improve_lineExtensionBound hv (A := max 1 A) (by positivity) ?_).mono
      (le_add_of_nonneg_right he.le), fun _ hz => (hfv _ _ hz.1).trans (min_le_left ..)⟩
    intro σ x hx
    exact um_pass (um_symm (le_max_of_le_left ((hfv σ x hx).trans (min_le_right ..))))
      (um_pass (le_max_of_le_left (hfg σ x hx)) (le_max_of_le_right (u σ x hx)))

omit [DecidableEq I] in
lemma first (z) : PositiveOrderJetBound (dirs I Z) Prod.fst z (rowDirs Z) :=
  ((PositiveOrderJetBound.id (show (0 : Banner.Z I) ∈ dirs I Z from ⟨a.zero_step, zero_yaw⟩)
    Subset.rfl).mono in_closed).fst

lemma base {g : AsymptoticVector3 → E} {A} (r : RegularOn g W)
    (jet : ∀ x ∈ W, JetBound (rowDirs Z) g x A) :
    Good b W Z (fun _ => g) := by
  refine a.via_seat (A := A) (.base g) (r.comp RegularOn.id.fst (fun _ hp => hp.1)) ?_
  exact fun z hz => (jet _ hz.1).comp (a.first z)

end Frame

/-! ## Differentiation -/

omit p [HarmonicTransfer.FarApart] in
lemma hasLineExtensionBound_dirDerivWithin_var {X : Type}
    {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FD X]
    {S : MovingDomain.Sheet X} (s : S.OK) {f : X → E} (h : MovingDomain.HasLineExtensionBound S f)
      {v : X → X} (d : MovingDomain.HasLineExtensionBound S v) :
    MovingDomain.HasLineExtensionBound S (fun x => dirDerivWithin univ (v x) f x) := by
  let e := Module.finBasis 𝓡 X
  let m (j) := (d.clm (e.coord j).toContinuousLinearMap).loan.smul (h.cd s (e j)).loan
  refine (LineExtensionBound.sum_univ_jetMax m).filed.congr ?_
  intro x _
  simp only [dirDerivWithin_univ, ← map_smul, ← map_sum]
  exact congrArg _ (e.sum_repr (v x)).symm

namespace Frame
variable (a : Frame b W Z) {f : Field I E}
include a

lemma grad (k) : Good b W Z (fun _ => b.grad k) := by
  refine a.base ((a.t.ok.reg k).mono a.w.sub) (fun _ hx =>
    (a.t.pitch k _ (a.w.sub hx)).mono_set ?_)
  exact fun _ hv => mem_closedBall_zero_iff.mpr (hv.1.trans (by trop []))

/-- Section differentiation lifts to the variable vector field with
the angle chain-rule correction `tiltDir`. Consistency with the tag
uses that this correction depends only on space. -/
lemma deriv (h : Good b W Z f) (v) : Good b W Z (fun σ => dirDerivWithin univ v (f σ)) := by
  have he : EqOn (seat b (fun σ => dirDerivWithin univ v (f σ)))
      (fun z => dirDerivWithin univ (v, b.tiltDir z.1 v) (seat b f) z) (W ×ˢ univ) := by
    intro z hz
    change dirDerivWithin _ _ _ _ = _
    simpa only [slice_seat, add_sub_cancel, Prod.mk.eta] using
      a.t.ok.dirDerivWithin_slice a.op a.w.sub h.tag.loops (a.seat_reg h) hz.1
        (z.2 - b.theta z.1) v
  constructor
  · refine Banner.TagSlice.congr ?_ he
    exact .of_flick fun _ hx _ _ hf =>
      (h.tag.cd a.t.ok a.op a.w.sub _).flick hx hf
  · refine (hasLineExtensionBound_dirDerivWithin_var a.sheet h.filed ?_).congr he
    apply LineExtensionBound.filed
    unfold Banner.tiltDir
    have g (k) : MovingDomain.HasLineExtensionBound
      (MovingDomain.plate (W ×ˢ univ) (dirs I Z)) (fun z => b.grad k z.1) :=
      (a.grad k).filed
    jets [fun k => (g k).loan]

end Frame

/-! ## Carrying through time -/

/-- Sufficient hypotheses for closure under differentiation even before
choosing the vertical width. No phase compensation estimate is needed. -/
structure Projector (b : Banner I J) (L : MovingDomain.Ledger AsymptoticVector3) : Prop where
  ticket : Ticket b
  ledger : L.OK
  sub : L.dom ⊆ univ ×ˢ b.W
  narrow : ∀ t ∈ L.clock.dom, ∀ v, ‖L.cap t v‖ ≤ 1 → ‖v‖ ≤ (rate 310)⁻¹

namespace Projector
variable {L : MovingDomain.Ledger AsymptoticVector3} (u : Projector b L) {f : Reel I E}
include u

omit [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma turn : (Ledger.turn L b.da).OK := Ledger.OK.turn u.ledger (fun i => (u.ticket.ok.da i).ne')

omit [HarmonicTransfer.FarApart] in
lemma joint (h : Fresh b L f) :
    RegularOn (fun p => f p.1 p.2) (univ ×ˢ L.dom) := by
  have r := (u.ticket.ok.reg_sect_iff u.ledger.open_dom u.sub h.tag.loops).mpr
    (h.filed.reg u.turn.sheet)
  simp only [sect_roll] at r
  exact r.comp (RegularOn.id.snd.fst.prod (RegularOn.id.snd.snd.prod RegularOn.id.fst))
    (fun _ hp => hp.2)

omit [HarmonicTransfer.FarApart] in
lemma reg (h : Fresh b L f) (σ) : RegularOn (f σ) L.dom :=
  (u.joint h).comp ((RegularOn.const σ).prod .id) (fun _ hp => ⟨trivial, hp⟩)

omit [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma grad (k) : MovingDomain.HasLineExtensionBound
    (Ledger.turn L b.da).sheet (fun p => b.grad k p.2.1) := by
  have bnd : 0 ≤ rate 390 / length b (b.slot k) := by trop [u.ticket.long (b.slot k)]
  have R : RegularOn (fun p => b.grad k p.2) L.dom :=
    (u.ticket.ok.reg k).comp RegularOn.id.snd (fun _ hp => (u.sub hp).2)
  apply LineExtensionBound.filed
  apply LineExtensionBound.comp (hφ := Ledger.aspect L b.da) (g := fun p => b.grad k p.2)
  refine .of_slice u.ledger bnd R.ni ?_ ?_
  · intro t ht
    apply LineExtensionBound.filed
    exact LineExtensionBound.slice_of_cjet u.ledger ht bnd ((u.ticket.ok.reg k).mono
      (fun _ hx => (u.sub hx).2)) (fun _ hx =>
        (u.ticket.pitch k _ (u.sub hx).2).mono_set
          (fun v hv => mem_closedBall_zero_iff.mpr (u.narrow t ht v hv)))
  · intro p hp w hw
    exact (LineExtensionBound.const MovingDomain.solo _).mono
      ((u.ticket.pitch k _ (u.sub hp).2).bound [] (by simp))

omit [HarmonicTransfer.FarApart] in
lemma deriv (h : Fresh b L f) (v) : Fresh b L (fun σ => dirDerivWithin univ v (f σ)) := by
  have he : EqOn (roll b (fun σ => dirDerivWithin univ v (f σ)))
      (fun p => dirDerivWithin univ (v.1, v.2, b.tiltDir p.2.1 v.2) (roll b f) p)
        (Ledger.turn L b.da).dom := by
    intro p hp
    change dirDerivWithin _ _ _ _ = _
    simpa only [sect_roll, add_sub_cancel, Prod.mk.eta] using
      u.ticket.ok.dirDerivWithin_sect u.ledger.open_dom u.sub h.tag.loops
        (h.filed.reg u.turn.sheet) hp (p.2.2 - b.theta p.2.1) v
  constructor
  · refine Banner.Tag.congr ?_ he
    apply Banner.Tag.of_flick
    intro t x hx θ τ hf
    exact (h.tag.cd u.ticket.ok u.ledger.open_dom u.sub _).flick hx hf
  · refine (hasLineExtensionBound_dirDerivWithin_var u.turn.sheet h.filed ?_).congr he
    apply LineExtensionBound.filed
    unfold Banner.tiltDir
    jets [fun k => (u.grad k).loan]

omit [HarmonicTransfer.FarApart] in
lemma build {A}
    (n : NearlyInternalOn (fun p => f p.1 p.2) (univ ×ˢ L.dom)) (tag : b.Tag L.dom (roll b f))
    (pay : ∀ σ, MovingDomain.Timely L (f σ) A)
    (space : ∀ t ∈ L.clock.dom,
      MovingDomain.HasLineExtensionBound ((Ledger.turn L b.da).slice t) (seat b (still f t))) :
    Fresh b L f := by
  refine ⟨tag, LineExtensionBound.filed
    (LineExtensionBound.of_slice u.turn (le_max_left 0 A) ?_ space ?_)⟩
  · refine ni_unshift u.ticket.ok NearlyInternalOn.id.snd.fst
      (fun _ hp => (u.sub hp).2) NearlyInternalOn.id.snd.snd
      (fun p σ => f σ (p.1, p.2.1)) ?_ (fun _ hp => tag.loops _ _ hp)
    exact n.comp (NearlyInternalOn.id.snd.prod
      (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.fst.snd.fst))
      (fun _ hp => ⟨trivial, hp.1⟩)
  · intro p hp w hw
    exact (pay (p.2.2 - b.theta p.2.1) _ hp _ hw).mono (le_max_right ..)

end Projector

end Optical

namespace Emulsion.OK
open Optical

variable [Scale] [p : Params] [HarmonicTransfer.FarApart]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FD E]

variable {e : Emulsion} (u : e.OK b) {f : Reel I E}
include u

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma frame {t} (ht : t ∈ e.c.dom) : Frame b e.W (e.Z t) :=
  ⟨u.ticket, u.width _ ht⟩

omit [DecidableEq I] [HarmonicTransfer.FarApart] in
lemma yaw_iff (v : Yaw I) : ‖b.da * v‖ < 1 ↔ v ∈ VorticityClearance.yaw I := by
  rw [pi_norm_lt_iff zero_lt_one]
  change _ ↔ ‖v‖ < angularRate⁻¹
  rw [pi_norm_lt_iff (inv_pos.mpr dp)]
  simp only [Pi.mul_apply, norm_mul, u.yaw, ← lt_div_iff₀' dp, one_div]

omit [DecidableEq I] in
/-- The time slice of the turned ledger is exactly our desk. -/
lemma slice_eq {t} (ht : t ∈ e.c.dom) :
    (Ledger.turn e.L b.da).slice t = desk I e.W (e.Z t) := by
  have dom : {v | (t, v) ∈ (Ledger.turn e.L b.da).dom} = e.W ×ˢ univ :=
    Set.ext fun _ => ⟨fun h => ⟨h.2, trivial⟩, fun h => ⟨ht, h.1⟩⟩
  have dirsEq : {v | ‖(Ledger.turn e.L b.da).cap t v‖ < 1} = dirs I (e.Z t) := by
    ext v
    change v ∈ (Ledger.pet (Ledger.turn e.L b.da)) t ↔ _
    rw [Ledger.mem_pet_turn, u.yaw_iff]
    exact and_congr (StressInverse.cap_lt hp (u.frame ht).wide) Iff.rfl
  rw [Ledger.slice, dom, dirsEq]
  rfl

omit [Fintype I] [DecidableEq I] [HarmonicTransfer.FarApart] in
lemma page_ok {r} (l : H ≤ r) (h : r ≤ rate 485) : (e.page r).OK := by
  have rp := hp.trans_le l
  have leZ {t} (ht : t ∈ e.c.dom) : r ≤ e.Z t := h.trans (u.width _ ht).tall
  obtain ⟨C, hC⟩ := u.upper
  refine StressInverse.ledger_ok rp (fun t ht => ⟨leZ ht, hC t ht⟩) u.clock (fun h => h.1) u.same ?_
  intro p q hp hs
  refine ⟨u.clock.mem hp.1 hs.1, ?_⟩
  obtain ⟨h₁, h₂⟩ := (StressInverse.cap_lt rp (leZ hp.1)).mp hs.2
  simpa using (u.width _ hp.1).move _ hp.2 (q.2 - p.2)
    ⟨h₁.trans_le (inv_anti₀ (Real.exp_pos _) l), h₂⟩

omit [Fintype I] [DecidableEq I] in
lemma proj : Projector b e.L where
  ticket := u.ticket
  ledger := u.page_ok le_rfl (by trop [])
  sub _ h := ⟨trivial, (u.width _ h.1).sub h.2⟩
  narrow _ ht _ hv :=
    ((StressInverse.cap_le hp (u.frame ht).wide).mp hv).1.trans (by trop [])

omit [Fintype I] [DecidableEq I] in
lemma lines : e.lines.OK := u.page_ok (by trop []) le_rfl

-- Fresh/differentiable rollout from frame-by-frame tests plus time tests.
omit [ModelVectorSpace E E₀] [FD E] in
lemma good (h : Fresh b e.L f) (t) (ht : t ∈ e.c.dom) :
    Good b e.W (e.Z t) (still f t) := by
  refine ⟨h.tag.at_time t (fun _ hx => ⟨ht, hx⟩), ?_⟩
  rw [← u.slice_eq ht]
  exact h.filed.slice u.proj.turn ht

lemma build {A}
    (n : NearlyInternalOn (fun p => f p.1 p.2) (univ ×ˢ e.L.dom))
    (pay : ∀ σ, MovingDomain.Timely e.L (f σ) A)
    (h : ∀ t ∈ e.c.dom, Good b e.W (e.Z t) (still f t)) :
    Fresh b e.L f := by
  refine u.proj.build n ?_ pay ?_
  · exact .of_flick fun t _ hp _ _ => (h t hp.1).tag.flick hp.2
  · intro t ht
    rw [u.slice_eq ht]
    exact (h t ht).filed

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] u in
lemma base {g} (h : MovingDomain.HasLineExtensionBound e.L g) : Fresh b e.L (fun _ => g : Reel I E) :=
  ⟨.base g, h.comp (Ledger.aspect e.L b.da)⟩

lemma stills {g : Field I E} (h : ∀ t ∈ e.c.dom, Good b e.W (e.Z t) g) :
    Fresh b e.L (fun σ p => g σ p.2) := by
  by_cases ne : e.c.dom.Nonempty
  · obtain ⟨t, ht⟩ := ne
    obtain ⟨A, _, hb⟩ := (h t ht).bound
    refine u.build (A := A) (((u.frame ht).joint (h t ht)).ni.comp
      (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd)
      (fun _ hp => ⟨trivial, hp.2.2⟩)) ?_ h
    exact fun σ p hp _ _ => (LineExtensionBound.const MovingDomain.solo _).mono
      (hb σ p.2 hp.2)
  · exact (Fresh.const 0).congr fun _ p hp => (ne ⟨p.1, hp.1⟩).elim

/-- Taking a primitive on a fixed sheet. -/
lemma prim [EpochAPI] (h : Fresh b e.L f) (eq : ∀ t s, e.Z t = e.Z s) (ho : e.c.dom.OrdConnected)
    (t) (ht : t ∈ e.c.dom) :
    Fresh b e.L (fun σ p => intervalIntegral t p.1 fun s => f σ (s, p.2)) := by
  constructor
  · refine Banner.Tag.of_flick fun _ _ hp _ _ hf => intervalIntegral_congr fun s hs => ?_
    exact h.tag.flick ⟨ho.uIcc_subset ht hp.1 hs, hp.2⟩ hf
  · have k : Epoch e.L t t ∅ := by
      refine Epoch.fixed u.proj.ledger ht ho rfl (fun s _ => ?_)
      simp only [Ledger.pet, L, page]
      rw [eq s t]
    have kt := k.turn (da := b.da) (fun i => (u.ticket.ok.da i).ne')
    rw [image_empty] at kt
    exact (kt.prim_start h.filed (fun _ hs => hs.elim)).1

variable [Optics]

omit [HarmonicTransfer.FarApart] in
lemma lens (t) (ht : t ∈ e.c.dom) : Eyepiece b e.W (e.Z t) :=
  Optics.lens u.ticket (u.width t ht)

/-- Once we have `Optics`, can return to sections through time
at reduced horizontal width. -/
lemma filed (h : Fresh b e.L f) (σ) : MovingDomain.HasLineExtensionBound e.lines (f σ) := by
  obtain ⟨A, hA, t⟩ := h.bound u.proj.turn
  -- NI and timely do not see cap; spell this out to avoid expensive
  -- kernel comparisons of ledgers at different rates.
  have ni : NearlyInternalOn (f σ) (e.c.dom ×ˢ e.W) := (u.proj.reg h σ).ni
  have price : ∀ p ∈ e.c.dom ×ˢ e.W, ∀ w ∈ e.c.width p.1,
      Fare (fun a => f σ (p.1 + a * w, p.2)) A := t σ
  refine (LineExtensionBound.of_slice u.lines hA ni ?_ price).filed
  intro r hr
  have z := (u.lens r hr).book.rules (u.good h r hr)
  have j := (z.improve hA
    (fun τ _ hx => (t τ).bound u.proj.ledger ⟨hr, hx⟩)).jet σ
  exact (LineExtensionBound.slice_of_cjet u.lines hr hA
    ((z.reg σ).mono (fun _ hx => hx.2))
    (fun _ hx => (j _ hx.2).mono_set (fun _ hv =>
      (StressInverse.cap_le (Real.exp_pos _) (u.width r hr).tall).mp hv))).filed

lemma record [EpochAPI] : Recording b e where
  ok := u
  ledger := u.proj.ledger
  lines := u.lines
  lens := u.lens
  turn := u.proj.turn
  book :=
    { rules := fun h => ⟨u.proj.joint h, u.proj.reg h, u.filed h, u.proj.deriv h, u.good h⟩
      build := u.build
      base := OK.base
      still := u.stills
      prim := u.prim }

end Emulsion.OK

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
