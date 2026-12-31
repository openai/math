module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.RateStep
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ToolsForCancellationOfAlias
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Read
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Laws
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Weft
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Sharp

/-!
# Rates in the pointwise case

When varying just the offset or the suppression mask, with fixed
launch and force, an elementary scene criterion yields propagation
of any *unweighted* shade by the solver. We use this to show
invariance under ripple turns, including for prefixes.

The alias argument works for rather general responses on schedules
(`Signal.sweep`), which we also use for Pure / opened colors in III.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set

variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀]

namespace Rate

/-! ## Basic properties of playback -/

/-- Tape for playback. -/
def recording (K : Screen) (d : Excursion.Drum) (μ : Mask)
    (δ : Hyper ℕ → 𝓡) (U : Excursion.Schedule Excursion.Spot) : Tape :=
  (K.reader d.cap μ δ).tape U

/-- Evaluate a schedule in tiny clocks. -/
def play (K : Screen) (e : EvalParams) (d : Excursion.Drum) (μ : Mask)
    (δ : Hyper ℕ → 𝓡) (U : Excursion.Schedule Excursion.Spot) (F : Force) (w : State)
    (u : 𝓡) : Slot → State :=
  (recording K d μ δ U).solve e F w (e.clock * u)

/-- Endpoint response in this playback. -/
def hear (K : Screen) (e : EvalParams) (d : Excursion.Drum) (μ : Mask)
    (δ : Hyper ℕ → 𝓡) (U : Excursion.Schedule Excursion.Spot) (F : Force) (w : State)
    (u : 𝓡) : State :=
  ((K.reader d.cap μ δ).action e F).sig U u w

lemma recording_scene (K : Screen) (d : Excursion.Drum) (μ : Mask) (δ : Hyper ℕ → 𝓡)
    (U : Excursion.Schedule Excursion.Spot) (q : Slot) :
    (recording K d μ δ U).scene q = K μ ((atSlot U q).turn δ) :=
  rfl

variable {e : EvalParams} {s : Single} {d : Excursion.Drum} {K : Screen}

namespace Setup

variable (h : Setup e s d K)
include h

lemma tape {U} (hU : d.Fits U) (μ) {δ : Hyper ℕ → 𝓡} (hδ : NearlyInternal δ) :
    (recording K d μ δ U).OK e :=
  (h.ok.reader μ hδ).tape_ok hU

lemma run {U} (hU : d.Fits U) {F : Force} {w : State}
    (hF : F.OK e) (hw : w.OK e) {u : 𝓡} (hu : ‖u‖ < 1)
    (μ) {δ : Hyper ℕ → 𝓡} (hδ : NearlyInternal δ) :
    (recording K d μ δ U).Run e false F w (e.clock * u) :=
  (h.tape hU μ hδ).tiny hF hw hu.le

lemma output [NearlyInternal.ColKernelTheory] {U} (hU : d.Fits U) {F : Force} {w : State}
    (hF : F.OK e) (hw : w.OK e) {u : 𝓡} (hu : ‖u‖ < 1)
    (μ) {δ : Hyper ℕ → 𝓡} (hδ : NearlyInternal δ) :
    (hear K e d μ δ U F w u).OK e :=
  (h.run hU hF hw hu μ hδ).finish_good.ok

lemma ni_tape {S : Set I} {U} (hU : ∀ i ∈ S, d.Fits (U i)) (ni : NearlyInternalOn U S)
    {μ} (hμ : NearlyInternalOn μ S) {δ : I → Hyper ℕ → 𝓡}
    (hδ : NearlyInternalOn (Function.uncurry δ) (S ×ˢ univ)) :
    Tape.NIFam e (fun i => recording K d (μ i) (δ i) (U i)) S :=
  (h.ok.ni_reader hμ hδ).ni_tape ni hU

lemma ni_output [NearlyInternal.ColKernelTheory] {S : Set I}
    {U} (hU : ∀ i ∈ S, d.Fits (U i)) (ni : NearlyInternalOn U S)
    {F : Force} {w : State} (hF : F.OK e) (hw : w.OK e) {u : 𝓡} (hu : ‖u‖ < 1)
    {μ} (hμ : NearlyInternalOn μ S) {δ : I → Hyper ℕ → 𝓡}
    (hδ : NearlyInternalOn (Function.uncurry δ) (S ×ˢ univ)) :
    State.NIFam (fun i => hear K e d (μ i) (δ i) (U i) F w u) S :=
  (h.ok.ni_reader hμ hδ).ni_action (fun i hi =>
    h.ok.reader _ (hδ.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id)
      (fun _ _ => ⟨hi, trivial⟩)))
    ni hU hF hw hu

end Setup

/-! ## Playback congruences -/

namespace Setup

variable (h : Setup e s d K) {U V : Excursion.Schedule Excursion.Spot}
variable {F : Force} {w : State} {u : 𝓡} {δ δ' : Hyper ℕ → 𝓡}

include h

lemma vector_eq (hU : d.Fits U) (hV : d.Fits V)
    (μ : Mask) (hδ : NearlyInternal δ) (hδ' : NearlyInternal δ')
    {q} (hUq : q ∈ Iio U.length ×ˢ collar) (hVq : q ∈ Iio V.length ×ˢ collar)
    (he : (U.get q.1).dur = (V.get q.1).dur ∧
      ((atSlot U q).turn δ).Same μ ((atSlot V q).turn δ')) (x : State) :
    (recording K d μ δ U).vector e F u q x =
      (recording K d μ δ' V).vector e F u q x := by
  have gain : (recording K d μ δ U).gain q.1 = (recording K d μ δ' V).gain q.1 :=
    congrArg Hyper.col he.1
  rw [Tape.vector, Tape.vector, gain, recording_scene, recording_scene,
    h.ok.congr ((valid_slot hU hUq).turn hδ) ((valid_slot hV hVq).turn hδ') he.2]

variable [NearlyInternal.ColKernelTheory]

lemma congr (hU : d.Fits U) (hV : d.Fits V)
    (hF : F.OK e) (hw : w.OK e) (hu : ‖u‖ < 1)
    (μ) (hδ : NearlyInternal δ) (hδ' : NearlyInternal δ')
    (hlen : U.length = V.length)
    (he : ∀ q ∈ Iio U.length ×ˢ collar, (U.get q.1).dur = (V.get q.1).dur ∧
      ((atSlot U q).turn δ).Same μ ((atSlot V q).turn δ')) :
    hear K e d μ δ U F w u = hear K e d μ δ' V F w u ∧
      EqOn (play K e d μ δ U F w u) (play K e d μ δ' V F w u) (Iio U.length ×ˢ collar) :=
  (h.run hU hF hw hu μ hδ).same (h.run hV hF hw hu μ hδ') hlen fun q hq x _ =>
    h.vector_eq hU hV μ hδ hδ' hq
      ⟨(show q.1 < U.length from hq.1).trans_le hlen.le, hq.2⟩ (he q hq) x

lemma hear_take (hU : d.Fits U) (hF : F.OK e) (hw : w.OK e) (hu : ‖u‖ < 1)
    (μ) (hδ : NearlyInternal δ) {i} (hi : i ≤ U.length) :
    hear K e d μ δ (U.take i) F w u = play K e d μ δ U F w u (i, 0) := by
  have ln : (U.take i).length = i := by transfer j [hi]; simpa
  have a := (h.ok.reader μ hδ).safe.play hF hw.good (e.tiny_clock hu.le)
  have eq := a.solve_append_start (ScheduleFits.take hU i) (ScheduleFits.drop hU i)
  rw [Hyper.take_append_drop, ln] at eq
  exact eq.symm

end Setup

/-! ## Horizontal approximation for the baseline denominator -/

/-- At fixed schedule. Applying spectral propagation with
trivial debt and testing only level 0, obtaining the palette
condition on endpoint. -/
private lemma plain_rules [Nonempty I] {S : Shade I} {k : I → Scene}
    (hp : Scene.Plain e S k) {F : Force} (hF : F.OK e) (a : 𝓡) :
    Rules e false (fun _ => S.atZero.byPt.both .pass) (fun _ => F) k (fun _ => a) where
  A b j l := ⟨fun p => hp.A b p j l, trivial⟩
  B b j l := ⟨fun p => hp.B b p j l, trivial⟩
  hinv _ := ⟨fun _ => hp.hinv, trivial⟩
  gate _ := ⟨fun _ => hp.gate, trivial⟩
  clock _ := ⟨fun _ => S.const a, trivial⟩
  chi _ := ⟨fun p => S.const (e.χ p), trivial⟩
  W b j := ⟨fun p => S.const (F.W b p j), trivial⟩
  d b := ⟨fun p => S.const (F.d b p), trivial⟩
  a b := ⟨fun p => S.const (F.a b p), trivial⟩
  base b := by
    choose v hv unit close using hF.horizontal b
    have h₀ := e.Linv_pos.le
    have hr := e.Lneg_lt (show 6 ≠ 0 from by decide)
    exact ⟨v, F.d b, hv, unit, ⟨_, hr, fun _ p =>
      max_le (close p) (by rw [sub_self, norm_zero]; exact pow_nonneg h₀ _)⟩,
      fun p => hp.base b p (v := v p) (d := F.d b p) (hv p) (unit p), trivial⟩
  P ni src fit b j :=
    ⟨fun p => hp.P ni src (fun b p j => (fit b j).1 p) b p j, trivial⟩
  diff _ {_ _ _ _} _ band hf j := ⟨fun p =>
    Polar.fit_dirDerivWithin S (band (Classical.arbitrary _)).pos (fun i => (band i).discMap)
      (fun _ => p) (asymptoticUnitVec j) (fun _ => hf.1 _), trivial⟩

/-! ## Pointwise propagation -/

namespace Setup

variable [NearlyInternal.ColKernelTheory] {U : Excursion.Schedule Excursion.Spot}
variable {F : Force} {w : State} {u : 𝓡}

private lemma plain [Nonempty I] (h : Setup e s d K)
    (hU : d.Fits U) {μ : I → Mask} (hμ : NearlyInternal μ) {δ : I → Hyper ℕ → 𝓡}
    (hδ : NearlyInternalOn (Function.uncurry δ) (univ ×ˢ univ))
    {S : Shade I} (hp : ∀ q ∈ Iio U.length ×ˢ collar,
      Scene.Plain e S (fun i => (recording K d (μ i) (δ i) U).scene q))
    (hF : F.OK e) (hw : w.OK e) (hu : ‖u‖ < 1) (j : Reader.Test) :
    S.fit (fun i => j.eval (hear K e d (μ i) (δ i) U F w u)) 0 := by
  let T i := recording K d (μ i) (δ i) U
  have r : Family e (fun _ => S.atZero.byPt) (fun _ => F) (fun _ => w) T U.length :=
    { length _ := rfl
      force _ := hF
      state _ := hw
      tape i := h.tape hU _ (hδ.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id)
        (fun _ _ => ⟨trivial, trivial⟩))
      ni_F := .const hF
      ni_w := .const hw
      ni_T := h.ni_tape (fun _ _ => hU) (NearlyInternalOn.const _) hμ hδ
      launch b part m p := S.const (Reader.Test.eval ⟨b, p, part, m⟩ w)
      instant q hq := ⟨false, fun _ => .pass, (fun _ _ _ _ _ => trivial),
        plain_rules (hp q hq) hF (U.get q.1).dur.col⟩ }
  have inc : S.fit (fun i => j.eval (hear K e d (μ i) (δ i) U F w u - w)) 0 :=
    r.propagate hu j.room j.part j.i j.point
  exact S.congr (S.add inc (S.const (j.eval w))) (fun _ => by rw [j.eval_sub, sub_add_cancel])

/-- Pointwise mask test passes to endpoint. -/
lemma mask [Nonempty I] (h : Setup e s d K)
    {S} {μ : I → Mask} (rule : MaskRule S s.α μ)
    (hU : d.Fits U)
    (hF : F.OK e) (hw : w.OK e) (hu : ‖u‖ < 1) (j : Reader.Test) :
    S.fit (fun i => j.eval (hear K e d (μ i) 0 U F w u)) 0 :=
  h.plain hU rule.ni (δ := fun _ => 0) (NearlyInternalOn.const _)
    (fun _ hq => h.tint.mask rule ((valid_slot hU hq).turn (NearlyInternalOn.const 0)))
    hF hw hu j

/-- Ripple test passes to endpoint. -/
lemma ripple_fit (h : Setup e s d K) (hU : d.Fits U)
    (hF : F.OK e) (hw : w.OK e) (hu : ‖u‖ < 1)
    (μ : Mask) {δ : Hyper ℕ → 𝓡} (hδ : NearlyInternal δ)
    (l) {r} (hr : r ≤ d.cap) (j : Reader.Test) :
    h.sh.fit (fun θ => j.eval (hear K e d μ (δ + s.ripple l r θ) U F w u)) 0 := by
  refine h.plain hU (NearlyInternalOn.const μ) (δ := fun θ => δ + s.ripple l r θ) ?_ ?_ hF hw hu j
  · exact (hδ.after NearlyInternalOn.id.snd).add
      (s.niOn_ripple (NearlyInternalOn.const l) (NearlyInternalOn.const r) (fun _ _ => h.cap.mono hr)
        NearlyInternalOn.id.fst NearlyInternalOn.id.snd)
  · intro q hq
    simp only [recording_scene, Visit.turn_add]
    exact h.tint.ripple μ ((valid_slot hU hq).turn hδ) l r hr

end Setup

/-! ## Excluding ripple alias -/

namespace Setup

variable [NearlyInternal.ColKernelTheory]
variable (h : Setup e s d K) {U} (hU : d.Fits U)
variable {F : Force} {w : State} {u : 𝓡}
variable (hF : F.OK e) (hw : w.OK e) (hu : ‖u‖ < 1)
variable (μ : Mask) {δ : Hyper ℕ → 𝓡} (hδ : NearlyInternal δ)
include h hU hF hw hu hδ

/-- Applying the signal lemma gives invariance at endpoint
under any ripple covering cyclic chunks. -/
lemma sweep {l r} (cyc : CyclicOver d U l r) (θ) :
    hear K e d μ (δ + s.ripple l r θ) U F w u = hear K e d μ δ U F w u := by
  apply Reader.Test.eval_ext
  intro j
  have sig : Signal d s μ h.sh (fun V δ => j.eval (hear K e d μ δ V F w u)) := {
    valid := h.valid
    m := h.m
    cap := h.cap
    notch := h.notch
    congr hw' hv hm hn len he :=
      congrArg j.eval (h.congr hw' hv hF hw hu μ hm hn len he).1
    ni hv hd := (h.ni_output (fun _ _ => hv)
      (NearlyInternalOn.const _) hF hw hu (NearlyInternalOn.const _) hd).test j
    sparse hv hd _ _ hr := h.ripple_fit hv hF hw hu μ hd _ hr j
    action hd same := congrArg j.eval (Reader.eq_of_action_agrees
      (same _ rfl ((h.ok.reader μ hd).action_laws hF) hu hw)) }
  exact sig.sweep hU hδ cyc θ

/-- Same for prefixes leading up to shallower events, and thus at any point
during such an event. -/
lemma inside {l r} (cyc : CyclicOver d U l r) (θ)
    (q) (hq : q ∈ Iio U.length ×ˢ collar) (hd : (U.get q.1).atom.depth < l) :
    play K e d μ (δ + s.ripple l r θ) U F w u q =
      play K e d μ δ U F w u q := by
  have hi : q.1 < U.length := hq.1
  have cyc' : CyclicOver d (U.take q.1) l r :=
    ⟨cyc.left, cyc.right, cyc.le, fun a hl hr =>
      Asymptotic.Hyper.Cyclic.take (cyc.cyc a hl hr) hi (hd.trans_le hl)⟩
  have ni : NearlyInternal (δ + s.ripple l r θ) := hδ.add (s.ni_ripple _ (h.cap.mono cyc.le) _)
  refine (h.run hU hF hw hu μ ni).slot_eq (h.run hU hF hw hu μ hδ) hi hi ?_ ?_ hq.2
  · exact (h.hear_take hU hF hw hu μ ni hi.le).symm.trans
      ((h.sweep (ScheduleFits.take hU _) hF hw hu μ hδ cyc' θ).trans
        (h.hear_take hU hF hw hu μ hδ hi.le))
  · intro t ht x _
    refine h.vector_eq hU hU μ ni hδ (q := (q.1, t)) ⟨hi, ht⟩ ⟨hi, ht⟩ ⟨rfl, ?_⟩ x
    refine Visit.turn_same _ μ (fun j hj => ?_)
    rw [Pi.add_apply, s.ripple_low _ _ _ (hj.trans_lt hd), add_zero, sub_self]
    exact cInt.zero_mem

end Setup

end Rate
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
