module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Booth.Plan

/-!
# Striping the lanes

Distribute a field of modes. A strip has rates on the masked
lanes, prescribed support, and is attached consistently at
different positions sharing a line. We also use strips on a
rewound plan (there we won't ask for gate symmetry).

Its diagonal — reading the mode at the actual Y — meets the
venue price: this is how we release the solutions.
Here we record the two amplified waves (themselves strips),
verify optics and ink the recording.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt.Booth

open Analysis.AsymptoticField Set
open FinalInsertion NonlinearStack Cadence Sharp Cell MovingDomain
open BufferedCylinder (Day Hall)
open scoped FastCol Estimates
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]
variable {z u : Position} {gate : Bool}

/-!
## Along a probe line
-/

variable [Room] [Stage] [Gates]

/-- Position symmetry of lane fields. -/
inductive Slip (gate : Bool) (z : Position) : Position → Prop
  | loop (k) : Slip gate z (z + Banner.e k)
  | panel {i a} : gate = true → i ≠ 16 → z ∈ Gates.main i a →
      Slip gate z (z.1, z.2 + a)
  | seat (x y) : Slip gate z (atXY z x y)

section

lemma atXY_eq {x y} (label : z.1 = u.1)
    (hx : x = X u) (hy : y = Y u)
    (h : ∀ k, k ≠ 17 → k ≠ 18 → z.2 k = u.2 k) :
    atXY z x y = u := by
  refine Prod.ext label (funext fun k => ?_)
  by_cases a : k = 17
  · simpa [a] using hy
  by_cases b : k = 18
  · simpa [b] using hx
  simp [xy, a, b, h k a b]

variable [InsertionBounds] [Tuned]
variable {i : Fin 17} {a : FinalInsertion.Ang}

lemma lift_gate (hz : z ∈ floor) (h : z ∈ Gates.main i a) (x y) :
    atXY z x y ∈ Gates.main i a := by
  refine (Tuned.ok false).cylinder hz.1 h fun k hk => ?_
  exact place_early z x y k (hk.trans_le (Fin.le_last i))

lemma live_of_place (hz : z ∈ floor) {x y} (h : Live (atXY z x y)) : Live z :=
  let ⟨_, c, e, g⟩ := h
  ⟨_, c, e, fun hg => g (lift_gate hz hg x y)⟩

lemma no_last (hz : z ∈ floor) (h : z ∈ Gates.main i a) (hi : i ≠ 16) :
    a 18 = 0 ∧ a 17 = 0 :=
  let s := (Tuned.ok false).shift hz.1 h
  ⟨s _ hi.symm, s _ hi.symm⟩

/-- Read venue fields on slipped lines by their loop symmetry and,
when enabling gates, gate symmetry. -/
lemma Slip.read (s : Slip gate z u) (hz : z ∈ floor) (x y)
    {E : Type} (f : Position → E)
    (lp : ∀ k, f (atXY z x y + Banner.e k) = f (atXY z x y))
    (panel : gate = true → ∀ i a, atXY z x y ∈ Gates.main i a →
      f ((atXY z x y).1, (atXY z x y).2 + a) = f (atXY z x y)) :
    f (atXY u x y) = f (atXY z x y) := by
  cases s with
  | loop k =>
    by_cases h : k = 17 ∨ k = 18
    · apply congrArg
      refine atXY_eq (by simp [Banner.e]) (by simp [X]) (by simp [Y]) fun i a b => ?_
      rcases h with rfl | rfl <;> simp [xy, Banner.e, a, b]
    refine Eq.trans (congrArg f ?_) (lp k)
    push Not at h
    apply atXY_eq
    · simp
    · simp [X, Banner.e, h.2.symm]
    · simp [Y, Banner.e, h.1.symm]
    · intro _ a b; simp [xy, a, b]
  | panel g hi h =>
    refine Eq.trans (congrArg f ?_) (panel g _ _ (lift_gate hz h x y))
    refine atXY_eq rfl (by simp [X, no_last hz h hi]) (by simp [Y, no_last hz h hi]) ?_
    intro _ a b; simp [xy, a, b]
  | seat x' y' => exact congrArg f (filmSeat.again z x' y' x y)

lemma Slip.same (h : Slip gate z u) (hz : z ∈ floor) : Same z u := by
  cases h
  · exact same_loop hz _
  · apply same_gate hz; assumption
  · exact same_place hz _ _

end

/-!
## Two supports: band and live
-/

variable [Recipe]

/-- Wider support for the rays themselves (rather than the tape modes). -/
def band : Set Position := {z | Plan.pad z = 1}

/-- Damping. -/
def veil := floor.indicator Recipe.halo

section
variable [Marker] [Keeper]

lemma full_band (h : z ∈ band) : Full z :=
  Plan.full_pad ((show Plan.pad z = 1 from h) ▸ one_ne_zero)

lemma halo_band (hz : z ∈ floor) (hh : Recipe.halo z ≠ 0) : z ∈ band :=
  (indicator_of_mem hz _).trans (Keeper.aura_full z hz hh)

lemma live_band : filmSeat.live ⊆ band :=
  fun _ h => halo_band h.1 (Keeper.halo_full _ h.1 h.2 ▸ one_ne_zero)

lemma live_full (hz : z ∈ filmSeat.live) : Full z := full_band (live_band hz)

lemma veil_mem (h : veil z ≠ 0) : z ∈ band :=
  have hz : z ∈ floor := by_contra fun e => h (indicator_of_notMem e _)
  halo_band hz (fun k => h ((indicator_of_mem hz _).trans k))

lemma live_veil (hz : z ∈ filmSeat.live) : veil z = 1 :=
  (indicator_of_mem hz.1 _).trans (Keeper.halo_full z hz.1 hz.2)

lemma veil_le : ‖veil z‖ ≤ 1 := by
  by_cases h : z ∈ floor
  · rw [veil, indicator_of_mem h]; obtain ⟨a, b⟩ := Keeper.halos.value z h
    trop [norm_le_of_abs_le (show |Recipe.halo z| ≤ 1 by rw [abs_of_nonneg a]; exact b)]
  rw [veil, indicator_of_notMem h, norm_zero]; exact zero_le_one

lemma veil_same (s : Same z u) : veil u = veil z := by
  rw [veil, indicator_of_mem s.mem', indicator_of_mem s.mem,
    s.eq Keeper.halos.toBefore]

end

/-!
## Strips
-/

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Family of would-be probe coefficients (still functions of t and Y),
consistent on lines, muted off `A`, at family rates through a plan.
The `gate` switch asks for agreement under earlier panel shifts. -/
structure Strip (w : Plan) (gate : Bool) (A : Set Position)
    (f : Position → Cloth E) (C : ℝ) : Prop where
  fit : A ⊆ band
  rate : w.core.Rate f C
  still {z u : Position} : Full z → Slip gate z u → EqOn (f u) (f z) w.I
  mute {z : Position} : z ∉ A → EqOn (f z) 0 w.I

/-- Full-plan strip chosen with live support and gate symmetry. -/
abbrev LiveMode [InsertionBounds] := Strip (E := E) plan true filmSeat.live

variable {w : Plan} {A : Set Position} {C D : ℝ}
  {f g : Position → Cloth E}

namespace Strip
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {v : Position → Cloth (E × F)}

lemma map (a : Strip w gate A f C) (j : E → F) (zero : j 0 = 0)
    (b : w.core.Rate (fun z t y => j (f z t y)) D) :
    Strip w gate A (fun z t y => j (f z t y)) D where
  fit := a.fit
  rate := b
  mute ho _ ht := funext fun _ => by beta_reduce; rw [a.mute ho ht]; exact zero
  still hz s _ ht := funext fun _ => congrArg j (congrFun (a.still hz s ht) _)

lemma wrap (h : Strip w gate A f C) (hz : Full z) : Wrap w.I (f z) := h.rate.wrap hz

lemma bdd (h : Strip w gate A f C) (hz : Full z) : Bdd w.I (f z) := ⟨_, h.rate.bound z hz⟩

variable {u' : Position → Cloth F}

lemma prod (a : Strip w gate A f C) (b : Strip w gate A u' C) :
    Strip w gate A (fun z t y => (f z t y, u' z t y)) C where
  fit := a.fit
  rate := (a.rate.prod b.rate).mono (max_le le_rfl le_rfl)
  still hz s _ ht := by beta_reduce; rw [a.still hz s ht, b.still hz s ht]
  mute h _ ht := by beta_reduce; rw [a.mute h ht, b.mute h ht]; rfl

lemma pi {ι : Type} [Fintype ι] [Nonempty ι] {v : Position → Cloth (ι → E)}
    (a : ∀ i, Strip w gate A (fun z t y => v z t y i) C) :
    Strip w gate A v C where
  fit := (a (Classical.ofNonempty : ι)).fit
  rate := .pi (a (Classical.ofNonempty : ι)).rate.nonneg fun i => (a i).rate
  still hz s _ ht := funext fun y => funext fun i => congrFun ((a i).still hz s ht) y
  mute h _ ht := funext fun y => funext fun i => congrFun ((a i).mute h ht) y

variable [ModelVectorSpace E E₀]

lemma add (a : Strip w gate A f C) (b : Strip w gate A g D) :
    Strip w gate A (f + g) (max C D) where
  fit := a.fit
  rate := a.rate.add b.rate
  still hz s _ ht := congrArg₂ (· + ·) (a.still hz s ht) (b.still hz s ht)
  mute h _ ht := (congrArg₂ (· + ·) (a.mute h ht) (b.mute h ht)).trans (add_zero _)

lemma smul (a : Strip w gate A f C) (x : 𝓡) : Strip w gate A (x • f) (‖x‖ * C) :=
  a.map (x • ·) (smul_zero _) ((View.Rate.const _ _).smul a.rate)

variable [ModelVectorSpace F F₀] [FiniteDimensional 𝓡 E] [FiniteDimensional 𝓡 F]

lemma fst (h : Strip w gate A v C) :
    Strip w gate A (fun z t y => (v z t y).1) C :=
  h.map Prod.fst rfl h.rate.fst

lemma snd (h : Strip w gate A v C) :
    Strip w gate A (fun z t y => (v z t y).2) C :=
  h.map Prod.snd rfl h.rate.snd

lemma component {ι : Type} [Fintype ι] {u : Position → Cloth (ι → E)}
    (h : Strip w gate A u C) (i : ι) :
    Strip w gate A (fun z t y => u z t y i) C :=
  h.map (· i) rfl (h.rate.apply i)

end Strip

/-!
## Releasing a strip
-/

variable [Marker] [Keeper]

namespace Strip
variable (a : Strip w gate A f C) {t : 𝓡}
include a

lemma off (hz : ¬ Full z) : EqOn (f z) 0 w.I :=
  a.mute (fun hl => hz (full_band (a.fit hl)))

lemma loop (ht : t ∈ w.I) : Function.Periodic (f z t) 1 := by
  by_cases h : Full z
  · exact a.rate.loops _ h _ ht
  rw [a.off h ht]; exact fun _ => rfl

variable [InsertionBounds] [Tuned]

lemma shift (s : Slip gate z u) : EqOn (f u) (f z) w.I := by
  by_cases hz : Full z
  · exact a.still hz s
  refine EqOn.trans (a.off fun hu => hz ?_) (a.off hz).symm
  have e : u.1 = z.1 := by cases s <;> simp [Banner.e]
  exact (s.same ⟨e ▸ hu.mem.1, trivial⟩).full.mp hu

/-- Material field reads this coefficient on the diagonal. -/
lemma diag (ht : t ∈ w.I) : filmSeat.field f (t, z) = f z t (Y z) :=
  congrFun (a.shift (.seat 0 0) ht) _

lemma loops : w.Loops (filmSeat.field f) := by
  rintro k ⟨t, z⟩ ⟨ht, -⟩
  have eq : (t, z) + SymbolAlgebra.ea k = (t, z + Banner.e k) := by simp [SymbolAlgebra.ea, Banner.e]
  rw [eq, a.diag ht, a.diag ht, a.shift (.loop k) ht]
  by_cases e : 17 = k
  · subst k; simpa [Banner.e, Y] using a.loop (z := z) ht (Y z)
  · simp [Y, Banner.e, e]

variable [ModelVectorSpace E E₀]

lemma issue (h : w.OK) : w.Bill (filmSeat.field f) C :=
  h.issue a.rate (fun ⟨_, _⟩ hq hp => (a.diag hq.1).trans (congrFun
    (a.mute (fun hl => hp (a.fit hl)) hq.1) _)) (fun _ _ ht => a.diag ht)

end Strip

variable [InsertionBounds]

/-- Publish a strip from the full mask. -/
lemma patch [Tuned]
    (v : w.core.Valid)
    (r : w.core.Rate f C)
    (s : ∀ {z u}, Full z → Slip gate z u → EqOn (f u) (f z) w.I)
    (m : ∀ {z}, Full z → z ∉ filmSeat.live → EqOn (f z) 0 w.I) :
    Strip w gate filmSeat.live (dom.indicator f) C where
  fit := live_band
  rate := r.congr v fun _ hf => by
    rw [indicator_of_mem (show _ ∈ dom from hf)]
    exact fun _ _ => rfl
  still hz t := by
    have e : _ ∈ dom := (t.same hz.mem).full.mpr hz
    rw [indicator_of_mem e, indicator_of_mem (show _ ∈ dom from hz)]
    exact s hz t
  mute := by
    intro z h
    by_cases hf : z ∈ dom
    · rw [indicator_of_mem hf]; exact m hf h
    simp [EqOn, hf]

/-!
## Photographing the scene

Record velocity waves damped only outside the live lanes.
Damping avoids boundaries at the full-strength mask.
On live lanes this gives Reel negatives and Casting color.
-/

open SeedResponse (Ray Duo)

def dim (d : 𝓡) (r : Ray) : Ray :=
  ⟨d • r.z, d • r.m, d • r.f, d • r.clip⟩

abbrev rate := ShearAmplifier.cap 812.3

variable [Material.Farm] [LaunchLabels.Address]

def ray (h : Bool) (z) := dim (veil z) ((scene z).ray h)

/-- Recorded waves; on live lines they are literal,
seen by the unmodified film. -/
abbrev record : Broadcast where
  duo z := ⟨ray true z, ray false z, veil z • (scene z).amp⟩
  film z := (scene z).film

attribute [local instance] record

open Broadcast

lemma duo_live (hz : z ∈ filmSeat.live) : duo z = (scene z).duo := by
  change Duo.mk (ray true z) (ray false z) (veil z • _) = _
  simp only [ray, dim, live_veil hz, one_smul]
  rfl

lemma point (h : Full z) (k t y) : (scene z).point k t y =
    spot (full (focus z)).bed (key z t) (battery.mode (focus z) (key z) k t) y := by
  rw [Scene.point, h.rig]
  rfl

variable [Location]

lemma blank [Zoned] (h : z.1 ∉ FinalInsertion.lanes) : (duo z).plus.Blank Room.world.U ∧
    (duo z).minus.Blank Room.world.U ∧ (duo z).amp = 0 :=
  have e : veil z = 0 := by_contra fun hn => h (full_band (veil_mem hn)).lane
  have off (k) : (ray k z).Blank Room.world.U := by simp [Ray.Blank, ray, dim, e]
  ⟨off _, off _, show veil z • (scene z).amp = 0 by simp [e]⟩

/-!
## Rules for striping the recording
-/

variable [Capsular]
variable [WindingPlacement.Interlude] [Screen]
  [HarmonicTransfer.FarApart] [Lights] [Loom.MarkerTiming]

section
variable [Opened] [Tuned] [GridOK]

lemma played {f : Position → 𝓡} {d} (h : Plays f d) :
    LiveMode (fun z _ _ => floor.indicator f z) (ShearAmplifier.cap 802.5 * d) where
  fit := live_band
  rate := (ok.pull (bill_banner h.nice h.bound)).congr ok.valid
    fun _ hf _ _ => funext fun _ => indicator_of_mem (Full.mem hf) f
  still hz s _ _ := funext fun _ =>
    let r := s.same hz.mem
    (indicator_of_mem r.mem' f).trans ((r.eq h.toBefore).trans (indicator_of_mem hz.mem f).symm)
  mute {z} ho _ _ := funext fun _ => by
    by_cases hz : z ∈ floor
    · rw [indicator_of_mem hz]
      exact by_contra fun ne => ho ⟨hz, h.live z hz ne⟩
    exact indicator_of_notMem hz f

lemma veil_rate : plan.core.Rate (fun z _ _ => veil z) 1 :=
  have b := bill_banner Keeper.halos.nice (C := 1)
    fun _ h => (indicator_of_mem h Recipe.halo) ▸ veil_le
  (ok.pull b).congr ok.valid fun _ hf _ _ => funext fun _ => indicator_of_mem (Full.mem hf) _

variable [ModelVectorSpace E E₀]

/-- Apply damping to a component to publish its strip. -/
lemma damp (v : Scene → Cloth E) (h : plan.core.Rate (v ∘ scene) rate) :
    Strip plan true band (fun z => veil z • v (scene z)) rate where
  fit := Subset.rfl
  rate := (veil_rate.smul h).mono (by rw [one_mul])
  still hz s := by
    have r := s.same hz.mem
    rw [r.scene_eq, veil_same r]
    exact fun _ _ => rfl
  mute {z} ho := by
    rw [show veil z = 0 from by_contra fun e => ho (veil_mem e), zero_smul]
    exact fun _ _ => rfl

variable [PantryAPI]
variable [FiniteDimensional 𝓡 E]

/-- The coefficient writes an admissible field on the K world. -/
lemma Strip.inks (a : Strip plan gate A f C) : filmSeat.Inks Room.world f :=
  (a.issue ok).nice fun _ _ hq => a.loops _ _ (house_eq.symm.subset hq)

end

/-! ## Playback criteria -/

variable [Zoned] [StationLaw] [Cheque] [Haul.Shipper]

/-- Cell tensor identity on the live lines. -/
lemma casting [BatteryTheory] [VelocityTheory] : Casting where
  run hx hq hd hp hp' := Visit.run (trace_ok _ _ hx _ hq) (timing hp hp') hd
  color j z hz live loc t ht k := by
    have r := live_full ⟨hz, live⟩
    rw [duo_live ⟨hz, live⟩, ← booth_eq loc]
    let c := scene z
    rw [show (if k then c.duo.plus else c.duo.minus) = c.ray k by cases k <;> rfl,
      SeedResponse.Stage.color, tensor]
    refine congrArg (_ • ·)
      (congrArg (Analysis.AsymptoticField.intervalIntegral 0 1) (funext fun y => ?_))
    exact (r.plays.energy k t ht y).trans (by rw [point r]; rfl)

variable [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw]
variable [EdgeProfile] [Shaped] [Profiled] [Shelf] [Commissioned] [Tuned]

/-- Scene on a live line supports playback. -/
lemma negative [BatteryTheory] [VelocityTheory] (h : z ∈ filmSeat.live) : Negative (scene z) z :=
  have r := live_full h
  { port := ⟨_, r.lit.booth_mem⟩
    start := Location.start.symm
    film := rfl
    ready := hours.symm ▸ r.lit.ready
    clasp x y t ht := by
      simpa only [atXY_17] using
        (same_place h.1 x y).clasp r.lit (hours ▸ ht)
    waves := by rw [duo_live h, hours, Location.start]; exact r.plays.pair }

/-! ## Inking the recording -/

variable [Opened] [GridOK] [MarkerLaw] [PantryAPI] [FamilyTheory]

lemma amp : Strip plan true band (fun z _ _ => (duo z).amp) rate :=
  damp (fun s _ _ => s.amp) pays.amp

lemma lag_ray (k) : Strip plan true band (fun z => (ray k z).z) rate :=
  damp (fun s => (s.ray k).z) (pays.ray k)

lemma seat_ray (k) : Strip plan true band (fun z _ => (ray k z).m) rate :=
  damp (fun s _ => (s.ray k).m) (pays.seat k)

lemma clip_ray (k) : Strip plan true band (fun z t _ => (ray k z).clip t) rate :=
  damp (fun s t _ => (s.ray k).clip t) ((charges.clip k).mono (by trop []))

lemma contour (k) : Strip plan true band (fun z => (ray k z).f) rate :=
  damp (fun s => (s.ray k).f) ((charges.spot k).snd.fst.mono (by trop []))

lemma ink_ray (k) : filmSeat.InkRay Room.world (ray k) :=
  ⟨(lag_ray k).inks, (seat_ray k).inks, (contour k).inks, (clip_ray k).inks⟩

open LocalProgram

variable [Antenna] [Loud]

/-- All self-generated tape fields qualify. -/
lemma ink {β d} (h : Play β d) : (tape β).Ink Room.world :=
  ⟨ink_ray _, ink_ray _, amp.inks, (played Loud.plus).inks, (played Loud.minus).inks,
    (played (Loud.drive h)).inks⟩

end PressureFeedback.ShearAmplifier.Apt.Booth

end

end OAI.MathematicalPhysics.NavierStokes
