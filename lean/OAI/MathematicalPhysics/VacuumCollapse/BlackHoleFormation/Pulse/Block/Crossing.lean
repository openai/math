module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Support
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Relay
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Planar
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Constraints
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriScaling

/-!
# Crossing regular and weak-pulse blocks

Proofs of EvolutionAPI and TwinAPI. Both smooth and weak stability
come from the same Goursat stability theorem.

* Face readouts and extension adjustments.
* The basic cell perturbation lemma.
* Squeezing the strong convergence of departing faces without losses
  singular in the scaling parameter.
* A through-the-parameter variant (signed parameter including zero),
  keeping a prescribed solution at parameter zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter AP AP.Scri
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Convergence and off-domain adjustments

We use strong convergence even for extensions outside the physical domains.
When handing off a face, we can honor a chosen reference extension: we
simply add a fixed difference vanishing on-domain.
-/

section

variable {ι : Type} {l : Filter ι} {k m : ℕ}

/-! ### Strong convergence after substitution -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma pre {f : ι → F → G} {f₀ : F → G} {a : E → F} (x : E) (ha : ContDiff ℝ k a)
    (h : ∀ᶠ y in 𝓝 (a x), TendsCAt k l f f₀ y) :
    ∀ᶠ z in 𝓝 x, TendsCAt k l (fun i => f i ∘ a) (f₀ ∘ a) z :=
  ((ha.continuous.tendsto x).eventually h).mono fun _ h => ha.contDiffAt.tendsCAt.andThen h

lemma fixed {f : E → F} {x : E} (h : ContDiffAt ℝ k f x) :
    ∀ᶠ y in 𝓝 x, TendsCAt k l (fun _ => f) f y :=
  (h.eventually (by simp)).mono fun _ h => h.tendsCAt

end

/-! ### Face operations on strongly convergent families -/

variable {P : Type}

namespace Face

def adjust (z x y : Face) : Face where
  mass := z.mass - x.mass + y.mass
  third := z.third - x.third + y.third
  psi := z.psi - x.psi + y.psi

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {X : ι → P → Face} {x y : P → Face} {K : Set P} {W : ℝ}

lemma CD.strong (h : CD k K W x) : Strong k K W l (fun _ => x) x :=
  fun _ hz => fixed (h _ hz.1 _ hz.2.1 hz.2.2)

lemma Strong.adjust (h : Strong k K W l X x) (hy : CD k K W y) :
    Strong k K W l (fun i p => Face.adjust (X i p) (x p) (y p)) y :=
  fun _ hz => by
    filter_upwards [h _ hz, fixed (l := l) (hy _ hz.1 _ hz.2.1 hz.2.2)] with _ hh hy
    have hr := (hh.sub hh.contDiffAt.tendsCAt).add hy
    simp only [sub_self, zero_add] at hr
    exact hr

lemma Strong.bill (h : Strong k K W l X x) {p : P} (hp : p ∈ K) (hw : 0 ≤ W)
    {u : Q} (hu : u ≠ 0) :
    ∀ᶠ z in 𝓝 (p, u), TendsCAt k l
      (fun i y => (X i y.1).bill y.2) (fun y => (x y.1).bill y.2) z :=
  pre (p, u) (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    (h (p, 0, u) ⟨hp, ⟨le_rfl, hw⟩, hu⟩)

lemma Strong.stretch
    (h : Strong k K W l X x) {R : ι → P → ℝ} {r : P → ℝ} (hr : StrongNear k l R r K) :
    Strong k K W l (fun i p => (X i p).stretch (R i p)) (fun p => (x p).stretch (r p)) := by
  rintro ⟨p, z⟩ ⟨hp, hw, hu⟩
  filter_upwards [pre (p, z) contDiff_fst (hr p hp), h (p, z) ⟨hp, hw, hu⟩] with _ hr hx
  exact hr.bill_stretch hx

lemma CD.stretch (h : CD k K W x) {r : P → ℝ} (hr : ContDiff ℝ k r) :
    CD k K W (fun p => (x p).stretch (r p)) :=
  (h.strong.stretch (R := fun _ => r) (l := pure ()) (fun _ _ => fixed hr.contDiffAt)).cd

end Face

namespace Cell

variable {c : Cell P} {d : Cue P}

lemma Run.adjust {c' : Cell P} {d' : Cue P} {p : P} {r r' : ℝ} {x y z x' y' : Face} {δ : ℝ}
    (hz' : c'.Run k d' p r' x' y' δ)
    (hz : c.Run m d p r x z δ) (hy : c.Run m d p r x y δ)
    (he : c'.top d'.T = c.top d.T) : c'.Run k d' p r' x' (Face.adjust y' z y) δ := by
  apply hz'.change
  · exact fun w => ((hz'.right.spin w).sub (hz.right.spin w)).add (hy.right.spin w)
  · intro u hu
    change y'.bill u = y'.bill u - z.bill u + y.bill u
    rw [← hz.paid u hu, ← hy.paid u hu, sub_add_cancel]
  · intro w hw u hu
    change y'.psi (w, u) = y'.psi (w, u) - z.psi (w, u) + y.psi (w, u)
    rw [he] at hw
    rw [← hz.psi w hw u hu, ← hy.psi w hw u hu, sub_add_cancel]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {C : ι → Cell P} {K : Set P}

lemma Strong.read (h : Strong k K d l C c) {v : ℝ} (hv : v ∈ Icc 0 d.T) :
    Face.Strong k K (c.top v) l (fun i => (C i).read v) (c.read v) := by
  rintro ⟨p, w, u⟩ ⟨hp, hw, hu⟩
  filter_upwards [
    pre (p, w, u)
      (contDiff_fst.prodMk ((contDiff_const.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd))
      (h (p, (v, w), u) ⟨hp, hv, hw, hu⟩),
    pre (p, w, u)
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd))
      (h (p, (v, 0), u) ⟨hp, hv, ⟨le_rfl, hw.1.trans hw.2⟩, hu⟩)] with _ fw f
  exact ((f.clm (State.ψL 2)).clm Complex.reCLM).prodMk
    ((f.clm (State.ψL 3)).prodMk (fw.clm (State.ψL 4)))

lemma Plays.read_cd {r : P → ℝ} {x y : P → Face} (h : c.Plays k K r d x y) :
    Face.CD k K (c.top d.T) (c.read d.T) :=
  (h.strong.read (l := pure ()) ⟨h.good.pos.le, le_rfl⟩).cd

end Cell

end

/-!
## The basic cell perturbation lemma

We can vary inputs, and even angular scale through zero. Solutions
come with the exiting faces (including compatibility there). Use the
Goursat stability theorem once; below we pass to this theorem, in
particular setting up converging data and ensuring the Works conditions.
-/

section

def Cue.set {P : Type} (d : Cue P) (S : P → Beam) : Cue P := ⟨d.T, d.L, S⟩

variable {ι : Type} {l : Filter ι}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {c : Cell P} {d : Cue P} {k : ℕ} {K : Set P} {e : P → ℝ} {x y : P → Face}

variable {E : ι → P → ℝ} {S : ι → P → Beam} {X : ι → P → Face} {W : ℝ}

/-- Input stability data. Besides strong convergence, we need corner
compatibility for all perturbations on some uniform neighborhood
of the parameter set (no uniformity of the corner germs). -/
structure Perturb (k : ℕ) (K : Set P) (W : ℝ) (l : Filter ι)
    (e : P → ℝ) (d : Cue P) (x : P → Face)
    (E : ι → P → ℝ) (S : ι → P → Beam) (X : ι → P → Face) : Prop where
  scale : StrongNear k l E e K
  shear : ∀ᶠ p in 𝓝ˢ K, ∀ z : Sky, z.2 ≠ 0 →
    TendsCAt k l (fun i => Function.uncurry (S i)) (Function.uncurry d.S) (p, z)
  face : Face.Strong k K W l X x
  good (i : ι) : (d.set (S i)).Good K
  tone : ∀ᶠ a in l ×ˢ 𝓝ˢ K, (d.set (S a.1)).Tone a.2
  ready : ∀ᶠ a in l ×ˢ 𝓝ˢ K, (X a.1 a.2).Ready k (E a.1 a.2) d.start

/-! ### Input convergence implies trace convergence -/

lemma ingoing (he : StrongNear (k + 4) l E e K) (hd : d.Good K)
    (hs : ∀ᶠ p in 𝓝ˢ K, ∀ z : Sky, z.2 ≠ 0 →
      TendsCAt ((k + 4 : ℕ) : ℕ∞ω) l (fun i => Function.uncurry (S i)) (Function.uncurry d.S) (p, z))
    (hx : Face.Strong (k + 4) K W l X x)
    (hw : 0 ≤ W) (p : P) (hp : p ∈ K) (z : Sky) (hz : z.2 ≠ 0) :
    ∀ᶠ y in 𝓝 (p, z), Ingoing k l y.1 E e (fun _ _ => d.L) (fun _ => d.L) S d.S 0
      (fun i p => (X i p).bill) (fun p => (x p).bill) y.2 := by
  have hn : (k : ℕ∞ω) + 4 = ((k + 4 : ℕ) : ℕ∞ω) := by rw [Nat.cast_add, Nat.cast_ofNat]
  have hc : ContDiff ℝ ((k + 4 : ℕ) : ℕ∞ω) (fun y : P × ℝ => d.L y.2) :=
    (hd.cdL.comp contDiff_snd).of_le (WithTop.coe_le_coe.mpr le_top)
  filter_upwards [continuousAt_fst.eventually (he p hp),
    continuousAt_fst.eventually (hs.filter_mono (nhds_le_nhdsSet hp)),
    (continuousAt_fst.prodMk_nhds continuousAt_snd.snd).eventually (hx.bill hp hw hz),
    continuousAt_snd.snd.eventually_ne (show (p, z).2.2 ≠ 0 from hz)] with y he hs hb hy
  refine ⟨by simp, hy, ?_, ?_, ?_⟩ <;> rw [hn]
  · exact he
  · exact fun v _ => ⟨(hd.tilt_pos v _ hy).ne', hc.contDiffAt.tendsCAt, hs _ hy⟩
  · exact hb

lemma Perturb.broadcast (h : Perturb (k + 4) K W l e d x E S X) (hd : d.Good K)
    (hw : 0 ≤ W) (p : P) (hp : p ∈ K) (z : Sky) (hz : z.2 ≠ 0) :
    ∀ᶠ v in 𝓝 (p, z), TendsCAt k l
      (fun i (y : P × Sky) => broadcast (E i y.1) d.L (S i y.1) 0 (X i y.1).bill y.2)
      (fun y => broadcast (e y.1) d.L (d.S y.1) 0 (x y.1).bill y.2) v :=
  (ingoing h.scale hd h.shear h.face hw p hp z hz).mono fun _ hi => hi.tBroadcast

lemma Perturb.converges (h : Perturb (k + 4) K (c.top 0) l e d x E S X)
    (hd : d.Good K) (hw : 0 ≤ c.top 0) :
    Problem.Converges k l K (c.box d)
      (fun i p => (d.set (S i)).problem p (E i p) (X i p))
      (fun p => d.problem p (e p) (x p)) := by
  have hk : (k : ℕ∞ω) ≤ (k + 4 : ℕ) := by exact_mod_cast Nat.le_add_right k 4
  constructor
  · exact fun p hp => (h.scale p hp).mono fun _ h => h.of_le hk
  · intro a ha
    have cd : ContDiffAt ℝ k (fun y : P × Pt => lapse d.L y.2) a :=
      ((contDiffAt_lapse hd.cdL.contDiffAt ha.2.2.2).comp a contDiffAt_snd).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact fixed cd
  · rintro ⟨p, ⟨v, w⟩, u⟩ ⟨hp, hz, hv⟩
    obtain rfl : v = 0 := hv
    filter_upwards [pre (p, ((0 : ℝ), w), u)
      (contDiff_fst.prodMk (contDiff_snd.fst.snd.prodMk contDiff_snd.snd))
      (h.face (p, w, u) ⟨hp, hz.2⟩)] with _ ht
    exact (ht.of_le hk).snd.snd
  · exact fun a ha => pre a
      (contDiff_fst.prodMk (contDiff_snd.fst.fst.prodMk contDiff_snd.snd))
      (h.broadcast hd hw _ ha.1 (a.2.v, a.2.u) ha.2.1.2.2)

/-! ### Block stability -/

variable [GoursatAPI]

section

/-- Input regularity for perturbation through order k. -/
def cost (k : ℕ) := GoursatAPI.need k + 4

lemma cost_ge (k : ℕ) : k + 6 ≤ cost k := Nat.add_le_add_right (GoursatAPI.le_need k) 4

lemma can_lower (k : ℕ) : k ≤ cost k := (Nat.le_add_right _ _).trans (cost_ge _)

end

open Cell

/-- Vary inputs, on a fixed roof. A reference solution and compatible
corners are assumed. -/
lemma Cell.Plays.perturb [FiniteDimensional ℝ P]
    (hc : c.Plays (cost k) K e d x y)
    (hy : Face.CD (cost k) K (c.top d.T) y)
    (hK : IsCompact K)
    (h : Perturb (cost k) K (c.top 0) l e d x E S X) :
    ∃ (C : ι → Cell P) (Y : ι → P → Face),
      Face.Strong k K (c.top d.T) l Y y ∧
      Strong k K d l C c ∧
      (∀ᶠ i in l, (C i).top = c.top ∧
        (C i).Plays k K (E i) (d.set (S i)) (X i) (Y i)) ∧
      ∃ δ > 0, ∀ᶠ a in l ×ˢ 𝓝ˢ K,
        (C a.1).Run k (d.set (S a.1)) a.2 (E a.1 a.2) (X a.1 a.2) (Y a.1 a.2) δ := by
  have hn : GoursatAPI.need k ≤ cost k := Nat.le_add_right _ _
  have hw := hc.box.depth 0 ⟨le_rfl, hc.good.pos.le⟩
  obtain ⟨U, hus, ε, hε, hu⟩ := GoursatAPI.solve hK hc.box (hc.lower hn).reference
    (h.converges hc.good hw.le) ⟨1, zero_lt_one, (h.tone.and h.ready).mono
      fun a ha => ha.1.works (ha.2.lower hn) 1⟩
  let C (i) : Cell P := ⟨c.top, U i⟩
  have hs : Strong k K d l C c := hus
  -- Extend each readout by a correction vanishing on the physical depth range.
  let Y (i) (p) := Face.adjust ((C i).read d.T p) (c.read d.T p) (y p)
  have hk := can_lower k
  refine ⟨C, Y, (hs.read ⟨hc.good.pos.le, le_rfl⟩).adjust
    (hy.weaken hk Subset.rfl le_rfl), hs, ?_⟩
  have col := (hc.lower hk).collar_perturb hK (U := U) hs (hu.mono fun _ hp => hp.equiv)
  obtain ⟨δ, hδ, hle, hd, hc'⟩ := (small_pos.and ((small_le hε).and (hc.grown.and col))).exists
  have hyr : ∀ᶠ a in l ×ˢ 𝓝ˢ K,
      (C a.1).Run k (d.set (S a.1)) a.2 (E a.1 a.2) (X a.1 a.2) (Y a.1 a.2) δ := by
    filter_upwards [h.tone, h.ready, hu,
      tendsto_snd.eventually (hc.good.tone.and hd)] with a ht hr hs hd
    exact (run_read (c := C a.1) ht hr.toProper hc.box hδ.le (hs.shrink hle)).adjust
      (run_read hd.1 hd.2.left hc.box hδ.le hd.2.solves) hd.2 rfl
  refine ⟨?_, δ, hδ, hyr⟩
  filter_upwards [hc'.curry, hyr.curry] with i hc' hr
  exact ⟨rfl, plays_of_collar (h.good i) hc.box hδ
    (fun p hp => let ⟨a, b⟩ := hc'.self_of_nhdsSet p hp; ⟨a, b⟩) hr⟩

-- Immediate corollary, with same order budget as the weak-pulse case.

lemma canStabilize (k : ℕ) : CanStabilize k (cost (k + 1)) := by
  intro P _ _ _ K hK ι l c d x y hc hy X hx
  have hp : Perturb (cost (k + 1)) K (c.top 0) l (fun _ => 1) d x (fun _ _ => 1)
      (fun _ => d.S) X :=
    ⟨fun _ _ => fixed contDiffAt_const,
      hc.good.cdS.mono fun _ hp z hz =>
        ((hp z hz).of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt,
      hx.strong, fun _ => hc.good, tendsto_snd.eventually hc.good.tone, hx.ready⟩
  obtain ⟨C, Y, hy, hs, hc, δ, hδ, hr⟩ := hc.perturb hy hK hp
  have hk : k ≤ k + 1 := Nat.le_add_right _ _
  refine ⟨C, Y, ⟨hy.weaken hk Subset.rfl le_rfl, ?_⟩,
    hs.weaken hk Subset.rfl, hc.mono fun _ hi => ⟨hi.1, hi.2.lower hk⟩⟩
  filter_upwards [hr, hp.tone, tendsto_fst.eventually hc] with a run ht hc
  exact (run.exit ht hc.2.box hδ).lower hk

end

/-!
## Charges after a pulse and the weak crossing theorem

In a pulse of length of order r², one runs the profile cue in a
stretched frame with angular scale r. The departing face has
regular *unstretched* charges through r=0 by the scri pulse formula.
No division is needed: mass is given by the ordinary energy increment
and ψ₃ changes by a regular term times r². Back in the unstretched
frame, the limiting effect on the handed-off data is the jump.
-/

section

namespace Face

variable {P : Type}

/-- Restore charges from a stretched computation ending at Y. -/
def depart (d : Cue P) (p : P) (r : ℝ) (x Y : Face) : Face where
  mass := (x.jump d p).mass
  third u := x.third u + (r : ℂ) ^ 2 * shortThird r d.L (d.S p) x.bill (d.T, u)
  psi := Y.psi

variable {d : Cue P} {p : P} {r : P → ℝ}

lemma depart_zero {x y : Face} (h : y.psi = x.psi) : depart d p 0 x y = x.jump d p := by
  simp [depart, jump, h]

lemma ready_of_stretch {k : ℕ} {e : ℝ} {b : Shift} {x : Face}
    (hk : 1 ≤ k) (he : e ≠ 0)
    (h : (x.stretch e).Ready k e b) : x.Ready k 1 b := by
  have hr := h.stretch hk (e⁻¹)
  rwa [← stretch_mul, inv_mul_cancel₀ he, stretch_one] at hr

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {k : ℕ} {K : Set P} {W V : ℝ}
variable {x y : P → Face}

/-- The departure rule takes strongly convergent inputs (and the
already obtained stretched output) to strongly convergent output.
For mass: use `pay` without stretching its inputs or taking its shear
small; its mass is exactly the jumped mass by definition. For ψ₃:
use stability of the auxiliary short-pulse coefficient. -/
lemma Strong.depart {ι : Type} {l : Filter ι} {X Y : ι → P → Face} {R : ι → P → ℝ}
    (hd : d.Good K) (hw : 0 ≤ W) (hr : StrongNear (k + 4) l R r K)
    (hx : Strong (k + 4) K W l X x) (hy : Strong k K V l Y y) :
    Strong k K V l (fun i p => Face.depart d p (R i p) (X i p) (Y i p))
      (fun p => Face.depart d p (r p) (x p) (y p)) := by
  rintro ⟨p, w, u⟩ ⟨hp, hv, hu⟩
  have hi := ingoing hr hd (S := fun _ => d.S)
    (hd.cdS.mono fun _ hs z hz => ((hs z hz).of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt)
    hx hw p hp (d.T, u) hu
  have hk : (k : ℕ∞ω) ≤ (k + 4 : ℕ) := by exact_mod_cast Nat.le_add_right k 4
  have sr := pre (p, w, u) contDiff_fst (hr p hp)
  have st := pre (p, w, u) (contDiff_fst.prodMk contDiff_snd.snd) (hx.bill hp hw hu)
  let endSky (z : P × Sky) := (z.1, d.T, z.2.2)
  have hc : ContDiff ℝ k endSky :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)
  filter_upwards [(hc.continuous.tendsto (p, w, u)).eventually hi,
    sr, st, hy (p, w, u) ⟨hp, hv, hu⟩] with z hi sr st sy
  have hc := hc.contDiffAt (x := z)
  have pay := hc.tendsCAt.andThen hi.tPay
  have short := hc.tendsCAt.andThen hi.tShortThird
  have third := (st.of_le hk).snd.fst.add ((((sr.of_le hk).clm Complex.ofRealCLM).pow 2).mul short)
  exact pay.fst.prodMk (third.prodMk sy.snd.snd)

lemma CD.depart (hd : d.Good K) (hw : 0 ≤ W) (hr : ContDiff ℝ ((k + 4 : ℕ) : ℕ∞ω) r)
    (hx : CD (k + 4) K W x) (hy : CD k K V y) :
    CD k K V (fun p => Face.depart d p (r p) (x p) (y p)) :=
  (Strong.depart hd hw (R := fun _ => r) (l := pure ()) (fun _ _ => fixed hr.contDiffAt)
    hx.strong hy.strong).cd

end Face

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {c : Cell P} {d : Cue P} {k : ℕ} {K : Set P} {e : P → ℝ} {x y : P → Face}

/-! ### Departure rule in exact stretched runs -/

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma Cell.Run.depart {δ : ℝ} {p : P} {x y : Face}
    (h : c.Run k (d.amp e) p (e p) (x.stretch (e p)) y δ)
    (hl : Live d.L (d.S p) univ) (hx : x.Proper) :
    c.Run k (d.amp e) p (e p) (x.stretch (e p)) ((Face.depart d p (e p) x y).stretch (e p)) δ := by
  refine h.change h.right.spin (fun u hu => ?_) (fun _ _ _ _ => rfl)
  have hm := Trace.Weak.mass d.L (d.S p) x.bill (e p) (d.T, u)
  have hh := Trace.Weak.short (p := (d.T, u)) (hl.mono (subset_univ _)) hx.cash hu (e p)
  refine Prod.ext ((congrArg Bill.mass (h.paid u hu).symm).trans hm)
    (Prod.ext ((congrArg Bill.third (h.paid u hu).symm).trans (hh.trans ?_)) rfl)
  change (e p : ℂ) * x.third u + (e p : ℂ) ^ 3 * _ =
    e p * (x.third u + (e p : ℂ) ^ 2 * shortThird (e p) d.L (d.S p) x.bill (d.T, u))
  rw [mul_add, ← mul_assoc, ← pow_succ']

lemma Cell.Plays.depart
    (h : c.Plays k K e (d.amp e) (fun p => (x p).stretch (e p)) y)
    (hd : d.Good K) (hx : ∀ᶠ p in 𝓝ˢ K, (x p).Proper) :
    c.Plays k K e (d.amp e) (fun p => (x p).stretch (e p))
      (fun p => (Face.depart d p (e p) (x p) (y p)).stretch (e p)) := by
  obtain ⟨δ, hδ, hr⟩ := h.margin
  refine { h with margin := ⟨δ, hδ, ?_⟩ }
  filter_upwards [hr, hd.live, hx] with p run hl hx using run.depart hl hx

/-! ### The weak crossing -/

lemma perturb_stretched {ι : Type} {l : Filter ι} {X : ι → P → Face} {W : ℝ}
    (hk : 1 ≤ k) (hd : d.Good K) (hx : Face.Approximates k K W d.start l X x)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Perturb k K W l 0 (d.amp 0) (fun p => (x p).stretch 0)
      (fun i _ => r i)
      (fun i => (d.amp (fun _ => r i)).S)
      (fun i p => (X i p).stretch (r i)) := by
  have he : StrongNear k l (fun i _ => r i) 0 K := fun _ _ => .of_forall fun _ => tendsCAt_const hr
  refine ⟨he, ?_, hx.strong.stretch he, fun i => hd.amp contDiff_const, ?_, ?_⟩
  · refine hd.cdS.mono fun p hp z hz => ?_
    have hs := (hp z hz).of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    exact ((tendsCAt_const hr).clm Complex.ofRealCLM).mul hs.tendsCAt
  · filter_upwards [tendsto_snd.eventually hd.nearby] with a h
    exact (h.amp (r := fun _ => r a.1) contDiff_const).tone.self_of_nhdsSet _ rfl
  · filter_upwards [hx.ready] with a h
    have hs := h.stretch hk (r a.1)
    rwa [mul_one] at hs

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma Cue.amp_silent {e : P → ℝ} {p : P} (hz : e p = 0) : (d.amp e).S p = 0 := by
  funext z
  simp [amp, hz]

lemma canPulse [GoursatAPI] (k : ℕ) : CanPulse k (cost (k + 1)) := by
  intro P _ _ _ K hK W V hv hw ι l d hd ht r hr0 X x hx hp hreg
  have hr : Tendsto r l (𝓝 0) := hr0.mono_right nhdsWithin_le_nhds
  have hne : ∀ᶠ i in l, r i ≠ 0 := hr0 self_mem_nhdsWithin
  have hn := cost_ge (k + 1)
  have hn1 : 1 ≤ cost (k + 1) := by omega
  -- Stretched limit.
  obtain ⟨c, he, hpl, hc⟩ := Cell.exists_plane hn1 (hd.amp (r := 0) contDiff_const)
    ht (fun _ => Cue.amp_silent rfl) hp hv hw hreg
  have h0 : c.top 0 = W := by rw [he, taper.start]
  have h1 : c.top (d.amp 0).T = V := by
    change c.top d.T = V
    rw [ht, he, taper.finish]
  rw [← h0] at hx
  have cd : Face.CD (cost (k + 1)) K (c.top (d.amp 0).T) (fun p => (x p).stretch 0) :=
    (hx.strong.cd.weaken le_rfl Subset.rfl (by rw [h1, h0]; exact hw.le)).stretch contDiff_const
  -- Play perturbations at order at least 1.
  have pert := perturb_stretched hn1 hd hx hr
  obtain ⟨C, Y, hy, hs, hi, δ, hδ, hrun⟩ := hc.perturb cd hK pert
  rw [h0] at hx
  rw [h1] at hy
  -- Unstretch. By the departure rule in the plane limit, Z tends
  -- to the predicted jump.
  let Z i p := Face.depart d p (r i) (X i p) (Y i p)
  have hk : k ≤ k + 1 := by omega
  have hone : 1 ≤ k + 1 := by omega
  refine ⟨C, Z, c, ⟨?_, ?_⟩, (fun _ _ => rfl), hs.weaken hk Subset.rfl, he, hpl, hc.lower (by omega), ?_⟩
  · have eq : (fun p => (x p).jump d p) =
        fun p => Face.depart d p 0 (x p) ((x p).stretch 0) :=
      funext fun _ => (Face.depart_zero rfl).symm
    rw [eq]
    exact Face.Strong.depart hd (hv.trans hw).le (fun _ _ => .of_forall fun _ => tendsCAt_const hr)
      (hx.strong.weaken (by omega) Subset.rfl le_rfl)
      (hy.weaken hk Subset.rfl le_rfl)
  · -- Uniform compatibility in the unstretched frame.
    filter_upwards [hrun, pert.tone, hx.ready, tendsto_fst.eventually hi,
      tendsto_fst.eventually hne, tendsto_snd.eventually hd.live] with a run ht hx hi hne hl
    exact (Face.ready_of_stretch hone hne
      ((run.depart (e := fun _ => r a.1) hl hx.toProper).exit ht hi.2.box hδ)).lower hk
  · filter_upwards [hi, hx.ready.curry, hne] with i hi hx hne
    exact ⟨hi.1.trans he, ((hi.2.depart hd
      (hx.mono fun _ hp => hp.toProper)).squeeze hone hne).lower hk⟩

end

/-!
## Prescribing the extension at a parameter center

A solver only respects uniqueness on the box. For differentiating a
family through a known parameter center it can be convenient to match
even the particular extension fixed there. As with face readouts,
we can add an extension difference after checking agreement on the box.
-/

section

variable {s t : Pt → State} {k : ℕ}

/-! ### Adjustment at the center -/

lemma equiv_correct {u : Pt → State} (hs : IsEquiv s) (ht : IsEquiv t) (hu : IsEquiv u) :
    IsEquiv (fun z => s z - t z + u z) := by
  intro z hz d hd
  dsimp only
  rw [hs z hz d hd, ht z hz d hd, hu z hz d hd]
  change _ = State.turnL d (s z - t z + u z)
  rw [map_add, map_sub]
  rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {c : Cell P} {d : Cue P} {K : Set P} {e : P → ℝ} {x y : P → Face}

open Cell

lemma recenter [GoursatAPI] (hk : 2 ≤ k) {b : Cell P} {y' : P → Face}
    (hc : c.Plays k {0} (fun _ => e 0) (d.reindex (fun _ => 0)) (fun _ => x 0) y)
    (h : b.Plays k {0} e d x y') (ht : b.top = c.top) :
    ∃ (a : Cell P) (z : P → Face),
      a.top = c.top ∧ a.u 0 = c.u 0 ∧ a.Plays k {0} e d x z := by
  -- Grow a little before using uniqueness.
  obtain ⟨δ, hδ, hB, col, hb, hc'⟩ :=
    (small_pos.and (h.box.grow.and ((h.collar isCompact_singleton).and
      (h.grown.and hc.grown)))).exists
  have bs := (hb.self_of_nhdsSet 0 rfl).solves
  have cs : (d.problem 0 (e 0) (x 0)).Solves k ((b.box d).grow δ) (c.u 0) := by
    rw [box, ht]
    exact (hc'.self_of_nhdsSet 0 rfl).solves
  have col := col.self_of_nhdsSet 0 rfl
  have eq := unique hk hB h.good.cdL rfl (fun p hp hw => (col.slope.clear_grow hδ.le p hp hw).le) bs cs
  -- Adjust the extension.
  let a : Cell P := ⟨b.top, fun p z => b.u p z - b.u 0 z + c.u 0 z⟩
  have same (p) : EqOn (b.u p) (a.u p) (((b.box d).grow δ).set) := by
    intro z hz
    dsimp [a]
    rw [eq hz, sub_add_cancel]
  have center : a.u 0 = c.u 0 := by simp [a]
  refine ⟨a, a.read d.T, ht, center, h.good, h.box, ?_, ?_, δ, hδ, ?_⟩
  · rintro _ rfl
    have ht : a.top = c.top := ht
    rw [ht, center]
    exact hc.out 0 rfl
  · rintro z ⟨hp, hz⟩
    have hm := (b.box d).subset_grow hδ.le hz
    exact ((h.cd z ⟨hp, hz⟩).sub ((bs.cd _ hm).comp z contDiffAt_snd)).add
      ((cs.cd _ hm).comp z contDiffAt_snd)
  · filter_upwards [hb, h.good.tone] with p hp tone
    have cd (z) (hz : z ∈ ((b.box d).grow δ).set) : ContDiffAt ℝ k (a.u p) z :=
      ((hp.solves.cd z hz).sub (bs.cd z hz)).add (cs.cd z hz)
    refine run_read tone hp.left h.box hδ.le
      ⟨equiv_correct hp.solves.equiv bs.equiv cs.equiv, cd, fun z hz => ?_⟩
    have q := hp.solves.onSet z hz
    refine ⟨full_transfer (by omega) hB hz h.good.cdL (hp.solves.cd z hz)
      (cd z hz) (same p) q.full, ?_, ?_⟩
    · rw [← same p hz]; exact q.left
    · rw [← same p hz]; exact q.bot

/-- Solve through the reference, keeping even the chosen extension at the center. -/
lemma solve_exact [GoursatAPI] [FiniteDimensional ℝ P]
    (hk : 2 ≤ k) (hd : d.Good {0}) (he : ContDiffAt ℝ (cost k) e 0)
    (hc : c.Plays (cost k) {0} (fun _ => e 0) (d.reindex (fun _ => 0)) (fun _ => x 0) y)
    (hx : Face.CD (cost k) {0} (c.top 0) x)
    (hr : ∀ᶠ p in 𝓝ˢ ({0} : Set P), (x p).Ready (cost k) (e p) d.start) :
    ∃ (b : Cell P) (z : P → Face),
      b.top = c.top ∧ b.u 0 = c.u 0 ∧ b.Plays k {0} e d x z := by
  -- Perturbation by shrinking the parameter: evaluate data at
  -- r • p instead of p (so at r=0 we come into the fixed reference).
  let L := 𝓝[>] (0 : ℝ)
  let f (r : ℝ) (p : P) := r • p
  have hf (r) : ContDiff ℝ ∞ (f r) := contDiff_const.smul contDiff_id
  have hm (r) : MapsTo (f r) {0} {0} := by rintro _ rfl; exact smul_zero _
  have hs (p) : TendsCAt (cost k) L f (fun _ => 0) p := by
    have ht : Tendsto id L (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [zero_smul, id_eq, f] using
      ((tendsCAt_const (n := cost k) ht (x := p)).smul contDiffAt_id.tendsCAt)
  have ht : Tendsto (fun y => f y.1 y.2) (L ×ˢ 𝓝ˢ ({0} : Set P)) (𝓝ˢ {0}) := by
    rw [nhdsSet_singleton]
    exact (hs 0).tendsto
  have hs' (p : P × Sky) : TendsCAt (cost k) L (fun r y => (f r y.1, y.2))
      (fun y => (0, y.2)) p :=
    (tendsCAt_fst.andThen (hs p.1)).prodMk tendsCAt_snd
  have hp : Perturb (cost k) {0} (c.top 0) L (fun _ => e 0) (d.reindex (fun _ => 0))
      (fun _ => x 0) (fun r => e ∘ f r) (fun r => d.S ∘ f r) (fun r => x ∘ f r) := by
    refine ⟨fun _ _ => .of_forall fun p => (hs p).post he, Eventually.of_forall fun p z hz => ?_, ?_,
      fun r => hd.reindex (hf r) (hm r), (ht.eventually hd.tone).mono
        (fun _ h => ⟨h.live, h.first, h.last⟩), ht.eventually hr⟩
    · exact (hs' (p, z)).post
        ((hd.cdS.self_of_nhdsSet 0 rfl z hz).of_le (WithTop.coe_le_coe.mpr le_top))
    · intro p hp
      have ht : Tendsto (fun q => (0, q.2)) (𝓝 p) (𝓝 ((0 : P), p.2)) :=
        tendsto_const_nhds.prodMk_nhds continuousAt_snd
      filter_upwards [ht.eventually ((hx 0 rfl p.2 hp.2.1 hp.2.2).eventually (by simp))]
        with q hq using (hs' q).post hq
  obtain ⟨C, Y, _, _, hi, _⟩ := hc.read.perturb hc.read_cd isCompact_singleton hp
  -- Return to the original parameterization; fix the center.
  obtain ⟨r, hpos, htop, h⟩ := (small_pos.and hi).exists
  have h' : ((C r).reindex (f r⁻¹)).Plays k {0} (e ∘ (f r ∘ f r⁻¹)) (d.reindex (f r ∘ f r⁻¹))
      (x ∘ (f r ∘ f r⁻¹)) (Y r ∘ f r⁻¹) := h.reindex (hf r⁻¹) (hm r⁻¹)
  rw [show f r ∘ f r⁻¹ = id from funext (smul_inv_smul₀ hpos.ne')] at h'
  exact recenter hk (hc.lower (can_lower k)) h' htop

/-! ### A signed pulse followed by a regular cell -/

lemma canTwin [GoursatAPI] (k : ℕ) :
    CanTwin k (cost (cost (k + 2))) := by
  let m := cost (k + 2)
  let n := cost m
  have hkm : k + 2 ≤ m := can_lower _
  have hmn : m ≤ n := can_lower _
  intro d h x z ref hd ht hx hz he href W hw
  change x.Ready n 1 d.start at hx
  let V := ref.top 0
  have hv : 0 < V := href.box.depth 0 ⟨le_rfl, href.good.pos.le⟩
  -- Solve the pulse in the stretched frame. At zero, through
  -- that whole block, it is just the trivial planar solution.
  have cd_x {k : ℕ} {W : ℝ} : Face.CD k {(0 : ℝ)} W (fun _ => x) := by
    have he : x.pack = fun z => x.bill z.2 := by
      funext z; rw [Face.pack, Face.bill, hz]; rfl
    intro p _ z _ hu
    dsimp only
    rw [he]
    exact ((hx.cash.cd hu).of_le (WithTop.coe_le_coe.mpr le_top)).comp (p, z) (f := fun y => y.2.2)
      contDiffAt_snd.snd
  let X (r : ℝ) := x.stretch r
  let D := d.amp id
  have gd : D.Good {0} := hd.amp contDiff_id
  have rd (r : ℝ) : (X r).Ready n r D.start := by
    have hr := hx.stretch (by omega) r
    rwa [mul_one] at hr
  have h0 : (Cell.flat W V).Plays n {0} (fun _ => id 0) (D.reindex (fun _ : ℝ => 0))
      (fun _ => X 0) (fun _ => X 0) :=
    plays_flat (x := fun _ => x) (gd.reindex contDiff_const (fun _ _ => rfl)) ht
      (fun _ => Cue.amp_silent rfl) (Eventually.of_forall fun _ => hx.toProper)
      (fun _ => hz) hv hw
  obtain ⟨b, _, htb, hb0, hb⟩ := solve_exact (k := m) (x := X) (by omega)
    gd contDiffAt_id h0 (cd_x.stretch contDiff_id) (Eventually.of_forall rd)
  -- The exiting data, in unstretched normalization.
  let y (r : ℝ) := Face.depart d r r x (b.read D.T r)
  have hy0 : y 0 = x.jump d 0 := by
    apply Face.depart_zero
    rw [hz]
    funext a
    change (b.u 0 _).ψ 4 = 0
    rw [hb0]
    exact Flat.psi _
  have hend : b.top D.T = V := by
    rw [htb]
    change taper W V d.T = V
    rw [ht, taper.finish]
  have cd : Face.CD m {0} V y :=
    Face.CD.depart hd hv.le contDiff_id cd_x (by rw [← hend]; exact hb.read_cd)
  have hb' : b.Plays m {0} id D X (fun r => (y r).stretch r) :=
    hb.read.depart (x := fun _ => x) hd (Eventually.of_forall fun _ => hx.toProper)
  -- Compatibility universally available for the next block.
  -- Precisely at r=0 we cannot use invertibility; use the reference.
  have hy : ∀ᶠ r in 𝓝ˢ ({0} : Set ℝ), (y r).Ready m 1 h.start := by
    filter_upwards [hb'.exit] with r hr
    by_cases hne : r = 0
    · rw [hne, hy0]
      exact (href.lower hmn).enter.self_of_nhdsSet 0 rfl
    · rw [← he]
      exact Face.ready_of_stretch (by omega) hne hr
  -- Continue without any frame scaling.
  have hr0 : (ref.reindex (fun _ : ℝ => 0)).Valid m {0} (h.reindex (fun _ => 0))
      (fun _ => y 0) (fun _ => z 0) := by
    rw [hy0]
    exact (href.lower hmn).reindex contDiff_const (fun _ _ => rfl)
  obtain ⟨c, z', htc, hc0, hc⟩ := solve_exact (k := k + 2) (x := y) (e := fun _ => 1)
    (by omega) href.good contDiffAt_const hr0 cd hy
  exact ⟨b, c, y, z', cd.weaken (by omega) Subset.rfl le_rfl, hy0, htb, htc, hb0, hc0,
    hb'.lower (by omega), hc.lower (by omega)⟩

/-! ### Smooth upgrade at a parameter -/

lemma canUpgrade [GoursatAPI] : ∃ k, CanUpgrade k := by
  obtain ⟨k, _, smooth⟩ := GoursatAPI.smooth
  refine ⟨k, ?_⟩
  intro P _ _ d x y c p h hx hc
  have ht := h.good.tone.self_of_nhdsSet p rfl
  obtain ⟨δ, hδ, hr⟩ := h.margin
  have run := hr.self_of_nhdsSet p rfl
  let B := c.box d
  let R := d.problem p 1 (x p)
  have hs : R.Smooth B := by
    constructor
    · intro z hz
      filter_upwards [continuousAt_snd.eventually_ne (show z.u ≠ 0 from hz.2.2)] with a ha
      exact contDiffAt_lapse h.good.cdL.contDiffAt ha
    · intro z hz
      filter_upwards [continuousAt_snd.eventually_ne (show z.u ≠ 0 from hz.1.2.2)] with a ha
      exact (hx (a.w, a.u) ha).comp a (f := fun z => (z.w, z.u)) (contDiffAt_fst.snd.prodMk contDiffAt_snd)
    · intro z hz
      filter_upwards [continuousAt_snd.eventually_ne (show z.u ≠ 0 from hz.1.2.2)] with a ha
      exact contDiffAt_fill (Trace.sound 1 (ht.live.mono (subset_univ _)) run.left.cash ha).cdTrace
  obtain ⟨u, cd, σ, hσ, sol, eq⟩ := smooth h.box rfl hs (h.fenced rfl)
    ⟨δ, hδ, ht.works_of_corner run.left hc δ, run.solves⟩
  have eq := eq.mono (B.subset_grow hσ.le)
  let a : Cell P := ⟨c.top, fun _ => u⟩
  have valid (n) : a.Valid n {p} (d.reindex (fun _ => p)) (fun _ => x p) (a.read d.T) := by
    have sol : R.Solves n (B.grow σ) u := sol.of_le (WithTop.coe_le_coe.mpr le_top)
    refine ⟨h.good.reindex contDiff_const (fun _ _ => rfl), h.box, ?_,
      fun z hz => ((sol.ungrow hσ.le).cd _ hz.2).comp z contDiffAt_snd,
      σ, hσ, .of_forall fun _ => run_read { ht with } run.left h.box hσ.le sol⟩
    intro _ _ v hv u₀ hu
    change _ < (u ((v, c.top v), u₀)).speed _ _
    rw [@eq ((v, c.top v), u₀) ⟨hv, ⟨(h.box.depth _ hv).le, le_rfl⟩, hu⟩]
    exact h.out p rfl v hv u₀ hu
  exact ⟨u, a.read d.T p, cd, eq, valid, fun n => (valid n).read_cd⟩

end

/-! ## Providers -/

public theorem provideSupport : SupportAPI where
  widen := Cell.Plays.widen
  nearby := Cell.Plays.nearby
  squeeze := Cell.Plays.squeeze

public theorem provideEvolution [GoursatAPI] : EvolutionAPI where
  can k := ⟨cost (k + 1), le_trans (by omega) (cost_ge _), canStabilize k, canPulse k⟩

public theorem provideTwin [GoursatAPI] : TwinAPI where
  twin k := ⟨_, canTwin k⟩
  upgrade := canUpgrade

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
