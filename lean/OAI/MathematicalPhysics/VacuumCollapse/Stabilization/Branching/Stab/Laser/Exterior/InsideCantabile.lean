module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.InsideVoice
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Completing mean corrections

* `Refrain`: drifted phase source, with estimates available via
  tangent calculation in either mode.
* `Cantabile`: requirement on slow solve. Under this requirement
  the above and a valid phase solve suffice to hit (`Revue.coda`).
* `Revue.free`, `Revue.pin`: also applying the phase solver. This
  leaves pure slow requirements. For pinning see `DuetPlan`: get
  a provisional slow contribution and have a strategy for completing
  the slow solution with a broadcast.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
set_option genInjectivity false
set_option genSizeOf false

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Engine Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Completing mean corrections with phase -/

/-- A requested leading pin coefficient, in the current step. -/
def Engine.Badge.Exhibit {R} (J : Badge R) (n : ℕ) : Prop :=
  J.award ∧ J.flash ∧ n = 4

namespace Board

variable {θ : Turf}

/-- Effect of a mean correction on the phase equation. -/
structure Refrain (B : Board θ) (φ : Scalar) (z : Hy ℂ)
    (t : Hy Timbre) (w : Hy (Duo (Vox θ))) (e : Hy (Duo PhaseFn)) : Prop where
  source : B.PhaseSource z e
  equation : Ev (∀ i, ∀ x ∈ B.rays 10, e i x = t.2.1 i x + B.tiltV φ (w i) x)

def Shares (B : Board θ) (T : ℝ)
    (w : Hy (Duo (Vox θ))) (g : Slot B.key → Hy MeanFn) : Prop :=
  ∀ q, Ev (Set.EqOn (w q.2).1 (g q) (B.key.overlap q.1 T))

structure Registers (B : Board θ) (m : Mode) (L : Rates B.nCols) (n : ℕ)
    (J : Badge B.Ink) (s : Hy (Duo (Slow θ))) (c : Hy (Credit B.nCols)) : Prop where
  credit : ‖c‖ ≲[B.ω.sub] 1
  mute : m.tangent = false → Ev (L.pay c = 0)
  low : n = 2 → ∃ r : Hy (Duo (Slow θ)), Ev (J.col = B.alto m r 0 0) ∧ Ev (c = 0) ∧
    (B.slowSource m).Ok B.ω.slim 1 (s - B.ω.L • r)
  high : J.Exhibit n → Ev (J.label = B.alto m s 0 c)

/-- Slow requirement. Y is the stress incurred by the shift. -/
def Cantabile (B : Board θ) (o : Organ θ) (m : Mode) (L : Rates B.nCols) (n : ℕ)
    (t : Hy Timbre) (J : Badge B.Ink) (Y : Hy (Duo TenField)) (w : Hy (Duo (Vox θ))) : Prop :=
  ∃ (s : Hy (Duo (Slow θ))) (c : Hy (Credit B.nCols)),
    B.Backing o m B.ω.sub w s ∧ B.Registers m L n J s c ∧
    Ev (∀ i, ∀ x ∈ B.E, (t.1 i).1 x + (B.hum (w i).1 x - L.pay c i x) + Y i x = 0)

variable {B : Board θ} {o : Organ θ} {φ : Scalar}
variable {m : Mode} {n : ℕ} {t : Hy Timbre} {J : Badge B.Ink}
variable {Y : Hy (Duo TenField)} {w : Hy (Duo (Vox θ))}
variable {T : ℝ} {g : Slot B.key → Hy MeanFn}
variable {s : Hy (Duo (Slow θ))} {e : Hy (Duo PhaseFn)}

variable {L : Rates B.nCols} {c : Hy (Credit B.nCols)}

lemma Registers.col (k : B.ModeReady m) (h : B.Registers m L n J s c)
    (p : Hy (Duo (PhRaw B.count))) (hn : n = 2) :
    (B.space m).slow.Ok B.ω.slim 1 (B.alto m s p c - B.ω.L • J.col) := by
  obtain ⟨r,hc,h0,hr⟩ := h.low hn
  rw [ModeReady.space_slow]
  refine ⟨(B.slow_valid m).congr (k.slow hr) ?_, ?_⟩
  · filter_upwards [hc] with _ he
    rw [he]; rfl
  · refine Budget.of_bound _ (.trans (bound_zero_iff.mpr ?_) .zero)
    filter_upwards [hc,h0] with _ he hz
    simp [he, hz, alto]

lemma Registers.label (h : B.Registers m L n J s c)
    (p : Hy (Duo (PhRaw B.count))) (hn : J.Exhibit n) :
    (B.space m).slow.Ok B.ω.sub 0 (B.alto m s p c - J.label) := by
  rw [ModeReady.space_slow]
  refine ⟨(B.slow_valid m).congr (B.slow_valid m).zero ?_, ?_⟩
  · filter_upwards [h.high hn] with _ he
    rw [he]
    funext i
    simp [Mode.feed, alto]
  · refine Budget.of_bound _ (.trans (bound_zero_iff.mpr ?_) .zero)
    filter_upwards [h.high hn] with _ he
    simp [he, alto]

lemma slip_off (k : B.Axle) (v : Vox θ) {x} (hx : x ∉ B.chip) :
    B.slip φ v =ᶠ[𝓝 x] 0 := by
  filter_upwards [k.closed.isOpen_compl.mem_nhds hx] with y hy
  rw [slip, move, k.lamp_off hy, zero_smul, map_zero]
  rfl

lemma tiltV_lane (k : B.Seating φ) (v : Vox θ) (g : MeanFn)
    {x} (hx : x ∈ B.rays 10) (ho : x ∉ B.chip) (hg : v.1 x = g x) :
    B.tiltV φ v x = B.key.h B.fleet.phase g x := by
  have hz := B.D_scale φ (q := 0) 0
  rw [zero_smul,zero_smul] at hz
  rw [tiltV, Pi.sub_apply, Key.D, grad_congr (slip_off k.toAxle v ho), ← Key.D, hz,
    Pi.zero_apply, sub_zero, Key.h, hg, k.same hx]
  rfl

lemma phase_exchange {q : Slot B.key} {j : Half}
    {u : Hy View} {f : Hy MeanFn} {b : Hy PhaseFn}
    (h : Ev (∀ x ∈ B.key.aperture q.1 T,
      e q.2 x = u.2.1 x + B.key.h B.key.fleet.phase f x)) :
    B.key.PhaseAt q.1 T (0,e q.2,0) j 0 b ↔ B.key.PhaseAt q.1 T u j f b := by
  have hz := B.h_scale B.key.fleet.phase (g := 0) 0
  rw [zero_smul,zero_smul] at hz
  constructor
  · intro k
    refine ⟨k.regular, ?_⟩
    filter_upwards [k.eqn,h] with _ hk he x hx
    have g := hk x hx
    rw [he x ⟨hx.1,j,hx.2⟩, hz, Pi.zero_apply,add_zero] at g
    rw [g, neg_add_rev, add_comm (-_), add_assoc, neg_add_cancel, add_zero]
  · intro k
    refine ⟨k.regular, ?_⟩
    filter_upwards [k.eqn,h] with _ hk he x hx
    rw [he x ⟨hx.1,j,hx.2⟩, hz, Pi.zero_apply,add_zero, neg_add_rev, ←hk x hx]
    abel

variable {C : Cast B.count} {S : Hy Output} {u : B.Screens}
variable [Tracks] [Cusp.Engine]

namespace Revue

variable (k : B.Revue o φ m L C n .a T S u t)
include k

lemma inbox {j : Half} {b : Slot B.key → Hy PhaseFn}
    (r : B.Refrain φ m.z t w e) (sh : B.Shares T w g) :
    B.Inbox T e j b ↔ ∀ q, B.key.PhaseAt q.1 T (u q) j (g q) (b q) := by
  refine forall_congr' fun q => phase_exchange ?_
  filter_upwards [r.equation, sh q, k.face q, k.sheet.eq] with _ he hg hf ht x hx
  have a := k.seats.toAxle
  have hr := (a.balcony_aperture k.range hx.1).mp hx
  have hu : (u q).2.1 x = t.2.1 q.2 x := by
    rw [← hf.phase hx, ht]
    exact Set.indicator_of_mem hr _
  rw [hu, he _ x hr, tiltV_lane k.seats _ _ hr (a.balcony_off k.range hx.1) (hg hx.1)]
  rfl

end Revue

omit [Tracks] [Cusp.Engine] in
lemma close_cord {v : Vox θ} {i : Bool} {a : Timbre} {y F : TenField} {p : Scalar}
    (hm : ∀ x ∈ B.E, (a.1 i).1 x + (B.hum v.1 x - F x) + y x = 0)
    (hp : ∀ x ∈ B.rays 10, B.key.D φ p x = -(a.2.1 i x + B.tiltV φ v x)) :
    ((B.hears a i).1 + (B.chord φ v p F).1) + B.E.indicator y = 0 ∧
      (B.hears a i).2.1 + (B.chord φ v p F).2.1 = 0 := by
  simp only [hears, chord, closeView]
  constructor
  · rw [←Set.indicator_add',←Set.indicator_add']
    funext x
    by_cases hx : x ∈ B.E
    · rw [Set.indicator_of_mem hx]
      exact hm x hx
    · exact Set.indicator_of_notMem hx _
  · rw [←Set.indicator_add']
    funext x
    by_cases hx : x ∈ B.rays 10
    swap; · exact Set.indicator_of_notMem hx _
    rw [Set.indicator_of_mem hx]
    change a.2.1 i x + (B.tiltV φ v x + B.key.D φ p x) = 0
    rw [hp x hx, ←add_assoc, add_neg_cancel]

namespace Revue

variable [Sample.API] [Reduced.ReducedAPI]
variable (k : B.Revue o φ m L C n .a T S u t)
include k

lemma refrain [Wedge.Capsule.ForwardAPI]
    (h : B.Backing o m B.ω.sub w s) :
    ∃ e : Hy (Duo PhaseFn), B.Refrain φ m.z t w e := by
  obtain ⟨f,hf,he⟩ := k.amp.drift_source k.seats h
  refine ⟨_,(B.phaseScreen_valid m.z).add k.sheet.phase hf, ?_⟩
  filter_upwards [he] with _ he i x hx
  exact congrArg (_ + ·) (he i hx)

theorem coda {b d : Slot B.key → Hy PhaseFn}
    (h : B.Cantabile o m L n t J Y w) (sh : B.Shares T w g)
    (hy : Ev (∀ i, Y i = Y (m.channel i)))
    (r : B.Refrain φ m.z t w e)
    (hr : B.PhaseReturn m.pin φ m.z T e b d) :
    B.Coda o φ m L C J n T S Y g b d := by
  obtain ⟨s,c,hv,l,hm⟩ := h
  obtain ⟨p,hp,hd,hb⟩ := hr
  refine ⟨_, k.amp.admits.alto_coeff hv.ok hp l.credit k.live, l.col k.amp.admits p,
    fun a b d => l.label p ⟨a,b,d⟩, ?_, ?_⟩
  · intro q hq
    filter_upwards [k.amp.backing_edge hv, sh q,hb q] with _ he hg hp
    simp only [alto, Mode.feed, k.toSoundtrack.channel q.2 hq]
    have a := k.seats.toAxle
    exact ⟨fun _ hx => (he _ ⟨a.balcony k.range hx,
      a.balcony_off k.range hx⟩).trans (hg hx), hp, fun _ _ => rfl⟩
  · have hw : Ev (n = 2 → Rig.WaveZero S) :=
      ev_imp.mpr fun hn => k.eligible.low (ev_const.mp hn)
    filter_upwards [k.amp.alto_hit k.seats hv hp l.mute, hm, hy, r.equation,
      k.feed,k.sheet.eq,hw,hd false,hd true] with _ ha hm hy he hf ht hw d0 d1
    rw [ha]
    constructor
    · intro i
      simp only [Pi.add_apply]
      rw [← hf i, hy i, ht]
      refine close_cord (hm _) fun x hx => ?_
      rw [←he _ x hx]
      cases m.channel i
      · exact d0 x hx
      · exact d1 x hx
    · intro hn i
      simp [chord, closeView,hw hn i]

theorem refrain' [Wedge.Capsule.ForwardAPI] (h : B.Cantabile o m L n t J Y w) :
    ∃ e : Hy (Duo PhaseFn), B.Refrain φ m.z t w e :=
  have ⟨_,_,hb,_⟩ := h
  k.refrain hb

end Revue

abbrev Returns (B : Board θ) (T : ℝ) (n : ℕ) (C : Cast B.count)
    (f g : Slot B.key → Hy MeanFn) :=
  ∀ q, B.key.SendG q.1 T n (C.role q.1 q.2) (f q) (g q)

abbrev Begins (B : Board θ) (T : ℝ) (n : ℕ) (u : B.Screens)
    (f : Slot B.key → Hy MeanFn) :=
  ∀ q, B.key.SendF q.1 T n (u q) (f q)

theorem Revue.free [Sample.API] [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI]
    {v : Show θ} (k : B.Revue o φ m L C n .a T S u t)
    (b : B.PhasePlayer v φ)
    (hn : m.pin = false) (hc : C.kind ≠ .pin)
    (plan : ∀ f, B.Begins T n u f → ∃ (w : Hy (Duo (Vox θ))), ∃ g,
      B.Cantabile o m L n t J 0 w ∧ B.Shares T w g ∧ B.Returns T n C f g) :
    B.key.EFree T n C u ((B.rig o φ m L).Won B.port C J n .a S T) := by
  intro f hf
  obtain ⟨w,g,h,sh,ret⟩ := plan f hf
  obtain ⟨e,r⟩ := k.refrain' h
  refine ⟨g,ret,fun c d hb hd => Coda.free (k.coda h sh (.of_forall fun _ => rfl) r ?_) hc⟩
  rw [hn]
  exact b.free (hn ▸ k.amp.admits.allowed) k.range r.source
    ((k.inbox r sh).mpr hb) ((k.inbox r sh).mpr hd)

open Branching.Stab.Port SmoothBranching.Stab.Port Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control

abbrev ChorusForce := Cx (Ground (Ten ℝ))

/-- Pair of fields and slots inserted together. -/
def duet (song : Cx (Song θ)) : Duo (Vox θ) :=
  fun i => ((song (probe i)).u.uncurry,(song (probe i)).slots)

/-- Portion of stress owed to outgoing shift. -/
def owing (F : ChorusForce) (song : Cx (Song θ)) : Duo TenField :=
  fun i => (F (probe i)).uncurry - (song (probe i)).force.uncurry

abbrev ExtendsF (B : Board θ) (T : ℝ) (f : Slot B.key → Hy MeanFn) (F : Hy ChorusForce) :=
  ∀ q, Ev (Set.EqOn (F (probe q.2)).uncurry (f q) (B.fleet.diamond q.1 T))

abbrev Backed (B : Board θ) (o : Organ θ) (m : Mode) (w : Hy (Duo (Vox θ))) :=
  ∃ s : Hy (Duo (Slow θ)), B.Backing o m B.ω.sub w s

/-- Interface to slow solve for the pinned stage. w₀ is a provisional
contribution serving to fix phase offsets. -/
structure DuetPlan (B : Board θ) (o : Organ θ) (m : Mode) (L : Rates B.nCols) (n : ℕ)
    (T : ℝ) (t : Hy Timbre) (J : Badge B.Ink)
    (v : Show θ) (δ r : Hy ℝ) (dev : Fin B.count → Hy Device)
    (h : Fin B.count → Hy ℝ)
    (f : Slot B.key → Hy MeanFn) (w₀ : Hy (Duo (Vox θ))) : Prop where
  starter : B.Backed o m w₀
  opening : J.Exhibit n → Ev (w₀ = 0 ∧ ∀ i, Set.EqOn (t.2.1 i) 0 (B.rays 10))
  accompany (y : Bool → Fin B.count → Hy Density) :
    (∀ i j, Offset B.ω.sub (y i j)) → (J.Exhibit n → y = 0) →
    ∃ (F : Hy ChorusForce) (song : Hy (Cx (Song θ))), ∃ p Z,
      B.key.Twined m.z F ∧ B.ExtendsF T f F ∧
      B.key.Broadcast v δ r dev m.z h F y song p Z ∧
      B.Backed o m (duet song) ∧
      B.Cantabile o m L n t J (owing F song) (w₀ + duet song) ∧
      B.Shares T (w₀ + duet song) (fun q => (duet song q.2).1)

namespace Revue

variable {Γ : Seed B.key} {a : Hy (AmpRaw B.count)}
variable {v : Show θ} {δ r : Hy ℝ} {dev : Fin B.count → Hy Device}
variable {w₀ : Hy (Duo (Vox θ))} {e₀ : Hy (Duo PhaseFn)}
variable {F : Hy ChorusForce}

variable [Sample.API]
variable (k : B.Revue o φ m L C n .a T S u t)
include k

lemma slip_ok (h : B.Backed o m w) :
    Ev (∀ i, ∀ x ∈ B.E, DifferentiableAt ℝ (B.slip φ (w i)) x) := by
  obtain ⟨_,hb⟩ := h
  filter_upwards [k.amp.voicing hb (B.phase_valid m).zero] with _ hv i x hx
  exact (hv.clear.slip k.seats.toAxle (hv.range i) _ hx).differentiableAt (by simp)

lemma pays {H} (hoff : B.Handle v φ m.z T H)
    (hd : δ ≺ 1) (hr : r ≺ 1) {y} {song : Hy (Cx (Song θ))} {p Z}
    (hb : B.key.Broadcast v δ r dev m.z C.gain F y song p Z)
    (r₀ : B.Refrain φ m.z t w₀ e₀) (r₁ : B.Refrain φ m.z t (w₀ + duet song) e)
    (h₀ : B.Backed o m w₀) (h : B.Backed o m (duet song)) :
    B.key.Pays v song (H e) δ r (fun q => H e₀ q ∘ B.key.seam q.1 .back) := by
  refine hoff.pays r₀.source r₁.source hd hr (fun i => ?_) (fun i => ?_)
    (fun i j => (hb.channel i).reads j)
  · filter_upwards [r₀.equation,r₁.equation,k.slip_ok h₀,k.slip_ok h] with _ e₀ e₁ s₀ s x hx
    rw [Pi.sub_apply,e₀ _ _ hx,e₁ _ _ hx, Pi.add_apply,
      tiltV_add _ _ (s₀ _ _ hx.1) (s _ _ hx.1), ← add_assoc,add_sub_cancel_left]
    rfl
  · obtain ⟨_,hv⟩ := h
    filter_upwards [k.amp.backing_range hv] using fun _ z => (z i).frame.differentiable (by simp)

theorem pin [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI]
    (beam : B.Beams v φ (fun i => C.gain i • Γ i) a)
    (d : B.Drum φ Γ a C J)
    (hn : m.pin = true) (hp : C.kind = .pin)
    (hd : δ ≺ 1) (hr : r ≺ 1)
    (clear : J.Exhibit n → ∀ j i, B.key.Clear j n (C.role j i))
    (plan : ∀ f, B.Begins T n u f → (J.Exhibit n → ∀ q, Ev (f q = 0)) →
      ∃ w₀ : Hy (Duo (Vox θ)), B.DuetPlan o m L n T t J v δ r dev C.gain f w₀) :
    B.key.EPin T n C (fun i => C.gain i • Γ i) (B.key.exchange δ r dev C.gain)
      u ((B.rig o φ m L).Won B.port C J n .a S T) := by
  have ha : B.Allowed true m.z := hn ▸ k.amp.admits.allowed
  obtain ⟨H,h⟩ := beam.phase.pin ha k.range
  intro f ψ hf hψ flash
  obtain ⟨w₀,prep⟩ := plan f hf (fun e q => (flash q (clear e ..)).mono And.left)
  obtain ⟨_,hs⟩ := prep.starter
  obtain ⟨e₀,r₀⟩ := k.refrain hs

  -- At the selected first step both the incoming offset and the
  -- interior provisional phase vanish on duty.
  have off : ∃ y : Bool → Fin B.count → Hy Density,
      (∀ i j, Offset B.ω.sub (y i j)) ∧ (J.Exhibit n → y = 0) ∧
      ∀ q : Slot B.key, Ev (∀ l ∈ duty δ r, y q.2 q.1 l =
        (H e₀ q - ψ q) (B.key.seam q.1 .back l)) := by
    by_cases hx : J.Exhibit n
    · have he (i) : Ev (Set.EqOn (e₀ i) 0 (B.rays 10)) := by
        have hz := B.tiltV_scale φ (v := 0) 0
        rw [zero_smul, zero_smul] at hz
        filter_upwards [prep.opening hx, r₀.equation] with _ ho hr x hx
        rw [hr i x hx, ho.1, ho.2 i hx, Pi.zero_apply, zero_add, Pi.zero_apply, hz]; rfl
      refine ⟨0, fun _ _ _ _ => .zero, fun _ => rfl, fun q => ?_⟩
      filter_upwards [flash q (clear hx ..), h.zero r₀.source hd hr he q] with _ hz hq l hl
      rw [hz.2, sub_zero, hq l hl]; rfl
    · refine ⟨fun i j => (H e₀ (j,i) - ψ (j,i)) ∘ B.key.seam j .back, fun i j x hx => ?_,
        fun e => (hx e).elim, fun _ => .of_forall fun _ _ => rfl⟩
      exact (k.seats.core.offset k.range (h.inbox r₀.source (j,i)).regular x hx).sub
        (k.seats.core.offset k.range (hψ (j,i)) x hx)
  obtain ⟨y,hoy,hz,matchY⟩ := off
  obtain ⟨F,song,p,Z,ht,hx,hb,hb',hc,sh⟩ := prep.accompany y hoy hz
  obtain ⟨e,r₁⟩ := k.refrain' hc
  have pay := k.pays h hd hr hb r₀ r₁ prep.starter hb'
  refine ⟨B.key.delivery song Z (H e), ⟨(k.inbox r₁ sh).mp (h.inbox r₁.source), ?_⟩,
    hb.receipt k.range hx matchY pay⟩
  intro b w ho emit
  have hphase : B.PhaseReturn m.pin φ m.z T e (H e) b := by
    rw [hn]
    exact h.solve r₁.source ((k.inbox r₁ sh).mpr ho)
  obtain ⟨_,hshift⟩ := beam.shift k.amp.level ha k.range hd hr ht hb emit
  refine (k.coda hc sh ?_ r₁ hphase).pin k d hp (fun q => (emit q).poly) hshift
  have he : C.kind ≠ .nonlinear := by rw [hp]; decide
  exact .of_forall fun i => by rw [k.toSoundtrack.channel i (fun hi => (he hi).elim)]

end Revue
end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
