module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Arcade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# Extra tape tests through the emission belt

ADS `demit` (imaginary returns). We build additional tapes for the studio with
a formal variation. This file sets up their common mechanism as well as the
lowest (width-only) test.

Some uses here, for a valid varied calculation (`Theater`):
* The current has pitch (in particular inherits an improved width
  in the slow variable). So does the effective equation and the
  variation velocity.
* Suppose on a certain slab we have validated a new fiber test,
  preserved under multiplication subject to membership on the
  original tape at zero variation (`Varying`). In the fully compatible
  case this slab includes the whole echo ancestry; then we get a full
  deck and can e.g. test all action coefficients. Otherwise we get
  a muted deck (for testing action coefficients without waves).
* In the former case the outlet collar strategy applies if passing the
  test locally means being invariant through the variation (`Frost`).

These are tools towards conservation arguments; below the level of
detail of emission packets themselves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Hull Geo.Echo

variable [Zoom]

/-!
## Fiber tests

These are tests on dependence on spectators (the passive arguments).
We want to enforce a test in a region of spacetime. If the test defines
a stable subspace — invariant under closed linear span, even
barycentres — it is easy to transmit it back from child points in an echo.
Hence: heredity if moves stay in the region.

We need this both for a spectral identity and for a width.
-/

variable {B ρ : Type}

abbrev Film (ρ : Type) := Unit → (ρ → K) → KC

def frame (f : Strip Unit ρ) (X : K4) : Film ρ :=
  fun b p => f b (p, X)

/-- A fiber test, in a chamber U. -/
def Roll (U : Set K4) (P : Film ρ → Prop) (f : Strip Unit ρ) : Prop :=
  Good f ∧ ∀ X ∈ U, P (frame f X)

/-- Chamber for this purpose. -/
structure Prism (r : Track B) (U : Set K4) : Prop where
  wide : WideZ U
  still {f} : f ∈ r.cue → ∀ X ∈ U, ∀ b c, f b X = f c X
  inherit_test {ρ : Type} [Finite ρ] (π : Unit × (ρ → K) → B)
    {P} (s : Stable P) {E} (he : E ∈ r.move) {f} (h : Roll U P f) :
    ∀ X ∈ U, P (frame (Track.echo π E f) X)

/-- Muted track, for a test when we are not using waves. -/
def mute (r : Track B) : Track B := ⟨r.cue, ∅⟩

variable {r : Track B} {U : Set K4}

theorem Prism.mute {V} (h : Prism r U) (wv : WideZ V) (vu : V ⊆ U) :
    Prism (mute r) V :=
  ⟨wv, fun hf X hx => h.still hf X (vu hx), by rintro _ _ _ _ _ _ he; exact False.elim he⟩

section
variable [Finite ρ] {P : Film ρ → Prop}
variable [HullTheory]

theorem stable_roll (s : Stable P) : Stable (Roll U P) := by
  apply stable_good.forall_of_and
  intro X
  apply stable_good.forall_of_and
  intro _
  exact stable_good.comap s (normal_pull id fun _ => LiftsOn.id.pair (.const _))

variable {π : Unit × (ρ → K) → B}

omit [HullTheory] [Finite ρ] in
theorem Prism.signal (pr : Prism r U) (cl : r.Clear π) (one : P 1) (s : Stable P)
    {f} (hf : f ∈ r.cue) :
    Roll U P (Track.signal π f) := by
  refine ⟨cl.1 _ hf, fun X hx => ?_⟩
  let v := f (π ((), 0)) X
  have : frame (Track.signal π f) X = v • 1 := by
    funext b p
    exact (pr.still hf X hx _ _).trans (mul_one v).symm
  rw [this]
  exact s.smul v one

omit [HullTheory] in
theorem Prism.echo (pr : Prism r U) (cl : r.Clear π) (s : Stable P)
    {E} (he : E ∈ r.move) {f} (h : Roll U P f) :
    Roll U P (Track.echo π E f) :=
  ⟨(cl.2 E he).good h.1, pr.inherit_test _ s he h⟩

omit [HullTheory] [Finite ρ] in
theorem Roll.translate {f} (h : Roll U P f) (u : K4)
    (hu : ∀ X ∈ U, X + u ∈ U) : Roll U P (Strip.shift u f) := by
  refine ⟨fun b => ?_, fun X hx => h.2 _ (hu X hx)⟩
  exact (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const u))).post (h.1 b)

omit [HullTheory] in
theorem shift_inside (wu : WideZ U) :
    ∃ w, ∀ u, Price w u → ∀ X ∈ U, X + u ∈ U := by
  obtain ⟨p,b⟩ := wu
  exact ⟨p+1, fun u hu X hx => b X hx (by simpa [mem_disc] using hu.high (show p < p+1 by linarith))⟩

end

/-- Transmission through a short chord representation. -/
theorem child_test [IntegrationTheory] [Finite ρ]
    {ping : Ping} {p chart ζ H leg} {E : Move B}
    (h : ping.Spec chart p ζ H leg E) {a} (ha : a ∈ p.rows)
    {f : Strip Unit ρ} (hf : Good f) {P} (s : Stable P)
    (child : ∀ z, leg a z → P (frame f (chart z))) (π) :
    P (frame (Track.echo π E f) (chart a)) := by
  let v := mon (H - 1)
  let μ := boxZ (-v) v
  let F : K → Film ρ := fun t =>
    ping.weight a t • frame f (chart (ping.child a t))
  have vp : 0 < v := mon_pos _
  have span : -v ≤ v := (neg_nonpos.mpr vp.le).trans vp.le
  have rep : frame (Track.echo π E f) (chart a) = bary μ F := by
    funext b k
    have fl : Lifts (fun x => f b (k,x)) := (LiftsOn.pair (.const _) .id).post (hf b)
    refine (h.eq (π (b,k)) fl ha).trans ?_
    change integralZ _ _ = integralZ (boxZ (-v) v) (ping.integrand chart (fun x => f b (k,x)) a)
    refine volumeZ_eq_boxZ (a := -v) (b := v) (h.integrand_lifts ha fl) (fun _ => span) ?_
    intro t nz
    rw [boxZ_set_k, Set.uIcc_of_le span]
    have high := (h.exact_price ha (left_ne_zero_of_mul nz)).price.high
      (sub_lt_self H one_pos)
    have lt : |t| < v := (high.abs_lt (ExactPrice.mon _).low).trans_eq (abs_of_pos vp)
    exact abs_le.mp lt.le
  rw [rep]
  apply s.integral
  · intro b
    by_cases w : ping.Awake p
    · have key : ∀ z : K × (ρ → K),
          (a,z.1) ∈ p.rows ×ˢ (Set.univ : Set K) := fun _ => ⟨ha,trivial⟩
      refine (h.weight_lifts.comp ((LiftsOn.const a).pair LiftsOn.id.fst) (fun z _ => key z)).mul ?_
      exact (LiftsOn.id.snd.pair ((h.pos_lifts w).comp
        ((LiftsOn.const a).pair LiftsOn.id.fst) (fun z _ => key z))).post (hf b)
    · exact (LiftsOn.const 0).congr (by
        rintro ⟨t,k⟩ _
        dsimp [F]
        rw [Ping.weight_eq_zero w ha t, zero_mul])
  · intro t _
    by_cases nz : ping.weight a t = 0
    · simpa [F, nz] using s.zero
    exact s.smul _ (child _ (h.legal ha nz))

open Clip T.Glide in
theorem prism_of_arcade [IntegrationTheory] [Request] [Design] [Forecast]
    {b : Ann K} {z : Slip} (arc : Arcade b z false r) (wide : WideZ U)
    (range : ∀ X ∈ U, ∃ a, b.pocketChart a = X ∧ InRange z (a 2) ∧
      ∀ d, legL z a d → b.pocketChart d ∈ U) :
    Prism r U where
  wide := wide
  still := by
    intro _ cu X hx e e'
    obtain ⟨a,rfl,inr,_⟩ := range _ hx
    exact (arc.cue cu _ _ inr).still e e' (alcove_center b z a)
  inherit_test := by
    intro ρ _ π P s E he f h X hx
    obtain ⟨a,rfl,inr,leg⟩ := range _ hx
    rcases arc.move he with good | bad
    · obtain ⟨_, _, ping⟩ := good
      obtain ⟨_, sh⟩ := ping _ (a 3) inr
      exact child_test sh.toSpec (short_center z a) h.1 s
        (fun d l => h.2 _ (leg d l)) _
    · cases bad.1

/-!
## One improved width (and periods)

An improved passive-direction width can pass through compatible calculations
even when joint widths are charged much more. We ask for it in translation
profiles, based at every spectator and each spatial point of interest. Thus
the profile test itself only uses the disc at zero.
-/

structure Pitch where
  fee : ℝ
  turn : Set K

variable {V : Type} [Arcs V]

structure OnPitch (w : Pitch) (f : K → V) : Prop where
  hol : Hol f (disc w.fee 0)
  eq (t) : t ∈ w.turn → f t = f 0

namespace OnPitch
variable {w : Pitch}

theorem const (a : V) : OnPitch w (fun _ => a) := ⟨.const _, fun _ _ => rfl⟩

theorem mul {f g : K → KC} (hf : OnPitch w f) (hg : OnPitch w g) :
    OnPitch w (fun t => f t * g t) :=
  ⟨hf.hol.mul hg.hol, fun t h => by rw [hf.eq _ h, hg.eq _ h]⟩

section
variable [AddCommGroup V] [Module K V] [Prices V] [Cart V] {f g : K → V}

theorem add (hf : OnPitch w f) (hg : OnPitch w g) :
    OnPitch w (fun t => f t + g t) :=
  ⟨hf.hol.add hg.hol, fun t h => by rw [hf.eq _ h, hg.eq _ h]⟩

theorem sum {ι} (s : Finset ι) {f : K → ι → V}
    (hf : ∀ i ∈ s, OnPitch w (fun t => f t i)) :
    OnPitch w (fun t => ∑ i ∈ s, f t i) :=
  ⟨Hol.sum (fun i hi => (hf i hi).hol),
   fun t h => Finset.sum_congr rfl fun i hi => (hf i hi).eq t h⟩

theorem linear {V' : Type} [AddCommGroup V'] [Module K V'] [Prices V'] [Arcs V'] [Cart V']
    (hf : OnPitch w f) (L : V →ₗ[K] V') : OnPitch w (fun t => L (f t)) :=
  ⟨hf.hol.linear _, fun t h => by rw [hf.eq _ h]⟩

theorem integral [IntegrationTheory] {A B S} [Reps A B] [Reps V S]
    [AddCommGroup S] [Module ℝ S] [RepsCart V S] {μ : MeasureZ A} [μ.Finite]
    {f : K → A → V} (h : ∀ x ∈ μ.set, OnPitch w (fun t => f t x))
    (hl : ∀ t, LiftsOn (f t) μ.set) : OnPitch w (fun t => integralZ μ (f t)) :=
  ⟨hol_integralZ (fun x hx => (h x hx).hol) (fun t _ => (hl t).integrableZ),
    fun _ ht => integralZ_congr' fun x hx => (h x hx).eq _ ht⟩

open Filter in
theorem dif [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] {f : K → A → V} {x v : A}
    (hd : ∀ t ∈ disc w.fee 0, HasDifZ (f t) x v (difZ (f t) x v))
    (h : ∀ᶠ s in nhdsZ (0 : K), OnPitch w (fun t => f t (x + s • v))) :
    OnPitch w (fun t => difZ (f t) x v) where
  hol _ a d := arc_of_hasDifZ (fun _ ht => hd _ (d ht)) (h.mono fun _ hs => hs.hol a d)
  eq _ ht := difZ_congr_line (h.mono fun _ hs => hs.eq _ ht)

end
end OnPitch

/-- Keeping a pitch along a spectator direction. -/
def Resonant (w : Pitch) (v : ρ → K) (f : Film ρ) : Prop :=
  Good f ∧ ∀ k, OnPitch w (fun t => f () (k + t • v))

namespace Resonant

variable {w : Pitch} {v : ρ → K}

theorem one : Resonant w v 1 :=
  ⟨fun _ => .const _, fun _ => .const _⟩

theorem mul {f g : Film ρ} (hf : Resonant w v f) (hg : Resonant w v g) :
    Resonant w v (f * g) :=
  ⟨fun b => (hf.1 b).mul (hg.1 b), fun k => (hf.2 k).mul (hg.2 k)⟩

variable [Finite ρ] [HullTheory]

theorem stable : Stable (Resonant w v) := by
  apply stable_good.forall_of_and
  intro k
  have s : Stable (fun f : Film ρ => Good f ∧ Hol (fun t => f () (k + t • v)) (disc w.fee (0:K))) := by
    unfold Hol
    refine stable_good.forall_of_and fun _ => ?_
    refine stable_good.forall_of_and fun a => ?_
    refine stable_good.forall_of_and fun _ => ?_
    exact stable_arc () ((Arc.const k).add (a.smul (.const v)))
  have t : Stable (fun f : Film ρ => Good f ∧
      ∀ t ∈ w.turn, f () (k + t • v) = f () (k + (0:K) • v)) :=
    stable_good.forall_of_and fun _ => stable_good.forall_of_and fun _ => stable_eqAt ..
  exact (s.and t).congr fun _ => ⟨fun ⟨⟨g,a⟩,_,b⟩ => ⟨g,a,b⟩,
    fun ⟨g,a,b⟩ => ⟨⟨g,a⟩,g,b⟩⟩

end Resonant

theorem pitch_matrix {w : Pitch} {f : K → KM} :
    OnPitch w f ↔ ∀ i j, OnPitch w (fun t => f t i j) := by
  refine ⟨fun h i j => ⟨fun _ a d => h.hol a d i j, fun t ht => by rw [h.eq _ ht]⟩,
    fun h => ⟨fun _ a d i j => (h i j).hol a d,
      fun t ht => Matrix.ext fun i j => (h i j).eq t ht⟩⟩

/-!
## Pitch inheritance by currents
-/

open Studio
open J.Ward (shift shifted)

variable {σ : Type} [Finite σ] [Finite ρ] {s : Studio}

/-- A valid setting for echo tests and Ward currents. -/
structure Theater (r : s.Scene σ Unit ρ) (π : Seat Unit ρ → Sky)
    (i : ρ) (U : Set K4) : Prop where
  sky (j) : (r j).sky = π j
  valid : J.Ward.Valid r
  static (j u) : π (shift i j u) = π j
  silent : s.Silent
  recordable : s.Recordable
  clear : s.air.Clear π
  prism : Prism s.air U

def Plays (w : Pitch) (v : ρ → K) (U : Set K4) (f : Seat Unit ρ → K4 → V) : Prop :=
  ∀ k, ∀ X ∈ U, OnPitch w (fun t => f ((), k + t • v) X)

/-- Summed current. -/
def current (r : s.Scene σ Unit ρ) (i : ρ) (j : Seat Unit ρ) : J.Ward.VF :=
  (J.Ward.B r i j).eval s.cap

namespace Theater

variable {r : s.Scene σ Unit ρ} {π} {i} (h : Theater r π i U)
variable {w : Pitch} {v : ρ → K}

include h

theorem mild : Mild π := by
  rw [← funext h.sky]
  exact h.valid.mild

theorem fine_shift (u) : (shifted r i u).Fine where
  head j := h.valid.fine.head (shift i j u)
  g_uniform {d} hd b := by
    classical
    let c : Perch ρ := (Pi.single i u, 0)
    have add_c (p : Perch ρ) : p + c = (p.1 + Pi.single i u, p.2) :=
      Prod.ext rfl (add_zero _)
    have hu := h.valid.fine.g_uniform hd b
    suffices UniformZ s.room
        (fun p : Perch ρ => (r (b,(p+c).1)).g d (p+c).2) by
      simp_rw [add_c] at this
      exact this
    exact ⟨(LiftsOn.id.add (.const c)).post hu.lifts, fun p _ a d =>
      hu.hol (p+c) (a.add (.const c)) (fun _ ht => by simpa [mem_disc] using d ht)⟩
  f_uniform j := (h.silent.false j).elim
  g_bounded hd := (h.valid.fine.g_bounded hd).imp (fun _ b _ => b _)
  f_bounded j := (h.silent.false j).elim

private theorem deck [HullTheory] : s.Deck π (fun _ => Roll U (Resonant w v)) (σ := σ) := by
  have one : Roll U (Resonant w v) 1 := ⟨fun _ => .const _, fun _ _ => Resonant.one⟩
  refine ⟨h.mild, {
      down := s.down_domain
      stable := fun _ => stable_roll Resonant.stable
      one := one
      mul := fun _ a b => ⟨fun k => (a.1 k).mul (b.1 k), fun X hx => (a.2 X hx).mul (b.2 X hx)⟩
      signal := h.prism.signal h.clear Resonant.one Resonant.stable
      echo := fun he _ hf => h.prism.echo h.clear Resonant.stable he hf
      translate := ?_
    }, fun _ => one⟩
  obtain ⟨p,hp⟩ := shift_inside h.prism.wide
  exact ⟨p, fun _ a u hu => a.translate u (hp u hu)⟩

variable (g : ∀ {d}, d.size ≤ s.cap → Plays w v U (fun j => (r j).g d))

include g

private theorem script (u) :
    (shifted r i u).Script π (fun _ => Roll U (Resonant w v)) where
  fine := h.fine_shift _
  sky j := (h.sky _).trans (h.static ..)
  g {d} hd a b := by
    classical
    let f : Strip Unit ρ :=
      fun m z => (shifted r i u (m,z.1)).g d z.2 a b
    have l : Good f := fun m => ((h.fine_shift u).g_uniform hd m).lifts.entry a b
    change Roll U _ f
    refine ⟨l, fun X hx =>
      ⟨fun m => (LiftsOn.id.pair (.const X)).post (l m), fun k => ?_⟩⟩
    change OnPitch w (fun t => (r ((),k + t • v + Pi.single i u)).g d X a b)
    conv in k + _ + _ => rw [add_right_comm]
    exact pitch_matrix.mp (g hd _ X hx) a b
  f j := (h.silent.false j).elim

variable [HullTheory]

theorem pitch_current [J.WardTool] : Plays w v U (current r i) := by
  intro k X hx
  simp only [current, Series.eval, Finset.sum_apply]
  apply OnPitch.sum
  intro d hd
  have thin : d ∈ s.thin σ := by rw [h.silent.thin]; exact MI.mem_cap.mp hd
  have t := (h.valid.law.tape h.recordable h.deck (h.script g) thin).B
  exact ⟨fun _ a e m => ((t m).2 X hx |>.2 k).hol a e,
    fun _ ht => funext fun m => ((t m).2 X hx |>.2 k).eq _ ht⟩

theorem pitch_F : Plays w v U (fun j => (r j).F) := by
  have c := h.script g 0
  have : shifted r i 0 = r := by cases r; simp [shifted]
  rw [this] at c
  intro k X hx
  simp only [Take.F, Series.eval, Finset.sum_apply]
  apply OnPitch.sum
  intro d hd
  have thin : d ∈ s.thin σ := by rw [h.silent.thin]; exact MI.mem_cap.mp hd
  have t := h.recordable.eff h.deck c thin
  exact pitch_matrix.mpr fun a b => ((t a b).2 X hx).2 k

end Theater

/-!
## Joint widths and evaluation

We will also need joint widths throughout the variation. These are the
ordinary studio widths, without the sharp passive width improvement.
-/

variable {V₀ : Type} [AddCommGroup V] [Module K V] [Prices V] [Cart V]
    [Reps V V₀]

abbrev Warmth (w : ℝ) (f : Seat Unit ρ → K4 → V) :=
  UniformZ w (fun z : Perch ρ => f ((),z.1) z.2)

open J.Ward (dot gDot actDot)

/-- Differentiate on the spectator track. -/
def slope (i : ρ) (f : Seat Unit ρ → K4 → V) (j : Seat Unit ρ) (X : K4) : V :=
  dot i j (fun k => f k X)

namespace Warmth

variable {w : ℝ} {f : Seat Unit ρ → K4 → V}

open scoped Classical

omit [Finite ρ] in
theorem slope_eq (i : ρ) (j X) :
    slope i f j X = difZ (fun z : Perch ρ => f ((),z.1) z.2)
      (j.2,X) (Pi.single i 1,0) :=
  difZ_congr_line (.of_forall fun t => by simp [shift, ← Pi.single_smul])

theorem slope_has [ArcTheory] (h : Warmth w f) (i : ρ) (j X) :
    HasDifZ (fun t => f (shift i j t) X) 0 1 (slope i f j X) := by
  rw [slope_eq]
  refine (((h.hol (j.2,X)).at_disc mem_disc_self).hasDifZ _).congr_line ?_
  exact .of_forall fun t => by simp [shift, ← Pi.single_smul]

theorem slope_width [ArcTheory] [TransferTheory] [FilterTheory]
    [AddCommGroup V₀] [Module ℝ V₀] [RepsCart V V₀]
    (h : Warmth w f) (i : ρ) : Warmth w (slope i f) := by
  unfold Warmth
  simp_rw [slope_eq, Prod.mk.eta]
  exact ⟨(h.lifts.difZ_local (fun a _ => ⟨Set.subset_univ _, h.hol a⟩)).comp
    (LiftsOn.id.pair (.const _)) (fun _ _ => ⟨trivial,trivial⟩),
    fun z => (h.hol z).hol_difZ_const (.disc ..) _⟩

theorem slope_price [ArcTheory] (h : Warmth w f) {p} (hp : Price p f) (i : ρ) :
    Price (p - w) (slope i f) := by
  intro j X
  rw [slope_eq, ← add_zero p]
  exact (h.hol _).price_difZ_disc (fun _ _ => hp _ _) mem_disc_self <|
    price_prod_iff.mpr ⟨price_pi_iff.mpr fun k => by
      simp only [Pi.single_apply]; split
      · exact Price.one
      · exact Price.zero, Price.zero⟩

theorem slope_plays [ArcTheory] (h : Warmth w f) {p v} (hp : Plays p v U f) (i : ρ) :
    Plays p v U (slope i f) := by
  intro k X hx
  apply OnPitch.dif (f := fun t u => f (shift i ((),k+t•v) u) X)
    (fun t _ => h.slope_has i ((),k+t•v) X)
  exact .of_forall fun u => by
    simp only [smul_eq_mul, mul_one, zero_add, shift]
    conv in k + _ + _ => rw [add_right_comm]
    exact hp _ X hx

omit [Finite ρ] in
theorem total {ι : Type} {s : Finset ι} {f : ι → Seat Unit ρ → K4 → V}
    [AddCommGroup V₀] [Module ℝ V₀] [RepsCart V V₀]
    (h : ∀ i ∈ s, Warmth w (f i)) :
    Warmth w (fun j X => ∑ i ∈ s, f i j X) :=
  ⟨LiftsOn.sum (fun i hi => (h i hi).lifts),
   fun z => Hol.sum (fun i hi => (h i hi).hol z)⟩

end Warmth

def action (r : s.Scene σ Unit ρ) (j : Seat Unit ρ) : K4 → KC :=
  (J.Ward.act (r j)).eval s.cap

namespace Theater

variable {r : s.Scene σ Unit ρ} {π i} (h : Theater r π i U)
include h

theorem metric_width : Warmth s.room (fun j => (r j).g0) := by
  simp only [Take.g0, Series.eval]
  change Warmth _ (fun j X => (∑ d ∈ MI.cap _, (r j).g d) X)
  simp only [Finset.sum_apply]
  exact Warmth.total fun _ hd => h.valid.fine.g_uniform (MI.mem_cap.mp hd) ()

theorem F_width [RawTheory] [Logic.Theory] : Warmth s.w (fun j => (r j).F) := by
  simp only [Take.F, Series.eval]
  change Warmth _ (fun j X => (∑ d ∈ MI.cap _, (r j).eff d) X)
  simp only [Finset.sum_apply]
  exact Warmth.total fun _ hd =>
    (h.valid.works.joint h.valid.fine h.valid.mild).eff (MI.mem_cap.mp hd) ()

section
variable [J.WardTool]

theorem current_width : Warmth s.w (current r i) := by
  change Warmth _ (fun j X => (∑ d ∈ MI.cap s.cap, J.Ward.B r i j d) X)
  simp only [Finset.sum_apply]
  exact Warmth.total fun _ hd => (h.valid.law.wide (MI.mem_cap.mp hd)).B i ()

theorem action_width : Warmth s.w (action r) := by
  change Warmth _ (fun j X => (∑ d ∈ MI.cap s.cap, J.Ward.act (r j) d) X)
  simp only [Finset.sum_apply]
  exact Warmth.total fun _ hd => (h.valid.law.wide (MI.mem_cap.mp hd)).act ()

end

variable [ArcTheory]

theorem gdot_symm (hs : ∀ j, s.Symm (r j).g) (j X) : (gDot r i j X).IsSymm := by
  apply Matrix.ext
  intro a b
  have df (c d) : HasDifZ (fun t => (r (shift i j t)).g0 X c d) 0 1 (gDot r i j X c d) :=
    ((h.metric_width.slope_has i j X).apply c).apply d
  rw [Matrix.transpose_apply, ← (df b a).difZ, ← (df a b).difZ]
  apply difZ_congr_line
  refine .of_forall fun t => ?_
  simp only [Take.g0, Series.eval, Finset.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun d hd => (hs _ (MI.mem_cap.mp hd) X).apply ..

theorem pitch_velocity {w v}
    (g : ∀ {d}, d.size ≤ s.cap → Plays w v U (fun j => (r j).g d)) :
    Plays w v U (gDot r i ·) := by
  apply h.metric_width.slope_plays
  intro k X hx
  simp only [Take.g0, Series.eval, Finset.sum_apply]
  exact OnPitch.sum _ fun _ hd => g (MI.mem_cap.mp hd) k X hx

variable [TransferTheory] [FilterTheory]

theorem gdot_width : Warmth s.room (gDot r i ·) := h.metric_width.slope_width i

theorem actdot_width [J.WardTool] : Warmth s.w (actDot r i ·) :=
  h.action_width.slope_width i

end Theater

/-!
## Varying the tape

We introduce two real variables alongside the Pict key: the first is an
auxiliary parameter (a row index, interpolated in the reals); the second is
the variation parameter. The old tape is at variation zero.
-/

abbrev Pass := Fin 2
abbrev Index := Pict.Lens (Pass ⊕ Fin 2)

abbrev Key := Pict.Key Pass
abbrev DialKey := Index → K

def read (k : DialKey) : Key := Sum.elim (k <| .inl ·) (fun i => k (.inr (.inl i)))
def dial (s φ : K) (k : Key) : DialKey :=
  Pict.key (Sum.elim (Pict.pass k) ![s,φ]) (Pict.sky k)

abbrev slider : Index := .inr (.inr 0)
abbrev knob : Index := .inr (.inr 1)

@[simp] theorem read_dial (s φ k) : read (dial s φ k) = k :=
  funext fun i => by cases i <;> rfl

@[simp] theorem dial_read (k) : dial (k slider) (k knob) (read k) = k := by
  funext i
  rcases i with _ | (_ | i)
  · rfl
  · rfl
  · fin_cases i <;> rfl

@[simp] theorem dial_slider (s φ k) : dial s φ k slider = s := rfl
@[simp] theorem dial_knob (s φ k) : dial s φ k knob = φ := rfl
@[simp] theorem sky_read (k) : Pict.sky (read k) = Pict.sky k := rfl
@[simp] theorem sky_dial (s φ k) : Pict.sky (dial s φ k) = Pict.sky k := rfl

theorem shift_knob (s φ k t) :
    shift knob ((),dial s φ k) t = ((), dial s (φ+t) k) := by
  refine Prod.ext rfl (funext ?_)
  intro i
  simp only [shift, Pi.add_apply, Pi.single_apply]
  rcases i with _ | (_ | i)
  · rw [ite_eq_right (by simp [knob]), add_zero]; rfl
  · rw [ite_eq_right (by simp [knob]), add_zero]; rfl
  · fin_cases i
    · rw [ite_eq_right (by decide), add_zero]; rfl
    · rw [ite_eq_left (by rfl)]; rfl

theorem lens_static (j : Seat Unit Index) (u) :
    Pict.lens (shift knob j u) = Pict.lens j := by
  rcases j with ⟨⟨⟩,k⟩
  rw [← dial_read k, shift_knob]
  rfl

theorem lifts_read : Lifts read :=
  LiftsOn.pi (by rintro (_|_ ) <;> exact LiftsOn.id.apply _)

theorem lifts_dial {A R} [Reps A R] {S : Set A} {s φ k}
    (hs : LiftsOn s S) (hp : LiftsOn φ S) (hk : LiftsOn k S) :
    LiftsOn (fun a => dial (s a) (φ a) (k a)) S := by
  refine LiftsOn.pi ?_
  rintro (_ | (_ | i))
  · exact hk.apply _
  · exact hk.apply _
  · fin_cases i
    · exact hs
    · exact hp

abbrev Reel := Strip Unit Index
abbrev BaseReel := Strip Unit (Pict.Lens Pass)
abbrev BaseTape (γ : Type) := Pict.Cloth γ Pass

def rest (s : K) (f : Reel) : BaseReel :=
  fun b z => f b (dial s 0 z.1,z.2)

/-- Test the old tape at zero variation. -/
def Started (P : BaseReel → Prop) (f : Reel) : Prop := ∀ s, P (rest s f)

/-- Variation tape: old test plus fiber test. -/
def spin {γ} (U : Set K4) (P : BaseTape γ) (Q : Film Index → Prop) :
    Tape γ Unit Index :=
  fun d f => Roll U Q f ∧ Started (P d) f

theorem stable_spin [HullTheory] {γ} {P : BaseTape γ} {Q} {d}
    (pd : Stable (P d)) (sq : Stable Q) :
    Stable (spin U P Q d) :=
  (stable_roll sq).forall_of_and fun s =>
    (stable_roll sq).comap pd
      (((normal_pull id fun _ => (lifts_dial (.const s) (.const 0) LiftsOn.id.fst).pair
        LiftsOn.id.snd)).on (stable_roll sq))

structure Spins {γ} [Finite γ] (D : Set (MI γ)) (U : Set K4)
    (P : BaseTape γ) (Q : Film Index → Prop) : Prop where
  stable : Stable Q
  one : Q 1
  product {d e} : d+e ∈ D → ∀ X ∈ U, ∀ {f g : Reel}, Good f → Good g →
    Started (P d) f → Started (P e) g →
    Q (frame f X) → Q (frame g X) → Q (frame f X * frame g X)

namespace Spins

variable {γ : Type} [Finite γ] {D : Set (MI γ)} {P Q} (sp : Spins D U P Q)
include sp

theorem spin_one {d} (one : P d 1) : spin U P Q d 1 :=
  ⟨⟨fun _ => .const _, fun _ _ => sp.one⟩, fun _ => one⟩

theorem sound [HullTheory] {r : Track Sky} (pr : Prism r U)
    (cl : r.Clear (Pict.lens (τ := Pass ⊕ Fin 2)))
    (sd : r.Sound Pict.lens D P) :
    r.Sound Pict.lens D (spin U P Q) where
  down := sd.down
  stable hd := stable_spin (sd.stable hd) sp.stable
  one := sp.spin_one sd.one
  mul hd hf hg :=
    ⟨⟨fun b => (hf.1.1 b).mul (hg.1.1 b),
      fun X hx => sp.product hd X hx hf.1.1 hg.1.1 hf.2 hg.2 (hf.1.2 X hx) (hg.1.2 X hx)⟩,
      fun s => sd.mul hd (hf.2 s) (hg.2 s)⟩
  signal hf := ⟨pr.signal cl sp.one sp.stable hf, fun _ => sd.signal hf⟩
  echo he hd hf :=
    ⟨pr.echo cl sp.stable he hf.1, fun s => sd.echo he hd (hf.2 s)⟩
  translate := by
    obtain ⟨p,hp⟩ := shift_inside pr.wide
    obtain ⟨q,hq⟩ := sd.translate
    exact ⟨max p q, fun hd hf u hu =>
      ⟨hf.1.translate u (hp u (hu.mono (le_max_left ..))),
       fun s => hq hd (hf.2 s) u (hu.mono (le_max_right ..))⟩⟩

end Spins

abbrev Scene (s : Studio) (σ : Type) := s.Scene σ Unit Index
abbrev Home (s : Studio) (σ : Type) := s.Scene σ Unit (Pict.Lens Pass)

/-- The active fiber test; weight in its definition can depend on the slider.
`base` is the old tape on a scene `home`; here we record the identification
at zero variation and just require fiber test membership on the variation
inputs. -/
structure Varying (r : Scene s σ) (U : Set K4)
    (P : BaseTape (s.Tag σ)) (Q : Film Index → Prop) : Prop
    extends Spins (s.domain σ) U P Q where
  deck : s.Deck Pict.lens P
  base : ∃ b : Home s σ, b.Script Pict.lens P ∧
    ∀ u k, r ((),dial u 0 k) = b ((),k)
  input {d} : d.size ≤ s.cap → ∀ X ∈ U, ∀ i j,
    Q (fun _ k => (r ((),k)).g d X i j)

namespace Varying

variable {r : Scene s σ} {P Q} (v : Varying r U P Q)
  {A} (th : Theater r Pict.lens knob A)
include v th

theorem script : r.Script Pict.lens (spin U P Q) where
  fine := th.valid.fine
  sky := th.sky
  g {d} hd i j := by
    obtain ⟨b,sc,e⟩ := v.base
    refine ⟨⟨fun u => (th.valid.fine.g_uniform hd u).lifts.entry i j,
      fun X hx => v.input hd X hx i j⟩, fun u => ?_⟩
    change P d (fun _ z => (r ((),dial u 0 z.1)).g d z.2 i j)
    simp_rw [e]
    exact sc.g hd i j
  f j := (th.silent.false j).elim

variable [HullTheory]

/-- Can always use the tape, with the moves muted.
For use with `Valid.tape_act_quiet`. -/
theorem local_sound (wide : WideZ U) (sub : U ⊆ A) :
    (mute s.air).Sound Pict.lens (s.domain σ) (spin U P Q) :=
  v.toSpins.sound (th.prism.mute wide sub)
    ⟨th.clear.1, fun _ he => False.elim he⟩
    (v.deck.sound.forget (fun _ h => h) (fun _ h => False.elim h))

/-- If we have full width of coverage we can keep the moves. -/
theorem echoes (all : U = A) : s.Deck Pict.lens (spin U P Q) where
  mild := Pict.lens_mild
  wave hi := v.toSpins.spin_one (v.deck.wave hi)
  sound := v.toSpins.sound (all ▸ th.prism) th.clear v.deck.sound

theorem action [J.WardTool] (all : U = A) {d} (hd : d.size ≤ s.cap) (X) (hx : X ∈ U) :
    Q (fun _ k => J.Ward.act (r ((),k)) d X) := by
  have thin : d ∈ s.thin σ := by rw [th.silent.thin]; exact hd
  exact (th.valid.law.tape_act th.recordable (v.echoes th all) (v.script th) thin).1.2 _ hx

end Varying

/-- Footprint test for use at the outlet collar: setting the variation
to zero doesn't change the observed value of any reel that's passed
through the test. -/
def Frost (s : Studio) (P : BaseTape (s.Tag σ)) (Q : Film Index → Prop) (X : K4) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ ⦃f : Reel⦄, Good f → Started (P d) f → Q (frame f X) →
    ∀ u φ k, f () (dial u φ k,X) = f () (dial u 0 k,X)

namespace Frost
variable {P : BaseTape (s.Tag σ)} {Q X} (fr : Frost s P Q X)
include fr

theorem cold (hx : X ∈ U) {d} (hd : d.size ≤ s.cap) (j) :
    J.Ward.Cold knob j (spin U P Q) d X := by
  intro e he t f hf
  have g := fr (s.down_domain.mem hd he) hf.1.1 hf.2 (hf.1.2 X hx)
  rcases j with ⟨⟨⟩,k⟩
  rw [← dial_read k, shift_knob]
  simpa only [g _ (_ + _)] using g (k slider) (k knob) (read k)

variable {r : Scene s σ} {A} (th : Theater r Pict.lens knob A)
    (v : Varying r U P Q)
include th v

theorem velocity (hx : X ∈ U) (j) : gDot r knob j X = 0 := by
  have eq (t) : (r (shift knob j t)).g0 X = (r j).g0 X := by
    simp only [Take.g0, Series.eval, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d hd => Matrix.ext fun i l => ?_
    have le := MI.mem_cap.mp hd
    exact (fr.cold hx le j le_rfl t ((v.script th).g le i l)).symm
  simp [gDot, dot, eq]

theorem current_piece [HullTheory] [J.WardTool] (frozen : s.Frozen) (all : U = A)
    (hx : X ∈ U) {d} (hd : d.size ≤ s.cap) (small : s.count s.txn d ≤ 45) (j) :
    J.Ward.B r knob j d X = 0 := by
  have hc := fr.cold hx hd j
  have deck := v.echoes th all
  have thin : d ∈ s.thin σ := by rw [th.silent.thin]; exact hd
  exact (th.valid.law.collar th.recordable deck (v.script th) thin small hc
    (hc.lock deck hd frozen (fun t => (th.static j t).symm))).B

end Frost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp
