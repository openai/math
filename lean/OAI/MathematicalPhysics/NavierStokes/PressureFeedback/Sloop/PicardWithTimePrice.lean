module

public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Signature.Sig.Panel

/-!
# Picard with a time price

Shared by the momentum solve, the slip solve and the passive ball solve
(Paper III RX.e).

Very like `AsymptoticField.Signature.Sig.Picard`, again using the `Panel` fixed point engine,
but `Sig.Picard` asks that an arbitrary NI history be driven to an
NI history, while we impose fewer tests. We require
NI-preservation only on histories that besides being NI are analytic
also in time (along discs, within a cap); we also strengthen the
analytic test so as to maintain this analyticity under iteration.
Thus we need only consider *regular* histories: one can apply smooth
kernel estimates with parameters during iteration, for example.
Only the uniqueness estimate needs shorter histories, for restarting.

Positions are arbitrary: e.g., the spatial label plus a pitch offset.
The currency is a "local box" B of states (vector fields, on those
positions). In particular, closed under averages.

* `Engine`: hypotheses on a drive F.
* `Engine.solve`: `F.solve l g` solves the ODE with this drive,
  throughout the time band of leg l, starting from state g.
  Idea: the Picard operator preserves plots through the spacetime
  box, and even lands in a smaller translated box (translate by g,
  shrink by δ). Thus contracting, by analytic continuation in
  a difference direction (Sig).
* `Engine.solve_plot`: analytic dependence on g and F.
* `Engine.unique`: uniqueness from a date.
* `Trace.retime`: how to use uniqueness for replay.
* `Funded.tame`: time cap plus spatial widths (for B)
  give joint all-order rates.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop

open Analysis.AsymptoticField Sig Set Filter
open scoped FastCol Topology

variable [Scale]

/-- A leg of the itinerary, with a band `J` of dates including the start `a`. -/
structure Leg where
  J : Set 𝓡
  a : 𝓡

/-- Timing on a leg. `T` is the width (not frequency). -/
structure Timely (T : ℝ) (l : Leg) : Prop where
  pos : 0 < T
  op : OpenRep l.J
  ord : l.J.OrdConnected
  start : l.a ∈ l.J
  near {s t} : t ∈ l.J → ‖s - t‖ < T → s ∈ l.J
  dist {s t} : t ∈ l.J → s ∈ l.J → ‖s - t‖ ≤ 1

section

variable {l : Leg} {T : ℝ} {X : Type} {X₀ : ℕ → Type} [Model X X₀]

lemma Timely.move (h : Timely T l) {t d z : 𝓡} (ht : t ∈ l.J) (hd : ‖d‖ ≤ T) (hz : ‖z‖ < 1) :
    t + z * d ∈ l.J := by
  apply h.near ht
  rw [add_sub_cancel_left, norm_mul]
  exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left h.pos hz)

/-- History of states. -/
abbrev Script (X : Type) := 𝓡 × X → AsymptoticVector3

/-- Given current state and time, prescribe state time derivative. -/
abbrev Drive (X : Type) := 𝓡 → (X → AsymptoticVector3) → X → AsymptoticVector3

abbrev slice {Y : Type} (f : 𝓡 × X → Y) (t : 𝓡) (x : X) := f (t, x)

namespace Drive

/-- Evaluate the drive on the script, slice by slice. -/
def rhs (F : Drive X) (f : Script X) : Script X :=
  fun p => F p.1 (slice f p.1) p.2

/-- Picard operator. -/
def step (F : Drive X) (l : Leg) (g : X → AsymptoticVector3) (f : Script X) : Script X :=
  fun p => g p.2 + intervalIntegral l.a p.1 fun s => F s (slice f s) p.2

def solve (F : Drive X) (l : Leg) (g : X → AsymptoticVector3) : Script X :=
  fun p => limUnder atTop fun n => (step F l g)^[n] 0 p

end Drive

/-- Currency for a whole history.
NI history; state in B each time; analytic in time over the width T. -/
structure Funded (T : ℝ) (l : Leg) (S : Set X) (B : (X → AsymptoticVector3) → Prop)
    (f : Script X) : Prop where
  ni : NearlyInternalOn f (l.J ×ˢ S)
  spent {t} : t ∈ l.J → B (slice f t)
  cost {t} : t ∈ l.J → ∀ d : 𝓡, ‖d‖ ≤ T → ∀ x ∈ S, Disc (fun z => f (t + z * d, x))

/-- A plot through a box. -/
structure Lubric (S : Set X) (B : (X → AsymptoticVector3) → Prop)
    (g : 𝓡 → X → AsymptoticVector3) : Prop where
  mem {z} : ‖z‖ < 1 → B (g z)
  plot : Plot S g

/-- A disc of drives passes the plot test through time discs. A plot has
analytic dependence at every position; evaluating with the input state
following any plot in B, we require the output also to be a plot. -/
def Splash (T : ℝ) (l : Leg) (S : Set X) (B : (X → AsymptoticVector3) → Prop)
    (k : 𝓡 → Drive X) : Prop :=
  ∀ t ∈ l.J, ∀ d : 𝓡, ‖d‖ ≤ T →
    ∀ u, Lubric S B u → Plot S (fun z => k z (t + z * d) (u z))

/-- The inputs for the solve (besides a starting field in the box).
Smallness with gain δ. NI output on funded histories. Plot test. -/
structure Engine (T : ℝ) (l : Leg) (S : Set X) (B : (X → AsymptoticVector3) → Prop)
    (δ : 𝓡) (F : Drive X) : Prop where
  time : Timely T l
  box : LocalBox S B
  gain : Gain δ
  small {t u} : t ∈ l.J → B u → B (δ⁻¹ • F t u)
  ni {f} : Funded T l S B f → NearlyInternalOn (F.rhs f) (l.J ×ˢ S)
  splash : Splash T l S B (fun _ => F)

variable {S : Set X} {B : (X → AsymptoticVector3) → Prop} {δ : 𝓡} {F : Drive X}
  {f : Script X} {g : X → AsymptoticVector3}

/-! ### The contracting Picard map -/

namespace Funded

private lemma freeze (h : LocalBox S B) (hg : B g) :
    Funded T l S B (fun p => g p.2) :=
  ⟨(h.ni hg).liftRight, fun _ => hg, fun _ _ _ x _ => Disc.const (g x)⟩

lemma box (hl : Timely T l) (h : LocalBox S B) :
    BoxOn (l.J ×ˢ S) (Funded T l S B) where
  zero := freeze h h.zero
  add _ _ a b :=
    ⟨a.ni.add b.ni, fun t => h.add (a.spent t) (b.spent t),
      fun t d e x m => (a.cost t d e x m).add (b.cost t d e x m)⟩
  smul c _ hc a :=
    ⟨(NearlyInternalOn.const c).smul a.ni, fun t => h.smul hc (a.spent t),
      fun t d e x m => (Disc.const c).smul (a.cost t d e x m)⟩
  bound := h.bound.imp fun _ m _ hf _ hx => m (hf.spent hx.1) _ hx.2
  closed _ _ a hab :=
    ⟨niOn_of_tendstoUniformlyOn (fun i => (a i).ni) hab,
      fun t => h.closed (fun i => (a i).spent t)
        ((hab.comp (fun x => (_, x))).mono fun _ m => ⟨t, m⟩),
      fun t d e x m => Disc.of_tendsto (fun i => (a i).cost t d e x m)
        (fun _ z => hab.tendsto_at ⟨hl.move t e z, m⟩)⟩

end Funded

lemma average (h : LocalBox S B) {a b : 𝓡} (d : ‖b - a‖ ≤ 1)
    (hs : ∀ t ∈ uIcc a b, B (slice f t))
    (hn : NearlyInternalOn f (uIcc a b ×ˢ S)) :
    B (fun x => intervalIntegral a b fun t => f (t, x)) := by
  have stretch {u : 𝓡} (hu : u ∈ Icc 0 1) : a + u * (b - a) ∈ uIcc a b :=
    (convex_uIcc (𝕜 := 𝓡) _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hu
  have h₁ := h.avg (fun u hu => hs _ (stretch hu)) (hn.comp
    (((NearlyInternalOn.const a).add
      (NearlyInternalOn.id.fst.mul (.const (b - a)))).prod NearlyInternalOn.id.snd)
    (fun _ hu => ⟨stretch hu.1, hu.2⟩))
  exact h.congr (h.smul d h₁) fun x hx =>
    (intervalIntegral_unit (hn.holdRight hx)).symm

def span (a : 𝓡) (f : Script X) : Script X :=
  fun p => intervalIntegral a p.1 fun s => f (s, p.2)

lemma Funded.span (hf : Funded T l S B f) (hl : Timely T l) (h : LocalBox S B) :
    Funded T l S B (span l.a f) where
  ni := (hf.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd)
    (fun _ m => ⟨hl.ord.uIcc_subset hl.start m.1.1 m.2, m.1.2⟩)).ci (.const _) NearlyInternalOn.id.fst
  spent ht :=
    have s := hl.ord.uIcc_subset hl.start ht
    average h (hl.dist hl.start ht) (fun _ hs => hf.spent (s hs))
      (hf.ni.mono (prod_mono s Subset.rfl))
  cost ht d hd x hx :=
    Disc.primitive (f := fun s => f (s, x)) (hf.cost ht d hd x hx)
      hl.ord (hf.ni.holdRight hx) hl.start
      (fun _ => hl.move ht hd)

lemma Funded.line (hf : Funded T l S B f) (hl : Timely T l)
    {t d} (ht : t ∈ l.J) (hd : ‖d‖ ≤ T) :
    Lubric S B (fun z => slice f (t + z * d)) :=
  ⟨fun hz => hf.spent (hl.move ht hd hz), fun x hx => hf.cost ht d hd x hx⟩

lemma Splash.fixed {k : 𝓡 → Drive X} (p : Splash T l S B k) (h : Timely T l)
    {t} (ht : t ∈ l.J) (u) (hu : Lubric S B u) : Plot S (fun z => k z t (u z)) := by
  simpa only [mul_zero, add_zero] using p t ht 0 (by simpa using h.pos.le) u hu

namespace Engine

lemma drop (h : Engine T l S B δ F) (hf : Funded T l S B f) :
    Funded T l S B (δ⁻¹ • F.rhs f) where
  ni := (NearlyInternalOn.const δ⁻¹).smul (h.ni hf)
  spent ht := h.small ht (hf.spent ht)
  cost ht d hd x hx :=
    (Disc.const δ⁻¹).smul (h.splash _ ht d hd _ (hf.line h.time ht hd) x hx)

private lemma drop_step (h : Engine T l S B δ F) (hf : Funded T l S B f) :
    Funded T l S B (δ⁻¹ • (F.step l g f - fun p => g p.2)) := by
  apply (Funded.box h.time h.box).congr ((h.drop hf).span h.time h.box)
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  simp only [Pi.smul_apply, Pi.sub_apply, Drive.step, add_sub_cancel_left]
  exact intervalIntegral_smul
    (((h.ni hf).holdRight hx).mono (h.time.ord.uIcc_subset h.time.start ht)) δ⁻¹

private lemma step_plot {k : 𝓡 → Drive X} (h : ∀ z, ‖z‖ < 1 → Engine T l S B δ (k z))
    (p : Splash T l S B k) {r : 𝓡 → X → AsymptoticVector3} (hr : Plot S r)
    {u : 𝓡 → Script X}
    (hu : ∀ z, ‖z‖ < 1 → Funded T l S B (u z)) (hp : Plot (l.J ×ˢ S) u) :
    Plot (l.J ×ˢ S) (fun z => (k z).step l (r z) (u z)) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have a := (h 0 (by simp)).time
  have sub := a.ord.uIcc_subset a.start ht
  apply (hr x hx).add
  apply Disc.ci
  · intro s m
    exact p.fixed a (sub m) (fun z => slice (u z) s)
      ⟨fun hz => (hu _ hz).spent (sub m), fun y hy => hp (s, y) ⟨sub m, hy⟩⟩ x hx
  · intro z hz
    exact (((h z hz).ni (hu z hz)).holdRight hx).mono sub

private lemma strict (h : Engine T l S B δ F) (hg : B g) :
    (Panel.field (l.J ×ˢ S) AsymptoticVector3).Strict (Funded T l S B) ‖δ‖ (F.step l g) :=
  (Funded.box h.time h.box).panel.strict_of_gain
    (fun _ hu hp => Panel.field_plot.mpr (step_plot (k := fun _ => F) (r := fun _ => g)
      (fun _ _ => h) h.splash (fun x _ => Disc.const (g x)) hu
      (Panel.field_plot.mp hp)))
    h.gain (Funded.freeze h.box hg) (fun _ a => drop_step h a)

lemma solve_plot {k : 𝓡 → Drive X} (h : ∀ z, ‖z‖ < 1 → Engine T l S B δ (k z))
    (p : Splash T l S B k) {r : 𝓡 → X → AsymptoticVector3} (hr : Lubric S B r) :
    Plot (l.J ×ˢ S) (fun z => (k z).solve l (r z)) :=
  Panel.field_plot.mp <| Panel.plot_fp (fun z hz => strict (h z hz) (hr.mem hz))
    fun _ a b => Panel.field_plot.mpr (step_plot h p hr.plot a (Panel.field_plot.mp b))

end Engine

/-- A trace on any set of dates, e.g. a restart on a closed interval.
Derivative is a full germ, not one-sided. -/
structure Trace (J : Set 𝓡) (S : Set X) (B : (X → AsymptoticVector3) → Prop)
    (F : Drive X) (f : Script X) : Prop where
  spent {t} : t ∈ J → B (slice f t)
  ni : NearlyInternalOn f (J ×ˢ S)
  ni_rhs : NearlyInternalOn (F.rhs f) (J ×ˢ S)
  ode {t x} : t ∈ J → x ∈ S → HasDerivAt (fun s => f (s, x)) (F t (slice f t) x) t

/-- Output of the engine. -/
structure Manifest (T : ℝ) (l : Leg) (S : Set X) (B : (X → AsymptoticVector3) → Prop)
    (F : Drive X) (g : X → AsymptoticVector3) (f : Script X) : Prop
    extends Funded T l S B f, Trace l.J S B F f where
  launch : EqOn (slice f l.a) g S

lemma Engine.solve (h : Engine T l S B δ F) (hg : B g) :
    Manifest T l S B F g (F.solve l g) := by
  let f := F.solve l g
  have hf : Funded T l S B f := (strict h hg).fp_mem
  have e : EqOn f (F.step l g f) (l.J ×ˢ S) := Panel.field_same.mp (strict h hg).fp_eq
  have hd := h.ni hf
  refine { hf with
    ni_rhs := hd
    ode := ?_
    launch := ?_ }
  · intro t x ht hx
    have hm := hd.holdRight hx
    have n := h.time.op.isOpen.mem_nhds ht
    have dr := ((hasDerivWithinAt_intervalIntegral h.time.ord
      hm h.time.start ht).hasDerivAt n).const_add (g x)
    exact dr.congr_of_eventuallyEq
      (mem_of_superset n (fun _ hs => e (show (_, x) ∈ _ from ⟨hs, hx⟩)))
  · intro x hx
    simpa [Drive.step] using e (show (l.a, x) ∈ _ from ⟨h.time.start, hx⟩)

lemma Engine.unique (h : Engine T l S B δ F) {J : Set 𝓡} {k}
    (hf : Trace J S B F f) (hk : Trace J S B F k)
    (hs : J ⊆ l.J) (hj : J.OrdConnected)
    {a} (ha : a ∈ J) (hsame : EqOn (slice f a) (slice k a) S) :
    EqOn f k (J ×ˢ S) := by
  have b := h.box.panel
  have close (n : ℕ) : ∀ t ∈ J, Within B (‖δ‖ ^ n) (slice f t - slice k t) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact fun _ ht => b.within (h.box.sub (hf.spent ht) (hk.spent ht))
    | succ n ih =>
      have lip (s) (m : s ∈ J) :
          Within B (‖δ‖ * ‖δ‖ ^ n) (F s (slice f s) - F s (slice k s)) := by
        apply Panel.Rig.lip _ b b
          (fun _ hp => b.within_of_scale h.gain.ne (h.small (hs m) hp))
          (hf.spent m) (hk.spent m) (ih s m)
        exact fun u hu pu => Panel.field_plot.mpr
          (h.splash.fixed h.time (hs m) u ⟨fun hz => hu _ hz, Panel.field_plot.mp pu⟩)
      -- The state difference integrates that RHS difference. Average
      -- any allowed rescaling c⁻¹ into B; hence improve the power.
      rw [pow_succ']
      intro t ht
      refine ⟨by positivity, fun c hc => ?_⟩
      have sub := hj.uIcc_subset ha ht
      refine h.box.congr (average h.box (f := c⁻¹ • (F.rhs f - F.rhs k))
        (h.time.dist (hs ha) (hs ht))
        (fun s m => (lip s (sub m)).scale hc)
        (((NearlyInternalOn.const c⁻¹).smul (hf.ni_rhs.sub hk.ni_rhs)).mono
          (prod_mono sub Subset.rfl))) ?_
      intro x hx
      refine (intervalIntegral_eq_sub_of_deriv hj
        ((NearlyInternalOn.const c⁻¹).smul ((hf.ni.sub hk.ni).holdRight hx))
        (fun s m => ?_) ha ht).trans ?_
      · exact ((hf.ode m hx).sub (hk.ode m hx)).const_smul c⁻¹
      · rw [show f (a, x) = k (a, x) from hsame hx, sub_self, smul_zero, sub_zero]
        rfl
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have w := Within.of_limit
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg δ) h.gain.small)
    (Eventually.of_forall fun n => close n t ht)
  exact Panel.field_same.mp (w.same b) hx

/-- Retiming, if the states fit the new box too and read the same
(rescaled) drive on the new dates. -/
lemma Trace.retime {K J : Set 𝓡} {C G} (h : Trace J S B F f)
    {a d : 𝓡} (hm : MapsTo (fun t => a + d * t) K J)
    (hb : ∀ t ∈ K, C (slice f (a + d * t)))
    (hg : ∀ t ∈ K, let u := slice f (a + d * t)
      EqOn (G t u) (d • F (a + d * t) u) S) :
    Trace K S C G (fun p => f (a + d * p.1, p.2)) :=
  have hn : NearlyInternalOn (fun p => (a + d * p.1, p.2)) (K ×ˢ S) :=
    ((NearlyInternalOn.const a).add
      ((NearlyInternalOn.const d).mul NearlyInternalOn.id.fst)).prod NearlyInternalOn.id.snd
  have ms : MapsTo (fun p => (a + d * p.1, p.2)) (K ×ˢ S) (J ×ˢ S) :=
    fun _ k => ⟨hm k.1, k.2⟩
  ⟨hb _, h.ni.comp hn ms,
    ((NearlyInternalOn.const d).smul (h.ni_rhs.comp hn ms)).congr (fun _ hp => hg _ hp.1 hp.2),
    fun {t x} ht hx => by
      change HasDerivAt _ (G t (slice f (a + d * t)) x) t
      rw [hg t ht hx]
      have e : HasDerivAt (fun z => a + d * z) d t := by
        simpa using ((hasDerivAt_id' t).const_mul d).const_add a
      exact (h.ode (hm ht) hx).scomp t e⟩

lemma Trace.mono {K J : Set 𝓡} (h : Trace J S B F f) (hm : K ⊆ J) : Trace K S B F f :=
  ⟨fun ht => h.spent (hm ht), h.ni.mono (prod_mono hm Subset.rfl),
    h.ni_rhs.mono (prod_mono hm Subset.rfl), fun ht => h.ode (hm ht)⟩

end

/-! ## Spending time and spatial prices jointly -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Currency with directional P-jet prices. -/
structure Tame (S P : Set X) (f : X → E) (A : ℝ) : Prop where
  reg : RegularOn f S
  jet {x} : x ∈ S → JetBound P f x A

/-- Analytic disc condition, with no near-internality or bound attached. -/
def Reads (S P : Set X) (f : X → E) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ v ∈ P, Disc (fun z => f (x + z • v))

variable {S P : Set X} {U Q : Set Y} {A B : ℝ} {f : X → E}

omit [Model X X₀] [Model E E₀] in
lemma Reads.map (h : Reads S P f) (hs : DiscRegion 𝓡 S P) (b : ∀ x ∈ S, ‖f x‖ ≤ A) :
    DiscMap 𝓡 S P f A :=
  fun _ m v d => (h m v d).bdisc fun _ hz => b _ (hs.add_smul m d hz)

lemma Tame.bound (h : Tame S P f A) {x} (m : x ∈ S) : ‖f x‖ ≤ A :=
  (h.jet m).norm

lemma Tame.left {g : X × Y → E}
    (h : Tame (S ×ˢ U) (P ×ˢ Q) g A) (hz : 0 ∈ P ×ˢ Q)
    {y} (hy : y ∈ U) : Tame S P (fun x => g (x, y)) A where
  reg := h.reg.holdRight hy
  jet hx := (h.jet ⟨hx, hy⟩).left (fun _ m => ⟨m, hz.2⟩)

lemma Tame.right {g : X × Y → E}
    (h : Tame (S ×ˢ U) (P ×ˢ Q) g A) (hz : 0 ∈ P ×ˢ Q)
    {x} (hx : x ∈ S) : Tame U Q (fun y => g (x, y)) A where
  reg := h.reg.holdLeft hx
  jet hy := (h.jet ⟨hx, hy⟩).right (fun _ m => ⟨hz.1, m⟩)

variable [ModelVectorSpace X X₀] [ModelVectorSpace E E₀]

lemma Tame.reads (h : Tame S P f A) (hs : DiscRegion 𝓡 S P) : Reads S P f := by
  have : CompleteSpace E := ModelVectorSpace.complete
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  exact fun _ m _ d => (DiscMap.of_cjet hs h.reg (@h.jet) m d).disc

variable [FiniteDimensional 𝓡 X]

lemma Reads.tame (h : Reads S P f) (hs : DiscRegion 𝓡 S P) (hn : NearlyInternalOn f S)
    (b : ∀ x ∈ S, ‖f x‖ ≤ A) : Tame S P f A :=
  have hh := h.map hs b
  ⟨hh.regOn hs hn, hh.cjet hs hn⟩

/-- Joint price from a sup bound and separate disc tests. -/
lemma Reads.tamePair [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] (hx : DiscRegion 𝓡 S P)
    (hy : DiscRegion 𝓡 U Q) {g : X × Y → E}
    (hn : NearlyInternalOn g (S ×ˢ U)) (b : ∀ x ∈ S ×ˢ U, ‖g x‖ ≤ A)
    (left : ∀ y ∈ U, Reads S P (fun x => g (x, y)))
    (right : ∀ x ∈ S, Reads U Q (fun y => g (x, y))) :
    Tame (S ×ˢ U) (P ×ˢ Q) g A := by
  have : CompleteSpace E := ModelVectorSpace.complete
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have hh := DiscMap.of_separate hx hy
    (fun _ m => (left _ m).map hx (fun _ h => b _ ⟨h, m⟩))
    (fun _ m => (right _ m).map hy (fun _ h => b _ ⟨m, h⟩))
  exact ⟨hh.regOn (hx.prod hy) hn, hh.cjet (hx.prod hy) hn⟩

lemma Tame.revalue (h : Tame S P f A) (hs : DiscRegion 𝓡 S P)
    (b : ∀ x ∈ S, ‖f x‖ ≤ B) : Tame S P f B :=
  (h.reads hs).tame hs h.reg.ni b

lemma tame_box (hs : DiscRegion 𝓡 S P) (ha : 0 ≤ A) :
    LocalBox S (fun f : X → E => Tame S P f A) where
  ni _ a := a.reg.ni
  bound := ⟨A, fun _ a _ => a.bound⟩
  zero := ⟨RegularOn.const _, fun _ => (JetBound.const _).mono (norm_zero.trans_le ha)⟩
  add _ _ a b := ⟨a.reg.add b.reg, fun m => ((a.jet m).add (b.jet m)).mono (max_le le_rfl le_rfl)⟩
  smul c _ hc a := ⟨(RegularOn.const c).smul a.reg, fun m =>
    ((JetBound.const c).smul (a.jet m)).mono (mul_le_of_le_one_left ha hc)⟩
  closed _ _ a hab := by
    have : IsUltrametricDist E := ModelVectorSpace.ultraDist
    exact Reads.tame
      (fun _ m v d => Disc.of_tendsto (fun i => (a i).reads hs m v d)
        (fun _ hz => hab.tendsto_at (hs.add_smul m d hz))) hs
      (niOn_of_tendstoUniformlyOn (fun i => (a i).reg.ni) hab)
      (fun _ m => le_of_tendsto' (hab.tendsto_at m).norm (fun i => (a i).bound m))
  avg f hf hn := by
    rw [← uIcc_of_le zero_le_one] at hf hn
    refine Reads.tame ?_ hs hn.swapPair.intervalIntegral_const ?_
    · intro x mx v dv
      exact Disc.ci (fun s h => (hf s h).reads hs mx v dv)
        (fun _ hz => hn.holdRight (hs.add_smul mx dv hz))
    · intro x m
      simpa using norm_intervalIntegral_le (hn.holdRight m) (fun s h => (hf s h).bound m)

end

open Metric

lemma Timely.region {T : ℝ} {l} (hl : Timely T l) :
    DiscRegion 𝓡 l.J (closedBall 0 T) :=
  ⟨closedBall_mem_nhds _ hl.pos, fun _ _ m d _ hz => hl.move m (by simpa using d) hz⟩

lemma Funded.tame {X : Type} {X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {T A : ℝ} {l} {S P : Set X} {B} {f : Script X} (hf : Funded T l S B f)
    (hl : Timely T l) (hs : DiscRegion 𝓡 S P)
    (hB : ∀ u, B u → Tame S P u A) :
    Tame (l.J ×ˢ S) (closedBall 0 T ×ˢ P) f A :=
  have b : ∀ x ∈ l.J ×ˢ S, ‖f x‖ ≤ A :=
    fun _ mx => (hB _ (hf.spent mx.1)).bound mx.2
  Reads.tamePair hl.region hs hf.ni b
    (fun x mx _ mt d hd => hf.cost mt d (by simpa using hd) x mx)
    (fun _ mt => (hB _ (hf.spent mt)).reads hs)

end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
