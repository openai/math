module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.TurboTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.TurboClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.TurboMetronome
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HalfDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center.Coil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Ingredients of the center packet

Preparations for the short station parametrix (ADS qpre). This file
collects the main operations on individual packets:
* `DrumKit`: split one packet into two one-ended model problems,
  and join matching responses;
* `Playback`: solve the inner problem at frozen times;
* `Turbo`: estimates on short spatial regions (sentinels);
* `Swash`: integrate a tilt velocity and incorporate it in the packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Splitting the short neck

Polar representation for the short step in qpre, in axes adapted to the
pilot and units of the pulse width. Variables of a `Roll` are
time offset, radius and direction. Here we manage the splitting of
normalized tensor fields on the directional compactification:

* `Drum` is the full packet. Radial neck variables `x` and `y` have
  product `gap`, a ratio of two widely separated scales.
* `Fore` lives on the model punctured disk and completes the
  neck towards `x = 0`.
* `Aft` will be used as a family of station fields. It completes the
  neck towards `y = 0`.

The source splits canonically by taking the two halves of the expansion,
including a common log profile at order zero, with cutoff as in
`Turbo.Mute`. For the solution we join two model solutions having
an exact common coefficient.

We need the split and join to be accurate (pointwise in a priced sense) in
two sentinel regions, towards the left and right ends of the neck. Not
necessarily in the middle! There we retain exact regularity. Accuracy
of the final equation then extends through the middle by neck analysis.
-/

section

open ZoomCalc

namespace DrumKit
open AxK Neck
open scoped Matrix

variable [Request] [Design] [Block]

/-- Time-radius-direction tensor, in station axes. -/
abbrev Roll := Slip (KMat 4 4)

variable (p w : ℝ) (T : BandSpec) (v : ℝ)

abbrev range (T : BandSpec) (w : ℝ) := T.reach w .center

def foreRay (f : Roll) (q : K) (n : KS2) (x : K) := f q (T.b * x) n
def aftRay (f : Roll) (q : K) (n : KS2) (y : K) := f q (T.shortY y) n

def shortX (r : K) := r / T.b

/-- Common conditions on a roll. -/
structure Rig (U : Set K) (f : Roll) : Prop where
  lifts : LiftsOn f.eval (Set.univ ×ˢ U ×ˢ Set.univ)
  symm (q r) (hr : r ∈ U) (n) : (f q r n).IsSymm
  even (q r) (hr : r ∈ U) (n) : f q r (-n) = parityM * f q r n * parityM
  price (q r) (hr : r ∈ U) (n) : Price v (f q r n)
  string (r) (hr : r ∈ U) (n) : T.string (fun q => f q r n)
  yaw (q r) (hr : r ∈ U) (n) : Hol (fun z => f q r (turn z n)) (kBall p 0)

/-- Polar widths at a point of the radial domain. -/
structure Clear (q : ℝ) (U : Set K) (f : Roll) (r : K) : Prop where
  radius (t n) : Hol (fun u => f t u n) U
  angle (t n) : Hol (f t r) (kBall q n)

structure Drum (f : Roll) : Prop extends Rig p T v (range T w) f where
  neck (q n) : Both T.gap (foreRay T f q n)
  clear (r) (hr : r ∈ range T w) : Clear w (shortBall w r) f r
  far (r) (hr : r ∈ range T w) (hy : High 0 (T.shortY r)) : Clear p (shortBall p r) f r
  support (q r) (hr : r ∈ range T w) (n) : f q r n ≠ 0 → Price (-T.β) r

structure Fore (f : Roll) : Prop extends Rig p T v (Set.Ioi 0) f where
  neck (q n) : End (foreRay T f q n)
  clear (r) (hr : 0 < r) : Clear p (shortBall p r) f r
  support (q r) (hr : 0 < r) (n) : f q r n ≠ 0 → Price (-T.β) r

structure Aft (f : Roll) : Prop extends Rig p T v (range T w) f where
  neck (q n) : End (aftRay T f q n)
  clear (r) (hr : r ∈ range T w) : Clear w (relBall w r) f r
  far (r) (hr : r ∈ range T w) (hy : High 0 (T.shortY r)) : Clear p (relBall p r) f r

/-- Common coefficient as seen from the fore side. -/
def rim (f : Roll) : Roll := fun q r n => coeff 0 (foreRay T f q n) 0 (K.log (shortX T r))

/-- Exact matching through the log term. -/
def Match (o i : Roll) : Prop :=
  ∀ q r, 0 < r → ∀ n, rim T o q r n = coeff 0 (aftRay T i q n) 0 (K.log (T.shortY r))

/-- Complete towards the puncture. -/
def fore (f : Roll) : Roll :=
  fun q r n => mute T.gap (foreRay T f q n) (shortX T r)

/-- Complete towards station infinity. -/
def aft (f : Roll) : Roll :=
  fun q r n => mute T.gap (aftRay T f q n) (T.shortY r)

/-- Glue solutions having a common log coefficient. -/
def splice (o i : Roll) : Roll :=
  fun q r n => connect T.gap (foreRay T o q n) (aftRay T i q n) (shortX T r)

variable {p w T v}
variable {U V : Set K} {f : Roll} {r : K}

theorem Clear.mono {e : ℝ} (h : Clear p U f r) (he : p ≤ e) (hv : V ⊆ U) : Clear e V f r :=
  ⟨fun q n => (h.radius q n).mono hv, fun q n => (h.angle q n).mono (kBall_anti he)⟩

theorem shortX_pos (T : BandSpec) (hr : 0 < r) : 0 < shortX T r := div_pos hr T.b_pos

theorem gap_div_shortX (T : BandSpec) (r : K) : T.gap / shortX T r = T.shortY r := T.gap_div_div _

theorem b_mul_shortX (T : BandSpec) (r : K) : T.b * shortX T r = r := mul_div_cancel₀ _ T.b_ne

theorem shortX_mul (T : BandSpec) (r : K) : shortX T (T.b * r) = r :=
  mul_div_cancel_left₀ _ T.b_ne

theorem Rig.lift (h : Rig p T v U f) {A R : Type} [Reps A R] {V : Set A}
    {q r : A → K} {n : A → KS2} (hq : LiftsOn q V) (hr : LiftsOn r V)
    (hn : LiftsOn n V) (hm : Set.MapsTo r V U) :
    LiftsOn (fun x => f (q x) (r x) (n x)) V :=
  h.lifts.comp (hq.pair (hr.pair hn)) (fun _ hx => ⟨trivial, hm hx, trivial⟩)

/-! #### Completing in a neck coordinate -/

section Complete

private def complete (T : BandSpec) (f : Roll) (a b : K → K) : Roll :=
  fun q r n => mute T.gap (fun x => f q (b x) n) (a r)

/-- `x = a r`, `r = b x`. -/
structure Route (T : BandSpec) (w : ℝ) (f : Roll) (U : Set K)
    (a b : K → K) : Prop where
  forward (r : K) : b (a r) = r
  pos : Set.MapsTo a U (Set.Ioi 0)
  belt : Set.MapsTo b (Neck.belt T.gap) (range T w)
  far : ∀ x ∈ Neck.belt T.gap, High 0 (T.shortY (b x))
  reach : ∀ r ∈ U, High 0 (T.gap / a r) → r ∈ range T w
  lifts : LiftsOn a U
  liftInv : LiftsOn b (Set.Ioi 0)
  both (q n) : Both T.gap (fun x => f q (b x) n)

namespace Route
variable {a b : K → K}
variable (h : Route T w f U a b) (hf : Drum p w T v f)
include h hf

private theorem price_belt (q n) :
    ∀ x ∈ Neck.belt T.gap, Price v (f q (b x) n) :=
  fun _ hx => hf.price q _ (h.belt hx) n

private theorem lifts_complete [FamilyTheory] :
    LiftsOn (complete T f a b).eval (Set.univ ×ˢ U ×ˢ Set.univ) := by
  refine lifts_mute (f := fun (z : K × K × KS2) x => f z.1 (b x) z.2.2) (.const _) (fun _ _ => h.both _ _)
    ?_ (fun _ _ => T.gap_pos) ⟨v, fun _ _ => h.price_belt hf _ _⟩
    (h.lifts.comp (.fst (.snd .id)) (fun _ hx => hx.2.1)) (fun _ hx => h.pos hx.2.1) ?_
  · exact hf.lift (.fst (.fst .id))
      (h.liftInv.comp (.snd .id) (fun _ hx => hx.2.1)) (.snd (.snd (.fst .id)))
      (fun _ hx => h.belt hx.2)
  · simp only [h.forward]
    exact hf.lift (.fst .id) (.fst (.snd .id)) (.snd (.snd .id))
      (fun _ hx => h.reach _ hx.1.2.1 hx.2)

omit hf
private theorem matrix_map [NeckTheory] [ExpansionTheory] (q) (hr : r ∈ U) (n n')
    (L : KMat 4 4 →ₗ[K] KMat 4 4)
    (hL : ∀ s ∈ range T w, L (f q s n) = f q s n') :
    L (complete T f a b q r n) = complete T f a b q r n' :=
  (h.both q n).mute_map L (fun _ hx => hL _ (h.belt hx)) T.gap_pos (h.pos hr)
    (fun hx => by simpa only [h.forward] using hL _ (h.reach _ hr hx))

variable [NeckTheory] [FamilyTheory] [ElemTheory]

private theorem arc {u : K → K} {n : K → KS2} (q) (hu : Set.MapsTo u delta U)
    (hx : Arc (fun t => a (u t))) {d : ℝ} (hd : ∀ t ∈ delta, ExactPrice d (a (u t)))
    (hb : ∀ s ∈ range T w, High 0 (T.shortY s) → Arc (fun t => f q s (n t)))
    (hv : High 0 (T.gap / a (u 0)) → Arc (fun t => f q (u t) (n t))) :
    Arc (fun t => complete T f a b q (u t) (n t)) :=
  arc_mute (e := fun _ => T.gap) (f := fun t x => f q (b x) (n t))
    (fun _ _ => h.both _ _) T.gap_pos (fun _ _ => by rw [div_self T.gap_ne]; exact Price.one)
    (fun x hx => hb _ (h.belt hx) (h.far x hx))
    hx (fun _ ht => h.pos (hu ht)) hd (fun h' => by simpa only [h.forward] using hv h')

private theorem angle_arc (q) (hr : r ∈ U) {n : K → KS2}
    (hb : ∀ s ∈ range T w, High 0 (T.shortY s) → Arc (fun t => f q s (n t)))
    (hv : High 0 (T.gap / a r) → Arc (fun t => f q r (n t))) :
    Arc (fun t => complete T f a b q r (n t)) := by
  have hp : 0 < a r := h.pos hr
  obtain ⟨d, hd⟩ := exists_exact hp.ne'
  exact h.arc (u := fun _ => r) q (fun _ _ => hr) (.const _) (fun _ _ => hd) hb hv

include hf in
private theorem clear {e d : ℝ} {V : Set K} (he : p ≤ e) (hr : r ∈ U) (hr' : r ∈ V)
    (hu : V ⊆ U) (ha : Hol a V) (hd : ∀ s ∈ V, ExactPrice d (a s))
    (hc : High 0 (T.gap / a r) → Clear e V f r) :
    Clear e V (complete T f a b) r := by
  constructor
  · intro q n φ hφ hm
    refine h.arc (n := fun _ => n) q (fun _ ht => hu (hm ht)) (ha hφ hm)
      (fun _ ht => hd _ (hm ht)) (fun _ _ _ => .const _) ?_
    intro hy
    exact (hc (by zprice [hy, hd _ (hm zero_mem_delta), hd r hr'])).radius q n hφ hm
  · intro q n φ hφ hm
    exact h.angle_arc q hr
      (fun _ hs hy => ((hf.far _ hs hy).angle q n).mono (kBall_anti he) hφ hm)
      (fun hy => (hc hy).angle q n hφ hm)

include hf

variable [ExpansionTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]

omit [ElemTheory] in
private theorem string (hr : r ∈ U) (n) :
    T.string (fun q => complete T f a b q r n) := by
  let V := {x | 0 < x ∧ b x ∈ range T w}
  have hm : Coupon.MeetsOn T.terms V (fun q x => f q (b x) n) :=
    meetsOn_terms
      (hf.lift (.fst .id) (h.liftInv.comp (.snd .id) (fun _ hx => hx.2.1)) (.const n)
        (fun _ hx => hx.2.2))
      (fun _ hx => hf.string _ hx.2 n)
  have hl : Lifts (fun q => complete T f a b q r n) :=
    (h.lifts_complete hf).comp (f := fun q => (q, r, n)) (.pair .id (.const _))
      (fun _ _ => ⟨trivial, hr, trivial⟩)
  exact (meets_iff hl).mp (hm.mute isGasket T.gap_pos (fun _ hx => ⟨hx.1, h.belt hx⟩)
    (fun q => h.both q n) (fun q => h.price_belt hf q n) (h.pos hr)
    (fun hy => ⟨h.pos hr, by rw [h.forward]; exact h.reach _ hr hy⟩))

private theorem rig : Rig p T v U (complete T f a b) where
  lifts := h.lifts_complete hf
  symm q _ hr n := h.matrix_map q hr n n
    (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
    (fun _ hs => hf.symm q _ hs n)
  even q _ hr n := (h.matrix_map q hr n (-n)
    (LinearMap.mulLeftRight K (parityM, parityM))
    (fun _ hs => (hf.even q _ hs n).symm)).symm
  price q _ hr n := (h.both q n).price_mute (h.price_belt hf q n) (h.pos hr)
    (fun hy => by simpa only [h.forward] using hf.price q _ (h.reach _ hr hy) n)
  string _ hr := h.string hf hr
  yaw q _ hr n _ hφ hm := h.angle_arc q hr
    (fun _ hs _ => hf.yaw q _ hs n hφ hm)
    (fun hy => hf.yaw q _ (h.reach _ hr hy) n hφ hm)

end Route
end Complete

/-! #### The split -/

theorem foreRay_fore (T : BandSpec) (f : Roll) (q n) :
    foreRay T (fore T f) q n = mute T.gap (foreRay T f q n) :=
  funext fun x => by rw [foreRay, fore, shortX_mul]

theorem aftRay_aft (T : BandSpec) (f : Roll) (q n) :
    aftRay T (aft T f) q n = mute T.gap (aftRay T f q n) :=
  funext fun x => by rw [aftRay, aft, T.shortY_shortY]

theorem aftRay_eq (T : BandSpec) (f : Roll) (q n) :
    aftRay T f q n = fun y => foreRay T f q n (T.gap / y) :=
  funext fun y => by
    have he : T.b * (T.gap / y) = T.shortY y := by
      rw [T.gap_eq, ← mul_div_assoc, mul_div_cancel₀ _ T.b_ne, T.shortY_eq]
    exact congrArg (fun r => f q r n) he.symm

theorem lifts_shortX (T : BandSpec) (U : Set K) : LiftsOn (shortX T) U :=
  .div .id (.const _) fun _ _ => T.b_ne

theorem lifts_shortY (T : BandSpec) : LiftsOn T.shortY (Set.Ioi 0) :=
  .div (.const _) .id fun x hx => (show 0 < x from hx).ne'

theorem hol_shortX (T : BandSpec) (U : Set K) : Hol (shortX T) U := by
  unfold shortX
  simp only [div_eq_mul_inv]
  exact .mul .id (.const _)

theorem exact_rel {q : ℝ} (hp : 0 ≤ p) (hr : ExactPrice q r) {x} (hx : x ∈ relBall p r) :
    ExactPrice q x := by zprice [hp, hr, mem_relBall.mp hx]

theorem hol_shortY [ArcTheory] (T : BandSpec) (hp : 0 ≤ p) (hr : 0 < r) :
    Hol T.shortY (relBall p r) := by
  obtain ⟨d, hd⟩ := exists_exact hr.ne'
  exact .div (.const _) .id (fun _ hx => exact_rel hp hd hx)

theorem belt_zero_far {y} (T : BandSpec) (hy : y ∈ belt 0) :
    T.shortY y ∈ range T w ∧ High 0 (T.shortY (T.shortY y)) := by
  have h : High 0 (T.shortY (T.shortY y)) := (T.shortY_shortY y).symm ▸ hy.2.1
  exact ⟨T.reach_of_far (T.shortY_pos hy.1) h, h⟩

private theorem belt0 {x e : K} (hx : x ∈ belt e) : x ∈ belt 0 :=
  ⟨hx.1, hx.2.1, by rw [zero_div]; exact .zero⟩

namespace Drum

variable (hf : Drum p w T v f)
include hf

private theorem foreRoute :
    Route T w f (Set.Ioi 0) (shortX T) (T.b * ·) where
  forward := b_mul_shortX T
  pos _ := shortX_pos T
  belt _ := T.reach_belt
  far _ := T.belt_far
  reach _ hr hy := T.reach_of_far hr (gap_div_shortX T _ ▸ hy)
  lifts := lifts_shortX _ _
  liftInv := .mul (.const _) .id
  both := hf.neck

variable [NeckTheory]

theorem aftNeck (q n) : Both T.gap (aftRay T f q n) :=
  (aftRay_eq T f q n).symm ▸ (hf.neck q n).reflect T.gap_pos

private theorem aftRoute (hw : 0 ≤ w) :
    Route T w f (range T w) T.shortY T.shortY where
  forward := T.shortY_shortY
  pos _ hr := T.shortY_pos (T.reach_pos hw hr)
  belt _ hx := (belt_zero_far (w := w) T (belt0 hx)).1
  far _ hx := (belt_zero_far (w := w) T (belt0 hx)).2
  reach _ hr _ := hr
  lifts := (lifts_shortY T).mono (fun _ hr => T.reach_pos hw hr)
  liftInv := lifts_shortY T
  both := hf.aftNeck

theorem fore_close {d : ℝ} (q n) (hr : 0 < r) (hy : High 0 (T.shortY r))
    (hd : Price d (T.shortY r)) :
    Price (v + d) (fore T f q r n - f q r n) := by
  rw [← gap_div_shortX] at hy hd
  simpa only [fore, foreRay, b_mul_shortX] using
    (hf.neck q n).price_mute_sub
      (fun x hx => hf.price q _ (T.reach_belt hx) n) (shortX_pos T hr) hy hd

theorem aft_close {d : ℝ} (q n) (hr : 0 < r) (hx : High 0 (shortX T r))
    (hd : Price d (shortX T r)) :
    Price (v + d) (aft T f q r n - f q r n) := by
  unfold shortX at hx hd
  rw [← T.gap_div_shortY] at hx hd
  simpa only [aft, aftRay, T.shortY_shortY] using
    (hf.aftNeck q n).price_mute_sub
      (fun y hy => hf.price q _ (belt_zero_far T (belt0 hy)).1 n) (T.shortY_pos hr) hx hd

theorem split_match [ExpansionTheory] : Match T (fore T f) (aft T f) := by
  intro q r hr n
  rw [rim, foreRay_fore, aftRay_aft, aftRay_eq, ← gap_div_shortX]
  exact (hf.neck q n).coeff_mute_reflect T.gap_pos (shortX_pos T hr)

variable [FamilyTheory] [ElemTheory] [ArcTheory]

private theorem aft_clear (ht : T.OK) (hw : 0 ≤ w) (hr : r ∈ range T w)
    {e : ℝ} (he : p ≤ e) (he' : 0 ≤ e)
    (hs : relBall e r ⊆ range T w)
    (hc : Clear e (shortBall e r) f r) :
    Clear e (relBall e r) (aft T f) r := by
  have hr' := T.reach_pos hw hr
  obtain ⟨c, hcd⟩ := exists_exact (T.shortY_pos hr').ne'
  refine (hf.aftRoute hw).clear (d := c) hf he hr self_relBall hs (hol_shortY T he' hr')
    (fun _ hz => by zprice [hcd, T.shortY_rel he' hr' hz]) ?_

  intro hx
  rw [T.gap_div_shortY] at hx
  have hp : Price 0 r := by zprice [hx, T.b_ne, ht.b_high]
  rwa [shortBall_eq_rel he' hr'.ne' hp] at hc

variable [ExpansionTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]

theorem aft_ok (ht : T.OK) (hp : 0 ≤ p) (hw : p ≤ w) :
    Aft p w T v (aft T f) where
  toRig := (hf.aftRoute (hp.trans hw)).rig hf
  neck q n := by rw [aftRay_aft]; exact (hf.aftNeck q n).end_mute
  clear r hr := hf.aft_clear ht (hp.trans hw) hr hw (hp.trans hw)
    (T.reach_rel (hp.trans hw) hr) (hf.clear r hr)
  far r hr hy := hf.aft_clear ht (hp.trans hw) hr le_rfl hp
    (T.reach_rel_far hp (T.reach_pos (hp.trans hw) hr) hy) (hf.far r hr hy)

theorem fore_ok (ht : T.OK) (hp : 0 ≤ p) :
    Fore p T v (fore T f) where
  toRig := hf.foreRoute.rig hf
  neck q n := by rw [foreRay_fore]; exact (hf.neck q n).end_mute
  clear r hr := by
    obtain ⟨d, hd⟩ := exists_exact hr.ne'
    refine hf.foreRoute.clear hf le_rfl hr self_shortBall
      (fun _ hz => pos_of_relBall hp hr hz.2) (hol_shortX T _)
      (fun _ hz => (exact_rel hp hd hz.2).div T.b_exact) ?_
    rw [gap_div_shortX]
    exact fun hy => hf.far _ (T.reach_of_far hr hy) hy
  support q r hr n hn := by
    by_contra hc
    have hx : 1 ≤ shortX T r := by
      unfold shortX
      zprice +sign [T.b_pos, ht.b_high, hc, ht.β_pos, hr]
    have hy : High 0 (T.shortY r) := by
      rw [← gap_div_shortX]
      zprice +sign [hx, ht.gap_high]
    rw [fore, mute_eq _ _ hx, foreRay, b_mul_shortX] at hn
    exact hc (hf.support q r (T.reach_of_far hr hy) n hn)

end Drum

/-! #### Splicing -/

section Splice

theorem foreRay_splice (T : BandSpec) (o i : Roll) (q n) :
    foreRay T (splice T o i) q n = connect T.gap (foreRay T o q n) (aftRay T i q n) :=
  funext fun x => by rw [foreRay, splice, shortX_mul]

theorem splice_eq (T : BandSpec) (o i : Roll) (q r : K) (n) :
    splice T o i q r n =
      o q r n + pad (shortX T r) • (i q r n - rim T o q r n) := by
  rw [splice, connect, gap_div_shortX, aftRay, T.shortY_shortY, rim]
  simp only [foreRay, b_mul_shortX]

variable {o i : Roll}

theorem splice_outside (hx : 1 ≤ shortX T r) (q n) :
    splice T o i q r n = o q r n := by rw [splice_eq, pad_zero hx, zero_smul, add_zero]

theorem Fore.priceRay (ho : Fore p T v o) (q n) :
    ∀ x ∈ belt 0, Price v (foreRay T o q n x) :=
  fun _ hx => ho.price q _ (mul_pos T.b_pos hx.1) n

theorem Aft.priceRay (hi : Aft p w T v i) (q n) :
    ∀ y ∈ belt 0, Price v (aftRay T i q n y) :=
  fun _ hy => hi.price q _ (belt_zero_far T hy).1 n

variable [ExpansionTheory]

theorem Match.fore_close (hm : Match T o i) (hi : Aft p w T v i)
    {d : ℝ} (q n) (hr : 0 < r) (hy : High 0 (T.shortY r)) (hd : Price d (T.shortY r)) :
    Price (v + d) (splice T o i q r n - o q r n) := by
  have h : o q r n = foreRay T o q n (shortX T r) := by rw [foreRay, b_mul_shortX]
  rw [splice, h]
  apply price_connect_sub_outer (hi.neck q n) (hi.priceRay q n)
  · rw [gap_div_shortX]
    exact ⟨T.shortY_pos hr, hy, by rw [zero_div]; exact .zero⟩
  · rwa [gap_div_shortX]
  · rw [gap_div_shortX]
    exact hm q r hr n

theorem Fore.aft_close (ho : Fore p T v o) (i : Roll)
    {d : ℝ} (q n) (hr : 0 < r) (hx : High 0 (shortX T r)) (hd : Price d (shortX T r)) :
    Price (v + d) (splice T o i q r n - i q r n) := by
  have h : i q r n = aftRay T i q n (T.gap / shortX T r) := by
    rw [gap_div_shortX, aftRay, T.shortY_shortY]
  rw [splice, h]
  exact price_connect_sub_inner (ho.neck q n) (ho.priceRay q n)
    ⟨shortX_pos _ hr, hx, by rw [zero_div]; exact .zero⟩ hd

private theorem Fore.splice_map (ho : Fore p T v o)
    (L : KMat 4 4 →ₗ[K] KMat 4 4) {q n n'} (hr : 0 < r)
    (h : ∀ x : K, 0 < x → L (o q x n) = o q x n') (h' : L (i q r n) = i q r n') :
    L (splice T o i q r n) = splice T o i q r n' := by
  have hcoeff : coeff 0 (foreRay T o q n') = coeff 0 (fun x => L (foreRay T o q n x)) :=
    (ho.neck q n').coeff_congr (fun _ hx => (h _ (mul_pos T.b_pos hx.1)).symm)
  rw [splice_eq, splice_eq, map_add, map_smul, map_sub, h r hr, h', rim, rim, hcoeff,
    (ho.neck q n).coeff_linear]

private theorem Fore.splice_price (ho : Fore p T v o) (hi : Aft p w T v i) (q n)
    (hr : r ∈ range T w) (hr' : 0 < r) :
    Price v (splice T o i q r n) :=
  price_connect (ho.neck q n) (ho.priceRay q n)
    (by rw [foreRay, b_mul_shortX]; exact ho.price q r hr' n)
    (fun _ => by rw [gap_div_shortX, aftRay, T.shortY_shortY]; exact hi.price q r hr n)

variable [FamilyTheory]

omit [ExpansionTheory] in
private theorem Fore.splice_lifts (ho : Fore p T v o) (hi : Aft p w T v i)
    (hw : 0 ≤ w) :
    LiftsOn (splice T o i).eval (Set.univ ×ˢ range T w ×ˢ Set.univ) := by
  refine lifts_connect (U := Set.univ ×ˢ range T w ×ˢ Set.univ) (e := fun _ => T.gap)
    (o := fun (z : K × K × KS2) => foreRay T o z.1 z.2.2)
    (i := fun z => aftRay T i z.1 z.2.2) (x := fun z => shortX T z.2.1)
    (fun _ _ => ho.neck _ _) ?_
    ((lifts_shortX T Set.univ).comp (.fst (.snd .id)) (Set.mapsTo_univ _ _))
    (fun _ hx => shortX_pos T (T.reach_pos hw hx.2.1)) ?_ ?_
  · exact ho.lift (.fst (.fst .id)) (.mul (.const _) (.snd .id))
      (.snd (.snd (.fst .id))) (fun _ hx => mul_pos T.b_pos hx.2.1)
  · simp only [foreRay, b_mul_shortX]
    exact ho.lifts.mono (fun _ hx => ⟨hx.1, T.reach_pos hw hx.2.1, hx.2.2⟩)
  · simp only [gap_div_shortX, aftRay, T.shortY_shortY]
    exact hi.lifts.mono (fun _ hx => hx.1)

variable [ArcTheory] [TateTheory] [ElemTheory]

private theorem Fore.splice_angle_arc (ho : Fore p T v o)
    (hr : 0 < r) (q) {n : K → KS2}
    (ha : ∀ s, 0 < s → Arc (fun t => o q s (n t)))
    (hb : Arc (fun t => i q r (n t))) :
    Arc (fun t => splice T o i q r (n t)) := by
  obtain ⟨d, hd⟩ := exists_exact (shortX_pos T hr).ne'
  refine arc_connect (o := fun t => foreRay T o q (n t))
    (i := fun t => aftRay T i q (n t)) (fun _ _ => ho.neck q _)
    (fun _ hx => ha _ (mul_pos T.b_pos hx.1))
    (.const _) (fun _ _ => shortX_pos T hr) (fun _ _ => hd) ?_ ?_
  · simpa only [foreRay, b_mul_shortX] using ha r hr
  · simpa only [gap_div_shortX, aftRay, T.shortY_shortY] using fun _ => hb

private theorem Fore.splice_clear (ho : Fore p T v o)
    (hr : 0 < r) (hp : 0 ≤ p) {e} (he : p ≤ e)
    (hc : Clear e (relBall e r) i r) :
    Clear e (shortBall e r) (splice T o i) r := by
  constructor
  · intro q n φ hφ hm
    obtain ⟨d, hd⟩ := exists_exact hr.ne'
    refine arc_connect (o := fun _ => foreRay T o q n) (i := fun _ => aftRay T i q n)
      (e := fun _ => T.gap) (fun _ _ => ho.neck q n)
      (fun _ _ => .const _) (hol_shortX T _ hφ hm)
      (fun _ ht => shortX_pos T (pos_of_relBall (hp.trans he) hr (hm ht).2))
      (fun _ ht => (exact_rel (hp.trans he) hd (hm ht).2).div T.b_exact) ?_ ?_
    · simp only [foreRay, b_mul_shortX]
      exact (ho.clear r hr).radius q n hφ (fun _ ht => shortBall_anti he (hm ht))
    · intro _
      simp only [aftRay, gap_div_shortX, T.shortY_shortY]
      exact hc.radius q n hφ (fun _ ht => (hm ht).2)
  · intro q n φ hφ hm
    exact ho.splice_angle_arc hr q
      (fun s hs => (ho.clear s hs).angle q n hφ (fun _ ht => kBall_anti he (hm ht)))
      (hc.angle q n hφ hm)

theorem Fore.splice_ok [NeckTheory] (ho : Fore p T v o) (hi : Aft p w T v i)
    (ht : T.OK) (hp : 0 ≤ p) (hw : p ≤ w)
    (hc : ∀ r : K, 0 < r → ∀ n, T.string (fun q => rim T o q r n)) :
    Drum p w T v (splice T o i) where
  lifts := ho.splice_lifts hi (hp.trans hw)
  price q _ hr n := ho.splice_price hi q n hr (T.reach_pos (hp.trans hw) hr)
  symm q _ hr n := ho.splice_map
    (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
    (T.reach_pos (hp.trans hw) hr) (fun _ hx => ho.symm q _ hx n) (hi.symm q _ hr n)
  even q _ hr n := (ho.splice_map
    (LinearMap.mulLeftRight K (parityM, parityM))
    (T.reach_pos (hp.trans hw) hr) (fun _ hx => (ho.even q _ hx n).symm)
      (hi.even q _ hr n).symm).symm
  string r hr n := by
    have h := T.reach_pos (hp.trans hw) hr
    simp only [splice_eq]
    exact (ho.string r h n).add (((hi.string r hr n).sub (hc r h n)).const_smul _)
  yaw q r hr n _ hφ hm := ho.splice_angle_arc (T.reach_pos (hp.trans hw) hr) q
    (fun _ hx => ho.yaw q _ hx n hφ hm) (hi.yaw q r hr n hφ hm)
  neck q n := by
    rw [foreRay_splice]
    exact both_connect ht.gap_ok T.gap_pos (ho.neck q n) (hi.neck q n)
  clear r hr := ho.splice_clear (T.reach_pos (hp.trans hw) hr) hp hw (hi.clear r hr)
  far r hr hy := ho.splice_clear (T.reach_pos (hp.trans hw) hr) hp le_rfl (hi.far r hr hy)
  support q r hr n hn := by
    have hr' := T.reach_pos (hp.trans hw) hr
    by_contra h
    have hx : 1 ≤ shortX T r := by
      unfold shortX
      zprice +sign [hr', h, T.b_pos, ht.b_high, ht.β_pos]
    rw [splice_outside hx] at hn
    exact h (ho.support q r hr' n hn)

end Splice

end DrumKit
end

/-!
## Stationary playback

Solve on the stationary chart, varying the fast time merely as
a parameter. We first track angular regularity along axial rotations;
then we set up the varying problem including band and price estimates.
-/

section
namespace Playback

open ZoomCalc AxK Tip
open scoped Matrix

variable [Zoom]

section Rotation

/-- Angular regularity at one point of a tensor. -/
def Yaw (p : ℝ) (f : SS.Ten) (x : KV 4) : Prop :=
  Hol (fun z => f (rot z x)) (disc p 0)

/-- Angular regularity of a knob. -/
def Yawk (p : ℝ) (j : Knob) : Prop :=
  ∀ n, Hol (fun z => j.1 (turn z n)) (disc p 0)

variable {p : ℝ} {f : SS.Ten} {x : KV 4} [AxK.Theory]

theorem hol_yaw (hp : 0 ≤ p) (x : KV 4) :
    Hol (fun z => rot z x) (disc p 0) :=
  (hol_rot _).comp (.pair .id (.const x)) (fun _ hz => ⟨High.mono hz hp, trivial⟩)

theorem yaw_disc [ArcTheory] (hp : 0 ≤ p) (x : KV 4) :
    Set.MapsTo (fun z => rot z x) (disc p 0) (discAF p x) := by
  intro z hz
  have hi (w : K) : Price 0 (rot w (dr x)) := dr_rot w x ▸ price_dr _
  have h := (hol_yaw le_rfl _).high_sub_disc (fun w _ => hi w) (High.mono hz hp)
    mem_disc_self (mem_disc.mp hz)
  rw [zero_add, sub_zero, rot_zero, ← dr_rot] at h
  have he : (srad x)⁻¹ • (rot z x - x) = dr (rot z x) - dr x := by
    rw [dr, dr, srad_rot, smul_sub]
    funext i; refine Fin.cases ?_ (fun i => ?_) i
    · change (srad x)⁻¹ * x 0 - (srad x)⁻¹ * x 0 = 0 - 0
      rw [sub_self, sub_self]
    · simp only [Pi.sub_apply, ktx_succ]
      rfl
  rw [← he] at h
  exact h

theorem yaw_of_wide [ArcTheory] (hp : 0 ≤ p) (hf : Hol f (discAF p x)) : Yaw p f x :=
  hf.comp (hol_yaw hp x) (yaw_disc hp x)

theorem yaw_iff_turn (hp : 0 ≤ p) :
    Yaw p f x ↔ Hol (fun z => SS.turnTen z f x) (disc p 0) := by
  have h : Hol rotM (disc p 0) := (hol_rotM 0).mono (fun _ hz => High.mono hz hp)
  have h' : Hol (fun z => (rotM z)ᵀ) (disc p 0) :=
    h.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  refine ⟨fun hu => (h'.mul hu).mul h, fun hu => ((h.mul hu).mul h').congr ?_⟩
  intro z _
  dsimp only [SS.turnTen]
  have e : rotM z * (rotM z)ᵀ = 1 := by
    rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]
  rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]

end Rotation

section Play

variable [ArcTheory] [AxK.Theory] [SongTheory]
variable {w p s : ℝ} {P : Pilot} {b : K}

/-- Transfer the rapid angular regularity through the solver by symmetry. -/
theorem play_yaw {S : SS.Ten → Knob → SS.Ten → Answer}
    (hs : Plays P w p b s S) (ht : Tuned w p b) {f j k} {q}
    (ha : Playable w p b f j k) (hq : PlayPrice w q f j k)
    (hf : ∀ x ∈ extAF w, Yaw p f x) (hj : Yawk p j) :
    (∀ x ∈ extAF w, Yaw p (S f j k).1 x) ∧ Yawk p (S f j k).2.1 := by
  have hp := ht.nonneg
  have hk : ∀ x ∈ punctured, Yaw p k x :=
    fun x hx => yaw_of_wide hp (ha.corner.hol x hx)
  have hturn {u : K → K} (hu : Arc u) (hm : Set.MapsTo u delta (disc p 0)) :
      AnswerArc w (fun t => (S f j k).turn (u t)) := by
    simp_rw [← hs.turn ha]
    exact hs.arc (fun t _ => ha.turn ht _) (fun t _ => hq.turn (hp.trans ht.le) _)
      (fun x hx => (yaw_iff_turn hp).mp (hf x hx) hu hm)
      (fun n => (hj n hu hm).pair (.const _))
      (fun x hx => (yaw_iff_turn hp).mp (hk x hx) hu hm)
  exact ⟨fun x hx => (yaw_iff_turn hp).mpr (fun _ hu hm => (hturn hu hm).metric x hx),
    fun n _ hu hm => ((hturn hu hm).knob n).fst⟩

end Play

/-- The station field varying on the fast clock. -/
structure Film (w p : ℝ) (b : K) (T : BandSpec) (k : ℤ) (v : ℝ)
    (f : K → SS.Ten) : Prop where
  lifts : LiftsOn (Function.uncurry f) (Set.univ ×ˢ extAF w)
  band (x) (hx : x ∈ extAF w) : T.string (fun t => f t x)
  pipe (t) : Pipe w p b k (f t)
  yaw (t x) (hx : x ∈ extAF w) : Yaw p (f t) x
  price (t x) (hx : x ∈ extAF w) : Price v (srad x ^ (-k) • f t x)

/-- The station knob varying on the fast clock. -/
structure Key (w p : ℝ) (T : BandSpec) (v : ℝ) (j : K → Knob) : Prop where
  lifts : Lifts (fun u : K × KS2 => (j u.1).point u.2)
  band (n) : T.string (fun t => (j t).point n)
  ok (t) : SS.KnobOK w (j t)
  yaw (t) : Yawk p (j t)
  price (t n) : Price v ((j t).point n)

/-- The tilt of a station solution. -/
structure Leaning (T : BandSpec) (v : ℝ) (u : K → KV 2) : Prop where
  lifts : Lifts u
  band : T.string u
  price (t) : Price v (u t)

variable {w p v s : ℝ} {b : K} {T : BandSpec} {P : Pilot}
variable {f k : K → SS.Ten} {j : K → Knob}

section Mono

variable {T' : BandSpec} {v' : ℝ}

theorem Film.loosen {d} (hf : Film w p b T d v f)
    (h : T.Loosen T') (hr : T.r = T'.r) (hv : v' ≤ v) :
    Film w p b T' d v' f :=
  ⟨hf.lifts, fun x hx => (hf.band x hx).mono h hr, hf.pipe, hf.yaw,
    fun t x hx => (hf.price t x hx).mono hv⟩

theorem Key.loosen (hj : Key w p T v j)
    (h : T.Loosen T') (hr : T.r = T'.r) (hv : v' ≤ v) :
    Key w p T' v' j :=
  ⟨hj.lifts, fun n => (hj.band n).mono h hr, hj.ok, hj.yaw,
    fun t n => (hj.price t n).mono hv⟩

theorem Leaning.mono {u} (hu : Leaning T v u) (hv : v' ≤ v) : Leaning T v' u :=
  ⟨hu.lifts, hu.band, fun t => (hu.price t).mono hv⟩

theorem Film.mono {d} (hf : Film w p b T d v f) (hv : v' ≤ v) :
    Film w p b T d v' f :=
  hf.loosen (.refl _) rfl hv

theorem Key.mono (hj : Key w p T v j) (hv : v' ≤ v) : Key w p T v' j :=
  hj.loosen (.refl _) rfl hv

end Mono

section Knots

open Center

theorem knot_mono (hk : Knot p T v k) {v'} (hv : v' ≤ v) : Knot p T v' k :=
  ⟨hk.lifts, hk.band, hk.chord, fun t y hy => (hk.price t y hy).mono hv⟩

theorem knot_add [EarTheory] (hk : Knot p T v k) {a} (ha : Offset T v a) :
    Knot p T v (fun t x => k t x + a t) :=
  ⟨hk.lifts.add (ha.lifts.comp (.fst .id) fun _ _ => trivial),
    fun x hx => (hk.band x hx).add ha.band,
    fun t => (hk.chord t).add (.const (ha.symm t) (ha.even t)),
    fun t x hx => (hk.price t x hx).add (ha.price t)⟩

end Knots

open Center

theorem Film.bound [EarTheory] (hf : Film w p b T (-2) v f) (hw : 0 ≤ w) (t) :
    BoundAF w 0 2 v (f t) := by
  have h := (boundAF_iff hw).mpr (hf.price t)
  simpa using h

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [EarTheory] [SongTheory]

/-- Solve for the shared indicial coefficient. -/
theorem Film.knot [FixTheory] (hf : Film w p b T (-2) v f) (ht : Tuned w p b) :
    Knot p T v (fun t => song b (f t)) := by
  have hp := hf.bound (ht.nonneg.trans ht.le)
  have h := (meetsOn_terms hf.lifts hf.band).song isGasket ht hf.pipe hp
  refine ⟨h.lifts, fun _ => h.string, fun t => (hf.pipe t).chord_song ht,
    fun t y hy => ?_⟩
  simpa using (hf.pipe t).price_song ht (hp t) y hy

/-- Solve pointwise, retaining fast clock localization and yaw. -/
theorem playback [AxK.Theory]
    (ht : Venue P w p b s) (hf : Film w p b T (-2) v f)
    (hj : Key w p T v j) (hk : Knot p T v k) :
    ∃ h a u,
      Film w p b T 0 (v - loss s) h ∧ Key w p T (v - loss s) a ∧ Leaning T (v - loss s) u ∧
      ∀ t, Result P w p b s (f t) (j t) (k t) (h t, a t, u t) := by
  have hw := ht.nonneg.trans ht.le
  have hs := ht.plays
  have ha (t) : Playable w p b (f t) (j t) (k t) := ⟨hf.pipe t, hj.ok t, hk.chord t⟩
  have hq (t) : PlayPrice w v (f t) (j t) (k t) := ⟨hf.bound hw t, hj.price t, fun x hx => by
    simpa using hk.price t x hx⟩
  have pj := (meetsOn_terms (U := Set.univ) (g := fun t n => (j t).point n)
    (hj.lifts.mono (Set.subset_univ _)) fun n _ => hj.band n)
  have hb := Coupon.meets_play isGasket hs ht.toTuned (meetsOn_terms hf.lifts hf.band) pj
    (meetsOn_terms hk.lifts hk.band) ha hq
  have hy (t) := play_yaw hs ht.toTuned (ha t) (hq t) (hf.yaw t) (hj.yaw t)
  have hr (t) := hs.result (ha t)
  have hp (t) := (hr t).price (hq t)
  let u := fun t => play P w b (f t) (j t) (k t)
  refine ⟨fun t => (u t).1, fun t => (u t).2.1, fun t => (u t).2.2, ?_, ?_, ?_, hr⟩
  · refine ⟨hb.metric.lifts, fun _ => hb.metric.string, fun t => (hr t).metric, fun t => (hy t).1,
      fun t => (boundAF_iff hw).mp ?_⟩
    simpa using (hp t).metric
  · exact ⟨hb.knob.lifts.mono (fun _ _ => ⟨trivial, trivial⟩), fun _ => hb.knob.string trivial,
      fun t => (hr t).knob, fun t => (hy t).2, fun t => (hp t).knob⟩
  · exact ⟨hb.lifts_tilt, (meets_iff hb.lifts_tilt).mp hb.tilt, fun t => (hp t).tilt⟩

end Playback
end

section
namespace Playback
open ZoomCalc

/-! ### The station clock

The fast time varies slowly in station units. We repeatedly freeze it
when comparing actual fields with the station model.
-/

variable [Request] [Design] [Block]

variable (T : BandSpec)

/-- Fast time at station time `t`, centered at lab time `c`. -/
def tick (c t : K) : K := T.N * (massUnit * t - c)

/-- Station time corresponding to a fast time. -/
def cue (c τ : K) : K := (c + τ / T.N) / massUnit

theorem tick_cue (c τ) : tick T c (cue T c τ) = τ := by
  have hm : massUnit ≠ 0 := (mon_pos _).ne'
  rw [tick, cue, mul_div_cancel₀ _ hm, add_sub_cancel_left, mul_div_cancel₀ _ T.N_ne]

theorem cue_tick (c t) : cue T c (tick T c t) = t := by
  have hm : massUnit ≠ 0 := (mon_pos _).ne'
  rw [cue, tick, mul_div_cancel_left₀ _ T.N_ne, add_sub_cancel, mul_div_cancel_left₀ _ hm]

theorem tick_sub (c t u) :
    tick T c t - tick T c u = T.eps * (t - u) := by
  unfold tick BandSpec.eps
  ring

theorem lifts_tick (c) : Lifts (tick T c) :=
  .mul (.const _) (.sub (.mul (.const _) .id) (.const _))

theorem lifts_cue (c) : Lifts (cue T c) := by
  unfold cue
  simp_rw [div_eq_mul_inv]
  exact .mul (.add (.const _) (.mul .id (.const _))) (.const _)

theorem hol_tick (c) {U} : Hol (tick T c) U :=
  .mul (.const _) (.sub (.mul (.const _) .id) (.const _))

theorem hasDifZ_tick (c t) : HasDifZ (tick T c) t 1 T.eps := by
  have h : HasDifZ (fun x : K => x) t 1 1 := .id
  unfold tick
  simpa only [BandSpec.eps, smul_eq_mul, sub_zero, mul_one, mul_comm T.N massUnit] using
    ((h.const_smul massUnit).sub (.const c)).const_smul T.N

variable {T} {v : ℝ} {t u : K}

theorem tick_near (ht : T.OK) (c) (h : Price (-T.β) (tick T c t)) :
    |massUnit * t - c| < 1 := by
  have hp := h.mul T.N_exact.inv.price
  rw [tick, mul_comm T.N, mul_assoc, mul_inv_cancel₀ T.N_ne, mul_one] at hp
  have hh : High 0 _ := hp.high (by price [ht.buffer.2, ht.high])
  simpa only [abs_one] using hh.abs_lt ExactPrice.one.low

theorem tick_price (ht : T.OK) (c) (h : Price 0 (t - u)) :
    Price (s 469) (tick T c t - tick T c u) := by
  rw [tick_sub]
  simpa using ht.eps_price.mul h

section Freeze
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f : K → A}

theorem hol_zero (ht : T.OK) (hf : T.string f) : TimeHol 0 f :=
  hf.band.hol.mono ht.h_sub

theorem hol_play (ht : T.OK) (hf : T.string f) (c) : TimeHol 0 (fun t => f (tick T c t)) :=
  fun t => (hol_zero ht hf _).comp (hol_tick _ _) fun _ hu =>
    (tick_price ht c (High.price hu)).high (by price [])

theorem freeze [ArcTheory] (ht : T.OK) (hf : T.string f) (hp : ∀ τ, Price v (f τ))
    (c) (h : Price 0 (t - u)) :
    Price (v + s 469) (f (tick T c t) - f (tick T c u)) := by
  have hd := tick_price ht c h
  simpa using (hol_zero ht hf (tick T c u)).price_sub_disc (fun τ _ => hp τ)
    (hd.high (by price [])) mem_disc_self hd

end Freeze

/-! ### A band-preserving primitive

For a tilt rate varying on the fast clock, produce the tilt itself.
Scaling by the inverse ratio of station and short units incurs a large
loss, but spatial decay will compensate in the outer band. We will
also absorb a drift error from using the ordinary time derivative here
instead of the rotating one.
-/

abbrev tiltCost (T : BandSpec) (v : ℝ) : ℝ :=
  v - 21 - ((s 800 : ℝ) - T.r)

theorem Leaning.drive [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]
    {w} (hw : Leaning T v w) (ht : T.OK) (hl : T.lower = true) :
    ∃ W, Leaning T (tiltCost T v) W ∧
      ∀ c t, difZ (fun u => W (tick T c u)) t 1 = w (tick T c t) := by
  have h := hw.band.band.via_lop hw.lifts (-21)
  have hb : T.string (lop (-21) w) := by
    refine .of_off h fun τ hτ => lop_eq_zero fun x hx => hw.band.off fun hh => hτ ?_
    have hp := ((Price.mon (-21)).of_abs_le (hx.trans (le_abs_self _))).mono
      (show -T.β ≤ -21 by price [ht.buffer.1])
    simpa using hh.sub hp
  refine ⟨_, ⟨.smul (.const T.eps⁻¹) (lop_lifts _ hw.lifts), hb.const_smul T.eps⁻¹, fun t =>
    (T.eps_exact.inv.price.smul (lop_price hw.lifts fun x _ => hw.price x)).mono
      (by unfold tiltCost; price [])⟩, fun c t => ?_⟩
  have hg := h.hol.holAt (tick T c t)
  have hd := (hw.band.band.gap hl).primitive hw.lifts
    (show -21 < T.l - T.r by price [ht.l_sub]) (tick T c t)
  rw [(((hasDifZ_tick T c t).comp hg).const_smul T.eps⁻¹).difZ, hg.difZ_eq_smul, hd.difZ,
    inv_smul_smul₀ T.eps_ne]

end Playback
end

/-!
## The short region and sentinels

Use sentinels that extend just into the neck (to capture both sides of
the expansion). This leaves a large gain on either sentinel from the
*other* small variable; at no point must we pick a splicing interface
at a particular depth in the neck or balance the two variables.

In radial variables, `Mid` is the short region and `Out` and `In`
are the outer and inner sentinels. We define these through closed
domains (not halos); the mirror lemmas in `HalfDisc` help to cross
into a halo.
-/

section
namespace Turbo

open Wave Wave.Lab ZoomCalc
open scoped Matrix

variable [Request] [Design] [Block]
variable (T : BandSpec) (r : K)

structure Mid : Prop where
  small : Price (-(s 447 : ℝ)) r
  floor : T.floor ≤ r

structure Out : Prop extends Mid T r where
  outer : Low (s 435) r

structure In : Prop extends Mid T r where
  inner : Price (-(s 435 : ℝ)) (r / T.eps)

/-- Buffer enlargement. `d` is an intermediate power. -/
structure Step (T' : BandSpec) (d : ℝ) : Prop where
  ok : T.OK
  ok' : T'.OK
  eq : T' = T.widen T'.j T'.β
  neck : T.j < T'.j
  lo : T.β < d
  hi : d < T'.β

variable {T r}
variable {T' : BandSpec} {d : ℝ}

namespace Step

variable (h : Step T T' d)
include h

theorem freq : T'.r = T.r := by rw [h.eq]; rfl
theorem eps : T'.eps = T.eps := by rw [h.eq]; rfl
theorem floor : T'.floor = T.floor := by rw [h.eq]; rfl

theorem N : T'.N = T.N := by rw [h.eq]; rfl
theorem sx : T'.sx = T.sx := by rw [h.eq]; rfl
theorem weight : T'.weight = T.weight := by rw [h.eq]; rfl
theorem lower : T'.lower = T.lower := by rw [h.eq]; rfl

theorem loosen : T.Loosen T' := by
  rw [h.eq]
  exact .pad h.neck.le (h.lo.trans h.hi).le

theorem cost : d ≤ (s 446 : ℝ) := h.hi.le.trans h.ok'.buffer.2
theorem d_pos : 0 < d := h.ok.β_pos.trans h.lo

theorem one_lt : 1 < mon (-d) := by zprice +sign [h.d_pos]

end Step

theorem Mid.step (hr : Mid T r) (h : Step T T' d) :
    Mid T' r := ⟨hr.small, h.floor.symm ▸ hr.floor⟩

theorem Out.step (hr : Out T r) (h : Step T T' d) :
    Out T' r := ⟨hr.toMid.step h, hr.outer⟩

theorem In.step (hr : In T r) (h : Step T T' d) :
    In T' r := ⟨hr.toMid.step h, h.eps.symm ▸ hr.inner⟩

theorem Mid.reach (hr : Mid T r) {w} : r ∈ T.reach w .center :=
  Or.inl hr.floor

theorem Mid.pos (hr : Mid T r) : 0 < r := T.floor_pos.trans_le hr.floor

theorem Mid.low (hr : Mid T r) : Low (life - T.r) r :=
  T.reach_low le_rfl hr.reach

theorem Mid.three (hr : Mid T r) : 3 ≤ r / T.eps :=
  (le_div_iff₀ T.eps_pos).mpr (T.floor_eq ▸ hr.floor)

theorem Mid.rho (hr : Mid T r) (ht : T.OK) :
    Price (s 459) (r / T.N) := by
  zprice [hr.small, T.N_exact, ht.high]

theorem mid_active (ht : T.OK) (hf : T.floor ≤ r) (hr : Price (-T.β) r) :
    Mid T r :=
  ⟨hr.mono (by price [ht.buffer.2]), hf⟩

theorem Step.mid (h : Step T T' d) (hf : T.floor ≤ r) (hr : r ≤ 2 * mon (-d)) :
    Mid T r := by
  refine ⟨?_, hf⟩
  zprice +sign [T.floor_pos.trans_le hf, hr, h.cost]

theorem Out.shortY (hr : Out T r) (ht : T.OK) :
    High (s 468) (T.shortY r) :=
  ht.far hr.outer

theorem Out.far (hr : Out T r) (ht : T.OK) :
    High 0 (T.shortY r) :=
  (hr.shortY ht).mono (by price [])

theorem Out.huge (hr : Out T r) (ht : T.OK) :
    7 < r / T.eps := by
  rw [lt_div_iff₀ T.eps_pos]
  zprice +sign [hr.pos, hr.outer, ht.eps_price]

theorem out_ready (ht : T.OK) (hp : 0 < r) (hr : Price (-(s 447 : ℝ)) r)
    (hl : Low (s 435) r) : Out T r :=
  ⟨⟨hr, (T.floor_lt hp ((ht.far hl).mono (by price [])).price).le⟩, hl⟩

theorem Step.out (h : Step T T' d) (hr : r ∈ Set.Icc (mon (-d)) (2 * mon (-d))) :
    Out T r := by
  refine ⟨h.mid ?_ hr.2, ?_⟩
  · zprice +sign [hr.1, h.d_pos, T.floor_exact, h.ok.eps_cost]
  · zprice +sign [hr.1, h.d_pos]

theorem In.high (hr : In T r) (ht : T.OK) : High 0 r := by
  zprice [hr.inner, T.eps_exact, ht.eps_cost]

theorem In.shortX (hr : In T r) (ht : T.OK) :
    High (s 468) (r / T.b) := by
  zprice [hr.inner, T.eps_exact, ht.eps_cost, T.b_exact, ht.neck.2]

theorem in_ready (ht : T.OK) (hf : T.floor ≤ r)
    (hr : Price (-(s 435 : ℝ)) (r / T.eps)) : In T r := by
  refine ⟨⟨?_, hf⟩, hr⟩
  zprice [hr, T.eps_exact, ht.eps_cost]

theorem in_scaled (ht : T.OK) {a} (hf : 3 ≤ a) (ha : Price (-(s 435 : ℝ)) a) :
    In T (T.eps * a) := by
  refine in_ready ht ?_ ?_
  · rw [T.floor_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left hf T.eps_pos.le
  · rw [mul_div_cancel_left₀ _ T.eps_ne]
    exact ha

theorem Mid.cases (hr : Mid T r) (ht : T.OK) :
    Out T r ∨ In T r ∨ r / T.b ∈ Neck.belt T.gap := by
  by_cases ho : Low (s 435) r
  · exact .inl ⟨hr, ho⟩
  by_cases hi : Price (-(s 435 : ℝ)) (r / T.eps)
  · exact .inr (.inl ⟨hr, hi⟩)
  refine .inr (.inr ⟨div_pos hr.pos T.b_pos, ?_, ?_⟩)
  · zprice [ho, T.b_exact, ht.neck.2]
  · rw [T.gap_div_div, T.shortY_eq]
    unfold burner
    zprice [hi]

theorem mid_belt (ht : T.OK) {x} (hx : x ∈ Neck.belt T.gap) :
    Mid T (T.b * x) :=
  ⟨(ht.belt_high hx).price.mono (by price []),
    (T.floor_lt (mul_pos T.b_pos hx.1) (T.belt_far hx).price).le⟩

/-- It suffices to check both sentinels. `D` here is any cutoff
above unit size (in short variables). -/
theorem capture [Neck.ExpansionTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] (ht : T.OK) {f : K → A} {v : ℝ} {D : K} (hD : 1 ≤ D)
    (hn : Neck.Both T.gap (fun x => f (T.b * x)))
    (hs : ∀ r, (Out T r ∨ In T r) → r ≤ D → Price v (f r)) :
    ∀ r, Mid T r → r ≤ D → Price v (f r) := by
  intro r hr hd
  rcases hr.cases ht with ho|hi|hb
  · exact hs r (.inl ho) hd
  · exact hs r (.inr hi) hd
  have h {x} (hx : x ∈ Neck.belt T.gap) : T.b * x ≤ D := by
    zprice +sign [ht.belt_high hx, hD]
  rw [← mul_div_cancel₀ r T.b_ne]
  apply hn.sentinel _ _ (r / T.b) hb
  · intro q hq
    refine ⟨1, zero_lt_one, fun _ hx hl =>
      (hs _ (.inl ⟨mid_belt ht hx, ?_⟩) (h hx)).mono hq.le⟩
    zprice [hl, T.b_exact, ht.neck.2]
  · intro q hq
    refine ⟨1, zero_lt_one, fun _ hx hl =>
      (hs _ (.inr ⟨mid_belt ht hx, ?_⟩) (h hx)).mono hq.le⟩
    rw [T.gap_div, T.shortY_eq] at hl
    unfold burner at hl
    zprice [hl]

section

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A]
variable {w v : ℝ} {f g : K → A}

theorem reach_price (ht : T.OK) (hw : 0 ≤ w)
    (hf : Hol f (shortBall w T.floor))
    (hp : ∀ r ≥ T.floor, Price v (f r)) (hr : r ∈ T.reach w .center) :
    Price v (f r) := by
  rcases hr with h|h
  · exact hp r h
  rw [shortBall_eq_rel hw T.floor_pos.ne' (T.floor_exact.price.mono
    (by price [ht.eps_cost]))] at hf
  rw [relBall_eq_kBall _ T.floor_exact, kBall_eq_disc] at hf h
  exact HalfDisc.disc_right hf (fun r _ => hp r) r h

theorem reach_eq (ht : T.OK) (hw : 0 ≤ w)
    (hf : Hol f (shortBall w T.floor)) (hg : Hol g (shortBall w T.floor))
    (hp : ∀ r ≥ T.floor, f r = g r) (hr : r ∈ T.reach w .center) :
    f r = g r := by
  refine eq_of_price fun p => reach_price ht hw (hf.sub hg) ?_ hr
  intro x hx
  rw [hp x hx, sub_self]
  exact Price.zero

end

/-! ### The lab location -/

variable {x : KV 4}

def Hull (x : KV 4) : Prop := x ∈ shell gate 1

theorem hull_iff :
    Hull x ↔ 3 * ftn ≤ rhoDisk x ∧ rhoDisk x ≤ 2 := by
  unfold rhoDisk
  change ((3 : K)/2 * ftn ≤ _ ∧ _ ≤ 1) ↔ _
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem shell_eq : shell gate 1 = shell (massUnit * 3 / 2) 1 := by
  have : gate = massUnit * 3 / 2 := by
    change (3 : K)/2 * ftn = ftn * 3 / 2
    ring
  rw [this]

variable (T)

theorem sx_div (x) : T.sx x / T.N = rhoDisk x := mul_div_cancel_left₀ _ T.N_ne

theorem sx_eps (x) : T.sx x / T.eps = rhoDisk x / ftn := by
  rw [BandSpec.eps, mul_comm, ← div_div, sx_div]

theorem sx_short (x) : T.short .center (angleAt x) = T.sx x := by
  change T.N * _ = _
  rw [rho_angleAt]; rfl

theorem sx_floor : T.floor ≤ T.sx x ↔ 3 * ftn ≤ rhoDisk x := by
  unfold BandSpec.floor
  rw [mul_comm, BandSpec.sx, mul_le_mul_iff_right₀ T.N_pos]

theorem space_tx (t : K) (y : KV 3) : space (ktx t y) = y :=
  funext (ktx_succ t y)

theorem sx_neg (t : K) (y : KV 3) : T.sx (ktx t (-y)) = T.sx (ktx t y) := by
  rw [BandSpec.sx, BandSpec.sx, rhoDisk, rhoDisk, space_tx, space_tx, krad_neg]

namespace Hull

variable {T} (h : Hull x)
include h

theorem bounds : 3 * ftn ≤ rhoDisk x ∧ rhoDisk x ≤ 2 := hull_iff.mp h

theorem pos : 0 < rhoDisk x :=
  (mul_pos (by norm_num) (mon_pos _)).trans_le h.bounds.1

theorem floor (T : BandSpec) : T.floor ≤ T.sx x := (sx_floor T).mpr h.bounds.1

theorem reach (T : BandSpec) {w} : T.sx x ∈ T.reach w .center := Or.inl (h.floor T)

theorem low (T : BandSpec) : Low (life - T.r) (T.sx x) := T.reach_low le_rfl (h.reach T)

theorem closed : x ∈ shell (massUnit * 3 / 2) 1 := shell_eq ▸ h

theorem halo {w r} : x ∈ sea w r := shell_sub_sea h.closed

theorem fieldSet : x ∈ Hear.fieldSet ftn := by
  refine ⟨h.pos, h.bounds.1, ?_⟩
  change space x ⬝ᵥ space x ≤ 1
  rw [← krad_sq]
  exact pow_le_one₀ (krad_nonneg _) h.2

theorem angleAt : Pulse.angleAt x ∈ Set.Icc (bodyAngle 3) wallAngle :=
  (angleAt_mem_Icc _ 3).mpr h.closed

theorem space_ne : space x ≠ 0 := sea_space_ne le_rfl (h.halo (r := 0))

end Hull

variable {T}

theorem dirAt_neg {t y} (h : Hull (ktx t y)) :
    dirAt (ktx t (-y)) = - dirAt (ktx t y) := by
  have hn := h.space_ne
  rw [space_tx] at hn
  rw [dirAt, dirAt, space_tx, space_tx]
  apply Subtype.ext
  change _ = - (KSph.toSph y).1
  rw [KSph.val_toSph hn, KSph.val_toSph (neg_ne_zero.mpr hn), krad_neg, smul_neg]

theorem Mid.hull (h : Mid T (T.sx x)) (ht : T.OK) : Hull x := by
  have hp := h.rho ht
  rw [sx_div] at hp
  exact hull_iff.mpr ⟨(sx_floor T).mp h.floor, by zprice +sign [hp]⟩

theorem pit_center [Loom] (S : Stage) (T : BandSpec) {A : Type} (f : Slip A) (θ x) :
    pit S T .center f θ x =
      f (T.N * (x 0 - K.pi * clockTurn (x 0) - S.G.vertex)) (T.sx x) (dirAt x) := by
  change f (_ * (x 0 - K.pi * clockTurn (x 0 - 0) - S.G.vertex)) (T.short .center _) _ = _
  rw [sub_zero, sx_short]

variable (T)

/-- Lab point with short radius r, using actual polar direction n. -/
def here (t r : K) (n : KS2) : KV 4 :=
  ktx t ((r / T.N / 2) • n.1)

theorem time_here (t r n) : here T t r n 0 = t := ktx_zero _ _

theorem here_eq_pt (t r n) :
    here T t r n = pt t (angle (r / T.N)) n := by
  rw [pt, rho_angle]; rfl

theorem sx_here (hr : 0 < r) (t n) : T.sx (here T t r n) = r := by
  rw [BandSpec.sx, rhoDisk, here, space_tx, krad_smul, KSph.krad_val, mul_one,
    abs_of_pos (half_pos (div_pos hr T.N_pos)), mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel₀ _ T.N_ne]

theorem here_sx (x) :
    here T (x 0) (T.sx x) (dirAt x) = x := by
  rw [here, sx_div, rhoDisk, mul_div_cancel_left₀ _ two_ne_zero, dirAt, KSph.krad_smul_toSph]
  exact ktx_ksp x

theorem dir_here (hr : 0 < r) (t n) : dirAt (here T t r n) = n := by
  have h := congrArg space (here_sx T (here T t r n))
  rw [sx_here T hr] at h
  conv at h =>
    lhs
    rw [here, space_tx]
  conv at h =>
    rhs
    rw [here, space_tx]
  exact Subtype.ext (smul_right_injective _ (half_pos (div_pos hr T.N_pos)).ne' h)

variable {T}

theorem here_hull (ht : T.OK) (hr : Mid T r) (t n) : Hull (here T t r n) := by
  apply Mid.hull _ ht
  rwa [sx_here T hr.pos]

/-! ### Weights -/

namespace Mid

variable (h : Mid T (T.sx x)) (ht : T.OK)
include h ht

theorem rho_price : Price (s 459) (rhoDisk x) :=
  sx_div T x ▸ h.rho ht

theorem Z_sub : Price (s 459) (kZ x - 1) := by
  set a := space x ⬝ᵥ space x
  have ha : Price (s 459) a := by
    have hp := h.rho_price ht
    unfold rhoDisk at hp
    rw [show a = _ from (krad_sq _).symm]
    zprice [hp]
  have he : kZ x - 1 = -2 * a / (1 + a) := by
    change 2 / (1 + a) - 1 - 1 = _
    have hn : 1 + a ≠ 0 := (KSph.one_add_dot_pos _).ne'
    field_simp; ring
  rw [he]
  zprice [ha]

theorem Z_exact : ExactPrice 0 (kZ x) := by
  zprice [h.Z_sub ht]

theorem Z_sq : Price (s 459) (kZ x ^ 2 - 1) := by
  rw [show kZ x ^ 2 - 1 = (kZ x - 1) * (kZ x + 1) by ring]
  zprice [h.Z_exact ht, h.Z_sub ht]

theorem pad_exact : ExactPrice 0 (kZ x + T.N⁻¹) := by
  zprice [h.Z_exact ht, T.N_exact, ht.r_pos]

theorem fee_exact :
    ExactPrice 0 (T.fee x * (min 1 (T.sx x) / T.N)) := by
  unfold BandSpec.fee
  rcases le_total 1 (T.sx x) with h'|h'
  · rw [min_eq_left h']
    zprice +sign [h.pos, h', T.N_exact, h.Z_exact ht, ht.r_pos]
  · rw [min_eq_right h']
    zprice +sign [h.pos, h', T.N_exact, h.Z_exact ht, ht.r_pos]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem weight_iff (a : A) (v : ℝ) :
    Price v (T.weight x • a) ↔ Price (v - T.r) (rhoDisk x ^ 2 • a) := by
  unfold BandSpec.weight
  constructor <;> intro ha <;>
    zprice [ha, T.N_exact, h.pad_exact ht]

theorem fee_iff (a : A) (v : ℝ) :
    Price v ((T.weight x / T.fee x) • a) ↔
      Price (v - T.r) ((rhoDisk x ^ 2 * (min 1 (T.sx x) / T.N)) • a) := by
  unfold BandSpec.weight
  constructor <;> intro ha <;>
    zprice [ha, T.N_exact, h.pad_exact ht, h.fee_exact ht]

end Mid

/-! ### Clock -/

/-- A time in the primary period, staying safely in the window. -/
def Primary (c t : K) : Prop :=
  ∀ u, High 0 (u - t) → |u - c| ≤ 2

variable {c t u q : K}

theorem Primary.bound (h : Primary c t) : |t - c| ≤ 2 :=
  h _ (by rw [sub_self]; exact High.zero)

theorem Primary.stay (h : Primary c t) (hu : High 0 (u - t)) : Primary c u :=
  fun z hz => h z (by simpa using hz.add hu)

theorem primary_half (h : |t - c| ≤ K.pi / 2) : Primary c t := by
  intro u hu
  have h' : |u - t| ≤ 1 / 4 := by zprice +sign [hu]
  linarith [pi_bounds.right, abs_sub_le u t c]

theorem primary_near (h : High 0 (t - c)) : Primary c t :=
  primary_half ((show |t - c| ≤ 1 by zprice +sign [h]).trans (by linarith [pi_bounds.left]))

theorem primary_fast (ht : T.OK) (hq : Price (-T.β) (T.N * (t - c))) : Primary c t :=
  primary_near (by zprice [hq, T.N_exact, ht.buffer.2, ht.high])

theorem primary_fast_add (ht : T.OK) (hq : Price (-T.β) q) :
    Primary c (c + q / T.N) :=
  primary_fast ht (by rwa [add_sub_cancel_left, mul_div_cancel₀ _ T.N_ne])

theorem Primary.station_stay (h : Primary c (ftn * t)) (hu : Price 0 (u - t)) :
    Primary c (ftn * u) :=
  h.stay (by rw [← mul_sub]; zprice [hu])

variable [Loom] {S : Stage}

theorem vertex_high (hs : S.OK) : High 0 S.G.vertex := by
  have h := hs.price .plus 0 0 (KSph.toSph 0) track_zero
  rw [hs.start, mul_zero, sub_zero] at h
  exact h.high (by price [])

theorem time_safe (hs : S.OK) (h : |t - S.G.vertex| ≤ 2) : |t| ≤ 3 := by
  have hp : |S.G.vertex| ≤ 1 := by zprice +sign [vertex_high hs]
  linarith [abs_sub_abs_le_abs_sub t S.G.vertex]

end Turbo
end

/-!
## Tilting the packet

The angular-velocity correction chosen on the station produces
an integrated tilt. Give it the exact packet structure by cutting
off on the outside and giving its coefficients the fast packet
clock. Agreement with the exact variation `sweep` on the inner band
lets us evaluate its effect without confronting the price of the
undifferentiated tilt. In contrast, on the outer band the spatial
decay means that the whole term will be cheap.
-/

namespace Swash
open scoped Ultra.Auction

open Wave Wave.Lab ZoomCalc
open Playback
open scoped Matrix

variable [Request] [Design] [Block]

/-- Integrated tilt and angular velocity in the fast parameter. -/
structure Driven (T : BandSpec) (v : ℝ) (W w : K → KV 2) : Prop where
  tilt : Leaning T (tiltCost T v) W
  velocity : Leaning T v w
  rate (c t) : difZ (fun u => W (tick T c u)) t 1 = w (tick T c t)

variable {T : BandSpec} {v : ℝ} {W w : K → KV 2}

theorem drive [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]
    (ht : T.OK) (hl : T.lower = true) (hw : Leaning T v w) :
    ∃ W, Driven T v W w := by
  obtain ⟨W, h, h'⟩ := hw.drive ht hl
  exact ⟨W, h, hw, h'⟩

attribute [local price_def] tiltCost

theorem Driven.throttle [ArcTheory] (h : Driven T v W w) (ht : T.OK)
    {b : Baton} (hb : Price 0 b.omega) (c) :
    Throttle b v (s 458) (fun t => W (tick T c t)) (fun t => w (tick T c t)) := by
  refine ⟨h.tilt.lifts.comp (lifts_tick _ _) (fun _ _ => trivial),
    hol_play ht h.tilt.band _, fun t => (h.tilt.price _).mono (by price [ht.high]),
    fun _ => h.velocity.price _, fun t u hu => ?_⟩
  rw [Baton.rate, h.rate, add_sub_right_comm]
  refine Price.add ((freeze ht h.velocity.band h.velocity.price c hu).mono (by price [])) ?_
  have hp := h.tilt.price (tick T c u)
  refine (((Price.mon life).mul hb).smul (p := _) (q := tiltCost T v) ?_).mono (by price [ht.high])
  intro i; fin_cases i
  · exact (hp.apply 1).neg
  · exact hp.apply 0

/-- Radial tilt multiplier; includes the inverse-square along with the cutoff. -/
def veil (T : BandSpec) (r : K) : K :=
  (T.eps / r) ^ 2 * Neck.pad r

/-- Vector of sweep coefficients in short units. -/
def spray (T : BandSpec) (W : K → KV 2) : Slip (KV 2) :=
  fun q r _ => veil T r • W q

section Veil
variable {r : K}

theorem veil_zero (T : BandSpec) (hr : 1 ≤ r) : veil T r = 0 := by
  rw [veil, Neck.pad_zero hr, mul_zero]

theorem veil_inside (T : BandSpec) (hr : High 0 r) :
    veil T r = (T.eps / r) ^ 2 := by
  rw [veil, Neck.pad_high hr, mul_one]

theorem veil_price (T : BandSpec) (hr : Low (life - T.r) r) : Price 0 (veil T r) := by
  unfold veil
  zprice [T.eps_exact, Neck.price_pad r, hr]

theorem veil_outer (ht : T.OK) (hr : Low (s 435) r) :
    Price (life - T.r + s 465) (veil T r) := by
  unfold veil
  zprice [T.eps_exact, Neck.price_pad r, hr, ht.eps_cost]

theorem lifts_veil (T : BandSpec) : LiftsOn (veil T) (Set.Ioi 0) := by
  unfold veil
  simp_rw [div_eq_mul_inv]
  exact .mul (.pow (.mul (.const _) (.inv .id (fun _ hx => ne_of_gt hx))) _) (Neck.lifts_pad .id)

theorem hol_veil [ArcTheory] [ElemTheory] (T : BandSpec) {p : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    Hol (veil T) (relBall p r) := by
  obtain ⟨d, hd⟩ := exists_exact hr.ne'
  have he : ∀ x ∈ relBall p r, ExactPrice d x := by
    intro x hx
    zprice [relBall_val hp hr.ne' hx, hd]
  unfold veil
  simp_rw [div_eq_mul_inv]
  exact .mul (.pow (.mul (.const _) (.inv .id he)) _)
    (fun _ hu hm => Neck.arc_pad hu (fun _ ht => pos_of_relBall hp hr (hm ht))
      (fun _ ht => he _ (hm ht)))

theorem both_veil [Neck.ExpansionTheory] [Neck.NeckTheory] (ht : T.OK) :
    Neck.Both T.gap (fun x => veil T (T.b * x)) := by
  refine ((Neck.Both.const_smul (Neck.Both.inv_id ht.gap_ok T.gap_ne)
    (T.eps / T.b)).pow 2).congr ?_
  intro x hx
  dsimp only
  rw [veil_inside _ (ht.belt_high hx), smul_eq_mul, ← div_eq_mul_inv, div_div]

end Veil

theorem spray_price (h : Leaning T v W) {r} (hr : Low (life - T.r) r) (q n) :
    Price v (spray T W q r n) := by
  simpa [spray] using (veil_price T hr).smul (h.price q)

variable [Loom] {S : Stage}

theorem spray_close [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]
    (h : Leaning T v W) (ht : T.OK) (hp : 0 ≤ S.P.p) (hw : 0 ≤ S.w) :
    Close S T .center (spray T W) where
  bound := ⟨v, fun _ _ hr => spray_price h (T.reach_low hw hr) _⟩
  string r _ _ := h.band.const_smul _
  support q r hr n hn := by
    have h' : r < 1 := by
      by_contra! hh
      exact hn (by rw [spray, veil_zero T hh, zero_smul])
    zprice +sign [h', T.reach_pos hw hr, ht.β_pos]
  lifts_coord i := by
    refine LiftsOn.apply (LiftsOn.coord ?_) i
    exact .smul ((lifts_veil T).comp (.fst (.snd .id)) fun _ hx => T.reach_pos hw hx.2.1)
      (h.lifts.comp (.fst .id) fun _ _ => trivial)
  wall := by nofun
  center _ q _ hr _ :=
    .smul ((hol_veil T hw (T.reach_pos hw hr)).comp (.fst .id) fun _ hx => hx.1.2) (.const _)
  far _ q _ hr _ _ :=
    .smul ((hol_veil T hp (T.reach_pos hw hr)).comp (.fst .id) fun _ hx => hx.1.2) (.const _)
  both _ _ _ := (both_veil ht).smul_const _

open Turbo

section

variable (S T W)

/-- Sweeping packet in lab coordinates. -/
def plume (d : Fin 2 → LabTen) : LabTen :=
  fun θ x => ∑ i, pit S T .center (spray T W) θ x i • d i θ x

variable {d : Fin 2 → LabTen} {x : KV 4}

theorem plume_zero (hx : 1 ≤ T.sx x) (θ) :
    plume T W S d θ x = 0 := by
  unfold plume
  apply Finset.sum_eq_zero
  intro i _
  rw [pit_center, spray, veil_zero T hx, zero_smul, Pi.zero_apply, zero_smul]

theorem plume_sweep (hx : High 0 (T.sx x)) (θ)
    (hp : pit S T .center (spray T W) θ x =
      spray T W (T.N * (x 0 - S.G.vertex)) (T.sx x) (dirAt x)) :
    plume T W S d θ x = sweep d (fun u => W (tick T S.G.vertex u)) θ x := by
  unfold plume sweep
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : T.eps / T.sx x = ftn / rhoDisk x := by
    rw [BandSpec.eps, BandSpec.sx, mul_comm, mul_div_mul_left _ _ T.N_ne]
  beta_reduce
  rw [hp, spray, veil_inside T hx, Pi.smul_apply, smul_assoc, he, tick]
  rw [show massUnit * (x 0 / ftn) = x 0 from mul_div_cancel₀ _ (mon_pos _).ne']

variable {q R j b a} (hd : Vane q R j b a d)
include hd

theorem plume_symm (θ) (hx : Hull x) : (plume T W S d θ x).IsSymm := by
  rw [plume, Fin.sum_univ_two]
  exact ((hd.symm _ _ _ hx).smul _).add ((hd.symm _ _ _ hx).smul _)

theorem plume_invt : InvtT (plume T W S d) (shell gate 1) := by
  intro θ t y hy
  unfold plume
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pit_center, pit_center, spray, spray, ktx_zero, ktx_zero, sx_neg,
    hd.invt i _ _ _ hy, mul_smul_comm, smul_mul_assoc]

theorem plume_base (hx : Hull x) (hr : rhoDisk x ≤ 7 * ftn) (θ) : plume T W S d θ x = 0 := by
  unfold plume
  exact Finset.sum_eq_zero (fun i _ => by rw [hd.near i _ _ hx hr, smul_zero])

variable {T W}
variable (ht : T.OK) (h : Driven T v W w)
include ht h

theorem plume_cost (hx : Hull x) (θ) : Price (v - life) (plume T W S d θ x) :=
  Price.sum (fun i _ => by
    rw [pit_center]
    exact (((spray_price h.tilt (hx.low T) _ _).apply i).smul
      ((hd.full i).price _ _ hx.fieldSet)).mono (by price [ht.high]))

theorem plume_cheap (hx : Hull x) (hr : Low (s 435) (T.sx x)) (θ) :
    Price (v + s 464) (plume T W S d θ x) :=
  Price.sum (fun i _ => by
    rw [pit_center, spray]
    exact ((((veil_outer ht hr).smul (h.tilt.price _)).apply i).smul
      ((hd.full i).price _ _ hx.fieldSet)).mono (by price []))

end

end Swash

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
