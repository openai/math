module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Person
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Waver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Peers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Shadow

/-!
# Comparing launches

For path regularity we compare actual launch with a massless
comparator (**dry**). This file proves `SwitchTheory`.

* We bound the effect of removing mass in the *uniform noise bills*
  of Ticket. We evolve Picard differences using the frame difference,
  so the same billing algebra applies; equality of the proxy with
  the difference is only needed on the active time interval.
* Then we compare two dry launches at neighboring knob settings, to
  negligible precision. More precisely we compare slots whose tags
  agree on common modes. Each chart has its own finite system, and
  common-mode agreement suffices since the varying hard cutoffs do
  not affect the system beyond negligible error. We set up both the
  ODE stability and the operator comparison needed.
* For perturbing the knob itself we use wave frame results, as well
  as direct checks of the effect on charts and launch amplitudes.
  To compare pulled fields we align physical coordinates exactly;
  similarly, the launch amplitude calls its input on spot coordinates
  we can align. Finally we compare the physical sums chart by chart.

The two scales of precision are important here. For example, we do
not use error estimates for the Picard equation at final depth for
the second comparison: those have fixed-power errors; we use the
exact step-by-step equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Set Troupe

local notation "N" => Freq.N

namespace Venue

variable [Freq]

theorem Valid.dry [Wave.Data] [Wave.API]
    {v : Family Venue} (h : Valid v) (g : Ev (Loops v.P v.d)) :
    Valid v.dry where
  day := h.day
  apart := h.apart
  ready _ := ⟨h.valid,Freq.high,h.bg,.zero⟩
  coherent := by
    obtain ⟨m,a⟩ := h.coherent
    refine ⟨degree,?_⟩
    filter_upwards [g,a] with _ l p
    exact Venue.coherent v.dry
      ⟨p.tags,p.reserve,p.disjoint,fun k hk j => (p.echo k hk 0 j).tag.symm⟩ l
      (fun _ _ _ => rfl)

/-! ### The active interval -/

abbrev Lane := Traj Note
abbrev Mixer := ℝ → Op Note Note

omit [Freq] in
def line : ComplexField →ₗ[ℂ] Lane where
  toFun f := sliceHat f
  map_add' _ _ := funext fun _ => vanalyze.map_add _ _
  map_smul' _ _ := funext fun _ => vanalyze.map_smul _ _

section
omit [Freq]

theorem play_line (K : ℝ) (a : Verse) (f : ComplexField) (y) :
    play K a f y = vsynth (op K 0 (a (y 0)) (line f (y 0))) (sp y) := by
  rw [play_apply]
  dsimp only
  rw [act_apply]; rfl

theorem play_point (K : ℝ) (a : Verse) {f g : ComplexField} {y}
    (e : line f (y 0) = line g (y 0)) :
    play K a f y = play K a g y := by rw [play_line,play_line,e]

theorem lamp_cap {c : Chart} (hc : c.Works) {y : V 4} (h : lamp c y ≠ 0) :
    y 0 ∈ propCap := by
  have z := hc.cut_mem lamp_width (left_ne_zero_of_mul h)
  constructor <;> linarith only [(abs_le.mp z.1).1,(abs_le.mp z.1).2]

theorem line_play (K : ℝ) (a : Verse) (f : ComplexField) (t : ℝ) :
    line (play K a f) t = op K 0 (a t) (line f t) := hat_play ..

def boxMix (K : ℝ) (S : Set Note) (a : Verse) : Mixer :=
  fun t => projOp S ∘ₗ op K 0 (a t) ∘ₗ projOp S

theorem projected (K : ℝ) {S : Set Note} (a : Verse) {f : ComplexField} {t : ℝ}
    (h : Supported S (line f t)) :
    projOp S (line (play K a f) t) = boxMix K S a t (line f t) := by
  rw [line_play,boxMix,LinearMap.comp_apply,LinearMap.comp_apply,h.proj]

end

theorem fold_cap [UIdx] (v : Venue) (hc : v.c.Works) {f g : ℤ → ComplexField}
    (h : ∀ j y, y 0 ∈ propCap → f j y = g j y) : v.foldMix f = v.foldMix g := by
  apply congrArg (fun x => (noiseWeight N / N) • twiceReal x)
  funext z
  change chorus v.c f z = chorus v.c g z
  rw [chorus_apply,chorus_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [solo_apply,solo_apply]
  by_cases l : lamp v.c (v.c.coords j z) = 0
  · rw [l,zero_smul,zero_smul]
  rw [h _ _ (lamp_cap hc l)]

theorem path {S : Hy (Set Note)} {G : Hy Mixer}
    {a : Hy Prelude} {f z : Hy ComplexField} (h : RingSolution N S G a f z) :
    Ev (PathDerivOn propCap (line z) (fun t =>
      G t (line z t) + projOp S (line f t))) := by
  filter_upwards [h.packet.reg.sliceHat_deriv,h.equation] with _ d e i t ht
  exact ((e t ht) ▸ d t i).hasDerivWithinAt

structure Channel (S : Set Note) (G A : Mixer) (init : Arr Note)
    (prev next : Lane) : Prop where
  path : PathDerivOn propCap next (fun t => G t (next t) + A t (prev t))
  begin : next 0 = init
  prev_support (t) : Supported S (prev t)
  next_support (t) : Supported S (next t)

namespace Active

variable [Later] [Wave.Data] [Wave.API] [Wave.CenterAPI] [Duhamel] [DuhamelAPI]
    [PacketAPI] [HardAPI] [SymbolAPI] [TravelAPI]
variable {v : Family Venue} {δ : ℝ} {u : Hy Seed}
  (h : Active v δ u) (j : Hy ℤ)
  {x : Family (Arr NoiseSlot)} (hx : OBall subpow 1 x 1)
include h hx

theorem prev (n : ℕ) :
    Ev (∀ t, Supported (v.s j).box (line ((v.s j).sound n u x) t)) := by
  cases n with
  | zero =>
    simp only [Score.sound_zero,map_zero]
    exact .of_forall fun [_] _ _ _ => rfl
  | succ n => exact (h.solution j hx n).support

theorem channel (n : ℕ) :
    Ev (Channel (v.s j).box ((v.s j).G 0)
      (boxMix capFreq (v.s j).box ((v.s j).extra u))
      ((v.s j).first u x)
      (line ((v.s j).sound n u x)) (line ((v.s j).sound (n+1) u x))) := by
  have a := h.solution j hx n
  filter_upwards [path a,a.initial,h.prev j hx n,a.support] with _ d b p q
  refine ⟨d.congr_deriv (fun _ _ => congrArg (_ + ·) (projected _ _ (p _))),?_,p,q⟩
  rw [analyze_begin] at b
  refine b.trans ?_
  change projOp (v.s j).box (projOp _ _) = _
  exact projOp_idem _ _

end Active

section
omit [Freq]

variable {S S' : Set Note} {G A G' A' : Mixer} {i i' : Arr Note} {p y p' y' : Lane}

def drive (A : Mixer) (g a : Mixer) (y p d : Lane) : Lane :=
  fun t => g t (y t) + a t (p t) + A t (d t)

theorem Channel.diff (h : Channel S G A i p y) (h' : Channel S' G' A' i' p' y') :
    PathDerivOn propCap (y - y') (fun t =>
      G t ((y-y') t) + drive A (G-G') (A-A') y' p' (p-p') t) := by
  refine (h.path.sub h'.path).congr_deriv (fun t _ => ?_)
  simp only [Pi.sub_apply,drive,LinearMap.sub_apply,map_sub]
  abel

theorem mix_sub (K : ℝ) (S) (a b : Verse) :
    boxMix K S a - boxMix K S b = boxMix K S (a-b) := by
  funext t
  apply LinearMap.ext
  intro x
  simp [boxMix]

end

/-! ### Exact comparison with a proxy -/

omit [Freq] in
def stimulus (K : ℝ) (a g b : Verse) (y p d : ComplexField) : ComplexField :=
  play K g y + play K b p + play K a d

omit [Freq] in
theorem shadow {K : ℝ} {S : Set Note}
    {g a g' a' : Verse} {i : Arr Note} {p y : Lane} {p' y' d : ComplexField} {r : Lane}
    (gen : FGenOn propCap S (boxMix K S g))
    (h : Channel S (boxMix K S g) (boxMix K S a) i p y)
    (h' : Channel S (boxMix K S g') (boxMix K S a') i (line p') (line y'))
    (prev : EqOn (line d) (p - line p') propCap)
    (z : r 0 = 0)
    (der : PathDerivOn propCap r (fun t => boxMix K S g t (r t) +
      projOp S (line (stimulus K a (g-g') (a-a') y' p' d) t))) :
    EqOn r (y - line y') propCap := by
  refine gen.unique zero_mem_propCap ?_ (h.diff h') ?_
  · refine der.congr_deriv (fun t ht => ?_)
    have w : Supported S (line d t) := prev ht ▸ ((h.prev_support t).sub (h'.prev_support t))
    dsimp only
    rw [stimulus, map_add,map_add,Pi.add_apply,Pi.add_apply,map_add,map_add,
      projected _ _ (h'.next_support t),projected _ _ (h'.prev_support t),
      projected _ _ w, prev ht,mix_sub,mix_sub]
    rfl
  · rw [z,Pi.sub_apply,h.begin,h'.begin,sub_self]

/-! ### Billing the proxy -/

variable {T : Hy Type} {τ : Tariff subpow (T × NoiseSlot)}

theorem pin_zero [UIdx] (m : Wave.Mark) (f) : pin m 0 f = 0 := by
  simpa using pin_sum m 0 ∅ f

theorem clip_zero : ClipKit τ 1 (fun _ => 0) where
  tame := .one
  small := .rfl
  reg _ := .of_forall fun [_] _ => ⟨.const _,contDiff_const⟩
  clip _ hf := by
    simp only [pin_zero,one_mul]
    exact .zero hf.scale hf.tame

theorem fee : Tame N⁻¹ := Freq.tame.inv

variable [Wave.Data] [Later] [Wave.HingeAPI]
    [PacketAPI] [HardAPI] [SymbolAPI]
variable {v : Family Venue} {δ : ℝ} {u : Family (T → Seed)} {j : Hy ℤ}

namespace Ticket
variable (h : Ticket v δ u j τ)
include h

section
variable {f : Family (T × NoiseSlot → ComplexField)}
    (hf : τ.Bill True N f 1)
include hf

theorem mass_base :
    τ.Bill True N (fun i =>
      play capFreq ((v.s j).gen 0 - (v.dry.s j).gen 0) (f i)) N⁻¹ := by
  have e := played fee clip_zero hf (Wave.HingeAPI.mass (h.base.ready j) j).1
  simp only [Venue.s, read_zero]
  simpa only [mul_one] using! e

theorem mass_gen :
    τ.Bill True N (fun i =>
      play capFreq ((v.s j).gen (u i.1) - (v.dry.s j).gen (u i.1)) (f i)) N⁻¹ := by
  simpa only [mul_one] using!
    played fee h.kit hf (Wave.HingeAPI.mass (h.base.ready j) j).1

theorem mass_extra :
    τ.Bill True N (fun i =>
      play capFreq ((v.s j).extra (u i.1) - (v.dry.s j).extra (u i.1)) (f i)) N⁻¹ := by
  refine ((h.mass_gen hf).sub (h.mass_base hf)).congr (.of_forall ?_)
  intro; funext i
  rw [Pi.sub_apply, ← LinearMap.sub_apply, ← map_sub, Score.extra,Score.extra,
    sub_sub_sub_comm]

theorem mass_sing :
    τ.Bill True N (fun i =>
      play capFreq ((v.s j).sing .wave (u i.1) - (v.dry.s j).sing .wave (u i.1))
        (f i)) N⁻¹ := by
  have e := played (Freq.tame.pow 2).inv h.kit hf
    ((Wave.HingeAPI.mass (h.base.ready j) j).2.mapSym valueProj.toContinuousLinearMap)
  exact e.trans (by ugrow [Freq.large]) fee

end

end Ticket

def throb [UIdx] (v : Venue) (j : ℤ) (w : Seed) (x : Arr NoiseSlot)
    [Duhamel] (n : ℕ) :=
  stimulus capFreq ((v.s j).extra w)
    ((v.s j).gen 0 - (v.dry.s j).gen 0)
    ((v.s j).extra w - (v.dry.s j).extra w)
    ((v.dry.s j).sound (n+1) w x) ((v.dry.s j).sound n w x)

variable [Duhamel]

def pulse [UIdx] (v : Venue) (j : ℤ) (w : Seed) (x : Arr NoiseSlot) : ℕ → ComplexField
  | 0 => 0
  | n+1 =>
    Duhamel.solve (v.s j).box ((v.s j).G 0)
      (0, v.throb j w x n (pulse v j w x n))

def bloom [UIdx] (v : Venue) (j : ℤ) (w : Seed) (x : Arr NoiseSlot) (n : ℕ) :=
  play capFreq ((v.s j).sing .wave w) (v.pulse j w x n) +
    play capFreq ((v.s j).sing .wave w - (v.dry.s j).sing .wave w)
      ((v.dry.s j).sound n w x)

namespace Ticket

variable (h : Ticket v δ u j τ) (g : Ticket v.dry δ u j τ)
include h g
variable [∀ [UIdx], Nonempty T] [Wave.API] [Wave.CenterAPI] [DuhamelAPI]

local notation "good" f:max => τ.Bill True N f N⁻¹

theorem throb_bill (n : ℕ) {f : Family (T × NoiseSlot → ComplexField)} (b : good f) :
    good (fun i => v.throb j (u i.1) (unit i.2) n (f i)) :=
  ((h.mass_base (g.sound _)).add (h.mass_extra (g.sound _))).add
    (extra_cost' h.base.toValid h.kit b h.base.pos)

theorem pulse_bill (n : ℕ) : good (fun i => v.pulse j (u i.1) (unit i.2) n) := by
  induction n with
  | zero =>
    simp only [pulse]
    exact .zero Freq.high.scale fee
  | succ n ih =>
    simp only [pulse]
    exact solve_cost h.base.toValid j (.zero fee.nz) (fun _ => .zero) (h.throb_bill g n ih)

theorem bloom_bill (n : ℕ) : good (fun i => v.bloom j (u i.1) (unit i.2) n) :=
  (sing_cost h.base.toValid h.kit (h.pulse_bill g n) _).add (h.mass_sing (g.sound n))

variable [TravelAPI] (i : Family (T × NoiseSlot))

local notation "a" => u (Prod.fst i)
local notation "x" => unit (Prod.snd i)

theorem pulse_cap (n : ℕ) :
    Ev (EqOn (line (v.pulse j a x n))
      (line ((v.s j).sound n a x) - line ((v.dry.s j).sound n a x)) propCap) := by
  induction n with
  | zero => simp only [pulse,Score.sound_zero,map_zero,sub_self]; exact .of_forall fun [_] _ _ => rfl
  | succ n ih =>
    obtain ⟨_,e⟩ := h.base.evolution j
    have b := h.throb_bill g n (h.pulse_bill g n)
    have r := e.solution .zero (b.bundle i).low
    simp only [pulse]
    filter_upwards [e.fGenOn, (h.active i.1).channel j (vol_unit i.2) n,
      (g.active i.1).channel j (vol_unit i.2) n, ih, r.initial, path r]
      with _ gen q q' prev z d
    refine shadow (gen.mono isPreconnected_Icc cap_sub) q q' prev ?_ d
    simpa using! z

theorem bloom_cap (n : ℕ) :
    Ev (∀ y, y 0 ∈ propCap → v.bloom j a x n y =
      (v.s j).music n .wave a x y - (v.dry.s j).music n .wave a x y) := by
  filter_upwards [h.pulse_cap g i n] with _ e y hy
  rw [bloom,Pi.add_apply, play_point (y := y)
    (g := (v.s j).sound n a x - (v.dry.s j).sound n a x) _ _ (by rw [map_sub]; exact e hy)]
  rw [map_sub,map_sub,LinearMap.sub_apply,Pi.sub_apply,Pi.sub_apply,sub_add_sub_cancel,
    Score.music_apply,Score.music_apply]
  rfl

end Ticket

variable [∀ [UIdx], Nonempty T] [Wave.API] [Wave.CenterAPI]
  [DuhamelAPI] [TravelAPI] [BridgeAPI]

theorem cost_diff (r : τ.IsReal)
    (h : ∀ j, Ticket v δ u j τ) (g : ∀ j, Ticket v.dry δ u j τ) :
    τ.RBill True N (fun i => (v.cast δ).wave (u i.1) i.2 -
      (v.dry.cast δ).wave (u i.1) i.2) (noiseWeight N / N^2) := by
  refine fold_bill (h 0).base.valid r
    (fun j i => v.bloom j (u i.1) (unit i.2) (depth δ))
    (fun j => (h j).bloom_bill (g j) _) (by ugrow []) (ev_forall'.mpr fun i => ?_)
  have e : Ev (∀ j y, y 0 ∈ propCap →
      v.bloom j (u i.1) (unit i.2) (depth δ) y =
        (v.stage δ).emit .wave (u i.1) j i.2 y -
        (v.dry.stage δ).emit .wave (u i.1) j i.2 y) :=
    ev_forall.mpr (fun j => (h j).bloom_cap (g j) i (depth δ))
  filter_upwards [e, (h 0).base.valid.works] with _ e w
  rw [wave,wave,foldMix_eq,foldMix_eq, show v.dry.foldMix = v.foldMix from rfl, ← map_sub]
  exact fold_cap _ w (fun j y ht => (e j y ht).symm)

variable [MaskTheory] [ExchangeAPI] [SliceFeeAPI]

theorem cost_dry (h : Valid v) (g : Valid v.dry)
    (d : 0 < δ) (d' : δ < 1) (b : Batch δ u) (s : Bool) :
    MBill (mask s) (!s) True N (fun i => (v.cast δ).wave (u i) -
      (v.dry.cast δ).wave (u i)) (noiseWeight N / N^2) :=
  cost_diff (τ := properFee T s) masked.isReal
    (fun j => ticket_of_clip h d d' b (clipKit h d d' b j))
    (fun j => ticket_of_clip g d d' b (clipKit g d d' b j))

end Venue

/-! ### Stability of the active system -/

namespace Venue
variable [Freq]

theorem ap_tiny {A : Hy (Op Note Note)} (ha : OBd poly 1 1 A 1)
    {z : Hy (Arr Note)} (hz : Dust z) : Dust (A z) := by
  simpa only [one_mul] using ha.ap_right hz

def Faint (d : Hy Lane) := ∀ t : Hy ℝ, Ev (t ∈ propCap) → Dust (d t)
def Mild (d : Hy Lane) := ∀ t : Hy ℝ, Ev (t ∈ propCap) → OBall poly 1 (d t) 1

variable {S S' : Hy (Set Note)} {G G' A A' : Hy Mixer}
    {F : Hy Wave.Gen} {p y p' y' d : Hy Lane}

theorem stability (e : RingEvolution N S F G) (init : Dust (y 0))
    (path : Ev (PathDerivOn propCap y (fun u => G u (y u) + d u))) (f : Faint d) :
    Faint y := by
  intro t ht
  have h : Ev (PathDerivOn propCap (fun u => prop G t u (y u)) (fun u => prop G t u (d u))) := by
    filter_upwards [e.fGenOn,path,ht] with _ gen w b
    simpa only [add_sub_cancel_left] using!
      (gen.mono isPreconnected_Icc cap_sub).transport_deriv b w
  have z : Ev ((0 : ℝ) ∈ propCap) := .of_forall zero_mem_propCap
  have g (u : Hy ℝ) (hu : Ev (u ∈ propCap)) :=
    e.prop_bound poly (hu.mono fun h => cap_sub h) (ht.mono fun h => cap_sub h)
  have m := RBall.mean h (.of_forall isPreconnected_Icc) z ht
    (fun u hu => ap_tiny (g u hu) (f u hu))
  simpa only [prop_self,LinearMap.id_apply,sub_add_cancel] using!
    (m.trans (by ugrow [in_interval_small (ht.mono fun h => cap_sub h)])).add
      (ap_tiny (g 0 z) init)

structure Cross (G A G' A' : Hy Mixer) (i i' : Hy (Arr Note)) : Prop where
  base : Dust (i-i')
  gen (t : Hy ℝ) : DustOp (G t - G' t)
  extra (t : Hy ℝ) : DustOp (A t - A' t)
  price (t : Hy ℝ) : OBd poly 1 1 (A t) 1

theorem step {i i' : Hy (Arr Note)}
    (b : Cross G A G' A' i i')
    (e : RingEvolution N S F G)
    (h : Ev (Channel S G A i p y)) (h' : Ev (Channel S' G' A' i' p' y'))
    (m : Mild p') (n : Mild y') (prev : Faint (p-p')) :
    Faint (y-y') := by
  refine stability (d := drive A (G-G') (A-A') y' p' (p-p')) e
    (b.base.congr ?_) ((h.and h').mono fun a => a.1.diff a.2) ?_
  · filter_upwards [h,h'] with _ u v
    rw [Pi.sub_apply,u.begin,v.begin]
  intro t ht
  exact (((b.gen t).ap_one (n t ht)).add ((b.extra t).ap_one (m t ht))).add
    (ap_tiny (b.price t) (prev t ht))

end Venue

/-! ### Comparing gated operators with possibly different gates

There is a common core of modes (intersection of universal cutoffs)
which contains *both* inner gates. We can move either gate to this
common core with negligible operator error by the shell estimates.
-/

open scoped Peers

local macro:max "atG[" g:term "]" x:term:max : term => `(atFreq[$g] $x)

namespace Shell

variable {g : Freq} [f : Freq] {a b : Hy Voice} {c c' : Hy Chart}
  {q q' A A' : Hy ℝ}

theorem peer_reg (p : Peers f g) (h : SymReg q a) : atFreq[g] SymReg q a := by
  obtain ⟨A,t,w⟩ := h.reg
  have t := p.tame t
  refine atFreq[g] ⟨atFreq[f] h.per, A, t, fun x ξ h => ?_⟩
  exact p.subpow_eq ▸ w x ξ (h.trans (p.2.pow 100))

theorem peer_dust (p : Peers f g) {T : Hy ChordOp} (h : DustOp T) :
    atFreq[g] DustOp T := by unfold DustOp; rw [← p.poly_eq]; exact h

theorem core_eq [UIdx] {S : Finset (Λ 3)} (hs : S ⊆ rafters)
    (r : ℝ) (a : Voice) :
    crateOp S (op capFreq r a) = crateOp S (qt r a) := by
  have e : hatch S EAlg.SymIx ⊆ portBox capFreq :=
    fun _ h => mem_freqBall.mp (hs h.1)
  rw [crateOp_eq, crateOp_eq, op_eq]
  refine LinearMap.ext fun x => ?_
  change projOp (hatch _ _) (projOp (portBox _) (qt _ _ (projOp (portBox _) (projOp _ x)))) = _
  rw [projOp_projOp,projOp_projOp,inter_eq_self_of_subset_left e,inter_eq_self_of_subset_right e]
  rfl

variable [Later] [HardAPI] [SymbolAPI] {S : Hy (Finset (Λ 3))}

theorem to_core (h : Shell c q A a) (r : ℝ) (hs : Ev (S ⊆ rafters))
    (hc : Ev (fence c ⊆ S)) :
    DustOp (playOp c r a - crateOp S (qt r a)) := by
  refine (crateOp_bd (S := S) (h.dust r)).congr ?_
  filter_upwards [hs, ((h.price r).widen hc).crate] with _ hs hc
  rw [map_sub,crateOp_self _ hc,core_eq hs]

omit [HardAPI] [SymbolAPI] in
theorem roof (h : Shell c q A a) (p : Peers f g) :
    Ev (fence c ⊆ (atFreq[g] rafters)) := by
  refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
  have ha := (Wave.freq_of_ann h.valid Freq.high (a := 100) (by norm_num)
    (hk.mono fun h => mem_fence.mp h)).1
  have cap : capFreq ≲ (atFreq[g] capFreq) := p.1.pow 100
  have hb : ‖freq k‖ ≺ₛ (atFreq[g] capFreq) := by ugrow [ha, Freq.high.scale.cap, cap]
  filter_upwards [hb.strict.lt, atFreq[g] capFreq_pos] with _ h hp
  rw [abs_norm, abs_of_pos hp] at h
  exact mem_freqBall.mpr h.le

omit [Later] [HardAPI] [SymbolAPI] in
theorem quick (h : Shell c q A a) (p : Peers f g) :
    SymReg g.N a := by
  have w := p.freq.1
  exact h.band.reg.mono_freq (h.gap.slow.pos.mono ne_of_gt) (by ugrow [h.gap.gap,w])

theorem parallel [@Later g] (p : Peers f g)
    (h : Shell c q A a) (h' : atFreq[g] Shell c' q' A' b)
    (z : a ≋ b) (r : ℝ) :
    DustOp (playOp c r a - (atFreq[g] playOp c' r b)) := by
  let S : Hy (Finset (Λ 3)) := fence c ∪ (atFreq[g] fence c')
  have ht : Ev (S ⊆ rafters) :=
    ((h.roof (.refl f)).and (atFreq[g] h'.roof p.symm)).mono fun x =>
      Finset.union_subset x.1 x.2
  have ht' : Ev (S ⊆ (atFreq[g] rafters)) :=
    ((h.roof p).and (atFreq[g] h'.roof (.refl g))).mono fun x =>
      Finset.union_subset x.1 x.2
  have left := h.to_core r ht (.of_forall fun [_] _ h => Finset.subset_union_left h)
  have right := atFreq[g] peer_dust p.symm
    (h'.to_core r ht' (.of_forall fun [_] _ h => Finset.subset_union_right h))
  have reg := (h.quick (.refl f)).sub (atFreq[g] peer_reg p.symm (h'.quick p.symm))
  refine ((left.add (crateOp_bd (S := S)
    (reg.op_dust Freq.high.scale r (fun _ _ _ => z.norm_sub _)))).sub right).congr ?_
  filter_upwards [ht] with _ t
  rw [core_eq t, map_sub,map_sub]
  abel

theorem parallel_full [@Later g] (p : Peers f g)
    (h : Shell c q A a) (h' : atFreq[g] Shell c' q' A' b)
    (z : a ≋ b) (r : ℝ) :
    DustOp (op capFreq r a - (atFreq[g] op capFreq r b)) := by
  have right := atFreq[g] peer_dust p.symm (h'.dust r)
  refine (((h.parallel p h' z r).sub (h.dust r)).add right).congr (.of_forall ?_)
  intro; abel

end Shell

namespace Venue

variable {g : Freq} [f : Freq]

theorem peer_small (p : Peers f g) {x : Hy (Arr Note)} (h : OBall poly 1 x 1) :
    atFreq[g] OBall poly 1 x 1 := p.poly_eq ▸ h

theorem tagged {A B : Hy ChordOp} {S T : Hy (Set Note)} {x y : Hy (Arr Note)}
    (d : DustOp (A-B))
    (a : Ev (InSupp S A)) (b : Ev (InSupp T B))
    (hx : OBall poly 1 x 1) (hy : OBall poly 1 y 1)
    (e : Ev (EqOn x y (S ∩ T))) : Dust (A x - B y) := by
  have r : OBall poly 1 (projOp S (x - y)) 1 := by
    obtain ⟨c,h,w⟩ := hx.sub hy
    exact ⟨c,h.mono (fun z => Ball.proj z _),w⟩
  refine (d.ap_one (hy.add r)).congr ?_
  filter_upwards [a,b,e] with _ a b e
  rw [LinearMap.sub_apply]
  refine congrArg₂ _ (a.read fun i hi => ?_) (b.read fun i hi => ?_)
  · rw [Pi.add_apply, projOp_mem _ hi, Pi.sub_apply, add_sub_cancel]
  rw [Pi.add_apply]
  by_cases z : i ∈ S
  · rw [projOp_mem _ z, Pi.sub_apply, e ⟨z, hi⟩,sub_self,add_zero]
  · rw [projOp_notMem _ z, add_zero]

theorem responsive {A B : Hy ChordOp} {x y : Hy (Arr Note)}
    (d : DustOp (A-B)) (a : OBd poly 1 1 A 1)
    (e : Dust (x-y)) (hy : OBall poly 1 y 1) :
    Dust (A x - B y) := by
  simpa only [map_sub,LinearMap.sub_apply,sub_add_sub_cancel] using (ap_tiny a e).add (d.ap_one hy)

theorem Mild.of_peer (p : Peers f g) {z : Hy Lane} (h : Mild z) :
    atFreq[g] Mild z := fun t ht => peer_small p (h t ht)

variable [Wave.Data]

abbrev Knob [UIdx] := Option NoiseSlot
def input [UIdx] (k : Knob) : Arr NoiseSlot := k.elim 0 unit

def state [UIdx] [Duhamel] (v : Venue) (u : Seed) (k : Knob) (j : ℤ) (n : ℕ) : Lane :=
  line ((v.s j).sound n u (input k))

def song [UIdx] [Duhamel] (v : Venue) (δ : ℝ) (u : Seed) (k : Knob)
    (j : ℤ) : ComplexField :=
  (v.s j).music (depth δ) .wave u (input k)

def pre [UIdx] (v : Venue) (u : Seed) (k : Knob) (j : ℤ) : Arr Note :=
  v.startNote j u (v.row k j)

def echo [UIdx] (v : Venue) (u : Seed) (j : ℤ) : Mixer :=
  fun t => playOp v.c 0 ((v.s j).extra u t)

section
variable [UIdx] (v : Venue) (u : Seed) (k : Knob) (j : ℤ)

theorem pre_eq : v.pre u k j = (v.s j).first u (input k) := by
  rw [first_eq,opening_crateOp, ← Shell.play_eq]
  rfl

theorem pre_reads : InSupp (Wave.box v.c N) (v.startNote j u) := by
  rw [← hatch_fence]
  exact (v.start_crate j u).inp

theorem echo_eq : v.echo u j = boxMix capFreq (v.s j).box ((v.s j).extra u) := by
  funext t
  rw [echo,Shell.play_eq,crateOp_eq,hatch_fence]
  rfl

variable [Duhamel]

theorem song_song (δ : ℝ) (t : ℝ) :
    line (v.song δ u k j) t =
      op capFreq 0 ((v.s j).sing .wave u t) (v.state u k j (depth δ) t) := by
  rw [song, Score.music_apply,line_play]
  rfl

theorem dry_eq (δ : ℝ) :
    v.soloDry δ u k = v.dry.foldMix (v.dry.song δ u k) := by
  cases k with
  | none =>
    have e : v.dry.song δ u none = 0 := funext fun _ => map_zero _
    rw [e,map_zero]; rfl
  | some s =>
    change (v.dry.cast δ).wave _ _ = _
    rw [wave,foldMix_eq]
    rfl

end

omit [Wave.Data] in
theorem input_norm (k : Family Knob) : OBall subpow 1 (input k) 1 :=
  .of_ball (.of_forall fun [_] => match k with
  | none => Ball.zero.mono zero_le_one
  | some s => ball_unit 1 s)

variable {v : Family Venue} {w : Family (@Venue g)} {δ : ℝ} {u u' : Hy Seed}
variable [Later]

namespace Active

variable (h : Active v δ u) (k : Family Knob) (j : Hy ℤ)
include h

theorem start_shell : Shell v.c 1 1 (rowId (ι := EAlg.SymIx) ((v.s j).page u)) :=
  ((h.launch.mono sharp_le).shell h.valid .one j).voice

omit [Later] in
theorem row_norm : OBall poly 1 (v.row k j) 1 :=
  ((h.tag_bd j).ap_one (input_norm k)).mono subpow_le_poly

variable [Wave.API]

theorem song_shell (t : Hy ℝ) :
    Shell v.c (knee N) 1 ((v.s j).sing .wave u t) :=
  (h.sing j _).shell h.valid knee_gap .one _

variable [HardAPI]

theorem echo_norm (t : Hy ℝ) : OBd poly 1 1 (v.echo u j t) 1 := by
  simp only [echo,Shell.play_eq]
  exact crateOp_bd ((h.extra_shell j t).band.reg.op_crude knee_gap.slow 0)

variable [Wave.CenterAPI] [Duhamel] [DuhamelAPI]
    [PacketAPI] [SymbolAPI] [TravelAPI]

theorem pipe (n : ℕ) :
    Ev (Channel (Wave.box v.c N) ((v.s j).G 0) (v.echo u j) (v.pre u k j)
      (v.state u k j n) (v.state u k j (n+1))) := by
  simp only [echo_eq,pre_eq]
  exact h.channel j (input_norm k) n

theorem mild (n : ℕ) : Mild (v.state u k j n) :=
  fun t _ => (slice_iff_hat.mp (h.volume j (input_norm k) n) t).mono subpow_le_poly

theorem song_reg : TReg (v.song δ u k j) := by
  simp only [song,Score.music_apply]
  exact ((h.sing j _).play_packet .one (h.tour j (input_norm k) _).packet.low).reg

end Active

/-- The data relevant for Picard comparison. -/
structure Matched (v : Family Venue) (w : Family (@Venue g)) (δ : ℝ)
    (u u' : Hy Seed) (k : Family Knob) (l : Family atG[g]Knob)
    (j : Hy ℤ) : Prop where
  peers : Peers f g
  left : Active v δ u
  right : atG[g](Active w δ u')
  rows : Ev (EqOn (v.row k j) atG[g](w.row l j) (Wave.box v.c N ∩ atG[g](Wave.box w.c N)))
  start : (rowId (ι := EAlg.SymIx) ((v.s j).page u)) ≋ atG[g](rowId ((w.s j).page u'))
  base (t : Hy ℝ) : (v.s j).gen 0 t ≋ atG[g]((w.s j).gen 0 t)
  gen (t : Hy ℝ) : (v.s j).gen u t ≋ atG[g]((w.s j).gen u' t)
  sings (t : Hy ℝ) : (v.s j).sing .wave u t ≋ atG[g]((w.s j).sing .wave u' t)

namespace Matched

variable [@Later g] [Wave.API] [SymbolAPI] [HardAPI]
    {k : Family Knob} {l : Family atG[g]Knob}
    {j : Hy ℤ} (h : Matched v w δ u u' k l j)
include h

theorem crossed :
    Cross ((v.s j).G 0) (v.echo u j)
      atG[g]((w.s j).G 0) atG[g](w.echo u' j)
      (v.pre u k j) atG[g](w.pre u' l j) := by
  obtain ⟨p,a,b,rows,st,base,gen,_⟩ := h
  refine ⟨?_,?_,?_,a.echo_norm j⟩
  · exact tagged
      ((a.start_shell j).parallel p atG[g](b.start_shell j) st _)
      (.of_forall (v.pre_reads u j)) (.of_forall atG[g](w.pre_reads u' j))
      (a.row_norm k j) atG[g](peer_small p.symm (b.row_norm l j)) rows
  · intro t
    simp only [G_play]
    exact (a.base.gen_shell j t).parallel p atG[g](b.base.gen_shell j t) (base t) _
  · exact fun t => (a.extra_shell j t).parallel p atG[g](b.extra_shell j t)
      ((gen t).sub (base t)) _

variable [Wave.CenterAPI] [Duhamel] [DuhamelAPI] [PacketAPI] [TravelAPI]

theorem comparison (n : ℕ) :
    Faint (v.state u k j n - atG[g](w.state u' l j n)) := by
  induction n with
  | zero =>
    intro t _
    simp only [state,Score.sound_zero,map_zero,sub_self,Pi.zero_apply]
    exact .zero
  | succ n ih =>
    obtain ⟨_,e⟩ := h.left.evolution j
    have b := h.right
    have p := h.peers
    have m (n : ℕ) := atG[g]((b.mild l j n).of_peer p.symm)
    exact step h.crossed e (h.left.pipe k j n) atG[g](b.pipe l j n) (m n) (m _) ih

theorem song_rel {t : Hy ℝ} (ht : Ev (t ∈ propCap)) :
    Dust (line (v.song δ u k j) t - line atG[g](w.song δ u' l j) t) := by
  simp only [song_song]
  have b := h.right
  have p := h.peers
  have a := h.left.song_shell j t
  exact responsive
    (a.parallel_full p atG[g](b.song_shell j t) (h.sings t) 0)
    (a.band.reg.op_crude knee_gap.slow _)
    (h.comparison (depth δ) t ht)
    (atG[g]((b.mild l j (depth δ)).of_peer p.symm) t ht)

theorem song_dist {y : Hy (V 4)} (hy : Ev (y 0 ∈ propCap)) :
    Tiny (dist (v.song δ u k j y) atG[g](w.song δ u' l j y)) := by
  have a := h.left.song_reg k j
  have r := h.right
  have p := h.peers
  have b := atG[g](p.symm.treg (r.song_reg l j))
  have e := ((a.slice (y 0)).fuzz_dist (b.slice (y 0))).mpr (h.song_rel hy)
  simpa using e (sp y)

end Matched

end Venue

/-! ### Knob variation -/

open Wave (Twins)

namespace Nearby

variable [Freq]

theorem via {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} (hf : Moderate f) {x y : Hy E} (h : Twins x y) :
    Twins (f x) (f y) := by
  obtain ⟨C,c,_,w⟩ := jetAt_uniform poly (fun _ => True)
    (fun _ => 1) (fun _ => 1) (fun _ => f) id (fun z _ => hf z 1)
  simp only [id,abs_one,mul_one] at w
  refine Twins.of_diff (hf.val x) ((h.diff.mul_left c).of_bound
    (.of_le (.of_forall (norm_nonneg _)) (w.mono fun t => ?_)))
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (t z trivial).1.differentiableAt (by simp))
    (fun z _ => (fderiv_le_jnorm le_rfl).trans (t z trivial).2)
    trivial trivial

variable {a b : Hy ℝ}

theorem root (h : Twins a b) (p : Ev (0 ≤ a)) (q : Ev (0 ≤ b)) :
    Twins (Real.sqrt a) (Real.sqrt b) := by
  refine Twins.of_real (by fgrow [h.val]) ?_
  have e : Ev ((Real.sqrt a - Real.sqrt b)^2 ≤ |a-b|) := by
    filter_upwards [p,q] with _ p q
    rcases le_total a b with l|l
    · nlinarith [Real.sq_sqrt p, Real.sq_sqrt q, Real.sqrt_nonneg a,
        Real.sqrt_le_sqrt l, neg_le_abs (a-b)]
    · nlinarith [Real.sq_sqrt p, Real.sq_sqrt q, Real.sqrt_nonneg b,
        Real.sqrt_le_sqrt l, le_abs_self (a-b)]
  fgrow [e,h.tiny]

theorem logarithm (h : Twins a b) (p : Ev (1 < a)) (q : Ev (1 < b)) :
    Twins (Real.log a) (Real.log b) := by
  have w {x y : ℝ} (px : 1 < x) (py : 1 < y) : Real.log x - Real.log y ≤ |x-y| := by
    have hx := zero_lt_one.trans px
    have hy := zero_lt_one.trans py
    rw [← Real.log_div hx.ne' hy.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans
    rw [div_sub_one hy.ne', div_le_iff₀ hy]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) py.le)
  refine Twins.of_real ((show Real.log a ≲[poly] a from
    .of_le (p.mono fun h => (Real.log_pos h).le) (p.mono fun h =>
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans h)).trans (sub_le_self _ zero_le_one))).trans h.val)
    (h.tiny.of_bound (.of_abs_le ?_))
  filter_upwards [p,q] with _ p q
  exact abs_sub_le_iff.mpr ⟨w p q,by rw [abs_sub_comm]; exact w q p⟩

omit [Freq] in
theorem noise_eq (x : ℝ) (p : 0 < x) :
    noiseWeight x = (x * Real.sqrt x)⁻¹ := by
  rw [noiseWeight,show (-1.5 : ℝ) = -(1 + 1 / 2) by norm_num,
    Real.rpow_neg p.le,Real.rpow_add p,Real.rpow_one, Real.sqrt_eq_rpow]

theorem noise (h : Twins a b) (p : Ev (1 < a)) (q : Ev (1 < b)) :
    Twins (noiseWeight a / a) (noiseWeight b / b) := by
  have s := p.mono (zero_lt_one.trans ·)
  have t := q.mono (zero_lt_one.trans ·)
  refine ((h.mul (root h (s.mono le_of_lt) (t.mono le_of_lt))).inv (by fgrow [p])).congr
    (s.mono (noise_eq _)) (t.mono (noise_eq _)) |>.div h (by fgrow [p])

theorem both_eq {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (hx : Ev (x = 0)) (hy : Ev (y = 0)) : Twins x y :=
  (Twins.std 0).congr hx hy

end Nearby

/-! ### Pulling perturbations to the compressed chart -/

namespace Nearby

variable [Freq] {c c' : Hy Chart}

open Cyl

variable (h : Chart.Waver c c') {f f' : Hy Tensor} (j : Hy ℤ)

include h in
theorem pull_inner
    (cost : ∀ x : Hy (V 4), Twins (f x) (f' x))
    (cost' : Moderate (Wave.enter c' j f'))
    {y : Hy (V 4)} (hy : Ev (‖y‖ ≤ 1 / 5)) :
    Twins (Wave.enter c j f y) (Wave.enter c' j f' y) := by
  let x : Hy (V 4) := c.phys j y
  let z : Hy (V 4) := c'.coords j x
  have ex : Ev (c.coords j x = y) := h.works.mono fun w => w.coords_phys ..
  have e : Twins y z :=
    (h.coords (j := j) (x := x) (by
      have m := (hy.and ex).mono fun ⟨q,p⟩ => p.symm ▸ q
      fgrow [m])).congr (ex.mono Eq.symm) (.of_forall rfl)
  have ez := e.norm.shift (s := 1 / 4) (by norm_num) hy
  refine Twins.trans ?_ (via cost' e.symm)
  refine ((h.cut e (4/5) (9/10)).smul (cost x)).congr ?_ ?_
  · exact hy.mono fun b => c.pull_cell _ _ _ _ (lt_of_le_of_lt b (by norm_num))
  · filter_upwards [ez,h.works'] with _ b w
    rw [Wave.enter, Chart.pull_cell _ _ _ _ _ (lt_of_le_of_lt b (by norm_num))]
    rw [show c'.phys j z = x from w.phys_coords ..]

omit [Freq] in
theorem wrap_value {n : ℕ} {E : Type} {f : V n → E} (p : TPer f) (x : V n) :
    f x = f (wrap x) := by
  obtain ⟨k,hk⟩ := exists_wrap_grid x
  rw [← hk,p]

omit [Freq] in
theorem pull_zero {c : Chart} (w : c.Works) (j : ℤ) (f : Tensor)
    {y : V 4} (hy : ¬ ‖wrap y‖ ≤ 1 / 5) : Wave.enter c j f y = 0 := by
  rw [Wave.enter,Chart.pull_apply]
  have z : c.cut (4/5) (9/10) (wrap y) = 0 :=
    by_contra fun a => hy (w.norm_le (w.zone_mono (by norm_num) (w.cut_mem Wave.enter_width a)))
  rw [z,zero_smul]

include h in
theorem enter
    (cost : ∀ x : Hy (V 4), Twins (f x) (f' x))
    (cost' : Moderate (Wave.enter c' j f')) :
    Wave.enter c j f ≋ Wave.enter c' j f' := by
  intro y
  by_cases hy : Ev (‖wrap y‖ ≤ 1 / 5)
  · exact ((pull_inner h j cost cost' hy).congr
      (.of_forall (wrap_value (Wave.enter_per _ _ _) _))
      (.of_forall (wrap_value (Wave.enter_per _ _ _) _))).near
  · refine Tiny.of_zero ?_
    filter_upwards [h.works,h.works',ev_not.mpr hy] with _ w w' b
    rw [pull_zero w _ _ b,pull_zero w' _ _ b,dist_self]

end Nearby

/-! ### Launch amplitude -/

namespace Nearby

open Cyl

variable [Freq]

theorem prod {x y u v : Hy (V 3)} (hx : Twins x y) (hu : Twins u v) :
    Twins (x,u) (y,v) := by
  simpa using (hx.map (ContinuousLinearMap.inl ℝ (V 3) (V 3))).add
    (hu.map (ContinuousLinearMap.inr ℝ (V 3) (V 3)))

section
omit [Freq]
variable {c c' : Chart} (w : c.Works)
include w

theorem opening_zero (p : ℝ) (j : ℤ) (F : Launch) {z : PS 3}
    (h : ¬ ‖wrap z.1‖ ≤ 1 / 4) :
    strike c p j F z = 0 := by
  simp only [strike_apply,dilPhase,start_apply]
  have e : spotMask (c.B • wrap z.1) = 0 := by
    by_contra a
    have b : ‖c.B • wrap z.1‖ < 1 / 4 :=
      (spotBand_region (support_spotMask a)).2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos w.bPos] at b
    exact h ((le_mul_of_one_le_left (norm_nonneg _)
      ((by norm_num : (1:ℝ) ≤ 10^6).trans w.bLarge)).trans b.le)
  rw [e,zero_div,zero_div,mul_zero,zero_mul]

theorem opening_slide (w' : c'.Works) (p : ℝ) (j : ℤ) (F : Launch)
    {z : PS 3} (h : ‖(c'.B/c.B) • wrap z.1‖ < 1 / 2) :
    strike c' p j F z =
      Real.sqrt (c'.B/c.B) * start c j F ((c'.B/c.B) • wrap z.1,p⁻¹ • z.2) := by
  simp only [strike_apply,dilPhase,start_apply,wrap_eq h,smul_smul,
    mul_div_cancel₀ _ w.bPos.ne']
  rw [show (2*Real.pi)^3*c'.B/Gas.mass =
    (c'.B/c.B) * ((2*Real.pi)^3*c.B/Gas.mass) by
      rw [← mul_div_assoc, mul_left_comm, div_mul_cancel₀ _ w.bPos.ne'],
    Real.sqrt_mul (div_pos w'.bPos w.bPos).le]
  ring

end

variable {c c' : Hy Chart} {F F' : Hy Launch} {p : Hy ℝ} {j : Hy ℤ}

/-- On the polynomial range in momentum. -/
theorem strike_move (h : Chart.Waver c c') (e : Ev (F = F'))
    (m : Moderate (start c j F)) (t : Twins N p)
    {z : Hy (PS 3)} (hz : ‖z.2‖ ≲[poly] 1) :
    Twins (strike c N j F z) (strike c' p j F' z) := by
  by_cases b : Ev (‖wrap z.1‖ ≤ 1 / 4)
  · have r := h.symm.b.ratio h.symm.lower_b
    have x : Twins (wrap z.1) ((c'.B/c.B) • wrap z.1) := by
      simpa using r.smul (Twins.refl (show ‖wrap z.1‖ ≲[poly] 1 by fgrow [b]))
    have q := via m (prod x ((t.inv Freq.tame.2).smul (Twins.refl hz)))
    have s := root r (.of_forall zero_le_one)
      ((h.works'.and h.works).mono fun u => (div_pos u.1.bPos u.2.bPos).le)
    refine (s.mul q).congr (.of_forall (fun [_] => ?_)) ?_
    · rw [Real.sqrt_one,one_mul,strike_apply]
      exact wrap_value (per_start _ _ _ _) _
    · filter_upwards [x.norm.shift (s := 1/3) (by norm_num) b,h.works,h.works',e]
        with _ a w w' e
      rw [← e]
      exact opening_slide w w' _ _ _ (a.trans_lt (by norm_num))
  · exact both_eq
      ((h.works.and (ev_not.mpr b)).mono fun u => opening_zero u.1 _ _ _ u.2)
      ((h.works'.and (ev_not.mpr b)).mono fun u => opening_zero u.1 _ _ _ u.2)

end Nearby

namespace Venue

variable {g : Freq} [f : Freq] [Wave.Data]

structure Joined (v : Family Venue) (w : Family (@Venue g))
    (δ : ℝ) (u u' : Hy Seed) : Prop where
  left : Active v.dry δ u
  right : atFreq[g] Active w.dry δ u'
  twins : Twins N g.N
  b : Tiny (v.c.B - atG[g]w.c.B)
  m : Tiny (v.c.m - atG[g]w.c.m)
  deq : Ev (v.d = atG[g]w.d)
  ueq : Ev (u = u')

variable {v : Family Venue} {w : Family (@Venue g)} {δ : ℝ} {u u' : Hy Seed}

namespace Joined

variable (h : Joined v w δ u u')
include h

theorem base : Joined v w δ 0 0 :=
  let b := h.right
  { h with left := h.left.base, right := atFreq[g] b.base, ueq := .of_forall rfl }

theorem peers : Peers f g := Peers.of_tiny h.twins.symm.tiny

variable [Later]

theorem mass : Twins v.c.m atG[g]w.c.m :=
  .of_real (h.left.valid.mBound.mono (sharp_le.trans subpow_le_poly)) h.m

theorem waver : Chart.Waver v.c atG[g]w.c := by
  have a : Chart.Valid v.c := h.left.valid
  have r := h.right
  have b : atFreq[g] Chart.Valid w.c := atFreq[g] r.valid
  refine .of_diffs a atG[g]b.works h.b ?_
  exact (((Nearby.logarithm h.twins f.huge.one_lt g.huge.one_lt).mul
    (Nearby.root h.mass (a.mHuge.pos.mono le_of_lt)
      atG[g](b.mHuge.pos.mono le_of_lt))).congr a.duration atG[g]b.duration).tiny

variable (j : Hy ℤ)

variable [@Later g]

theorem in_feed : v.read j u ≋ atG[g](w.read j u') := by
  refine Nearby.enter h.waver j (fun x => ⟨?_,?_⟩) ?_
  · exact ((h.left.small.metric.val x).mono subpow_le_poly).trans (radius_tame δ).1
  · exact .of_zero (h.ueq.mono fun e => by rw [e,dist_self])
  have r := h.right
  have p := h.peers
  have a := atFreq[g] r.fine j
  exact atFreq[g] p.symm.moderate (a.nice.moderate subpow_le_poly a.scale.tame a.tame.1)

omit [@Later g] h in
private theorem remote (a : Active v δ u) {z : Hy (PS 3)} (hz : ¬ ‖z.2‖ ≲[poly] 1) :
    Ev ((v.s j).page u z = 0) := by
  by_contra n
  exact hz ((((a.page j).supp (ev_not.mpr n)).1.mono subpow_le_poly).trans Freq.tame.1)

theorem page (z : Hy (PS 3)) :
    Twins ((v.dry.s j).page u z) atG[g]((w.dry.s j).page u' z) := by
  by_cases hz : ‖z.2‖ ≲[poly] 1
  · have m : Moderate (start v.c j (v.d.launch + u.2)) :=
      fun x => (h.left.launch.jet_start h.left.valid le_rfl j x).mono_budget
        (sharp_le.trans subpow_le_poly)
    have e : Ev (v.d.launch + u.2 = atG[g](w.d.launch + u'.2)) := by
      filter_upwards [h.deq,h.ueq] with _ a b
      rw [a,b]
    exact Nearby.strike_move h.waver e m h.twins hz
  · have r := h.right
    have p := h.peers
    exact Nearby.both_eq (remote j h.left hz) atG[g](remote j r (p.poly_eq ▸ hz))

variable [Wave.HingeAPI]

theorem frame (t : Hy ℝ) :
    (v.dry.s j).gen u t ≋ atG[g]((w.dry.s j).gen u' t) ∧
    v.dry.jets j u t ≋ atG[g](w.dry.jets j u' t) := by
  have r := h.right
  have a : Wave.Ready v.c N v.d 0 := h.left.ready j
  have d := a.bg
  have b : atFreq[g] Wave.Ready w.c N atG[f]v.d 0 :=
    atFreq[g] ⟨r.valid,Freq.high,d,.zero⟩
  obtain ⟨s,z⟩ := Wave.HingeAPI.fuzz a b (h.left.fine j) atG[g](r.fine j)
    h.twins.symm.tiny h.waver.b.symm.tiny h.waver.d.symm.tiny h.mass.symm.tiny
    (h.in_feed j) j t
  refine ⟨s.trans (.of_eq ?_),z.trans (.of_eq ?_)⟩ <;>
    filter_upwards [h.deq] with _ e <;> rw [e] <;> rfl

theorem match_data {k : Family Knob} {l : Family atG[g]Knob}
    (e : Ev (EqOn (v.row k j) atG[g](w.row l j) (Wave.box v.c N ∩ atG[g](Wave.box w.c N)))) :
    Matched v.dry atG[g]w.dry δ u u' k l j where
  peers := h.peers
  left := h.left
  right := h.right
  rows := e
  start z := by
    simp only [rowId_apply]
    exact ((h.page j z).smul (.std 1)).near
  base t := (h.base.frame j t).1
  gen t := (h.frame j t).1
  sings t := Fuzz.clm_pres valueProj.toContinuousLinearMap (h.frame j t).2

end Joined
end Venue

/-! ### Comparing the physical sums -/

namespace Nearby

variable [Freq]

theorem half {c c' : Hy Chart} (w : Chart.Waver c c')
    {r s : Hy ComplexField}
    (m : Moderate s)
    (e : ∀ y : Hy (V 4), Ev (y 0 ∈ propCap) → Twins (r y) (s y))
    (j : Hy ℤ) (x : Hy (V 4)) (n : Ev (solo c j r x ≠ 0)) :
    Twins (solo c j r x) (solo c' j s x) := by
  simp only [solo_apply] at n ⊢
  have l : Ev (lamp c (c.coords j x) ≠ 0) := n.mono fun h l => h (by rw [l,zero_smul])
  have b : Ev (‖c.coords j x‖ ≤ 1 / 5) := by
    filter_upwards [w.works,l] with _ p l
    exact p.norm_le (p.zone_mono (by norm_num)
      (p.cut_mem lamp_width (left_ne_zero_of_mul l)))
  have h := w.coords (j := j) (x := x) (by fgrow [b])
  exact ((w.cut h _ _).mul (w.damp (h.apply 0))).smul
    ((e _ ((w.works.and l).mono fun u => Venue.lamp_cap u.1 u.2)).trans (via m h))

theorem whole {c c' : Hy Chart} (w : Chart.Waver c c')
    {r s : Hy ComplexField}
    (m : Moderate r) (m' : Moderate s)
    (e : ∀ y : Hy (V 4), Ev (y 0 ∈ propCap) → Twins (r y) (s y))
    (j : Hy ℤ) (x : Hy (V 4)) :
    Twins (solo c j r x) (solo c' j s x) := by
  by_cases h : Ev (solo c j r x = 0)
  · by_cases k : Ev (solo c' j s x = 0)
    · exact both_eq h k
    · exact (half w.symm m (fun y p => (e y p).symm) j x (ev_not.mpr k)).symm
  · exact half w m' e j x (ev_not.mpr h)

theorem total {E : Type} [NormedAddCommGroup E] {r s : Hy (ℤ → E)}
    {L : Hy (Finset ℤ)} (b : L.card ≲[poly] 1)
    (h : ∀ j : Hy ℤ, Twins (r j) (s j)) :
    Twins (∑ j ∈ L, r j) (∑ j ∈ L, s j) := by
  refine .of_diff (.trans (GRel.norm_hsum_const (fun j _ => (h j).fst)) (by fgrow [b])) ?_
  simp only [← Finset.sum_sub_distrib]
  exact tiny_norm_hsum b (fun j _ => (h j).diff)

theorem concert {c c' : Hy Chart} (w : Chart.Waver c c')
    {r s : Hy (ℤ → ComplexField)}
    (x : Hy (V 4))
    (a : (c.rowsAt x).card ≲[poly] 1)
    (b : (c'.rowsAt x).card ≲[poly] 1)
    (h : ∀ j : Hy ℤ, Twins (solo c j (r j) x) (solo c' j (s j) x)) :
    Twins (chorus c r x) (chorus c' s x) := by
  let L : Hy (Finset ℤ) := c.rowsAt x ∪ c'.rowsAt x
  have d : L.card ≲[poly] 1 :=
    .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall fun [_] => by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (Finset.card_union_le _ _))) (a.add b)
  exact (total d h).congr
    (w.works.mono fun u => chorus_sum _ u Finset.subset_union_left)
    (w.works'.mono fun u => chorus_sum _ u Finset.subset_union_right)

end Nearby

namespace Venue

variable {g : Freq} [f : Freq] [Later] [Wave.Data] [Wave.API] [Wave.CenterAPI]
    [Wave.HingeAPI] [Duhamel] [DuhamelAPI]
    [PacketAPI] [SymbolAPI] [HardAPI] [TravelAPI]

variable {v : Family Venue} {w : Family (@Venue g)}
    {δ : ℝ} {u u' : Hy Seed} {k : Family Knob} {l : Family atG[g]Knob}

omit [Later] [Wave.API] [Wave.CenterAPI] [Wave.HingeAPI]
    [DuhamelAPI] [PacketAPI] [SymbolAPI] [HardAPI] [TravelAPI] in
theorem output (x : Hy (V 4))
    (n : Twins (noiseWeight N / N) atG[g](noiseWeight N / N))
    (c : Twins (chorus v.c (v.dry.song δ u k) x)
      atG[g](chorus w.c (w.dry.song δ u' l) x)) :
    Twins (v.soloDry δ u k x) atG[g](w.soloDry δ u' l x) := by
  simp only [dry_eq]
  exact n.smul (c.map twiceRe.toContinuousLinearMap)

theorem compare (h : Joined v w δ u u')
    (e : Ev (∀ j i, i ∈ Wave.box v.c N → i ∈ atG[g](Wave.box w.c N) →
      v.row k j i = atG[g](w.row l j i))) :
    v.soloDry δ u k ≋ atG[g](w.soloDry δ u' l) := by
  have p := h.peers
  have : @Later g := p.later inferInstance
  have b := h.right
  intro x
  have c : Twins (chorus v.c (v.dry.song δ u k) x)
      atG[g](chorus w.c (w.dry.song δ u' l) x) := by
    refine Nearby.concert h.waver x ((h.left.valid.rows_sub x).mono subpow_le_poly) ?_ ?_
    · rw [p.poly_eq]
      exact atFreq[g] (b.valid.rows_sub x).mono subpow_le_poly
    intro j
    have m := h.match_data j (k := k) (l := l)
      (e.mono fun a i hi => a _ _ hi.1 hi.2)
    have a := (h.left.song_reg k j).mod
    exact Nearby.whole h.waver a atG[g](p.symm.moderate (b.song_reg l j).mod)
      (fun y hy => ⟨a.val y,m.song_dist hy⟩) j x
  exact (output x (Nearby.noise h.twins f.huge.one_lt g.huge.one_lt) c).near

end Venue

theorem makeSwitch [Wave.Data] [Wave.API] [Wave.CenterAPI] [Wave.HingeAPI]
    [Duhamel] [DuhamelAPI] [PacketAPI] [SymbolAPI] [HardAPI] [TravelAPI]
    [BridgeAPI] [MaskTheory] [ExchangeAPI] [SliceFeeAPI] : SwitchTheory where
  dry := Venue.Valid.dry
  cost := Venue.cost_dry
  couple a b n x m d u e :=
    Venue.compare ⟨a,b,.of_real Freq.tame.1 n,x,m,d,u⟩ e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.makeSwitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
