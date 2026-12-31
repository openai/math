module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# The core solver

Continuation of the straight Duhamel argument: integration by parts
for nonzero charges. `Rig.Kid.flow` and `.gentle` are the
resulting sharp-class mapping properties. We then use the primitive
in physical coordinates, to solve both perturbed linear transport
and the nonlinear eikonal correction by iteration, proving the
`Solver` interface.

Reference: ADS through the ring; here exact results
at zoom resolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc
open Luma
open Set

variable [Request] [Design] [Block]

namespace Rig
open scoped ZoomCalc.ZMove
open Classical

variable {r : Rig} {p : ℝ} {f : Site → K} {z : Base} {k : KV 2}

/-- The waveform on one fiber. -/
def beam (f : Site → K) (z : Base) (ψ : KV 2) : KC := ↑(f (z,ψ))

/-- Its spectrum. -/
def mode (f : Site → K) (z : Base) := fourierCoeffZ (beam f z)

/-- Mean. -/
def wash (f : Site → K) (s : Site) := (mode f s.1 0).re

/-- Fourier symbol of the phase speed (without the i). -/
def speedKey (r : Rig) (k : KV 2) := 2 * K.pi * pairZ k r.P

/-- Reciprocal multiplier. Only standard frequencies matter. We use
a lifted multiplier by clipping near tiny divisors. -/
def tooth (r : Rig) (k : KV 2) : KC :=
  let d := r.speedKey k;
  -KC.I * ↑(d / max (mon (-2*r.N+1)) (d^2))

def burr (r : Rig) (f : Site → K) (z : Base) (k : KV 2) :=
  tooth r k * mode f z k

/-- Oscillatory antiderivative. -/
def grindPhase (r : Rig) (f : Site → K) (s : Site) :=
  (synthZ (burr r f s.1) s.2).re

theorem tooth_zero (r : Rig) : tooth r 0 = 0 := by simp [tooth,speedKey]

theorem tooth_key (r : Rig) (i : CartInt k) (l : Limited k) (e : k ≠ 0) :
    KC.I * ↑(r.speedKey k) * tooth r k = 1 ∧ Price r.N (tooth r k) := by
  have d : Low (-r.N) (r.speedKey k) := by
    unfold speedKey
    zprice [r.nonres k i l e]
  have sq : Low (-2*r.N) (r.speedKey k ^ 2) := by zprice [d]
  have m : High (-2*r.N) (mon (-2*r.N+1)) := by zprice []
  have w := m.abs_lt sq
  rw [abs_of_nonneg (sq_nonneg (r.speedKey k))] at w
  have t := d.ne_zero
  have eq : tooth r k = -KC.I * ↑((r.speedKey k)⁻¹) := by
    simp only [tooth,max_eq_right ((le_abs_self _).trans w.le)]
    rw [pow_two,div_mul_eq_div_div,div_self t,one_div]
  rw [eq]
  constructor
  · rw [mul_mul_mul_comm,mul_neg,KC.I_mul_I,neg_neg,one_mul,
      ← KC.ofK_mul,mul_inv_cancel₀ t,KC.ofK_one]
  · zprice [d]

theorem tooth_lift (r : Rig) : Lifts (tooth r) := by
  have s : Lifts r.speedKey := (LiftsOn.const _).mul (LiftsOn.id.pairZ (.const _))
  exact (LiftsOn.const _).mul
    ((s.div ((LiftsOn.const _).max (s.pow 2))
      (fun _ _ => ((mon_pos _).trans_le (le_max_left ..)).ne')).ofK)

theorem Reg.beams (a : r.Reg f) (h : r.Here z) : Trig (beam f z) :=
  (a.trig h).ofK

theorem Reg.burr_limited (a : r.Reg f) (h : r.Here z) (i : CartInt k)
    (e : burr r f z k ≠ 0) : Limited k :=
  (a.beams h).limited i (fun g => e (by
    change mode f z k = 0 at g
    rw [Rig.burr,g,mul_zero]))

variable [FourierTheory]

theorem Reg.mode_lift (a : r.Reg f) :
    LiftsOn (Function.uncurry (mode f)) r.D := by
  refine liftsOn_fourierCoeffZ (f := fun s => beam f s.1) ?_ LiftsOn.id.snd
  exact (a.lift.comp (by zmove) (fun _ h => h.1)).ofK

theorem Reg.wash_lift (a : r.Reg f) : LiftsOn (wash f) r.D :=
  (a.mode_lift.comp (LiftsOn.id.fst.pair (.const _)) (fun _ h => h)).re

theorem Reg.burr_lift (a : r.Reg f) :
    LiftsOn (Function.uncurry (burr r f)) r.D :=
  (r.tooth_lift.comp LiftsOn.id.snd (mapsTo_univ ..)).mul a.mode_lift

theorem Reg.grind_lift (a : r.Reg f) : LiftsOn (grindPhase r f) r.D := by
  apply LiftsOn.re
  refine liftsOn_synthZ (g := fun s => burr r f s.1) ?_ ?_ LiftsOn.id.snd
  · exact a.burr_lift.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => h.1)
  · exact ⟨0,fun _ h _ i e => (a.burr_limited h i e).price⟩

theorem Good.mode_price (a : r.Good p f) (h : r.Here z) (i : CartInt k) :
    Price p (mode f z k) :=
  ((a.beams h).price_iff p).mp (fun _ => (a.price _ h).ofK) _ i

theorem Good.burr_price (a : r.Good p f) (h : r.Here z) (i : CartInt k) :
    Price (p+r.N) (burr r f z k) := by
  by_cases e : burr r f z k = 0
  · rw [e]; exact .zero
  have n : k ≠ 0 := by rintro rfl; exact e (by rw [burr,tooth_zero,zero_mul])
  rw [add_comm]
  exact (r.tooth_key i (a.burr_limited h i e) n).2.mul (a.mode_price h i)

/-- No oscillatory antiderivative on a phase-constant fiber. -/
theorem constant_beam (r : Rig) {c} (e : ∀ ψ, f (z,ψ) = c) (ψ : KV 2) :
    wash f (z,ψ) = c ∧ grindPhase r f (z,ψ) = 0 := by
  have m {k} (i : CartInt k) : mode f z k = if k = 0 then ↑c else 0 := by
    have b : beam f z = fun _ => ↑c := by funext; simp [beam,e]
    rw [mode,b]
    rw [fourierCoeffZ_const _ i]
    by_cases k = 0 <;> simp [*]
  have b (k) (i : CartInt k) : burr r f z k = 0 := by
    rw [burr,m i]
    split
    · subst k; rw [tooth_zero,zero_mul]
    · exact mul_zero _
  simp [wash,m CartInt.zero,grindPhase,synthZ_congr b,synthZ_zero]

/-! ## Analyticity on locked tests

Given a test, modulation of a mode means multiplication by the
character at the locking angle. A frequency multiplier commutes
with this. Thus the modulated output modes are arcs if the modulated
input modes are. This step does not need a lifted locking angle
along the test.
-/

theorem locked_iff {b : K → KV 2 → KC} (h : ∀ t ∈ delta, Trig (b t)) (c : K → KV 2) :
    (∀ ψ, Arc (fun t => b t (ψ + c t))) ↔
    ∀ k, CartInt k → Arc (fun t => waveZ k (c t) • fourierCoeffZ (b t) k) := by
  have g t ht := (h t ht).translate (c t)
  rw [arc_iff_fourierCoeffZ (fun t ht => (g t ht).lifts)
    (fun t ht => (g t ht).periodic)]
  refine ⟨fun a _ i => (a _ i).congr fun t ht =>
    fourierCoeffZ_translate (h t ht).lifts (h t ht).periodic _ i,
    fun a _ i => (a _ i).congr fun t ht =>
    (fourierCoeffZ_translate (h t ht).lifts (h t ht).periodic _ i).symm⟩

theorem Reg.locked {s} (a : r.Reg f) (t : r.Test s) (i : CartInt k) :
    Arc (fun u => waveZ k (-turn r.wind (s u).1) • mode f (s u) k) :=
  (locked_iff (fun _ hu => a.beams (t.mem hu)) _).mp
    (fun ψ => by simpa [beam,lock,sub_eq_add_neg] using (a.arc t ψ).ofK) _ i

/-- Washing preserves the class and price. -/
theorem Kid.washed (a : r.Kid p f) : r.Kid p (wash f) where
  price _ h := (a.mode_price h .zero).re
  lift := a.wash_lift
  trig _ := by simp only [wash]; exact .const _
  soft _ _ _ := rfl
  arc t _ := by simpa [wash, lock] using (a.locked t .zero).re
  off {s} h o := (r.constant_beam (fun ψ => a.off (z := (s.1,ψ)) h o) s.2).1

variable [IntegrationTheory]

theorem Reg.burr_fast (a : r.Reg f) (h : r.Here z) : Fast (burr r f z) :=
  fast_of_lifts (a.burr_lift.comp ((LiftsOn.const z).pair .id) (fun _ _ => h))
    (fun _ => a.burr_limited h)

/-- The oscillatory primitive gains N and preserves the sharp class. -/
theorem Kid.ground (a : r.Kid p f) : r.Kid (p+r.N) (grindPhase r f) where
  price s h := by
    have b := a.burr_fast h
    refine ((b.trig.price_iff (p+r.N)).mpr ?_ s.2).re
    intro k i
    rw [b.coeff i]
    exact a.burr_price h i
  lift := a.grind_lift
  trig h := (a.burr_fast h).trig.re
  soft h e ψ := by
    have g := r.constant_beam (a.soft h e)
    exact (g ψ).2.trans (g 0).2.symm
  arc {s} t ψ := by
    simp only [grindPhase,lock,sub_eq_add_neg]
    have b u (hu : u ∈ delta) := a.burr_fast (t.mem hu)
    refine ((locked_iff (fun u hu => (b u hu).trig) _).mpr ?_ ψ).re
    intro k i
    refine ((Arc.const (tooth r k)).mul (a.locked t i)).congr fun u hu => ?_
    dsimp only
    rw [(b u hu).coeff i,burr, smul_eq_mul, smul_eq_mul, mul_left_comm]
  off {s} h o := (r.constant_beam (fun ψ => a.off (z := (s.1,ψ)) h o) s.2).2

omit [IntegrationTheory] in
theorem Reg.ground_launch (a : r.Reg f) : r.Launched (grindPhase r f) := by
  intro s h e
  have n := Here.no_ring h (by rw [e]; karith [r.launch_small])
  exact (r.constant_beam (a.soft h n) s.2).2

/-! ## The phase antiderivative identity -/

omit [IntegrationTheory] in
theorem Reg.drop (a : r.Reg f) (h : r.Here z) (i : CartInt k) :
    KC.I * ↑(r.speedKey k) * burr r f z k =
      fourierCoeffZ (fun ψ => beam f z ψ - mode f z 0) k := by
  rw [fourierCoeffZ_sub,fourierCoeffZ_const _ i,burr]
  change _ = mode f z k - _
  split
  · subst k; rw [tooth_zero,zero_mul,mul_zero,sub_self]
  · rw [sub_zero]
    by_cases e : mode f z k = 0
    · rw [e,mul_zero,mul_zero]
    rw [← mul_assoc,(r.tooth_key i ((a.beams h).limited i e) ‹_›).1,one_mul]

theorem Reg.ground_dif (a : r.Reg f) {s : Site} (h : s ∈ r.D) :
    HasDifZ (grindPhase r f) s (0,r.P) (f s - wash f s) := by
  have b := a.burr_fast h
  have e : synthZ (fun k =>
      (KC.I * ↑(2 * K.pi * pairZ k r.P)) • burr r f s.1 k)
      = fun ψ => beam f s.1 ψ - mode f s.1 0 :=
    (synthZ_congr (fun _ i => a.drop h i)).trans
      ((a.beams h).sub (.const _)).synth
  have d := hasDifZ_synthZ b.lifts b.gridSupport s.2 r.P
  rw [e] at d
  have g := d.linear KC.reₗ
  simp only [map_sub] at g
  simp [beam] at g
  apply g.congr_line
  exact Filter.Eventually.of_forall fun t => by simp [grindPhase]

/-! ## One step of integration by parts -/

def gain (r : Rig) := r.N - max costMer r.m

def spill (r : Rig) (f : Site → K) (s : Site) :=
  - difZ (grindPhase r f) s (r.v.1,0)

omit [IntegrationTheory] [FourierTheory] in
theorem gain_pos (h : r.m < r.N) : 0 < r.gain :=
  sub_pos.mpr (max_lt r.rapid h)

variable [ArcTheory] [ElemTheory]

theorem Kid.rest (a : r.Kid p f) : r.Kid (p + r.gain) (spill r f) := by
  let q := max costMer r.m
  have m : r.m ≤ q := le_max_right ..
  have n : costMer ≤ q := le_max_left ..
  have z : -q ≤ 0 := neg_nonpos.mpr (r.cost.trans m)
  have v : Price (-q) r.v.1 :=
    (r.price_a.mono z).pair ((r.az_price.mono z).pair
      ((r.drift.mono (neg_le_neg m)).neg))
  have e : Price (-q + costMer) r.v.1.1 := r.price_a.mono (by karith [n])
  rw [gain,← add_sub_assoc,sub_eq_add_neg]
  exact (a.ground.dif (v.pair .zero) e).neg

theorem Kid.step (a : r.Kid p f) {s} (h : s ∈ r.D) :
    r.pump f s = r.pump (wash f) s + grindPhase r f s + r.pump (spill r f) s := by
  have d : EqOn (r.pump (f - wash f - spill r f)) (grindPhase r f) r.D := by
    refine a.ground.pumped a.ground_launch
      ((a.lift.sub a.washed.lift).sub a.rest.lift) (fun s h => ?_)
    have b := a.ground.atPoint h
    simp only [Pi.sub_apply,spill,sub_neg_eq_add]
    rw [← (a.ground_dif h).difZ, ← b.difZ_dir_add]
    have : ((0,r.P) : Site) + (r.v.1,0) = r.v := by simp [v]
    rw [this]
    exact b.hasDifZ _
  rw [pump_sub,pump_sub] at d
  rw [← d h]; simp only [Pi.sub_apply]; abel

/-! ## Iteration -/

variable [GenericTheory]

theorem Kid.softPump (a : r.Kid p f) (h : r.Soft f) :
    r.Good p (r.pump f) where
  lift := pump_lift a.lift
  trig {z} e := by
    have d : (fun ψ => r.pump f (z,ψ)) = fun _ => r.pump f (z,0) :=
      funext (h.pump e)
    rw [d]
    exact .const _
  arc := a.pump_soft_arc h
  soft e _ := h.pump e
  price _ e := (a.pump_price e).mono (by karith [r.cost])

def Osc (r : Rig) (p : ℝ) (f : Site → K) : Prop :=
  ∀ z, r.Here z → ∀ ψ φ, Price (p+r.N) (f (z,ψ) - f (z,φ))

theorem Kid.approx (slow : r.m < r.N) (n : ℕ) (a : r.Kid p f) :
    ∃ g, r.Good p g ∧ r.Osc p g ∧
      ∀ s ∈ r.D, Price (p + n * r.gain) (r.pump f s - g s) := by
  induction n generalizing p f with
  | zero =>
    refine ⟨_,.zero,fun _ _ _ _ => by rw [sub_self]; exact .zero,
      fun _ h => ?_⟩
    rw [sub_zero]
    exact (a.pump_price h).mono (by push_cast; karith [r.cost])
  | succ n ih =>
    obtain ⟨g,b,c,e⟩ := ih a.rest
    have w : r.Soft (wash f) := fun _ _ _ => rfl
    refine ⟨_, ((a.washed.softPump w).add (a.ground.toGood.mono (by karith [r.Npos]))).add
      (b.mono (by karith [gain_pos slow])), ?_, ?_⟩
    · intro z h ψ φ
      dsimp only
      rw [w.pump h ψ,w.pump h φ,add_sub_add_comm,add_sub_add_left_eq_sub]
      exact ((a.ground.price _ h).sub (a.ground.price _ h)).add
        ((c z h _ _).mono (by karith [gain_pos slow]))
    · intro s h
      rw [a.step h,add_sub_add_left_eq_sub]
      exact (e s h).mono (by push_cast; karith)

theorem Kid.slow (a : r.Kid p f) (h : r.m < r.N) : r.Reg (r.pump f) ∧ r.Osc p (r.pump f) := by
  have app (q : ℝ) : ∃ g, r.Reg g ∧ r.Osc p g ∧
      ∀ s ∈ r.D, Price q (r.pump f s - g s) := by
    obtain ⟨n,d⟩ := exists_nat_gt ((q-p) / r.gain)
    rw [div_lt_iff₀ (gain_pos h)] at d
    obtain ⟨g,b,c,e⟩ := a.approx h n
    exact ⟨g,b.toReg,c,fun s hs => (e s hs).mono (by karith [d])⟩
  constructor
  · refine Reg.limit fun q => ?_
    obtain ⟨g,b,_,e⟩ := app q
    exact ⟨g,b,e⟩
  · intro z hz ψ φ
    obtain ⟨g,_,c,e⟩ := app (p+r.N)
    exact (e _ hz).sub_trans ((c z hz ψ φ).sub_trans (e _ hz).sub_symm)

/-! ## The fast case -/

omit [FourierTheory] [ArcTheory] [ElemTheory] in
theorem trig_integral {μ : MeasureZ K} [μ.Finite] {f : KV 2 → K → K}
    (h : LiftsOn (Function.uncurry f) (univ ×ˢ μ.set))
    (t : ∀ s ∈ μ.set, Trig (fun ψ => f ψ s)) :
    Trig (fun ψ => ∫ᶻ s, f ψ s ∂μ) where
  periodic ψ k i := integralZ_congr fun s hs => (t s hs).periodic ψ k i
  scalar L := (LiftsOn.integralZ_finite h).linear L
  finite L {k} i e := by
    by_contra n
    let g := fun ψ s => waveZ (-k) ψ • L (f ψ s)
    have l : LiftsOn (Function.uncurry g) (unitZ.set ×ˢ μ.set) :=
      (((LiftsOn.const _).pairZ LiftsOn.id.fst).wave).mul
        ((h.linear L).mono (prod_mono (subset_univ _) Subset.rfl))
    apply e
    rw [fourierCoeffZ_apply]
    trans ∫ᶻ ψ, ∫ᶻ s, g ψ s ∂μ ∂unitZ
    · exact integralZ_congr fun ψ _ =>
        map_integralZ _ _ ((LinearMap.mulLeft K (waveZ (-k) ψ)).comp L)
    rw [integralZ_swap_finite l]
    refine Eq.trans ?_ (integralZ_zero μ)
    apply integralZ_congr
    intro s hs
    have d : fourierCoeffZ (fun ψ => L (f ψ s)) k = 0 :=
      not_ne_iff.mp fun e => n ((t s hs).finite L i e)
    rw [fourierCoeffZ_apply] at d
    exact d

theorem Kid.fast (a : r.Kid p f) (h : r.N ≤ r.m) : r.Reg (r.pump f) where
  lift := pump_lift a.lift
  soft := a.pump_fast_soft h
  arc := a.pump_fast_arc h
  trig {z} hz := by
    simp only [pump_formula]
    refine trig_integral ?_ ?_
    · refine a.lift.comp ?_ ?_
      · simp only [follow_eq]; zmove
      · rw [boxZ_set_k]
        exact fun _ e => travel hz e.2
    · rw [boxZ_set_k]
      intro s hs
      simpa only [follow,sub_eq_add_neg] using
        (a.trig (hz.travel hs)).translate (-(s • r.P))

/-- Straight Duhamel preserves the sharp class, gaining memory price. -/
theorem Kid.flow (a : r.Kid p f) : r.Kid (p+r.m) (r.pump f) where
  toReg := (lt_or_ge r.m r.N).elim (fun h => (a.slow h).1) a.fast
  price _ h := a.pump_price h
  off := a.pump_off

/-- Its phase differences gain the full frequency price. -/
theorem Kid.gentle (a : r.Kid p f) : r.Osc p (r.pump f) := by
  rcases lt_or_ge r.m r.N with h|h
  · exact (a.slow h).2
  intro z hz ψ φ
  exact ((a.pump_price (z := (z,ψ)) hz).sub (a.pump_price (z := (z,φ)) hz)).mono
    (by karith [h])

end Rig

namespace Chart
open Filter

variable {C : Chart} {mem : Bool} {A : Plan mem} {p q : ℝ}
variable {f g : Point → K}

/-! ## Uniform closure and Picard -/

def Near (C : Chart) (mem : Bool) (q : ℝ) (f g : Point → K) : Prop :=
  ∀ t ∈ C.D mem, Price q (f t - g t)

def Closed (C : Chart) (mem : Bool) (P : (Point → K) → Prop) : Prop :=
  ∀ f, (∀ q, ∃ g, P g ∧ C.Near mem q f g) → P f

theorem Closed.and {P Q} (a : C.Closed mem P) (b : C.Closed mem Q) :
    C.Closed mem (fun f => P f ∧ Q f) := by
  intro f h
  choose g pq e using h
  exact ⟨a f (fun q => ⟨_,(pq q).1,e q⟩),b f (fun q => ⟨_,(pq q).2,e q⟩)⟩

theorem Near.eq (h : C.Near mem q f g) {t t'} (ht : t ∈ C.D mem)
    (hu : t' ∈ C.D mem) (e : g t = g t') : Price q (f t - f t') :=
  (h t ht).sub_trans (e ▸ (h t' hu).sub_symm)

theorem closedRigid : C.Closed mem (C.Rigid mem) := by
  intro f h _ ht _ m u q
  refine eq_of_price fun p => ?_
  obtain ⟨g,a,b⟩ := h p
  exact b.eq ht (C.D_mirror ht m q) (a _ ht _ m u q)

theorem closedPure : C.Closed false C.Pure := by
  intro f h _ ht _
  refine eq_of_price fun p => ?_
  obtain ⟨g,a,b⟩ := h p
  exact b.eq ht (C.D_free.mpr ht.1) (a _ ht _)

theorem closedQuiet : C.Closed mem (C.Quiet mem q) := by
  intro f h _ ht d
  obtain ⟨g,a,b⟩ := h q
  exact (b _ (D_shift ht d)).sub_trans ((a _ ht d).sub_trans (b _ ht).sub_symm)

section
variable [FourierTheory]

theorem closedRich : C.Closed mem (C.Rich mem p) := by
  intro f h
  apply rich_of (straight mem) (g := C.profile f)
  · constructor
    · refine Rig.Reg.limit fun q => ?_
      obtain ⟨g,a,b⟩ := h q
      exact ⟨_,(a.good _).toReg, fun _ e => b _ ((C.place_here ..).mpr e)⟩
    · obtain ⟨g,a,b⟩ := h p
      intro z e
      have d := (C.place_here ..).mpr e
      simpa [profile] using (b _ d).add (a.price _ d)
  · refine fun _ ht => eq_of_price fun q => ?_
    obtain ⟨g,a,b⟩ := h q
    exact b.eq ht ((C.place_D ..).mpr ((C.state_region ..).mpr ht)) (a.still _ ht)

theorem closedSource : C.Closed mem (C.Source A p) := by
  intro f h
  choose g a b using h
  refine ⟨closedRich _ (fun q => ⟨_,(a q).toRich,b q⟩), ?_⟩
  intro m _ ht o
  exact eq_of_price fun q => (a q).off m _ ht o ▸ b q _ ht

theorem closedBright : C.Closed false (C.Bright q p) := by
  intro f h
  choose g a b using h
  exact ⟨closedRich _ (fun r => ⟨_,(a r).toRich,b r⟩),
    closedRigid _ (fun r => ⟨_,(a r).rigid,b r⟩),
    closedPure _ (fun r => ⟨_,(a r).pure,b r⟩),
    closedQuiet _ (fun r => ⟨_,(a r).quiet,b r⟩)⟩

end

theorem picard {P} (w : C.Closed mem P) (F : (Point → K) → Point → K)
    {d : ℝ} (hd : 0 < d) (zero : P (fun _ => 0))
    (stays : ∀ f, P f → P (F f))
    (bounds : ∀ f, P f → ∀ t ∈ C.D mem, Price p (f t))
    (lip : ∀ q f g, P f → P g → C.Near mem q f g → C.Near mem (q+d) (F f) (F g)) :
    ∃ f, P f ∧ EqOn f (F f) (C.D mem) := by
  let x (n : ℕ) := F^[n] (fun _ => 0)
  have s n : x (n+1) = F (x n) := Function.iterate_succ_apply' ..
  have a n : P (x n) := by
    induction n with
    | zero => exact zero
    | succ n ih => rw [s]; exact stays _ ih
  let b (n : ℕ) := p + n*d
  have unb q : ∃ n, q ≤ b n := by
    obtain ⟨n,e⟩ := exists_nat_gt ((q-p) / d)
    rw [div_lt_iff₀ hd] at e
    exact ⟨n,by unfold b; karith [e]⟩
  have near n i j (hi : n ≤ i) (hj : n ≤ j) : C.Near mem (b n) (x i) (x j) := by
    induction n generalizing i j with
    | zero =>
      simp only [b,Nat.cast_zero,zero_mul,add_zero]
      exact fun _ h => (bounds _ (a i) _ h).sub (bounds _ (a j) _ h)
    | succ n ih =>
      cases i with
      | zero => omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [s,s j,show b (n+1) = b n + d by simp [b,add_mul,add_assoc]]
          exact lip _ _ _ (a i) (a j) (ih _ _ (by omega) (by omega))
  have lim (t) (h : t ∈ C.D mem) : ∃ y, Convs (fun n => x n t) y := by
    refine PriceCauchy.complete fun q => ?_
    obtain ⟨n,hq⟩ := unb q
    exact ⟨n,fun i hi j hj => (near n i j hi hj t h).mono hq⟩
  choose! f conv using lim
  have u q n (h : q ≤ b n) i (hi : n ≤ i) : C.Near mem q f (x i) := by
    intro t ht
    obtain ⟨j,e,hj⟩ := ((conv t ht q).and (eventually_ge_atTop n)).exists
    exact e.sub_symm.sub_trans ((near n j i hj hi t ht).mono h)
  have endP := w f fun q =>
    let ⟨n,h⟩ := unb q
    ⟨_,a n,u q n h n le_rfl⟩
  refine ⟨_,endP,fun t ht => eq_of_price fun q => ?_⟩
  obtain ⟨n,h⟩ := unb q
  refine (u q n h (n+1) n.le_succ t ht).sub_trans ?_
  rw [s]
  exact ((lip q _ _ endP (a n) (u q n h _ le_rfl) t ht).mono (by karith [hd])).sub_symm

/-! ## Physical form of the straight solver -/

/-- Duhamel integral. -/
def J (C : Chart) (A : Plan mem) (f : Point → K) (t : Point) :=
  (C.rig A).pump (C.profile f) (C.state t)

theorem J_sub (C : Chart) (A : Plan mem) (f g) :
    C.J A (fun t => f t - g t) = fun t => C.J A f t - C.J A g t :=
  funext fun _ => congrFun ((C.rig A).pump_sub (C.profile f) (C.profile g)) _

theorem profile_shift (C : Chart) (d f) :
    C.profile (fun t => f (shift t d)) = Rig.shift d (C.profile f) := by
  funext s
  simp [profile,shift,Rig.shift,place,sub_add_eq_add_sub]

theorem J_shift (C : Chart) (A : Plan mem) (d f) :
    C.J A (fun t => f (shift t d)) = fun t => C.J A f (shift t d) := by
  funext t
  rw [J,J,C.state_shift,C.profile_shift,Rig.pump_shift,Rig.shift]

theorem J_launch (C : Chart) (A : Plan mem) (f) (h : mem = false) (t)
    (ht : t ∈ C.D mem) (e : C.x t.2.1 = 0) : C.J A f t = 0 := by
  refine (C.rig A).pump_launch _ _ ((C.state_D ..).mpr ht) ?_
  rw [rig_x, e, mul_zero]
  simp [Rig.launch,rig,h]

theorem Rigid.integrate (a : C.Rigid mem f) (A : Plan mem) :
    C.Rigid mem (C.J A f) := by
  intro t ht t' m u q
  change (C.state t).1.1 = (C.state t').1.1 at m
  have e : (C.rig A).age (C.state t).1 = (C.rig A).age (C.state t').1 := by
    rw [Rig.age,Rig.age,m]
  rw [J,J,Rig.pump_formula,Rig.pump_formula, ← e]
  apply integralZ_congr
  rw [boxZ_set_k]
  intro s hs
  have h := (C.place_here ..).mpr (Rig.travel ((C.state_D A t).mpr ht) hs)
  apply a _ h
  · rw [mer_place,mer_place]; simp [Rig.follow,Rig.back,m]
  · rw [state_place,state_place]; simp [Rig.follow,u]
  · simpa [place,Rig.follow,Rig.back,state]

theorem Pure.integrate (a : C.Pure f) (A : Plan false) : C.Pure (C.J A f) := by
  intro t ht q
  rw [J,J,Rig.pump_formula,Rig.pump_formula]
  apply integralZ_congr
  rw [boxZ_set_k]
  intro s hs
  have h := (C.place_here ..).mpr (Rig.travel ((C.state_D A t).mpr ht) hs)
  exact a _ h _

def stride (C : Chart) (A : Plan mem) := A.σ * C.scale

def start (C : Chart) (A : Plan mem) : Point :=
  (0,C.stride A • C.aim,-A.c)

theorem stride_price (C : Chart) (A : Plan mem) : Price εVal (C.stride A) := by
  rw [stride]; zprice [A.sign,C.scalePrice]

theorem start_direction (C : Chart) (A : Plan mem) :
    C.state (C.start A) = (C.rig A).v := by
  have e : C.stride A * C.m / C.ℓ = A.σ := by
    rw [stride,scale,mul_assoc,div_mul_cancel₀ _ C.mprice.ne_zero,
      mul_div_cancel_right₀ _ C.ringSize.ne_zero]
  simp [state,start,aim,mer,x,y,e,phase,Rig.v,rig]
  simp [stride,mul_smul]

variable [IntegrationTheory]

theorem Source.drift (a : C.Source A p f) (t) (h : t ∈ C.D mem) :
    HasDifZ (C.J A f) t (C.start A) (f t) := by
  refine has_state h (g := (C.rig A).pump (C.profile f)) (fun _ _ => rfl) ?_
  rw [start_direction,a.still _ h]
  exact a.kid.pump_drift ((C.state_D ..).mpr h)

variable [GenericTheory] [ArcTheory] [FourierTheory] [ElemTheory]

theorem Source.integrate (a : C.Source A p f) : C.Source A (p+A.M) (C.J A f) :=
  source_of A a.kid.flow (fun _ _ => rfl)

theorem Source.phase_gain (a : C.Source A p f) : C.Quiet mem (p+N) (C.J A f) := by
  intro t h d
  rw [J,J,state_shift]
  exact a.kid.gentle _ ((C.state_D ..).mpr h) _ _

theorem Source.gradient (a : C.Source A p f) (i) :
    C.Source A (p-εVal-Rig.costMer) (fun t => grad (C.J A f) t i) :=
  a.integrate.dif_of (a.integrate.grad_improved a.phase_gain
    (by karith [A.cost]) (by zprice []) i)

/-! ## Perturbed linear transport -/

def error (C : Chart) (G : Point → Matrix4) (R : Point → K)
    (A : Plan mem) (c : Point → KV 2) (f : Point → K) (t : Point) :=
  difZ (C.J A f) t (C.path G R A c t - C.start A)

variable {G : Point → Matrix4} {R : Point → K} {c : Point → KV 2}

theorem Source.error_eq (a : C.Source A p f) (G R c) {t} (h : t ∈ C.D mem) :
    C.error G R A c f t =
      (C.stride A • (C.V G R t - C.aim)) ⬝ᵥ grad (C.J A f) t -
      (c t - A.c) ⬝ᵥ memo (C.J A f) t := by
  have d : C.path G R A c t - C.start A =
      (0,C.stride A • (C.V G R t - C.aim),-(c t - A.c)) := by
    simp [path,start,stride,smul_sub]; abel
  rw [error,d,dif_split (a.integrate.atPoint h),neg_dotProduct,← sub_eq_add_neg]

abbrev gain := εVal / 2

theorem Source.contract (a : C.Source A p f)
    (m : C.Metric G) (o : C.Optic G R) (d : C.Drift A c) :
    C.Source A (p+gain) (C.error G R A c f) := by
  refine Source.congr ?_ (fun _ h => (a.error_eq G R c h).symm)
  apply Source.sub
  · refine Source.sum fun i _ => ?_
    exact (((Rich.const (C.stride_price A)).mul ((o.deflection m i).restrict mem)).mul_source
      (a.gradient i)).mono (by zprice [])
  · refine Source.sum fun i _ => ?_
    exact ((d.rich i).mul_source (a.integrate.dif_of (a.integrate.cell i))).mono
      (by zprice [])

theorem Source.rigid_error (a : C.Source A p f) (m : C.Metric G) (o : C.Optic G R)
    (d : ∀ i, C.Rigid mem (fun t => c t i)) (h : C.Rigid mem f) :
    C.Rigid mem (C.error G R A c f) := by
  refine Rigid.congr ?_ (fun _ e => (a.error_eq G R c e).symm)
  exact Rigid.sub (Rigid.sum fun i _ => ((Rigid.const _).mul
    ((o.deflection m i).rigid.restrict _)).mul ((h.integrate A).dif _))
    (Rigid.sum fun i _ => ((d i).sub (.const _)).mul ((h.integrate A).dif _))

theorem solve_transport (m : C.Metric G) (o : C.Optic G R) (d : C.Drift A c)
    (a : C.Source A p f) :
    ∃ u, C.Source A (p + A.M) u ∧
      (mem = false → ∀ t ∈ C.D mem, C.x t.2.1 = 0 → u t = 0) ∧
      (∀ t ∈ C.D mem, HasDifZ u t (C.path G R A c t) (f t)) ∧
      (C.Rigid mem f → (∀ i, C.Rigid mem (fun t => c t i)) → C.Rigid mem u) := by
  let need := C.Rigid mem f ∧ ∀ i, C.Rigid mem (fun t => c t i)
  have w : C.Closed mem (fun g => need → C.Rigid mem g) := by
    intro g h n
    exact closedRigid _ fun q =>
      let ⟨u,b,e⟩ := h q
      ⟨u,b n,e⟩
  have pos : 0 < gain := by zprice []
  let E := C.error G R A c
  obtain ⟨g,⟨b,r⟩,e⟩ := picard ((closedSource (p := p) (A := A)).and w)
    (fun g t => f t - E g t) pos ⟨.zero,fun _ => .const _⟩
    (fun _ h => ⟨a.sub ((h.1.contract m o d).mono (by karith [pos])),
      fun n => n.1.sub (h.1.rigid_error m o n.2 (h.2 n))⟩)
    (fun _ h => h.1.price) (by
      intro q u v hu hv s t ht
      have b := (((hu.1.sub hv.1).change s).contract m o d).price t ht
      rw [error,J_sub,(hu.1.integrate.atPoint ht).difZ_sub (hv.1.integrate.atPoint ht)] at b
      rw [sub_sub_sub_cancel_left]
      exact b.sub_symm)
  refine ⟨_,b.integrate,C.J_launch A g,fun t ht => ?_,
    fun i j => (r ⟨i,j⟩).integrate A⟩
  have hol := b.integrate.atPoint ht
  have h : g t + E g t = f t := eq_sub_iff_add_eq.mp (e ht)
  rw [← (b.drift t ht).difZ] at h
  rw [← h]
  unfold E error
  rw [← hol.difZ_dir_add,add_sub_cancel]
  exact hol.hasDifZ _

/-! ## Nonlinear phase

Write R = scale · J f and denote its gradient by g (slope).
Then g ⋅ aim = f, so the null condition for d + g, with d
the flat covector, becomes
  f = fault + g ⋅ (Gd + aim) + (g ⋅ Gg)/2.
Here the drift error Gd + aim has price εVal.

Taking this as a fixed point problem on f, the premium in Bright
records the extra smallness of nonzero charges. We do the contraction
estimate at plain prices; it suffices that each iteration preserves the
premium. It then buys the second derivative of R.
-/

abbrev freePlan := straight false

def correction (C : Chart) (f : Point → K) (t : Point) :=
  C.scale * C.J freePlan f t

def slope (C : Chart) (f : Point → K) (t : Point) : KV 4 :=
  C.scale • grad (C.J freePlan f) t

open scoped Matrix

def step (C : Chart) (G : Point → Matrix4) (f : Point → K) (t : Point) :=
  let g := C.slope f t
  C.fault G t + g ⬝ᵥ C.stream G t + (g ⬝ᵥ (G t *ᵥ g)) / 2

theorem Rich.free (a : C.Rich false p f) : C.Rich false p (C.J freePlan f) := by
  simpa [freePlan,straight] using (a.source freePlan).integrate.toRich

theorem Rich.correction (a : C.Rich false p f) :
    C.Rich false p (C.correction f) :=
  ((Rich.const C.scalePrice.price).mul a.free).mono (by zprice [])

theorem Rich.slope (a : C.Rich false p f) (i) :
    C.Rich false (p-Rig.costMer) (fun t => C.slope f t i) :=
  ((Rich.const C.scalePrice.price).mul
    ((a.source freePlan).gradient i).toRich).mono (by karith)

variable {t : Point}

theorem Rich.slope_sub (a : C.Rich false p f) (b : C.Rich false q g)
    (h : t ∈ C.D false) :
    C.slope (fun t => f t - g t) t = C.slope f t - C.slope g t := by
  simp only [Chart.slope,J_sub,← smul_sub]
  congr 1
  exact funext fun _ => (a.free.atPoint h).difZ_sub (b.free.atPoint h) _

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] [FourierTheory] in
theorem slope_shift (C : Chart) (f t d) :
    C.slope (fun t => f (shift t d)) t = C.slope f (shift t d) := by
  unfold slope
  rw [J_shift]
  congr 1
  exact funext fun _ => dif_shift ..

theorem Bright.slope (a : C.Bright q p f) (i) :
    C.Bright q (p-Rig.costMer) (fun t => C.slope f t i) where
  toRich := a.toRich.slope i
  rigid := (Rigid.const _).mul ((a.rigid.integrate freePlan).dif _)
  pure := (Pure.const _).mul ((a.pure.integrate freePlan).dif _)
  quiet t h d := by
    have b := a.shift d
    have e := (((b.sub a.toRich).change (fun _ h => a.quiet _ h d)).slope i).price t h
    rw [b.slope_sub a.toRich h,slope_shift] at e
    exact e.mono (by karith)

abbrev Iterate (C : Chart) := C.Bright premium mainSize

theorem step_preserves (m : C.Metric G) (f) (a : C.Iterate f) :
    C.Iterate (C.step G f) :=
  (m.error.add ((Bright.dot a.slope m.current).mono (by zprice []))).add
    ((Bright.dot a.slope (Bright.mulVec m.field a.slope)).half.mono (by zprice []))

theorem step_contracts (m : C.Metric G) (q f g) (a : C.Iterate f) (b : C.Iterate g)
    (e : C.Near false q f g) :
    C.Near false (q+gain) (C.step G f) (C.step G g) := by
  have d : C.Bright 0 q (fun t => f t - g t) :=
    Bright.base ((a.toRich.sub b.toRich).change e)
      (a.rigid.sub b.rigid) (a.pure.sub b.pure)
  have stream0 i := (m.current i).basic
  have field i j := (m.field i j).basic
  suffices C.Bright 0 (q+gain) (fun t => C.step G f t - C.step G g t) from this.price
  refine (((Bright.dot d.slope stream0).mono (by zprice [])).add
    (((Bright.dot d.slope (Bright.mulVec field a.basic.slope)).mono (by zprice [])).add
      ((Bright.dot b.basic.slope (Bright.mulVec field d.slope)).mono (by zprice []))).half).congr ?_
  intro t ht
  dsimp only
  rw [a.slope_sub b.toRich ht]
  simp only [step,sub_dotProduct,Matrix.mulVec_sub,dotProduct_sub]
  ring

theorem Rich.grad_correct (a : C.Rich false p f) (h : t ∈ C.D false) :
    Chart.grad (C.correction f) t = C.slope f t := by
  funext i
  have d := ((HasDifZ.const C.scale).mul ((a.free.atPoint h).hasDifZ (part i))).difZ
  rw [zero_mul,zero_add] at d
  exact d

theorem Rich.slope_aim (a : C.Rich false p f) (h : t ∈ C.D false) :
    C.slope f t ⬝ᵥ C.aim = f t := by
  rw [Chart.slope, dotProduct_comm,dotProduct_smul,← smul_dotProduct,
      ← dif_space (a.free.atPoint h)]
  simpa [start,stride,freePlan,straight] using ((a.source freePlan).drift t h).difZ

theorem null_of_step (m : C.Metric G) (a : C.Iterate f)
    (h : t ∈ C.D false) (e : f t = C.step G f t) :
    C.covector (C.correction f) t ⬝ᵥ (G t *ᵥ C.covector (C.correction f) t) = 0 := by
  have b (x y : KV 4) : x ⬝ᵥ (G t *ᵥ y) = y ⬝ᵥ (G t *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec,dotProduct_comm,← Matrix.vecMul_transpose,m.symm _ h]
  rw [covector,a.grad_correct h,add_dotProduct,Matrix.mulVec_add,
      dotProduct_add,dotProduct_add,b _ (C.slope f t)]
  simp only [step,stream,dotProduct_add,fault,a.slope_aim h] at e
  linear_combination -2*e

theorem solve_optic (m : C.Metric G) : ∃ R, C.Optic G R := by
  have pos : 0 < gain := by zprice []
  obtain ⟨f,a,e⟩ := picard closedBright (C.step G) pos .zero (step_preserves m)
    (fun _ a => a.price) (step_contracts m)
  have g i : C.Bright premium (mainSize - Rig.costMer)
      (fun t => grad (C.correction f) t i) :=
    (a.slope i).congr fun _ h => congrFun (a.grad_correct h).symm i
  exact ⟨C.correction f,{
    rich := a.correction.mono (by zprice [])
    rigid := (Rigid.const _).mul (a.rigid.integrate _)
    pure := (Pure.const _).mul (a.pure.integrate _)
    launch := fun t h z => by rw [correction,C.J_launch _ _ rfl t h z,mul_zero]
    null := fun _ h => null_of_step m a h (e h)
    first := fun i => (g i).toRich.mono (by zprice [])
    second := fun i j => (g i).grad_improved (g i).quiet (by zprice []) (by zprice []) j
  }⟩

end Chart

theorem solver [IntegrationTheory] [GenericTheory] [ArcTheory] [FourierTheory] [ElemTheory] :
    Solver where
  optic := Chart.solve_optic
  transport := Chart.solve_transport

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Duhamel.solver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel
