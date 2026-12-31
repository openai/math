module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandSlowBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.CutAPISlice

/-!
# Mask slices and shears

The two ways of checking the satellite constraint:
position-space support of each slice, or slow variation under
integer shift of the mask harmonic (with a phase).

We give a bridge taking account of wind displacement and deck duplicates
(no special choice of attached representative is required).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Lyre Head E

variable [Request] [Design] [Forecast] [Zoom] [E.Size] {m : Menu}

variable {X : Type} (b : Roll m K) (ℓ : ℝ) (h : Hue m) (s : Set K)
  (f : Mode m K × X → KC) (x : X) (D : Mode m K → KC)

/-- Regularity, digit bounds, and compatibility of a demodulation multiplier
`D` with a set `s` of mask phases in turns. Only active modes matter;
the phase set can be empty if there is no activity in hard digits of this hue. -/
structure Sun : Prop where
  lift : Lifts (fun θ => f (θ, x))
  period : PeriodicZ (fun θ => f (θ, x))
  support : GridSupportZ (fun k => Clock.mode f k x)
  tight {k} : CartInt k → Clock.mode f k x ≠ 0 → b.Tight h ((score k).hard h)
  exists_phase {k} : CartInt k → Clock.mode f k x ≠ 0 → (score k).hard h ≠ 0 → s.Nonempty
  dye {k} : CartInt k → Clock.mode f k x ≠ 0 → (score k).hard h ≠ 0 → ∀ ψ ∈ s,
    D k ≠ 0 ∧ ∀ j, IntK j → Clock.mode f (k + spot h j) x ≠ 0 →
      D (k + spot h j) = D k * KC.wave (-(j * ψ))

def SliceSat : Prop :=
  ∀ k, CartInt k → ∀ θ, slice h f k (θ,x) ≠ 0 → ∀ ψ ∈ s,
    b.Satellite ℓ h ((score k).hard h) (θ (maskClock h) + ψ)

def SlowMask : Prop :=
  ∀ p i k, CartInt k → Slow ℓ fun n =>
    let d := (score k).hard h
    let u := d.knot p i * b.pool p + d.tick p i / b.mesh h
    let r := k + spot h (n * d.knot p i)
    KC.wave (n * u) * (D r * Clock.mode f r x)

theorem hard_score_spot (k : Mode m K) (t : K) :
    (score (k + spot h t)).hard h = (score k).hard h := by
  have e (p : Pin m) (hp : p ≠ .mask) :
      (k + spot h t) (clock h p) = k (clock h p) := by
    have hne : clock h p ≠ maskClock h := by simpa [clock, maskClock]
    rw [Pi.add_apply, spot, Pi.single_eq_of_ne hne, add_zero]
  exact Prod.ext (funext fun p => funext fun i => e (.knot p i) (by nofun))
    (funext fun p => funext fun i => e (.tick p i) (by nofun))

omit [Request] [Design] [Forecast] [Size] in
private theorem cancel_slow {g f : K → KC} {c : KC} (hc : c ≠ 0)
    (h : ∀ n, IntK n → g n = c * f n) :
    Slow ℓ g ↔ Slow ℓ f := by
  constructor
  · intro hg
    refine ((Slow.const c⁻¹).mul hg).congr ?_
    exact fun n hn => by rw [h _ hn.1, inv_mul_cancel_left₀ hc]
  · exact fun hf => ((Slow.const c).mul hf).congr fun _ hn => (h _ hn.1).symm

private def RawSlow : Prop :=
  ∀ p i k, CartInt k → ∀ ψ ∈ s, Slow ℓ fun n =>
    let d := (score k).hard h
    let u := d.knot p i * b.pool p + d.tick p i / b.mesh h
    KC.wave (n * (u - d.knot p i * ψ)) * Clock.mode f (k + spot h (n * d.knot p i)) x

theorem int_score_knot {k : Mode m K} (ik : CartInt k) (p) (i) :
    IntK (((score k).hard h).knot p i) :=
  cartInt_k.mp (cartInt_pi.mp ik (clock h (.knot p i)))

variable {b h s f x D} (sun : Sun b h s f x D)
include sun

private theorem raw_iff :
    SlowMask b ℓ h f x D ↔ RawSlow b ℓ h s f x := by
  refine forall_congr' fun p => forall_congr' fun i => forall_congr' fun k => ?_
  refine forall_congr' fun ik => ?_
  dsimp only
  by_cases d : (score k).hard h = 0
  · rw [d, show (0 : Hard m K).knot p i = 0 from rfl, show (0 : Hard m K).tick p i = 0 from rfl]
    simp only [zero_mul, zero_div, add_zero, mul_zero, sub_zero]
    exact iff_of_true (.const _) (fun _ _ => .const _)
  let a := ((score k).hard h).knot p i
  have ia : IntK a := int_score_knot h ik p i
  by_cases z : ∀ r, IntK r → Clock.mode f (k + spot h r) x = 0
  · refine iff_of_true ((Slow.const 0).congr ?_) (fun _ _ => (Slow.const 0).congr ?_) <;>
      intro n hn <;> dsimp only <;> rw [z _ (hn.1.mul ia)] <;> simp
  push Not at z
  obtain ⟨r, ir, hr⟩ := z
  have i' := ik.add (cartInt_spot h (cartInt_k.mpr ir))
  have d' : (score (k + spot h r)).hard h ≠ 0 := by rwa [hard_score_spot]
  have aux (P : Prop) (Q : K → Prop) (e : ∀ ψ ∈ s, P ↔ Q ψ) : (P ↔ ∀ ψ ∈ s, Q ψ) :=
    let ⟨ψ,hψ⟩ := sun.exists_phase i' hr d'
    ⟨fun hp t ht => (e _ ht).mp hp, fun hq => (e _ hψ).mpr (hq _ hψ)⟩
  apply aux
  intro ψ hψ
  obtain ⟨hd, e⟩ := sun.dye i' hr d' _ hψ
  apply cancel_slow ℓ (mul_ne_zero hd (KC.wave_ne_zero (r * ψ)))
  let u := a * b.pool p + ((score k).hard h).tick p i / b.mesh h
  intro n hn
  by_cases z : Clock.mode f (k + spot h (n*a)) x = 0
  · rw [z]; simp
  specialize e _ ((hn.mul ia).sub ir)
  rw [add_assoc, ← spot_add, add_sub_cancel] at e
  rw [e z, ← mul_assoc, ← mul_assoc _ (KC.wave _) (Clock.mode ..), mul_left_comm (KC.wave (n*u)),
    ← KC.wave_add, mul_assoc (D _) (KC.wave _) (KC.wave _), ← KC.wave_add]
  rw [show n*u + -((n*a-r)*ψ) = r*ψ + n*(u-a*ψ) by ring]

omit sun in
theorem hard_score_trim (h : Hue m) (k : Mode m K) :
    (score (trim h k)).hard h = (score k).hard h := by
  simpa only [trim_sub, sub_add_cancel] using
    (hard_score_spot h (trim h k) (k (maskClock h))).symm

variable [ArcTheory] [GenericTheory] [FourierTheory] [IntegrationTheory] [ElemTheory]

/-- Satellite support in position space, checked by shearing demodulated modes. -/
theorem Sun.sat_iff (pos : 0 < ℓ) : SliceSat b ℓ h s f x ↔ SlowMask b ℓ h f x D := by
  rw [raw_iff ℓ sun]
  have move {k} (ik : CartInt k) (hk : k (maskClock h) = 0) (ψ : K) (p i) :
      let d := (score k).hard h
      let a := d.knot p i
      let v := d.tick p i / b.mesh h
      let u := a * b.pool p + v - a * ψ
      (∀ j, CartInt j → Slow ℓ fun n =>
        KC.wave (n*u) * Clock.mode f (k + spot h j + spot h (n*a)) x) ↔
      ∀ t, synthZ (chain h f k x) t ≠ 0 →
        Price ℓ (KC.wave (a * (t + ψ - b.pool p) - v) - 1) := by
    intro d a v u
    simp only [add_assoc, ← spot_add]
    refine (slow_shift_iff pos ((lifts_chain h sun.lift k).mono (Set.subset_univ _))
      (grid_chain h sun.support ik hk)
      (cartInt_k.mpr (int_score_knot h ik p i)) (u := u)).trans ?_
    refine forall_congr' fun t => ?_
    rw [pairZ_k, show a*t-u = a*(t+ψ-b.pool p)-v by dsimp only [u]; ring]
  constructor
  · intro sat p i k ik ψ hψ
    have mo := (move (cartInt_trim h ik) (trim_mask _ _) ψ p i).mpr (fun t ht => by
      have s : slice h f (trim h k) (spot h t,x) ≠ 0 := by
        rw [slice_synth h sun.lift sun.period sun.support _ (cartInt_trim h ik)
          (trim_mask _ _), spot_mask]
        exact mul_ne_zero (waveZ_ne_zero _ _) ht
      have orb := sat _ (cartInt_trim h ik) _ s ψ hψ
      rw [spot_mask] at orb
      exact orb.2 p i) _ (cartInt_pi.mp ik (maskClock h))
    simp only [hard_score_trim] at mo
    simpa only [trim_sub, sub_add_cancel] using mo
  · intro slow k ik θ ne ψ hψ
    obtain ⟨r, ir, e, act⟩ := slice_ne_mode h sun.lift sun.period ik ne
    have hk : k (maskClock h) = 0 := e ▸ trim_mask h r
    refine ⟨by rw [e, hard_score_trim]; exact sun.tight ir act, fun p i => ?_⟩
    rw [slice_synth h sun.lift sun.period sun.support _ ik hk] at ne
    exact (move ik hk ψ p i).mp (fun j hj => by
      have v := slow p i _ (ik.add (cartInt_spot h hj)) ψ hψ
      simpa only [hard_score_spot] using v) _ (right_ne_zero_of_mul ne)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard
