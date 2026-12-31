module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.VM
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Leading degree optical algebra

Some tools for tracking active degrees in optical averaging
(ADS bchirp, breact). We derive equations when a degree has
special support for its splittings. We also use locality in
phase space, for optical primitives that are Fourier multipliers
in a clock.

# The optical single

As in the vacuum calculation, we track a leading response in the
optical averaging problem (ADS bchirp, breact). We can do so without
assumptions about resonance in the clock frequencies: the *proper*
sub-degrees that contribute are monochrome and cannot settle. We
prove this using the accent of a wallet and the form of the averaging
equations and their solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

section

open ZoomCalc Avg Filter Set

variable [Zoom]

/-- Ingredients of one step. -/
structure Ray (σ i : Type) where
  d : Device i
  H : Series σ (OP i)
  Q : OH

namespace Ray

variable {σ i : Type} {U : Port}

def Open (U : Port) := ∀ z ∈ U, ∀ᶠ y in nhdsZ z, y ∈ U

theorem Open.wide {w} (h : Wide w U) : Open U :=
  fun z hz => mem_nhdsZ.mpr ⟨w, h z hz⟩

section

variable {f f' g g' : OP i}

theorem br_congr (hU : Open U)
    (hf : EqOn f f' (over U)) (hg : EqOn g g' (over U)) :
    EqOn (br f g) (br f' g') (over U) :=
  fun _ hz => OpticK.brC_congr ((hU _ hz).mono fun _ hy => hf hy)
    ((hU _ hz).mono fun _ hy => hg hy)

theorem br_left (hU : Open U) (hf : EqOn f 0 (over U)) :
    EqOn (br f g) 0 (over U) :=
  fun _ hz => ((br_congr hU hf (fun _ _ => rfl)) hz).trans (OpticK.brC_const_left ..)

theorem br_right (hU : Open U) (hg : EqOn g 0 (over U)) :
    EqOn (br f g) 0 (over U) :=
  fun _ hz => ((br_congr hU (fun _ _ => rfl) hg) hz).trans (OpticK.brC_const_right ..)

theorem trace_congr (hU : Open U) {F G : OH}
    (e : EqOn F G U) {M} : EqOn (trace M F) (trace M G) U := by
  intro z hz
  dsimp only [trace]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg _ (congrFun (OpticK.dp_congr ?_) _))
  exact (hU _ hz).mono fun _ hy => congrFun
    (OpticK.dp_congr ((hU _ hy).mono fun _ hx => e hx)) _

theorem trace_zero (M) : trace M 0 = 0 := by
  funext z
  change trace _ (fun _ => 0) _ = 0
  simp [trace, OpticK.dp_const]

theorem trace_nil (hU : Open U) {F} (hf : EqOn F 0 U) {M} :
    EqOn (trace M F) 0 U :=
  (trace_zero M) ▸ trace_congr hU hf

variable [Finite i]

theorem mean_congr (e : EqOn f g (over U)) : EqOn (Clock.mean f) (Clock.mean g) U :=
  fun _ hz => Clock.mean_congr fun _ => e hz

theorem mean_zero (e : EqOn f 0 (over U)) : EqOn (Clock.mean f) 0 U :=
  fun _ hz => (mean_congr e hz).trans (congrFun Clock.mean_zero _)

theorem osc_zero (e : EqOn f 0 (over U)) : EqOn (Clock.osc f) 0 (over U) :=
  fun _ hz => sub_eq_zero.mpr ((e hz).trans (mean_zero e hz).symm)

theorem osc_eq (e : EqOn (Clock.mean f) 0 U) : EqOn (Clock.osc f) f (over U) :=
  fun _ hz => sub_eq_self.mpr (e hz)

/-- The primitive is a multiplier in the clock. -/
def Paint (d : Device i) := ∃ R, d.J = Lucid.Scope.paint R

theorem Paint.congr {d : Device i} (hj : Paint d)
    (e : EqOn f g (over U)) : EqOn (d.J f) (d.J g) (over U) := by
  obtain ⟨R, h⟩ := hj
  rw [h]
  rintro ⟨t, z⟩ hz
  rw [Lucid.Scope.paint_apply, Lucid.Scope.paint_apply]
  have ee : ∀ k, Clock.mode f k z = Clock.mode g k z := by
    intro k
    rw [Clock.mode_apply, Clock.mode_apply]
    exact congrArg (fourierCoeffZ · k) (funext fun _ => e hz)
  simp only [ee]

theorem Paint.nil {d : Device i} (hj : Paint d)
    (e : EqOn f 0 (over U)) : EqOn (d.J f) 0 (over U) := by
  have h := hj.congr e
  obtain ⟨R, he⟩ := hj
  have : d.J 0 = 0 := by rw [he, Lucid.Scope.paint_zero]
  rwa [this] at h

end

variable [Finite σ] [Finite i] (r : Ray σ i)

/-! ## Fields from the step -/

def G (b : Option ℕ) :=
  match b with
  | some k => r.d.trial r.H k
  | none => r.d.gen r.H

def A (n) := Clock.mean (r.H n)
def F (n) := Clock.osc (r.H n)
def diff (b ℓ n) := Avg.diff (r.G b) ℓ n
def flux (b ℓ n) := Avg.flux r.H (r.G b) ℓ n
def fault (b ℓ n) := r.d.fault r.H (r.G b) ℓ n
def gain (n) := Avg.gain r.H (r.G none) n
def turn (n) := r.d.turn r.H n

def charge (b ℓ n) := brS (oscS r.H) (Avg.diff (r.G b) ℓ) n
def noise (b ℓ n) := (if ℓ = 0 then r.F n else 0) + Clock.osc (r.charge b ℓ n)

theorem G_zero : r.G (some 0) = 0 := Device.trial_zero ..

theorem G_succ (k ℓ n) :
    r.G (some (k+1)) ℓ n =
      r.G (some k) ℓ n - r.d.J (r.fault (some k) ℓ n) := by
  simp only [G, Device.trial_succ]
  rfl

theorem diff_zero (b n) : r.diff b 0 n = r.G b 0 n := rfl
theorem diff_succ (b ℓ n) : r.diff b (ℓ+1) n = r.G b (ℓ+1) n - r.G b ℓ n := rfl

theorem charge_eq (b ℓ n) : r.charge b ℓ n =
    ∑ e ∈ n.split, br (r.F e.1) (r.diff b ℓ e.2) := rfl

theorem flux_eq (b ℓ n) :
    r.flux b ℓ n = ((ℓ : KC)+1)⁻¹ • Clock.mean (r.charge b ℓ n) := rfl

theorem gain_eq (n) : r.gain n = ∑ ℓ ∈ Finset.range n.size, r.flux none ℓ n := rfl

theorem fault_eq (b ℓ n) : r.fault b ℓ n =
    (∑ e ∈ n.split, br (inert (r.A e.1)) (r.G b ℓ e.2)) +
    (∑ j ∈ Finset.range ℓ, ∑ e ∈ n.split, br (inert (r.flux b j e.1))
      (r.G b (ℓ-1-j) e.2)) + inert r.d.χ * r.noise b ℓ n := by
  unfold fault Device.fault noise
  rw [Series.add_apply, Series.add_apply, Series.sum_apply]
  split <;> rfl

theorem turn_eq (n) : r.turn n =
    r.A n + r.gain n -
    ∑ e ∈ n.split, trace r.d.M (r.gain e.1) * (r.A e.2 + r.gain e.2) := by
  rw [turn, Device.turn_eq, Device.result, sub_mul, one_mul]
  rfl

theorem turn_plain (n) (hm : r.d.M = 0) :
    r.turn n = r.A n + r.gain n := by
  have : ∀ f, trace r.d.M f = 0 := fun f => by funext z; simp [trace, hm]
  simp [r.turn_eq, this]
variable {r} {a b : Option ℕ} {m n : MI σ} {ℓ : ℕ}

theorem diff_nil (h : ∀ j, ℓ ≤ j + 1 → j ≤ ℓ → EqOn (r.G b j n) 0 (over U)) :
    EqOn (r.diff b ℓ n) 0 (over U) := by
  cases ℓ with
  | zero => exact h 0 (by decide) le_rfl
  | succ j =>
    exact fun _ hz => sub_eq_zero.mpr
      ((h (j+1) (by omega) le_rfl hz).trans (h j le_rfl (Nat.le_succ j) hz).symm)

theorem flux_nil (h : EqOn (Clock.mean (r.charge b ℓ n)) 0 U) :
    EqOn (r.flux b ℓ n) 0 U := by
  intro z hz
  rw [flux_eq, Pi.smul_apply, h hz, Pi.zero_apply, smul_zero]

theorem gain_nil (h : ∀ j, EqOn (r.flux none j n) 0 U) : EqOn (r.gain n) 0 U := by
  intro z hz
  rw [gain_eq, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => h j hz

variable (r)

/-- Session facts needed for leading degree algebra. -/
structure Ready (U : Port) (m : MI σ) : Prop where
  domain : Open U
  paint : Paint r.d
  lead : EqOn (r.H 0) (inert r.Q) (over U)
  zero (b : Option ℕ) (ℓ : ℕ) : EqOn (r.G b ℓ 0) 0 (over U)
  head (b : Option ℕ) (ℓ : ℕ) : EqOn (r.flux b ℓ 0) 0 U
  limit (ℓ : ℕ) {n : MI σ} (hn : n ≤ m) {x} : x ∈ over U →
    Convs (fun k => r.G (some k) ℓ n x) (r.G none ℓ n x)
  solve (ℓ : ℕ) {n : MI σ} : n ≤ m → EqOn (r.fault none ℓ n) 0 (over U)
  holG (b : Option ℕ) (ℓ : ℕ) {n : MI σ} : n ≤ m → ∀ t {z}, z ∈ U → HolAt (freeze (r.G b ℓ n) t) z
  holH {n : MI σ} : n ≤ m → ∀ t {z}, z ∈ U → HolAt (freeze (r.H n) t) z

theorem valid {D w ε Ω B} (h : r.d.Session D Ω w ε B r.Q r.H) (b) :
    r.d.Valid D Ω w B r.H (r.G b) := by
  cases b
  · exact h.gen
  · exact h.trial _

theorem ready [ArcTheory] {D w ε Ω B} (h : r.d.Session D Ω w ε B r.Q r.H) (hm : m ∈ D)
    (paint : Paint r.d) (hu : Open U) (hs : U ⊆ Ω) :
    r.Ready U m where
  domain := hu
  paint := paint
  lead := h.lead.mono (preimage_mono hs)
  zero b ℓ := ((r.valid h b).tailG ℓ 0 h.down.zero (by simp)).mono (preimage_mono hs)
  head b ℓ := ((r.valid h b).tail_flux ℓ 0 h.down.zero (by simp)).mono hs
  limit ℓ _ hn _ hx := h.limit ℓ _ (h.down.mem hm hn) _ (hs hx)
  solve ℓ _ hn := (h.fault ℓ _ (h.down.mem hm hn)).mono (preimage_mono hs)
  holG b ℓ _ hn t z hz := HolAt.comp (g := r.G b ℓ _) (f := fun x => (t, x))
    ⟨_, ((r.valid h b).wellG ℓ _ (h.down.mem hm hn)).hol (t, z) (hs hz)⟩ (.pair (.const t) .id)
  holH hn t z hz := HolAt.comp (g := r.H _) (f := fun x => (t, x))
    ⟨_, (h.well _ (h.down.mem hm hn)).hol (t, z) (hs hz)⟩ (.pair (.const t) .id)

variable {r}

namespace Ready

variable (h : r.Ready U m)
include h

theorem mean : EqOn (r.A 0) r.Q U := by
  have he := mean_congr h.lead
  rwa [Clock.mean_inert] at he

theorem osc : EqOn (r.F 0) 0 (over U) :=
  fun _ hz => sub_eq_zero.mpr ((h.lead hz).trans (h.mean hz).symm)

theorem cost : EqOn (r.gain 0) 0 U := gain_nil (h.head _)

theorem zero_iter (hn : n ≤ m)
    (hf : ∀ k, EqOn (r.G (some k) ℓ n) 0 (over U) →
      EqOn (r.fault (some k) ℓ n) 0 (over U)) :
    ∀ b, EqOn (r.G b ℓ n) 0 (over U) := by
  have he (k) : EqOn (r.G (some k) ℓ n) 0 (over U) := by
    induction k with
    | zero => rw [r.G_zero]; exact fun _ _ => rfl
    | succ k ih =>
      rw [r.G_succ]
      exact fun _ hz => sub_eq_zero.mpr ((ih hz).trans ((h.paint.nil (hf _ ih)) hz).symm)
  rintro (_|k)
  · exact fun x hx => (h.limit ℓ hn hx).uniq fun p =>
      Eventually.of_forall fun k => by dsimp only; rw [he k hx, sub_self]; exact Price.zero
  · exact he k

end Ready

/-! ## Isolating a degree -/

variable (r)

/-- Degree with no mean and no flux. -/
structure Dry (U : Port) (n : MI σ) : Prop where
  mean : EqOn (r.A n) 0 U
  flux (b : Option ℕ) (ℓ : ℕ) : EqOn (r.flux b ℓ n) 0 U

/-- Degree with no activity. -/
structure Dormant (U : Port) (n : MI σ) : Prop extends r.Dry U n where
  input : EqOn (r.H n) 0 (over U)
  gen (b : Option ℕ) (ℓ : ℕ) : EqOn (r.G b ℓ n) 0 (over U)
  turn : EqOn (r.turn n) 0 U

/-- Degree free of interactions with positive-degree means. -/
def Isolated (U : Port) (n : MI σ) :=
  ∀ ⦃p q⦄, p ≠ 0 → q ≠ 0 → p + q = n → r.Dry U p ∨ r.Dormant U q

/-- Degree through which no split contributes. -/
def Atom (U : Port) (n : MI σ) :=
  ∀ ⦃p q⦄, p ≠ 0 → q ≠ 0 → p + q = n → r.Dormant U p ∨ r.Dormant U q

variable {r}

theorem Dry.gain (h : r.Dry U n) : EqOn (r.gain n) 0 U := gain_nil (h.flux _)

theorem Dry.osc (h : r.Dry U n) : EqOn (r.F n) (r.H n) (over U) := osc_eq h.mean

theorem Dormant.osc (h : r.Dormant U n) : EqOn (r.F n) 0 (over U) := osc_zero h.input

theorem Dormant.diff (h : r.Dormant U n) (b ℓ) : EqOn (r.diff b ℓ n) 0 (over U) :=
  diff_nil fun _ _ _ => h.gen ..

namespace Isolated

variable (h : r.Isolated U n) (hr : r.Ready U m)
include h hr

private theorem br_mean {a : MI σ → OH}
    (ha : ∀ p, r.Dry U p → EqOn (a p) 0 U) (b ℓ) :
    EqOn (∑ e ∈ n.split, br (inert (a e.1)) (r.G b ℓ e.2))
      (br (inert (a 0)) (r.G b ℓ n)) (over U) := by
  intro z hz
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (0, n) (MI.mem_split.mpr (zero_add n))]
  rintro ⟨p, q⟩ hpq hne
  have e : p+q=n := MI.mem_split.mp hpq
  have hp : p ≠ 0 := fun hp => hne (by rw [← e, hp, zero_add])
  dsimp only
  by_cases hq : q = 0
  · subst q
    exact br_right hr.domain (hr.zero ..) hz
  rcases h hp hq e with hh|hh
  · exact br_left hr.domain (fun _ hx => ha p hh hx) hz
  · exact br_right hr.domain (hh.gen ..) hz

theorem fault (b ℓ) : EqOn (r.fault b ℓ n)
    (br (inert r.Q) (r.G b ℓ n) + inert r.d.χ * r.noise b ℓ n) (over U) := by
  intro z hz
  rw [fault_eq]
  simp only [Pi.add_apply]
  rw [Finset.sum_apply (s := Finset.range ℓ), Finset.sum_eq_zero (s := Finset.range ℓ), add_zero]
  · rw [h.br_mean hr (fun _ hh => hh.mean) _ _ hz]
    congr 1
    exact br_congr hr.domain (fun _ hx => hr.mean hx) (fun _ _ => rfl) hz
  · intro j _
    rw [h.br_mean hr (fun _ hh => hh.flux b j) _ _ hz]
    exact br_left hr.domain (fun _ hx => hr.head _ _ hx) hz

theorem equation (hn : n ≤ m) (ℓ) {t z} (hz : z ∈ U) :
    br (inert r.Q) (r.G none ℓ n) (t, z) =
      -r.d.χ z * r.noise none ℓ n (t, z) := by
  rw [neg_mul, eq_neg_iff_add_eq_zero]
  exact ((h.fault hr none ℓ) hz).symm.trans (hr.solve ℓ hn hz)

theorem nil (hn : n ≤ m)
    (he : ∀ k, EqOn (r.noise (some k) ℓ n) 0 (over U)) :
    ∀ b, EqOn (r.G b ℓ n) 0 (over U) := by
  refine hr.zero_iter hn fun k hg z hz => ?_
  rw [h.fault hr _ _ hz]
  rw [Pi.add_apply, Pi.mul_apply, he _ hz, Pi.zero_apply, mul_zero, add_zero]
  exact br_right hr.domain hg hz

theorem turn :
    EqOn (r.turn n) (r.A n + r.gain n - trace r.d.M (r.gain n) * r.Q) U := by
  intro z hz
  rw [turn_eq, Pi.sub_apply, Finset.sum_apply,
    Finset.sum_eq_single_of_mem (n, 0) (MI.mem_split.mpr (add_zero n))]
  · dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    rw [hr.mean hz, hr.cost hz, Pi.zero_apply, add_zero]
  rintro ⟨p, q⟩ hpq hne
  have e : p+q=n := MI.mem_split.mp hpq
  have hq : q ≠ 0 := fun hq => hne (by rw [← e, hq, add_zero])
  dsimp only [Pi.mul_apply, Pi.add_apply]
  by_cases hp : p = 0
  · exact mul_eq_zero_of_left (trace_nil hr.domain (hp ▸ hr.cost) hz) _
  rcases h hp hq e with hh|hh
  · exact mul_eq_zero_of_left (trace_nil hr.domain hh.gain hz) _
  · exact mul_eq_zero_of_right _ (by rw [hh.mean hz, hh.gain hz, Pi.zero_apply, add_zero])

theorem turn_mean (he : EqOn (r.gain n) 0 U) :
    EqOn (r.turn n) (r.A n) U := by
  intro z hz
  rw [h.turn hr hz, Pi.sub_apply, Pi.mul_apply, Pi.add_apply,
    trace_nil hr.domain he hz, he hz, Pi.zero_apply, add_zero, zero_mul, sub_zero]

theorem turn_nil (hd : r.Dry U n) : EqOn (r.turn n) 0 U :=
  (h.turn_mean hr hd.gain).trans hd.mean

end Isolated

theorem Ready.charged (h : r.Ready U m)
    {p q} {z} (hz : z ∈ over U) (hc : br (r.F p) (r.diff b ℓ q) z ≠ 0) :
    p ≠ 0 ∧ q ≠ 0 ∧ ¬ r.Dormant U p ∧ ¬ r.Dormant U q :=
  ⟨fun hp => hc (br_left h.domain (hp ▸ h.osc) hz),
    fun hq => hc (br_right h.domain (diff_nil fun _ _ _ => hq ▸ h.zero ..) hz),
    fun hp => hc (br_left h.domain hp.osc hz),
    fun hq => hc (br_right h.domain (hq.diff ..) hz)⟩

namespace Atom

variable (h : r.Atom U n) (hr : r.Ready U m)
include h

theorem isolated : r.Isolated U n :=
  fun _ _ hp hq e => (h hp hq e).imp_left Dormant.toDry

include hr

theorem charge (b ℓ) : EqOn (r.charge b ℓ n) 0 (over U) := by
  intro z hz
  rw [charge_eq, Finset.sum_apply]
  refine Finset.sum_eq_zero fun e he => ?_
  by_contra hc
  obtain ⟨hp, hq, hl, hu⟩ := hr.charged hz hc
  exact (h hp hq (MI.mem_split.mp he)).elim hl hu

theorem noise (b ℓ) :
    EqOn (r.noise b ℓ n) (if ℓ = 0 then r.F n else 0) (over U) := by
  intro z hz
  rw [Ray.noise, Pi.add_apply, osc_zero (h.charge hr b ℓ) hz, Pi.zero_apply, add_zero]

theorem flux (b ℓ) : EqOn (r.flux b ℓ n) 0 U :=
  flux_nil (mean_zero (h.charge hr b ℓ))

theorem gain : EqOn (r.gain n) 0 U := gain_nil (h.flux hr _)

theorem turn : EqOn (r.turn n) (r.A n) U :=
  h.isolated.turn_mean hr (h.gain hr)

theorem equation (hn : n ≤ m) {t z} (hz : z ∈ U) :
    br (inert r.Q) (r.G none 0 n) (t, z) =
      -r.d.χ z * r.F n (t, z) := by
  rw [h.isolated.equation hr hn _ hz, h.noise hr none 0 (show (t, z) ∈ over U from hz), ite_eq_left rfl]

theorem tail (hn : n ≤ m) (hℓ : ℓ ≠ 0) (b) : EqOn (r.G b ℓ n) 0 (over U) :=
  h.isolated.nil hr hn (fun k => by simpa [hℓ] using h.noise hr (some k) ℓ) b

theorem dormant (hn : n ≤ m) (hi : EqOn (r.H n) 0 (over U)) :
    r.Dormant U n where
  input := hi
  mean := mean_zero hi
  flux := h.flux hr
  turn := (h.turn hr).trans (mean_zero hi)
  gen b ℓ := h.isolated.nil hr hn (fun k => (h.noise hr (some k) ℓ).trans (by
    split
    · exact osc_zero hi
    · exact fun _ _ => rfl)) b

end Atom

/-- Dormancy off an additive collection of degrees. -/
theorem Ready.dormant (hr : r.Ready U m) {legal : MI σ → Prop}
    (ha : ∀ p q, legal p → legal q → p+q ≤ m → legal (p+q))
    (hi : ∀ n, n ≤ m → ¬ legal n → EqOn (r.H n) 0 (over U))
    (hn : n ≤ m) (hl : ¬legal n) : r.Dormant U n := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    refine Atom.dormant ?_ hr hn (hi n hn hl)
    rintro p q hp hq rfl
    by_cases e : legal p
    · exact Or.inr (ih q (lt_add_of_pos_left _ (pos_of_ne_zero hp)) (le_add_self.trans hn)
        (fun h => hl (ha p q e h hn)))
    · exact Or.inl (ih p (lt_add_of_pos_right _ (pos_of_ne_zero hq)) (le_self_add.trans hn) e)

/-! ## Quadratic correction -/

/-- In the top degree only the mean passes linear dependence. -/
theorem Ready.correction {s : Ray σ i} (hr : r.Ready U m) (hs : s.Ready U m) (hd : r.d = s.d)
    (hm : m ≠ 0) (he : Series.Agree (Iio m) r.H s.H) :
    EqOn (r.turn m - r.A m) (s.turn m - s.A m) U := by
  have down : MI.Down (Iio m) := ⟨pos_of_ne_zero hm, fun h e => e.trans_lt h⟩
  have eg (ℓ) : Series.Agree (Iio m) (r.G none ℓ) (s.G none ℓ) := by
    simp only [G, hd]
    exact Device.agree_gen down he ℓ
  have eq {n} (hn : n ≤ m) (ℓ) :
      EqOn (r.charge none ℓ n) (s.charge none ℓ n) (over U) := by
    intro z hz
    rw [charge_eq, charge_eq, Finset.sum_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    rintro ⟨p, q⟩ hpq
    have hle : p+q ≤ m := le_trans (MI.mem_split.mp hpq).le hn
    dsimp only
    by_cases hp : p = 0
    · subst p
      exact (br_left hr.domain hr.osc hz).trans (br_left hs.domain hs.osc hz).symm
    by_cases hq : q = 0
    · subst q
      exact (br_right hr.domain (diff_nil fun _ _ _ => hr.zero ..) hz).trans
        (br_right hs.domain (diff_nil fun _ _ _ => hs.zero ..) hz).symm
    have hp' : p < m := (lt_add_of_pos_right _ (pos_of_ne_zero hq)).trans_le hle
    have hq' : q < m := (lt_add_of_pos_left _ (pos_of_ne_zero hp)).trans_le hle
    have ed : r.diff none ℓ q = s.diff none ℓ q := by
      cases ℓ with
      | zero => exact eg 0 hq'
      | succ j => rw [diff_succ, diff_succ, eg _ hq', eg _ hq']
    rw [ed, F, F, he hp']
  have eqg {n} (hn : n ≤ m) : EqOn (r.gain n) (s.gain n) U := by
    intro z hz
    rw [gain_eq, gain_eq, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ℓ _ => by
      rw [flux_eq, flux_eq, Pi.smul_apply, Pi.smul_apply, mean_congr (eq hn ℓ) hz]
  intro z hz
  have eq3 (a b c : KC) : a + b - c - a = b - c := by abel
  rw [turn_eq, turn_eq]
  simp only [Pi.sub_apply, Pi.add_apply, eq3]
  rw [eqg le_rfl hz, Finset.sum_apply, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, Pi.add_apply]
  dsimp only
  by_cases hp : p = 0
  · subst p
    rw [trace_nil hr.domain hr.cost hz, trace_nil hs.domain hs.cost hz, Pi.zero_apply, zero_mul, zero_mul]
  have hq : q < m := (lt_add_of_pos_left _ (pos_of_ne_zero hp)).trans_le (MI.mem_split.mp hpq).le
  rw [trace_congr hr.domain (eqg (show p ≤ m from MI.fst_le hpq)) hz,
    hd, eqg hq.le hz, A, A, he hq]

/-! ## Crossed response -/

structure Twin (r : Ray σ i) (U : Port) (m : MI σ) (d : Bool → MI σ) : Prop where
  plus (c) : d c + d (!c) = m
  pos (c) : d c ≠ 0
  injective : Function.Injective d
  atom (c) : r.Atom U (d c)
  either {p q} : p ≠ 0 → q ≠ 0 → p+q=m →
    ¬ r.Dormant U p → ¬ r.Dormant U q → ∃ c, p=d c

namespace Twin

variable {d} (h : r.Twin U m d) (hr : r.Ready U m)
include h

theorem le (c) : d c ≤ m := (h.plus c) ▸ le_self_add

include hr

theorem charge (ℓ) : EqOn (r.charge none ℓ m)
    (∑ c, br (r.F (d c)) (r.diff none ℓ (d (!c)))) (over U) := by
  intro z hz
  rw [charge_eq, Finset.sum_apply, Finset.sum_apply]
  symm
  refine Finset.sum_of_injOn (fun c => (d c, d (!c)))
    (fun _ _ _ _ e => h.injective (congrArg Prod.fst e))
    (fun _ _ => MI.mem_split.mpr (h.plus _)) ?_ (fun _ _ => rfl)
  rintro ⟨p, q⟩ hpq hne
  by_contra e
  obtain ⟨hp, hq, hl, hu⟩ := hr.charged hz e
  have eq : p+q=m := MI.mem_split.mp hpq
  obtain ⟨c, rfl⟩ := h.either (p := p) hp hq eq hl hu
  exact hne ⟨c, Finset.mem_univ _, Prod.ext rfl (add_left_cancel ((h.plus c).trans eq.symm))⟩

theorem tail (hℓ : 2 ≤ ℓ) : EqOn (r.flux none ℓ m) 0 U := by
  refine flux_nil (mean_zero fun z hz => ?_)
  rw [h.charge hr ℓ hz, Finset.sum_apply]
  exact Finset.sum_eq_zero fun c _ => br_right hr.domain
    (diff_nil fun j hj _ => (h.atom _).tail hr (h.le _) (by omega) none) hz

variable [ArcTheory]

private theorem neg : EqOn (r.charge none 1 m) (-(r.charge none 0 m)) (over U) := by
  rintro ⟨t, z⟩ hz
  rw [Pi.neg_apply, h.charge hr 1 hz, h.charge hr 0 hz, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : EqOn (r.diff none 1 (d (!c))) (-(r.G none 0 (d (!c)))) (over U) := by
    intro x hx
    rw [diff_succ, Pi.sub_apply, zero_add, (h.atom _).tail hr (h.le _) one_ne_zero _ hx,
      Pi.zero_apply, zero_sub, Pi.neg_apply]
  rw [diff_zero, br_congr hr.domain (fun _ _ => rfl) e hz]
  exact OpticK.brC_neg_right _ (hr.holG none 0 (h.le (!c)) t hz)

theorem gain : EqOn (r.gain m)
    (Tone.crossed (fun c => r.H (d c)) (fun c => r.G none 0 (d c))) U := by
  intro z hz
  rw [gain_eq, Finset.sum_apply]
  have hm : 2 ≤ m.size := by
    rw [← h.plus true, MI.size_add]
    exact Nat.add_le_add (MI.size_pos.mpr (h.pos _)) (MI.size_pos.mpr (h.pos _))
  rw [← Finset.sum_subset (Finset.range_mono hm) (fun _ _ hn =>
    h.tail hr (not_lt.mp (Finset.mem_range.not.mp hn)) hz), Finset.sum_range_succ, Finset.sum_range_one]
  rw [flux_eq, flux_eq, Pi.smul_apply, Pi.smul_apply, mean_congr (h.neg hr) hz,
    Clock.mean_neg, Pi.neg_apply]
  have e (x : KC) : ((↑(0:ℕ) : KC)+1)⁻¹ • x + ((↑(1:ℕ) : KC)+1)⁻¹ • (-x) =
      (2 : KC)⁻¹ • x := by simp only [smul_eq_mul]; push_cast; ring
  rw [e, mean_congr (h.charge hr 0) hz, Clock.mean_sum]
  rfl

end Twin

end Ray
end

/-! ## The optical single -/

section

open ZoomCalc Pen Avg Finset Filter

variable [Zoom] {s : Staff} {I σ : Type}

/-! ## Accent for optical profiles -/

abbrev Light := OP (Fin 23)

namespace Verse

variable [Fintype I] (v : Verse s I σ)

def Color (U : Port) (S : Finset v.base.Leaves) (f : I → Light) : Prop :=
  ∀ ⦃z⦄, z ∈ U → v.choir.Sings v.cm S z.1 (fun i t => f i (t, z))

namespace Color

open Set
variable {v} {U : Port} {S T : Finset v.base.Leaves} {f g : I → Light}

theorem congr (hf : v.Color U S f) (e : ∀ i, EqOn (f i) (g i) (over U)) :
    v.Color U S g := by
  intro z hz
  exact (show (fun i t => f i (t, z)) = (fun i t => g i (t, z)) from
    funext fun i => funext fun _ => e i hz) ▸ hf hz

theorem zero : v.Color U S (fun _ => 0) := fun _ _ => .zero

theorem empty (f : OH) : v.Color U ∅ (fun _ => inert f) := fun z _ => .empty (f z)

theorem add (hf : v.Color U S f) (hg : v.Color U S g) :
    v.Color U S (fun i => f i + g i) :=
  fun _ hz => (hf hz).add (hg hz)

theorem sub (hf : v.Color U S f) (hg : v.Color U S g) :
    v.Color U S (fun i => f i - g i) :=
  fun _ hz => (hf hz).sub (hg hz)

theorem smul (hf : v.Color U S f) (c : KC) :
    v.Color U S (fun i => c • f i) :=
  fun _ hz => (hf hz).smul _

theorem factor (hf : v.Color U S f) (g : OH) :
    v.Color U S (fun i => inert g * f i) :=
  fun z hz => (hf hz).smul (g z)

theorem sum {α : Type} {A : Finset α} {f : α → I → Light}
    (h : ∀ a ∈ A, v.Color U S (f a)) :
    v.Color U S (fun i => ∑ a ∈ A, f a i) := by
  intro z hz
  simp only [Finset.sum_apply]
  exact .sum (fun a ha => h a ha hz)

theorem lim {g : ℕ → I → Light} (hg : ∀ k, v.Color U S (g k))
    (hl : ∀ i, ∀ z ∈ over U, Convs (fun k => g k i z) (f i z)) :
    v.Color U S f :=
  fun _ hz => .lim (Eventually.of_forall fun k => hg k hz) (fun i _ => hl i _ hz)

theorem br [SpotTheory] [Stave.ShadeTheory] [ArcTheory]
    (hf : v.Color U S f) (hg : v.Color U T g) (hd : Disjoint S T)
    (hu : Ray.Open U) (hp : v.base.snap.Ready v.base.k)
    (hf' : ∀ i t, ∀ z ∈ U, HolAt (freeze (f i) t) z)
    (hg' : ∀ i t, ∀ z ∈ U, HolAt (freeze (g i) t) z) :
    v.Color U (S ∪ T) (fun i => Avg.br (f i) (g i)) := by
  intro z hz
  have ht : Tendsto Prod.fst (nhdsZ z) (nhdsZ z.1) := by
    intro u hu
    obtain ⟨p, h⟩ := mem_nhdsZ.mp hu
    exact mem_nhdsZ.mpr ⟨p, fun _ he => h (High.fst he)⟩
  have df (r) := Choir.Sings.dif hp ht ((hu _ hz).mono fun _ hy => hf hy)
    (fun i t => (hf' i t z hz).hasDifZ r)
  have dg (r) := Choir.Sings.dif hp ht ((hu _ hz).mono fun _ hy => hg hy)
    (fun i t => (hg' i t z hz).hasDifZ r)
  dsimp only [Avg.br, OpticK.brC, OpticK.dx, OpticK.dp]
  exact .sum fun _ _ => .sub ((df _).mul (dg _) hd) ((df _).mul (dg _) hd)

variable [FourierTheory]

theorem mean (hf : v.Color U S f) (hp : Proper S) (i) :
    EqOn (Clock.mean (f i)) 0 U :=
  fun _ hz => VM.hard_integral (v.base.label_proper hp) ((hf hz).wave i)

omit [FourierTheory] in
theorem full (hf : v.Color U Finset.univ f) (i) :
    EqOn (f i) (inert (freeze (f i) 0)) (over U) := by
  rintro ⟨t, z⟩ hz
  change f i (t, z) = f i (0, z)
  have hh := (hf (show z ∈ U from hz)).wave i t
  rw [Choir.phase, Slip.label_full, Label.band_zero, zero_dotProduct, KC.wave_zero,
    one_smul] at hh
  exact hh

private theorem synth (r : Hard → KC) {j : Hard} (hj : CartInt j) :
    ∃ c : KC, ∀ f : Hard → KC, (∀ t, f t = waveZ j t • f 0) → ∀ t,
      synthZ (fun k => r k * fourierCoeffZ f k) t = c * f t := by
  classical
  let g : Hard → KC := fun k => if k = j then r k else 0
  refine ⟨synthZ g 0, fun f hf t => ?_⟩
  have e := synthZ_modulate (fun k => r k * fourierCoeffZ f k) t 0
  rw [zero_add] at e
  rw [← e, mul_comm, ← smul_eq_mul, ← synthZ_smul]
  refine congrFun (synthZ_congr fun k hk => ?_) _
  have h : fourierCoeffZ f k = if k = j then f 0 else 0 := by
    nth_rw 1 [show f = _ from funext hf]
    rw [fourierCoeffZ_waveZ_smul _ hj hk]; congr
  rw [h, hf t]
  dsimp only [g]
  split
  · subst k; simp only [smul_eq_mul]; ac_rfl
  · simp

theorem J (hf : v.Color U S f)
    {d : Avg.Device (Fin 23)} (hp : Ray.Paint d) :
    v.Color U S (fun i => d.J (f i)) := by
  intro z hz
  obtain ⟨R, h⟩ := hp
  obtain ⟨c, hc⟩ := synth (fun k => R k z) (v.base.label S).whole_band
  have he : (fun i t => d.J (f i) (t, z)) = (fun i t => c • f i (t, z)) := by
    funext i t
    rw [h, Lucid.Scope.paint_apply]
    exact hc (fun t => f i (t, z)) (fun r => by
      simp only [waveZ, pairZ_pi, pairZ_k]
      exact (hf hz).wave i r) t
  rw [he]
  exact (hf hz).smul c

end Color

/-! ## Hard step -/

variable [Finite σ]

/-- Hypotheses just through this hard averaging step. -/
structure Prism (U : Port) (r : I → Ray σ (Fin 23)) : Prop where
  ready : v.base.snap.Ready v.base.k
  sound : v.purse.Sound
  session (i) : (r i).Ready U v.purse.bill
  device (i i') : (r i).d = (r i').d
  legal (i) {m} : m ≤ v.purse.bill → ¬ v.purse.Legal m → Set.EqOn ((r i).H m) 0 (over U)
  color {S} : S ≠ univ → v.Color U S (fun i => (r i).H (v.wallet S))

/-- Positive splits by first subset. -/
def splits {α : Type} [DecidableEq α] (S : Finset α) :=
  S.powerset.filter (fun T => T ≠ ∅ ∧ T ≠ S)

namespace Prism
open Set (EqOn)

section

variable {α : Type} [Fintype α] [DecidableEq α] {S T : Finset α}
omit [Zoom]

omit [Fintype α] in
theorem sub (h : T ∈ splits S) : T ⊆ S :=
  mem_powerset.mp (mem_filter.mp h).1

theorem left (h : T ∈ splits S) : Proper T ∧ T.card < S.card :=
  ⟨⟨nonempty_iff_ne_empty.mpr (mem_filter.mp h).2.1,
    fun he => (mem_filter.mp h).2.2 ((sub h).antisymm (by rw [he]; exact subset_univ _))⟩,
   card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub h, (mem_filter.mp h).2.2⟩)⟩

theorem right (h : T ∈ splits S) : Proper (S \ T) ∧ (S \ T).card < S.card :=
  left (mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
    fun he => (mem_filter.mp h).2.2 ((sub h).antisymm (sdiff_eq_empty_iff_subset.mp he)),
    fun he => by
      obtain ⟨x, hx⟩ := (left h).1.1
      have hm : x ∈ S \ T := he.symm ▸ sub h hx
      exact (mem_sdiff.mp hm).2 hx⟩)

end

/-- Intermediate conclusions used for induction, at a proper subset. -/
structure Lit (U : Port) (r : I → Ray σ (Fin 23)) (S : Finset v.base.Leaves) : Prop where
  dry (i) : (r i).Dry U (v.wallet S)
  color (b ℓ) : v.Color U S (fun i => (r i).G b ℓ (v.wallet S))
  tail (i b ℓ) : S.card ≤ ℓ → EqOn ((r i).G b ℓ (v.wallet S)) 0 (over U)

variable {v} {U} {r : I → Ray σ (Fin 23)} {S T : Finset v.base.Leaves}

theorem Lit.diff (ht : Lit v U r S) (b ℓ) :
    v.Color U S (fun i => (r i).diff b ℓ (v.wallet S)) := by
  cases ℓ with
  | zero => exact ht.color b 0
  | succ j => exact (ht.color b (j+1)).sub (ht.color b j)

variable (h : v.Prism U r)
include h

theorem dormant (i) {m} (hm : m ≤ v.purse.bill) (he : ¬ v.purse.Legal m) :
    (r i).Dormant U m :=
  (h.session i).dormant (fun _ _ h₁ h₂ _ => h₁.add h₂)
    (fun _ => h.legal i) hm he

private theorem split (i) {p q} (hp : p ≠ 0) (hq : q ≠ 0)
    (e : p+q = v.wallet S) (hl : ¬ (r i).Dormant U p) (hr : ¬ (r i).Dormant U q) :
    ∃ T ∈ splits S, p = v.wallet T ∧ q = v.wallet (S \ T) := by
  have he : p+q ≤ v.purse.bill := e.le.trans (v.purse.wallet_le S)
  have lp := not_not.mp (mt (h.dormant i (le_self_add.trans he)) hl)
  have lq := not_not.mp (mt (h.dormant i (le_add_self.trans he)) hr)
  obtain ⟨T, ht, rfl, rfl⟩ := h.sound.split lp lq e
  refine ⟨T, mem_filter.mpr ⟨mem_powerset.mpr ht, mt h.sound.wallet_eq_zero.mpr hp,
    fun e => hq (h.sound.wallet_eq_zero.mpr (by rw [e, sdiff_self]; rfl))⟩, rfl, rfl⟩

variable [FourierTheory]

theorem mean (hp : Proper S) (i) :
    EqOn ((r i).A (v.wallet S)) 0 U :=
  (h.color hp.2).mean hp i

theorem osc (hp : Proper S) (i) :
    EqOn ((r i).F (v.wallet S)) ((r i).H (v.wallet S)) (over U) :=
  Ray.osc_eq (h.mean hp i)

/-- The bracket sum at any wallet. -/
theorem charge (i b ℓ S) :
    EqOn ((r i).charge b ℓ (v.wallet S))
      (∑ T ∈ splits S, br ((r i).H (v.wallet T)) ((r i).diff b ℓ (v.wallet (S \ T))))
      (over U) := by
  intro z hz
  rw [Ray.charge_eq, Finset.sum_apply, Finset.sum_apply]
  symm
  refine sum_of_injOn (fun T => (v.wallet T, v.wallet (S\T)))
    (fun _ _ _ _ e => h.sound.wallet_injective (congrArg Prod.fst e))
    (fun _ ht => MI.mem_split.mpr (v.purse.wallet_split (sub ht))) ?_ ?_
  · intro e he hne
    by_contra hc
    obtain ⟨hp, hq, hl, hr⟩ := (h.session i).charged hz hc
    obtain ⟨T, ht, ep, eq⟩ := h.split i hp hq (MI.mem_split.mp he) hl hr
    exact hne ⟨T, ht, Prod.ext ep.symm eq.symm⟩
  · intro T ht
    exact Ray.br_congr (h.session i).domain (h.osc (left ht).1 i).symm (fun _ _ => rfl) hz

/-! Induction below the full wallet. -/

section

variable (ih : ∀ T : Finset v.base.Leaves, Proper T → T.card < S.card → Lit v U r T)
include ih

omit [FourierTheory] in
private theorem step_isolated (i) :
    (r i).Isolated U (v.wallet S) := by
  intro p q hp hq e
  by_cases hl : (r i).Dormant U p
  · exact Or.inl hl.toDry
  by_cases hr : (r i).Dormant U q
  · exact Or.inr hr
  obtain ⟨T, ht, rfl, _⟩ := h.split i hp hq e hl hr
  exact Or.inl ((ih _ (left ht).1 (left ht).2).dry i)

private theorem step_tail (i b ℓ) (hl : S.card ≤ ℓ) :
    EqOn ((r i).charge b ℓ (v.wallet S)) 0 (over U) := by
  intro z hz
  rw [h.charge i _ _ _ hz, Finset.sum_apply]
  refine sum_eq_zero fun T ht => Ray.br_right (h.session i).domain (Ray.diff_nil ?_) hz
  obtain ⟨hp, hlt⟩ := right ht
  exact fun j hj _ => (ih _ hp hlt).tail i b j (by omega)

variable [SpotTheory] [Stave.ShadeTheory] [ArcTheory] [Nonempty I]

private theorem step_color (b ℓ) :
    v.Color U S (fun i => (r i).charge b ℓ (v.wallet S)) := by
  refine Color.congr (Color.sum ?_) (fun i => (h.charge i b ℓ S).symm)
  intro T ht
  have k := ih _ (right ht).1 (right ht).2
  have hc := Color.br (h.color (left ht).1.2) (k.diff b ℓ) disjoint_sdiff
    (h.session (Classical.ofNonempty)).domain h.ready
    (fun i t _ hz => (h.session i).holH (v.purse.wallet_le _) t hz)
  rw [union_sdiff_of_subset (sub ht)] at hc
  refine hc fun i t z hz => ?_
  have hg (j) := (h.session i).holG b j (v.purse.wallet_le (S\T)) t hz
  cases ℓ with
  | zero => exact hg _
  | succ j => exact (hg (j+1)).sub (hg j)

variable (hp : Proper S)
include hp

private theorem step_noise (i b ℓ) :
    EqOn ((r i).noise b ℓ (v.wallet S))
      ((if ℓ = 0 then (r i).H (v.wallet S) else 0) + (r i).charge b ℓ (v.wallet S)) (over U) := by
  intro z hz
  rw [Ray.noise, Pi.add_apply, Pi.add_apply,
    Ray.osc_eq ((h.step_color ih b ℓ).mean hp i) hz]
  split
  · rw [h.osc hp i hz]
  · rfl

private theorem step_br (b ℓ)
    (hc : v.Color U S (fun i => (r i).G b ℓ (v.wallet S))) :
    v.Color U S (fun i => (r i).fault b ℓ (v.wallet S)) := by
  have hn := (h.step_color ih b ℓ)
  have he : v.Color U ∅ (fun i => (r i).H 0) := by
    have ne : (∅ : Finset v.base.Leaves) ≠ univ := univ_nonempty.ne_empty.symm
    have kk := h.color ne
    rwa [show v.wallet ∅ = 0 from v.purse.wallet_empty] at kk
  let j : I := Classical.ofNonempty
  have hd := he.br hc (by simp) (h.session j).domain h.ready
    (fun i t _ hz => (h.session i).holH (fun _ => Nat.zero_le _) t hz)
    (fun i t _ hz => (h.session i).holG _ _ (v.purse.wallet_le _) t hz)
  rw [empty_union] at hd
  have hk : v.Color U S (fun i => if ℓ = 0 then (r i).H (v.wallet S) else 0) := by
    by_cases e : ℓ = 0
    · simp only [ite_eq_left e]
      exact h.color hp.2
    · simp only [ite_eq_right e]
      exact Color.zero
  refine (hd.add ((hk.add hn).factor (r j).d.χ)).congr fun i z hz => ?_
  rw [(h.step_isolated ih i).fault (h.session i) b ℓ hz, Pi.add_apply, Pi.add_apply,
    Pi.mul_apply, Pi.mul_apply, h.step_noise ih hp i b ℓ hz, h.device j i,
    Ray.br_congr (h.session i).domain (h.session i).lead (fun _ _ => rfl) hz]

private theorem step_gen (ℓ) :
    ∀ b, v.Color U S (fun i => (r i).G b ℓ (v.wallet S)) := by
  have aux (k) : v.Color U S (fun i => (r i).G (some k) ℓ (v.wallet S)) := by
    induction k with
    | zero =>
      simp only [Ray.G_zero]
      exact Color.zero
    | succ k hk =>
      let j : I := Classical.ofNonempty
      refine (hk.sub ((h.step_br ih hp _ _ hk).J (h.session j).paint)).congr
        fun i z _ => ?_
      rw [Ray.G_succ, h.device j i]
  rintro (_|k)
  · exact Color.lim aux fun i _ hz => (h.session i).limit ℓ (v.purse.wallet_le S) hz
  · exact aux k

private theorem step : Lit v U r S where
  dry i := ⟨h.mean hp i, fun b ℓ => Ray.flux_nil ((h.step_color ih b ℓ).mean hp i)⟩
  color b ℓ := h.step_gen ih hp ℓ b
  tail i b ℓ hl := by
    refine (h.step_isolated ih i).nil (h.session i) (v.purse.wallet_le S) (fun k z hz => ?_) b
    rw [h.step_noise ih hp i _ _ hz, ite_eq_right (Nat.ne_zero_of_lt
        ((card_pos.mpr hp.1).trans_le hl)), zero_add]
    exact h.step_tail ih i _ _ hl hz

end

variable [SpotTheory] [Stave.ShadeTheory] [ArcTheory] [Nonempty I]

theorem lit (hp : Proper S) : Lit v U r S := by
  induction S using (measure (fun s : Finset v.base.Leaves => s.card)).wf.induction with
  | h S ih => exact h.step (fun T ht e => ih T e ht) hp

theorem isolated (i S) : (r i).Isolated U (v.wallet S) :=
  h.step_isolated (fun _ ht _ => h.lit ht) i

theorem charge_color (b ℓ S) :
    v.Color U S (fun i => (r i).charge b ℓ (v.wallet S)) :=
  h.step_color (fun _ ht _ => h.lit ht) b ℓ

theorem turn (i S) : EqOn ((r i).turn (v.wallet S))
    ((r i).A (v.wallet S) + (r i).gain (v.wallet S) -
     trace (r i).d.M ((r i).gain (v.wallet S)) * (r i).Q) U :=
  (h.isolated i S).turn (h.session i)

theorem turn_nil (hp : Proper S) (i) : EqOn ((r i).turn (v.wallet S)) 0 U :=
  (h.isolated i S).turn_nil (h.session i) ((h.lit hp).dry i)

theorem equation (hp : Proper S) (i ℓ) {t z} (hz : z ∈ U) :
    br (inert (r i).Q) ((r i).G none ℓ (v.wallet S)) (t, z) =
      -(r i).d.χ z *
        (((if ℓ = 0 then (r i).H (v.wallet S) else 0) +
          (r i).charge none ℓ (v.wallet S)) (t, z)) := by
  rw [(h.isolated i S).equation (h.session i) (v.purse.wallet_le S) ℓ hz,
    h.step_noise (fun _ hp _ => h.lit hp) hp i none ℓ (show (t, z) ∈ over U from hz)]

theorem gain_full (i) : EqOn (inert ((r i).gain v.purse.bill))
    (∑ ℓ ∈ Finset.range (arity v.base.solo),
      ((ℓ : KC) + 1)⁻¹ • (r i).charge none ℓ v.purse.bill) (over U) := by
  have hc : arity v.base.solo ≤ v.purse.bill.size :=
    h.sound.waves_bill ▸ Pen.leaves_le_size h.sound _
  rintro ⟨t, z⟩ hz
  rw [Ray.gain_eq]
  dsimp only [inert]
  rw [Finset.sum_apply, Finset.sum_apply,
    ← sum_subset (range_mono hc) (f := fun ℓ => (r i).flux none ℓ v.purse.bill z)]
  · refine sum_congr rfl fun ℓ _ => ?_
    have he := (h.charge_color none ℓ univ).full i
    rw [Ray.flux_eq, Pi.smul_apply, Pi.smul_apply, Ray.mean_congr he hz, Clock.mean_inert,
      he (show (t, z) ∈ over U from hz)]
    rfl
  · intro ℓ _ hn
    refine Ray.flux_nil (Ray.mean_zero (h.step_tail (fun _ hp _ => h.lit hp) i none ℓ ?_)) hz
    rw [card_univ, Leaf.card]
    exact not_lt.mp (mt mem_range.mpr hn)

theorem gain_color : v.Color U Finset.univ (fun i => inert ((r i).gain v.purse.bill)) :=
  Color.congr (.sum fun ℓ _ => (h.charge_color none ℓ univ).smul _)
    (fun i => (h.gain_full i).symm)

end Prism
end Verse

end

/-! ## Session optics -/

section
namespace VM

open ZoomCalc Pen Avg Set

variable [Zoom] {s : Staff} {t : Tune} {σ β ρ : Type}

def formLinear (p : K4) : KM →ₗ[KC] KC where
  toFun m := Score.form m p
  map_add' _ _ := by simp [Score.form, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Score.form, mul_assoc, Finset.mul_sum]

def dqLinear (g : MF) (z : K4 × K4) : KM →ₗ[KC] KC :=
  (formLinear z.2).comp ({
    toFun := fun m => (-(g z.1)⁻¹) * m * (g z.1)⁻¹
    map_add' _ _ := by rw [mul_add, add_mul]
    map_smul' _ _ := by rw [mul_smul_comm, smul_mul_assoc]; rfl
  } : KM →ₗ[KC] KM)

theorem mean_dq (a : t.Note) (g) (Y : GM t.key) :
    Clocks.mean a (Score.dq g Y) = Score.dq g (Clocks.mean a Y) := by
  funext ⟨θ, z⟩
  exact Clocks.mean_map_congr (a := a) (θ := θ) (x := z.1) (y := z) (f := Y)
    (k := Score.dq g Y) ((dqLinear g z).restrictScalars K) (fun _ => rfl)

theorem dq_zero (g) : Score.dq g (0 : GM t.key) = 0 :=
  funext fun z => map_zero (dqLinear g z.2)

variable [Finite σ]

namespace Session

variable (o : Session t σ β ρ)

abbrev ham := o.score.ham o.ink
abbrev trail := o.score.trailing o.ink
abbrev gen := o.score.generator o.ink

def gain (a) (m) := ∑ ℓ ∈ Finset.range m.size, o.score.flux o.ink a ℓ m

def frameRay (a) (θ : Clocks t.key) : Ray σ (t.key a) where
  d := (o.pilot a θ).device
  H := o.score.focusedHam o.ink a θ
  Q := Score.Q o.ink.lead

/-- Excised principal Hamiltonian. -/
def blank (n) := Score.principal (o.strip none n)

/-- All devices paint (for this session). -/
def Painted := ∀ a θ, Ray.Paint (o.frameRay a θ).d

theorem frame_input (a θ m) :
    (o.frameRay a θ).H m = Clocks.focus a (o.ham (Iio a) m) θ := rfl

theorem frame_gain (a θ m) :
    (o.frameRay a θ).gain m = freeze (o.gain a m) θ := by
  funext z
  rw [Ray.gain_eq, gain, Finset.sum_apply]
  change _ = (∑ ℓ ∈ _, o.score.flux o.ink a ℓ m) (θ, z)
  rw [Finset.sum_apply]
  rfl

theorem turn (a θ m z) :
    o.ham (Iic a) m (θ, z) = (o.frameRay a θ).turn m z :=
  o.score.ham_Iic o.ink a m θ z

theorem trail_step (a θ m z) :
    o.trail (Iic a) m (θ, z) =
      Clocks.mean a (o.trail (Iio a) m) (θ, z) +
        ((o.frameRay a θ).turn m z - (o.frameRay a θ).A m z) := by
  have he : Clocks.mean a (o.score.h o.ink (Iio a) m) = o.score.h o.ink (Iic a) m :=
    (Clocks.before_Iic ..).symm
  change o.ham (Iic a) m _ - Score.dq _ _ _ =
    Clocks.mean a (o.ham (Iio a) m - Score.dq o.ink.lead (o.score.h o.ink (Iio a) m)) (θ, z) + _
  have hh : Clocks.mean a (o.ham (Iio a) m) (θ, z) = (o.frameRay a θ).A m z := rfl
  rw [turn, Clocks.mean_sub, mean_dq, he, Pi.sub_apply, hh]; abel

theorem blank_lt {m n} (hn : m < n) :
    o.ham ∅ m = o.blank n m := by
  funext z
  unfold ham
  rw [Score.ham_empty]
  change Score.form (Logic.upper (o.g none) m _) _ =
    Score.form (Logic.upper (o.strip none n) m _) _
  rw [o.upper_strip_lt hn]

namespace Plays

variable {o} (h : o.Plays)
include h

omit [Finite σ] in
theorem stable : o.score.Stable := h.chain.stable o.b

theorem frame_gen (a θ ℓ m) :
    (o.frameRay a θ).G none ℓ m = Clocks.focus a (o.gen a ℓ m) θ :=
  (h.stable.focus_generator o.ink a ℓ m θ).symm

theorem gain_free (a m) : Clocks.Free (Iic a) (o.gain a m) := by
  intro c hc θ z x
  rw [gain, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ => h.stable.flux_free o.ink a ℓ m c hc θ z x

theorem blank {n} (hn : n ≠ 0) :
    o.trail ∅ n = o.blank n n := by
  funext z
  change (o.ham ∅ n - Score.dq _ (o.score.h o.ink ∅ n)) z = _
  unfold ham; rw [Score.ham_empty, Score.h_empty]
  let u := (z.1, z.2.1)
  have hg : o.g none 0 u = o.ink.lead u.2 := congrFun (o.g_head none) u
  have hd : (o.g none 0 u).det ≠ 0 := hg.symm ▸ (h.bg _).det_ne
  change formLinear z.2.2 (Logic.upper (o.g none) n u) -
      formLinear z.2.2 ((-(o.ink.lead u.2)⁻¹) * o.g none n u * (o.ink.lead u.2)⁻¹) =
    formLinear z.2.2 (Logic.upper (Logic.excise n (o.g none)) n u)
  rw [Logic.upper_eq hd hn, Logic.remainder_of_ne _ _ hn, hg, EE.linInv, EE.raise,
    neg_mul, neg_mul, map_add, add_sub_cancel_right]

variable [Finite ρ] [Score.Theory]

theorem ham_final {m} (hm : m ∈ o.D) (hb : o.ink.bed m = 0) :
    o.ham univ m = o.trail univ m := by
  have he : o.score.h o.ink univ m = 0 :=
    (h.correct.h_univ hm o.b).trans (show inert (o.ink.bed m) = _ from by rw [hb]; rfl)
  change _ = o.ham univ m - Score.dq _ (o.score.h o.ink univ m)
  rw [he, dq_zero, sub_zero]

theorem open_Ω : Ray.Open o.Ω :=
  .wide (h.correct.armed.master.wide _)

variable [SolverTheory]

theorem average : (o.H.opt (o.G ∅)).Averaged (o.H.rigs o.L) (o.L.guards o.H) o.k.q
    (fun b => Score.principal ((o.H.score o.L b).fabric (o.k b))) :=
  h.correct.armed.average h.correct.start

theorem frame_session (a θ) :
    (o.frameRay a θ).d.Session o.D o.Ω o.H.ow o.H.gain (o.L.guards o.H o.b a θ)
      (o.frameRay a θ).Q (o.frameRay a θ).H :=
  h.average.session ..

variable [ArcTheory]

theorem frame_ready (paint : o.Painted) (a θ) {m} (hm : m ∈ o.D) :
    (o.frameRay a θ).Ready o.Ω m :=
  Ray.ready _ (h.frame_session a θ) hm (paint a θ) h.open_Ω (Subset.refl _)

end Plays
end Session

/-! ## Singles at the beginning of a tune -/

namespace Single
variable (a : Single s t σ) (o : Offer t σ β ρ)

/-- Leftmost pen and Fourier multipliers. -/
structure First [Chief] : Prop extends a.Holds o where
  first : Iio a.hard = ∅
  painted : o.Painted

def rays (θ : Clocks t.key) (cm : K) : Ray σ (Fin 23) :=
  o.frameRay a.hard (a.run θ cm)

/-- View: use actual generator coefficients at proper subsets. -/
def view (θ) : (a.coupon o θ).View where
  g cm ℓ S :=
    if S = Finset.univ then 0
    else freeze (o.gen a.hard ℓ (a.wallet S)) (a.play θ cm 0)

variable [Chief]
variable {I : Type} [Fintype I] (f : Family t σ β ρ I)

/-- Polarizing at fixed tile. -/
structure Opening (U : Port) : Prop extends a.Aligned f where
  showFirst (i) : a.First (f.o i)
  zone (i) : (f.o i).Ω = U

variable {a o f}

namespace First

variable (h : a.First o)
include h

theorem opening (θ) : a.Opening (a.alone o θ) o.Ω where
  toAligned := h.toHolds.aligned θ
  showFirst _ := h
  zone _ := rfl

theorem input_lt (θ cm) {m} (hm : m < a.bill) :
    (a.rays o θ cm).H m =
      Clocks.focus a.hard (o.blank a.bill m) (a.run θ cm) := by
  rw [rays, Session.frame_input, h.first, o.blank_lt hm]

theorem g_eq (θ cm ℓ) {S} (hne : S ≠ Finset.univ) :
    (a.view o θ).g cm ℓ S = freeze ((a.rays o θ cm).G none ℓ (a.wallet S)) 0 := by
  erw [rays, h.plays.frame_gen]
  dsimp only [view]
  rw [ite_eq_right hne]; rfl

omit [Chief] h in
theorem full (θ cm ℓ) : (a.view o θ).g cm ℓ Finset.univ = 0 := ite_eq_left rfl

end First

variable [Finite ρ] [Score.Theory] [ArcTheory] [SpotTheory] [Stave.ShadeTheory]
variable [RawTheory] [FourierTheory]

namespace Holds
variable (h : a.Holds o)
include h

theorem ham_eq (θ cm S) :
    (a.coupon o θ).ham cm S =
      freeze (o.blank a.bill (a.wallet S)) (a.play θ cm 0) := by
  funext z
  exact ((h.records θ cm).ham S z)

theorem illegal_blank {m} (hm : m ≤ a.bill) (hl : ¬ a.purse.Legal m) :
    o.blank a.bill m = 0 := by
  funext z
  change formLinear z.2.2 (Logic.upper (o.strip none a.bill) m _) = 0
  rw [((a.loop none).upper_strip h hm).legal hl, Pi.zero_apply, map_zero]

end Holds

namespace Aligned
variable [Nonempty I] (h : a.Aligned f)
include h

theorem blank (cm S z) : (a.choir f).Sings cm S z.1 (fun i r =>
    (f.o i).blank a.bill (a.wallet S) (a.play (f.θ i) cm r, z)) :=
  (((a.loop none h).upper_strip h cm (a.purse.wallet_le S) z.1).sings rfl).map
    (formLinear z.2)

end Aligned

variable [SolverTheory]

theorem Opening.prism [Nonempty I] {U} (h : a.Opening f U) (cm) :
    (a.verse f cm).Prism U (fun i => a.rays (f.o i) (f.θ i) cm) where
  ready := h.toAligned.ready.snap
  sound := h.toAligned.ready.sound
  session i := (h.zone i) ▸ (h.holds i).plays.frame_ready (h.showFirst i).painted _ _
    (h.holds i).member
  device i j := congrArg (fun p => p.toPipe.device)
    ((h.toAligned.pilot cm i).trans (h.toAligned.pilot cm j).symm)
  legal i m hm hl := by
    have hm' : m < a.bill := lt_of_le_of_ne hm fun he =>
      hl (he.symm ▸ (h.holds i).sound.legal_wallet _)
    rw [(h.showFirst i).input_lt _ _ hm', (h.holds i).illegal_blank hm hl]
    exact fun _ _ => rfl
  color := by
    intro S hS
    have hl : a.wallet S < a.bill := h.toAligned.ready.sound.wallet_lt hS
    simp only [(h.showFirst _).input_lt _ _ hl]
    exact fun z _ => h.toAligned.blank cm S z

namespace First

variable (h : a.First o)
include h

theorem prism (θ cm) :
    (a.verse (a.alone o θ) cm).Prism o.Ω (fun _ => a.rays o θ cm) :=
  (h.opening θ).prism cm

omit [SolverTheory] in
theorem ham_proper (θ cm) {S} (hne : S ≠ Finset.univ) :
    (a.coupon o θ).ham cm S = freeze ((a.rays o θ cm).H (a.wallet S)) 0 := by
  rw [h.toHolds.ham_eq, h.input_lt _ _ (h.toHolds.sound.wallet_lt hne)]
  rfl

omit [Finite ρ] [Score.Theory] [ArcTheory] [SpotTheory] [Stave.ShadeTheory] [RawTheory]
  [FourierTheory] [SolverTheory] in
theorem diff (θ cm ℓ) {S} (hne : S ≠ Finset.univ) :
    (a.view o θ).diff cm ℓ S = freeze ((a.rays o θ cm).diff none ℓ (a.wallet S)) 0 := by
  cases ℓ with
  | zero => exact h.g_eq θ cm 0 hne
  | succ j =>
    rw [Coupon.View.diff, Avg.diff, Ray.diff_succ, h.g_eq _ _ _ hne, h.g_eq _ _ _ hne]
    rfl

theorem crossed (θ cm ℓ S) :
    EqOn ((a.view o θ).crossed cm ℓ S)
      (freeze ((a.rays o θ cm).charge none ℓ (a.wallet S)) 0) o.Ω := by
  intro z hz
  unfold freeze
  have hh : ((0 : Hard), z) ∈ over o.Ω := hz
  rw [(h.prism θ cm).charge () none ℓ S hh, Coupon.View.crossed,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun T ht => ?_
  have hm : T ∈ Verse.splits S := ht
  rw [h.ham_proper θ cm (Verse.Prism.left hm).1.2, h.diff θ cm ℓ (Verse.Prism.right hm).1.2]
  rfl

theorem gain (θ cm) :
    EqOn ((a.view o θ).gain cm)
      (freeze (o.gain a.hard a.bill) (a.run θ cm)) o.Ω := by
  rw [← o.frame_gain]
  intro z hz
  refine Eq.trans ?_ ((h.prism θ cm).gain_full ()
    (show ((0 : Hard), z) ∈ over o.Ω from hz)).symm
  rw [Coupon.View.gain, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ => congrArg (((ℓ : KC)+1)⁻¹ • ·) (h.crossed θ cm ℓ Finset.univ hz)

theorem tail (θ cm ℓ S) (hl : S.card ≤ ℓ) :
    EqOn ((a.view o θ).g cm ℓ S) 0 o.Ω := by
  by_cases e : S = Finset.univ
  · subst S; rw [full]; exact fun _ _ => rfl
  rw [h.g_eq _ _ _ e]
  rcases Finset.eq_empty_or_nonempty S with rfl | hs
  · rw [show a.wallet ∅ = 0 from a.purse.wallet_empty]
    exact fun _ hz => ((h.prism θ cm).session ()).zero none ℓ hz
  · exact fun _ hz => ((h.prism θ cm).lit ⟨hs, e⟩).tail () none ℓ hl hz

theorem equation (θ cm ℓ) {S} (hp : Proper S) {z} (hz : z ∈ o.Ω) :
    OpticK.brC ((a.coupon o θ).ham cm ∅) ((a.view o θ).g cm ℓ S) z =
      -(o.pilot a.hard (a.run θ cm)).device.χ z * (a.view o θ).rhs cm ℓ S z := by
  have hs := (h.prism θ cm).session ()
  have he : (a.coupon o θ).ham cm ∅ =ᶠ[nhdsZ z] (a.rays o θ cm).Q := by
    rw [h.ham_proper θ cm Finset.univ_nonempty.ne_empty.symm,
      show a.wallet ∅ = 0 from a.purse.wallet_empty]
    exact (hs.domain _ hz).mono fun _ hx => hs.lead hx
  rw [OpticK.brC_congr he (Filter.EventuallyEq.refl _ _), h.g_eq _ _ _ hp.2]
  refine ((h.prism θ cm).equation hp () ℓ (t := 0) hz).trans ?_
  rw [Coupon.View.rhs, Pi.add_apply, Pi.add_apply, h.ham_proper θ cm hp.2, h.crossed θ cm ℓ S hz]
  split <;> rfl

omit [SolverTheory] in
theorem ham_shows (θ cm S z) (he : (a.coupon o θ).ham cm S z ≠ 0) :
    (a.slip o θ).Shows cm S z.1 := by
  rw [h.toHolds.ham_eq] at he
  by_contra e
  exact he ((h.toHolds.aligned θ).blank cm S z |>.shows (i := ()) (t := 0) e)

theorem gain_shows (θ cm) {z} (hz : z ∈ o.Ω) (he : (a.view o θ).gain cm z ≠ 0) :
    (a.slip o θ).Shows cm Finset.univ z.1 := by
  rw [h.gain θ cm hz, ← o.frame_gain] at he
  by_contra e
  exact he (((h.prism θ cm).gain_color hz).shows (i := ()) (t := 0) e)

/-- Accent of the generator at proper subsets. -/
theorem gen_color (θ cm ℓ) {S} (hp : Proper S) {z} (hz : z ∈ o.Ω) :
    (a.choir (a.alone o θ)).Sings cm S z.1 (fun _ t =>
      o.gen a.hard ℓ (a.wallet S) (a.play θ cm t, z)) := by
  change (a.choir _).Sings _ _ _ (fun _ t =>
    Clocks.focus a.hard (o.gen a.hard ℓ (a.wallet S)) (a.run θ cm) (t, z))
  rw [← h.plays.frame_gen]
  exact ((h.prism θ cm).lit hp).color none ℓ hz

theorem g_shows (θ cm ℓ S) {z} (hz : z ∈ o.Ω) (he : (a.view o θ).g cm ℓ S z ≠ 0) :
    (a.slip o θ).Shows cm S z.1 := by
  by_cases ef : S = Finset.univ
  · subst S
    rw [full] at he
    exact (he rfl).elim
  rcases Finset.eq_empty_or_nonempty S with rfl | hs
  · exact .empty
  dsimp only [view] at he; rw [ite_eq_right ef] at he
  by_contra e
  exact he ((h.gen_color θ cm ℓ ⟨hs, ef⟩ hz).shows (i := ()) (t := 0) e)

end First

/-! ## Bare and gain -/

section

variable (a o)

/-- Before averaging in the mask clock. -/
abbrev raw := o.trail ∅ a.bill
abbrev fee := o.gain a.hard a.bill

/-- Bare and gain, after averaging in the mask clock. -/
def bare := Clocks.before (Iio a.tile) (a.raw o)
def bright := Clocks.before (Iio a.tile) (a.fee o)

end

namespace First

variable (h : a.First o)
include h

section
omit [SolverTheory]

theorem raw_free : Clocks.Free (Iic a.hard) (a.raw o) := by
  intro b hb
  have he : b = a.hard := by
    by_contra hh
    have : b ∈ Iio a.hard := lt_of_le_of_ne hb hh
    rwa [h.first] at this
  subst b
  unfold raw
  rw [h.plays.blank h.toHolds.ne]
  intro θ z x
  have he := ((a.loop none).upper_strip h.toHolds le_rfl).skip
  exact congrArg (formLinear x.2) (he θ z x.1)

omit [Finite ρ] [Score.Theory] [ArcTheory] [SpotTheory] [Stave.ShadeTheory] [RawTheory]
  [FourierTheory] in
theorem fee_free : Clocks.Free (Iic a.hard) (a.fee o) := h.plays.gain_free _ _

theorem raw (θ cm) :
    freeze (a.raw o) (a.run θ cm) = (a.coupon o θ).ham cm Finset.univ := by
  funext z
  rw [h.toHolds.ham_eq]
  refine (h.raw_free a.hard (le_refl a.hard) _ 0 _).symm.trans ?_
  unfold Single.raw; rw [h.plays.blank h.toHolds.ne]; rfl

theorem bare_eq : a.bare o = Clocks.mean a.mask (a.raw o) := by
  unfold Single.bare
  have e : Iio a.tile = _ := a.seat.mask_tile.symm
  have e' : Iio a.mask = _ := a.seat.hard_mask.symm
  rw [e, Clocks.before_Iic, e']
  exact congrArg _ h.raw_free.before_eq

omit [Finite ρ] [Score.Theory] [ArcTheory] [SpotTheory] [Stave.ShadeTheory] [RawTheory]
  [FourierTheory] in
theorem bright_eq : a.bright o = Clocks.mean a.mask (a.fee o) := by
  unfold Single.bright
  have e : Iio a.tile = _ := a.seat.mask_tile.symm
  have e' : Iio a.mask = _ := a.seat.hard_mask.symm
  rw [e, Clocks.before_Iic, e']
  exact congrArg _ h.fee_free.before_eq

theorem bare (θ) :
    freeze (a.bare o) θ = (a.coupon o θ).bare := by
  rw [h.bare_eq, ← Clocks.mean_focus]
  funext z
  refine Clock.mean_congr fun r => ?_
  rw [← h.raw, run_eq]
  rfl

end

theorem bright (θ) :
    EqOn (freeze (a.bright o) θ) (a.view o θ).mean o.Ω := by
  rw [h.bright_eq, ← Clocks.mean_focus]
  intro z hz
  refine Clock.mean_congr fun r => ?_
  rw [h.gain θ _ hz, run_eq]
  rfl

/-- After hard averaging. -/
theorem trail (θ) {z} (hz : z ∈ o.Ω) :
    o.trail (Iic a.hard) a.bill (θ, z) =
      a.raw o (θ, z) + a.fee o (θ, z) -
      trace (o.pilot a.hard θ).device.M (freeze (a.fee o) θ) z * Score.Q o.ink.lead z := by
  let r := o.frameRay a.hard θ
  have step : r.Isolated o.Ω a.bill ∧ r.Ready o.Ω a.bill := by
    unfold r; rw [← a.run_self θ]
    exact ⟨(h.prism θ _).isolated () Finset.univ, (h.prism θ _).session ()⟩
  have gain : r.gain a.bill = freeze (a.fee o) θ := o.frame_gain ..
  rw [o.trail_step, h.first, (h.raw_free _ (le_refl a.hard)).mean_eq]
  change _ + (r.turn _ _ - r.A _ _) = _
  rw [step.1.turn step.2 hz, gain, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  change a.raw o (θ, z) + (r.A a.bill z + a.fee o (θ, z) -
    trace (o.pilot a.hard θ).device.M (freeze (a.fee o) θ) z * Score.Q o.ink.lead z -
      r.A a.bill z) = _
  abel

end First

namespace Opening

omit [Finite σ] [Chief] [Finite ρ] [Score.Theory] [ArcTheory] [SpotTheory]
  [Stave.ShadeTheory] [RawTheory] [FourierTheory] [SolverTheory] in
private theorem chord (a : Single s t σ) (f : Family t σ β ρ I) {p : I → GO t.key} {z}
    (he : ∀ cm, ∑ i, f.weight i * p i (a.run (f.θ i) cm, z) = 0) :
    ∑ i, f.weight i * Clocks.mean a.mask (p i) (f.θ i, z) = 0 := by
  let g i : OP (t.key a.mask) := f.weight i • Clocks.focus a.mask (p i) (f.θ i)
  have eq (i) : f.weight i * Clocks.mean a.mask (p i) (f.θ i, z) = Clock.mean (g i) z :=
    (Clock.mean_map (fun _ => LinearMap.mulLeft K (f.weight i))
      (Clocks.focus a.mask (p i) (f.θ i)) z).symm
  simp_rw [eq]
  rw [← Finset.sum_apply, ← Clock.mean_sum]
  refine (Clock.mean_congr (g := 0) (y := z) ?_).trans (congrFun Clock.mean_zero z)
  intro t
  rw [Finset.sum_apply]
  change Clock (Fin 1) at t
  have k := he (t 0)
  simp only [run_eq] at k
  exact k

variable [Nonempty I] {U} (h : a.Opening f U)
include h

omit [SolverTheory] in
theorem bare (z) :
    ∑ i, f.weight i * a.bare (f.o i) (f.θ i, z) = 0 := by
  simp_rw [(h.showFirst _).bare_eq]
  refine chord a f fun cm => ?_
  refine Eq.trans ?_ ((h.toAligned.blank cm Finset.univ z).chord (Finset.mem_univ _) 0)
  refine Finset.sum_congr rfl fun i _ => congrArg (f.weight i * ·) ?_
  change freeze _ _ z = _
  rw [(h.showFirst i).raw, (h.holds i).ham_eq]
  rfl

theorem bright {z} (hz : z ∈ U) :
    ∑ i, f.weight i * a.bright (f.o i) (f.θ i, z) = 0 := by
  simp_rw [(h.showFirst _).bright_eq]
  refine chord a f fun cm => ?_
  refine Eq.trans ?_ (((h.prism cm).gain_color hz).chord (Finset.mem_univ _) 0)
  refine Finset.sum_congr rfl fun i _ => congrArg (f.weight i * ·) ?_
  exact congrFun ((f.o i).frame_gain a.hard _ _).symm z

end Opening

/-! ## After hard

For all the subsequent steps, the smaller active degrees
exclude the proper wallets. This makes the full wallet
an atom, and there are no further corrections.
-/

def Cold (a : Single s t σ) (m) :=
  a.purse.Legal m ∧ ∀ S, m = a.wallet S → ¬ Proper S

section
omit [Finite σ] [Chief] [Finite ρ] [Score.Theory] [ArcTheory] [SpotTheory]
  [Stave.ShadeTheory] [RawTheory] [FourierTheory] [SolverTheory]

variable {p q : MI σ}

theorem Cold.blocks (hp : a.Cold p) (h : a.purse.Sound) (hq : a.purse.Legal q)
    {S} (e : p+q = a.wallet S) : p = 0 ∨ q = 0 := by
  obtain ⟨T, ht, rfl, rfl⟩ := h.split hp.1 hq e
  rcases Finset.eq_empty_or_nonempty T with rfl|hne
  · exact .inl a.purse.wallet_empty
  · have : T = Finset.univ := by_contra fun hi => hp.2 T rfl ⟨hne, hi⟩
    rw [this]
    exact .inr (h.wallet_eq_zero.mpr
      (Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)))

theorem Cold.add (hp : a.Cold p) (h : a.purse.Sound) (hq : a.Cold q) :
    a.Cold (p+q) := by
  refine ⟨hp.1.add hq.1, fun S e => ?_⟩
  rcases hp.blocks h hq.1 e with rfl|rfl
  · exact hq.2 S ((zero_add q).symm.trans e)
  · exact hp.2 S ((add_zero p).symm.trans e)

end

def Cooled (a : Single s t σ) (o : Offer t σ β ρ) (u : Set t.Note) :=
  ∀ m, m ≤ a.bill → ¬ a.Cold m → EqOn (o.ham u m) 0 (over o.Ω)

namespace First

variable (h : a.First o)
include h

omit [SpotTheory] [Stave.ShadeTheory] [RawTheory] [FourierTheory] in
theorem readyRay (b θ) : (o.frameRay b θ).Ready o.Ω a.bill :=
  h.plays.frame_ready h.painted b θ h.member

theorem firstCold : a.Cooled o (Iic a.hard) := by
  intro m hm hc
  rintro ⟨θ, z⟩ hz
  rw [o.turn, ← a.run_self θ]
  let cm := θ a.mask 0
  have p := h.prism θ cm
  by_cases hl : a.purse.Legal m
  · have : ¬ ∀ S, m = a.wallet S → ¬ Proper S := fun hi => hc ⟨hl, hi⟩
    push Not at this
    obtain ⟨S, rfl, hp⟩ := this
    exact p.turn_nil hp () hz
  · exact (p.dormant () hm hl).turn hz

omit [SpotTheory] [Stave.ShadeTheory] [RawTheory] [FourierTheory] in
private theorem dormant {b} (hu : a.Cooled o (Iio b)) (θ)
    {m} (hm : m ≤ a.bill) (hc : ¬ a.Cold m) :
    (o.frameRay b θ).Dormant o.Ω m :=
  (h.readyRay b θ).dormant
    (fun _ _ hp hq _ => Cold.add hp h.toHolds.sound hq)
    (fun m hm hc _ hz => hu m hm hc hz) hm hc

theorem cooled {u} (hu : IsLowerSet u) (hu' : a.hard ∈ u) : a.Cooled o u := by
  induction u, hu using Clocks.cutInduction with
  | empty => exact hu'.elim
  | step b ih =>
    rcases (show a.hard ≤ b from hu').eq_or_lt with e|hb
    · subst b; exact h.firstCold
    intro m hm hc
    rintro ⟨θ, z⟩ hz
    rw [o.turn]
    exact (h.dormant (ih hb) θ hm hc).turn hz

theorem atom {b} (hb : a.hard < b) (θ) :
    (o.frameRay b θ).Atom o.Ω a.bill := by
  intro p q hp hq e
  have hu := h.cooled (isLowerSet_Iio b) hb
  by_cases h₁ : a.Cold p
  · exact .inr (h.dormant hu θ (le_add_self.trans e.le) (fun h₂ =>
      (h₁.blocks h.toHolds.sound h₂.1 e).elim hp hq))
  · exact .inl (h.dormant hu θ (le_self_add.trans e.le) h₁)

theorem later {b} (hb : a.hard < b) :
    EqOn (o.trail (Iic b) a.bill) (Clocks.mean b (o.trail (Iio b) a.bill)) (over o.Ω) := by
  rintro ⟨θ, z⟩ hz
  have hz' : z ∈ o.Ω := hz
  rw [o.trail_step, (h.atom hb θ).turn (h.readyRay b θ) hz', sub_self, add_zero]

end First
end Single
end VM
end

/-! ## The gain trace -/

namespace VM
open ZoomCalc Pen Avg Set

variable [Zoom] {s : Staff} {t : Tune} {σ β ρ I : Type}

/-- Trace, shifts frozen. -/
def tax (M : Fin 4 → Fin 4 → OH) (f : GO t.key) : GO t.key :=
  fun z => trace M (freeze f z.1) z.2

section

variable {w : ℝ} {Ω : Port} (a : t.Note)

theorem tax_eq (M) (f : GO t.key) :
    tax M f = inert (fun _ => (8:KC)⁻¹) *
      ∑ i, ∑ j, inert (M i j) * dp i (dp j f) := by
  funext ⟨θ, z⟩
  simp only [Pi.mul_apply, Finset.sum_apply]
  rfl

theorem mean_factor (f : OH) (g : GO t.key) :
    Clocks.mean a (inert f * g) = inert f * Clocks.mean a g :=
  Clocks.mean_map (l := inert fun z => LinearMap.mulLeft K (f z))
    (fun _ _ _ => rfl) g

theorem hol_freeze {f : GO t.key} (hf : Well w (over Ω) f) {z} (hz : z ∈ Ω)
    (θ : Clocks t.key) :
    Hol (freeze f θ) (disc w z) :=
  (hf.hol (θ, z) hz).comp (.pair (.const θ) .id) (fun _ hy => by
    rw [disc_prod]; exact ⟨by simp, hy⟩)

variable [IntegrationTheory]

theorem dp_mean {f : GO t.key} (hf : Well w (over Ω) f) (hw : Wide w Ω) (j) :
    EqOn (dp j (Clocks.mean a f)) (Clocks.mean a (dp j f)) (over Ω) := by
  rintro ⟨θ, z⟩ hz
  let F y c := f (Function.update θ a c, y)
  have hi {y} (hy : y ∈ Ω) : LiftsOn (F y) unitZ.set := by
    have hk : LiftsOn (Function.update θ a) unitZ.set := by
      refine LiftsOn.pi fun b => ?_
      by_cases e : b=a
      · subst b
        simp only [Function.update_self]
        exact .id
      · simp only [Function.update_of_ne e]
        exact .const _
    exact hf.lifts.comp (hk.pair (.const y)) (fun _ _ => hy)
  exact (hasDifZ_integralZ_finite_hol (μ := unitZ) (f := F)
    (fun _ _ => hol_freeze (z := z) hf hz _) (fun _ hy => hi (hw z hz hy))
    ⟨_, Subset.refl _⟩ (0, Pi.single j 1)).difZ

theorem tax_mean {f : GO t.key} (hf : Well w (over Ω) f)
    (hg : ∀ j, Well w (over Ω) (dp j f)) (hw : Wide w Ω) (M) :
    EqOn (tax M (Clocks.mean a f)) (Clocks.mean a (tax M f)) (over Ω) := by
  rw [tax_eq, tax_eq]
  simp only [Clocks.mean_sum, mean_factor]
  rintro ⟨θ, z⟩ hz
  simp only [Pi.mul_apply, Finset.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans ?_ (dp_mean a (hg j) hw i hz)))
  exact congrFun (OpticK.dp_congr (((Ray.Open.wide hw) z hz).mono
    (fun _ hy => dp_mean a hf hw j hy))) i

end

namespace Session
variable (o : Session t σ β ρ)

/-- Same session at another case. -/
def visit (b) := { o with b }

abbrev optical := o.H.opt (o.G ∅)

variable [Finite σ] [Finite ρ] [Score.Theory]
namespace Plays

variable {o} (h : o.Plays)
include h

theorem masterO : o.optical.Master :=
  h.correct.armed.master

theorem wideO : Wide o.H.ow o.Ω := h.masterO.wide o.b

theorem sumO {m} (hm : m ∈ o.D) {s : Finset I} {f : I → Score.Cases β ρ → GO t.key}
    (hf : ∀ j ∈ s, o.optical.G m (f j)) :
    o.optical.G m (fun b => ∑ j ∈ s, f j b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; exact h.masterO.zero hm
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact h.masterO.add hm (hf j (Finset.mem_insert_self ..))
      (ih fun _ hk => hf _ (Finset.mem_insert_of_mem hk))

variable [SolverTheory]

theorem gen (a ℓ) {m} (hm : m ∈ o.D) :
    o.optical.G m (fun b => (o.visit b).gen a ℓ m) :=
  h.average.gen a ℓ m hm

theorem gain (a) {m} (hm : m ∈ o.D) :
    o.optical.G m (fun b => (o.visit b).gain a m) :=
  h.sumO hm fun ℓ _ => h.average.flux a ℓ m hm

theorem well_gain (a) {m} (hm : m ∈ o.D) :
    Well o.H.ow (over o.Ω) (o.gain a m) :=
  h.masterO.well hm (h.gain a hm) o.b

theorem well_dp_gain (a) {m} (hm : m ∈ o.D) (j) :
    Well o.H.ow (over o.Ω) (dp j (o.gain a m)) :=
  h.masterO.well hm (h.masterO.deriv_p hm (h.gain a hm) j) o.b

end Plays
end Session

variable [Chief] [Finite σ] [Finite ρ] [Score.Theory] [ArcTheory] [SpotTheory]
  [Stave.ShadeTheory] [RawTheory] [FourierTheory] [SolverTheory]

namespace Single.First

variable {a : Single s t σ} {o : Offer t σ β ρ}
variable (h : a.First o)
include h

variable [IntegrationTheory]

/-- The through-mask optical formula. -/
theorem trace_eq {M} (hm : ∀ θ, (o.pilot a.hard θ).device.M = M) :
    EqOn (o.trail (Iio a.tile) a.bill)
      (a.bare o + a.bright o - inert (Score.Q o.ink.lead) * tax M (a.bright o)) (over o.Ω) := by
  have e : EqOn (o.trail (Iio a.mask) a.bill)
      (a.raw o + a.fee o - inert (Score.Q o.ink.lead) * tax M (a.fee o)) (over o.Ω) := by
    rintro ⟨θ, z⟩ hz
    rw [show Iio a.mask = _ from a.seat.hard_mask.symm, h.trail θ hz, hm, mul_comm]
    rfl
  have et := tax_mean a.mask (f := a.fee o)
    (h.plays.well_gain _ h.member) (h.plays.well_dp_gain _ h.member) h.plays.wideO M
  have e' : EqOn (Clocks.mean a.mask (o.trail (Iio a.mask) a.bill))
      (Clocks.mean a.mask (a.raw o + a.fee o - inert (Score.Q o.ink.lead) * tax M (a.fee o)))
      (over o.Ω) :=
    fun _ hz => Clocks.mean_congr fun _ => e hz
  rw [show Iio a.tile = _ from a.seat.mask_tile.symm, h.bare_eq, h.bright_eq]
  refine (h.later a.seat.hard_lt_mask).trans (e'.trans ?_)
  intro z hz
  rw [Clocks.mean_sub, Clocks.mean_add, mean_factor]
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [et hz]

end Single.First

namespace Single.Opening
variable [Fintype I] [Nonempty I] {U : Port} {a : Single s t σ} {f : Family t σ β ρ I}
variable (h : a.Opening f U) (cm : K)
include h

theorem after_color {z} (hz : z ∈ U) :
    (a.choir f).Sings cm Finset.univ z.1 (fun i _ =>
      (f.o i).trail (Iic a.hard) a.bill (a.run (f.θ i) cm, z)) := by
  let l : I := Classical.ofNonempty
  let c := a.choir f
  let gs (i : I) := freeze (a.fee (f.o i)) (a.run (f.θ i) cm)
  have op : Ray.Open U := ((h.prism cm).session l).domain
  let Plays (p : I → OH) :=
    ∀ z ∈ U, c.Sings cm Finset.univ z.1 (fun i _ => p i z)
  have song : Plays gs := by
    intro x hx
    have e : gs = fun i => (a.rays (f.o i) (f.θ i) cm).gain a.bill :=
      funext fun i => ((f.o i).frame_gain ..).symm
    rw [e]
    exact (h.prism cm).gain_color hx
  have hol (i) (x) (hx : x ∈ U) : HolAt (gs i) x :=
    ⟨_, hol_freeze ((h.holds i).plays.well_gain _ (h.holds i).member)
      (by rwa [h.zone i]) _⟩
  have dp {p} (hp : Plays p) (hg : ∀ i x, x ∈ U → HolAt (p i) x) (j) :
      Plays (fun i x => OpticK.dp (p i) x j) := by
    intro x hx
    have ht : Filter.Tendsto Prod.fst (nhdsZ x) (nhdsZ x.1) := by
      intro u hu
      obtain ⟨r, hr⟩ := mem_nhdsZ.mp hu
      exact mem_nhdsZ.mpr ⟨r, fun _ he => hr (High.fst he)⟩
    exact Choir.Sings.dif (c := c) (h.prism cm).ready ht
      ((op _ hx).mono fun _ hy => hp _ hy) (fun i _ => (hg i x hx).hasDifZ _)
  have tr M : Plays (fun i => trace M (gs i)) := by
    intro x hx
    exact (Choir.Sings.sum fun i _ => Choir.Sings.sum fun j _ =>
      (dp (dp song hol j) (fun k x hx => holAt_pi_iff.mp
        (OpticK.holAt_dp (hol k x hx)) j) i _ hx).smul (M i j x)).smul _
  have hx (i) : z ∈ (f.o i).Ω := by rwa [h.zone i]
  have hr : c.Sings cm Finset.univ z.1
      (fun i _ => a.raw (f.o i) (a.run (f.θ i) cm, z)) := by
    have e : (fun i (_ : Hard) => a.raw (f.o i) (a.run (f.θ i) cm, z)) =
        (fun i t => (f.o i).blank a.bill a.bill (a.play (f.θ i) cm t, z)) := by
      funext i t
      refine ((h.showFirst i).raw_free _ (le_refl a.hard) _ t _).symm.trans ?_
      unfold raw; rw [(h.holds i).plays.blank (h.holds i).ne]
    rw [e]
    exact h.toAligned.blank cm Finset.univ z
  simp_rw [(h.showFirst _).trail _ (hx _), h.toAligned.pilot cm,
    (h.holds _).venue, mul_comm _ (Score.Q a.l.venue z)]
  exact (hr.add (song _ hz)).sub ((tr _ _ hz).smul _)

theorem trail {z} (hz : z ∈ U) :
    ∑ i, f.weight i * (f.o i).trail (Iio a.tile) a.bill (f.θ i, z) = 0 := by
  have e (i) : (f.θ i, z) ∈ over (f.o i).Ω := by rw [h.zone i]; exact hz
  simp_rw [show Iio a.tile = _ from a.seat.mask_tile.symm,
    (h.showFirst _).later a.seat.hard_lt_mask (e _),
    show Iio a.seat.mask = _ from a.seat.hard_mask.symm]
  exact chord a f (fun t => (h.after_color t hz).chord (Finset.mem_univ _) 0)

end Single.Opening

theorem Single.First.covered {a : Single s t σ} {o : Offer t σ β ρ}
    (h : a.First o) {θ z} (hz : z ∈ o.Ω)
    (hne : o.trail (Iio a.tile) a.bill (θ, z) ≠ 0) :
    (a.slip o θ).covered z.1 := by
  by_contra hc
  apply hne
  rw [show Iio a.tile = _ from a.seat.mask_tile.symm,
    h.later a.seat.hard_lt_mask (show (θ, z) ∈ over o.Ω from hz),
    show Iio a.seat.mask = _ from a.seat.hard_mask.symm]
  refine (Clocks.mean_congr (f := 0) (x := z) ?_).trans (congrFun (Clocks.mean_zero _) _)
  intro t
  rw [← a.run_eq θ t]
  exact ((h.opening θ).after_color (t 0) hz).shows (i := ()) (t := 0)
    (fun he => hc (he.covered (Finset.mem_univ _)))

end VM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
