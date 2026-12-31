module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Branch expansions

On a regular region the metric coefficients are to be sums of
waves. Each wave is a slow amplitude times a carrier. We only
expose the *leading value* of the amplitude, but demand the fit
itself to higher precision: this is important under stationary
phase.

`Pit`: setting (region and carrier data)
`Pit.Acts`: a successful fit with given leading values

Here we prove the closure properties of `Acts`, including for
disjoint multiplication (combine branch assignments) and
normalized differentiation (multiplies by momentum).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

variable {D : Set X4} {X : X4} {r s : ℝ} {f g : X4 → KC}

/-- Regularity throughout a region. -/
structure Rated (D : Set X4) (w : ℝ) (f : X4 → KC) : Prop where
  lifts : LiftsOn f D
  hol (X : X4) : X ∈ D → Hol f (disc w X)

/-- Regularity plus budget zero. -/
structure Fit (D : Set X4) (w : ℝ) (f : X4 → KC) : Prop extends Rated D w f where
  price (X : X4) : X ∈ D → Price 0 (f X)

/-- Throughout this width. -/
def Stays (D : Set X4) (r : ℝ) : Prop :=
  ∀ X ∈ D, disc r X ⊆ D

theorem Stays.mono (h : Stays D r) (hrs : r ≤ s) : Stays D s :=
  fun X hX => (disc_anti hrs).trans (h X hX)

namespace Rated

theorem const (c : KC) : Rated D r (fun _ => c) :=
  ⟨.const _, fun _ _ => .const _⟩

theorem neg (hf : Rated D r f) : Rated D r (fun X => -f X) :=
  ⟨hf.lifts.neg, fun X h => (hf.hol X h).neg⟩

theorem add (hf : Rated D r f) (hg : Rated D r g) : Rated D r (fun X => f X + g X) :=
  ⟨hf.lifts.add hg.lifts, fun X h => (hf.hol X h).add (hg.hol X h)⟩

theorem sub (hf : Rated D r f) (hg : Rated D r g) : Rated D r (fun X => f X - g X) :=
  ⟨hf.lifts.sub hg.lifts, fun X h => (hf.hol X h).sub (hg.hol X h)⟩

theorem mul (hf : Rated D r f) (hg : Rated D r g) : Rated D r (fun X => f X * g X) :=
  ⟨hf.lifts.mul hg.lifts, fun X h => (hf.hol X h).mul (hg.hol X h)⟩

theorem sum {ι : Type} {u : Finset ι} {m : ι → X4 → KC}
    (h : ∀ i ∈ u, Rated D r (m i)) : Rated D r (fun X => ∑ i ∈ u, m i X) :=
  ⟨.sum (fun i hi => (h i hi).lifts), fun X hX => .sum fun i hi => (h i hi).hol X hX⟩

theorem mono (hf : Rated D r f) (hrs : r ≤ s) : Rated D s f :=
  ⟨hf.lifts, fun X h => (hf.hol X h).mono (disc_anti hrs)⟩

theorem holAt (hf : Rated D r f) (hX : X ∈ D) : HolAt f X := ⟨_, hf.hol X hX⟩

theorem screen (hf : Rated D r f) (hd : disc 0 X ⊆ D) : WF.Screen r f X :=
  ⟨hf.lifts.mono hd, fun Y hY => hf.hol Y (hd hY)⟩

theorem congr (hf : Rated D r f) (hd : Stays D r) (e : Set.EqOn f g D) :
    Rated D r g :=
  ⟨hf.lifts.congr e, fun X h => (hf.hol X h).congr (e.mono (hd X h))⟩

theorem dif [ArcTheory] [TransferTheory] [FilterTheory]
    (hf : Rated D r f) (hd : Stays D r) (v : X4) :
    Rated D r (fun X => difZ f X v) :=
  ⟨(hf.lifts.difZ_local (fun X h => ⟨hd X h, hf.hol X h⟩)).comp
    (f := fun X => (X,v)) (.pair .id (.const _)) (fun _ h => ⟨h, trivial⟩),
    fun X h => (hf.hol X h).hol_difZ_const (.disc ..) v⟩

end Rated

namespace Fit

theorem const {c : KC} (hc : Price 0 c) : Fit D r (fun _ => c) :=
  ⟨.const _, fun _ _ => hc⟩

theorem neg (hf : Fit D r f) : Fit D r (fun X => -f X) :=
  ⟨hf.toRated.neg, fun X h => (hf.price X h).neg⟩

theorem add (hf : Fit D r f) (hg : Fit D r g) : Fit D r (fun X => f X + g X) :=
  ⟨hf.toRated.add hg.toRated, fun X h => (hf.price X h).add (hg.price X h)⟩

theorem sub (hf : Fit D r f) (hg : Fit D r g) : Fit D r (fun X => f X - g X) :=
  ⟨hf.toRated.sub hg.toRated, fun X h => (hf.price X h).sub (hg.price X h)⟩

theorem mul (hf : Fit D r f) (hg : Fit D r g) : Fit D r (fun X => f X * g X) :=
  ⟨hf.toRated.mul hg.toRated, fun X h => by simpa only [add_zero] using (hf.price X h).mul (hg.price X h)⟩

theorem sum {ι : Type} {u : Finset ι} {m : ι → X4 → KC}
    (h : ∀ i ∈ u, Fit D r (m i)) : Fit D r (fun X => ∑ i ∈ u, m i X) :=
  ⟨.sum (fun i hi => (h i hi).toRated), fun X hX => .sum fun i hi => (h i hi).price X hX⟩

theorem mono (hf : Fit D r f) (hrs : r ≤ s) : Fit D s f :=
  ⟨hf.toRated.mono hrs, hf.price⟩

theorem congr (hf : Fit D r f) (hd : Stays D r) (e : Set.EqOn f g D) : Fit D r g :=
  ⟨hf.toRated.congr hd e, fun X h => (e h).symm ▸ hf.price X h⟩

theorem inv [ArcTheory] (hf : Fit D r f) (hd : Stays D r)
    (hl : ∀ X ∈ D, Low 0 (f X)) :
    Fit D r (fun X => (f X)⁻¹) where
  lifts := hf.lifts.inv (fun X h => (hl X h).ne_zero)
  hol X h := (hf.hol X h).inv fun Y hY =>
    ⟨hf.price Y (hd X h hY), hl Y (hd X h hY)⟩
  price X h := by simpa only [neg_zero] using (hl X h).inv

end Fit

/-- Regularity of one phase, unscaled (gradient is the
normalized momentum). -/
structure Cue (D : Set X4) (r : ℝ) (θ : X4 → K) (k : X4 → X4) : Prop where
  θ_lifts : LiftsOn θ D
  θ_hol (X : X4) : X ∈ D → Hol θ (disc r X)
  k_lifts : LiftsOn k D
  k_hol (X : X4) : X ∈ D → Hol k (disc r X)
  k_price (X : X4) : X ∈ D → Price 0 (k X)
  dif (X : X4) : X ∈ D → ∀ v, HasDifZ θ X v (k X ⬝ᵥ v)

namespace Cue

variable {θ : X4 → K} {k : X4 → X4}

theorem sum {ι : Type} {u : Finset ι} {t : ι → X4 → K} {p : ι → X4 → X4}
    (h : ∀ i ∈ u, Cue D r (t i) (p i)) :
    Cue D r (fun X => ∑ i ∈ u, t i X) (fun X => ∑ i ∈ u, p i X) where
  θ_lifts := .sum fun i hi => (h i hi).θ_lifts
  k_lifts := .sum fun i hi => (h i hi).k_lifts
  θ_hol X hX := .sum fun i hi => (h i hi).θ_hol X hX
  k_hol X hX := .sum fun i hi => (h i hi).k_hol X hX
  k_price X hX := .sum fun i hi => (h i hi).k_price X hX
  dif X hX v := by
    rw [sum_dotProduct]
    exact .sum fun i hi => (h i hi).dif X hX v

theorem coord (h : Cue D r θ k) (j : Fin 4) : Fit D r (fun X => ↑(k X j)) where
  lifts := (h.k_lifts.apply j).ofK
  hol X hX _ ha hd := ((h.k_hol X hX ha hd).apply j).ofK
  price X hX := ((h.k_price X hX).apply j).ofK

theorem carrier [ArcTheory] [ElemTheory] (h : Cue D r θ k)
    (hd : Stays D s) (hrs : r ≤ s) :
    Fit D s (fun X => KC.phase (mon (-s) * θ X)) where
  lifts := ((LiftsOn.const _).mul h.θ_lifts).phase
  price _ _ := by zprice []
  hol X hX := by
    have ha := (h.θ_hol X hX).mono (disc_anti hrs)
    refine (hol_phase (mon (-s) * θ X)).comp ((Hol.const _).mul ha) ?_
    intro Y hY
    have inc : High (0+s) (θ Y - θ X) := by
      refine ha.high_sub_of_difZ ?_ hY mem_disc_self hY
      intro U hU v hv
      rw [(h.dif U (hd X hX hU) v).difZ]
      zprice [h.k_price U (hd X hX hU), hv]
    rw [mem_disc, ← mul_sub]
    simpa only [zero_add, neg_add_cancel] using (Price.mon (-s)).mul_high inc

end Cue

structure Pit (ι : Type) where
  D : Set X4
  stays : Stays D 0
  N : ℝ
  pos : 0 < N
  phase : ι → Bool → X4 → K
  momentum : ι → Bool → X4 → X4
  cue (i : ι) (b : Bool) : Cue D (N * 0.01) (phase i b) (momentum i b)

abbrev Cast (ι : Type) := ι → Bool

variable {ι : Type}

/-- The amplitude may depend only on branches from legs here. -/
def On {Z : Type} (I : Finset ι) (a : Cast ι → Z) : Prop :=
  ∀ σ τ, (∀ i ∈ I, σ i = τ i) → a σ = a τ

/-- Assignments of branches on legs in `I` (fixed on the rest). -/
def pool [Fintype ι] [DecidableEq ι] (I : Finset ι) : Finset (Cast ι) :=
  Finset.univ.filter (fun σ => ∀ i, i ∉ I → σ i = false)

namespace Pit

variable (P : Pit ι) (I : Finset ι) (σ : Cast ι)

abbrev w := P.N * 0.01 -- slow rate

abbrev a := P.N * 0.8 -- leading error

theorem w_pos : 0 < P.w := by unfold w; linarith only [P.pos]
theorem w_le : P.w ≤ P.N := by unfold w; linarith only [P.pos]
theorem a_pos : 0 < P.a := by unfold a; linarith only [P.pos]

def θ (X : X4) : K := ∑ i ∈ I, P.phase i (σ i) X
def k (X : X4) : X4 := ∑ i ∈ I, P.momentum i (σ i) X
def carry (X : X4) : KC := KC.phase (mon (-P.N) * P.θ I σ X)

theorem cue_sum : Cue P.D P.w (P.θ I σ) (P.k I σ) :=
  Cue.sum fun _ _ => P.cue _ _

theorem carry_fit [ArcTheory] [ElemTheory] : Fit P.D P.N (P.carry I σ) :=
  (P.cue_sum I σ).carrier (P.stays.mono P.pos.le) P.w_le

theorem carry_price (X : X4) : Price 0 (P.carry I σ X) := by unfold carry; zprice []

@[simp] theorem carry_empty (X : X4) : P.carry ∅ σ X = 1 := by simp [carry, θ]

theorem carry_union [DecidableEq ι] {I J : Finset ι} (h : Disjoint I J) (X : X4) :
    P.carry (I ∪ J) σ X = P.carry I σ X * P.carry J σ X := by
  unfold carry θ
  rw [Finset.sum_union h, mul_add, KC.phase_add]

theorem carry_on : On I (P.carry I) := by
  intro σ τ h; funext X
  unfold carry θ
  rw [Finset.sum_congr rfl (g := fun i => P.phase i (τ i) X) (fun i hi => by rw [h i hi])]

theorem k_on : On I (P.k I) := by
  intro σ τ h; funext X
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

variable [Fintype ι] [DecidableEq ι]

/-- Trace of amplitudes over assignments, with carriers. -/
def trace (m : Cast ι → X4 → KC) (X : X4) : KC :=
  ∑ τ ∈ pool I, m τ X * P.carry I τ X

/-- Admissible amplitudes. -/
structure Good (m : Cast ι → X4 → KC) : Prop where
  fit (τ : Cast ι) : Fit P.D P.w (m τ)
  loc : On I m

/-- The branch expansion with leading amplitudes `u`. -/
structure Acts (f : X4 → KC) (u : Cast ι → X4 → KC) : Prop where
  reg : Rated P.D P.N f
  approx : ∃ m, P.Good I m ∧
    (∀ X ∈ P.D, Price (P.a+P.a) (f X - P.trace I m X)) ∧
    ∀ τ X, X ∈ P.D → Price P.a (m τ X - u τ X)

theorem trace_price {m : Cast ι → X4 → KC} (h : ∀ τ, Price r (m τ X)) :
    Price r (P.trace I m X) :=
  .sum fun τ _ => by simpa only [add_zero] using (h τ).mul (P.carry_price I τ X)

variable {P I} {u v m n : Cast ι → X4 → KC}

theorem Good.trace_price (hm : P.Good I m) (hX : X ∈ P.D) :
    Price 0 (P.trace I m X) :=
  P.trace_price I fun τ => (hm.fit τ).price X hX

theorem Good.trace_fit [ArcTheory] [ElemTheory] (hm : P.Good I m) :
    Fit P.D P.N (P.trace I m) :=
  .sum fun _ _ => ((hm.fit _).mono P.w_le).mul (P.carry_fit I _)

theorem Good.acts [ArcTheory] [ElemTheory] (hm : P.Good I m) :
    P.Acts I (P.trace I m) m :=
  ⟨hm.trace_fit.toRated, m, hm, fun _ _ => by rw [sub_self]; exact .zero,
    fun _ _ _ => by rw [sub_self]; exact .zero⟩

namespace Acts

theorem price (h : P.Acts I f u) (hX : X ∈ P.D) : Price 0 (f X) := by
  obtain ⟨m, hm, e, -⟩ := h.approx
  simpa only [sub_add_cancel] using
    ((e X hX).mono (add_nonneg P.a_pos.le P.a_pos.le)).add (hm.trace_price hX)

theorem lead_price (h : P.Acts I f u) (hX : X ∈ P.D) : Price 0 (u σ X) := by
  obtain ⟨m, hm, -, e⟩ := h.approx
  simpa only [sub_add_cancel] using
    ((e σ X hX).sub_symm.mono P.a_pos.le).add ((hm.fit σ).price X hX)

theorem tweak (h : P.Acts I f u)
    (e : ∀ τ X, X ∈ P.D → Price P.a (u τ X - v τ X)) :
    P.Acts I f v := by
  obtain ⟨m, hm, a, b⟩ := h.approx
  exact ⟨h.reg, m, hm, a, fun τ X hX => (b τ X hX).sub_trans (e τ X hX)⟩

theorem adjust (h : P.Acts I f u) (hg : Rated P.D P.N g)
    (e : ∀ X ∈ P.D, Price (P.a+P.a) (g X - f X)) :
    P.Acts I g u := by
  obtain ⟨m, hm, a, b⟩ := h.approx
  exact ⟨hg, m, hm, fun X hX => (e X hX).sub_trans (a X hX), b⟩

theorem congr (h : P.Acts I f u)
    (ef : ∀ X ∈ P.D, f X = g X)
    (eu : ∀ τ X, X ∈ P.D → u τ X = v τ X) : P.Acts I g v := by
  refine (h.adjust (h.reg.congr (P.stays.mono P.pos.le) (fun X => ef X)) ?_).tweak ?_
  · intro X hx
    rw [ef X hx, sub_self]; exact .zero
  · intro τ X hx
    rw [eu τ X hx, sub_self]; exact .zero

theorem trace_sub (h : P.Acts I f u) (hX : X ∈ P.D) :
    Price P.a (f X - P.trace I u X) := by
  obtain ⟨m, hm, e, e'⟩ := h.approx
  refine ((e X hX).mono (le_add_of_nonneg_right P.a_pos.le)).sub_trans ?_
  simpa only [trace, sub_mul, Finset.sum_sub_distrib] using
    P.trace_price (m := fun τ X => m τ X - u τ X) I (fun τ => e' τ X hX)

theorem zero : P.Acts I (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨.const _, fun _ _ => 0, ⟨fun _ => .const .zero, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro _ _; simp only [trace, zero_mul, Finset.sum_const_zero, sub_self]; exact .zero
  · intro _ _ _; rw [sub_self]; exact .zero

omit [Zoom] in
theorem pool_empty : pool (∅ : Finset ι) = {fun _ => false} := by
  ext τ
  simp [pool, funext_iff]

theorem slow (h : Fit P.D P.w f) : P.Acts ∅ f (fun _ => f) := by
  refine ⟨h.toRated.mono P.w_le, fun _ => f, ⟨fun _ => h, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro _ _
    simp only [trace, pool_empty, Finset.sum_singleton, carry_empty, mul_one, sub_self]
    exact .zero
  · intro _ _ _; rw [sub_self]; exact .zero

theorem const {c : KC} (hc : Price 0 c) : P.Acts ∅ (fun _ => c) (fun _ _ => c) :=
  slow (.const hc)

theorem add (h : P.Acts I f u) (i : P.Acts I g v) :
    P.Acts I (fun X => f X + g X) (fun τ X => u τ X + v τ X) := by
  obtain ⟨m, hm, e, e'⟩ := h.approx
  obtain ⟨n, hn, d, d'⟩ := i.approx
  refine ⟨h.reg.add i.reg, fun τ X => m τ X + n τ X,
    ⟨fun τ => (hm.fit τ).add (hn.fit τ), ?_⟩, ?_, ?_⟩
  · intro σ τ a; dsimp only
    rw [hm.loc _ _ a, hn.loc _ _ a]
  · intro X hx
    simp only [trace, add_mul, Finset.sum_add_distrib, add_sub_add_comm]
    exact (e X hx).add (d X hx)
  · intro τ X hx
    rw [add_sub_add_comm]
    exact (e' τ X hx).add (d' τ X hx)

end Acts

/-! Multiplication. -/

variable {J : Finset ι}

def crop (I : Finset ι) (τ : Cast ι) : Cast ι :=
  fun i => if i ∈ I then τ i else false

section
omit [Zoom]

theorem pool_mem : σ ∈ pool I ↔ ∀ i, i ∉ I → σ i = false := by simp [pool]

theorem crop_mem : crop I σ ∈ pool I :=
  (pool_mem _).mpr fun _ hi => ite_eq_right hi

omit [Fintype ι] in
theorem crop_on : ∀ i ∈ I, crop I σ i = σ i := fun _ hi => ite_eq_left hi

end

theorem pool_mul {b c : Cast ι → KC} (hb : On I b) (hc : On J c)
    (hd : Disjoint I J) :
    (∑ τ ∈ pool (I ∪ J), b τ * c τ) = (∑ τ ∈ pool I, b τ) * ∑ τ ∈ pool J, c τ := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun τ _ => (crop I τ, crop J τ))
    (fun _ _ => Finset.mem_product.mpr ⟨crop_mem _, crop_mem _⟩) ?_ ?_ ?_
  · intro σ hσ τ hτ e
    funext i
    by_cases hi : i ∈ I ∪ J
    · rcases Finset.mem_union.mp hi with hi|hi
      · simpa [crop, hi] using congrFun (congrArg Prod.fst e) i
      · simpa [crop, hi] using congrFun (congrArg Prod.snd e) i
    rw [(pool_mem _).mp hσ i hi, (pool_mem _).mp hτ i hi]
  · rintro ⟨σ, τ⟩ h
    simp only [Finset.mem_product, pool_mem] at h
    refine ⟨fun i => if i ∈ I then σ i else τ i, ?_, Prod.ext ?_ ?_⟩
    · rw [pool_mem]
      intro i hi
      simp only [Finset.mem_union, not_or] at hi
      rw [ite_eq_right hi.1, h.2 i hi.2]
    · funext i
      by_cases hi : i ∈ I
      · simp [crop,hi]
      · simp [crop,hi,h.1 i hi]
    · funext i
      by_cases hi : i ∈ J
      · simp [crop,hi,show i ∉ I from fun e => Finset.disjoint_left.mp hd e hi]
      · simp [crop,hi,h.2 i hi]
  · intro σ _; dsimp only
    rw [hb _ _ (crop_on _), hc _ _ (crop_on _)]

theorem trace_mul (P : Pit ι) (hm : On I m) (hn : On J n) (hd : Disjoint I J) (X : X4) :
    P.trace (I ∪ J) (fun τ X => m τ X * n τ X) X =
      P.trace I m X * P.trace J n X := by
  unfold trace
  rw [← pool_mul _ _ hd]
  · exact Finset.sum_congr rfl fun _ _ => by rw [P.carry_union _ hd, mul_mul_mul_comm]
  · intro σ τ h; dsimp only
    rw [hm _ _ h, P.carry_on _ _ _ h]
  · intro σ τ h; dsimp only
    rw [hn _ _ h, P.carry_on _ _ _ h]

theorem prod_gap {b c b' c' : KC} (eb : Price r (b - b')) (ec : Price r (c - c'))
    (hb : Price 0 b) (hc : Price 0 c') :
    Price r (b * c - b' * c') := by
  refine Price.sub_trans (b := b * c') ?_ ?_
  · simpa only [mul_sub, zero_add] using hb.mul ec
  · simpa only [sub_mul, add_zero] using eb.mul hc

namespace Acts

theorem mul (h : P.Acts I f u) (i : P.Acts J g v) (hd : Disjoint I J) :
    P.Acts (I ∪ J) (fun X => f X * g X) (fun τ X => u τ X * v τ X) := by
  obtain ⟨m, hm, e, e'⟩ := h.approx
  obtain ⟨n, hn, d, d'⟩ := i.approx
  refine ⟨h.reg.mul i.reg, fun τ X => m τ X * n τ X,
    ⟨fun τ => (hm.fit τ).mul (hn.fit τ), ?_⟩, ?_, ?_⟩
  · intro σ τ a; dsimp only
    rw [hm.loc σ τ (fun _ hj => a _ (Finset.mem_union_left _ hj)),
      hn.loc σ τ (fun _ hj => a _ (Finset.mem_union_right _ hj))]
  · intro X hx
    rw [trace_mul P hm.loc hn.loc hd]
    exact prod_gap (e X hx) (d X hx) (h.price hx) (hn.trace_price hx)
  · exact fun τ X hx => prod_gap (e' τ X hx) (d' τ X hx)
      ((hm.fit τ).price X hx) (i.lead_price τ hx)

theorem mul_left (h : P.Acts ∅ f u) (i : P.Acts I g v) :
    P.Acts I (fun X => f X * g X) (fun τ X => u τ X * v τ X) := by
  simpa only [Finset.empty_union] using h.mul i (Finset.disjoint_empty_left _)

theorem scale (h : P.Acts I f u) {c : KC} (hc : Price 0 c) :
    P.Acts I (fun X => c * f X) (fun τ X => c * u τ X) :=
  (const hc).mul_left h

theorem neg (h : P.Acts I f u) :
    P.Acts I (fun X => -f X) (fun τ X => -u τ X) := by
  simpa only [neg_one_mul] using h.scale (Price.one.neg)

theorem sub (h : P.Acts I f u) (i : P.Acts I g v) :
    P.Acts I (fun X => f X - g X) (fun τ X => u τ X - v τ X) := by
  simpa only [sub_eq_add_neg] using h.add i.neg

end Acts

/-! WKB differentiation. -/

variable (P I)

/-- Normalization per derivative. -/
def step : KC := -KC.I * ↑(mon P.N)

def beat (j : Fin 4) (f : X4 → KC) (X : X4) : KC :=
  P.step * difZ f X (Pi.single j 1)

omit [Fintype ι] [DecidableEq ι] in
theorem step_price : Price P.N P.step := by unfold step; zprice []

section
omit [Fintype ι] [DecidableEq ι]

theorem price_single (j : Fin 4) : Price 0 (Pi.single j 1 : X4) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem beat_carry [ElemTheory] (hX : X ∈ P.D) (j : Fin 4) :
    P.beat j (P.carry I σ) X = ↑(P.k I σ X j) * P.carry I σ X := by
  have e := (((P.cue_sum I σ).dif X hX (Pi.single j 1)).const_smul
    (mon (-P.N))).phase.difZ
  rw [dotProduct_single, mul_one] at e
  simp only [smul_eq_mul] at e
  unfold beat carry step
  rw [e, KC.ofK_mul]
  generalize KC.phase _ = u
  have hm : (↑(mon P.N) : KC) * ↑(mon (-P.N)) = 1 := by
    rw [← KC.ofK_mul, mon_neg, mul_inv_cancel₀ (mon_pos _).ne', KC.ofK_one]
  rw [show -KC.I * ↑(mon P.N) * (u * KC.I * (↑(mon (-P.N)) * ↑(P.k I σ X j))) =
      -(KC.I * KC.I) * (↑(mon P.N) * ↑(mon (-P.N))) * (↑(P.k I σ X j) * u) by ring,
    KC.I_mul_I, neg_neg, hm, mul_one, one_mul]

theorem beat_reg [ArcTheory] [TransferTheory] [FilterTheory] (h : Rated P.D r f)
    (hr : 0 ≤ r) (j) : Rated P.D r (P.beat j f) :=
  (Rated.const _).mul (h.dif (P.stays.mono hr) _)

theorem beat_price [ArcTheory] (h : Rated P.D r f) (hr : 0 ≤ r)
    (e : ∀ X ∈ P.D, Price s (f X)) (j) (hX : X ∈ P.D) :
    Price (P.N + (s + 0 - r)) (P.beat j f X) :=
  P.step_price.mul ((h.hol X hX).price_difZ_disc
    (fun Y hY => e Y (P.stays.mono hr X hX hY)) mem_disc_self (price_single j))

theorem beat_slow [ArcTheory] (h : Fit P.D P.w f) (j) (hX : X ∈ P.D) :
    Price P.a (P.beat j f X) :=
  (P.beat_price h.toRated P.w_pos.le h.price j hX).mono
    (by unfold a w; linarith only [P.pos])

end

def dAmp (j : Fin 4) (m : Cast ι → X4 → KC) (τ : Cast ι) (X : X4) : KC :=
  P.beat j (m τ) X + ↑(P.k I τ X j) * m τ X

variable {P I}

omit [Fintype ι] [DecidableEq ι] in
theorem Good.dAmp [ArcTheory] [TransferTheory] [FilterTheory]
    (hm : P.Good I m) (j) : P.Good I (P.dAmp I j m) where
  fit τ := Fit.add
    ⟨P.beat_reg (hm.fit τ).toRated P.w_pos.le _, fun _ hX =>
      (P.beat_slow (hm.fit τ) _ hX).mono P.a_pos.le⟩
    (((P.cue_sum I τ).coord j).mul (hm.fit τ))
  loc := by
    intro σ τ h; funext X; unfold Pit.dAmp
    rw [hm.loc σ τ h, P.k_on I σ τ h]

variable [ArcTheory] [ElemTheory]

theorem Good.beat_trace (hm : P.Good I m) (j) (hX : X ∈ P.D) :
    P.beat j (P.trace I m) X = P.trace I (P.dAmp I j m) X := by
  have hm' τ := (hm.fit τ).toRated.holAt hX
  have hc τ := (P.carry_fit I τ).toRated.holAt hX
  unfold beat trace
  rw [HolAt.difZ_sum (f := fun X τ => m τ X * P.carry I τ X)
    (fun τ _ => (hm' τ).mul (hc τ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [(hm' τ).difZ_mul (hc τ), mul_add, mul_left_comm P.step (m τ X)]
  have e := P.beat_carry I τ hX j
  unfold beat at e
  rw [e]; unfold Pit.dAmp beat; ring

theorem Acts.beat [TransferTheory] [FilterTheory] (h : P.Acts I f u) (j) :
    P.Acts I (P.beat j f) (fun τ X => ↑(P.k I τ X j) * u τ X) := by
  obtain ⟨m, hm, e, e'⟩ := h.approx
  refine ⟨P.beat_reg h.reg P.pos.le _, _, hm.dAmp j, ?_, ?_⟩
  · intro X hx
    rw [← hm.beat_trace _ hx]
    have hu := h.reg
    have hv := hm.trace_fit.toRated
    have b := P.beat_price (hu.sub hv) P.pos.le e j hx
    unfold Pit.beat at *
    rw [(hu.holAt hx).difZ_sub (hv.holAt hx), mul_sub, add_zero, add_sub_cancel] at b
    exact b
  · intro τ X hx
    unfold dAmp
    rw [add_sub_assoc, ← mul_sub]
    refine (P.beat_slow (hm.fit τ) j hx).add ?_
    simpa only [zero_add] using (((P.cue_sum I τ).coord j).price X hx).mul (e' τ X hx)

end Pit

/-! ### Packet support of the traces -/

section
open Ultra

def clip (l : ℝ) (v : ℂ) := if ‖v‖ < l then v else 0

theorem readable_clip (p : ℝ) (v : Hy ℂ) : ∃ z : KC, Reads z (clip (stepR p) v) := by
  have h : Ev (‖clip (stepR p) v‖ ≤ stepR p) :=
    ((Reads.mon p).ev_pos (mon_pos p)).mono fun hp => by
      unfold clip; split
      · exact le_of_lt ‹_›
      · simpa using hp.le
  have hr : Moderate (clip (stepR p) v).re :=
    moderate_iff.mpr ⟨p, h.mono fun hh => (Complex.abs_re_le_norm _).trans hh⟩
  have hi : Moderate (clip (stepR p) v).im :=
    moderate_iff.mpr ⟨p, h.mono fun hh => (Complex.abs_im_le_norm _).trans hh⟩
  obtain ⟨a, ha⟩ := hr.exists_value
  obtain ⟨b, hb⟩ := hi.exists_value
  exact ⟨KC.mk a b, ha.mk hb⟩

/-- Lift a product: on support of the first factor, a bounded
second factor lifts. -/
theorem lifts_supported {A R : Type} [Reps A R] {U : Set A} {a b : A → KC}
    (ha : Lifts a) (hb : LiftsOn b U) (hc : ∀ t ∈ U, Price r (b t))
    (hs : ∀ t, a t ≠ 0 → t ∈ U) :
    Lifts (fun t => a t * b t) := by
  obtain ⟨p,hp⟩ := exists_lt r
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨fun i => x i * clip (stepR p) (y i), ?_⟩
  intro t ht i hi; dsimp only
  by_cases h : a t = 0
  · obtain ⟨z,hz⟩ := readable_clip p (y i)
    rw [show a t * b t = a t * z by rw [h, zero_mul, zero_mul]]
    exact (hx ht hi).mul hz
  refine (hx ht hi).mul ((hy (hs _ h) hi).congr ?_)
  have hl : (b t).abs < mon p := by zprice +sign [hp, mon_pos p, (hc _ (hs _ h)).norm]
  exact ((hy (hs _ h) hi).norm.ev_lt (.mon p) hl).mono fun hh => (ite_eq_left hh).symm

end

namespace Cue
variable {θ : X4 → K} {k : X4 → X4} {l : X4}

def dot (l : X4) : X4 →ₗ[K] K where
  toFun v := l ⬝ᵥ v
  map_add' := dotProduct_add _
  map_smul' c v := dotProduct_smul c _ v

theorem sub_linear (h : Cue D r θ k) (hl : Price 0 l) :
    Cue D r (fun t => θ t - l ⬝ᵥ t) (fun t => k t - l) where
  θ_lifts := h.θ_lifts.sub (LiftsOn.id.linear (dot l))
  θ_hol X hx := (h.θ_hol X hx).sub (Hol.id.linear (dot l))
  k_lifts := h.k_lifts.sub (.const _)
  k_hol X hx := (h.k_hol X hx).sub (.const _)
  k_price X hx := (h.k_price X hx).sub hl
  dif X hx v := by
    rw [sub_dotProduct]
    exact (h.dif X hx v).sub (HasDifZ.id.linear (dot l))

theorem nonstationary [ArcTheory] [OscTheory] {N q : ℝ} (h : Cue D r θ k)
    (hd : Stays D r) (hX : X ∈ D) (hf : Hol f (disc q X))
    (hq : r ≤ q) (hq' : N+r ≤ 2*q) (hk : ¬Price (N-q) (k X)) :
    NonstationaryZ q (fun t => KC.phase (mon (-N) * θ t) • f t) X := by
  obtain ⟨j,hj⟩ : ∃ j, ¬Price (N-q) (k X j) := by
    by_contra! h; exact hk h
  refine nonstationaryZ_of_phase hq (p := -N+(0+r)) (by linarith only [hq'])
    ((Hol.const _).mul (h.θ_hol _ hX)) ?_ hf (Pit.price_single j) ?_
  · intro Y hy; rw [← mul_sub]
    refine (Price.mon _).mul ((h.θ_hol _ hX).price_sub_of_difZ ?_ hy mem_disc_self
      (mem_disc.mp hy).price)
    intro z hz v hv; rw [(h.dif z (hd _ hX hz) v).difZ]
    zprice [h.k_price z (hd _ hX hz), hv]
  · have e := ((h.dif X hX (Pi.single j 1)).const_smul (mon (-N))).difZ
    simp only [smul_eq_mul, dotProduct_single, mul_one] at e
    rw [e]
    zprice [hj]

end Cue

namespace Pit

variable [ArcTheory] [ElemTheory] [OscTheory] [WF.PacketTheory]
variable (P : Pit ι) {I : Finset ι} {σ : Cast ι} {l : X4}

theorem carry_grab (hX : X ∈ P.D) (hg : WF.Grab P.N (P.carry I σ) X l r) :
    ∃ Y ∈ disc 0 X, P.k I σ Y ∈ disc 0 l := by
  by_contra! bad
  have hc := P.carry_fit I σ
  have hl := hg.freq (hc.toRated.screen (P.stays X hX))
  obtain ⟨d,⟨hd,hd'⟩,z,hz,v,hv,b,hb,no⟩ := hg
  have ds : 0 < d := by linarith only [hd, hd']
  have sup t (ht : b t ≠ 0) : t ∈ disc 0 X :=
    disc_subset hz ((hb.support t ht).high ds)
  have shift : Price 0 v := by
    simpa only [sub_add_cancel] using (mem_disc.mp hv).price.add hl
  let φ t := mon (-P.N) * (P.θ I σ t - v ⬝ᵥ t)
  have cue := (P.cue_sum I σ).sub_linear shift
  suffices h : (∫ᶻ t, KC.phase (φ t) • b t) = 0 by
    apply no
    have eq t : KC.phase (φ t) • b t =
        (b t * KC.phase (-((mon (-P.N) • v) ⬝ᵥ t))) * P.carry I σ t := by
      unfold φ carry
      rw [mul_sub, sub_eq_add_neg, KC.phase_add, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]; ring
    unfold WF.response
    simp_rw [← eq]
    rw [h, smul_zero]
    exact .zero
  have nz t (hn : KC.phase (φ t) • b t ≠ 0) : b t ≠ 0 :=
    fun h => hn (by rw [h, smul_zero])
  apply volumeZ_eq_zero_of_nonstationary
  · have lift : LiftsOn (fun t => KC.phase (φ t)) P.D :=
      ((LiftsOn.const _).mul cue.θ_lifts).phase
    have lifted := lifts_supported hb.lifts lift (r := 0) (fun _ _ => by zprice [])
      (fun t ht => P.stays X hX (sup t ht))
    exact lifted.congr (fun _ _ => mul_comm ..)
  · obtain ⟨u,hu⟩ := exists_price z
    refine ⟨min d u, fun t hn => ?_⟩
    simpa only [sub_add_cancel] using
      ((hb.support t (nz t hn)).mono (min_le_left _ u)).add (hu.mono (min_le_right d _))
  · intro t hn
    have ht := sup t (nz t hn)
    refine ⟨(P.N+d)/2, cue.nonstationary (P.stays.mono P.w_pos.le) (P.stays X hX ht)
      ((hb.hol t).mono (disc_anti (by linarith only [hd']))) ?_ ?_ ?_⟩
    · unfold w; linarith only [hd, hd']
    · unfold w; linarith only [hd, hd']
    · exact fun e => bad t ht (disc_subset hv (e.high (by linarith only [hd'])))

theorem Good.trace_grab [Fintype ι] [DecidableEq ι] {P : Pit ι} {m : Cast ι → X4 → KC}
    (hm : P.Good I m) (hX : X ∈ P.D) (hg : WF.Grab P.N (P.trace I m) X l r) :
    ∃ τ Y, Y ∈ disc 0 X ∧ P.k I τ Y ∈ disc 0 l := by
  obtain ⟨τ, -, h⟩ := WF.Grab.sum (u := fun τ X => m τ X * P.carry I τ X) hg
  refine ⟨τ, P.carry_grab hX (h.by_mul
    ((P.carry_fit I τ).toRated.screen (P.stays X hX))
    ((hm.fit τ).toRated.screen (P.stays X hX))
    (by unfold w; linarith only [P.pos])
    (fun Y hY => (hm.fit τ).price Y (P.stays X hX hY)))⟩

end Pit
/-! ### Solving for a composite coefficient

Package the branch algebra for tensor fields. We consider an equation for
one more light-gauge tensor. Its symbolic prediction is also given. Testing
at a tensor for which we have a branch expansion gives the response at
*leading values*. Here a short parametrix argument to produce an accurate
candidate: after leading cancellation we amplify the amplitude remainder
and pose a new leading question.
-/

/-- Light tensor. -/
structure Thin (m : KM) : Prop where
  sym : m.IsSymm
  row (j) : m 1 j = 0

namespace Thin

variable {m n : KM}

theorem zero : Thin 0 := ⟨Matrix.isSymm_zero, fun _ => rfl⟩

theorem add (h : Thin m) (i : Thin n) : Thin (m+n) :=
  ⟨h.sym.add i.sym, fun _ => by rw [Matrix.add_apply, h.row, i.row, add_zero]⟩

theorem neg (h : Thin m) : Thin (-m) :=
  ⟨h.sym.neg, fun _ => by rw [Matrix.neg_apply, h.row, neg_zero]⟩

theorem sub (h : Thin m) (i : Thin n) : Thin (m-n) := by
  rw [sub_eq_add_neg]; exact h.add i.neg

theorem smul (h : Thin m) (c : KC) : Thin (c • m) :=
  ⟨h.sym.smul _, fun _ => by rw [Matrix.smul_apply, h.row, smul_zero]⟩

theorem sum {T : Type} {s : Finset T} {v : T → KM} (h : ∀ i ∈ s, Thin (v i)) :
    Thin (∑ i ∈ s, v i) :=
  Finset.sum_induction v Thin (fun _ _ => add) zero h

end Thin

theorem light_iff {v : MF} : Light v ↔ ∀ X, Thin (v X) :=
  ⟨fun h X => ⟨h.sym X, h.row X⟩, fun h => ⟨fun X => (h X).sym, fun X => (h X).row⟩⟩

/-- Regular field. -/
def RatedM (D : Set X4) (w : ℝ) (v : MF) : Prop :=
  ∀ i j, Rated D w (fun X => v X i j)

namespace Pit

variable (P : Pit ι) (I : Finset ι)

/-- Admit as light amplitudes. -/
structure Voices (m : Cast ι → MF) : Prop where
  thin (τ : Cast ι) (x) : Thin (m τ x)
  good (i j) : P.Good I (fun τ X => m τ X i j)

variable [Fintype ι] [DecidableEq ι]

def chorus (m : Cast ι → MF) : MF := fun X =>
  ∑ τ ∈ pool I, P.carry I τ X • m τ X

def ActsM (z : MF) (u : Cast ι → MF) : Prop :=
  ∀ i j, P.Acts I (fun X => z X i j) (fun τ X => u τ X i j)

theorem chorus_apply (m : Cast ι → MF) (X i j) :
    P.chorus I m X i j = P.trace I (fun τ X => m τ X i j) X := by
  simp [chorus, Matrix.sum_apply, mul_comm, trace]

theorem chorus_add (m n : Cast ι → MF) :
    P.chorus I (m+n) = P.chorus I m + P.chorus I n := by
  funext X; simp [chorus, smul_add, Finset.sum_add_distrib]

theorem chorus_smul (c : KC) (m : Cast ι → MF) :
    P.chorus I (c • m) = c • P.chorus I m := by
  funext X
  simp only [chorus, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem chorus_price {m : Cast ι → MF} (hm : ∀ τ, Price r (m τ X)) :
    Price r (P.chorus I m X) := by
  intro i j; rw [chorus_apply]
  exact P.trace_price I (fun τ => (hm τ).entry i j)

variable {P I} {m n u w : Cast ι → MF} {z z' : MF}

namespace ActsM

theorem reg (h : P.ActsM I z u) : RatedM P.D P.N z :=
  fun i j => (h i j).reg

theorem zero : P.ActsM I 0 0 := fun _ _ => Acts.zero

theorem add (h : P.ActsM I z u) (k : P.ActsM I z' w) :
    P.ActsM I (z+z') (u+w) :=
  fun i j => (h i j).add (k i j)

theorem tweak (h : P.ActsM I z u) (e : ∀ τ X, X ∈ P.D → Price P.a (u τ X - w τ X)) :
    P.ActsM I z w :=
  fun i j => (h i j).tweak (fun τ X hx => (e τ X hx).entry i j)

theorem chorus_sub (h : P.ActsM I z u) (hx : X ∈ P.D) :
    Price P.a (z X - P.chorus I u X) := by
  intro i j; rw [Matrix.sub_apply, chorus_apply]
  exact (h i j).trace_sub hx

theorem adjust (h : P.ActsM I z u) (h' : RatedM P.D P.N z')
    (e : ∀ X ∈ P.D, Price (P.a + P.a) (z' X - z X)) :
    P.ActsM I z' u :=
  fun i j => (h i j).adjust (h' i j) (fun X hx => (e X hx).entry i j)

/-- Choose light amplitudes. -/
theorem approx (h : P.ActsM I z u)
    (hz : ∀ X ∈ P.D, Thin (z X)) (hu : ∀ τ X, X ∈ P.D → Thin (u τ X)) :
    ∃ m, P.Voices I m ∧
      (∀ X ∈ P.D, Price (P.a + P.a) (z X - P.chorus I m X)) ∧
      ∀ τ X, X ∈ P.D → Price P.a (m τ X - u τ X) := by
  choose b good gap small using fun i j => (h i j).approx
  let c i j := if i = 1 ∨ j = 1 then (fun _ _ => 0) else b (min i j) (max i j)
  have diag i j : P.Good I (c i j) ∧
      (∀ X ∈ P.D, Price (P.a + P.a) (z X i j - P.trace I (c i j) X)) ∧
      ∀ τ X, X ∈ P.D → Price P.a (c i j τ X - u τ X i j) := by
    unfold c; split
    · rename_i hj
      have vanish {p : KM} (hp : Thin p) : p i j = 0 := by
        rcases hj with rfl|rfl
        · exact hp.row _
        · rw [hp.sym.apply 1, hp.row]
      refine ⟨⟨fun _ => .const .zero, fun _ _ _ => rfl⟩, fun X hx => ?_, fun τ X hx => ?_⟩
      · simp only [vanish (hz X hx), trace, zero_mul, Finset.sum_const_zero, sub_self]
        exact .zero
      · rw [vanish (hu τ X hx), sub_self]; exact .zero
    · rcases le_total i j with ij|ji
      · rw [min_eq_left ij, max_eq_right ij]
        exact ⟨good i j, gap i j, small i j⟩
      · rw [min_eq_right ji, max_eq_left ji]
        refine ⟨good j i, fun X hx => ?_, fun τ X hx => ?_⟩
        · rw [(hz X hx).sym.apply j]; exact gap _ _ X hx
        · rw [(hu τ X hx).sym.apply j]; exact small _ _ τ X hx
  refine ⟨fun τ X => Matrix.of fun i j => c i j τ X,
    ⟨fun τ X => ⟨.ext (fun i j => ?_), fun _ => ?_⟩, fun i j => (diag i j).1⟩,
    fun X hx i j => ?_, fun τ X hx i j => (diag i j).2.2 τ X hx⟩
  · simp only [Matrix.of_apply, c, or_comm, min_comm, max_comm]
  · simp [c]
  · rw [Matrix.sub_apply, chorus_apply]; exact (diag i j).2.1 X hx

end ActsM

namespace Voices

section
omit [Fintype ι] [DecidableEq ι]

theorem price (hm : P.Voices I m) (τ) (hx : X ∈ P.D) : Price 0 (m τ X) :=
  fun i j => ((hm.good i j).fit τ).price X hx

theorem add (hm : P.Voices I m) (hn : P.Voices I n) : P.Voices I (m+n) where
  thin τ X := (hm.thin τ X).add (hn.thin τ X)
  good i j := by
    refine ⟨fun τ => ((hm.good i j).fit τ).add ((hn.good i j).fit τ), ?_⟩
    intro σ τ e; funext X
    exact congrArg₂ (· + ·) (congrFun ((hm.good i j).loc σ τ e) X)
      (congrFun ((hn.good i j).loc σ τ e) X)

theorem smul (hm : P.Voices I m) (c : KC)
    (hc : ∀ τ X, X ∈ P.D → Price 0 (c • m τ X)) : P.Voices I (c • m) where
  thin τ X := (hm.thin τ X).smul _
  good i j := by
    refine ⟨fun τ => ⟨(Rated.const c).mul ((hm.good i j).fit τ).toRated,
      fun X hx => (hc τ X hx).entry i j⟩, ?_⟩
    intro σ τ e; funext X
    exact congrArg (c * ·) (congrFun ((hm.good i j).loc σ τ e) X)

theorem neg (hm : P.Voices I m) : P.Voices I (-m) := by
  simpa only [neg_one_smul] using hm.smul (-1) (fun τ _ hx => by
    rw [neg_one_smul]; exact (hm.price τ hx).neg)

end

theorem acts [ArcTheory] [ElemTheory] (hm : P.Voices I m) :
    P.ActsM I (P.chorus I m) m := by
  intro i j
  simp only [chorus_apply]
  exact (hm.good i j).acts

theorem light (hm : P.Voices I m) : Light (P.chorus I m) :=
  light_iff.mpr fun _ => .sum fun _ _ => (hm.thin _ _).smul _

theorem chorus_grab [ArcTheory] [ElemTheory] [OscTheory] [WF.PacketTheory]
    (hm : P.Voices I m) (hx : X ∈ P.D) {l}
    (h : WF.GrabM P.N (P.chorus I m) X l r) :
    ∃ τ Y, Y ∈ disc 0 X ∧ P.k I τ Y ∈ disc 0 l := by
  obtain ⟨i,j,h⟩ := h
  simp only [chorus_apply] at h
  exact (hm.good i j).trace_grab hx h

end Voices

/-! Hypotheses for the local Picard argument. -/

abbrev MatrixMap (ι : Type) := Cast ι → X4 → KM → KM

/-- Invertibility of the reduced symbol on the light tensors.
For the amplitude argument the inverse on light data must be
slow and price-preserving (> = valuation). -/
structure Solo (P : Pit ι) (I : Finset ι) (S : MatrixMap ι) : Prop where
  thin (τ : Cast ι) (X : X4) (hx : X ∈ P.D) (b) (hb : Thin b) : Thin (S τ X b)
  zero (τ : Cast ι) (X : X4) (hx : X ∈ P.D) : S τ X 0 = 0
  reflects (τ : Cast ι) (X : X4) (hx : X ∈ P.D) (b c) (hb : Thin b) (hc : Thin c)
    (p) : Price p (S τ X b - S τ X c) → Price p (b - c)
  solve (b) (hb : P.Voices I b) : ∃ c, P.Voices I c ∧
    ∀ τ X, X ∈ P.D → S τ X (c τ X) = b τ X

/-- A local field equation with its prediction. `d` is the
normalized equation and `S` the symbol; `u` the prediction. -/
structure Scene (P : Pit ι) (I : Finset ι) (d : MF → MF)
    (S : MatrixMap ι) (u : Cast ι → MF) : Prop where
  solo : P.Solo I S
  prediction : ∀ τ X, X ∈ P.D → Thin (u τ X)
  thin : ∀ v, RatedM P.D P.N v → Light v → ∀ X ∈ P.D, Thin (d v X)
  play : ∀ v b, P.ActsM I v b → Light v → (∀ τ X, X ∈ P.D → Thin (b τ X)) →
    P.ActsM I (d v) (fun τ X => S τ X (b τ X - u τ X))
  affine : ∀ v z, RatedM P.D P.N v → RatedM P.D P.N z → Light v → Light z →
    ∀ (c : KC) (X : X4), X ∈ P.D →
      d (v + c • z) X = d v X + c • (d (v+z) X - d v X)

namespace Scene

variable [ArcTheory] [ElemTheory] {d : MF → MF} {S : MatrixMap ι}

/-- Extracting a slow approximation to the prediction itself.
This avoids requiring an independent regularity lemma on the
recursive prediction. -/
theorem start (h : P.Scene I d S u) :
    ∃ m, P.Voices I m ∧ P.ActsM I (P.chorus I m) u := by
  have bz : P.ActsM I 0 0 := .zero
  have lz : Light (0 : MF) := light_iff.mpr fun _ => .zero
  obtain ⟨b,hb,-,e⟩ :=
    (h.play _ _ bz lz (fun _ _ _ => .zero)).approx (h.thin 0 bz.reg lz)
      (fun τ X hx => h.solo.thin τ X hx _ (.sub .zero (h.prediction τ X hx)))
  obtain ⟨m,hm,eq⟩ := h.solo.solve b hb
  refine ⟨-m, hm.neg, hm.neg.acts.tweak (fun τ X hx => ?_)⟩
  have bnd := e τ X hx
  simp only [Pi.zero_apply, zero_sub, ← eq τ X hx] at bnd
  have a := h.solo.reflects τ X hx _ _ (hm.thin τ X) (h.prediction τ X hx).neg _ bnd
  simpa only [Pi.neg_apply, ← neg_add', sub_neg_eq_add] using a.neg

/-- Picard correction. One amplified residual equation; no
unbounded WKB jet sequence. -/
theorem candidate (h : P.Scene I d S u) :
    ∃ m, P.Voices I m ∧ P.ActsM I (P.chorus I m) u ∧
      ∀ X ∈ P.D, Price (P.a + P.a) (d (P.chorus I m) X) := by
  obtain ⟨m,hm,hv⟩ := h.start
  let v := P.chorus I m
  have dv : P.ActsM I (d v) 0 :=
    (h.play v u hv hm.light h.prediction).tweak (fun τ X hx => by
      rw [sub_self, h.solo.zero _ _ hx, Pi.zero_apply, Pi.zero_apply, sub_self]
      exact .zero)
  obtain ⟨b,hb,e,eb⟩ := dv.approx (h.thin _ hv.reg hm.light) (fun _ _ _ => .zero)
  simp only [Pi.zero_apply, sub_zero] at eb
  let c : KC := ↑(mon P.a)
  have hc : ExactPrice P.a c := by unfold c; zprice []
  let a := (-c⁻¹) • b
  have ha : P.Voices I a := hb.smul _ (fun τ X hx => by
    simpa only [neg_add_cancel] using hc.low.inv.neg.smul (eb τ X hx))
  obtain ⟨n,hn,eq⟩ := h.solo.solve a ha
  let z := P.chorus I n
  have light : Light (v + z) := light_iff.mpr fun X =>
    (light_iff.mp hm.light X).add (light_iff.mp hn.light X)
  have dz : P.ActsM I (d (v + z)) a :=
    (h.play _ _ (hv.add hn.acts) light
      (fun τ X hx => (h.prediction τ X hx).add (hn.thin τ X))).tweak (fun τ X hx => by
        rw [Pi.add_apply, Pi.add_apply, add_sub_cancel_left, eq τ X hx, sub_self]
        exact .zero)
  have little τ X (hx : X ∈ P.D) : Price P.a (c • n τ X) := by
    simpa only [add_zero] using hc.price.smul (hn.price τ hx)
  have hcn := hn.smul c (fun τ X hx => (little τ X hx).mono P.a_pos.le)
  refine ⟨m + c • n, hm.add hcn, ?_, fun X hx => ?_⟩
  · rw [chorus_add]
    exact (hv.add hcn.acts).tweak (fun τ X hx => by
      rw [Pi.add_apply, Pi.add_apply, add_sub_cancel_left]; exact little τ X hx)
  · rw [chorus_add, chorus_smul, h.affine v z hv.reg hn.acts.reg hm.light hn.light c X hx]
    have ev := dv.chorus_sub hx
    simp only [chorus, Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero] at ev
    have ez := hc.price.smul (dz.chorus_sub hx)
    rw [smul_sub, chorus_smul, Pi.smul_apply, neg_smul, smul_neg, smul_inv_smul₀ hc.ne_zero,
      sub_neg_eq_add] at ez
    rw [smul_sub, ← add_sub_assoc]
    refine Price.sub ?_ (hc.price.smul ev)
    convert (e X hx).add ez using 1
    change d v X + _ = (d v X - _) + _
    abel

end Scene
end Pit

/-! ### Input methods -/

namespace RatedM

variable {v : MF}

theorem lifts (h : RatedM D r v) : LiftsOn v D :=
  .matrix fun i j => (h i j).lifts

theorem hol (h : RatedM D r v) (hx : X ∈ D) : Hol v (disc r X) :=
  fun _ hu hd i j => (h i j).hol X hx hu hd

theorem holAt (h : RatedM D r v) (hx : X ∈ D) : HolAt v X :=
  ⟨_, h.hol hx⟩

theorem mk (lifts : LiftsOn v D) (hol : ∀ X ∈ D, Hol v (disc r X)) :
    RatedM D r v :=
  fun i j => ⟨lifts.entry i j, fun X hx _ hu hd => hol X hx hu hd i j⟩

theorem of_uniform (h : UniformZ r v) : RatedM D r v :=
  mk (h.lifts.restrict _) (fun _ _ => h.hol _)

end RatedM

namespace Pit
variable [Fintype ι] [DecidableEq ι]

omit [Zoom] in
@[simp] theorem pool_univ : pool (Finset.univ : Finset ι) = Finset.univ := by
  ext; simp [pool]

variable {P : Pit ι} (i : ι)

theorem trace_single (P : Pit ι) (m : Bool → X4 → KC) (X : X4) :
    P.trace {i} (fun τ => m (τ i)) X =
      ∑ b, KC.phase (mon (-P.N) * P.phase i b X) * m b X := by
  refine Finset.sum_bij (fun τ _ => τ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro σ hσ τ hτ e; funext j
    by_cases hj : j ∈ ({i} : Finset ι)
    · rw [Finset.mem_singleton.mp hj]; exact e
    rw [(pool_mem _).mp hσ j hj, (pool_mem _).mp hτ j hj]
  · exact fun b _ => ⟨crop {i} (fun _ => b), crop_mem _, ite_eq_left (Finset.mem_singleton_self i)⟩
  · intro τ _
    rw [mul_comm]
    simp [carry, θ]

/-- Input from a two-branch WKB expansion. -/
theorem ActsM.single [ArcTheory] [ElemTheory] {m : Bool → MF} {v : MF}
    {u : Cast ι → MF} (hm : ∀ b, RatedM P.D P.w (m b))
    (price : ∀ b X, X ∈ P.D → Price 0 (m b X))
    (close : ∀ τ X, X ∈ P.D → Price P.a (m (τ i) X - u τ X))
    (fit : ∀ X ∈ P.D, v X = ∑ b, KC.phase (mon (-P.N) * P.phase i b X) • m b X) :
    P.ActsM {i} v u := by
  intro j k
  have h : P.Good {i} (fun τ X => m (τ i) X j k) := by
    refine ⟨fun τ => ⟨hm _ _ _, fun X hx => (price _ X hx).entry j k⟩, ?_⟩
    intro σ τ e; dsimp only; rw [e i (Finset.mem_singleton_self _)]
  refine (h.acts.congr (g := fun X => v X j k) ?_ (fun _ _ _ => rfl)).tweak
    (fun τ X hx => (close τ X hx).entry j k)
  intro X hx
  rw [trace_single _ _ (fun b X => m b X j k) X, fit X hx]
  simp [Matrix.sum_apply]

end Pit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol
