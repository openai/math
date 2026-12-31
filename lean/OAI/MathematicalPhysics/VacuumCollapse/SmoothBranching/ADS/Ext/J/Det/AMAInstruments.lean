module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHessian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Chimes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand

/-!
# Bonds and trains

ADS jfabric (bond lemma and setup), jbelt/janchor (Reserve).

This file gives vocabulary shared between layout and the action analysis.
We separate:

* the placement conditions on **Reeds** (slope chamber indices;
  independent of pilot and small frequency corrections);
* the active interactions of **Notes**, with actual imposed frequencies
  and the actual pilot.

`Hand` indexes a cubic coupling of two inputs to an output. Its coefficient
`c` is expressed by the second variation of the Euler density, using
singleton waves (`X`). Bundle it and its opposite through the pole of the
output leg to give `m`. All at unit amplitudes in slope normalization;
this is per oriented interaction, i.e., no 2 for also using the conjugate
in a real wave.

`Bond` specifies where we place near-pole interactions. Its geometry also
defines the model coefficient `m₀`. The model uses a cubic **on shell**,
leaving all singular sensitivity in a single geometric denominator.

`Train` specifies an arrangement of satellite legs. We use chains where
the surviving poles repeatedly split off one leaf. This lets us reduce the
reserve action to an ordinary action on five legs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Cubic coupling -/

/-- Two input notes and one output. -/
abbrev Hand := Note × Note × Note

namespace Hand

abbrev a (h : Hand) := h.1
abbrev b (h : Hand) := h.2.1
abbrev d (h : Hand) := h.2.2

def opp (h : Hand) : Hand :=
  (h.a.opp, h.b.opp, h.d.opp)

/-- The hand used on a bond. The output is the difference note, with
no integer reduction of the key, and spin -1. -/
def of (n₁ n₂ : Note) : Hand :=
  (n₁.opp, n₂, (n₂.1 - n₁.1, -1, n₂.level - n₁.level, n₂.key - n₁.key))

/-- Cubic coupling. -/
def c (h : Hand) (t : Keyboard) : KC :=
  t.G.trio (t.X h.a) (t.X h.b) (t.X h.d.opp)

/-- Pole swap coefficient. -/
def m (h : Hand) (t : Keyboard) : KC :=
  - (h.c t * h.opp.c t) / t.d h.d

end Hand

/-! ## Bonds -/

/-- Reed pair bridged by a near-pole interaction. -/
abbrev Bond := Reed × Reed

namespace Bond

variable (z : Bond)

/-- Difference charge. -/
def δ := z.2.q - z.1.q

/-- Difference of pitches. -/
def shift := z.2.B / z.2.q - z.1.B / z.1.q

def sign : K := if 0 < z.shift then 1 else -1

end Bond

variable [Request] [Design] [Forecast]

/-- Very small detuning, as on a leaf. -/
structure Fresh (s : Stage) (n : Note) : Prop extends s.Tuned n where
  resonance : Price (s.fy 0.2) (s.Λ n)

/-- Plane (leading) keyboard. -/
def chalk (s : Stage) : Keyboard :=
  (s.keys s.toPlane.rest).ideal

namespace Bond

variable (z : Bond) (s : Stage)

/-- Plane gap. This is `Λ` of the difference note of the base notes,
when the input spins agree and both charges and the difference are positive. -/
def Gap : K :=
  s.κ + s.c * z.1.q * z.2.q / z.δ * z.shift ^ 2

/-- On-shell pitch difference, chosen on the corresponding side. -/
def target : K :=
  z.sign * K.sqrt (-s.κ * z.δ / (s.c * z.1.q * z.2.q))

/-- Centered, on-shell model. -/
def model : Hand :=
  Hand.of
    (s.baseNote ((0, z.1.q), z.1.2))
    (s.baseNote ((z.target s * z.2.q, z.2.q), z.2.2))

def c₀ : KC := (z.model s).c (chalk s)

def m₀ : K := - KC.normSq (z.c₀ s) * s.τ / z.Gap s

/-- Binomial coefficient near its main range. Two possibilities:

* difference level zero and the expectation of the difference level
  remains limited;
* both charges, their difference, and the second level are on scale
  n, and the first level is within bounded standard deviations
  of its mean.

In both (under the other placement conditions), the oscillator binomial factor has polynomial lower bound. -/
def Central : Prop :=
  z.2.level = z.1.level ∧ Limited (z.2.level * z.δ / z.2.q) ∨
    Limited (s.n / z.1.q) ∧ Limited (s.n / z.δ) ∧ 0 < z.2.level ∧
    Limited (s.n / z.2.level) ∧
    Limited ((z.1.level - z.2.level * z.1.q / z.2.q) / s.n.sqrt)

/-- Prescribed bond, with small ratio threshold `t` and gap valuation E. -/
structure Valid (t E : ℝ) : Prop where
  fst : z.1.Valid
  snd : z.2.Valid
  pos : 0 < z.1.q
  lt : z.1.q < z.2.q
  ratio : z.δ / z.1.q < K.real t
  charge : Limited (z.1.q / s.n)
  low : Limited z.δ⁻¹
  spin : z.1.spin = z.2.spin
  le_level : z.1.level ≤ z.2.level
  level : Limited (z.2.level / z.2.q)
  central : z.Central s
  gap : ExactPrice E (z.Gap s)

end Bond

/-! ## Trains -/

/-- Valuation of a prefix pole gap. -/
abbrev prefixGap (s : Stage) := s.ny (s.v 230.455)

/-- Bond valuation range. -/
def Bond.Range (s : Stage) (E : ℝ) : Prop :=
  prefixGap s ≤ E ∧ E ≤ s.fy 0.01

/-- Assign each of N ordered satellite leaves to one of the five
chains. Read each chain starting with the principal leaf, then
the satellites in increasing order. -/
abbrev Train (N : ℕ) := Fin N → Fin 5

namespace Train

variable {N : ℕ} (v : Train N)

/-- Along chain i, through satellites numbered < k. -/
def chain (i : Fin 5) (k : ℕ) : Finset (Quire N) :=
  Finset.univ.filter (Sum.elim (· == i) (fun j => v j == i && j.val < k) · = true)

def before (j : Fin N) : Finset (Quire N) :=
  v.chain (v j) j.val

def through (j : Fin N) : Finset (Quire N) :=
  v.chain (v j) (j.val + 1)

def full (i : Fin 5) : Finset (Quire N) :=
  v.chain i N

def IsPrefix (I : Finset (Quire N)) : Prop :=
  ∃ j, I = v.through j

section
omit [Zoom] [Request] [Design] [Forecast]

@[simp] theorem inl_mem_chain {b i : Fin 5} {k : ℕ} : .inl b ∈ v.chain i k ↔ b = i := by
  simp [chain]

@[simp] theorem inr_mem_chain {i : Fin 5} {j : Fin N} {k : ℕ} :
    .inr j ∈ v.chain i k ↔ v j = i ∧ j.val < k := by
  simp [chain]

theorem through_eq (j : Fin N) : v.through j = insert (.inr j) (v.before j) := by
  ext (b | b)
  · simp [through, before]
  · by_cases h : b = j
    · subst b
      simp [through]
    · simp [through, before, h]
      omega

@[simp] theorem notMem_before (j : Fin N) : .inr j ∉ v.before j := by
  simp [before]

end

/-- Merge notes in a chain indexed by I, keeping the spin and level
of the principal leaf i. -/
def merge (w : Quire N → Note) (i : Fin 5) (I : Finset (Quire N)) : Note :=
  let l : Label := ∑ a ∈ I, (w a).lab
  let n := w (.inl i)
  (l.1, n.spin, n.level, l.2)

/-- Merge reeds in a chain. -/
def mergeReeds (a : Score N) (i : Fin 5) (I : Finset (Quire N)) : Reed :=
  (∑ b ∈ I, (a b).1, (a (.inl i)).2)

def prev (w : Quire N → Note) (j : Fin N) : Note :=
  merge w (v j) (v.before j)

def child (w : Quire N → Note) (j : Fin N) : Note :=
  merge w (v j) (v.through j)

/-- Attachment hand, with output the child at that satellite. -/
def hand (w : Quire N → Note) (j : Fin N) : Hand :=
  (v.prev w j, w (.inr j), v.child w j)

/-- Bond of the attachment (joining the previous note and the child). -/
def bond (a : Score N) (j : Fin N) : Bond :=
  (mergeReeds a (v j) (v.before j), mergeReeds a (v j) (v.through j))

/-- Terminal word of five notes. -/
def terminal (w : Quire N → Note) : Quire 0 → Note :=
  Sum.elim (fun i => merge w i (v.full i)) Fin.elim0

/-- Terminal score. -/
def terminalScore (a : Score N) : Score 0 :=
  Sum.elim (fun i => mergeReeds a i (v.full i)) Fin.elim0

/-- Layout of the train. The additional gap requirements here
refer to **plane** notes. Only proper subsets on the minority
side (through two principal legs) are needed. -/
structure Valid (s : Stage) (t : ℝ) (a : Score N) : Prop where
  satellite (j : Fin N) : (a (.inr j)).spin = -1 ∧ (a (.inr j)).level = 0
  bond (j : Fin N) : (v.bond a j).Valid s t (prefixGap s)
  child (j : Fin N) : ExactPrice (prefixGap s) (s.Λ (v.child (s.baseNote ∘ a) j))
  gap (I : Finset (Quire N)) :
    2 ≤ I.card → Quire.count I ≤ 2 → ¬v.IsPrefix I →
    s.Gap (∑ i ∈ I, (s.baseNote (a i)).lab) (s.ny (s.v 230.451))

section
omit [Request] [Design] [Forecast]

theorem reed_merge (f : Frame) (w : Quire N → Note) (i : Fin 5) (I : Finset (Quire N)) :
    f.reed (merge w i I) = mergeReeds (f.reed ∘ w) i I := by
  refine Prod.ext ?_ rfl
  ext <;> simp only [Frame.reed, merge, mergeReeds, Note.lab, Note.b, Note.key, Note.q,
    Voice.key, Function.comp_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_sub_distrib,
    Finset.mul_sum]

theorem reed_terminal (f : Frame) (w : Quire N → Note) :
    f.reed ∘ v.terminal w = v.terminalScore (f.reed ∘ w) := by
  funext i
  cases i with
  | inl b => apply reed_merge
  | inr b => exact Fin.elim0 b

theorem lab_merge (w : Quire N → Note) (i : Fin 5) (I : Finset (Quire N)) :
    (merge w i I).lab = ∑ a ∈ I, (w a).lab := rfl

theorem lab_child (w : Quire N → Note) (j : Fin N) :
    (v.child w j).lab = (w (.inr j)).lab + (v.prev w j).lab := by
  rw [child, lab_merge, v.through_eq, Finset.sum_insert (v.notMem_before j), prev, lab_merge]

theorem of_prev_child (w : Quire N → Note) (j : Fin N)
    (hs : (w (.inr j)).spin = -1) (hl : (w (.inr j)).level = 0) :
    (Hand.of (v.prev w j) (v.child w j)).d = w (.inr j) := by
  have hlab : (v.child w j).lab - (v.prev w j).lab = (w (.inr j)).lab := by
    rw [lab_child, add_sub_cancel_right]
  have h₁ := congrArg Prod.fst hlab
  have h₂ := congrArg Prod.snd hlab
  refine Prod.ext h₁ (Prod.ext hs.symm (Prod.ext ?_ h₂))
  change (w (.inl (v j))).level - (w (.inl (v j))).level = (w (.inr j)).level
  rw [sub_self, hl]

end
end Train

/-! ## Bond calibration -/

/-- At this ratio threshold, the centered model couplings obey
a polynomial lower bound. -/
def Bond.TrueScale (s : Stage) (t : ℝ) : Prop :=
  ∀ (z : Bond) (E : ℝ), Bond.Range s E → z.Valid s t E →
    Low (s.ny (s.v 230.11)) (z.c₀ s)

/-- Coarse placement estimates on layout bonds. -/
structure Coupons (s : Stage) (t E : ℝ) : Prop where
  m₀_price (z : Bond) : z.Valid s t E →
    Price (-E - s.ny (s.v 230.115)) (z.m₀ s) ∧
    Low (-E + s.ny (s.v 230.115)) (z.m₀ s)
  m₀_lifts : LiftsOn (fun z : Bond => z.m₀ s) {z | z.Valid s t E}
  m₀_lip (z w : Bond) (p : ℝ) :
    z.Valid s t E → w.Valid s t E →
    z.1.2 = w.1.2 → z.2.2 = w.2.2 →
    z.sign = w.sign →
    Price p (z.1.q - w.1.q) → Price p (z.2.q - w.2.q) →
    Price (p + E) (z.Gap s - w.Gap s) →
    Price (p - E - s.ny (s.v 230.115)) (z.m₀ s - w.m₀ s)

  /-- Comparison at imposed frequencies. In particular the error
  on m is priced *without* paying the pole valuation E. -/
  active (G : Rest) (n₁ n₂ : Note) :
    s.Timber G → Fresh s n₁ → Fresh s n₂ →
    let h := Hand.of n₁ n₂
    let z : Bond := (s.frame.reed n₁, s.frame.reed n₂)
    z.Valid s t E →
    s.Tuned h.d ∧ ExactPrice E (s.Λ h.d) ∧
    ExactPrice E ((s.keys G).d h.d * s.τ) ∧
    Price (-(s.ny (s.v 230.453))) (h.m (s.keys G) - z.m₀ s)

  /-- Cubic coupling estimate in attachment orientation: combine
  the first note with the difference note to get the second. -/
  attachment (G : Rest) (n₁ n₂ : Note) :
    s.Timber G → s.Tuned n₁ → s.Tuned n₂ →
    let d := (Hand.of n₁ n₂).d
    let z : Bond := (s.frame.reed n₁, s.frame.reed n₂)
    let h : Hand := (n₁, d, n₂)
    z.Valid s t E → s.Tuned d →
    Price (-(s.ny (s.v 230.115))) (h.c (s.keys G)) ∧
    Low (s.ny (s.v 230.115)) (h.c (s.keys G))

/-- Calibration of bond placement and pre-evaluation of the pole swap. -/
class BondTheory : Prop where
  scale [Request] [Design] [Forecast] [Zoom] (s : Stage) : s.Valid →
    ∃ t : ℝ, 0 < t ∧ Bond.TrueScale s t
  coupons [Request] [Design] [Forecast] [Zoom] {s : Stage} :
    s.Valid → ∀ {t E : ℝ}, Bond.TrueScale s t → Bond.Range s E → Coupons s t E

/-! ## At a pitch site -/

/-- Express a reed relative to pitch origin y. -/
def localReed (y : K) (r : Reed) : Reed :=
  ((r.B - y * r.q, r.q), r.2)

/-- Express a bond relative to pitch origin y. -/
def Bond.there (z : Bond) (y : K) : Bond := (localReed y z.1, localReed y z.2)

omit [Request] [Design] [Forecast] in
theorem localReed_valid (y : K) {r : Reed} (h : r.Valid) : (localReed y r).Valid :=
  ⟨h.spin, h.int, h.nonneg⟩

namespace Bond.Valid

variable {z : Bond} {s : Stage} {t E : ℝ}

theorem shift (h : z.Valid s t E) (y : K) :
    (z.there y).shift = z.shift := by
  have a := h.pos.ne'
  have b := (h.pos.trans h.lt).ne'
  change (z.2.B - y * z.2.q) / z.2.q - (z.1.B - y * z.1.q) / z.1.q = _ - _
  rw [sub_div, sub_div, mul_div_cancel_right₀ _ b, mul_div_cancel_right₀ _ a,
    sub_sub_sub_cancel_right]

theorem sign (h : z.Valid s t E) (y : K) : (z.there y).sign = z.sign := by
  unfold Bond.sign
  rw [h.shift]

theorem Gap (h : z.Valid s t E) (y : K) : (z.there y).Gap s = z.Gap s := by
  unfold Bond.Gap
  rw [h.shift]
  rfl

theorem there (h : z.Valid s t E) (y : K) : (z.there y).Valid s t E :=
  ⟨localReed_valid y h.fst, localReed_valid y h.snd, h.pos, h.lt, h.ratio, h.charge, h.low,
   h.spin, h.le_level, h.level, h.central, h.Gap y ▸ h.gap⟩

theorem c₀ (h : z.Valid s t E) (y : K) : (z.there y).c₀ s = z.c₀ s := by
  unfold Bond.c₀ Bond.model Bond.target
  rw [h.sign]
  rfl

theorem m₀ (h : z.Valid s t E) (y : K) : (z.there y).m₀ s = z.m₀ s := by
  unfold Bond.m₀
  rw [h.c₀, h.Gap]

end Bond.Valid

namespace Train

variable {N : ℕ}

omit [Request] [Design] [Forecast]

theorem localReed_mergeReeds (y : K) (a : Score N) (i : Fin 5) (I : Finset (Quire N)) :
    localReed y (mergeReeds a i I) = mergeReeds (localReed y ∘ a) i I := by
  refine Prod.ext ?_ rfl
  ext <;> simp only [localReed, mergeReeds, Reed.B, Reed.q, Prod.fst_sum, Prod.snd_sum,
    Finset.mul_sum, Function.comp_apply, Finset.sum_sub_distrib]

theorem localReed_terminalScore (v : Train N) (y : K) (a : Score N) :
    localReed y ∘ v.terminalScore a = v.terminalScore (localReed y ∘ a) := by
  funext i
  cases i with
  | inl b => apply localReed_mergeReeds
  | inr b => exact Fin.elim0 b

theorem there_bond (v : Train N) (y : K) (a : Score N) (j : Fin N) :
    (v.bond a j).there y = v.bond (localReed y ∘ a) j := by
  simp only [bond, Bond.there, localReed_mergeReeds]

end Train

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
