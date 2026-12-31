module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot

/-!
# Sector splitting by wrench transport

A radial right inverse for divergence (to accuracy). For the long chords in
the final G correction, we need to partition a divergence-free error
*density* while keeping the Ward identity. This is analogous to splitting
the sources in C4. The radial direction of our annulus coordinates need
not however be geodesic. We can transport along it using the adjoint
Killing system instead of a Gaussian chart. The crucial property is that
even at high tangential frequencies the system along radial lines is
an ODE. One tangential derivative is needed, but only **once**, at the
end of the solve.

The inverse will be built by finite Picard iteration, with a primitive
supplied by the caller. Its support runs only radially towards lower x.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

open Cal ZoomCalc Filter EE.Spot
open scoped Matrix

variable [Zoom]

abbrev I := Fin 4
abbrev Pt := I → K
abbrev Fr := Matrix I I K
abbrev MF := Pt → Fr

namespace Wrench

/-- A linear hypothesis on scalar outputs, indexed by parameters (`A`).
This lets the Picard solve preserve support, analyticity fronts, and
constraints on the sum over sectors, together with prices.

`len` is won from a radial primitive. Tangential derivatives in general
cost `freq`, which need not be cheap on that scale. -/
structure Bank (A : Type) where
  zone : A → Set Pt
  stable {a x} : x ∈ zone a → zone a ∈ hood x
  radial : I
  metric : A → MF
  niceΓ {a x} : x ∈ zone a → ∀ j k l, nice (fun y => christ (metric a) y j k l) x
  len : ℝ
  len_pos : 0 < len
  freq : ℝ
  freq_pos : 0 ≤ freq
  owns : ℝ → (A → Pt → K) → Prop
  mono {p q f} : owns p f → q ≤ p → owns q f
  smooth {p f} : owns p f → ∀ {a x}, x ∈ zone a → nice (f a) x
  pay {p f} : owns p f → ∀ {a x}, x ∈ zone a → Price p (f a x)
  zero (p) : owns p fun _ _ => 0
  add {p f g} : owns p f → owns p g → owns p fun a x => f a x + g a x
  sub {p f g} : owns p f → owns p g → owns p fun a x => f a x - g a x
  half {p f} : owns p f → owns p fun a x => f a x / 2
  diff {p f} : owns p f → ∀ i, owns (p - freq) fun a => D i (f a)
  gamma {p f} (j k l) : owns p f → owns (p - len/2)
    fun a x => christ (metric a) x j k l * f a x

  dGamma {p f} (i j k l) : owns p f → owns (p - len/2)
    fun a x => D i (fun y => christ (metric a) y j k l) x * f a x
  primitive {p f} : owns p f → ∃ g, owns (p + len) g ∧
    ∀ a x, x ∈ zone a → D radial (g a) x = f a x

section

variable [ZoomTheory] {x : Pt}

/-- Differentiating any row of a sum identity. -/
private theorem d2_add {f g : Pt → K} (hf : nice f x) (hg : nice g x) (k i : I) :
    D k (D i (fun y => f y + g y)) x = D k (D i f) x + D k (D i g) x := by
  rw [← D_add (hf.diff i) (hg.diff i)]
  refine D_congr ((hf.add hg).diff i) ?_ _
  filter_upwards [hf.eventually, hg.eventually] using fun y u v => D_add u v i

private theorem rotate_sum {P : I → I → Pt → K}
    (hP : ∀ i k, nice (P i k) x) :
    ∑ k, ∑ i, D k (D i (P i k)) x =
      ∑ k, ∑ i, D k (D i (P k i)) x := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => D_comm (hP ..) _ _

/-- Symmetrize a second-divergence potential in the two stress indices
without changing second divergence: it suffices to preserve its symmetric
part in the two differentiation indices. -/
private theorem div_rewrite {P Q : I → I → Pt → K}
    (hP : ∀ i k, nice (P i k) x) (hQ : ∀ i k, nice (Q i k) x)
    (h : ∀ i k y, P i k y + P k i y = Q i k y + Q k i y) :
    ∑ k, D k (fun y => ∑ i, D i (P i k) y) x =
      ∑ k, D k (fun y => ∑ i, D i (Q i k) y) x := by
  simp only [D_sum (fun i => (hP i _).diff i), D_sum (fun i => (hQ i _).diff i)]
  have core := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      (d2_add (hP i k) (hP k i) k i).symm.trans
        (by simpa only [h] using d2_add (hQ i k) (hQ k i) k i)
  simp only [Finset.sum_add_distrib, ← rotate_sum hP, ← rotate_sum hQ] at core
  rw [← two_mul, ← two_mul] at core
  exact mul_left_cancel₀ two_ne_zero core

end

namespace Bank

variable {A : Type} (b : Bank A) {p : ℝ}

theorem sum {L : Type} [Fintype L] {f : L → A → Pt → K}
    (h : ∀ l, b.owns p (f l)) :
    b.owns p fun a x => ∑ l, f l a x := by
  classical
  induction Finset.univ (α := L) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using b.zero p
  | @insert l s hn ih =>
    simp only [Finset.sum_insert hn]
    exact b.add (h l) ih

variable [ZoomTheory]

theorem column {f} (h : b.owns p f) :
    ∃ v : I → A → Pt → K, (∀ i, b.owns (p + b.len) (v i)) ∧
      ∀ a x, x ∈ b.zone a → ∑ i, D i (v i a) x = f a x := by
  obtain ⟨g, hg, hd⟩ := b.primitive h
  refine ⟨fun i => if i = b.radial then g else fun _ _ => 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hg
    · exact b.zero _
  · intro a x hx
    rw [Fintype.sum_eq_single b.radial]
    · simp only [↓reduceIte]
      exact hd a x hx
    · intro i hn
      simp only [ite_eq_right hn, D_const]

abbrev Potential (L : Type) := I → I → I → L → Pt → K

def Bound (p : ℝ) (P : Potential A) : Prop :=
  ∀ i k j, b.owns p (P i k j)

def stress (P : Potential A) (k j : I) (a : A) (x : Pt) : K :=
  ∑ i, D i (P i k j a) x

/-- Convert a force of the form `div W` into second divergence.
Uses one primitive and an index permutation. -/
theorem makeStress {W : I → I → A → Pt → K}
    (h : ∀ k j, b.owns p (W k j)) :
    ∃ P, b.Bound (p + b.len) P ∧ (∀ k j, stress P k j = stress P j k) ∧
      ∀ j a x, x ∈ b.zone a →
        ∑ k, D k (stress P k j a) x = ∑ k, D k (W k j a) x := by
  choose V hV hD using fun k j => b.column (h k j)
  let R : Potential A := fun i k j a x => (V k j i a x + V i j k a x) / 2
  let P : Potential A := fun i k j a x => R i k j a x + R i j k a x - R k j i a x
  have hR : b.Bound (p + b.len) R :=
    fun _ _ _ => b.half (b.add (hV ..) (hV ..))
  have hP : b.Bound (p + b.len) P :=
    fun _ _ _ => b.sub (b.add (hR ..) (hR ..)) (hR ..)
  refine ⟨P, hP, ?_, ?_⟩
  · intro k j
    have he (i) : P i k j = P i j k := by
      funext a x
      dsimp only [P, R]
      ring
    funext a x
    simp only [stress, he]
  · intro j a x hx
    refine (div_rewrite
      (fun i k => b.smooth (hP i k j) hx)
      (fun i k => b.smooth (hV k j i) hx) ?_).trans ?_
    · intro i k y
      dsimp only [P, R]
      ring
    · refine Finset.sum_congr rfl fun k _ => Eq.symm (D_congr (b.smooth (h k j) hx) ?_ _)
      filter_upwards [b.stable hx] using fun y hy => (hD k j a y hy).symm

def torque (S : I → I → A → Pt → K) (j : I) (a : A) (x : Pt) : K :=
  ∑ k, ∑ l, christ (b.metric a) x j k l * S k l a x

def feed (P : Potential A) (j : I) (a : A) (x : Pt) : K :=
  ∑ i, ∑ k, ∑ l, D i (fun y => christ (b.metric a) y j k l) x * P i k l a x

theorem diff_torque {P} (hP : b.Bound p P) {a x} (hx : x ∈ b.zone a) (j : I) :
    ∑ i, D i (b.torque (P i) j a) x =
      b.feed P j a x + b.torque (stress P) j a x := by
  have h (i k l) := (b.niceΓ hx j k l).mul (b.smooth (hP i k l) hx)
  unfold torque
  simp only [feed, stress, D_sum (fun k => nice_sum (h _ k)), D_sum (h _ _),
    D_mul (b.niceΓ hx ..) (b.smooth (hP ..) hx), Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [ZoomTheory] in
theorem torque_bound {S : I → I → A → Pt → K} (h : ∀ k l, b.owns p (S k l)) (j : I) :
    b.owns (p - b.len / 2) (b.torque S j) :=
  b.sum fun _ => b.sum fun _ => b.gamma _ _ _ (h ..)

omit [ZoomTheory] in
theorem stress_bound {P} (h : b.Bound p P) (k j) :
    b.owns (p - b.freq) (stress P k j) :=
  b.sum fun _ => b.diff (h ..) _

def divergence (S : I → I → A → Pt → K) (j : I) (a : A) (x : Pt) : K :=
  (∑ k, D k (S k j a) x) + b.torque S j a x

/--
Picard step. If a tentative increment has left an unwanted connection term
in the divergence, cancel it together with solving a possible new force.
The new unwanted term is of the same form but the potential price increased.
-/
theorem step {P} (h : b.Bound p P) {f : I → A → Pt → K}
    (hf : ∀ j, b.owns p (f j)) :
    ∃ R, b.Bound (p + b.len / 2) R ∧
      (∀ k j, stress R k j = stress R j k) ∧
      ∀ j a x, x ∈ b.zone a →
        b.divergence (stress R) j a x =
          f j a x - b.torque (stress P) j a x + b.torque (stress R) j a x := by
  have hl := b.len_pos
  have hfeed (j) : b.owns (p - b.len / 2) (b.feed P j) :=
    b.sum fun _ => b.sum fun _ => b.sum fun _ => b.dGamma _ _ _ _ (h ..)
  have ht (i j) := b.torque_bound (h i) j
  choose v hv hd using fun j =>
    b.column (b.add (b.mono (hf j) (by linarith)) (hfeed j))
  obtain ⟨R, hr, hs, he⟩ := b.makeStress fun k j =>
    b.sub (b.mono (hv j k) (by linarith)) (ht k j)
  rw [show p - b.len/2 + b.len = p + b.len/2 by ring] at hr
  refine ⟨R, hr, hs, fun j a x hx => ?_⟩
  simp only [divergence, he j a x hx,
    D_sub (b.smooth (hv j _) hx) (b.smooth (ht _ j) hx),
    Finset.sum_sub_distrib, hd j a x hx, b.diff_torque h hx]
  ring

theorem divergence_add {S T : I → I → A → Pt → K} {q : ℝ}
    (hs : ∀ k l, b.owns p (S k l)) (ht : ∀ k l, b.owns q (T k l))
    {a x} (hx : x ∈ b.zone a) (j) :
    b.divergence (fun k l c y => S k l c y + T k l c y) j a x =
      b.divergence S j a x + b.divergence T j a x := by
  simp only [divergence, torque, D_add (b.smooth (hs ..) hx) (b.smooth (ht ..) hx),
    mul_add, Finset.sum_add_distrib]
  ring

private theorem iterate {f : I → A → Pt → K} (hf : ∀ j, b.owns p (f j)) (n : ℕ) :
    ∃ P, b.Bound (p + (n + 1 : ℝ) * (b.len / 2)) P ∧
      ∃ S, (∀ k j, b.owns (p - b.freq) (S k j)) ∧
        (∀ k j, S k j = S j k) ∧
        ∀ j a x, x ∈ b.zone a →
          b.divergence S j a x = f j a x + b.torque (stress P) j a x := by
  have hl := b.len_pos
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    obtain ⟨R, hr, hs, he⟩ := b.step (fun _ _ _ => b.zero p) hf
    refine ⟨R, hr, stress R, fun k j => b.mono (b.stress_bound hr k j) (by linarith), hs, ?_⟩
    intro j a x hx
    rw [he j a x hx]
    simp [torque, stress, D_const]
  | succ n ih =>
    obtain ⟨P, hp, S, hs, symmS, he⟩ := ih
    obtain ⟨R, hr, symmR, he'⟩ := b.step hp fun _ => b.zero _
    have lo : 0 ≤ (n + 1 : ℝ) * (b.len / 2) := by positivity
    refine ⟨R, fun i k j => b.mono (hr i k j) (by push_cast; linarith), _,
      fun k j => b.add (hs k j) (b.mono (b.stress_bound hr k j) (by linarith)), ?_, ?_⟩
    · intro k j
      rw [symmS k j, symmR k j]
    · intro j a x hx
      rw [b.divergence_add hs (b.stress_bound hr) hx, he j a x hx, he' j a x hx]
      ring

/--
Symmetric density whose divergence realizes a given vector density to
any target accuracy. Loss: at most one derivative. Constructs all
members of a family at once.
-/
theorem solve {f : A → Pt → Pt} (hf : ∀ j, b.owns p fun a x => f a x j) (q : ℝ) :
    ∃ S : A → MF,
      (∀ k j, b.owns (p - b.freq) fun a x => S a x k j) ∧
      (∀ a x, (S a x).IsSymm) ∧
      ∀ a x, x ∈ b.zone a →
        Price q (divDen (b.metric a) (S a) x - f a x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((q + b.freq - p) / (b.len / 2))
  rw [div_lt_iff₀ (half_pos b.len_pos)] at hn
  obtain ⟨P, hp, S, hs, hy, he⟩ := b.iterate hf n
  refine ⟨fun a x => Matrix.of fun k j => S k j a x, hs, ?_, ?_⟩
  · intro a x
    exact Matrix.ext fun k j => congrFun (congrFun (hy j k) a) x
  · intro a x hx
    rw [price_pi_iff]
    intro j
    change Price q (b.divergence S j a x - _)
    rw [he j a x hx, add_sub_cancel_left]
    exact (b.pay (b.torque_bound (b.stress_bound hp) j) hx).mono (by linarith)

end Bank

end Wrench

/-! ## Aperture fields and primitive

A small regularity wrapper for use throughout the G improvement.
Fields depend on an extra triple of parameters (sky), can have
a prescribed translation covariance in all seven variables together,
and must be holomorphic on certain test boxes (containing ordinary
discs). Spatial derivatives preserve this regularity. So does a
primitive, provided sliding the box deeper gives admissible tests.
-/

open Set

abbrev Sky := Fin 3 → K

structure Window where
  zone : Set Pt
  tests : Set (Set (Sky × Pt))
  width : ℝ
  interior ⦃U⦄ : U ∈ tests → U ⊆ univ ×ˢ zone
  cover (a) ⦃x⦄ : x ∈ zone → ∃ U ∈ tests, (a, x) ∈ U
  wide ⦃U⦄ : U ∈ tests → ∀ z ∈ U, disc width z ⊆ U
  deck : Sky → Sky → Pt → Prop
  move ⦃a b v⦄ : deck a b v → MapsTo (· + v) zone zone

namespace Window

variable (s : Window)
  {A R B T : Type}
  [Arcs A] [Arcs B] [Reps A R] [Reps B T]

def area : Set (Sky × Pt) := univ ×ˢ s.zone

structure Reg (f : Sky → Pt → A) : Prop where
  lifts : LiftsOn (fun z => f z.1 z.2) s.area
  hol ⦃U⦄ : U ∈ s.tests → Hol (fun z => f z.1 z.2) U
  per ⦃a b v⦄ : s.deck a b v → ∀ ⦃x⦄, x ∈ s.zone → f b (x + v) = f a x

def Pays [Prices A] (p : ℝ) (f : Sky → Pt → A) : Prop :=
  ∀ a, ∀ x ∈ s.zone, Price p (f a x)

variable {s} {ι κ : Type} {f g : Sky → Pt → A}
  {a : Sky} {x : Pt}

namespace Reg

theorem congr (h : s.Reg f) (e : ∀ a x, x ∈ s.zone → f a x = g a x) : s.Reg g :=
  { lifts := h.lifts.congr fun _ hz => e _ _ hz.2
    hol := fun _ hu => (h.hol hu).congr fun _ hz => e _ _ (s.interior hu hz).2
    per := fun _ _ _ hd _ hx => by
      rw [← e _ _ (s.move hd hx), ← e _ _ hx, h.per hd hx] }

theorem const (u : A) : s.Reg fun _ _ => u :=
  ⟨.const _, fun _ _ => .const _, fun _ _ _ _ _ _ => rfl⟩

theorem pi {u : Sky → Pt → ι → A} (h : ∀ i, s.Reg fun a x => u a x i) : s.Reg u :=
  { lifts := .pi fun i => (h i).lifts
    hol := fun _ hu => hol_pi_iff.mpr fun i => (h i).hol hu
    per := fun _ _ _ hd _ hx => funext fun i => (h i).per hd hx }

theorem apply {u : Sky → Pt → ι → A} (h : s.Reg u) (i : ι) :
    s.Reg fun a x => u a x i :=
  { lifts := h.lifts.apply i
    hol := fun _ hu => hol_pi_iff.mp (h.hol hu) i
    per := fun _ _ _ hd _ hx => congrFun (h.per hd hx) i }

theorem matrix {u : Sky → Pt → Matrix ι κ A}
    (h : ∀ i j, s.Reg fun a x => u a x i j) : s.Reg u :=
  pi fun i => pi fun j => h i j

theorem entry {u : Sky → Pt → Matrix ι κ A} (h : s.Reg u) (i : ι) (j : κ) :
    s.Reg fun a x => u a x i j :=
  (apply h i).apply j

theorem pair {u : Sky → Pt → B} (h : s.Reg f) (k : s.Reg u) :
    s.Reg fun a x => (f a x, u a x) :=
  ⟨h.lifts.pair k.lifts, fun _ hu => (h.hol hu).pair (k.hol hu),
    fun _ _ _ hd _ hx => congrArg₂ _ (h.per hd hx) (k.per hd hx)⟩

theorem map {S : Set A} {v : A → B} (h : s.Reg f)
    (hS : ∀ a x, x ∈ s.zone → f a x ∈ S) (hl : LiftsOn v S) (hh : Hol v S) :
    s.Reg fun a x => v (f a x) :=
  ⟨hl.comp h.lifts fun _ hz => hS _ _ hz.2,
    fun _ hu => hh.comp (h.hol hu) fun _ hz => hS _ _ (s.interior hu hz).2,
    fun _ _ _ hd _ hx => congrArg _ (h.per hd hx)⟩

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem add [AddCommGroup R] [RepsGroup A R]
    (h : s.Reg f) (k : s.Reg g) :
    s.Reg fun a x => f a x + g a x :=
  ⟨h.lifts.add k.lifts, fun _ hu => (h.hol hu).add (k.hol hu),
    fun _ _ _ d _ x => congrArg₂ _ (h.per d x) (k.per d x)⟩

theorem sub [AddCommGroup R] [RepsGroup A R]
    (h : s.Reg f) (k : s.Reg g) :
    s.Reg fun a x => f a x - g a x :=
  ⟨h.lifts.sub k.lifts, fun _ hu => (h.hol hu).sub (k.hol hu),
    fun _ _ _ d _ x => congrArg₂ _ (h.per d x) (k.per d x)⟩

theorem smul [SMul ℝ R] [RepsSMul K ℝ A R] {f : Sky → Pt → K}
    (h : s.Reg f) (k : s.Reg g) :
    s.Reg fun a x => f a x • g a x :=
  ⟨h.lifts.smul k.lifts, fun _ hu => (h.hol hu).smul (k.hol hu),
    fun _ _ _ d _ x => congrArg₂ _ (h.per d x) (k.per d x)⟩

theorem sum [AddCommGroup R] [RepsGroup A R] [Fintype ι]
    {u : Sky → Pt → ι → A} (h : ∀ i, s.Reg fun a x => u a x i) :
    s.Reg fun a x => ∑ i, u a x i :=
  { lifts := .sum fun i _ => (h i).lifts
    hol := fun _ hu => .sum fun i _ => (h i).hol hu
    per := fun _ _ _ d _ x => Finset.sum_congr rfl fun i _ => (h i).per d x }

end

theorem mul {u v : Sky → Pt → K} (h : s.Reg u) (k : s.Reg v) :
    s.Reg fun a x => u a x * v a x :=
  h.smul k

theorem slice (h : s.Reg f) (a : Sky) : LiftsOn (f a) s.zone :=
  h.lifts.comp ((LiftsOn.const a).pair .id) fun _ hx => ⟨trivial, hx⟩

theorem joint (h : s.Reg f) {z} (hz : z ∈ s.area) :
    Hol (fun y => f y.1 y.2) (disc s.width z) := by
  obtain ⟨_, hu, hz⟩ := s.cover z.1 hz.2
  exact (h.hol hu).mono (s.wide hu _ hz)

theorem localHol (h : s.Reg f) (a) (hx : x ∈ s.zone) :
    Hol (f a) (disc s.width x) := by
  have k := h.joint (z := (a,x)) ⟨trivial, hx⟩
  rw [disc_prod] at k
  exact k.comp ((Hol.const a).pair .id) fun _ hy => ⟨mem_disc_self, hy⟩

end Reg

theorem stableArea (s : Window) {z} (hz : z ∈ s.area) :
    disc s.width z ⊆ s.area := by
  obtain ⟨_, hu, hz⟩ := s.cover z.1 hz.2
  exact (s.wide hu _ hz).trans (s.interior hu)

theorem stable (s : Window) (hx : x ∈ s.zone) : disc s.width x ⊆ s.zone := by
  have h := s.stableArea (z := (0,x)) ⟨trivial, hx⟩
  rw [disc_prod] at h
  exact fun y hy => (@h (0,y) ⟨mem_disc_self,hy⟩).2

theorem mem (s : Window) (hx : x ∈ s.zone) : s.zone ∈ nhdsZ x :=
  mem_of_superset (disc_mem_nhdsZ _) (s.stable hx)

section

variable [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem Reg.diff [TransferTheory] [FilterTheory]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (h : s.Reg f) (i : I) : s.Reg fun a => D i (f a) := by
  let e : Pt := Pi.single i 1
  have eq :
      (fun z : Sky × Pt => D i (f z.1) z.2) =
      (fun z => difZ (fun y => f y.1 y.2) z (0,e)) := by
    funext z
    change difZ _ _ e = _
    exact difZ_congr_line (.of_forall fun _ => by simp)
  constructor
  · rw [eq]
    exact (h.lifts.difZ_local (fun _ hz => ⟨s.stableArea hz, h.joint hz⟩)).comp
      (.pair .id (.const _)) (fun _ hz => ⟨hz, trivial⟩)
  · intro U hu
    rw [eq]
    exact (h.hol hu).hol_difZ_const ⟨_, s.wide hu⟩ _
  · intro a b v d y hy
    change difZ _ _ e = difZ _ _ e
    apply difZ_congr_line
    filter_upwards [(limZ_line y e).tendsto.eventually (s.mem hy)] with t ht
    rw [add_right_comm]
    exact h.per d ht

theorem Reg.pay_D {p : ℝ} (h : s.Reg f) (hp : s.Pays p f) (i : I) :
    s.Pays (p - s.width) fun a => D i (f a) := by
  intro a y hy
  rw [← add_zero p]
  have he : Price 0 (Pi.single i 1 : Pt) := by
    rw [price_pi_iff]
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact (h.localHol a hy).price_difZ_disc
    (fun z hz => hp a z (s.stable hy hz)) mem_disc_self he

end

/-! ### Radial primitive -/

def setX (x : Pt) (u : K) : Pt :=
  fun i => if i = 2 then u else x i

@[simp] theorem setX_self (x : Pt) : setX x (x 2) = x := by
  funext i
  by_cases hi : i = 2 <;> simp [hi, setX]

@[simp] theorem setX_setX (x : Pt) (u v) : setX (setX x u) v = setX x v := by
  funext i
  by_cases hi : i = 2 <;> simp [hi, setX]

theorem lineX (x : Pt) (t : K) :
    x + t • (Pi.single 2 1 : Pt) = setX x (x 2 + t) := by
  funext i
  by_cases hi : i = 2 <;> simp [hi, setX]

private theorem lifts_setX {L M : Type} [Reps L M] {S : Set L} {p : L → Pt} {u : L → K}
    (hp : LiftsOn p S) (hu : LiftsOn u S) :
    LiftsOn (fun t => setX (p t) (u t)) S := by
  refine .pi fun i => ?_
  by_cases hi : i = 2
  · simpa only [setX, ite_eq_left hi]
  · simpa only [setX, ite_eq_right hi] using hp.apply i

structure Slides (s : Window) (b : K) : Prop where
  level ⦃a c : Sky⦄ ⦃v⦄ : s.deck a c v → v 2 = 0
  through ⦃x : Pt⦄ : x ∈ s.zone → MapsTo (setX x) (uIcc b (x 2)) s.zone
  sweep ⦃U⦄ : U ∈ s.tests → ∀ t ∈ Icc (0:K) 1, ∃ V ∈ s.tests,
    MapsTo (fun z => (z.1, setX z.2 (b + (z.2 2 - b)*t))) U V

variable {b : K} [AddCommGroup A] [Module K A] [Prices A] [Cart A]

def prim (b : K) (f : Sky → Pt → A) (a : Sky) (x : Pt) : A :=
  integralZ (boxZ b (x 2)) fun u => f a (setX x u)

omit [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
theorem Reg.lifts_line (h : s.Reg f) (hs : s.Slides b)
    (a : Sky) (hx : x ∈ s.zone) :
    LiftsOn (fun u => f a (setX x u)) (boxZ b (x 2)).set := by
  rw [boxZ_set_k]
  exact (h.slice a).comp (lifts_setX (.const _) .id) (hs.through hx)

variable [IntegrationTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Reg.primitive (h : s.Reg f) (hs : s.Slides b) :
    s.Reg (prim b f) := by
  constructor
  · refine liftsOn_boxZ (.const b) (LiftsOn.id.snd.apply 2)
      (h.lifts.comp (.pair (.fst (.fst .id)) (lifts_setX (.snd (.fst .id)) (.snd .id))) ?_)
    rintro _ ⟨⟨-, hx⟩, hu⟩
    rw [boxZ_set_k] at hu
    exact ⟨trivial, hs.through hx hu⟩
  · intro U hU z hz hd
    refine arc_boxZ (.const b) (hz.snd.apply 2)
      (fun _ ht => h.lifts_line hs _ (s.interior hU (hd ht)).2) ?_
    intro u hu
    rw [unitZ_set_k] at hu
    obtain ⟨_, hv, hm⟩ := hs.sweep hU u hu
    suffices Arc (fun t => setX (z t).2 (b + ((z t).2 2 - b)*u)) from
      h.hol hv (hz.fst.pair this) (fun _ ht => hm (hd ht))
    refine arc_pi_iff.mpr fun i => ?_
    by_cases hi : i = 2
    · simp only [setX, ite_eq_left hi]
      exact (.add (.const _) (.mul (.sub (hz.snd.apply 2) (.const _)) (.const _)))
    · simpa only [setX, ite_eq_right hi] using hz.snd.apply i
  · intro a c v d y hy
    have hv := hs.level d
    simp only [prim, Pi.add_apply, hv, add_zero]
    apply integralZ_congr
    rw [boxZ_set_k]
    intro u hu
    have eq : setX (y+v) u = setX y u + v := by
      funext i
      by_cases hi : i = 2 <;> simp [setX, hi, hv]
    dsimp only
    rw [eq]
    exact h.per d (hs.through hy hu)

theorem Reg.D_prim (h : s.Reg f) (hs : s.Slides b) (a) (hx : x ∈ s.zone) :
    D 2 (prim b f a) x = f a x := by
  have hl := (h.slice a).comp (lifts_setX (.const x) .id) (mapsTo_preimage (setX x) s.zone)
  have near : NearZ (x 2) ((setX x) ⁻¹' s.zone) := by
    refine ⟨s.width, fun u hu => s.stable hx (show setX x u ∈ disc s.width x from ?_)⟩
    rw [mem_disc, high_pi_iff]
    intro i
    by_cases hi : i = 2
    · simpa only [Pi.sub_apply, setX, hi, ↓reduceIte] using (mem_disc.mp hu)
    · simp [setX, hi]
  have hd := (hasDifZ_primitive hl (hs.through hx) near).difZ
  rw [setX_self] at hd
  rw [← hd]
  apply difZ_congr_line
  refine .of_forall fun t => ?_
  rw [lineX]
  simp only [prim, setX_setX, smul_eq_mul, mul_one]
  rfl

theorem Reg.pay_prim [GenericAPI.BoundTheory] {p l : ℝ} (h : s.Reg f) (hs : s.Slides b)
    (hf : s.Pays p f) (hl : ∀ y ∈ s.zone, Price l (y 2 - b)) :
    s.Pays (p + l) (prim b f) := by
  rw [add_comm]
  intro a y hy
  refine price_integralZ_finite ?_ (h.lifts_line hs a hy) ?_
  · rw [boxZ_mass, Cart.content_k]
    exact hl y hy
  · rw [boxZ_set_k]
    exact fun _ hu => hf a _ (hs.through hy hu)

end Window

/-! ### Splitting -/

namespace Partition

open Window

variable {s : Window} {ι : Type} [Fintype ι] {Q : ι → Set Pt}

structure Quiet (s : Window) (b : K) (Q : ι → Set Pt) : Prop where
  stable : ∀ c x, x ∈ Q c → Q c ∈ hood x
  through : ∀ c x, x ∈ s.zone → x ∈ Q c → MapsTo (setX x) (uIcc b (x 2)) (Q c)

structure Easy (s : Window) (b : K) (length : ℝ) (g : Sky → MF) : Prop where
  slides : s.Slides b
  size : ∀ x ∈ s.zone, Price length (x 2 - b)
  length_pos : 0 < length
  width : 0 ≤ s.width
  gamma : s.Reg fun a => christ (g a)
  pay : s.Pays (-(length / 2)) fun a => christ (g a)
  slope (i j k l : I) : s.Pays (-(length / 2)) fun a =>
    D i (fun y => christ (g a) y j k l)

/-- Admissibility for adjoint transport. -/
private structure Own (s : Window) (Q : ι → Set Pt)
    (p : ℝ) (f : ι × Sky → Pt → K) : Prop where
  reg (c) : s.Reg fun a => f (c,a)
  paid (i) : ∀ x ∈ s.zone, Price p (f i x)
  quiet (c a) : ∀ x ∈ s.zone, x ∈ Q c → f (c,a) x = 0
  sum (a) : ∀ x ∈ s.zone, ∑ c, f (c,a) x = 0

variable {p : ℝ} {f : ι × Sky → Pt → K}

private theorem Own.mul (h : Own s Q p f) {g : Sky → Pt → K} {l : ℝ}
    (hg : s.Reg g) (hp : s.Pays (-l) g) :
    Own s Q (p-l) fun i x => g i.2 x * f i x where
  reg _ := hg.mul (h.reg _)
  paid _ x hx := ((hp _ x hx).mul (h.paid _ x hx)).mono (by linarith)
  quiet c a x hx hq := by rw [h.quiet c a x hx hq, mul_zero]
  sum a x hx := by dsimp only; rw [← Finset.mul_sum, h.sum a x hx, mul_zero]

variable {g : Sky → MF} {b : K} {l : ℝ} [ZoomTheory] [ArcTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

private def bank (e : Easy s b l g) (hq : Quiet s b Q) :
    Wrench.Bank (ι × Sky) where
  zone _ := s.zone
  stable := s.mem
  radial := 2
  metric i := g i.2
  niceΓ hx j k l :=
    ⟨_, (((e.gamma.apply j).apply k).apply l).localHol _ hx⟩
  len := l
  len_pos := e.length_pos
  freq := s.width
  freq_pos := e.width
  owns := Own s Q
  mono h pq := ⟨h.reg, fun i x hx => (h.paid i x hx).mono pq, h.quiet, h.sum⟩
  smooth h i _ hx := ⟨_, (h.reg i.1).localHol i.2 hx⟩
  pay h _ _ hx := h.paid _ _ hx
  zero _ := {
    reg := fun _ => .const _
    paid := fun _ _ _ => .zero
    quiet := fun _ _ _ _ _ => rfl
    sum := fun _ _ _ => Finset.sum_const_zero }

  add h k := {
    reg := fun _ => (h.reg _).add (k.reg _)
    paid := fun i x hx => (h.paid i x hx).add (k.paid i x hx)
    quiet := fun c a x hx hy => by rw [h.quiet c a x hx hy, k.quiet c a x hx hy, add_zero]
    sum := fun a x hx => by
      rw [Finset.sum_add_distrib, h.sum a x hx, k.sum a x hx, add_zero] }
  sub h k := {
    reg := fun _ => (h.reg _).sub (k.reg _)
    paid := fun i x hx => (h.paid i x hx).sub (k.paid i x hx)
    quiet := fun c a x hx hy => by rw [h.quiet c a x hx hy, k.quiet c a x hx hy, sub_zero]
    sum := fun a x hx => by
      rw [Finset.sum_sub_distrib, h.sum a x hx, k.sum a x hx, sub_zero] }
  gamma j k l h :=
    h.mul (((e.gamma.apply j).apply k).apply l)
      (fun a x hx => price_pi_iff.mp (price_pi_iff.mp (price_pi_iff.mp (e.pay a x hx) j) k) l)
  dGamma i j k l h :=
    h.mul ((((e.gamma.apply j).apply k).apply l).diff i) (e.slope i j k l)
  diff {p f} h i := {
    reg := fun _ => (h.reg _).diff i
    paid := fun j => (h.reg j.1).pay_D (fun _ => h.paid _) i j.2
    quiet := fun c a x hx hy => by
      rw [← D_const (x := x) i (0 : K)]
      exact (D_congr (nice_const _) (by
        filter_upwards [s.mem hx, hq.stable c x hy] using
          fun _ u v => (h.quiet c a _ u v).symm) _).symm
    sum := fun a x hx => by
      rw [← D_sum (fun c => show nice (f (c,a)) x from ⟨_, (h.reg c).localHol a hx⟩)]
      refine (D_congr (nice_const (0 : K)) ?_ i).symm.trans (D_const ..)
      filter_upwards [s.mem hx] using fun _ hy => (h.sum a _ hy).symm }
  half h := by
    simpa only [div_eq_inv_mul, map_inv₀, map_ofNat, sub_zero] using
      h.mul (l := 0) (.const (K.real 2⁻¹)) (fun _ _ _ => by rw [neg_zero]; exact Price.real (2⁻¹))
  primitive {p f} h :=
    ⟨fun i => prim b (fun a => f (i.1,a)) i.2, {
      reg := fun c => (h.reg c).primitive e.slides
      paid := fun i => (h.reg i.1).pay_prim e.slides (fun _ => h.paid _) e.size i.2
      quiet := fun c a x hx hy => by
        refine (integralZ_congr ?_).trans (integralZ_zero _)
        rw [boxZ_set_k]
        exact fun _ ht => h.quiet c a _ (e.slides.through hx ht) (hq.through c x hx hy ht)
      sum := fun a x hx => by
        simp only [prim]
        rw [← integralZ_sum]
        refine (integralZ_congr ?_).trans (integralZ_zero _)
        rw [boxZ_set_k]
        exact fun _ ht => h.sum a _ (e.slides.through hx ht) },
      fun i _ hx => (h.reg i.1).D_prim e.slides i.2 hx⟩

end Partition

/-- Vector density induced by differentiating a cutoff across a tensor density. -/
def spill (v : Pt → K) (F : MF) (x : Pt) (j : I) : K :=
  ∑ i, D i v x * F x i j

section
variable [ZoomTheory] (g : MF) {F R : MF} {x : Pt}

theorem div_smul {v : Pt → K} (hv : nice v x) (hf : niceM F x) :
    divDen g (fun y => v y • F y) x = v x • divDen g F x + spill v F x := by
  funext j
  simp only [divDen, EE.divDen, dm, Matrix.of_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, D_mul hv (hf _ _), Finset.sum_add_distrib, spill,
    mul_add, Finset.mul_sum]
  rw [add_assoc, add_comm]
  congr 2
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem div_sub (hf : niceM F x) (hr : niceM R x) :
    divDen g (fun y => F y - R y) x = divDen g F x - divDen g R x := by
  funext j
  simp only [divDen, EE.divDen, dm, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply,
    D_sub (hf ..) (hr ..), mul_sub, Finset.sum_sub_distrib]
  ring

end

theorem Window.Reg.niceM {s : Window} {F : Sky → MF} (hf : s.Reg F)
    (a) {x} (hx : x ∈ s.zone) : Cal.niceM (F a) x :=
  fun i j => ⟨_, (hf.entry i j).localHol a hx⟩

namespace Partition

open Window

variable {ι : Type} [Fintype ι]

/-- Regular tensor density at a given price. -/
structure Data (s : Window) (p : ℝ) (F : Sky → MF) : Prop where
  reg : s.Reg F
  paid : s.Pays p F
  symm (a) : ∀ x ∈ s.zone, (F a x).IsSymm

/-- Partition on the support of F, vanishing in quiet sectors. -/
structure Lights (s : Window) (Q : ι → Set Pt) (F : Sky → MF)
    (v : ι → Sky → Pt → K) : Prop where
  reg (c) : s.Reg (v c)
  paid (c) : s.Pays 0 (v c)
  sum : ∀ a, ∀ x ∈ s.zone, F a x ≠ 0 → ∀ᶠ y in hood x, ∑ c, v c a y = 1
  quiet (c) : ∀ a, ∀ x ∈ s.zone, F a x ≠ 0 → x ∈ Q c →
    ∀ᶠ y in hood x, v c a y = 0

variable {s : Window} {g F : Sky → MF} {v : ι → Sky → Pt → K}
  {Q : ι → Set Pt} {p : ℝ} [ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory]

private theorem flux (hf : Data s p F) (hv : Lights s Q F v) (j) :
    Own s Q (p - s.width) (fun i x => spill (v i.1 i.2) (F i.2) x j) where
  reg c := .sum fun k => ((hv.reg c).diff k).mul (hf.reg.entry k j)
  paid := by
    rintro ⟨c,a⟩ x hx
    exact Price.sum fun _ _ => (((hv.reg c).pay_D (hv.paid c) _ a x hx).mul
      (price_matrix_iff.mp (hf.paid a x hx) _ _)).mono (by linarith)
  quiet c a x hx hq := by
    simp only [spill]
    by_cases h : F a x = 0
    · simp [h]
    have n : nice (v c a) x := ⟨_, (hv.reg c).localHol a hx⟩
    exact Finset.sum_eq_zero fun _ _ => by
      rw [D_congr n (hv.quiet c a x hx h hq), D_const, zero_mul]
  sum a x hx := by
    simp only [spill]
    by_cases h : F a x = 0
    · simp [h]
    have n (c) : nice (v c a) x := ⟨_, (hv.reg c).localHol a hx⟩
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun _ _ => by
      rw [← Finset.sum_mul, ← D_sum n,
        D_congr (nice_sum n) (hv.sum a x hx h), D_const, zero_mul]

variable [IntegrationTheory] [GenericAPI.BoundTheory]

/--
Split a tensor density according to sectors so that the divergences
split too (up to high price). Merely multiplying by the partition of
unity leaves spill terms; we subtract a retarded wrench correction in
each sector. The corrections sum to zero and respect the quiet regions.

Loss: two derivatives. The target price `r` is arbitrary.
-/
theorem split {b : K} {l : ℝ} (e : Easy s b l g) (hq : Quiet s b Q)
    (hf : Data s p F) (hv : Lights s Q F v) (r : ℝ) :
    ∃ S : ι → Sky → MF,
      (∀ c, Data s (p - 2*s.width) (S c)) ∧
      (∀ a, ∀ x ∈ s.zone, ∑ c, S c a x = F a x) ∧
      (∀ c a, ∀ x ∈ s.zone, x ∈ Q c → S c a x = 0) ∧
      ∀ c a, ∀ x ∈ s.zone,
        Price r (divDen (g a) (S c a) x - v c a x • divDen (g a) (F a) x) := by
  obtain ⟨T, ht, hs, he⟩ := (bank e hq).solve
    (f := fun i => spill (v i.1 i.2) (F i.2)) (p := p - s.width) (flux hf hv) r
  change ∀ k j, Own s Q (p - s.width - s.width) (fun a x => T a x k j) at ht
  have reg (c) : s.Reg fun a => T (c,a) :=
    .matrix fun _ _ => (ht ..).reg c
  refine ⟨fun c a x => v c a x • F a x - T (c,a) x, ?_, ?_, ?_, ?_⟩
  · intro c
    refine ⟨((hv.reg c).smul hf.reg).sub (reg c), ?_,
      fun a _ hx => ((hf.symm a _ hx).smul _).sub (hs ..)⟩
    intro a x hx
    refine (((hv.paid c a x hx).smul (hf.paid a x hx)).mono (by linarith [e.width])).sub ?_
    exact price_matrix_iff.mpr fun i j => ((ht i j).paid _ x hx).mono (by linarith)
  · intro a x hx
    have hz : ∑ c, T (c,a) x = 0 :=
      Matrix.ext fun i j => (Matrix.sum_apply ..).trans ((ht i j).sum a x hx)
    rw [Finset.sum_sub_distrib, hz, sub_zero, ← Finset.sum_smul]
    by_cases h : F a x = 0
    · rw [h, smul_zero]
    rw [hood_self (hv.sum a x hx h), one_smul]
  · intro c a x hx hy
    have hz : T (c,a) x = 0 :=
      Matrix.ext fun i j => (ht i j).quiet c a x hx hy
    dsimp only
    rw [hz, sub_zero]
    by_cases h : F a x = 0
    · rw [h, smul_zero]
    rw [hood_self (hv.quiet c a x hx h hy), zero_smul]
  · intro c a x hx
    have n := hf.reg.niceM a hx
    have m : nice (v c a) x := ⟨_, (hv.reg c).localHol a hx⟩
    rw [div_sub _ (n.smul m) ((reg c).niceM a hx),
        div_smul _ m n, sub_right_comm, add_sub_cancel_left, ← neg_sub]
    exact (he (c,a) x hx).neg

end Partition

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade
