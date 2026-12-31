module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.JPlane

/-!
# Local packets

Exact wave fronts for the station estimate of a long word
(ADS, "The primary slots and the cost of a long word").

We test a field against a modulated bump. The price of
the response (mean, not integral) tells us the cost seen in that
direction. Key device to keep the price loss **zero** on the
good stretches of a long word:

* allow center and frequency to move, but only by a positive
  power (strictly higher valuation) at the scale of the picture
  (they still pin down every characteristic and incidence
  test);
* use a **strict** threshold on the price of the response.

This lets us localize quite precisely and spend a tiny positive
power, e.g. in a convolution argument: refine into packets that are
only a tiny power longer than the wavelength, keeping the strict
price predicate at the given center and frequency.

`Grab N f X k p`: we see f to price strictly worse than p.
Spacetime arguments are free in K; f global as a function.
`Screen N f X` is the local regularity demand.
The main laws are in `PacketTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

section
variable [Zoom]

/-- Assume regularity locally, at rates ≤ `mon (-N)`. -/
structure Screen (N : ℝ) (f : X4 → KC) (X : X4) : Prop where
  lifts : LiftsOn f (disc 0 X)
  hol : ∀ Y ∈ disc 0 X, Hol f (disc N Y)

/-- Test at actual center `Y`, packet width `w` (`mon w`). -/
structure Spot (w : ℝ) (Y : X4) (a : X4 → KC) : Prop where
  lifts : Lifts a
  hol : ∀ x, Hol a (disc w x)
  price : Price 0 a
  support : ∀ x, a x ≠ 0 → Price w (x - Y)

/-- Response by pairing, including the scale normalization. -/
def response (w : ℝ) (v : X4) (a : X4 → KC) (f : X4 → KC) : KC :=
  mon (-(4*w)) • ∫ᶻ x, (a x * KC.phase (-(v ⬝ᵥ x))) * f x

/-- Local packet witness at center X and **normalized**
covector k, strictly exceeding the price budget p. -/
def Grab (N : ℝ) (f : X4 → KC) (X k : X4) (p : ℝ) : Prop :=
  ∃ w ∈ Set.Ioo (N/2) N, ∃ Y ∈ disc 0 X, ∃ k' ∈ disc 0 k, ∃ a,
    Spot w Y a ∧ ¬Price p (response w (mon (-N) • k') a f)

def GrabM (N : ℝ) (f : X4 → Matrix (Fin 4) (Fin 4) KC) (X k : X4) (p : ℝ) : Prop :=
  ∃ i j, Grab N (fun x => f x i j) X k p

/-- The plane null cone symbol. -/
def char (p : Plane) (X k : X4) : K :=
  2 * k 1 * k 3 + k 2 ^ 2 +
    ((k 0 - p.B (X 3) * X 2 * k 1) / p.A (X 3)) ^ 2 - p.C (X 3) * X 2 ^ 2 * k 1 ^ 2

namespace Grab
variable {N : ℝ} {f g : X4 → KC} {X Y k k' : X4} {p p' : ℝ}

theorem mono (h : Grab N f X k p) (hle : p ≤ p') : Grab N f X k p' := by
  obtain ⟨w, hw, z, hz, l, hl, a, ha, hr⟩ := h
  exact ⟨w, hw, z, hz, l, hl, a, ha, fun e => hr (e.mono hle)⟩

theorem rebase (h : Grab N f X k p) (hy : Y ∈ disc 0 X) : Grab N f Y k p := by
  unfold Grab
  rw [disc_eq hy]
  exact h

theorem shift (h : Grab N f X k p) (hk : k' ∈ disc 0 k) : Grab N f X k' p := by
  unfold Grab
  rw [disc_eq hk]
  exact h

theorem congr (h : Grab N f X k p) (hfg : Set.EqOn f g (disc 0 X)) : Grab N g X k p := by
  obtain ⟨w, hw, z, hz, l, hl, a, ha, hr⟩ := h
  refine ⟨w, hw, z, hz, l, hl, a, ha, ?_⟩
  have e : response w (mon (-N) • l) a f = response w (mon (-N) • l) a g := by
    apply congrArg (_ • ·)
    apply integralZ_congr
    intro x _
    dsimp
    by_cases h0 : a x = 0
    · rw [h0, zero_mul, zero_mul, zero_mul]
    · rw [hfg]
      rw [← disc_eq hz]
      exact ⟨w, by linarith [hw.1, hw.2], ha.support x h0⟩
  rwa [← e]

theorem zero (h : Grab N (fun _ => 0) X k p) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, hr⟩ := h
  simp only [response, mul_zero, integralZ_zero, smul_zero] at hr
  exact hr Price.zero

theorem add (h : Grab N (fun x => f x + g x) X k p) :
    Grab N f X k p ∨ Grab N g X k p := by
  obtain ⟨w, hw, z, hz, l, hl, a, ha, hr⟩ := h
  have bad : ¬Price p (response w (mon (-N) • l) a f +
      response w (mon (-N) • l) a g) := by
    simpa only [response, mul_add, integralZ_add, smul_add] using hr
  by_cases hg : Price p (response w (mon (-N) • l) a g)
  · exact .inl ⟨w, hw, z, hz, l, hl, a, ha, fun hf => bad (hf.add hg)⟩
  · exact .inr ⟨w, hw, z, hz, l, hl, a, ha, hg⟩

theorem scalar {c : KC} (h : Grab N (fun x => c * f x) X k p) (hc : Price p' c) :
    Grab N f X k (p-p') := by
  obtain ⟨w, hw, z, hz, l, hl, a, ha, hr⟩ := h
  refine ⟨w, hw, z, hz, l, hl, a, ha, fun e => hr ?_⟩
  convert hc.mul e using 1
  · abel
  unfold response
  rw [mul_smul_comm, show c * _ = (LinearMap.mul K KC c) _ from rfl, map_integralZ]
  apply congrArg (_ • ·)
  exact integralZ_congr (fun _ _ => mul_left_comm _ _ _)

theorem sum {ι : Type*} {s : Finset ι} {u : ι → X4 → KC}
    (h : Grab N (fun x => ∑ i ∈ s, u i x) X k p) :
    ∃ i ∈ s, Grab N (u i) X k p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (zero (by simpa using h))
  | insert i s hn ih =>
    simp only [Finset.sum_insert hn] at h
    obtain h|h := h.add
    · exact ⟨i, Finset.mem_insert_self .., h⟩
    obtain ⟨j, hj, v⟩ := ih h
    exact ⟨j, Finset.mem_insert_of_mem hj, v⟩

end Grab

/-!
## Contract: packet calculus

* `Grab.freq`: band bound. Slow bumps only show at zero residue frequency (`slow`).
* `Grab.mul`: multiplication: both price and frequency split exactly.
* `Grab.der`: differentiation costs a single factor at scale `N`.
* `Screen.see`, `Grab.point`: the union over frequencies is the local sup;
  these are strict threshold tests.
* `Grab.tangent`: can read a linear relation on momentum (e.g. toric labels).
* `Grab.integral`: a useful Fubini, e.g. for handling frequency sums.
-/

end

class PacketTheory : Prop where
  freq [Zoom] {N : ℝ} {f : X4 → KC} {X k : X4} {p : ℝ}
    (h : Grab N f X k p) (sf : Screen N f X) : Price 0 k
  point [Zoom] {N : ℝ} {f : X4 → KC} {X k : X4} {p : ℝ}
    (h : Grab N f X k p) (sf : Screen N f X) :
    ∃ Y ∈ disc 0 X, ¬Price p (f Y)
  see [Zoom] {N : ℝ} {f : X4 → KC} {X : X4} {p : ℝ}
    (sf : Screen N f X) (hn : 0 < N) (bad : ¬Price p (f X)) :
    ∃ k, Grab N f X k p
  mul [Zoom] {N : ℝ} {f g : X4 → KC} {X k : X4} {p : ℝ}
    (h : Grab N (fun x => f x * g x) X k p)
    (sf : Screen N f X) (sg : Screen N g X) :
    ∃ k₁ k₂ p₁ p₂, k₁ + k₂ = k ∧ p₁ + p₂ = p ∧
      Grab N f X k₁ p₁ ∧ Grab N g X k₂ p₂
  der [Zoom] {N : ℝ} {f : X4 → KC} {v X k : X4} {p : ℝ}
    (h : Grab N (fun x => difZ f x v) X k p)
    (sf : Screen N f X) (hv : Price 0 v) :
    Grab N f X k (p + N)

  star [Zoom] {N : ℝ} {f : X4 → KC} {X k : X4} {p : ℝ}
    (h : Grab N (fun x => conj (f x)) X k p) :
    Grab N f X (-k) p
  slow [Zoom] {N M : ℝ} {f : X4 → KC} {X k : X4} {p : ℝ}
    (h : Grab N f X k p) (sf : Screen M f X) (hm : M < N) :
    High 0 k
  tangent [Zoom] {N : ℝ} {f : X4 → KC} {v X k : X4} {p : ℝ} {c : K}
    (h : Grab N f X k p) (sf : Screen N f X) (hv : Price 0 v)
    (eqn : ∀ y ∈ disc 0 X, difZ f y v = c • (KC.I * f y)) :
    High 0 ((k ⬝ᵥ v) - mon N * c)
  integral [Zoom] {A R : Type} [Reps A R]
    {N : ℝ} {μ : MeasureZ A} [μ.Finite] {f : A → X4 → KC} {X k : X4} {p q : ℝ}
    (h : Grab N (fun x => ∫ᶻ i, f i x ∂μ) X k p)
    (lift : LiftsOn (Function.uncurry f) (μ.set ×ˢ disc 0 X))
    (cost : Price q μ.mass) :
    ∃ i ∈ μ.set, Grab N (f i) X k (p - q)

  screen_const [Zoom] (N : ℝ) (c : KC) (X : X4) : Screen N (fun _ => c) X
  screen_add [Zoom] {N : ℝ} {f g : X4 → KC} {X : X4}
    (hf : Screen N f X) (hg : Screen N g X) :
    Screen N (fun x => f x + g x) X
  screen_mul [Zoom] {N : ℝ} {f g : X4 → KC} {X : X4}
    (hf : Screen N f X) (hg : Screen N g X) :
    Screen N (fun x => f x * g x) X
  screen_der [Zoom] {N : ℝ} {f : X4 → KC} {X : X4}
    (hf : Screen N f X) (hn : 0 ≤ N) (v : X4) :
    Screen N (fun x => difZ f x v) X

namespace Screen
export PacketTheory (see)
end Screen

namespace Grab
export PacketTheory (freq point mul der star slow tangent integral)
end Grab

variable [PacketTheory] [Zoom]

namespace Screen

theorem const (N : ℝ) (c : KC) (X : X4) : Screen N (fun _ => c) X :=
  PacketTheory.screen_const ..

variable {N : ℝ} {f g : X4 → KC} {X : X4}

theorem add (hf : Screen N f X) (hg : Screen N g X) :
    Screen N (fun x => f x + g x) X := PacketTheory.screen_add hf hg

theorem mul (hf : Screen N f X) (hg : Screen N g X) :
    Screen N (fun x => f x * g x) X := PacketTheory.screen_mul hf hg

theorem der (hf : Screen N f X) (hn : 0 ≤ N) (v : X4) :
    Screen N (fun x => difZ f x v) X := PacketTheory.screen_der hf hn v

end Screen

variable {N M : ℝ} {f g : X4 → KC} {X k : X4} {p q : ℝ}

omit [PacketTheory] in
theorem Screen.mono (hf : Screen N f X) (hle : N ≤ M) : Screen M f X where
  lifts := hf.lifts
  hol Y hY _ ha hr := hf.hol Y hY ha (fun _ hx => (mem_disc.mp (hr hx)).mono hle)

/-- Multiplication by a slow coefficient. -/
theorem Grab.by_mul (h : Grab N (fun x => g x * f x) X k p)
    (sf : Screen N f X) (sg : Screen M g X) (hm : M < N)
    (budget : ∀ x ∈ disc 0 X, Price q (g x)) :
    Grab N f X k (p-q) := by
  obtain ⟨k₁, k₂, p₁, p₂, rfl, rfl, hg, hf⟩ := h.mul (sg.mono hm.le) sf
  have h₁ : q < p₁ := by
    by_contra! hle
    obtain ⟨y, hy, hbad⟩ := hg.point (sg.mono hm.le)
    exact hbad ((budget y hy).mono hle)
  refine (hf.shift ?_).mono (by linarith)
  rw [mem_disc, add_sub_cancel_right]
  exact hg.slow sg hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
