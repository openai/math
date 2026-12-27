module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Time
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Slope


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut

open Log Current Patch Patch.Space

universe u

/-- Data shared by the two panels. -/
structure Bench (p : Nat.Primes) where
  n : ℕ
  I : Type
  [fin : Finite I]
  [ord : LinearOrder I]
  x : I
  y : I
  ne : x ≠ y

variable {p : Nat.Primes}

namespace Bench
attribute [instance] fin ord

variable (σ : Bench p)

abbrev Tw := Twist σ.I (RefinedPole p) Seam
abbrev axis (i : Side) := i.axis σ.x σ.y
abbrev win (i : Side) : ℝ≥0 →+o Cut σ.Tw := window p (σ.axis i)
def square (m : ℝ≥0) : List (Cut σ.Tw) := [σ.win .fst m, σ.win .snd m]

lemma mem_square (m) (a) : a ∈ σ.square m ↔ ∃ i, a = σ.win i m := by
  simp only [square, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl|rfl) <;> exact ⟨_,rfl⟩
  · rintro ⟨(_|_),rfl⟩; exact .inl rfl; exact .inr rfl

abbrev fee (E : Cut Seam) : Cut σ.Tw := seamCut σ.x σ.y E
abbrev cost (x y : ℝ≥0) (E : Cut Seam) := σ.win .fst x + σ.win .snd y + σ.fee E

end Bench

/-- A refinement, level, block, two axes, exact test. -/
structure Panel (σ : Bench p) where
  R : Realization
  [world : R.World]
  z : ℝ
  M : Refinement R z p p
  B : AxBlock (Refinement.Axis z) σ.I
  F : Obj (RawOver (M.palettePlus σ.n B.s)) ⥤ AddCommGrpCat.{u}
  [add : F.Additive]
  [left : PreservesFiniteLimits F]
  [right : PreservesFiniteColimits F]

variable {σ : Bench p}

namespace Panel

attribute [instance] world add left right

variable (P : Panel σ)

abbrev X := (P.M.fplus σ.n).mat P.B
abbrev layer := P.M.pairLayer σ.n P.B σ.ne
abbrev slot (m : ℝ≥0) := QSlot P.X (σ.square m)

lemma killed (m) (i) : QSlot.Killed (P.slot m) (σ.win i m) :=
  QSlot.killed _ ((σ.mem_square ..).mpr ⟨_,rfl⟩)

lemma live (m) : QSlot.Live P.X (pins p σ.x σ.y) (σ.square m) :=
  live_windows (P.killed m .fst) (P.killed m .snd)

lemma restr {m n} (h : m ≤ n) : QSlot.Restr P.X (σ.square n) (σ.square m) := by
  intro d hd
  obtain ⟨i,rfl⟩ := (σ.mem_square ..).mp hd
  exact (P.killed m i).mono ((σ.win i).monotone' h)

/-- Evaluated square box. -/
abbrev Box (m : ℝ≥0) := test (P.slot m) P.F

abbrev Op (m) := Map (P.Box m) (P.Box m)

def π {m n} (h : m ≤ n) : Map (P.Box n) (P.Box m) :=
  testNat (QSlot.res P.X _ _ (P.restr h)) P.F

def watch (m) : Ops P.X σ.x σ.y →+* P.Op m :=
  (testEnd _ P.F).comp (TowerEnd.slot _ (P.live m))

lemma watch_eq (m a) :
    P.watch m a = testNat (TowerEnd.slot _ (P.live m) a) P.F :=
  rfl

def proj (m) : Events (Pair p) (P.Op m) :=
  P.layer.proj.map (P.watch m)

lemma proj_eq (m s) :
    P.proj m s = P.watch m (P.layer.proj s) :=
  rfl

def scalar (m) (i : Side) : AInf p →+* P.Op m :=
  (P.watch m).comp (P.layer.scalar i)

lemma scalar_eq (m i a) :
    P.scalar m i a = P.watch m (P.layer.scalar i a) :=
  rfl

lemma proj_scalar (m s i a) :
    Commute (P.proj m s) (P.scalar m i a) :=
  (P.layer.commute_proj_act ..).map (P.watch m)

lemma scalar_commute (m i j a b) :
    Commute (P.scalar m i a) (P.scalar m j b) :=
  (P.layer.commute_act ..).map (P.watch m)

lemma p_pow (m) : (p : P.Op m) ^ σ.n = 0 := by
  rw [← map_natCast (P.watch m), ← map_pow, P.layer.p_pow', _root_.map_zero]

lemma π_watch {m n} (h : m ≤ n) (a z) :
    P.π h (P.watch n a z) = P.watch m a (P.π h z) := by
  rw [π, watch_eq, watch_eq, ← Map.comp_apply, ← Map.comp_apply,
    ← testNat_comp, ← testNat_comp]
  rw [a.res_slot _ _ (P.live n) (P.restr h)]

lemma π_proj {m n} (h : m ≤ n) (s z) :
    P.π h (P.proj n s z) = P.proj m s (P.π h z) :=
  P.π_watch ..

lemma π_scalar {m n} (h : m ≤ n) (i a z) :
    P.π h (P.scalar n i a z) = P.scalar m i a (P.π h z) :=
  P.π_watch ..

abbrev seam (m) (E : Cut Seam) : P.Op m := (P.Box m).shift (σ.fee E)
abbrev shift (m x y : ℝ≥0) (E : Cut Seam) : P.Op m := (P.Box m).shift (σ.cost x y E)

lemma shift_zero (m E) : P.shift m 0 0 E = P.seam m E := by
  simp [shift, Bench.cost, seam]

end Panel

/-! ## Phase pairs and labels -/

/-- Lifted pair (a limit of time and Galois data). -/
abbrev Dial := TimeAxis × TimeAxis

def reps : Pair p → Dial := fun z => (z.1.rep, z.2.rep)

@[fun_prop]
lemma measurable_reps : Measurable (reps (p := p)) :=
  (Phase.measurable_rep.comp measurable_fst).prodMk
    (Phase.measurable_rep.comp measurable_snd)

/-- Representative convergence, uniformly on events. -/
structure Focus (U : ℕ → Set (Pair p)) (a : Dial) : Prop where
  meas (i) : MeasurableSet (U i)
  near {W} (h : W ∈ 𝓝 a) : ∀ᶠ i in atTop, ∀ z ∈ U i, reps z ∈ W

def label (a : Dial) (i : WeilGroup p) : TimeAxis :=
  a.1 * WeilGroup.deck i / a.2

/-- The data matching two limiting pairs (label coincidence, same two places). -/
structure Coincides (a b : Dial) (r s : GalAbs ℚ_[p]) (d : ℤ) : Prop where
  fst : a.1.g * (ratPlace p).loc r = b.1.g
  snd : a.2.g * (ratPlace p).loc s = b.2.g
  witness : ∃ j : WeilGroup p, j.deg = d ∧ WeilGroup.gal j = r/s ∧
    label a j = label b (1 : WeilGroup p)

/-- Per valuation, in window units. `qy` incorporates winding. -/
def qx (a : Dial) := Real.exp (-a.1.t)
def qy (p : Nat.Primes) (a : Dial) (d : ℤ) := Real.exp (-a.2.t) * (p : ℝ)^d

lemma qx_pos (a) : 0 < qx a := Real.exp_pos _
lemma qy_pos (p a d) : 0 < qy p a d :=
  mul_pos (Real.exp_pos _) (zpow_pos (by exact_mod_cast p.2.pos) _)

lemma Coincides.ratio {a b} {r s : GalAbs ℚ_[p]} {d}
    (h : Coincides a b r s d) :
    qy p a d / qy p b 0 = qx a / qx b := by
  obtain ⟨j,hj,-,e⟩ := h.witness
  have e' := congrArg TimeType.t e
  simp [label, hj, Phase.period] at e'
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
  have ep : (p : ℝ)^d = Real.exp (d * Real.log p) := by
    rw [← Real.log_zpow, Real.exp_log (zpow_pos hp _)]
  simp only [qy, qx, ep, zpow_zero, mul_one, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  linarith

namespace Panel

variable (P P' : Panel σ)

/-! ## Seam squeeze -/

/-- Integral steps; `w` is divisible by a large power of p. -/
def Dop (m) (r s : GalAbs ℚ_[p]) (d : ℤ) (i : WeilGroup p) (A : Cyc.Chart p)
    (w : ℕ) : P.Op m :=
  (P.scalar m .fst (AInf.teich (r • i.hatTilt A.t)) -
   P.scalar m .snd (AInf.teich (s • (TiltInt.phi ^ d) A.t))) ^ w

/-- Seam squeeze goals: strict step propagation and the no-share test. -/
structure Squeeze : Prop where
  step (m m') {U V : ℕ → Set (Pair p)} {a b r s d}
    (hu : Focus U a) (hv : Focus V b) (co : Coincides (p := p) a b r s d)
    {θ : ℝ} (hθ : 0 < θ)
    {w w' : ℕ} (hw : p.val ^ σ.n ∣ w) (hw' : p.val ^ σ.n ∣ w')
    (hlt : (w' : ℝ) < θ * qx a / qx b * w)
    (i : WeilGroup p) (hi : i.deg = 0) (A : Cyc.Chart p) :
      ∃ E E' : Cut Seam, ∃ c : ℝ, 0 < c ∧ c < θ ∧ E'.val = c • E.val ∧
        ∀ᶠ t in atTop,
          (∀ z, ∃ u, P.seam m E u = P.Dop m r s d i A w (P.proj m (U t) z)) ∧
          (∀ z, ∃ u, P'.Dop m' 1 1 0 i A w' u = P'.seam m' E' (P'.proj m' (V t) z))
  apart (m m') {U V : ℕ → Set (Pair p)} {a b}
    (hu : Focus U a) (hv : Focus V b)
    (disj : ∀ i : WeilGroup p, label a i ≠ label b (1 : WeilGroup p))
    {c : ℝ} (hc : 0 < c) :
      ∃ E E' : Cut Seam, E'.val = c • E.val ∧
        ∀ᶠ t in atTop,
          (∀ z, ∃ u, P.seam m E u = P.proj m (U t) z) ∧
          (∀ z, P'.seam m' E' (P'.proj m' (V t) z) = 0)

/-! ## Sharp small blocks -/

/--
The two-box map `f` is based on boxes with starts at `-n`
in window units. A cost of `x,y` on those boxes takes us to
costs `x-n,y-n` relative to the standard base.
-/
def Sends (J : Slope) (n : ℝ≥0) {m m'} (f : P.Box m →+ P'.Box m') : Prop :=
  ∀ x y x' y' : ℝ≥0, ∀ E E' : Cut Seam,
    (∀ t ∈ J, (x' : ℝ) - n ≤ t * (x - n : ℝ) ∧
              (y' : ℝ) - n ≤ t * (y - n : ℝ) ∧ E'.val ≤ t • E.val) →
    ∀ z, ∃ u, P'.shift m' x' y' E' u = f (P.shift m x y E z)

/-- Can move to wider boxes receding backwards. -/
def Lifts (J : Slope) (α : ℝ≥0) {m m'} (g : P.Box m →+ P'.Box m') : Prop :=
  ∀ (n : ℝ≥0) (hn : m ≤ 3*n/α) (hn' : m' ≤ 2*n),
    ∃ f h : P.Box (3*n/α) →+ P'.Box (2*n),
      P.Sends P' J n f ∧
      (∀ z, f (P.shift _ n n 0 z) = P'.shift _ n n 0 (h z)) ∧
      (∀ z, P'.π hn' (h z) = g (P.π hn z))

def block {m m'} (g : P.Box m →+ P'.Box m') (u v : Set (Pair p)) :
    P.Box m →+ P'.Box m' :=
  (P'.proj m' v).toAddMonoidHom.comp (g.comp (P.proj m u).toAddMonoidHom)

lemma block_apply {m m'} (g : P.Box m →+ P'.Box m') (u v z) :
    P.block P' g u v z = P'.proj m' v (g (P.proj m u z)) :=
  rfl

/--
Blocked sharpness goal. Phase scalars on x, with source orientation
`r`. If `θ * qx a / qx b` is not a power of p, then the blocked
map eventually vanishes (take `v = 0`, `v' = 1`).
-/
def SharpBlocks : Prop :=
  ∀ {m m'} {U V : ℕ → Set (Pair p)} {a b r s d},
    Focus U a → Focus V b → Coincides (p := p) a b r s d →
  ∀ {θ : ℝ} {α : ℝ≥0} (J : ℕ → Slope),
    0 < θ → 0 < α → (∀ i, (α : ℝ) ≤ (J i).lo) → (∀ i, (J i).hi ≤ 1) →
    Tendsto (fun i => (J i).lo) atTop (𝓝 θ) →
    Tendsto (fun i => (J i).hi) atTop (𝓝 θ) →
  ∀ (g : ℕ → P.Box m →+ P'.Box m'),
    (∀ i, P.Lifts P' (J i) α (g i)) →
  ∀ v v' : AInf p,
    (∀ k : ℤ, θ * qx a / qx b = (p : ℝ)^k → v' = (AInf.phi ^ k) v) →
  ∀ᶠ i in atTop, ∀ z,
    P.block P' (g i) (U i) (V i) (P.scalar m .fst (r • v) z) =
      P'.scalar m' .fst v' (P.block P' (g i) (U i) (V i) z)

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
