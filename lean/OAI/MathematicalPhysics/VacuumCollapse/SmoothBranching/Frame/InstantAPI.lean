module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot

/-!
# Instantaneous identities for the aligning field: API

These are pointwise-in-time results (Hc4/6; V.F1). In particular:

* The factory computes the field smoothly from finite-dimensional data
  (metric spatial jet and time derivative; OK slot; rates). Its derivative
  computes `lin`.
* Transformation rules for metric changes and gauge actions.
* Vanishing conditions on the Hamiltonian and the pulled-back principal
  coefficient, including high pure angular orders.
* A slot evolution induces ray and angular column evolution, even without
  matching spin.

Screen rotation results are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev Tape (a : ℕ) :=
  (Taylor.through (Fin 3) a → Mat 4 4) × Mat 4 4

variable {a : ℕ}

/-- Spatial jet of order a, plus time derivative at a point. -/
def tape (a : ℕ) (g : Met) (z : V 4) : Tape a :=
  (Taylor.pack _ (fun x => g (z + tx 0 x)), pd 0 g z)

/-- Fill out as a polynomial. -/
def fake (T : Tape a) (z : V 4) : Mat 4 4 :=
  Taylor.unpack T.1 (sp z) + z 0 • T.2

def tapeOK (T : Tape a) : Prop := Sliced (fake T 0)

def factory (v : Tape a × Rates × Slot a) : Slot a :=
  field (fun z => fake v.1 (z - v.2.2.pt 0)) v.2.1 0 v.2.2

/-- Pure dilation (spin untouched). -/
def Rates.pure (d : Rates) : Rates := (d.κ, d.b, 0)

/-- Aligned angular velocity (at zero aligned slope). -/
def Slot.Hp (s u : Slot a) (g : Met) (t : ℝ) (x : V 3) : V 2 :=
  sp (Bichar.vel (s.metric u g t x) (tx 1 0))

/-- Conditions on the aligned Hamiltonian. -/
structure HGood (r : Rates) (s u : Slot a) (g : Met) (t : ℝ) : Prop where
  zero : s.H u g t 0 0 = 0
  radial : pd 0 (fun x => s.H u g t x 0) 0 = r.κ
  pure : Taylor.cut a (fun θ => s.H u g t (tx 0 θ) 0) = 0
  vel : s.Hp u g t 0 = 0
  jac : jacmat (fun θ => s.Hp u g t (tx 0 θ)) 0 = Matrix.diagonal r.b

structure Targets (a : ℕ) (r : Rates) (W : V 3 → Mat 4 4) : Prop where
  vv : W 0 1 1 = 0
  radial : pd 0 (fun x => W x 1 1) 0 = 2 * r.κ * W 0 0 1
  pure : Taylor.cut a (fun θ : V 2 => W (tx 0 θ) 1 1) = 0
  mixed (i : Fin 2) : W 0 i.succ.succ 1 = 0
  diag (i j : Fin 2) :
    pd j.succ (fun x => W x i.succ.succ 1) 0 = (if i = j then r.b i else 0) * W 0 0 1

/-- Angular column in phase space, based at `s.ray`. -/
def Slot.col (s : Slot a) (i : Fin 2) : Phase :=
  pd i (fun θ => (s.profile θ, s.normal θ)) 0

/-- Derivative identities along a slot path, at one instant.
For angular columns we record just the spatial part. -/
structure Kinematic (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) : Prop where
  pt : HasDerivAt (fun τ => (s τ).pt τ)
    (tang (g ((s t).pt t)) (s t).ray.2) t
  ray : HasDerivAt (fun τ => (s τ).ray)
    (Bichar.field g (t, (s t).ray) + (0, r.κ • (s t).ray.2)) t
  slope : HasDerivAt (fun τ => (s τ).slope)
    (let p := tx 1 (s t).slope
     fderiv ℝ slopeOf p (force g ((s t).pt t) p)) t
  col (i : Fin 2) : HasDerivAt (fun τ => ((s τ).col i).1)
    (fderiv ℝ (fun e : Phase => Bichar.vel (g (tx t e.1)) e.2)
      (s t).ray ((s t).col i) - r.b i • ((s t).col i).1) t

/-! ## Contract -/

class InstantAPI : Prop where
  fake_tape (a : ℕ) (g : Met) (z : V 4) : fake (tape a g z) 0 = g z
  cd_factory {a : ℕ} (ha : 2 ≤ a) {T : Tape a} (ht : tapeOK T)
      (r : Rates) {s : Slot a} (hs : s.OK) :
      ContDiffAt ℝ ∞ factory (T, r, s)
  factory_tape {a : ℕ} (ha : 2 ≤ a) {s : Slot a} (hs : s.OK) {t : ℝ} {g : Met}
      (hg : Sliced (g (s.pt t))) (hc : ContDiffAt ℝ a g (s.pt t)) (r : Rates) :
      factory (tape a g (s.pt t), r, s) = field g r t s
  factory_X {a : ℕ} (ha : 2 ≤ a) {s : Slot a} (hs : s.OK) {T T' : Tape a}
      (ht : tapeOK T) (he : T.1 = T'.1) (r : Rates) :
      (factory (T, r, s)).X = (factory (T', r, s)).X
  field_addSpin {a : ℕ} (g : Met) (r : Rates) (t : ℝ) (s : Slot a) (φ : ℝ) :
      field g r t (s.addSpin φ) = field g r t s
  field_dilate {a : ℕ} (ha : 2 ≤ a) {g : Met} {t : ℝ} {s : Slot a}
      (hg : Good g t s) (r : Rates) {d : Rates} (hd : d.normsOK) :
      field g r t (s.dilate d) = (field g r t s).dilate d.pure
  field_conformal {a : ℕ} (ha : 2 ≤ a) {g f : Met} {t : ℝ} {s : Slot a}
      (hg : Good g t s) (hf : Good f t s)
      (he : ∀ᶠ z in 𝓝 (s.pt t), ∃ c : ℝ, 0 < c ∧ f z = c • g z) (r : Rates) :
      field f r t s = field g r t s
  /-- Slice-local change of shift. -/
  field_ham_shift {a : ℕ} (ha : 2 ≤ a) {g f : Met} {t : ℝ} {s : Slot a}
      (hg : Good g t s) (hf : Good f t s) {w : Slot a}
      (he : ∀ᶠ x in 𝓝 0, ∀ p : V 3, p ≠ 0 →
        ham (f (tx t (s.X x))) p = ham (g (tx t (s.X x))) p + p ⬝ᵥ w.X x) (r : Rates) :
      (field f r t s).X = Slot.X (field g r t s + w)
  field_shift {a : ℕ} (ha : 2 ≤ a) {g : Met} {t P : ℝ} {s : Slot a}
      (hg : Good g (t + P) s) (r : Rates) :
      field (shift P g) r t s = field g r (t + P) s

  /-- Linearization via the factory, including recentering of the tape. -/
  lin_factory {a : ℕ} (ha : 2 ≤ a) {g k : Met} {t : ℝ} {s : Slot a}
      (hg : Good g t s) (hk : ContDiffAt ℝ a k (s.pt t)) (r d : Rates) (w : Slot a) :
      lin g r t s k d w =
        fderiv ℝ factory (tape a g (s.pt t), r, s)
          (tape a k (s.pt t) + fderiv ℝ (tape a g) (s.pt t) (tx 0 (w.X 0)), d, w)
  lin_add {a : ℕ} (ha : 2 ≤ a) {g k k' : Met} {t : ℝ} {s : Slot a}
      (hg : Good g t s) (hk : ContDiffAt ℝ a k (s.pt t))
      (hk' : ContDiffAt ℝ a k' (s.pt t)) (r d d' : Rates) (w w' : Slot a) :
      lin g r t s (k+k') (d+d') (w+w') = lin g r t s k d w + lin g r t s k' d' w'
  lin_smul {a : ℕ} (ha : 2 ≤ a) {g k : Met} {t : ℝ} {s : Slot a}
      (hg : Good g t s) (hk : ContDiffAt ℝ a k (s.pt t))
      (r d : Rates) (w : Slot a) (c : ℝ) :
      lin g r t s (c • k) (c • d) (c • w) = c • lin g r t s k d w
  field_hasDerivAt {a : ℕ} (ha : 2 ≤ a) {g k : Met} {t : ℝ} {s : Slot a}
      (hg : Good g t s) (hk : ContDiffAt ℝ a k (s.pt t))
      (r d : Rates) (w : Slot a) :
      HasDerivAt (fun z : ℝ => field (g + z • k) (r + z • d) t (s + z • w))
        (lin g r t s k d w) 0
  field_path_deriv {a : ℕ} (ha : 2 ≤ a) {g : ℝ → Met} {k : Met}
      {s : ℝ → Slot a} {r : ℝ → Rates} {w : Slot a} {d : Rates} {t y : ℝ}
      (hg : Good (g y) t (s y))
      (hc : ContDiffAt ℝ (a + 1 : ℕ) (fun x => g x.1 x.2) (y, (s y).pt t))
      (hk : ∀ᶠ z in 𝓝 ((s y).pt t), HasDerivAt (fun x => g x z) (k z) y)
      (hs : HasDerivAt s w y) (hr : HasDerivAt r d y) :
      HasDerivAt (fun x => field (g x) (r x) t (s x)) (lin (g y) (r y) t (s y) k d w) y
  tendsCAt_tape {a n : ℕ} (ha : 2 ≤ a)
      {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {l : Filter ι} {gi : ι → E → Met} {g : E → Met} {x : E × V 4}
      (hg : TendsCAt (n + a : ℕ) l (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2) x) :
      TendsCAt n l (fun i y => tape a (gi i y.1) y.2) (fun y => tape a (g y.1) y.2) x
  tendsCAt_field {a n : ℕ} (ha : 2 ≤ a)
      {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {x : E}
      {gi : ι → E → Met} {g : E → Met} {ti : ι → E → ℝ} {t : E → ℝ}
      {ri : ι → E → Rates} {r : E → Rates} {si : ι → E → Slot a} {s : E → Slot a}
      (ht : TendsCAt n l ti t x) (hr : TendsCAt n l ri r x) (hs : TendsCAt n l si s x)
      (hc : TendsCAt (n + a : ℕ) l (fun i y => gi i y.1 y.2)
        (fun y => g y.1 y.2) (x, (s x).pt (t x)))
      (hg : Sliced (g x ((s x).pt (t x)))) (ho : (s x).OK) :
      TendsCAt n l (fun i y => field (gi i y) (ri i y) (ti i y) (si i y))
        (fun y => field (g y) (r y) (t y) (s y)) x
  tendsCAt_lin {a n : ℕ} (ha : 2 ≤ a)
      {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {x : E}
      {gi ki : ι → E → Met} {g k : E → Met} {ti : ι → E → ℝ} {t : E → ℝ}
      {ri di : ι → E → Rates} {r d : E → Rates}
      {si wi : ι → E → Slot a} {s w : E → Slot a}
      (ht : TendsCAt n l ti t x) (hr : TendsCAt n l ri r x) (hs : TendsCAt n l si s x)
      (hc : TendsCAt (n + a + 1 : ℕ) l (fun i y => gi i y.1 y.2)
        (fun y => g y.1 y.2) (x, (s x).pt (t x)))
      (hg : Sliced (g x ((s x).pt (t x)))) (ho : (s x).OK)
      (hk : TendsCAt (n + a : ℕ) l (fun i y => ki i y.1 y.2)
        (fun y => k y.1 y.2) (x, (s x).pt (t x)))
      (hd : TendsCAt n l di d x) (hw : TendsCAt n l wi w x) :
      TendsCAt n l (fun i y => lin (gi i y) (ri i y) (ti i y) (si i y)
        (ki i y) (di i y) (wi i y))
        (fun y => lin (g y) (r y) (t y) (s y) (k y) (d y) (w y)) x

  field_HGood {a : ℕ} (ha : 2 ≤ a) {g : Met} {t : ℝ} {s u : Slot a}
      (hg : Good g t s) {r : Rates} (hu : u.X = (field g r t s).X) :
      HGood r s u g t
  /-- Principal coefficients in the aligned chart:
  transform a multiple of the Eulerian inverse metric. -/
  targets {a : ℕ} (ha : 2 ≤ a) {g : Met} {t : ℝ} {s u : Slot a}
      (hg : Good g t s) {r : Rates} (hu : u.X = (field g r t s).X)
      {W : V 3 → Mat 4 4} {c : V 3 → ℝ} (hc : ContDiffAt ℝ a c 0)
      (he : ∀ᶠ x in 𝓝 0, W x = (s.Xjet u x)⁻¹ *
        (c x • (g (tx t (s.X x)))⁻¹) * (s.Xjet u x)⁻¹ᵀ) :
      Targets a r W ∧ ∃ d : ℝ, d < 0 ∧ W 0 0 1 = c 0 * d

  wav_field {a : ℕ} (ha : 2 ≤ a) {g : Met} {t : ℝ} {s u : Slot a}
      (hg : Good g t s) {r : Rates} (hu : u.X = (field g r t s).X) :
      wav (g (s.pt t)) s.ray.2 = (s.Xjet u 0)⁻¹ᵀ *ᵥ Pi.single 1 1
  kinematic {a : ℕ} (ha : 2 ≤ a) {g : Met} {t : ℝ} {s : ℝ → Slot a}
      (hg : Good g t (s t)) {u : Slot a} (hs : HasDerivAt s u t)
      {r : Rates} (hu : u.X = (field g r t (s t)).X) :
      Kinematic g r s t
  col_fst {a : ℕ} {s : Slot a} (hs : s.OK) (i : Fin 2) :
      (s.col i).1 = (s.DX 0).col i.succ
  taut_col {a : ℕ} {s : Slot a} (hs : s.OK) (i : Fin 2) :
      taut s.ray (s.col i) = 0
  dtaut_col {a : ℕ} {s : Slot a} (hs : s.OK) (i j : Fin 2) :
      dtaut (s.col i) (s.col j) = 0

export InstantAPI (fake_tape cd_factory factory_tape factory_X field_addSpin field_dilate
  field_conformal field_ham_shift field_shift lin_factory lin_add lin_smul field_hasDerivAt
  field_path_deriv tendsCAt_tape tendsCAt_field tendsCAt_lin field_HGood targets wav_field
  kinematic col_fst taut_col dtaut_col)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
