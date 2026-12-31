module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Recipe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory

/-!
# Fields in a packet experiment

Set up a common situation for the stress computations. To reduce
bookkeeping, we work in the function algebra *restricted* to our
domain. The calculations use averaging (or signed averaging) over
lane masks, as well as spatial derivatives; we verify here basic
properties to facilitate using these operations on costs later.

Charges on this algebra:

* `Paid` — averaged control on the observation set that supports
  cheap longitudinal differentiation.
* `Sold` — leading-symbol approximation. Carries a rule, compatible
  with squarefree multiplication, ensuring we recover paid quantities
  upon combining channels and remodulating at the full degree.
* `Twin` — comparison through one inverse carrier power, for estimating
  even enhanced transverse derivatives.

We also establish charges on various inputs, notably the metric
fields themselves. The main results here on these fields are
`build_tag` and `echo_tag`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Solo ZoomCalc
open scoped Classical Matrix

variable [Zoom] {σ : Type} [Fintype σ]

/-- A single experiment. `strong` for recovery, `size=24` for transactions. -/
structure Test (σ : Type) [Fintype σ] where
  c : Solo.Scene
  b : Band σ
  word : Gen.Word σ
  L : Bool → Lane σ
  good : ∀ i, (L i).Good c b
  ε : ℝ
  A : Set K4
  U : Set K4
  sub : A ⊆ c.D
  stable : Stable A c.R c.p
  anchor : K4
  root : anchor ∈ U
  crop : U ⊆ A
  taper : ∀ ⦃z⦄, z ∈ U → c.taper z = 1
  strong : Prop
  longitudinal : strong → ∀ ⦃z⦄, z ∈ U → Set.MapsTo (put z) (disc c.p (z 3)) U
  quiet : strong → c.Quiet A (10^8 * c.N)
  flat : strong → ∀ i, Flat A (L i)
  pair : Fintype.card σ = 24 → Pairing c b word A (L false) (L true) ε
  ruling : Fintype.card σ = 24 → ∀ z, z ∈ U ↔ z ∈ A ∧ z ∈ Set.range axis
  iso : Fintype.card σ ≠ 24 → ε = -c.g

namespace Test

variable (t : Test σ)

-- Taking the argument is convenient for inference and readability.

def Tx (_t : Test σ) : Prop :=
  Fintype.card σ = 24

theorem band : t.b.Good t.c :=
  (t.good false).band

theorem scene : t.c.Good :=
  t.band.scene

theorem tariff : t.c.toTariff.Good :=
  t.scene.tariff

theorem stable_w : Stable t.A t.c.R t.c.w :=
  t.stable.mono le_rfl t.tariff.p_lt_w.le

theorem side (h : t.Tx) : ∀ i, Side t.c t.b t.word t.A (t.L i)
  | false => (t.pair h).left
  | true => (t.pair h).right

theorem ε_upper : t.ε ≤ t.c.w / 10 := by
  by_cases h : t.Tx
  · exact (t.pair h).small
  rw [t.iso h]
  price [t.tariff.g_pos, t.tariff.w_pos]

include t in
theorem not_many : Fintype.card σ ≤ 24 := by
  have := t.band.size; omega

@[ext] structure X where
  i : Bool
  r : K
  z : K4
  hr : r ∈ (t.L i).window
  hz : z ∈ t.A

abbrev R := t.X → KC

variable {t}

def X.l (x : t.X) : Line σ :=
  (t.L x.i).line x.r

theorem X.good (x : t.X) : x.l.Good t.c t.b :=
  (t.good x.i).good x.hr

theorem X.sub (x : t.X) : x.z ∈ t.c.D :=
  t.sub x.hz

theorem X.ready (x : t.X) : t.c.Ready x.z :=
  t.scene.ready x.sub

variable (t)

/-- Dummy extension in the mask parameter. -/
def cap (i : Bool) (r : K) : K :=
  if r ∈ (t.L i).window then r else 0

theorem cap_mem (i : Bool) (r : K) : t.cap i r ∈ (t.L i).window := by
  unfold cap
  split
  · assumption
  · exact (t.good i).zero

/-- Dummy extension in space. -/
def pad (z : K4) : K4 :=
  if z ∈ t.A then z else t.anchor

theorem pad_mem (z : K4) : t.pad z ∈ t.A := by
  unfold pad
  split
  · assumption
  · exact t.crop t.root

def pt (i : Bool) (r : K) (z : K4) : t.X :=
  ⟨i, t.cap i r, t.pad z, t.cap_mem i r, t.pad_mem z⟩

variable {t}
variable {i : Bool} {r : K} {z : K4}

theorem pad_of (hz : z ∈ t.A) : t.pad z = z :=
  ite_eq_left hz

theorem cap_of (hr : r ∈ (t.L i).window) : t.cap i r = r :=
  ite_eq_left hr

theorem z_pt (hz : z ∈ t.A) (i r) : (t.pt i r z).z = z :=
  pad_of hz

theorem l_pt (hr : r ∈ (t.L i).window) (z) : (t.pt i r z).l = (t.L i).line r :=
  congrArg _ (cap_of hr)

@[simp] theorem pt_self (x : t.X) : t.pt x.i x.r x.z = x :=
  X.ext rfl (cap_of x.hr) (pad_of x.hz)

theorem pt_of (hr : r ∈ (t.L i).window) (hz : z ∈ t.A) :
    t.pt i r z = ⟨i,r,z,hr,hz⟩ :=
  pt_self ⟨i,r,z,hr,hz⟩

/-- Differentiation of fields. -/
def D (j : Fin 4) (f : t.R) : t.R :=
  fun x => Cal.D j (fun z => f (t.pt x.i x.r z)) x.z

theorem D_pt (j : Fin 4) (f : t.R) (hr : r ∈ (t.L i).window) (hz : z ∈ t.A) :
    D j f (t.pt i r z) = Cal.D j (fun z => f (t.pt i r z)) z := by
  rw [pt_of hr hz]
  rfl

theorem integralZ_factor (μ : MeasureZ K) (a : KC) (f : K → KC) :
    ∫ᶻ t, a * f t ∂μ = a * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mulLeft K a)).symm

/-- Average difference (or single average for non-transactions). -/
def diff : t.R →ₗ[KC] K4 → KC where
  toFun f z :=
    (t.L false).avg (fun r => f (t.pt false r z)) -
      if t.Tx then (t.L true).avg (fun r => f (t.pt true r z)) else 0
  map_add' f g := by
    funext z
    simp only [Pi.add_apply, Lane.avg, integralZ_add]
    split <;> abel
  map_smul' a f := by
    funext z
    simp only [Pi.smul_apply, Lane.avg, smul_eq_mul, integralZ_factor, RingHom.id_apply]
    split <;> simp [mul_sub]

theorem diff_eq (f : t.R) :
    diff f = fun z => (t.L false).avg (fun r => f (t.pt false r z)) -
      if t.Tx then (t.L true).avg (fun r => f (t.pt true r z)) else 0 := rfl

variable {f g : t.R}

theorem diff_congr (hz : z ∈ t.A) (e : ∀ x : t.X, x.z = z → f x = g x) :
    diff f z = diff g z := by
  rw [diff_eq, diff_eq]
  simp only [e _ (z_pt hz _ _)]

theorem diff_factor (hz : z ∈ t.A) (a : KC) (e : ∀ x : t.X, x.z = z → f x = a * g x) :
    diff f z = a * diff g z := by
  rw [diff_congr hz (g := a • g) e, map_smul]
  rfl

/-! ### Width and averaging -/

def Lift (f : t.R) (z : K4) : Prop :=
  ∀ i, LiftsOn (fun r => f (t.pt i r z)) (t.L i).window

/-- A regular field. -/
structure Wide (f : t.R) : Prop where
  lift : ∀ ⦃z⦄, z ∈ t.A → Lift f z
  width : ∀ ⦃i r⦄, r ∈ (t.L i).window →
    Width t.A t.c.R t.c.w (fun z => f (t.pt i r z))

/-- Regularity used on leading symbols along rulings. -/
structure Tape (f : t.R) : Prop where
  lift : ∀ ⦃z⦄, z ∈ t.U → Lift f z
  long : t.strong → ∀ ⦃i r z⦄, r ∈ (t.L i).window → z ∈ t.U →
    Long t.c.p z (fun z => f (t.pt i r z))

namespace Lift

theorem const (a : KC) : Lift (fun _ : t.X => a) z := fun _ => .const _
theorem add (h : Lift f z) (k : Lift g z) : Lift (f+g) z := fun i => (h i).add (k i)
theorem mul (h : Lift f z) (k : Lift g z) : Lift (f*g) z := fun i => (h i).mul (k i)
theorem neg (h : Lift f z) : Lift (-f) z := fun i => (h i).neg
theorem sub (h : Lift f z) (k : Lift g z) : Lift (f-g) z := fun i => (h i).sub (k i)

theorem space (a : K4 → KC) : Lift (fun x : t.X => a x.z) z :=
  fun _ => .const (a (t.pad z))

theorem line (a : Line σ → K4 → KC)
    (h : ∀ i, LiftsOn (fun p => a ((t.L i).line p.1) p.2) ((t.L i).strip t.c)) :
    Lift (fun x : t.X => a x.l x.z) z := by
  intro i
  refine ((h i).comp (LiftsOn.id.pair (.const (t.pad z))) ?_).congr ?_
  · exact fun _ hr => ⟨hr, t.sub (t.pad_mem _)⟩
  · intro r hr
    simp only [l_pt hr]
    rfl

end Lift

abbrev mask (t : Test σ) (i : Bool) : MeasureZ K :=
  boxZ (-(t.L i).rad) (t.L i).rad

theorem mask_mem (h : r ∈ (t.mask i).set) : r ∈ (t.L i).window := (t.good i).box_set ▸ h

theorem Lift.mask (h : Lift f z) (i) :
    LiftsOn (fun r => f (t.pt i r z)) (t.mask i).set :=
  (h i).mono fun _ hr => mask_mem hr

variable {p q : ℝ}

theorem mask_mass (t : Test σ) (i) : Price (-t.c.g) (t.mask i).mass := by
  rw [boxZ_mass_k]
  exact (t.good i).rad.sub (t.good i).rad.neg

theorem price_diff [IntegrationTheory] [GenericTheory]
    (h : Lift f z) (hz : z ∈ t.A)
    (hp : ∀ x : t.X, x.z = z → Price p (f x)) :
    Price (-t.c.g + p) (diff f z) := by
  have k := fun i => price_integralZ_finite (t.mask_mass i) (h.mask i)
    (fun _ _ => hp _ (z_pt hz _ _))
  rw [diff_eq]
  refine (k false).sub ?_
  split
  · exact k true
  · exact Price.zero

namespace Wide

theorem const (a : KC) : Wide (fun _ : t.X => a) :=
  ⟨fun _ _ => Lift.const _, fun _ _ _ _ _ => .const _⟩

theorem add (h : Wide f) (k : Wide g) : Wide (f+g) :=
  ⟨fun _ hz => (h.lift hz).add (k.lift hz), fun _ _ hr _ hz => (h.width hr hz).add (k.width hr hz)⟩

theorem mul (h : Wide f) (k : Wide g) : Wide (f*g) :=
  ⟨fun _ hz => (h.lift hz).mul (k.lift hz), fun _ _ hr _ hz => (h.width hr hz).mul (k.width hr hz)⟩

theorem neg (h : Wide f) : Wide (-f) :=
  ⟨fun _ hz => (h.lift hz).neg, fun _ _ hr _ hz => (h.width hr hz).neg⟩

theorem sub (h : Wide f) (k : Wide g) : Wide (f-g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem space {a : K4 → KC} (w : Width t.A t.c.R t.c.w a) :
    Wide (fun x : t.X => a x.z) :=
  ⟨fun _ _ => Lift.space _, fun _ _ _ => w.congr t.stable_w
    (fun _ hz => congrArg a (z_pt hz _ _).symm)⟩

theorem line (a : Line σ → K4 → KC)
    (h : ∀ i, LiftsOn (fun p => a ((t.L i).line p.1) p.2) ((t.L i).strip t.c))
    (w : ∀ i, ∀ r ∈ (t.L i).window, Width t.A t.c.R t.c.w (a ((t.L i).line r))) :
    Wide (fun x : t.X => a x.l x.z) := by
  refine ⟨fun _ _ => Lift.line a h, fun i r hr => (w i r hr).congr t.stable_w ?_⟩
  intro z hz
  simp only [l_pt hr, z_pt hz]

theorem time (a : Bool → K → KC) (h : ∀ i, LiftsOn (a i) (t.L i).window) :
    Wide (fun x : t.X => a x.i x.r) := by
  refine ⟨fun _ _ i => (h i).congr ?_, fun i r _ _ _ => .const (a i (t.cap i r))⟩
  exact fun _ hr => congrArg _ (cap_of hr).symm

theorem sum {ι : Type*} {s : Finset ι} {f : ι → t.R}
    (h : ∀ i ∈ s, Wide (f i)) : Wide (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (by simp [hj]))

end Wide

theorem hol_diff [IntegrationTheory] {α : Type} [Arcs α] {a : α → K4} {S : Set α}
    (w : ∀ i, ∀ r ∈ (t.L i).window, Hol (fun z => f (t.pt i r (a z))) S)
    (l : ∀ z ∈ S, Lift f (a z)) :
    Hol (fun z => diff f (a z)) S := by
  have k : ∀ i, Hol (fun z => (t.L i).avg (fun r => f (t.pt i r (a z)))) S := fun i =>
    hol_integralZ (μ := t.mask i) (fun _ hr => w i _ (mask_mem hr))
      (fun _ hz => ((l _ hz).mask i).integrableZ)
  rw [diff_eq]
  by_cases h : t.Tx
  · simp only [ite_eq_left h]
    exact (k false).sub (k true)
  simp only [ite_eq_right h, sub_zero]
  exact k false

namespace Wide

theorem output [IntegrationTheory] (h : Wide f) : Width t.A t.c.R t.c.w (diff f) :=
  fun _ hz => hol_diff (a := id) (fun _ _ hr => h.width hr hz)
    (fun _ hx => h.lift (t.stable_w hz hx))

private theorem swap [IntegrationTheory] (h : Wide f)
    (hz : z ∈ t.A) (i : Bool) (j : Fin 4) :
    HasDifZ (fun z => (t.L i).avg (fun r => f (t.pt i r z))) z (Pi.single j 1)
      ((t.L i).avg fun r => D j f (t.pt i r z)) ∧
    LiftsOn (fun r => D j f (t.pt i r z)) (t.L i).window := by
  let S := patch t.c.R t.c.w z
  have w := fun r (hr : r ∈ (t.mask i).set) => h.width (mask_mem hr) hz
  have k := fun z (hx : z ∈ S) => ((h.lift (t.stable_w hz hx)).mask i).integrableZ
  have u : NearZ z S := (WideZ.box ..).near mem_box_self
  have e : Set.EqOn (fun r => difZ (fun x => f (t.pt i r x)) z (Pi.single j 1))
      (fun r => D j f (t.pt i r z)) (t.mask i).set := by
    intro r hr
    exact (D_pt j f (mask_mem hr) hz).symm
  constructor
  · exact (hasDifZ_integralZ_hol w k u _).congr_value (integralZ_congr e)
  · rw [← (t.good i).box_set]
    exact (integrableZ_difZ_hol w k u _).lifts.congr e

theorem swap_D [IntegrationTheory] (h : Wide f)
    (hz : z ∈ t.A) (j : Fin 4) : Cal.D j (diff f) z = diff (D j f) z := by
  have h₁ := (h.swap hz false j).1
  rw [diff_eq, diff_eq (D j f)]
  by_cases e : t.Tx
  · simp only [ite_eq_left e]
    exact (h₁.sub (h.swap hz true j).1).difZ
  · simp only [ite_eq_right e, sub_zero]
    exact h₁.difZ

variable [ArcTheory]

theorem der [IntegrationTheory] (h : Wide f) (j : Fin 4) : Wide (D j f) :=
  ⟨fun _ hz i => (h.swap hz i j).2, fun _ _ hr =>
    ((h.width hr).diff j).congr t.stable_w (fun _ hz => (D_pt j f hr hz).symm)⟩

theorem der_price (h : Wide f) (hp : ∀ x, Price p (f x)) (j : Fin 4) (x) :
    Price (p - rate t.c.R t.c.w j) (D j f x) :=
  (h.width x.hr).price_D t.stable_w (fun _ _ => hp _) x.hz j

theorem has (h : Wide f) (x : t.X) (j : Fin 4) :
    HasDifZ (fun z => f (t.pt x.i x.r z)) x.z (Pi.single j 1) (D j f x) :=
  ((h.width x.hr).atZ x.hz).hasDifZ _

theorem der_add (h : Wide f) (k : Wide g) (j) :
    D j (f+g) = D j f + D j g :=
  funext fun x => ((h.has x j).add (k.has x j)).difZ

theorem der_mul (h : Wide f) (k : Wide g) (j) :
    D j (f*g) = D j f * g + f * D j g := by
  funext x
  have e := ((h.has x j).mul (k.has x j)).difZ
  rw [pt_self] at e
  exact e

end Wide

theorem D_time (a : Bool → K → KC) (j) :
    D j (fun x : t.X => a x.i x.r) = 0 :=
  funext fun x => (HasDifZ.const (a x.i (t.cap x.i x.r))).difZ

theorem D_eq (x : t.X) (j) (a : K4 → KC)
    (e : ∀ z ∈ t.A, f (t.pt x.i x.r z) = a z) :
    D j f x = Cal.D j a x.z := by
  refine difZ_congr (f := fun z => f (t.pt x.i x.r z)) ?_ _
  exact (t.stable.near x.hz).mono fun _ hz => e _ hz

theorem D_space (a : K4 → KC) (j) (x : t.X) :
    D j (fun x => a x.z) x = Cal.D j a x.z :=
  D_eq x j a (fun _ hz => congrArg a (z_pt hz _ _))

theorem D_line (a : Line σ → K4 → KC) (j) (x : t.X) :
    D j (fun x => a x.l x.z) x = Cal.D j (a x.l) x.z := by
  refine D_eq x j _ ?_
  intro z hz
  simp only [z_pt hz, l_pt x.hr]
  rfl

namespace Tape

theorem output [IntegrationTheory] (h : Tape f) (hs : t.strong) (hz : z ∈ t.U) :
    Long t.c.p z (diff f) :=
  hol_diff (fun _ _ hr => h.long hs hr hz)
    (fun _ hx => h.lift (t.longitudinal hs hz hx))

theorem const (a : KC) : Tape (fun _ : t.X => a) :=
  ⟨fun _ _ => Lift.const _, fun _ _ _ _ _ _ => Hol.const _⟩

theorem add (h : Tape f) (k : Tape g) : Tape (f+g) :=
  ⟨fun _ hz => (h.lift hz).add (k.lift hz),
    fun s _ _ _ hr hz => Hol.add (h.long s hr hz) (k.long s hr hz)⟩

theorem mul (h : Tape f) (k : Tape g) : Tape (f*g) :=
  ⟨fun _ hz => (h.lift hz).mul (k.lift hz),
    fun s _ _ _ hr hz => Hol.mul (h.long s hr hz) (k.long s hr hz)⟩

theorem neg (h : Tape f) : Tape (-f) :=
  ⟨fun _ hz => (h.lift hz).neg, fun s _ _ _ hr hz => Hol.neg (h.long s hr hz)⟩

theorem space {a : K4 → KC} (h : t.strong → ∀ z ∈ t.U, Long t.c.p z a) :
    Tape (fun x : t.X => a x.z) := by
  refine ⟨fun _ _ => Lift.space _, fun s _ _ _ _ hz => Hol.congr (h s _ hz) ?_⟩
  exact fun _ hx => congrArg a (z_pt (t.crop (t.longitudinal s hz hx)) _ _).symm

theorem line (a : Line σ → K4 → KC)
    (h : ∀ ⦃z⦄, z ∈ t.U → Lift (fun x : t.X => a x.l x.z) z)
    (w : t.strong → ∀ i, ∀ r ∈ (t.L i).window,
      ∀ z ∈ t.U, Long t.c.p z (a ((t.L i).line r))) :
    Tape (fun x : t.X => a x.l x.z) := by
  refine ⟨h, fun s _ _ _ hr hz => Hol.congr (w s _ _ hr _ hz) ?_⟩
  intro _ hx
  simp only [z_pt (t.crop (t.longitudinal s hz hx)), l_pt hr]

end Tape

/-! ## Charging conventions

We charge small natural-number fees in estimates, to make the argument
invariant under inconsequential changes in how polynomial expressions
are organized. Two charging units: wide for actual fields and cheap for
leading parts. The latter is much smaller than the precision required on
an average in the transaction test.
-/

variable {m n : ℕ}

abbrev W (t : Test σ) (m : ℕ) : ℝ :=
  m * (10^45 * t.c.w)

abbrev C (t : Test σ) (m : ℕ) : ℝ :=
  m * (10^45 * t.c.p)

abbrev E (t : Test σ) (m : ℕ) : ℝ :=
  t.c.h / 3 - t.W m

section
variable (t)
theorem W_mono (h : m ≤ n) : t.W m ≤ t.W n :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (mul_nonneg (by positivity) t.tariff.w_pos.le)

theorem C_mono (h : m ≤ n) : t.C m ≤ t.C n :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (mul_nonneg (by positivity) t.tariff.p_pos.le)

theorem E_anti (h : m ≤ n) : t.E n ≤ t.E m :=
  sub_le_sub_left (t.W_mono h) _

theorem C_le_W (m) : t.C m ≤ t.W m :=
  mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left t.tariff.p_lt_w.le (by positivity)) (Nat.cast_nonneg _)

theorem W_add (m n) : t.W (m+n) = t.W m + t.W n := by simp [W, add_mul]
theorem C_add (m n) : t.C (m+n) = t.C m + t.C n := by simp [C, add_mul]

theorem E_add (m n) : t.E (m+n) = t.E m + -t.W n := by
  rw [E, E, W_add, ← sub_eq_add_neg, sub_sub]

@[simp] theorem W_zero : t.W 0 = 0 := by simp [W]
@[simp] theorem C_zero : t.C 0 = 0 := by simp [C]

theorem E_lower (hm : m ≤ 10^25) : t.c.h / 4 ≤ -t.c.g + t.E m := by
  price [hm, t.tariff.g_lt_w, t.tariff.w_pos, t.tariff.wh]

theorem E_covers (hm : m ≤ 10^25) : t.ε - t.C m ≤ -t.c.g + t.E m :=
  le_trans (by price [t.tariff.p_pos, t.tariff.w_pos, t.tariff.wh, t.ε_upper]) (t.E_lower hm)
end

/-! ## Paid quantities

The target for estimates at full degree. The signed average is small,
but we also need it to stay small under a longitudinal derivative.
Ordinary width would charge `w` there, which could mean losing all the
precision. We keep a proxy with the better width, on the observation set.
-/

structure Paid (m : ℕ) (f : t.R) : Prop where
  wide : Wide f
  proxy : ∃ b : K4 → KC,
    (t.strong → ∀ ⦃z⦄, z ∈ t.U → Long t.c.p z b) ∧
    (∀ z ∈ t.U, Price (t.ε - t.C m) (b z)) ∧
    ∀ z ∈ t.U, Price (-t.c.g + t.E m) (diff f z - b z)

/-- Multiplier common to the averages. -/
structure Common (m : ℕ) (f : t.R) : Prop where
  price : ∀ x, Price (-t.C m) (f x)
  repr : ∃ a : K4 → KC, Width t.A t.c.R t.c.p a ∧ f = fun x => a x.z

theorem Common.const {a : KC} (h : Price (-t.C m) a) :
    Common m (fun _ : t.X => a) :=
  ⟨fun _ => h, (fun _ => a), (fun _ _ => Hol.const _), rfl⟩

theorem Common.wide (h : Common m f) : Wide f := by
  obtain ⟨_, ha, rfl⟩ := h.repr
  exact Wide.space (ha.mono le_rfl t.tariff.p_lt_w.le)

theorem X.available (hz : z ∈ t.A) : ∃ x : t.X, x.z = z :=
  ⟨_, z_pt hz false 0⟩

namespace Paid

theorem mono (h : Paid m f) (l : m ≤ n) : Paid n f :=
  let ⟨a, w, p, e⟩ := h.proxy
  ⟨h.wide, a, w,
    fun _ hz => (p _ hz).mono (sub_le_sub_left (t.C_mono l) _),
    fun _ hz => (e _ hz).mono (add_le_add le_rfl (t.E_anti l))⟩

theorem of_mean (w : Wide f) (p : ∀ z ∈ t.U, Price (-t.c.g + t.E m) (diff f z)) :
    Paid m f :=
  ⟨w, fun _ => 0, (fun _ _ _ => Hol.const _), (fun _ _ => Price.zero), by simpa using p⟩

theorem zero : Paid m (0 : t.R) :=
  of_mean (Wide.const 0) (fun _ _ => by rw [map_zero]; exact Price.zero)

theorem add (h : Paid m f) (k : Paid m g) : Paid m (f+g) := by
  obtain ⟨a, aw, ap, ae⟩ := h.proxy
  obtain ⟨b, bw, bp, be⟩ := k.proxy
  refine ⟨h.wide.add k.wide, a+b,
    fun s _ hz => Hol.add (aw s hz) (bw s hz),
    fun _ hz => (ap _ hz).add (bp _ hz), fun _ hz => ?_⟩
  rw [map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (ae _ hz).add (be _ hz)

theorem neg (h : Paid m f) : Paid m (-f) := by
  obtain ⟨a, w, p, e⟩ := h.proxy
  refine ⟨h.wide.neg, -a, fun s _ hz => Hol.neg (w s hz), fun _ hz => (p _ hz).neg,
    fun _ hz => ?_⟩
  rw [map_neg, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub]
  exact (e _ hz).neg

theorem sub (h : Paid m f) (k : Paid m g) : Paid m (f-g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → t.R}
    (h : ∀ i ∈ s, Paid m (f i)) : Paid m (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

theorem times (h : Paid m f) (k : Common n g) : Paid (m+n) (f*g) := by
  obtain ⟨b,bw,bp,be⟩ := h.proxy
  obtain ⟨a,aw,rfl⟩ := k.repr
  have ha : ∀ z ∈ t.U, Price (-t.C n) (a z) := by
    intro z hz
    obtain ⟨x,rfl⟩ := X.available (t.crop hz)
    exact k.price x
  refine ⟨h.wide.mul k.wide, fun z => b z * a z,
    fun s _ hz => Hol.mul (bw s hz) (aw.long (t.crop hz)), fun z hz => ?_, fun z hz => ?_⟩
  · rw [C_add, ← sub_sub]
    exact (bp z hz).mul (ha z hz)
  · rw [diff_factor (g := f) (t.crop hz) (a z), mul_comm (a z), ← sub_mul, E_add, ← add_assoc]
    · exact (be z hz).mul ((ha z hz).mono (neg_le_neg (t.C_le_W n)))
    · rintro x rfl; exact mul_comm ..

theorem tiny [IntegrationTheory] [GenericTheory] (w : Wide f)
    (h : ∀ x : t.X, x.z ∈ t.U → Price (t.E m) (f x)) :
    Paid m f :=
  of_mean w fun _ hz => price_diff (w.lift (t.crop hz)) (t.crop hz)
    (fun x e => h x (e.symm ▸ hz))

theorem price (h : Paid m f) (l : m ≤ 10^25) (hz : z ∈ t.U) :
    Price (t.ε - t.C m) (diff f z) := by
  obtain ⟨a,_,ap,ae⟩ := h.proxy
  rw [← sub_add_cancel (diff f z) (a z)]
  exact ((ae z hz).mono (t.E_covers l)).add (ap z hz)

/-- Longitudinal differentiation costs only one additional fee. -/
theorem long [ArcTheory] [IntegrationTheory]
    (h : Paid m f) (s : t.strong) : Paid (m+1) (D 3 f) := by
  obtain ⟨a,w,p,e⟩ := h.proxy
  refine ⟨h.wide.der 3, fun z => difZ (fun r => a (put z r)) (z 3) 1,
    fun _ z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · unfold Long
    simp only [put_put, put_here]
    exact Hol.hol_difZ_const (w s hz) (.disc ..) _
  · exact (Hol.price_difZ_disc (w s hz)
      (fun _ hx => p _ (t.longitudinal s hz hx)) mem_disc_self Price.one).mono
      (by price [t.tariff.p_pos])
  · have hz' := t.crop hz
    rw [← h.wide.swap_D hz']
    have u := disc_anti (x := z 3) t.tariff.p_lt_w.le
    have k := h.wide.output
    have d₁ : HasDifZ (fun r => diff f (put z r)) (z 3) 1 (Cal.D 3 (diff f) z) := by
      simpa only [put_self] using hasDifZ_long (z := z) (s := z 3) (by rw [put_self]; exact k.atZ hz')
    have d₂ := (Hol.at_disc (w s hz) mem_disc_self).hasDifZ 1
    rw [← (d₁.sub d₂).difZ]
    exact ((k.long hz').sub (Hol.mono (w s hz) u) |>.price_difZ_disc
      (fun _ hx => e _ (t.longitudinal s hz (u hx))) mem_disc_self Price.one).mono
      (by price [t.tariff.w_pos])

end Paid

/-! ## Carrying the payment through polynomial computations

For each label we relate two quantities: an actual field and a leading
symbol. We record their regularity and approximation, but also information
about how transaction averages will work out. In particular a symbol
before the enhanced channels is, up to a common factor, just the product
of the tested leaf inputs; later on we can't assume this, but can still
track the small signed average. This works because disjoint labels can't
both be late.
-/

variable {I J : Finset σ}

def rotor (t : Test σ) : t.R :=
  fun x => x.l.payment x.z

def stake (t : Test σ) (i : σ) : t.R :=
  fun x => x.l.input i t.anchor (t.word i)

def token (t : Test σ) (I : Finset σ) : t.R :=
  ∏ i ∈ I, t.stake i

theorem token_union (d : Disjoint I J) :
    t.token (I ∪ J) = t.token I * t.token J :=
  Finset.prod_union d

@[simp] theorem token_empty : t.token ∅ = 1 :=
  Finset.prod_empty

@[simp] theorem token_singleton (i : σ) : t.token {i} = t.stake i :=
  Finset.prod_singleton ..

theorem token_split (d : Disjoint I J) :
    t.token (I ∪ J)ᶜ * t.token I = t.token Jᶜ := by
  rw [← token_union]
  · congr 1
    change ((I ⊔ J)ᶜ ⊔ I) = Jᶜ
    rw [compl_sup, sup_inf_right, show Iᶜ ⊔ I = ⊤ by simp, top_inf_eq, sup_eq_left.mpr d.le_compl_right]
  · exact disjoint_compl_left.mono_right Finset.subset_union_left

theorem tx_input (h : t.Tx) {x : t.X} (hx : x.z ∈ t.U) (i : σ) :
    x.l.input i x.z = Pi.single (t.word i) (t.stake i x) := by
  obtain ⟨a,e⟩ := (t.side h x.i).single _ x.hr i
  have k : ∀ z ∈ t.U, x.l.input i z = Pi.single (t.word i) a := by
    intro z hz
    obtain ⟨hz', s, rfl⟩ := (t.ruling h z).mp hz
    exact e s hz'
  rw [k _ hx, stake, k _ t.root, Pi.single_eq_same]

theorem pay_token (h : t.Tx) {x : t.X} (hx : x.z ∈ t.U) :
    pay t.word x.l x.z = (t.rotor * t.token Finset.univ) x := by
  simp only [pay, tx_input h hx, Pi.single_eq_same, Pi.mul_apply, token, Finset.prod_apply]
  rfl

theorem diff_eq_avg (h : t.Tx) (hz : z ∈ t.A) (a : Line σ → KC)
    (e : ∀ x : t.X, x.z = z → f x = a x.l) :
    diff f z =
      ((t.L false).avg fun r => a ((t.L false).line r)) -
      ((t.L true).avg fun r => a ((t.L true).line r)) := by
  have k (i) : (t.L i).avg (fun r => f (t.pt i r z)) =
      (t.L i).avg (fun r => a ((t.L i).line r)) := by
    refine integralZ_congr' fun r hr => ?_
    beta_reduce
    rw [e _ (z_pt hz _ _), l_pt (mask_mem hr)]
  simp only [diff_eq, ite_eq_left h, k]

theorem pay_price (h : t.Tx) (hz : z ∈ t.U) :
    Price t.ε (diff (t.rotor * t.token Finset.univ) z) := by
  rw [diff_eq_avg h (t.crop hz) (fun l => pay t.word l z)]
  · obtain ⟨hz', s, rfl⟩ := (t.ruling h z).mp hz
    exact (t.pair h).pay _ hz'
  · rintro x rfl
    exact (pay_token h hz).symm

theorem rotor_exact (x : t.X) : ExactPrice 0 (t.rotor x) :=
  x.good.payment x.sub

theorem payment_lifts (t : Test σ) (i) :
    LiftsOn (fun x => ((t.L i).line x.1).payment x.2) ((t.L i).strip t.c) := by
  suffices ∀ J : Finset σ, LiftsOn (fun x => ∏ k ∈ J, ((t.L i).line x.1).theta k x.2)
      ((t.L i).strip t.c) from this _
  intro J
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact LiftsOn.const _
  | @insert k J hk ih =>
    simp only [Finset.prod_insert hk]
    exact ((t.good i).theta k).mul ih

theorem rotor_wide (t : Test σ) : Wide t.rotor :=
  Wide.line Line.payment t.payment_lifts (fun i _ hr =>
    ((((t.good i).good hr).pitch.payment).subset t.sub).mono le_rfl t.tariff.p_lt_w.le)

theorem rotor_tape (t : Test σ) : Tape t.rotor :=
  Tape.line Line.payment (fun _ hz => t.rotor_wide.lift (t.crop hz))
    (fun _ i _ hr _ hz => ((t.good i).good hr).pitch.payment.long (t.sub (t.crop hz)))

/-- Crude bookkeeping for actual fields. -/
structure Raw (m : ℕ) (f : t.R) : Prop where
  wide : Wide f
  price : ∀ x, Price (-t.W m) (f x)

def Factor (I : Finset σ) (m : ℕ) (g : t.R) : Prop :=
  ∀ z ∈ t.U, ∃ a, Price (-t.C m) a ∧
    ∀ x : t.X, x.z = z → g x = t.token I x * a

def Covers (I : Finset σ) (m : ℕ) (g : t.R) : Prop :=
  ∀ z ∈ t.U, Price (t.ε - t.C m) (diff (t.rotor * t.token Iᶜ * g) z)

/-- Relation to a leading symbol of a given label. -/
structure Tag (I : Finset σ) (m : ℕ) (f g : t.R) : Prop where
  raw : Raw m f
  tape : Tape g
  price : ∀ x : t.X, x.z ∈ t.U → Price (-t.C m) (g x)
  error : ∀ x : t.X, x.z ∈ t.U → Price (t.E m) (f x - g x)
  early : t.Tx → I.card < 23 → Factor I m g
  covers : t.Tx → Covers I m g

def Sold (I : Finset σ) (m : ℕ) (f : t.R) : Prop :=
  ∃ g, Tag I m f g

namespace Raw

theorem mono (h : Raw m f) (l : m ≤ n) : Raw n f :=
  ⟨h.wide, fun x => (h.price x).mono (neg_le_neg (t.W_mono l))⟩

theorem zero : Raw m (0 : t.R) :=
  ⟨.const 0, fun _ => Price.zero⟩

theorem add (h : Raw m f) (k : Raw m g) : Raw m (f+g) :=
  ⟨h.wide.add k.wide, fun x => (h.price x).add (k.price x)⟩

theorem neg (h : Raw m f) : Raw m (-f) :=
  ⟨h.wide.neg, fun x => (h.price x).neg⟩

theorem mul (h : Raw m f) (k : Raw n g) : Raw (m+n) (f*g) := by
  refine ⟨h.wide.mul k.wide, fun x => ?_⟩
  rw [W_add, neg_add]
  exact (h.price x).mul (k.price x)

theorem tiny (w : Wide f) (p : ∀ x, Price (t.E m) (f x)) : Raw m f :=
  ⟨w, fun x => (p x).mono (by price [t.tariff.h_pos])⟩

theorem der_trans [ArcTheory] (h : Raw m f) {j} (hj : j ≠ 3) (x) :
    Price (t.E m) (D j f x) :=
  (h.wide.der_price h.price j x).mono (by rw [rate, ite_eq_right hj]; price [t.tariff.h_pos])

end Raw

theorem rotor_raw (t : Test σ) : Raw 0 t.rotor :=
  ⟨t.rotor_wide, fun x => by simpa using (rotor_exact x).price⟩

theorem Common.raw (h : Common m f) : Raw m f :=
  ⟨h.wide, fun x => (h.price x).mono (neg_le_neg (t.C_le_W m))⟩

variable {f' g' : t.R}

theorem Factor.zero : Factor I m (0 : t.R) :=
  fun _ _ => ⟨0, Price.zero, fun _ _ => (mul_zero _).symm⟩

theorem Factor.mul (h : Factor I m g) (k : Factor J n g') (d : Disjoint I J) :
    Factor (I ∪ J) (m+n) (g*g') := by
  intro z hz
  obtain ⟨a,ap,ae⟩ := h z hz
  obtain ⟨b,bp,be⟩ := k z hz
  rw [C_add, neg_add]
  refine ⟨a*b, ap.mul bp, fun x hx => ?_⟩
  rw [Pi.mul_apply, ae _ hx, be _ hx, token_union d, Pi.mul_apply, mul_mul_mul_comm]

theorem Factor.covers (hf : Factor I m g) (h : t.Tx) : Covers I m g := by
  intro z hz
  obtain ⟨a,p,e⟩ := hf z hz
  rw [diff_factor (g := t.rotor * t.token Finset.univ) (t.crop hz) a]
  · rw [mul_comm]
    exact (pay_price h hz).mul p
  · intro x hx
    have eq : t.token Finset.univ = t.token Iᶜ * t.token I := by
      rw [← token_union disjoint_compl_left, show Iᶜ ∪ I = Finset.univ from show Iᶜ ⊔ I = ⊤ by simp]
    rw [Pi.mul_apply, e _ hx, eq, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
    ac_rfl

theorem Factor.under (hf : Factor I m g) (k : Covers J n g') (d : Disjoint I J) :
    Covers (I ∪ J) (m+n) (g*g') := by
  intro z hz
  obtain ⟨a,p,e⟩ := hf z hz
  rw [diff_factor (g := t.rotor * t.token Jᶜ * g') (t.crop hz) a]
  · rw [mul_comm, C_add, add_comm (t.C m), ← sub_sub]
    exact (k z hz).mul p
  · intro x hx
    simp only [Pi.mul_apply, e _ hx, ← token_split d]
    ac_rfl

namespace Tag

theorem mono (h : Tag I m f g) (l : m ≤ n) : Tag I n f g := by
  have c := neg_le_neg (t.C_mono l)
  exact ⟨h.raw.mono l, h.tape, fun x hx => (h.price x hx).mono c,
    fun x hx => (h.error x hx).mono (t.E_anti l),
    fun r i z hz =>
      let ⟨a,p,e⟩ := h.early r i z hz
      ⟨a,p.mono c,e⟩,
    fun r z hz => (h.covers r z hz).mono (sub_le_sub_left (t.C_mono l) _)⟩

theorem tiny (w : Wide f) (p : ∀ x, Price (t.E m) (f x)) : Tag I m f 0 :=
  ⟨.tiny w p, .const 0, (fun _ _ => Price.zero), (fun x _ => by simpa using p x),
    (fun _ _ => Factor.zero), Factor.zero.covers⟩

theorem zero : Tag I m (0 : t.R) 0 :=
  tiny (.const 0) (fun _ => Price.zero)

theorem add (h : Tag I m f g) (k : Tag I m f' g') :
    Tag I m (f+f') (g+g') := by
  refine ⟨h.raw.add k.raw, h.tape.add k.tape, fun x hx => (h.price x hx).add (k.price x hx),
    fun x hx => ?_, fun r i z hz => ?_, fun r z hz => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (h.error x hx).add (k.error x hx)
  · obtain ⟨a,p,e⟩ := h.early r i z hz
    obtain ⟨b,q,d⟩ := k.early r i z hz
    exact ⟨a+b, p.add q, by simp +contextual [e,d,mul_add]⟩
  · rw [mul_add, map_add, Pi.add_apply]
    exact (h.covers r z hz).add (k.covers r z hz)

theorem neg (h : Tag I m f g) : Tag I m (-f) (-g) := by
  refine ⟨h.raw.neg, h.tape.neg, fun x hx => (h.price x hx).neg, fun x hx => ?_,
    fun r i z hz => ?_, fun r z hz => ?_⟩
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub]
    exact (h.error x hx).neg
  · obtain ⟨a,p,e⟩ := h.early r i z hz
    exact ⟨-a, p.neg, by simp +contextual [e]⟩
  · rw [mul_neg, map_neg, Pi.neg_apply]
    exact (h.covers r z hz).neg

theorem mul (h : Tag I m f g) (k : Tag J n f' g') (d : Disjoint I J) :
    Tag (I ∪ J) (m+n) (f*f') (g*g') := by
  refine ⟨h.raw.mul k.raw, h.tape.mul k.tape, fun x hx => ?_, fun x hx => ?_,
    fun r i => ?_, fun r => ?_⟩
  · rw [C_add, neg_add]
    exact (h.price x hx).mul (k.price x hx)
  · rw [Pi.mul_apply, Pi.mul_apply, show f x * f' x - g x * g' x =
        (f x - g x) * f' x + (f' x - g' x) * g x by ring]
    apply Price.add
    · rw [E_add]
      exact (h.error x hx).mul (k.raw.price x)
    · rw [add_comm m n, E_add]
      exact (k.error x hx).mul ((h.price x hx).mono (neg_le_neg (t.C_le_W m)))
  · rw [Finset.card_union_of_disjoint d] at i
    exact (h.early r (by omega)).mul (k.early r (by omega)) d
  · have u := (Finset.card_le_univ (I ∪ J)).trans t.not_many
    rw [Finset.card_union_of_disjoint d] at u
    by_cases i : I.card < 23
    · exact (h.early r i).under (k.covers r) d
    rw [Finset.union_comm, add_comm, mul_comm]
    exact (k.early r (by omega)).under (h.covers r) d.symm

theorem sold (h : Tag I m f g) : Sold I m f :=
  ⟨g,h⟩

end Tag

theorem Common.tag (h : Common m f) : Tag ∅ m f f := by
  obtain ⟨a,w,rfl⟩ := h.repr
  have factor : Factor ∅ m (fun x : t.X => a x.z) := by
    intro z hz
    obtain ⟨x,rfl⟩ := X.available (t.crop hz)
    exact ⟨_, h.price x, by simp +contextual⟩
  exact ⟨h.raw, Tape.space (fun _ _ hz => w.long (t.crop hz)),
    (fun x _ => h.price x), (fun _ _ => by rw [sub_self]; exact Price.zero),
    (fun _ _ => factor), factor.covers⟩

namespace Sold

theorem raw (h : Sold I m f) : Raw m f :=
  h.elim fun _ t => t.raw

theorem wide (h : Sold I m f) : Wide f :=
  h.raw.wide

theorem mono (h : Sold I m f) (l : m ≤ n) : Sold I n f :=
  h.elim fun _ t => (t.mono l).sold

theorem zero : Sold I m (0 : t.R) :=
  Tag.zero.sold

theorem add (h : Sold I m f) (k : Sold I m g) : Sold I m (f+g) :=
  let ⟨_,a⟩ := h
  let ⟨_,b⟩ := k
  (a.add b).sold

theorem neg (h : Sold I m f) : Sold I m (-f) :=
  h.elim fun _ t => t.neg.sold

theorem sub (h : Sold I m f) (k : Sold I m g) : Sold I m (f-g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem mul (h : Sold I m f) (k : Sold J n g) (d : Disjoint I J) :
    Sold (I ∪ J) (m+n) (f*g) :=
  let ⟨_,a⟩ := h
  let ⟨_,b⟩ := k
  (a.mul b d).sold

theorem times (h : Sold I m f) (k : Sold ∅ n g) : Sold I (m+n) (f*g) := by
  simpa using h.mul k (Finset.disjoint_empty_right I)

theorem scale (h : Sold ∅ m f) (k : Sold I n g) : Sold I (m+n) (f*g) := by
  simpa using h.mul k (Finset.disjoint_empty_left I)

theorem tiny (w : Wide f) (p : ∀ x, Price (t.E m) (f x)) : Sold I m f :=
  (Tag.tiny w p).sold

theorem sum {ι : Type*} {s : Finset ι} {f : ι → t.R}
    (h : ∀ i ∈ s, Sold I m (f i)) : Sold I m (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

variable [IntegrationTheory] [GenericTheory]

/-- At the top label, restore the phase and we have a paid quantity. -/
theorem paid (h : Sold Finset.univ m f) : Paid m (t.rotor * f) := by
  obtain ⟨g,k⟩ := h
  have tape := t.rotor_tape.mul k.tape
  refine ⟨t.rotor_wide.mul k.raw.wide, diff (t.rotor * g),
    fun s _ hz => tape.output s hz, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases ht : t.Tx
    · simpa using k.covers ht z hz
    rw [t.iso ht]
    refine price_diff (tape.lift hz) (t.crop hz) ?_
    rintro x rfl
    simpa only [zero_add] using! (rotor_exact x).price.mul (k.price x hz)
  · rw [← Pi.sub_apply, ← map_sub, ← mul_sub]
    have za := t.crop hz
    refine price_diff ((t.rotor_wide.lift za).mul ((k.raw.wide.lift za).sub (k.tape.lift hz))) za ?_
    rintro x rfl
    simpa only [zero_add] using! (rotor_exact x).price.mul (k.error x hz)

theorem paid_D [ArcTheory] (h : Sold Finset.univ m f) (s : t.strong) (j : Fin 4) :
    Paid (m+1) (D j (t.rotor * f)) := by
  by_cases hj : j = 3
  · rw [hj]
    exact h.paid.long s
  have k : Raw m (t.rotor * f) := by simpa using t.rotor_raw.mul h.raw
  exact (Paid.tiny (k.wide.der j) (fun x _ => k.der_trans hj x)).mono m.le_succ

end Sold

end Test

/-!
## Transverse derivative estimates from a rich mask

For the enhanced pair contribution we cannot discard transverse
derivatives by width alone. Instead, on averaging, use that they
are very close to derivatives with respect to the mask parameter,
on the leading *jet* approximation. (Not on an expansion in terms
of the input or of solutions of leading transport.) Here we give the
calculus for this step.

* The shift rule (`shift_integral`)
* A class of coefficients following the shifts; second comparison
  `Twin` and its charge consequence
* Background data for both this and the leading-symbol comparison
-/

namespace Test

section

variable {a b : K} {p q : ℝ}

theorem near_window {x} (h : x ∈ Set.Ioo a b) : NearZ x (Set.Icc a b) := by
  have l := sub_pos.mpr h.1
  have r := sub_pos.mpr h.2
  obtain ⟨u,hu⟩ := exists_low l.ne'
  obtain ⟨v,hv⟩ := exists_low r.ne'
  refine ⟨max u v, fun y hy => ?_⟩
  have e := mem_disc.mp hy
  have s := e.abs_lt (hu.mono (le_max_left _ _))
  have t := e.abs_lt (hv.mono (le_max_right _ _))
  rw [abs_of_pos l, abs_lt] at s
  rw [abs_of_pos r, abs_lt] at t
  constructor
  · exact (sub_lt_sub_iff_right x).mp (by simpa using s.1) |>.le
  · exact ((sub_lt_sub_iff_right x).mp t.2).le

private theorem dir_unit {f : K → KC} {x v : K} {d} (h : HasDifZ f x v d) :
    HasDifZ (fun y => v • f y) x 1 d := by
  by_cases hv : v = 0
  · subst v
    rw [← h.difZ, (HasDifZ.dir_zero f x).difZ]
    simp only [zero_smul]
    exact HasDifZ.const _
  simpa [smul_eq_mul, hv] using (h.dir_smul v⁻¹).const_smul v

variable [IntegrationTheory]

private theorem mv {f : K → KC}
    (l : a < b) (s : Price q (b-a))
    (k : LiftsOn f (Set.Icc a b))
    (d : ∀ x ∈ Set.Ioo a b, ∃ u, HasDifZ f x 1 u ∧ Price p u) :
    Price (p+q) (f b - f a) := by
  refine Cart.price_iff.mpr (fun i => ?_)
  let L := (LinearMap.proj i).comp Cart.coord.toLinearMap
  obtain ⟨x,hx,e⟩ := mean_valueZ (f' := fun x => L (difZ f x 1)) l
    (k.coord.apply i) (fun x hx => by
      obtain ⟨u,h,_⟩ := d x hx
      rw [h.difZ]
      exact h.linear L)
  obtain ⟨u,h,t⟩ := d x hx
  rw [map_sub, Pi.sub_apply, e, h.difZ]
  exact (Cart.price_iff.mp t i).mul s

/-- Integrate an approximate shift equation; the shifted derivative
need not itself have a joint lift. -/
theorem shift_integral {f d : K → KC} {v : K}
    (l : a < b) (s : Price q (b-a)) (k : LiftsOn f (Set.Icc a b))
    (m : LiftsOn d (Set.Icc a b)) (e : f a = f b)
    (h : ∀ x ∈ Set.Ioo a b, Shift p x v f (d x)) :
    Price (p+q) (integralZ (boxZ a b) d) := by
  let g (x : K) := integralZ (boxZ a x) d
  have sub {x} (hx : x ∈ Set.Icc a b) : Set.uIcc a x ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hx.1]
    exact fun _ hy => ⟨hy.1,hy.2.trans hx.2⟩
  have gl : LiftsOn g (Set.Icc a b) := by
    refine liftsOn_boxZ (.const _) .id (m.comp LiftsOn.id.snd ?_)
    intro z hz
    exact sub hz.1 (boxZ_set_k .. ▸ hz.2)
  have ga : g a = 0 := by
    unfold g
    rw [integralZ_congr (g := fun _ => d a), integralZ_const_boxZ, Cart.content_k, sub_self,
      zero_smul]
    rw [boxZ_set_k, Set.uIcc_self]
    rintro x rfl
    rfl
  have pay := mv l s (gl.sub ((LiftsOn.const v).smul k)) (p := p) (by
    intro x hx
    obtain ⟨u,r,t⟩ := h x hx
    exact ⟨_, (hasDifZ_primitive m (sub (Set.Ioo_subset_Icc_self hx)) (near_window hx)).sub
      (dir_unit r), t⟩)
  rw [e, sub_sub_sub_cancel_right, ga, sub_zero] at pay
  exact pay

end

variable {t : Test σ} {m n : ℕ}

/-- A transverse derivative at an interior mask time, with a shift
as promised by a rich packet. -/
structure Step (x : t.X) (j : Fin 4) (v : K) : Prop where
  hz : x.z ∈ t.U
  hr : x.r ∈ Set.Ioo (-(t.L x.i).rad) (t.L x.i).rad
  still : t.c.Still x.z j
  single : ∀ i, Shift (2*t.c.N) x.r v
    (fun r => ((t.L x.i).line r).y t.c {i} x.z)
    (Cal.D j (x.l.y t.c {i}) x.z)
  opp : ∀ i, Shift (2*t.c.N) x.r v
    (fun r => ((t.L x.i).line r).yOpp t.c i x.z)
    (Cal.D j (x.l.yOpp t.c i) x.z)

theorem steps (h : t.Tx) (i) (z) (hz : z ∈ t.U) {j} (hj : j ≠ 3) :
    ∃ v, ∀ r ∈ Set.Ioo (-(t.L i).rad) (t.L i).rad, Step (t.pt i r z) j v := by
  obtain ⟨hz',s,rfl⟩ := (t.ruling h z).mp hz
  have rich := (t.side h i).rich
  have hzD := t.sub hz'
  obtain ⟨v,e⟩ := rich.shifts hzD hj
  refine ⟨v, fun r hr => ?_⟩
  rw [pt_of (Set.Ioo_subset_Icc_self hr) hz']
  exact ⟨hz, hr, rich.still hzD hj, fun k => (e k).1 hr, fun k => (e k).2 h hr⟩

/-- Actual width with shift control. -/
structure Follows (m : ℕ) (g : t.R) : Prop where
  raw : Raw m g
  shift : ∀ {x j v}, Step x j v → Shift (2*t.c.N - t.W m) x.r v
    (fun r => g (t.pt x.i r x.z)) (D j g x)

variable {f g : t.R}

namespace Follows

theorem mono (h : Follows m g) (l : m ≤ n) : Follows n g := by
  refine ⟨h.raw.mono l, ?_⟩
  intro x j v s
  obtain ⟨a,d,p⟩ := h.shift s
  exact ⟨a,d,p.mono (sub_le_sub_left (t.W_mono l) _)⟩

theorem space {a : K4 → KC} (h : Raw m (fun x : t.X => a x.z))
    (p : ∀ {x : t.X} {j v}, Step x j v → Price (2*t.c.N - t.W m) (Cal.D j a x.z)) :
    Follows m (fun x : t.X => a x.z) := by
  refine ⟨h, ?_⟩
  intro x j v s
  rw [D_space]
  exact ⟨0, HasDifZ.const (a (t.pad x.z)), by rw [sub_zero]; exact p s⟩

theorem const {a : KC} (h : Price (-t.W m) a) : Follows m (fun _ : t.X => a) :=
  space ⟨.const _, fun _ => h⟩ (fun _ => by
    rw [Cal.D_zoom, (HasDifZ.const a).difZ]; exact Price.zero)

theorem zero : Follows m (0 : t.R) :=
  const Price.zero

variable [ArcTheory]

theorem add (h : Follows m f) (k : Follows m g) : Follows m (f+g) := by
  refine ⟨h.raw.add k.raw, ?_⟩
  intro x j v s
  obtain ⟨a,d,p⟩ := h.shift s
  obtain ⟨b,e,q⟩ := k.shift s
  refine ⟨a+b,d.add e,?_⟩
  rw [h.raw.wide.der_add k.raw.wide, Pi.add_apply, add_sub_add_comm]
  exact p.add q

theorem mul (h : Follows m f) (k : Follows n g) : Follows (m+n) (f*g) := by
  refine ⟨h.raw.mul k.raw, ?_⟩
  intro x j v s
  obtain ⟨a,d,p⟩ := h.shift s
  obtain ⟨b,e,q⟩ := k.shift s
  refine ⟨_, d.mul e, ?_⟩
  change Price _ (_ - (a * g _ + f _ * b))
  rw [pt_self, h.raw.wide.der_mul k.raw.wide, Pi.add_apply, Pi.mul_apply,
    Pi.mul_apply, add_sub_add_comm, ← sub_mul, ← mul_sub]
  apply Price.add
  · rw [W_add, ← sub_sub]
    exact p.mul (k.raw.price x)
  · rw [add_comm m n, W_add, ← sub_sub, mul_comm (f x)]
    exact q.mul (h.raw.price x)

theorem neg (h : Follows m f) : Follows m (-f) := by
  have p : Price (-t.W 0) (-1 : KC) := by rw [W_zero, neg_zero]; exact Price.one.neg
  have n : Follows 0 (-1 : t.R) := const p
  simpa using h.mul n

end Follows
def carrier (t : Test σ) : t.R := fun _ => t.c.n

def Edge (x : t.X) : Prop := x.r = -(t.L x.i).rad ∨ x.r = (t.L x.i).rad

/-- Comparison through one inverse carrier power. The second field
follows shifts; the first is merely regular. We also track vanishing
of the second at the lane endpoints, for labels containing `i`. -/
structure Twin (i : σ) (I : Finset σ) (m : ℕ) (f g : t.R) : Prop where
  wide : Wide f
  follows : Follows m g
  error : ∀ x, Price (t.c.N - t.W m) (f x - g x)
  edge : i ∈ I → ∀ x, Edge x → g x = 0

namespace Twin
variable {i : σ} {I J : Finset σ} {f' g' : t.R}

theorem price (h : Twin i I m f g) (x) : Price (-t.W m) (f x) := by
  rw [← sub_add_cancel (f x) (g x)]
  exact ((h.error x).mono (by price [t.tariff.N_pos])).add
    (h.follows.raw.price x)

theorem mono (h : Twin i I m f g) (l : m ≤ n) : Twin i I n f g :=
  ⟨h.wide, h.follows.mono l, fun x => (h.error x).mono (sub_le_sub_left (t.W_mono l) _), h.edge⟩

theorem refl (h : Follows m f) : Twin i ∅ m f f :=
  ⟨h.raw.wide, h, fun _ => by rw [sub_self]; exact Price.zero, by simp⟩

theorem zero : Twin i I m (0 : t.R) 0 :=
  ⟨.const 0,.zero,fun _ => by rw [sub_self]; exact Price.zero,fun _ _ _ => rfl⟩

variable [ArcTheory]

theorem add (h : Twin i I m f g) (k : Twin i I m f' g') :
    Twin i I m (f+f') (g+g') := by
  refine ⟨h.wide.add k.wide, h.follows.add k.follows, fun x => ?_, fun hi x hx => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (h.error x).add (k.error x)
  · rw [Pi.add_apply, h.edge hi x hx, k.edge hi x hx, zero_add]

theorem neg (h : Twin i I m f g) : Twin i I m (-f) (-g) := by
  refine ⟨h.wide.neg,h.follows.neg,fun x => ?_, fun hi x hx => ?_⟩
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (f x)]
    exact (h.error x).neg
  · rw [Pi.neg_apply, h.edge hi x hx, neg_zero]

theorem mul (h : Twin i I m f g) (k : Twin i J n f' g') :
    Twin i (I ∪ J) (m+n) (f*f') (g*g') := by
  refine ⟨h.wide.mul k.wide, h.follows.mul k.follows, fun x => ?_, fun hi x hx => ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, show f x * f' x - g x * g' x =
      (f x - g x) * f' x + (f' x - g' x) * g x by ring]
    apply Price.add
    · rw [W_add, ← sub_sub]
      exact (h.error x).mul (k.price x)
    · rw [add_comm m n, W_add, ← sub_sub]
      exact (k.error x).mul (h.follows.raw.price x)
  · exact mul_eq_zero.mpr ((Finset.mem_union.mp hi).imp
      (fun hi => h.edge hi x hx) (fun hi => k.edge hi x hx))

variable [IntegrationTheory]

private theorem step_small (h : Twin i I m f g) (ht : t.Tx) (hi : i ∈ I)
    {z} (hz : z ∈ t.U) {j} (hj : j ≠ 3) :
    Price (2*t.c.N - t.W m + -t.c.g) (diff (D j g) z) := by
  have k (b) : Price (2*t.c.N - t.W m + -t.c.g)
      ((t.L b).avg (fun r => D j g (t.pt b r z))) := by
    obtain ⟨v,s⟩ := steps ht b z hz hj
    have w := h.follows.raw.wide
    have za := t.crop hz
    have a := t.good b
    refine shift_integral (v := v) ((neg_lt_zero.mpr a.pos).trans a.pos)
      (a.rad.sub a.rad.neg) (w.lift za b) ((w.der j).lift za b) ?_ ?_
    · exact (h.edge hi _ (.inl (cap_of ⟨le_rfl, a.le⟩))).trans
        (h.edge hi _ (.inr (cap_of ⟨a.le, le_rfl⟩))).symm
    · intro r hr
      have hr' := Set.Ioo_subset_Icc_self hr
      have u := h.follows.shift (s r hr)
      beta_reduce
      rw [pt_of hr' za] at u ⊢
      exact u
  simpa only [diff_eq, ite_eq_left ht] using (k false).sub (k true)

/-- The transverse derivative is paid even with binary enhancement,
by shifting the derivative on the better field and using width
on the error. -/
theorem paid [GenericTheory] (h : Twin i I m f g) (ht : t.Tx) (hi : i ∈ I)
    {j} (hj : j ≠ 3) : Paid m (t.carrier * D j f) := by
  have gW := h.follows.raw.wide
  have w := h.wide.sub gW
  have nW : Wide t.carrier := .const _
  have paid : Paid m (t.carrier * D j g) := by
    refine Paid.of_mean (nW.mul (gW.der _)) (fun z hz => ?_)
    rw [diff_factor (f := t.carrier * D j g) (g := D j g) (t.crop hz) t.c.n (fun _ _ => rfl)]
    exact (t.scene.n.price.mul (h.step_small ht hi hz hj)).mono
      (by price [t.tariff.h_lt_N,t.tariff.h_pos])
  rw [← sub_add_cancel f g, w.der_add gW, mul_add]
  refine Paid.add ?_ paid
  refine Paid.tiny (nW.mul (w.der _)) (fun x _ => ?_)
  exact (t.scene.n.price.mul (w.der_price h.error j x)).mono (by
    rw [rate, ite_eq_right hj]
    price [t.tariff.h_pos])

end Twin

/-! ## Geometry charges for both comparisons -/

variable {f' g' : t.R}

namespace Common

theorem mono (h : Common m g) (l : m ≤ n) : Common n g :=
  ⟨fun x => (h.price x).mono (neg_le_neg (t.C_mono l)), h.repr⟩

theorem add (h : Common m f) (k : Common m g) : Common m (f+g) := by
  obtain ⟨a,w,rfl⟩ := h.repr
  obtain ⟨b,v,rfl⟩ := k.repr
  exact ⟨fun x => (h.price x).add (k.price x), a+b, fun _ hz => (w hz).add (v hz), rfl⟩

theorem mul (h : Common m f) (k : Common n g) : Common (m+n) (f*g) := by
  obtain ⟨a,w,rfl⟩ := h.repr
  obtain ⟨b,v,rfl⟩ := k.repr
  refine ⟨fun x => ?_, a*b, fun _ hz => (w hz).mul (v hz), rfl⟩
  rw [C_add, neg_add]
  exact (h.price x).mul (k.price x)

end Common

/-- Both comparisons, for scalar geometry coefficients. -/
structure Both (m : ℕ) (f g : t.R) : Prop where
  common : Common m g
  tag : Tag ∅ m f g
  twin : ∀ i : σ, Twin i ∅ m f g

namespace Both

theorem refl (u : Common m f) (v : Follows m f) : Both m f f :=
  ⟨u,u.tag,fun _ => .refl v⟩

theorem mono (h : Both m f g) (l : m ≤ n) : Both n f g :=
  ⟨h.common.mono l, h.tag.mono l, fun i => (h.twin i).mono l⟩

theorem const {a : KC} (p : Price (-t.C m) a) :
    Both m (fun _ : t.X => a) (fun _ => a) :=
  refl (.const p) (.const (p.mono (neg_le_neg (t.C_le_W m))))

theorem fixed {a : KC} (p : Price 0 a) :
    Both m (fun _ : t.X => a) (fun _ => a) :=
  (const (m := 0) (by simpa using p)).mono (Nat.zero_le _)

variable [ArcTheory]

theorem add (h : Both m f g) (k : Both m f' g') : Both m (f+f') (g+g') :=
  ⟨h.common.add k.common, h.tag.add k.tag, fun i => (h.twin i).add (k.twin i)⟩

theorem mul (h : Both m f g) (k : Both n f' g') :
    Both (m+n) (f*f') (g*g') :=
  ⟨h.common.mul k.common, by simpa using h.tag.mul k.tag (Finset.disjoint_empty_left _),
    fun i => by simpa using (h.twin i).mul (k.twin i)⟩

omit [ArcTheory] in
theorem make (w : Wide f) (k : Both m g g)
    (p : ∀ x, Price (t.c.N - t.W m) (f x - g x)) : Both m f g := by
  have a : Tag ∅ m (f-g) 0 := .tiny (w.sub k.tag.raw.wide)
    (fun x => (p x).mono (by price [t.tariff.h_pos,t.tariff.h_lt_N]))
  exact ⟨k.common, by simpa using a.add k.tag,
    fun i => ⟨w,(k.twin i).follows,p, by simp⟩⟩

theorem sum {ι : Type} {s : Finset ι} {f g : ι → t.R}
    (h : ∀ i ∈ s, Both m (f i) (g i)) :
    Both m (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fixed Price.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (by simp [hj]))

theorem prod {ι : Type} {s : Finset ι} {f g : ι → t.R}
    (h : ∀ i ∈ s, Both m (f i) (g i)) :
    Both (s.card * m) (fun x => ∏ i ∈ s, f i x) (fun x => ∏ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact fixed Price.one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h _ (by simp [hj]))

theorem det {f g : t.X → KM}
    (h : ∀ a b, Both m (fun x => f x a b) (fun x => g x a b)) :
    Both (4*m) (fun x => (f x).det) (fun x => (g x).det) := by
  simp only [Matrix.det_apply']
  refine sum (fun i _ => ?_)
  rw [show 4*m = 0 + (Finset.univ : Finset (Fin 4)).card * m by simp]
  exact (fixed (m := 0) (Price.intCast (Equiv.Perm.sign i))).mul
    (prod (s := Finset.univ) (fun a _ => h (i a) a))

end Both

/-! ### Data from the scene -/

theorem cheap (t : Test σ) : -t.C 1 ≤ -t.c.g := by
  price [t.tariff.g_lt_p,t.tariff.p_pos]

theorem common_gold {a : K4 → KC} (h : t.c.Gold a) :
    Common 1 (fun x : t.X => a x.z) :=
  ⟨fun x => (h.price x.sub).mono t.cheap, a,
    (h.width.subset t.sub).mono le_rfl t.tariff.g_lt_p.le,rfl⟩

theorem both_gold {a : K4 → KC} (h : t.c.Gold a)
    (p : ∀ {x : t.X} {j v}, Step x j v → Price (2*t.c.N) (Cal.D j a x.z)) :
    Both 1 (fun x : t.X => a x.z) (fun x => a x.z) :=
  .refl (common_gold h) (.space (common_gold h).raw
    (fun s => (p s).mono (by price [t.tariff.w_pos])))

section
variable {α β : Type}

theorem hol_entry {A : Type} [Arcs A] {u : A → Matrix α β KC} {s : Set A}
    (h : Hol u s) (i j) : Hol (fun x => u x i j) s :=
  fun _ ha hm => (h ha hm).entry i j

theorem has_entry {A : Type} [Add A] [SMul K A] {u : A → Matrix α β KC} {z v d}
    (h : HasDifZ u z v d) (i j) : HasDifZ (fun x => u x i j) z v (d i j) :=
  (HasDifZ.apply (E := fun _ => β → KC) h i).apply j

variable {a : K4 → Matrix α β KC}

theorem width_entry {S T p} (h : Width S T p a) (i j) :
    Width S T p (fun z => a z i j) :=
  fun _ hz => hol_entry (h hz) i j

variable [Finite α] [Finite β]

theorem deriv_entry [ArcTheory] {z} (h : HolAt a z) (j i k) :
    Cal.D j (fun z => a z i k) z = Cal.D j a z i k :=
  (has_entry (h.hasDifZ _) i k).difZ

omit [Finite α] [Finite β] in
theorem gold_entry (h : t.c.Gold a) (i j) :
    t.c.Gold (fun z => a z i j) :=
  ⟨width_entry h.width i j, h.lifts.entry i j, fun _ hz => (h.price hz).entry i j⟩

theorem both_matrix [ArcTheory] (h : t.c.Gold a)
    (p : ∀ {x : t.X} {j v}, Step x j v → Price (2*t.c.N) (Cal.D j a x.z)) (i k) :
    Both 1 (fun x : t.X => a x.z i k) (fun x => a x.z i k) := by
  refine both_gold (gold_entry h i k) ?_
  intro x j v s
  rw [deriv_entry (h.width.atZ x.sub)]
  exact (p s).entry i k

end

open SW.Rosen

/-- A geometry coefficient without comparison change. -/
abbrev Gem (m : ℕ) (f : t.R) : Prop := Both m f f

namespace Gem

variable {a : t.X → Mat2 KC}

-- Basic vector of four fields.

theorem vec {u v : t.R} {e : t.X → Vec2 KC}
    (hu : Gem m u) (he : ∀ i, Gem m (fun x => e x i)) (hv : Gem m v) (i) :
    Gem m (fun x => SW.Rosen.vec (u x) (e x) (v x) i) := by
  fin_cases i
  · exact hu
  · exact he 0
  · exact he 1
  · exact hv

theorem metric (h : ∀ i j, Gem m (fun x => a x i j)) (i j) :
    Gem m (fun x => SW.Rosen.metric (a x) i j) := by
  have z : Gem m (fun _ : t.X => 0) := Both.fixed Price.zero
  have u : Gem m (fun _ : t.X => -1) := Both.fixed Price.one.neg
  fin_cases i
  · exact vec (e := fun _ => 0) z (fun _ => z) u j
  · exact vec z (h 0) z j
  · exact vec z (h 1) z j
  · exact vec (e := fun _ => 0) u (fun _ => z) z j

end Gem

def base (t : Test σ) : Tree.M t.R :=
  Matrix.of fun i j x => t.c.m x.z i j

def velocity (t : Test σ) (i : σ) (j : Fin 2) : t.R :=
  fun _ => t.b.v i j

theorem velocity_ok (t : Test σ) (i j) : Gem 1 (t.velocity i j) :=
  Both.const (((t.band.v i).apply j).mono t.cheap)

theorem half_eq : (EE.half : KC) = (2:KC)⁻¹ := by rw [EE.half, map_inv₀, map_ofNat]

theorem half_price : Price 0 (EE.half : KC) := by rw [half_eq]; zprice []

section
variable [ArcTheory]

theorem base_ok (t : Test σ) (i j) : Gem 1 (t.base i j) :=
  Gem.metric (both_matrix (t := t) t.scene.Γ (fun s => s.still.Γ)) i j

theorem G_ok (t : Test σ) (i j) : Gem 1 (fun x : t.X => t.c.G x.z i j) :=
  both_matrix t.scene.G (fun s => s.still.G) i j

theorem u_ok (t : Test σ) (i j) : Gem 1 (fun x : t.X => t.c.u x.z i j) :=
  Gem.metric t.G_ok i j

theorem mom_ok (t : Test σ) (i j) : Gem 4 (fun x : t.X => t.b.mom t.c x.z i j) := by
  have b (k) : Gem 2 (fun x : t.X => (t.c.G x.z *ᵥ t.b.v i) k) :=
    Both.sum (s := Finset.univ) (fun l _ => (t.G_ok k l).mul (t.velocity_ok i l))
  have d : Gem 3 (fun x : t.X => t.b.v i ⬝ᵥ (t.c.G x.z *ᵥ t.b.v i)) :=
    Both.sum (s := Finset.univ) (fun k _ => (t.velocity_ok i k).mul (b k))
  have a : Gem 0 (fun _ : t.X => EE.half) := Both.fixed half_price
  have om : Gem 3 (fun x : t.X => SW.Rosen.omega (t.c.G x.z) (t.b.v i)) := a.mul d
  have hz : Gem 1 (fun _ : t.X => t.b.refHz i) :=
    Both.const ((t.band.refHz i).mono t.cheap)
  exact hz.mul (Gem.vec (e := fun _ => t.b.v i) (Both.fixed Price.one)
    (fun k => (t.velocity_ok i k).mono (by decide)) om j)

theorem total_ok (t : Test σ) (I j) : Gem 4 (fun x : t.X => t.b.total t.c I x.z j) := by
  simp only [Band.total, Tree.mom, Finset.sum_apply]
  exact Both.sum (fun i _ => t.mom_ok i j)

theorem bg_ok (t : Test σ) (i j) :
    Both 1 (fun x => t.c.bg x.z i j) (t.base i j) :=
  Both.make (common_gold (t := t) (gold_entry t.scene.bg i j)).wide
    (t.base_ok i j)
    (fun x => (x.ready.bg.entry i j).mono (by price [t.tariff.N_pos,t.tariff.w_pos]))

theorem sold_carrier_bg (t : Test σ) (i j) :
    Sold ∅ 0 (t.carrier * ((fun x => t.c.bg x.z i j) - t.base i j)) :=
  Sold.tiny ((Wide.const _).mul ((t.bg_ok i j).tag.raw.wide.sub (t.base_ok i j).common.wide))
    (fun x => (t.scene.n.price.mul (x.ready.bg.entry i j)).mono
      (by price [t.tariff.h_pos,t.tariff.h_lt_N]))

omit [ArcTheory] in
theorem μ_ok (t : Test σ) : Gem 1 (fun x : t.X => t.c.μ x.z) :=
  both_gold t.scene.μ (fun s => s.still.μ)

omit [ArcTheory] in
theorem ν_ok (t : Test σ) : Common 2 (fun x : t.X => t.c.ν x.z) := by
  simp only [Solo.Scene.ν, pow_two, mul_inv_rev]
  have h := common_gold (t := t) t.scene.amp_inv
  exact h.mul h

omit [ArcTheory] in
theorem μ_tag (t : Test σ) :
    Tag ∅ 2 (fun x : t.X => t.c.μ x.z) (fun x => t.c.ν x.z) :=
  { t.ν_ok.tag with
    raw := t.μ_ok.tag.raw.mono (by decide)
    error := fun x _ => x.ready.μ.mono
      (by price [t.tariff.h_pos,t.tariff.w_pos,t.tariff.h_lt_N]) }

variable [FineTheory]

omit [ArcTheory] in
theorem X.model (x : t.X) : t.c.Model x.z :=
  t.scene.model x.sub

theorem di_ok (t : Test σ) :
    Both 4 (fun x : t.X => (t.c.bg x.z).det⁻¹) (fun x => (t.c.m x.z).det⁻¹) := by
  simp only [← Ring.inverse_eq_inv', ← Matrix.det_nonsing_inv,
    (X.model _).inv]
  exact Both.det (m := 1) (fun i j =>
    Both.make (common_gold (gold_entry t.scene.bg_inv i j)).wide (t.u_ok i j)
      (fun x => (x.model.near.entry i j).mono
        (by price [t.tariff.N_pos,t.tariff.g_lt_w,t.tariff.w_pos])))

end

/-! ### Large carrier and cosmological constant -/

def scaleΛ (t : Test σ) : KC := t.c.n⁻¹ ^ 2 * t.c.Λ

@[simp] theorem carrier_inv (t : Test σ) : t.carrier * t.carrier⁻¹ = 1 :=
  funext fun _ => mul_inv_cancel₀ t.scene.n.ne_zero

theorem carrier_wide (t : Test σ) : Wide t.carrier := .const _

theorem inv_carrier (t : Test σ) : Price t.c.N t.c.n⁻¹ := by
  simpa using t.scene.n.inv.price

theorem inv_common (t : Test σ) : Common 0 t.carrier⁻¹ :=
  (Common.const (t := t) (m := 0)
    (t.inv_carrier.mono (by simpa using t.tariff.N_pos.le)))

theorem scaleΛ_price (t : Test σ) : Price (4*t.c.N) t.scaleΛ :=
  (((t.inv_carrier).pow 2).mul t.scene.Λ).mono (by price [])

theorem Λ_ok (t : Test σ) : Both 0 (fun _ : t.X => t.scaleΛ) (fun _ => 0) :=
  Both.make (.const _) (Both.fixed Price.zero) (fun _ => by
    rw [sub_zero]
    exact t.scaleΛ_price.mono (by price [t.tariff.N_pos]))

theorem sold_carrier_Λ (t : Test σ) :
    Sold ∅ 0 (t.carrier * (fun _ => t.scaleΛ)) :=
  Sold.tiny (t.carrier_wide.mul (.const _)) (fun _ =>
    (t.scene.n.price.mul t.scaleΛ_price).mono (by price [t.tariff.h_pos,t.tariff.h_lt_N]))

/-! ### Frequencies and moment -/

def hz (t : Test σ) (i : σ) : t.R :=
  fun x => x.l.hz i

theorem sold_hz (t : Test σ) (i) : Sold ∅ 1 (t.hz i) := by
  have w : Wide (t.hz i) := Wide.line (fun l _ => l.hz i) (fun b => (t.good b).hz i)
    (fun _ _ _ _ _ => Hol.const _)
  let g : t.R := fun _ => t.b.refHz i
  have k : Sold ∅ 1 g := (Common.const ((t.band.refHz i).mono t.cheap)).tag.sold
  rw [← sub_add_cancel (t.hz i) g]
  exact (Sold.tiny (w.sub k.wide) (fun x =>
    (x.good.pitch.hz_sub i).mono
      (by price [t.tariff.h_pos,t.tariff.h_lt_N,t.tariff.p_lt_w,t.tariff.w_pos]))).add k

theorem hz_D (t : Test σ) (i j) : D j (t.hz i) = 0 :=
  D_time (t := t) (fun b r => ((t.L b).line r).hz i) j

def inertia (t : Test σ) (a b : Fin 2) : t.R :=
  t.carrier * ∑ i, t.hz i * (t.velocity i a * t.velocity i b)

theorem inertia_eq (t : Test σ) (a b) (x : t.X) :
    t.inertia a b x = moment t.c t.b x.l a b := by
  simp only [inertia, moment, screen, Matrix.smul_apply, Matrix.sum_apply, Pi.mul_apply,
    Finset.sum_apply]
  rfl

theorem inertia_wide (t : Test σ) (a b) : Wide (t.inertia a b) :=
  t.carrier_wide.mul (Wide.sum (fun i _ =>
    (t.sold_hz i).wide.mul ((Wide.const _).mul (Wide.const _))))

theorem inertia_price (h : t.Tx) (a b) (x : t.X) :
    Price (-t.C 1) (t.inertia a b x) := by
  rw [inertia_eq, moment, ← sub_zero (screen t.b x.l.hz), ← (t.pair h).conserve,
    screen, screen, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.vecMulVec_apply]
  have p (i) := (x.good.pitch.hz_sub i).mul
    (((t.band.v i).apply a).mul ((t.band.v i).apply b))
  exact (t.scene.n.price.mul (Price.sum (fun i _ => p i))).mono
    (by price [t.tariff.g_lt_p,t.tariff.p_pos])

/-! ### The fields themselves follow the mask shifts in a pair -/

theorem Follows.entry [ArcTheory] (a : Line σ → K4 → KM)
    (w : ∀ x : t.X, HolAt (a x.l) x.z)
    (d : ∀ {x : t.X} {j v}, Step x j v → Shift (2*t.c.N) x.r v
       (fun r => a ((t.L x.i).line r) x.z) (Cal.D j (a x.l) x.z))
    {i k} (h : Raw m (fun x : t.X => a x.l x.z i k)) :
    Follows m (fun x : t.X => a x.l x.z i k) := by
  refine ⟨h, ?_⟩
  intro x j v s
  obtain ⟨u,du,p⟩ := d s
  refine ⟨u i k, (has_entry du i k).congr ?_, ?_⟩
  · refine (near_window s.hr).mono (fun r hr => ?_)
    exact show a ((t.L x.i).line r) x.z i k = a (t.pt _ _ _).l (t.pt _ _ _).z i k by
      rw [l_pt hr, z_pt x.hz]
  rw [D_line (fun l z => a l z i k), deriv_entry (w x)]
  exact (p.entry i k).mono (by price [t.tariff.w_pos])

section
variable [Solo.Theory]

theorem raw_y (t : Test σ) (I a b) :
    Raw 1 (fun x : t.X => x.l.y t.c I x.z a b) := by
  refine ⟨Wide.line (fun l z => l.y t.c I z a b) ?_ ?_, fun x => ?_⟩
  · exact fun i => ((Solo.Theory.lane (t.good i)).y I).entry a b
  · intro i r hr
    exact (width_entry ((Solo.Theory.bounds ((t.good i).good hr)).y I).width a b).subset t.sub
  · exact (((Solo.Theory.bounds x.good).y I).price x.sub |>.entry a b).mono
      (by price [t.tariff.p_lt_w,t.tariff.w_pos])

theorem raw_opp (t : Test σ) (i a b) :
    Raw 1 (fun x : t.X => x.l.yOpp t.c i x.z a b) :=
  t.rotor_raw.mul (t.raw_y (rest i) a b)

variable [ArcTheory]

theorem follows_y (t : Test σ) (i a b) :
    Follows 1 (fun x : t.X => x.l.y t.c {i} x.z a b) :=
  Follows.entry (fun l => l.y t.c {i})
    (fun x => ((Solo.Theory.bounds x.good).y _).width.atZ x.sub)
    (fun s => s.single i) (t.raw_y _ _ _)

theorem follows_opp (t : Test σ) (i a b) :
    Follows 1 (fun x : t.X => x.l.yOpp t.c i x.z a b) := by
  refine Follows.entry (fun l => l.yOpp t.c i) (fun x => ?_) (fun s => s.opp i)
    (t.raw_opp _ _ _)
  exact (x.good.pitch.payment.atZ x.sub).smul'
    (((Solo.Theory.bounds x.good).y _).width.atZ x.sub)

end

theorem edge_y (h : t.Tx) (i) (x : t.X) (e : Edge x) :
    x.l.y t.c {i} x.z = 0 := by
  have k := (t.side h x.i).rich
  rcases e with e | e
  · rw [X.l, e]
    exact k.left i x.sub
  · rw [X.l, e]
    exact k.right i x.sub

end Test

/-!
## Leading payments for metric fields

Use Solo leading solutions to assign leading symbols. For the
complement in a transaction this involves an average bound on the
primitive from endpoint chords, obtained with Fubini.
-/

namespace Test

/-! ## Mask cancellation and Fubini -/

def mark (t : Test σ) (i : σ) (l : Line σ) : KC :=
  l.input i t.anchor (t.word i)

def recvSide (t : Test σ) (i : σ) (b : Bool) (f : Line σ → KC) : KC :=
  let L := t.L b
  L.avg fun r => t.mark i (L.line r) * f (L.line r)

def recv (t : Test σ) (i : σ) : (Line σ → KC) →ₗ[KC] KC where
  toFun f := t.recvSide i false f - t.recvSide i true f
  map_add' f g := by
    simp only [recvSide, Pi.add_apply, mul_add, Lane.avg, integralZ_add]
    abel
  map_smul' a f := by
    simp only [recvSide, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a,
      Lane.avg, integralZ_factor, RingHom.id_apply, mul_sub]

/-- Charge after combining some complementary data with a marked leaf. -/
structure Return (t : Test σ) (i : σ) (p : ℝ) (f : Line σ → KC) : Prop where
  lift : ∀ b, LiftsOn (fun r => f ((t.L b).line r)) (t.mask b).set
  price : Price p (t.recv i f)

variable {t : Test σ} {p q : ℝ} {i : σ}

theorem mark_lift (t : Test σ) (i b) :
    LiftsOn (fun r => t.mark i ((t.L b).line r)) (t.mask b).set :=
  (((t.good b).input i).comp (LiftsOn.id.pair (.const t.anchor))
    (fun _ hr => ⟨mask_mem hr,t.sub (t.crop t.root)⟩)).apply _

namespace Return

variable {f g : Line σ → KC}

theorem mono (h : t.Return i p f) (l : q ≤ p) : t.Return i q f :=
  ⟨h.lift,h.price.mono l⟩

theorem add (h : t.Return i p f) (k : t.Return i p g) :
    t.Return i p (fun l => f l + g l) := by
  change t.Return i p (f+g)
  exact ⟨fun b => (h.lift b).add (k.lift b), by rw [map_add]; exact h.price.add k.price⟩

theorem neg (h : t.Return i p f) : t.Return i p (fun l => -f l) :=
  show t.Return i p (-f) from
    ⟨fun b => (h.lift b).neg, by rw [map_neg]; exact h.price.neg⟩

theorem times (h : t.Return i p f) {a : KC} (k : Price q a) :
    t.Return i (p+q) (fun l => f l * a) := by
  refine ⟨fun b => (h.lift b).mul (.const _), ?_⟩
  simp only [mul_comm _ a]
  rw [show (fun l => a * f l) = a • f from rfl, map_smul, add_comm]
  exact k.mul h.price

theorem smul (h : t.Return i p f) {a : K} (k : Price q a) :
    t.Return i (p+q) (fun l => a • f l) := by
  simp only [Algebra.smul_def]
  change t.Return i _ (fun l => KC.ofK a * f l)
  simp only [mul_comm (KC.ofK a)]
  exact h.times k.ofK

variable [IntegrationTheory] [GenericTheory]

theorem integral (F : K → Line σ → KC) {μ : MeasureZ K} [μ.Finite]
    (mass : Price q μ.mass)
    (h : ∀ s ∈ μ.set, t.Return i p (F s))
    (u : ∀ b, LiftsOn (fun x => F x.2 ((t.L b).line x.1)) ((t.mask b).set ×ˢ μ.set)) :
    t.Return i (q+p) (fun l => ∫ᶻ s, F s l ∂μ) := by
  refine ⟨fun b => LiftsOn.integralZ_finite (u b), ?_⟩
  have w (b) := ((t.mark_lift i b).comp LiftsOn.id.fst (fun _ hx => hx.1)).mul (u b)
  have k (b) : LiftsOn (fun s => t.recvSide i b (F s)) μ.set :=
    LiftsOn.integralZ_finite ((w b).comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
      (fun _ hx => ⟨hx.2,hx.1⟩))
  have e (b) : t.recvSide i b (fun l => ∫ᶻ s, F s l ∂μ) =
      ∫ᶻ s, t.recvSide i b (F s) ∂μ := by
    unfold recvSide Lane.avg
    simp only [← integralZ_factor]
    exact integralZ_swap_finite (w b)
  change Price _ (t.recvSide i false _ - t.recvSide i true _)
  rw [e, e, ← integralZ_sub]
  exact price_integralZ_finite mass ((k false).sub (k true)) (fun _ hs => (h _ hs).price)

end Return

/-! ### The endpoint chords -/

theorem tx_chord (h : t.Tx) {z} (hz : z ∈ t.U) :
    Set.MapsTo (put z) (t.c.chord z) t.U := by
  obtain ⟨hz',s,rfl⟩ := (t.ruling h z).mp hz
  intro r hr
  rw [show put (axis s) r = axis r from put_put ..]
  exact (t.ruling h _).mpr ⟨(t.pair h).chord _ hz' hr, r,rfl⟩

theorem return_take [IntegrationTheory] [GenericTheory]
    (ht : t.Tx) (f : Line σ → K4 → KC)
    (u : ∀ b, LiftsOn (fun x => f ((t.L b).line x.1) x.2) ((t.L b).strip t.c))
    (v : ∀ z ∈ t.U, t.Return i p (fun l => f l z))
    {z} (hz : z ∈ t.U) :
    t.Return i (p - 2*t.c.g) (fun l => t.c.take (f l) z) := by
  have hzD := t.sub (t.crop hz)
  have put_mem := t.scene.slab.maps hzD
  have hinge := t.scene.slab.hinge
  have part (a : K) (g : K4 → K)
      (l : LiftsOn g t.c.D) (r : ∀ z ∈ t.c.D, Price (-t.c.g) (g z))
      (d : Price (-t.c.g) (z 3 - a))
      (sub : Set.uIcc a (z 3) ⊆ t.c.chord z) :
      t.Return i (p - 2*t.c.g)
        (fun l => ∫ᶻ s in a..(z 3), g (put z s) • f l (put z s)) := by
    rw [← boxZ_set_k] at sub
    rw [← boxZ_mass_k] at d
    rw [show p - 2*t.c.g = -t.c.g + (p + -t.c.g) by ring]
    refine Return.integral _ d (fun s hs =>
      (v _ (tx_chord ht hz (sub hs))).smul (r _ (put_mem (sub hs)))) (fun b => ?_)
    have put_lift : LiftsOn (fun x : K × K => put z x.2)
        ((t.mask b).set ×ˢ (boxZ a (z 3)).set) :=
      (lifts_put z).comp LiftsOn.id.snd (Set.mapsTo_univ ..)
    exact (l.comp put_lift (fun _ hx => put_mem (sub hx.2))).smul
      ((u b).comp (LiftsOn.id.fst.pair put_lift)
        (fun _ hx => ⟨mask_mem hx.1,put_mem (sub hx.2)⟩))
  exact (part _ _ hinge.lifts (fun _ hx => hinge.price hx)
    (t.scene.slab.left_price hzD) Set.subset_union_left).add
    (part _ _ ((LiftsOn.const 1).sub hinge.lifts)
      (fun _ hx => (Price.one.mono (neg_nonpos.mpr t.tariff.g_pos.le)).sub (hinge.price hx))
      (t.scene.slab.right_price hzD) Set.subset_union_right)

/-! ### Ruling discs in a recovery experiment -/

private theorem put_diff {f : K4 → SW.Lane KC} {z : K4} {s : K}
    (h : HasDifZ f (put z s) (Pi.single 3 1) 0) :
    HasDifZ (fun r => f (put z r)) s 1 0 := by
  refine h.congr_line (Filter.Eventually.of_forall (fun r => congrArg f ?_))
  simp only [put_eq, smul_eq_mul, mul_one, add_sub_right_comm, add_smul, add_assoc]

theorem input_long [IntegrationTheory] [Solo.Theory]
    (hs : t.strong) (b) (r) (hr : r ∈ (t.L b).window) {z} (hz : z ∈ t.U) (i) :
    Long t.c.p z (((t.L b).line r).input i) := by
  let l := (t.L b).line r
  have g : l.Good t.c t.b := (t.good b).good hr
  have d {z} (hz : z ∈ t.A) : HasDifZ (l.input i) z (Pi.single 3 1) 0 := by
    have h := (Solo.Theory.playback g).drive i (t.sub hz)
      ((t.stable.near hz).mono fun _ hx => (t.quiet hs).taper hx)
    exact h.congr_value (h.difZ.symm.trans (t.flat hs b r hr i hz))
  let f (s : K) := l.input i (put z s)
  refine (Hol.const (f (z 3))).congr (fun s hs => ?_)
  have u : Set.MapsTo (put z) (Set.uIcc (z 3) s) t.A :=
    fun _ hx => t.stable.put_maps (t.crop hz)
      ((mem_disc.mp hs).of_abs_le (Set.abs_sub_left_of_mem_uIcc hx))
  exact (eq_of_hasDifZ_zero (f := f)
    ((g.input_lifts i).comp (lifts_put z) (fun _ hx => t.sub (u hx)))
    (fun _ hx => put_diff (d (u (Set.uIoo_subset_uIcc_self hx))))).symm

theorem rotor_inv_tape [ArcTheory] (t : Test σ) : Tape t.rotor⁻¹ :=
  ⟨fun _ hz b => (t.rotor_tape.lift hz b).inv (fun _ _ => (rotor_exact _).ne_zero),
    fun s _ _ _ hr hz => Hol.inv (t.rotor_tape.long s hr hz)
      (fun _ _ => rotor_exact _)⟩

/-! ### Metric leading symbols: reduction to factorization and an echo bound -/

def predicted (t : Test σ) (i : σ) (x : t.X) : KM :=
  (t.rotor x)⁻¹ • x.l.echo t.c t.b i x.z

section

variable [Solo.Theory]

theorem y_price (x : t.X) (I) : Price (-t.C 1) (x.l.y t.c I x.z) :=
  ((Solo.Theory.bounds x.good).y I).price x.sub |>.mono (by price [t.tariff.p_pos])

theorem echo_error (h : t.Tx) (x : t.X) (hx : x.z ∈ t.U) (i) :
    Price (t.c.h / 2) (x.l.y t.c (rest i) x.z - t.predicted i x) := by
  have p := (rotor_exact x).inv.price.smul
    ((Solo.Theory.leading x.good).echo h i x.sub (fun _ hs => t.taper (tx_chord h hx hs)))
  change Price _ (_ • (t.rotor x • _ - _)) at p
  rw [smul_sub, inv_smul_smul₀ (rotor_exact x).ne_zero, neg_zero, zero_add] at p
  exact p

private theorem y_tag {I a b} {g : t.R} (w : Tape g)
    (e : ∀ x : t.X, x.z ∈ t.U → Price (t.c.h / 2) (x.l.y t.c I x.z a b - g x))
    (f : t.Tx → I.card < 23 → Factor I 1 g)
    (c : t.Tx → Covers I 1 g) :
    Tag I 1 (fun x : t.X => x.l.y t.c I x.z a b) g := by
  refine ⟨t.raw_y I a b,w,fun x hx => ?_, fun x hx => ?_,f,c⟩
  · rw [← sub_sub_cancel (x.l.y t.c I x.z a b) (g x)]
    exact ((y_price x I).entry a b).sub ((e x hx).mono
      (by price [t.tariff.p_pos,t.tariff.h_pos]))
  · exact (e x hx).mono (by price [t.tariff.h_pos,t.tariff.w_pos])

variable [IntegrationTheory]

private theorem build_tag_of (I : Finset σ) (a b)
    (u : I ≠ Finset.univ) (v : I.card ≠ 23)
    (h : t.Tx → Factor I 1 (fun x : t.X => x.l.build t.c t.b x.z I a b)) :
    Tag I 1 (fun x : t.X => x.l.y t.c I x.z a b)
      (fun x => x.l.build t.c t.b x.z I a b) := by
  refine y_tag ?_ (fun x hx =>
    ((Solo.Theory.leading x.good).build u v x.sub (t.taper hx)).entry a b)
    (fun r _ => h r) (fun r => (h r).covers r)
  let f (l : Line σ) z := l.build t.c t.b z I a b
  refine Tape.line f (fun _ _ =>
    Lift.line f (fun b' => ((Solo.Theory.lane (t.good b')).build I).entry a b)) ?_
  exact fun s k r hr z hz => hol_entry
    ((Solo.Theory.leading ((t.good k).good hr)).long_build (t.sub (t.crop hz))
      (input_long s k r hr hz) I) _ _

private theorem echo_tag_of [ArcTheory] (h : t.Tx) (i a b)
    (u : ∀ z ∈ t.U, t.Return i (t.ε - t.C 1) (fun l => l.echo t.c t.b i z a b)) :
    Tag (rest i) 1 (fun x : t.X => x.l.y t.c (rest i) x.z a b)
      (fun x => t.predicted i x a b) := by
  let f (l : Line σ) z := l.echo t.c t.b i z a b
  refine y_tag ?_ (fun x hx => (echo_error h x hx i).entry a b) ?_ ?_
  · refine t.rotor_inv_tape.mul (Tape.line f ?_ ?_)
    · intro z hz k
      rw [← (t.good k).box_set]
      refine ((u z hz).lift k).congr (fun r hr => ?_)
      simp only [l_pt (mask_mem hr), z_pt (t.crop hz), f]
    · exact fun s k r hr z hz => hol_entry
        ((Solo.Theory.leading ((t.good k).good hr)).long_echo (t.sub (t.crop hz))
          (input_long s k r hr hz) i) _ _
  · rw [rest_card, h]
    intro _ h
    omega
  · intro _ z hz
    rw [diff_eq_avg h (t.crop hz) (fun l => t.mark i l * f l z)]
    · exact (u z hz).price
    · rintro x rfl
      rw [rest_eq, compl_compl, token_singleton, mul_comm t.rotor, mul_assoc]
      change t.stake i x * (t.rotor x * ((t.rotor x)⁻¹ * _)) = _
      rw [mul_inv_cancel_left₀ (rotor_exact x).ne_zero]
      rfl

end

omit [Fintype σ] in
theorem multi_smul {B : Type} [AddCommMonoid B] [Module KC B]
    {I : Finset σ} {f : (σ → KM) → B}
    (h : Tree.Multi KC I f) (r : σ → KC) {a b : σ → KM}
    (e : ∀ i ∈ I, a i = r i • b i) :
    f a = (∏ i ∈ I, r i) • f b := by
  let g (J : Finset σ) (i) := if i ∈ J then a i else b i
  rw [h.congr (b := g I) (fun i hi => by simp [g,hi])]
  suffices ∀ J ⊆ I, f (g J) = (∏ i ∈ J, r i) • f b from this I (Finset.Subset.refl I)
  intro J hJ
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_smul]
    exact h.congr (fun i _ => by simp [g])
  | @insert i J hi ih =>
    obtain ⟨hiI,hJ⟩ := Finset.insert_subset_iff.mp hJ
    rw [h.lin (a := g J) (b := g J) hiI (s := r i) (t := 0), zero_smul, add_zero, ih hJ,
      Finset.prod_insert hi, mul_smul]
    · simp [g, hi, e i hiI]
    · exact fun j _ h => by simp [g,h]

/-! ### What the packet pays -/

def basis (t : Test σ) : Line σ where
  hz := 0
  tune := 0
  theta := 0
  k := 0
  Y := 0
  input i _ := Pi.single (t.word i) 1

theorem basis_price (t : Test σ) (z i) :
    Price (-10*t.c.p) (t.basis.input i z) := by
  rw [basis]
  intro j
  simp only [Pi.single_apply]
  split
  · exact Price.one.mono (by price [t.tariff.p_pos])
  · exact Price.zero

theorem seed_scales (h : t.Tx) {x : t.X} (hx : x.z ∈ t.U) (i) :
    x.l.seed t.c t.b x.z i = t.stake i x • t.basis.seed t.c t.b x.z i := by
  have e : x.l.input i x.z = t.stake i x • t.basis.input i x.z := by
    rw [tx_input h hx]
    funext j
    simp [basis,Pi.single_apply]
  unfold Line.seed Solo.Scene.render
  rw [e, (SW.lin_writeTT _).map_smul, smul_comm]

theorem build_factor [Tree.Theory] [BuilderTheory] (h : t.Tx) (I a b) :
    Factor I 1 (fun x : t.X => x.l.build t.c t.b x.z I a b) := by
  intro z hz
  have p := ((t.band.built t.basis).price (t.sub (t.crop hz)) (t.basis_price z) I).1
  refine ⟨_, (p.entry a b).mono (by price [t.tariff.p_pos]), ?_⟩
  rintro x rfl
  unfold Line.build
  beta_reduce
  rw [multi_smul ((Tree.treeFacts _ _ _).multi_build _ _) _ (fun i _ => seed_scales h hz i),
    token, Finset.prod_apply]
  rfl

def basisCall (t : Test σ) (i : σ) (z : K4) : SW.Lane KC :=
  t.c.omega (t.b.v i) (-t.b.refHz i) z
    (t.c.ν z • t.basis.builtCurrent t.c t.b z (rest i))

theorem call_eq [Tree.Theory] (h : t.Tx) {x : t.X} (hx : x.z ∈ t.U) (i) :
    t.stake i x • x.l.call t.c t.b i x.z =
      (pay t.word x.l x.z) • t.basisCall i x.z := by
  have e : x.l.builtCurrent t.c t.b x.z (rest i) =
      t.token (rest i) x • t.basis.builtCurrent t.c t.b x.z (rest i) := by
    rw [token, Finset.prod_apply]
    exact multi_smul ((Tree.treeFacts _ _ _).multi_current _ _) _ (fun j _ => seed_scales h hx j)
  have k : t.token Finset.univ = t.stake i * t.token (rest i) := by
    rw [rest_eq, ← token_singleton, ← token_union disjoint_compl_right]
    simp
  rw [pay_token h hx, k, Pi.mul_apply, Pi.mul_apply]
  funext j
  rw [Line.call, ← Line.builtCurrent, e]
  simp only [basisCall, Solo.Scene.omega, EE.pair_smul,
    Pi.smul_apply, smul_eq_mul, rotor]
  ac_rfl

theorem pair_price {f g : KM} (h : Price p f) (k : Price q g) :
    Price (p+q) (EE.pair f g) :=
  Price.sum (fun i _ => Price.sum (fun j _ => (h.entry i j).mul (k.entry i j)))

theorem basisCall_price [BuilderTheory] [FineTheory]
    (i) {z} (hz : z ∈ t.U) (j) :
    Price (-(10^11*t.c.p)) (t.basisCall i z j) := by
  have a := t.scene
  have hzD := t.sub (t.crop hz)
  have f := ((a.fine.pols (t.band.v i)).price hzD).apply j
  have y := ((t.band.built t.basis).price hzD (t.basis_price z) (rest i)).2
  have k : Price (-4*t.c.g) (-KC.I / (4 * t.c.amp z * -t.b.refHz i * t.c.ν z)) := by
    zprice [a.amp_inv.price hzD,(t.band.refHz_low i).inv,a.fine.ν_inv.price hzD]
  exact (k.mul (pair_price f ((a.fine.ν.price hzD).smul y))).mono
    (by price [t.tariff.g_lt_p,t.tariff.p_pos])

variable [Tree.Theory] [Solo.Theory] [BuilderTheory]

variable [IntegrationTheory]

theorem build_tag (t : Test σ) (I : Finset σ) (a b)
    (u : I ≠ Finset.univ) (v : I.card ≠ 23) :
    Tag I 1 (fun x : t.X => x.l.y t.c I x.z a b)
      (fun x => x.l.build t.c t.b x.z I a b) :=
  build_tag_of I a b u v (fun h => build_factor h I a b)

variable [FineTheory]

omit [IntegrationTheory] in
theorem return_call (h : t.Tx) (i j) {z} (hz : z ∈ t.U) :
    t.Return i (t.ε - 10^11*t.c.p) (fun l => l.call t.c t.b i z j) := by
  refine ⟨fun b =>
    (((Solo.Theory.lane (t.good b)).call i).comp (LiftsOn.id.pair (.const z))
      (fun _ hr => ⟨mask_mem hr,t.sub (t.crop hz)⟩)).apply j, ?_⟩
  let a := t.basisCall i z j
  have e := diff_eq_avg (f := a • (t.rotor * t.token Finset.univ)) h (t.crop hz)
    (fun l => t.mark i l * l.call t.c t.b i z j) (by
      intro x hx
      have hu := hx.symm ▸ hz
      unfold a
      rw [Pi.smul_apply, ← pay_token h hu, ← hx, smul_eq_mul, mul_comm]
      exact congrFun (call_eq h hu i).symm j)
  change _ = t.recv i (fun l => l.call t.c t.b i z j) at e
  rw [← e, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm a]
  exact (pay_price h hz).mul (basisCall_price i hz j)

variable [GenericTheory]

theorem return_echo (h : t.Tx) (i a b) {z} (hz : z ∈ t.U) :
    t.Return i (t.ε - t.C 1) (fun l => l.echo t.c t.b i z a b) := by
  have k (j) := return_take h (fun l z => l.call t.c t.b i z j)
    (fun w => ((Solo.Theory.lane (t.good w)).call i).apply j)
    (fun _ => return_call h i j) hz
  have q (j) : t.Return i (t.ε - 10^11*t.c.p - 2*t.c.g)
      (fun l => (-t.c.take (l.call t.c t.b i) z) j) := by
    simp only [Slab.take, Pi.neg_apply, Pi.add_apply, integralZ_apply, Pi.smul_apply]
    exact (k j).neg
  have hzD := t.sub (t.crop hz)
  have f (j) := (q j).times ((((t.scene.fine.pols (t.band.v i)).price hzD).apply j).entry a b)
  simp only [Line.echo, Solo.Scene.render, SW.writeTT, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, mul_comm (t.c.amp z)]
  exact (((f 0).add (f 1)).times (t.scene.amp.price hzD)).mono
    (by price [t.tariff.g_lt_p,t.tariff.p_pos])

theorem echo_tag [ArcTheory] (h : t.Tx) (i a b) :
    Tag (rest i) 1 (fun x : t.X => x.l.y t.c (rest i) x.z a b)
      (fun x => t.predicted i x a b) :=
  echo_tag_of h i a b (fun _ => return_echo h i a b)

end Test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress
