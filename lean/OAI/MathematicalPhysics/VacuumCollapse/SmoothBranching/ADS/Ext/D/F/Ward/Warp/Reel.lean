module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp.Temperature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveDusk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Charges of stationary harmonics

On a variation of type `r`, each allowed angular harmonic has a
charge: the score of its (unique) label. Compatible rotations preserve
charges at every transaction; the other rotations do so on their
assigned side. Charges therefore add on actual local products.
In the axial-only sector, compatible charges are proportional to the
axial frequency, enabling extension through the incoming end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

namespace Rate

def Here (r : Rate f) (x : K) : Prop := ∀ h, r.part = some h → f.road.InHalf h x

theorem here_full {r : Rate f} (hc : r.part = none) (x : K) : r.Here x :=
  fun _ e => by simp [hc] at e

variable (r : Rate f) (s : K)

/-- Charge assigned to a label. -/
abbrev fee := (r.score s).read

theorem endpoint_eq : r.endpoint = f.endpoint (r.part.getD .wire) := by
  funext i; cases i <;> rfl

namespace Valid
variable {r} (h : r.Valid)
include h

theorem uniform_shift : UniformZ 0 r.shift := by
  cases h with
  | compat _ p _ => exact p.uniform_shift
  | dual _ _ p _ => exact p.uniform_shift

theorem price_shift : Price 0 (r.shift s) := by
  cases h with
  | compat _ p _ => exact p.price_shift _
  | dual _ _ p _ => exact p.price_shift _

theorem uniform_rel (j) : UniformZ 0 (fun t => r.rel t j) := by
  cases h with
  | compat _ p _ => exact p.uniform_rel _
  | dual _ _ p _ => exact p.uniform_rel _

theorem price_rel (j) : Price (-2 * f.c.circuitFee) (r.rel s j) := by
  cases h with
  | compat _ p _ => exact p.price_rel _ _
  | dual _ _ p _ => exact p.price_rel _ _

theorem lift_rel : Lifts (Function.uncurry r.rel) := by
  cases h with
  | compat _ p _ => exact p.lift_rel
  | dual _ _ p _ => exact p.lift_rel

theorem exterior (full : r.part = none) (i : f.outside.Voice) :
    (r.score s).e (.inl i) = r.shift s * (f.outside.front i).freq := by
  cases h with
  | compat _ _ c => exact c.exterior s i
  | dual => cases full

variable [GenericTheory]

theorem port (i : f.Target) (hi : r.part = none ∨ r.part = some (f.half i)) :
    (r.score s).e (f.carrier i) = (f.crew (f.port i)).dot (r.rel s) := by
  change (f.crew (f.port (r.endpoint (f.carrier i)))).dot _ = _
  rw [r.endpoint_eq]
  rcases hi with hc|hc
  · cases h with
    | dual => cases hc
    | compat g _ d =>
      rcases i with i|⟨⟨i, b⟩, _|_⟩
      · rfl
      · rfl
      · exact sub_eq_zero.mp ((f.jump_dot _ i).symm.trans ((TabOp.dot_comm ..).trans (d.jump s i)))
  rw [hc, Option.getD_some, Kiosk.endpoint_carrier]
theorem conserve (τ : f.Txn)
    (ht : r.part = none ∨ ∀ i, τ = .inr i → r.part = some (f.half (f.target i.1))) :
    r.fee s (f.pay.change τ) = 0 := by
  rw [fee, Press.read_cost, show (r.score s).d = 0 from rfl]
  simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
  cases τ with
  | inl => rw [Press.bill_inl]
  | inr i =>
    rw [Press.bill_inr, Press.carrierAt, h.port s _ (ht.imp_right (· _ rfl))]
    rw [sub_eq_zero.mpr (by rfl), smul_zero]

theorem balanced (full : r.part = none) : (r.score s).Balanced f.pay := fun _ =>
  h.conserve s _ (.inl full)

variable (w : f.Won) (v : f.c.Valid)
include w v

/-- Conservation on active products. On a half-rotation, the breadth of
the overlap between sides does not matter: any transaction usable on
this side is stationed on this side. -/
theorem fee_product {x y t : K} {m n} {a b} (hx : r.Here x)
    (ha : f.road.LiveAt m a t x y)
    (hb : f.road.LiveAt n b t x y)
    (hn : m+n ≤ f.c.wall) :
    r.fee s (f.pay.see (a+b)) = r.fee s a + r.fee s b := by
  apply ha.read_add hb
  intro τ meet
  apply h.conserve
  cases ep : r.part with
  | none => exact .inl rfl
  | some p =>
    have braid := w.braided t x y
    have cross : f.Cross τ (x, y) :=
      fun j => braid.mono le_rfl hn ((braid.clears hn meet).tube j)
    have halo := v.room.beam_halo (w.exchange cross).radial
    have side : f.side (f.stop τ) = p := (w.good.halo_half v.room halo).mp (hx p ep)
    exact .inr (by rintro i rfl; rw [← side, ← w.good.port_side]; rfl)

omit h [GenericTheory] in
theorem fee_quiet {x y t : K} {n} {a}
    (hx : f.road.Quiet x) (ha : f.road.LiveAt n a t x y)
    (hd : f.road.Dorm a x) : r.fee s a = 0 := by
  have hg : a.G = 0 := by
    ext j
    exact by_contra fun hn => Gateway.halo_not_quiet w.good v.room (ha.halo hn) hx
  rw [fee, Score.read, hg, hd.out hx, show (r.score s).d = 0 from rfl]
  simp

end Valid

open Classical in
/-- Charge of a frequency. The fallback value is the charge of its axial part
(used for unlabelled frequencies in the incoming region). -/
def charge (m : K × K) : K :=
  if h : ∃ a, f.road.Tickets a ∧ f.road.pairFreq a = m then r.fee s h.choose
  else r.shift s * m.1

theorem charge_pair (w : f.Won) {a} (ha : f.road.Tickets a) :
    r.charge s (f.road.pairFreq a) = r.fee s a := by
  unfold charge
  split
  · rename_i h
    rw [w.keyed.inj h.choose_spec.1 ha h.choose_spec.2]
  · rename_i h; exact False.elim (h ⟨_, ha, rfl⟩)

theorem charge_zero (w : f.Won) : r.charge s 0 = 0 := by
  rw [← w.keyed.pair_zero, charge_pair r s w (.zero _)]
  simp [fee]

private def diff {r : Register} (s t : Score r K) (x : K) : Score r K where
  d i := s.d i - x * t.d i
  e i := s.e i - x * t.e i
  g i := s.g i - x * t.g i

omit [Request] [Design] [Forecast] in
private theorem read_diff {r : Register} (s t : Score r K) (x : K) (a : r.Label) :
    (diff s t x).read a = s.read a - x*t.read a := by
  induction a using Register.Label.induct with
  | zero => simp
  | add _ _ e e' => rw [Score.read_add, e, e', Score.read_add, Score.read_add]; ring
  | _ => simp [diff, zsmul_eq_mul]; ring

variable {r}

theorem Valid.fee_axial [GenericTheory] (h : r.Valid) (w : f.Won) (full : r.part = none)
    {a} (ha : f.road.Tickets a) (he : f.road.hash a = 0) :
    r.fee s a = r.shift s * f.road.freq a := by
  have eq : f.pay.stamp a = f.pay.stamp 0 := w.keyed.key.stamp_eq ha.cost
    (by simp) (he.trans (w.keyed.key.hash_zero _).symm)
  let d := diff (r.score s) f.road.freqS (r.shift s)
  have bal : d.Balanced f.pay := by
    intro τ
    rw [read_diff, h.balanced s full τ, w.keyed.balance τ, mul_zero, sub_self]
  have z : ∀ i, ¬ f.pay.internal i → d.e i = 0 := by
    rintro (i|i) hi
    · exact sub_eq_zero.mpr (h.exterior s full i)
    · exact (hi trivial).elim
  have k := (bal.stamp z a).symm
  rw [eq, Payee.stamp_zero, Score.read_zero, read_diff] at k
  exact sub_eq_zero.mp k

theorem Valid.charge_axial [GenericTheory] (h : r.Valid) (w : f.Won) (full : r.part = none)
    {m} (he : m.2 = 0) :
    r.charge s m = r.shift s * m.1 := by
  by_cases ht : ∃ a, f.road.Tickets a ∧ f.road.pairFreq a = m
  · obtain ⟨a, ha, rfl⟩ := ht
    exact (charge_pair r s w ha).trans (h.fee_axial s w full ha he)
  rw [charge, dite_eq_right ht]

theorem lift_pairFreq (w : f.Won) : Lifts f.road.pairFreq := by
  have s : f.road.freqS.Portable := ⟨
    (LiftsOn.const 0).congr (fun i _ => (w.rays i).freq.symm),
    w.orchestra.freq,
    w.nails.freq⟩
  exact s.read.pair (w.keyed.key.hash_lifts w.pay)

theorem Valid.lift_fee (h : r.Valid) (w : f.Won) :
    Lifts (Function.uncurry r.fee) := by
  apply LiftsOn.id.snd.label_read (s := fun z => r.score z.1)
  · exact LiftsOn.const 0
  · have l : Lifts r.endpoint := by rw [endpoint_eq]; exact f.lift_endpoint _
    apply ((LiftsOn.id.snd.post l).post (w.good.lift_port.post f.lift_crew)).word_dot
    exact (LiftsOn.id.fst.fst.fst.pair LiftsOn.id.snd).post h.lift_rel
  · exact (LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post h.lift_rel

omit [Request] [Design] [Forecast] in
private theorem hol_dot {A : Type} (w : J.Word A) {g : K → A → K} {U}
    (h : ∀ i, Hol (fun t => g t i) U) :
    Hol (fun t => w.dot (g t)) U := by
  simp only [J.Word.dot, Finsupp.sum, zsmul_eq_mul]
  exact Hol.sum fun i _ => (Hol.const _).mul (h i)

omit [Request] [Design] [Forecast] in
private theorem price_dot {A : Type} (w : J.Word A) {g : A → K} {p}
    (h : ∀ i, Price p (g i)) : Price p (w.dot g) := by
  simp only [J.Word.dot, Finsupp.sum, zsmul_eq_mul]
  exact Price.sum fun i _ => by simpa only [zero_add] using (Price.intCast (w i)).mul (h i)

namespace Valid

variable (h : r.Valid)
include h

theorem uniform_fee (w : f.Won) (a) : UniformZ 0 (fun t => r.fee t a) := by
  refine ⟨(LiftsOn.id.pair (LiftsOn.const a)).post (h.lift_fee w), fun t => ?_⟩
  exact ((hol_dot _ (fun _ => .const 0)).add
    (hol_dot _ (fun _ => hol_dot _ (fun i => (h.uniform_rel i).hol t)))).add
    (hol_dot _ (fun i => (h.uniform_rel i).hol t))

theorem price_fee (a) : Price (-2 * f.c.circuitFee) (r.fee s a) :=
  ((price_dot _ (fun _ => .zero)).add
    (price_dot _ (fun _ => price_dot _ (h.price_rel s)))).add
    (price_dot _ (h.price_rel s))

end Valid

variable (r)

def twirl (φ : K) (a : f.register.Label) : KC := KC.phase (φ.sin * r.fee s a)

/-- Axial lift to pair coordinates. -/
def step (φ : K) : K × K := (φ.sin * r.shift s / (2*K.pi), 0)

@[simp] theorem twirl_zero (a) : r.twirl s 0 a = 1 := by simp [twirl]

@[simp] theorem step_zero : r.step s 0 = 0 := by ext <;> simp [step]

theorem has_twirl [ArcTheory] [ElemTheory] (a) :
    HasDifZ (fun φ => r.twirl s φ a) 0 1 (KC.I * ((r.fee s a : K) : KC)) := by
  have h : HasDifZ (fun φ => K.sin φ * r.fee s a) 0 1 (r.fee s a) := by
    simpa using (hasDifZ_sin 0 1).mul (.const (r.fee s a))
  simpa [(hasDifZ_phase _ _).difZ] using!
    h.comp ((hol_phase _).at_disc mem_disc_self)

variable {r}

theorem Valid.wave_step [GenericTheory] (h : r.Valid) (w : f.Won) (full : r.part = none)
    (φ) {m} (he : m.2 = 0) :
    waveZ m (r.step s φ) = KC.phase (K.sin φ * r.charge s m) := by
  rw [waveZ, pairZ_prod, pairZ_k, pairZ_k, h.charge_axial s w full he]
  change KC.phase (2*K.pi*(m.1*(K.sin φ * r.shift s / (2*K.pi)) + m.2 * 0)) = _
  congr 1
  field_simp [K.pi_pos.ne']
  ring

end Rate

open Spool

theorem chamber (w : f.Won) (p : Place) : f.road.Chamber p :=
  ⟨w.keyed, w.braided .., Road.finite_live w.bound (w.braided ..) (w.sparse _ _ _ le_rfl)⟩

/-!
## Scored variations

On any orbit of axial and stamp translations, we ask for periodicity
and the charge rule. This linear condition is what we send through
nonlocal moves; the modes on an orbit needn't have labels. We record
the local multiplicative properties on two kinds of orbit:

1. finite label expansions in a live chamber,
2. stamp-independent fields where the variation is an axial translation.

For 1 we also record the infinitesimal rule.
-/

variable
  {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]

structure Scored (r : Rate f) (s : K) (x : K → Pair → V) : Prop where
  lifts (φ) : Lifts (x φ)
  period (φ) : PeriodicZ (x φ)
  mode (φ) {m} : CartInt m → fourierCoeffZ (x φ) m =
    KC.phase (K.sin φ * r.charge s m) • fourierCoeffZ (x 0) m

namespace Scored

variable {r : Rate f} {s : K} {x y : K → Pair → V}

omit [IsScalarTower K KC V] in
theorem add (hx : Scored r s x) (hy : Scored r s y) :
    Scored r s (fun φ t => x φ t + y φ t) where
  lifts φ := (hx.lifts φ).add (hy.lifts φ)
  period φ i a h := by beta_reduce; rw [hx.period _ _ a h, hy.period _ _ a h]
  mode φ _ h := by rw [fourierCoeffZ_add, fourierCoeffZ_add, hx.mode φ h, hy.mode φ h, smul_add]

theorem linear
    {W SW : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
    [Reps W SW] [AddCommGroup SW] [Module ℝ SW] [RepsCart W SW]
    [Module KC W] [IsScalarTower K KC W]
    (hx : Scored r s x) (L : V →ₗ[KC] W) : Scored r s (fun φ t => L (x φ t)) where
  lifts φ := (hx.lifts φ).linear (L.restrictScalars K)
  period φ i a h := congrArg L (hx.period φ i a h)
  mode φ _ h := by rw [← map_fourierCoeffZ, ← map_fourierCoeffZ, hx.mode φ h, map_smul]

variable [FourierTheory] (w : f.Won)
include w

omit [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] in
theorem const (b : V) : Scored r s (fun _ _ => b) where
  lifts _ := .const _
  period _ _ _ _ := rfl
  mode _ _ h := by
    rw [fourierCoeffZ_const b h]
    split
    · subst_vars; simp [r.charge_zero s w]
    · rw [smul_zero]

theorem sum {ι : Type} {A : Finset ι} {z : ι → K → Pair → V}
    (hz : ∀ i ∈ A, Scored r s (z i)) : Scored r s (fun φ t => ∑ i ∈ A, z i φ t) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const w 0
  | insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hz _ (Finset.mem_insert_self ..)).add (ih (fun _ h => hz _ (Finset.mem_insert_of_mem h)))

section Live

variable {m n : ℕ} {p : Place}

section
omit [FourierTheory] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V]

omit w in
theorem hums (hx : Scored r s x) (h : f.road.Hums m p (x 0)) (φ) :
    f.road.Hums m p (x φ) where
  lifts := hx.lifts φ
  period := hx.period φ
  spectrum _ hi hn := h.spectrum hi (fun eq => hn (by rw [hx.mode φ hi, eq, smul_zero]))

theorem chime (hx : Scored r s x) (φ) {a} (ht : f.road.Tickets a) :
    f.road.chime (x φ) a = r.twirl s φ a • f.road.chime (x 0) a := by
  rw [Road.chime, hx.mode φ (w.keyed.pair_int _), r.charge_pair s w ht]; rfl

theorem of_chime (hm : m ≤ f.c.wall)
    (h : ∀ φ, f.road.Hums m p (x φ))
    (c : ∀ φ a, f.road.Tickets a →
       f.road.chime (x φ) a = r.twirl s φ a • f.road.chime (x 0) a) :
    Scored r s x where
  lifts φ := (h φ).lifts
  period φ := (h φ).period
  mode φ i hi := by
    by_cases has : ∃ a, f.road.Tickets a ∧ f.road.pairFreq a = i
    · obtain ⟨a, ha, rfl⟩ := has
      rw [r.charge_pair s w ha]
      exact c φ a ha
    have van (θ) : fourierCoeffZ (x θ) i = 0 := by
      by_contra ne
      obtain ⟨a, ha, e⟩ := (h θ).spectrum hi ne
      exact has ⟨_, ha.toAllowed.mono hm, e⟩
    rw [van, van, smul_zero]

end

theorem product [GenericTheory] (valid : r.Valid) (v : f.c.Valid)
    {x y : K → Pair → KC} (hx : Scored r s x) (hy : Scored r s y)
    (a : f.road.Hums m p (x 0)) (b : f.road.Hums n p (y 0))
    (here : r.Here p.2.1)
    (hw : m+n ≤ f.c.wall) :
    Scored r s (fun φ t => x φ t * y φ t) := by
  have ch := chamber w p
  let L := LinearMap.mul KC KC
  change Scored r s (fun φ t => L (x φ t) (y φ t))
  refine of_chime w hw (fun φ => (hx.hums a φ).product L (hy.hums b φ) ch hw) ?_
  intro φ ℓ ht
  rw [(hx.hums a φ).convolution L (hy.hums b φ) ch hw ht, a.convolution L b ch hw ht]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  split
  · rename_i eq
    have ti := ch.tickets hi
    have tj := ch.tickets hj
    rw [hx.chime w φ ti, hy.chime w φ tj]
    by_cases xi : f.road.chime (x 0) i = 0
    · simp [xi]
    by_cases yj : f.road.chime (y 0) j = 0
    · simp [yj]
    have add := valid.fee_product s w v here (a.plays ch.toKeyed (by change _ ≤ f.c.wall; omega) ti xi)
      (b.plays ch.toKeyed (by change _ ≤ f.c.wall; omega) tj yj) hw
    rw [eq] at add
    rw [map_smul L, LinearMap.smul_apply, map_smul]
    rw [← mul_smul, Rate.twirl, Rate.twirl, Rate.twirl, add, mul_add, KC.phase_add]
  · rw [smul_zero]

theorem quiet (hx : Scored r s x) (v : f.c.Valid) (hm : m ≤ f.c.wall)
    (a : f.road.Hums m p (x 0)) (hq : f.road.Quiet p.2.1)
    (dorm : ∀ ℓ, f.road.Tickets ℓ → f.road.chime (x 0) ℓ ≠ 0 → f.road.Dorm ℓ p.2.1)
    (φ) : x φ = x 0 := by
  have ch := chamber w p
  refine (hx.hums a φ).eq_of a ch hm hm (fun ℓ hℓ => ?_)
  have ht := ch.tickets hℓ
  rw [hx.chime w φ ht]
  by_cases z : f.road.chime (x 0) ℓ = 0
  · rw [z, smul_zero]
  simp [Rate.twirl, Rate.Valid.fee_quiet (r := r) s w v hq (ch.mem.mp hℓ) (dorm _ ht z)]

/-- Infinitesimal rotation on an orbit in a chamber. -/
theorem tangent [ArcTheory] [ElemTheory] (hx : Scored r s x)
    (a : f.road.Hums f.c.wall p (x 0)) {v : Pair → V}
    (dv : ∀ t, HasDifZ (fun φ => x φ t) 0 1 (v t)) :
    f.road.Hums f.c.wall p v ∧ ∀ ℓ, f.road.Tickets ℓ →
      f.road.chime v ℓ = (KC.I * ((r.fee s ℓ : K) : KC)) • f.road.chime (x 0) ℓ := by
  have ch := chamber w p
  let b (ℓ) := (KC.I * ((r.fee s ℓ : K) : KC)) • f.road.chime (x 0) ℓ
  have e : v = fun t => ∑ ℓ ∈ f.road.roll p, waveZ (f.road.pairFreq ℓ) t • b ℓ := by
    funext t
    rw [← (dv t).difZ,
      funext (fun φ => congrFun ((hx.hums a φ).expand ch le_rfl) t)]
    apply HasDifZ.difZ
    refine HasDifZ.sum fun ℓ hℓ => ?_
    conv => arg 1; ext φ; rw [hx.chime w φ (ch.tickets hℓ)]
    unfold b
    simp_rw [← mul_smul]
    exact (((r.has_twirl s ℓ) |>.linear
      ((LinearMap.mul K KC) (waveZ (f.road.pairFreq ℓ) t))).linear
      (((LinearMap.id : KC →ₗ[KC] KC).smulRight (f.road.chime (x 0) ℓ)).restrictScalars K))
  rw [e]
  refine ⟨Road.Hums.sum (fun ℓ hℓ => Road.Hums.single w.keyed (b ℓ)
    (fun _ => ch.mem.mp hℓ)), fun ℓ ht => ?_⟩
  classical
  rw [Road.chime_roll ch b ht]
  split
  · rfl
  · rename_i hn
    have z : f.road.chime (x 0) ℓ = 0 := by
      by_contra hz
      exact hn (ch.mem.mpr (a.plays w.keyed le_rfl ht hz))
    rw [z, smul_zero]

end Live

omit w

section Axis

def AxisOnly (y : Pair → V) : Prop := ∀ t u : Pair, t.1 = u.1 → y t = y u

omit [Request] [Design] [Forecast] in
theorem AxisOnly.frequency {y : Pair → V} (a : AxisOnly y) (l : Lifts y)
    (p : PeriodicZ y) {m} (hi : CartInt m) (hn : fourierCoeffZ y m ≠ 0) : m.2 = 0 := by
  by_contra ne
  let u : Pair := (0, 1/(2*m.2))
  have wt : waveZ m u = -1 := by
    rw [waveZ, pairZ_prod, pairZ_k, pairZ_k, KC.wave, ← KC.phase_pi]
    congr 1
    dsimp [u]
    field_simp
    ring
  have h := fourierCoeffZ_translate l p u hi
  rw [funext (fun t => a (t+u) t (by simp [u])), wt, neg_one_smul] at h
  have e : (2 : KC) • fourierCoeffZ y m = 0 := by
    rwa [two_smul, add_eq_zero_iff_eq_neg]
  exact smul_ne_zero (by norm_num : (2:KC) ≠ 0) hn e

include w
variable [GenericTheory] (valid : r.Valid) (full : r.part = none)
include valid full

theorem of_axis (a : AxisOnly (x 0)) (l : Lifts (x 0)) (p : PeriodicZ (x 0))
    (shift : ∀ φ t, x φ t = x 0 (t+r.step s φ)) : Scored r s x where
  lifts φ := by
    rw [funext (shift φ)]
    exact (LiftsOn.id.add (.const _)).post l
  period φ t i hi := by rw [shift φ, shift φ t, add_right_comm, p _ _ hi]
  mode φ m hi := by
    rw [funext (shift φ), fourierCoeffZ_translate l p _ hi]
    by_cases z : fourierCoeffZ (x 0) m = 0
    · rw [z, smul_zero, smul_zero]
    rw [valid.wave_step s w full φ (a.frequency l p hi z)]

theorem shift (h : Scored r s x) (a : AxisOnly (x 0)) (φ t) :
    x φ t = x 0 (t+r.step s φ) := by
  have l := h.lifts 0
  have p := h.period 0
  refine congrFun (fourierCoeffZ_inj (g := fun t => x 0 (t+r.step s φ))
    (h.lifts φ) (h.period φ) ((LiftsOn.id.add (.const _)).post l) ?_ ?_) t
  · intro u i hi; beta_reduce; rw [add_right_comm]; exact p _ _ hi
  intro m hi
  rw [fourierCoeffZ_translate l p _ hi, h.mode φ hi]
  by_cases z : fourierCoeffZ (x 0) m = 0
  · rw [z, smul_zero, smul_zero]
  rw [valid.wave_step s w full φ (a.frequency l p hi z)]

theorem product_axis {x y : K → Pair → KC} (hx : Scored r s x) (hy : Scored r s y)
    (a : AxisOnly (x 0)) (b : AxisOnly (y 0)) :
    Scored r s (fun φ t => x φ t * y φ t) :=
  of_axis w valid full (fun t u e => congrArg₂ _ (a t u e) (b t u e))
    ((hx.lifts 0).mul (hy.lifts 0))
    (fun t i hi => congrArg₂ _ (hx.period 0 t i hi) (hy.period 0 t i hi))
    (fun φ t => congrArg₂ _ (hx.shift w valid full a φ t) (hy.shift w valid full b φ t))

end Axis
end Scored

/-!
## Replaying finitely many modes

The cast in a chamber is finite but it depends on the place. Our replay
formula uses instead the fixed (internally finite) table of all labels at
the wall. Thus it makes sense even outside the spectral region and we can
apply liftability and holomorphy globally.
-/

namespace Rate
open scoped ZoomCalc.Tablet
abbrev Cast (f : Gateway) := Subtype f.road.Tickets

theorem table (w : f.Won) : Tabular (Cast f) := w.pay.tabular _

variable (r : Rate f) (s φ : K)

def entry (x : Pair → KM) (a) := r.twirl s φ a • f.road.chime x a

open Classical in
def replay (x : Pair → KM) : KM :=
  if _t : Tabular (Cast f) then
    ∫ᶻ a, r.entry s φ x a.val ∂tabZ (Cast f)
  else 0

theorem replay_eq [h : Tabular (Cast f)] (x) :
    r.replay s φ x = ∫ᶻ a, r.entry s φ x a.val ∂tabZ (Cast f) := by
  rw [replay, dite_eq_left h]

variable [GenericTheory]

section
variable [IntegrationTheory] {r} (h : r.Valid) (w : f.Won)
include h w
variable {A R : Type} [Reps A R] {x : A → Pair → KM}

theorem Valid.lift_entry (lx : Lifts (Function.uncurry x))
    {s φ} (ls : Lifts s) (lp : Lifts φ) {a} (la : Lifts a) :
    Lifts (fun i => r.entry (s i) (φ i) (x i) (a i)) := by
  have lf := la.post (lift_pairFreq w)
  apply ((lp.sin.mul ((ls.pair la).post (h.lift_fee w))).phase).smul
  simp only [Road.chime, fourierCoeffZ_apply]
  apply LiftsOn.integralZ_finite
  exact (((LiftsOn.const _).mul
      ((LiftsOn.id.fst.post lf).neg.pairZ LiftsOn.id.snd)).phase).smul
    (lx.mono (Set.subset_univ _))

theorem Valid.lift_replay (lx : Lifts (Function.uncurry x))
    {s φ} (ls : Lifts s) (lp : Lifts φ) :
    Lifts (fun i => r.replay (s i) (φ i) (x i)) := by
  have := table w
  simp only [replay_eq]
  apply LiftsOn.tabInt
  exact h.lift_entry w ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post lx)
    (LiftsOn.id.fst.post ls) (LiftsOn.id.fst.post lp) LiftsOn.id.snd.val

theorem Valid.arc_replay
    {x : K → Pair → KM} (ax : ∀ t, Arc (fun i => x i t))
    (lx : ∀ i ∈ delta, Lifts (x i))
    {s φ : K → K} (atw : ∀ a, Arc (fun i => r.twirl (s i) (φ i) a)) :
    Arc (fun i => r.replay (s i) (φ i) (x i)) := by
  have := table w
  simp only [replay_eq]
  apply arc_integralZ_finite
  · intro a _
    refine (atw _).smul' ?_
    simp only [Road.chime, fourierCoeffZ_apply]
    apply arc_integralZ_finite
    · exact fun t _ => (Arc.const _).smul' (ax t)
    · intro i hi
      exact (((LiftsOn.const _).mul ((LiftsOn.const _).pairZ LiftsOn.id)).phase).smul
        ((lx i hi).mono (Set.subset_univ _))
  · intro i hi
    exact (h.lift_entry w (LiftsOn.id.snd.post (lx i hi))
      (.const _) (.const _) LiftsOn.id.val).mono (Set.subset_univ _)

end

variable (w : f.Won)
include w

variable {p : Place} {x : Pair → KM}

theorem replay_roll (hx : f.road.Hums f.c.wall p x) :
    r.replay s φ x = ∑ a ∈ f.road.roll p, r.entry s φ x a := by
  classical
  have := table w
  have ch := chamber w p
  rw [replay_eq, ← Finset.sum_subtype_of_mem _ (fun a ha => ch.tickets ha)]
  apply tabInt_finset
  intro a ha
  have : f.road.chime x a.val = 0 := by
    by_contra hz
    exact ha (Finset.mem_subtype.mpr (ch.mem.mpr (hx.plays w.keyed le_rfl a.property hz)))
  rw [entry, this, smul_zero]

theorem symm_replay (hx : f.road.Hums f.c.wall p x)
    (hs : ∀ t, (x t).IsSymm) : (r.replay s φ x).IsSymm := by
  rw [r.replay_roll s φ w hx]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change Matrix.entryLinearMap KC KC j i (r.entry s φ x a) = Matrix.entryLinearMap KC KC i j (r.entry s φ x a)
  rw [entry, map_smul, map_smul, ← Road.chime_linear, ← Road.chime_linear]
  simp only [Matrix.entryLinearMap_apply]
  rw [funext (fun t => (hs t).apply i j)]

variable [FourierTheory]

theorem price_replay (hx : f.road.Hums f.c.wall p x)
    {q} (hp : ∀ t, Price q (x t)) : Price q (r.replay s φ x) := by
  rw [r.replay_roll s φ w hx]
  refine Price.sum fun a ha => ?_
  have wt : Price 0 (r.twirl s φ a) := Price.phase _
  simpa only [entry, zero_add] using wt.smul ((hx.price_iff (chamber w p) le_rfl q).mp hp a ha)

theorem replay_zero (hx : f.road.Hums f.c.wall p x) : r.replay s 0 x = x 0 := by
  rw [r.replay_roll s 0 w hx, hx.expand_zero (chamber w p) le_rfl]
  simp only [entry, twirl_zero, one_smul]

/-- The variation obtained by replay at each point of an orbit. -/
theorem scored_replay (hx : f.road.Hums f.c.wall p x) :
    Scored r s (fun φ t => r.replay s φ (fun u => x (u+t))) := by
  have ch := chamber w p
  have e (φ t) : r.replay s φ (fun u => x (u+t)) =
      ∑ a ∈ f.road.roll p, waveZ (f.road.pairFreq a) t • r.entry s φ x a := by
    rw [r.replay_roll s φ w (hx.translate t)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [entry, entry, hx.chime_translate w.keyed]
    exact smul_comm ..
  classical
  simp only [e]
  refine Scored.of_chime w le_rfl
    (fun φ => Road.Hums.sum fun a ha => .single w.keyed _ (fun _ => ch.mem.mp ha))
    (fun φ a ht => ?_)
  rw [Road.chime_roll ch _ ht, Road.chime_roll ch _ ht]
  split
  · simp only [entry, twirl_zero, one_smul]
  · rw [smul_zero]

theorem replay_axis (hx : f.road.Hums f.c.wall p x)
    (valid : r.Valid) (full : r.part = none) (a : Scored.AxisOnly x) :
    r.replay s φ x = x (r.step s φ) := by
  let y (φ t) := r.replay s φ (fun u => x (u+t))
  have sc : Scored r s y := r.scored_replay s w hx
  have e : y 0 = x := funext fun t => (r.replay_zero s w (hx.translate t)).trans
    (congrArg x (zero_add _))
  have k := sc.shift w valid full (by rw [e]; exact a) φ 0
  rw [e, zero_add] at k
  simpa only [y, add_zero] using k

end Rate

namespace Rate

/-- Axial displacement in sky units. The sine in this and `twirl`
allows uniform analytic widths on whole families. -/
def slide (r : Rate f) (u : K × K) : K := u.2.sin * r.shift u.1

theorem step_eq (r : Rate f) (s φ) :
    2*K.pi*(r.step s φ).1 = r.slide (s, φ) := by
  change 2*K.pi*(r.slide (s, φ)/(2*K.pi)) = _
  field_simp [K.pi_pos.ne']

namespace Valid
variable {r : Rate f} (h : r.Valid)
include h
variable [ElemTheory]

theorem slide_uniform : UniformZ 0 r.slide where
  lifts := LiftsOn.id.snd.sin.mul (LiftsOn.id.fst.post h.uniform_shift.lifts)
  hol u :=
    ((hol_sin u.2).comp (Hol.id (U := disc 0 u)).snd (fun _ h => (high_prod_iff.mp h).2)).mul
      ((h.uniform_shift.hol u.1).comp Hol.id.fst (fun _ h => (high_prod_iff.mp h).1))

variable [ArcTheory]

theorem slide_maps {q} (pos : 0 ≤ q) (u) :
    Set.MapsTo r.slide (disc q u) (disc q (r.slide u)) := by
  intro y hy
  have p (z) : Price 0 (r.slide z) := by
    simpa only [slide, zero_add] using (Price.sin z.2).mul (h.price_shift z.1)
  show High q _
  simpa only [zero_add, sub_zero] using
    (h.slide_uniform.hol u).high_sub_disc (fun z _ => p z) (High.mono hy pos) mem_disc_self hy

theorem hol_twirl (w : f.Won) {q} (pos : 0 ≤ q) (le : 2*f.c.circuitFee ≤ q)
    (a u) : Hol (fun z : K × K => r.twirl z.1 z.2 a) (disc q u) := by
  let k (z : K × K) := z.2.sin * r.fee z.1 a
  have a0 : Hol k (disc 0 u) := by
    apply Hol.mul
    · exact (hol_sin u.2).comp Hol.id.snd (fun _ h => (high_prod_iff.mp h).2)
    · exact ((h.uniform_fee w a).hol u.1).comp Hol.id.fst (fun _ h => (high_prod_iff.mp h).1)
  have p0 (z) : Price (-2*f.c.circuitFee) (k z) := by
    simpa only [zero_add] using (Price.sin z.2).mul (h.price_fee z.1 a)
  refine (hol_phase (k u)).comp (a0.mono (fun _ hy => High.mono hy pos)) ?_
  exact fun _ hy => (a0.high_sub_disc (fun z _ => p0 z) (High.mono hy pos) mem_disc_self hy).mono
    (by linarith)

end Valid
end Rate
end

/-!
# Spectral variation on the tape

Take the `Scored` test of the variation on every orbit of passive axial
and stamp rotations. These are meant as *spectral* tests; no expansion in
labels is demanded in order to formulate or transmit the test. This matters as
the compatible rotations visit the incoming region outside the wave box.

For products, we use the spectral information on the underlying tape:

* in the box, chamber and label descriptions, conservation at meetings;
* outside the box, the underlying tape has no stamp dependence, and
  charged variation acts like axial translation.

Also, through the quiet collar of the box, our test provides `Frost`.
-/

open ZoomCalc

open Hull Spool

variable [Request] [Design] [Forecast] [Zoom] (f : Gateway)

/-- A subregion of the window visiting the earlier chart data. -/
def Incoming (x : K4) :=
  x ∈ f.c.window ∧ 1.15 * f.c.emit.width ≤ x 2

def orbit (k : Key) (t : Pair) : Key :=
  Wave.pack (Wave.ctrl k) (Wave.headKey k + f.key.period*t.2)
    (Pict.sky k + Pi.single 1 (2*K.pi*t.1))

theorem orbit_zero (k) : orbit f k 0 = k := by simp [orbit, Wave.unpack]

@[simp] theorem ctrl_orbit (k t) : Wave.ctrl (orbit f k t) = Wave.ctrl k := rfl

theorem orbit_eq (k t) :
    orbit f k t = k + Pi.single (.inl 1) (2*K.pi*t.1)
      + Pi.single (.inr 0) (f.key.period*t.2) := by
  funext i
  rcases i with i|i
  · change Pict.sky k i + _ = _
    simp [Pi.single_apply]; rfl
  · fin_cases i <;> simp <;> rfl

theorem orbit_add (k t u) : orbit f k (u+t) = orbit f (orbit f k t) u := by
  simp only [orbit_eq, Prod.fst_add, Prod.snd_add, mul_add, Pi.single_add]
  abel

abbrev peg {A : Type} [DecidableEq A] (i : A) := LinearMap.single K (fun _ => K) i

theorem lift_orbit : Lifts (Function.uncurry (orbit f)) := by
  change Lifts (fun z : Key × Pair => orbit f z.1 z.2)
  simp_rw [orbit_eq]
  exact (LiftsOn.id.fst.add
    (((LiftsOn.const _).mul LiftsOn.id.snd.fst).linear (peg (A := Pict.Lens Pass) (.inl 1)))).add
    (((LiftsOn.const _).mul LiftsOn.id.snd.snd).linear (peg (A := Pict.Lens Pass) (.inr 0)))

variable {f}

theorem orbit_step (r : Rate f) (s φ k) :
    orbit f k (r.step s φ) = k + Pi.single (.inl 1) (r.slide (s, φ)) := by
  rw [orbit_eq, Rate.step_eq]
  simp [Rate.step]

abbrev Air := Wave.Sweep.Air
abbrev cart (f : Gateway) : K4 → K4 := f.c.b.pocketChart
abbrev spot (f : Gateway) (k : Key) (x : K4) : Place := f.c.place (Pict.sky k) x

namespace Air

variable {x n} {p : Key × K4 → KC} (a : Air f n p)
include a

theorem hums (l : Lifts p) (hx : x ∈ f.c.box) (k) :
    f.road.Hums n (spot f k x) (fun t => p (orbit f k t, cart f x)) where
  lifts :=
    ((((LiftsOn.const k).pair .id).post (lift_orbit f)).pair (.const _)).post l
  period t u hu := by
    beta_reduce; rw [add_comm, orbit_add]
    generalize orbit f k t = q
    have e := (a.sings (Wave.ctrl q)).period hx (Wave.headKey q) (Pict.sky q) _ hu
    exact e.trans (congrArg (fun k => p (k, cart f x)) (Wave.unpack q))
  spectrum _ hm hn := (a.sings (Wave.ctrl k)).spectrum
    (θ := Wave.headKey k) (a := Pict.sky k) hx hm hn

theorem dormant (hx : x ∈ f.c.box) (k ℓ) (ht : f.road.Tickets ℓ)
    (hc : f.road.chime (fun t => p (orbit f k t, cart f x)) ℓ ≠ 0) :
    f.road.Dorm ℓ (x 2) :=
  a.dorm (Wave.ctrl k) (θ := Wave.headKey k) (a := Pict.sky k) ht hx hc

theorem axis (hx : x ∈ f.c.window) (h : x ∉ f.c.box) (k) :
    Scored.AxisOnly (fun t => p (orbit f k t, cart f x)) := by
  intro t u e
  beta_reduce; rw [orbit, orbit, e]
  exact a.off hx h ..

end Air

def Fiber (r : Rate f) (m : Film Index) : Prop :=
  Good m ∧ ∀ s k, Scored r s (fun φ t => m () (dial s φ (orbit f k t)))

namespace Fiber

variable (r : Rate f)

theorem one [FourierTheory] (w : f.Won) : Fiber r 1 :=
  ⟨fun _ => .const 1, fun _ _ => Scored.const w _⟩

/-- Stability: each side of every mode equation is a normal
linear observation of the tape fiber. -/
theorem stable [HullTheory] [IntegrationTheory] : Stable (Fiber r) := by
  apply stable_good.forall_of_and
  intro s
  apply stable_good.forall_of_and
  intro k
  let u φ t := dial s φ (orbit f k t)
  have lu (φ) : Lifts (u φ) := lifts_dial (.const _) (.const _)
    (((LiftsOn.const k).pair .id).post (lift_orbit f))
  have per : Stable (fun x : Film Index => Good x ∧
      ∀ φ, PeriodicZ (fun t => x () (u φ t))) := by
    apply stable_good.forall_of_and
    intro φ
    apply stable_good.forall_of_and
    intro t
    apply stable_good.forall_of_and
    intro z
    exact stable_good.forall_of_and fun _ => stable_eqAt ..
  let fft (x : Film Index) φ := fourierCoeffZ (fun t => x () (u φ t))
  have n (φ m) : IsNormal (fun x (_ : Unit) (_ : K) => fft x φ m) := by
    simp only [fft, fourierCoeffZ_apply, smul_eq_mul]
    apply normal_kernel unitZ (fun _ => ())
    · exact fun _ =>
        ((LiftsOn.const _).mul ((LiftsOn.const _).pairZ LiftsOn.id.snd)).phase
    · exact fun _ => LiftsOn.id.snd.post (lu φ)
  have md : Stable (fun x => Good x ∧ ∀ φ m, CartInt m →
      fft x φ m = KC.phase (K.sin φ * r.charge s m) • fft x 0 m) := by
    apply stable_good.forall_of_and
    intro φ
    apply stable_good.forall_of_and
    intro m
    apply stable_good.forall_of_and
    intro _
    let rate := KC.phase (K.sin φ * r.charge s m)
    apply (stable_good.comap_eq (n φ m)
      ((normal_mul (fun _ => .const rate)).seq (n 0 m))).congr
    exact fun _ => and_congr_right fun _ =>
      ⟨fun e => congrFun (congrFun e ()) 0, fun e => funext fun _ => funext fun _ => e⟩
  exact (per.and md).congr fun x =>
    ⟨fun h => ⟨h.1.1, fun φ => (lu φ).post (h.1.1 ()), h.1.2, fun φ m => h.2.2 φ m⟩,
      fun h => ⟨⟨h.1, h.2.period⟩, h.1, fun φ _ => h.2.mode φ⟩⟩

end Fiber

section

variable {σ : Type} [Finite σ] (f : Gateway) (s : Studio)

/-- Our use of spectral control on a tape. -/
def Labeled (P : BaseTape (s.Tag σ)) : Prop :=
  ∀ ⦃d⦄, d.size ≤ s.cap → ∀ F, P d F → ∃ m, 2*m ≤ f.c.wall ∧ Air f m (F ())

omit [Request] [Design] [Forecast] in
theorem lift_rest (t) {g : Reel} (h : Good g) : Lifts (rest t g ()) :=
  ((lifts_dial (.const t) (.const 0) LiftsOn.id.fst).pair LiftsOn.id.snd).post (h ())

variable {f s} {P : BaseTape (s.Tag σ)} [FourierTheory]
    {r : Rate f} (w : f.Won) (v : f.c.Valid) (l : Labeled f s P)
include w v l

theorem Labeled.frost {x} (hx : x ∈ f.c.box)
    (q : f.road.Quiet (x 2)) : Frost s P (Fiber r) (cart f x) := by
  intro d hd g good start fib t φ k
  obtain ⟨m, mw, a⟩ := l hd _ (start t)
  have h := (fib.2 t k).quiet w v (m := m) (by omega)
    (Air.hums a (lift_rest t good) hx k) q (Air.dormant a hx k) φ
  simpa only [orbit_zero] using! congrFun h 0

theorem Labeled.spins [HullTheory] [IntegrationTheory] [GenericTheory] (valid : r.Valid)
    {U : Set K4} (in_region : ∀ X ∈ U, ∃ x, cart f x = X ∧
      x ∈ f.c.window ∧ r.Here (x 2) ∧ (x ∉ f.c.box → r.part = none)) :
    Spins (s.domain σ) U P (Fiber r) where
  stable := Fiber.stable r
  one := Fiber.one r w
  product := by
    intro d e h X hx g g' good good' start start' fib fib'
    obtain ⟨x, rfl, xw, here, full⟩ := in_region X hx
    change (d+e).size ≤ s.cap at h
    rw [MI.size_add] at h
    refine ⟨fun i => (fib.1 i).mul (fib'.1 i), fun t k => ?_⟩
    obtain ⟨m, mw, a⟩ := l (d := d) (by omega) _ (start t)
    obtain ⟨n, nw, b⟩ := l (d := e) (by omega) _ (start' t)
    by_cases box : x ∈ f.c.box
    · exact (fib.2 t k).product w valid v (fib'.2 t k)
        (Air.hums a (lift_rest t good) box k) (Air.hums b (lift_rest t good') box k)
        here (by omega)
    · exact (fib.2 t k).product_axis w valid (full box) (fib'.2 t k)
        (Air.axis a xw box k) (Air.axis b xw box k)

end

/-!
## Putting the variation on the metric input

On a metric coefficient, blend:

* axial translation;
* replaying all the wave harmonics with their rotations.

In the wave region of the argument we'll set blend to 1, i.e. replay only.
In incoming-only territory we don't replay; in the overlap these prescriptions
agree for compatible rotations on the actual metric. We need the blend to
have a globally defined varied metric as input to the studio.
-/

abbrev Row := Key → K4 → KM
abbrev Var := DialKey → K4 → KM

variable (f)

/-- Blending mask condition at a width used for inputs. -/
structure Coat (M : K4 → K) (q : ℝ) : Prop where
  wide : UniformZ q M
  price (X) : Price 0 (M X)
  localizes (X) : M X ≠ 0 → ∃ x ∈ f.c.box, cart f x = X

def spinrow (g : Row) (X : K4) (k : Key) (t : Pair) : KM := g (orbit f k t) X

theorem lift_spinrow {g : Row} (l : Lifts (Function.uncurry g)) (X k) :
    Lifts (spinrow f g X k) :=
  ((((LiftsOn.const k).pair .id).post (lift_orbit f)).pair (.const X)).post l

theorem spinrow_shift (g X k t) :
    spinrow f g X (orbit f k t) = fun u => spinrow f g X k (u+t) :=
  funext fun _ => by rw [spinrow, spinrow, orbit_add]

def Humming (g : Row) : Prop :=
  ∀ x ∈ f.c.box, ∀ k, f.road.Hums f.c.wall (spot f k x) (spinrow f g (cart f x) k)

variable {f}

theorem humming_of_air {g : Row} (l : Lifts (Function.uncurry g)) (w : f.Won)
    {m} (le : m ≤ f.c.wall)
    (a : ∀ i j, Air f m (fun z => g z.1 z.2 i j)) : Humming f g := by
  intro x hx k
  have c := chamber w (spot f k x)
  apply Road.Hums.mono _ c le_rfl le
  have h (i j) := Air.hums (a i j) (l.entry i j) hx k
  refine ⟨lift_spinrow f l .., ?_, ?_⟩
  · exact fun t u hu => Matrix.ext fun i j => (h i j).period t u hu
  · intro _ hm hn
    by_contra no
    exact hn (Matrix.ext fun i j => by
      change Matrix.entryLinearMap KC KC i j _ = 0
      rw [map_fourierCoeffZ]
      exact by_contra fun hz => no ((h i j).spectrum hm hz))

namespace Rate
variable (r : Rate f)

def vary (M : K4 → K) (g : Row) : Var := fun j X =>
  let x := spinrow f g X (read j)
  let s := j slider
  let φ := j knob
  (1-M X) • x (r.step s φ) + M X • r.replay s φ x

theorem vary_dial (M g s φ k X) :
    r.vary M g (dial s φ k) X =
      (1-M X) • spinrow f g X k (r.step s φ) + M X • r.replay s φ (spinrow f g X k) := by
  rw [vary, read_dial]
  rfl

theorem vary_local (M s φ) {g g' : Row} {t t'}
    (e : ∀ θ a, g (Wave.pack t θ a) = g' (Wave.pack t' θ a)) (θ a) :
    r.vary M g (dial s φ (Wave.pack t θ a)) =
      r.vary M g' (dial s φ (Wave.pack t' θ a)) := by
  funext X
  rw [vary_dial, vary_dial,
    show spinrow f g X (Wave.pack t θ a) =
      spinrow f g' X (Wave.pack t' θ a) from funext fun _ => congrFun (e _ _) X]

variable {g : Row} (w : f.Won) (hg : Humming f g)
  {M : K4 → K} {q} (coat : Coat f M q) [GenericTheory]
include w hg coat

theorem vary_symm (hs : ∀ k X, (g k X).IsSymm) (j X) :
    (r.vary M g j X).IsSymm := by
  rw [← dial_read j, vary_dial]
  apply ((hs _ _).smul _).add
  by_cases z : M X = 0
  · rw [z, zero_smul]; rfl
  obtain ⟨x, b, rfl⟩ := coat.localizes X z
  exact (r.symm_replay _ _ w (hg x b _) (fun _ => hs _ _)).smul _

variable [FourierTheory]

theorem vary_price {p} (hp : Price p g) : Price p (r.vary M g) := by
  intro j X
  rw [← dial_read j, vary_dial, ← zero_add p]
  apply ((Price.one.sub (coat.price X)).smul (hp _ X)).add
  by_cases z : M X = 0
  · rw [z, zero_smul]; exact Price.zero
  obtain ⟨x, b, rfl⟩ := coat.localizes X z
  exact (coat.price _).smul (r.price_replay _ _ w (hg x b _) (fun _ => hp _ _))

theorem vary_rest (s k) : r.vary M g (dial s 0 k) = g k := by
  funext X
  rw [vary_dial, step_zero, ← show spinrow f g X k 0 = g k X by rw [spinrow, orbit_zero]]
  by_cases z : M X = 0
  · rw [z, sub_zero, one_smul, zero_smul, add_zero]
  obtain ⟨x, b, rfl⟩ := coat.localizes X z
  rw [r.replay_zero _ w (hg x b _), ← add_smul, sub_add_cancel, one_smul]

/-- On incoming territory: exact slide, including through a blend. -/
theorem vary_axis (valid : r.Valid) (full : r.part = none)
    {X k} (a : Scored.AxisOnly (spinrow f g X k)) (s φ) :
    r.vary M g (dial s φ k) X = spinrow f g X k (r.step s φ) := by
  rw [vary_dial]
  by_cases z : M X = 0
  · rw [z, sub_zero, one_smul, zero_smul, add_zero]
  obtain ⟨x, b, rfl⟩ := coat.localizes X z
  rw [r.replay_axis _ _ w (hg x b _) valid full a, ← add_smul, sub_add_cancel, one_smul]

theorem vary_scored {X} (m : M X = 1) (s k) :
    Scored r s (fun φ t => r.vary M g (dial s φ (orbit f k t)) X) := by
  simp only [vary_dial, m, sub_self, zero_smul, one_smul, zero_add, spinrow_shift]
  obtain ⟨x, b, rfl⟩ := coat.localizes X (m.symm ▸ one_ne_zero)
  exact r.scored_replay s w (hg x b k)

end Rate

omit [Request] [Design] [Forecast] in
theorem read_arc {j} (h : Arc j) : Arc (fun t => read (j t)) :=
  arc_pi_iff.mpr (by rintro (_|_) <;> exact h.apply _)

omit [Request] [Design] [Forecast] in
theorem read_disc {p j k} (h : k ∈ disc p j) : read k ∈ disc p (read j) :=
  high_pi_iff.mpr (by rintro (_|_) <;> exact high_pi_iff.mp h _)

omit [Request] [Design] [Forecast] in
theorem width_read {p} {g : Row} (h : UniformZ p (Function.uncurry g)) :
    UniformZ p (fun z : DialKey × K4 => g (read z.1) z.2) where
  lifts := ((LiftsOn.id.fst.post lifts_read).pair LiftsOn.id.snd).post h.lifts
  hol z _ a d := h.hol (read z.1, z.2) ((read_arc a.fst).pair a.snd)
    (fun _ ht => let m := high_prod_iff.mp (d ht); high_prod_iff.mpr ⟨read_disc m.1, m.2⟩)

namespace Rate.Valid
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  {r : Rate f} (h : r.Valid) (w : f.Won)
include h w

theorem vary_width {M : K4 → K} {q} (coat : Coat f M q)
    (pos : 0 ≤ q) (le : 2*f.c.circuitFee ≤ q)
    {g : Row} (u : UniformZ q (Function.uncurry g)) :
    UniformZ q (Function.uncurry (r.vary M g)) := by
  let x (z : DialKey × K4) := spinrow f g z.2 (read z.1)
  have xm : Lifts (Function.uncurry x) := by
    exact ((((LiftsOn.id.fst.fst.post lifts_read).pair LiftsOn.id.snd).post
      (lift_orbit f)).pair LiftsOn.id.fst.snd).post u.lifts
  let slideAt (z : DialKey × K4) := (z.1 slider, z.1 knob)
  let pegZ := peg (A := Pict.Lens Pass) (.inl 1)
  let rear (z : DialKey × K4) := read z.1 + pegZ (r.slide (slideAt z))
  have rl : Lifts rear :=
    (LiftsOn.id.fst.post lifts_read).add ((((LiftsOn.id.fst.apply _).pair
      (LiftsOn.id.fst.apply _)).post h.slide_uniform.lifts).linear pegZ)
  have form : Function.uncurry (r.vary M g) = fun z =>
      (1-M z.2) • g (rear z) z.2 +
        M z.2 • r.replay (z.1 slider) (z.1 knob) (x z) := by
    funext z
    rw [Function.uncurry, vary]
    rw [spinrow, orbit_step]
    rfl
  rw [form]
  constructor
  · exact (((LiftsOn.const _).sub (LiftsOn.id.snd.post coat.wide.lifts)).smul
      ((rl.pair LiftsOn.id.snd).post u.lifts)).add
        ((LiftsOn.id.snd.post coat.wide.lifts).smul
          (h.lift_replay w xm (LiftsOn.id.fst.apply _) (LiftsOn.id.fst.apply _)))
  rintro z y a d
  have sd : Set.MapsTo (fun t => slideAt (y t)) delta (disc q (slideAt z)) :=
    fun _ ht => let m := high_pi_iff.mp (high_prod_iff.mp (d ht)).1
                high_prod_iff.mpr ⟨m _, m _⟩
  have sa : Arc (fun t => slideAt (y t)) := (a.fst.apply _).pair (a.fst.apply _)
  have m := coat.wide.hol z.2 a.snd (fun _ ht => (high_prod_iff.mp (d ht)).2)
  have ra : Arc (fun t => rear (y t)) :=
    (read_arc a.fst).add ((h.slide_uniform.hol _ sa
      (fun _ ht => High.mono (sd ht) pos)).linear pegZ)
  refine (((Arc.const _).sub m).smul ?_).add (m.smul ?_)
  · apply u.hol (rear z, z.2) (ra.pair a.snd)
    intro _ ht
    have t := high_prod_iff.mp (d ht)
    refine high_prod_iff.mpr ⟨?_, t.2⟩
    change High _ ((_ + _)-(_ + _))
    rw [add_sub_add_comm, ← map_sub]
    apply High.add (read_disc t.1)
    have b := h.slide_maps pos _ (sd ht)
    refine high_pi_iff.mpr fun i => ?_
    change High q ((Pi.single _ _ : Key) i)
    rw [Pi.single_apply]
    split
    · exact b
    · exact High.zero
  · refine h.arc_replay w ?_ (fun i _ => lift_spinrow f u.lifts _ _) (fun i =>
      let analytic := h.hol_twirl w pos le i _ sa sd
      analytic)
    intro t
    simp only [spinrow, orbit_eq]
    refine u.hol (orbit f (read z.1) t, z.2)
      ((((read_arc a.fst).add (.const _)).add (.const _)).pair a.snd) ?_
    intro _ ht
    have k := high_prod_iff.mp (d ht)
    rw [orbit_eq]
    refine high_prod_iff.mpr ⟨?_, k.2⟩
    change High _ ((_ + _ + _)-(_ + _ + _))
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact read_disc k.1

end Rate.Valid

omit [Request] [Design] [Forecast] in
theorem dial_step (s φ k) (t : K) (v) :
    dial s φ k + t • dial 0 0 v = dial s φ (k+t • v) := by
  funext i
  rcases i with _ | (_ | i)
  · rfl
  · rfl
  · fin_cases i
    · change s + t • (0 : K) = s
      rw [smul_zero, add_zero]
    · change φ + t • (0 : K) = φ
      rw [smul_zero, add_zero]

namespace Rate.Valid
variable [GenericTheory] [IntegrationTheory] {r : Rate f} (h : r.Valid) (w : f.Won)
include h w

theorem vary_pitch {g : Row} (l : Lifts (Function.uncurry g))
    (M : K4 → K) {X p v}
    (hg : ∀ k, OnPitch p (fun t => g (k+t • v) X)) (j) :
    OnPitch p (fun t => r.vary M g (j+t • dial 0 0 v) X) := by
  obtain ⟨s, φ, k, rfl⟩ : ∃ s φ k, dial s φ k = j := ⟨_, _, _, dial_read j⟩
  simp only [dial_step, Rate.vary_dial]
  have base (z) : OnPitch p (fun t => spinrow f g X (k+t • v) z) := by
    simp only [spinrow]
    have e (t : K) : orbit f (k+t • v) z = orbit f k z + t • v := by rw [orbit_eq, orbit_eq]; abel
    simp only [e]
    exact hg _
  constructor
  · intro _ a d
    refine ((Arc.const _).smul ((base _).hol a d)).add ((Arc.const _).smul ?_)
    exact h.arc_replay w (fun z => (base z).hol a d)
      (fun _ _ => lift_spinrow f l _ _) (fun _ => Arc.const _)
  · intro t ht
    rw [funext (fun z => (base z).eq t ht)]

end Rate.Valid

/-!
## Putting this in the studio

Here `Draft` groups inputs along a sweep of the emission solve.
The metric used below is Cartesian; in particular the axial continuation
is made simply by changing a sky argument.

Favorably, the sweep supplies *coefficients* of a formal metric
and a tape, and we can build the variation as another studio scene.
All inputs still use the same underlying venue and sky. Grade zero
(the venue) doesn't need replay, as it is fixed anyway in the region
of interest.
-/

open T.Glide

variable (b : Pict.House) (f : Gateway)

structure Draft where
  u : Fan.Ash b.active
  q : Glider.Book f
  w : Wave.Sweep b f
  r : Rate f
  M : K4 → K
  a : Wave.Rail.Path f

namespace Draft

variable {b f} (d : Draft b f)

abbrev stack := d.w.stack d.a
abbrev home := d.w.slate.scene (d.w.y d.a)

open Classical in
def film (i : Wave.RowID b f) : Var :=
  if i.size ≤ b.blank.cap ∧ i ≠ 0 then
    d.r.vary d.M (d.stack i)
  else fun j => d.stack i (read j)

/-- The varied calculation. -/
def scene : Scene b.blank (Wave.Artist f) :=
  ⟨fun j =>
    { sky := Pict.lens j
      g := ⟨fun i => d.film i j.2⟩
      f := 0 }⟩

structure Sound : Prop where
  sweep : d.w.Valid d.u d.q
  rate : d.r.Valid
  coat : Coat f d.M b.c.F75
  ready : Wave.Rail.Ready d.a

namespace Sound
open scoped XPay
variable {d} (s : d.Sound)
include s

theorem law : b.Lawful := s.sweep.dusk.lawful

theorem won : f.Won := s.sweep.won

theorem chance : f.c = b.c := s.sweep.compat.chance

theorem valid : f.c.Valid := by rw [s.chance]; exact s.law.chance

theorem walk : d.w.Walk d.q d.a := s.sweep.walk s.ready

theorem cast : d.w.slate.Cast := s.law.cast s.sweep.plan.ready

theorem mint : b.blank.Mint b.z.year 0 ∅ := s.law.valid.blank

theorem silent : b.blank.Silent := s.law.valid.silent

variable {i : Wave.RowID b f}

theorem payload (hi : i.size ≤ b.blank.cap) :
    2 * Fees.payload i ≤ f.c.wall :=
  s.sweep.calendar.payload_wall (hi.trans_eq s.mint.cap)

theorem labeled : Labeled f b.blank d.w.slate.tape :=
  fun _ hi _ ht => ⟨_, s.payload hi, s.sweep.tape hi ht⟩

theorem home_zero (k) : d.stack 0 k = b.blank.venue (Pict.sky k) :=
  s.cast.take_head s.walk.inc k

variable [RawTheory]

theorem wide (hi : i.size ≤ b.blank.cap) :
    UniformZ b.c.F75 (Function.uncurry (d.stack i)) :=
  s.cast.take_width s.walk.inc hi

theorem humming (hi : i.size ≤ b.blank.cap) : Humming f (d.stack i) :=
  humming_of_air (s.wide hi).lifts s.won (by have := s.payload hi; omega)
    (s.walk.row hi).air

variable [GenericTheory]

theorem symm (j) : b.blank.Symm (d.scene j).g := by
  intro i hi X
  change (d.film i j.2 X).IsSymm
  rw [film]
  split
  · exact d.r.vary_symm s.won (s.humming hi) s.coat
      (fun k => s.cast.take_symm s.walk.inc k hi) _ _
  · exact s.cast.take_symm s.walk.inc (read j.2) hi X

variable [FourierTheory]

theorem film_price (hi : i.size ≤ b.blank.cap) {p : ℝ} (hp : Price p (d.stack i)) :
    Price p (d.film i) := by
  rw [film]
  split
  · exact d.r.vary_price s.won (s.humming hi) s.coat hp
  · exact fun _ => hp _

theorem paid (j) : (d.scene j).Paid d.w.slate.cost where
  budget := s.cast.budget
  g hi ne :=
    s.film_price hi (fun k => (s.cast.take_paid s.walk.inc k).g hi ne) j.2
  f _ := Price.zero

theorem film_rest (i s' k) : d.film i (dial s' 0 k) = d.stack i k := by
  rw [film]
  split
  · rename_i h
    exact d.r.vary_rest s.won (s.humming h.1) s.coat s' k
  · simp only [read_dial]

theorem scene_rest (s' k) :
    d.scene ((), dial s' 0 k) = d.home ((), k) := by
  apply (Studio.Take.mk.injEq ..).mpr
  refine ⟨rfl, Series.ext (fun i => ?_), rfl⟩
  exact s.film_rest _ _ _

variable [IntegrationTheory] [ArcTheory] [ElemTheory]

omit [FourierTheory] in
theorem film_width (hi : i.size ≤ b.blank.cap) :
    UniformZ b.c.F75 (Function.uncurry (d.film i)) := by
  rw [film]
  split
  · exact s.rate.vary_width s.won s.coat
      (by xpay b.c.y.pos []) (by rw [s.chance]; xpay b.c.y.pos [])
      (s.wide hi)
  · exact width_read (s.wide hi)

theorem fine : d.scene.Fine where
  head j := by
    change d.film 0 j.2 = _
    rw [film, ite_eq_right (fun h => h.2 rfl)]
    exact s.home_zero _
  g_uniform hi _ := (s.film_width hi).mono s.cast.le
  f_uniform _ _ := .of_const _
  g_bounded hi := by
    obtain ⟨p, v⟩ := (s.cast.script s.walk.inc).fine.g_bounded hi
    exact ⟨p, fun j => s.film_price hi (fun _ => v ((), _)) j.2⟩
  f_bounded _ := ⟨0, fun _ => Price.zero⟩

theorem theater {A} (p : Prism b.blank.air A) :
    Theater d.scene Pict.lens knob A where
  sky _ := rfl
  valid := ⟨s.mint.toWorks, s.fine, Pict.lens_mild⟩
  static := lens_static
  silent := s.silent
  recordable := s.mint.toRecordable
  clear := s.mint.clear Pict.lens_mild
  prism := p

end Sound

namespace Sound
variable {d} (s : d.Sound) {i : Wave.RowID b f}
include s

private theorem beat {yzv : Sky} (t : yzv 0 = 0) (z : Turn (yzv 1)) (v : Turn (yzv 2)) :
    (b.frame .emit).beat yzv := by
  constructor
  · rw [mul_div_assoc]
    exact s.law.chance.mz_int.mul z
  · constructor
    · rw [t, mul_zero, zero_div]; exact .zero
    · rw [t, mul_zero, add_zero]; exact v

theorem sync (hi : i.size ≤ b.blank.cap) :
    Pict.Sync (b.frame .emit) (d.stack i) :=
  s.cast.take_sync s.walk.inc hi

private theorem turn (hi : i.size ≤ b.blank.cap) {u : Sky}
    (t : u 0 = 0) (z : Turn (u 1)) (v : Turn (u 2)) (c h k) :
    d.stack i (Wave.pack c h (k+u)) = d.stack i (Wave.pack c h k) := by
  rw [add_comm]
  exact (s.sync hi).beat (s.beat t z v) _ k

variable {x : K4}

theorem axis (hi : i.size ≤ b.blank.cap) (hx : Incoming f x) (k) :
    Scored.AxisOnly (spinrow f (d.stack i) (cart f x) k) := by
  intro u v e
  rw [spinrow, spinrow, orbit, orbit, e]
  exact (s.walk.row hi).rear hx.1 hx.2 ..

private theorem incoming_period (hi : i.size ≤ b.blank.cap) (hx : Incoming f x) (k) :
    PeriodicZ (spinrow f (d.stack i) (cart f x) k) := by
  intro t u hu
  let z : Pair := (u.1, 0)
  rw [s.axis hi hx k (t+u) (z+t) (add_comm ..), spinrow, orbit_add, spinrow]
  generalize orbit f k t = k'
  rw [orbit]
  simp only [z, mul_zero, add_zero]
  rw [s.turn hi, Wave.unpack]
  · simp
  · simp only [Pi.single_eq_same, Turn]
    field_simp [K.pi_pos.ne']
    exact cartInt_k.mp (cartInt_prod.mp hu).1
  · simp [Turn, IntK.zero]

end Sound

/-- Where rotation is in effect: either full replay (M=1) or
axial translation of incoming fields. `still` concerns the fixed venue. -/
structure Zone (x : K4) : Prop where
  window : x ∈ f.c.window
  active : (x ∈ f.c.box ∧ d.M (cart f x) = 1) ∨ d.r.part = none ∧ Incoming f x
  still (k k') : d.stack 0 k (cart f x) = d.stack 0 k' (cart f x)

namespace Sound
variable {d} (s : d.Sound) {i : Wave.RowID b f}
include s

variable [GenericTheory] [FourierTheory] [RawTheory] {x : K4}

theorem film_axis (full : d.r.part = none) (hi : i.size ≤ b.blank.cap)
    (z : d.Zone x) (hx : Incoming f x) (s' φ k) :
    d.film i (dial s' φ k) (cart f x) =
      spinrow f (d.stack i) (cart f x) k (d.r.step s' φ) := by
  rw [film]
  split
  · exact d.r.vary_axis s.won (s.humming hi) s.coat s.rate full (s.axis hi hx k) s' φ
  · rename_i h
    have e : i = 0 := not_ne_iff.mp (fun ne => h ⟨hi, ne⟩)
    subst i
    exact z.still ..

theorem scored (hi : i.size ≤ b.blank.cap) (z : d.Zone x) (s' k) :
    Scored d.r s' (fun φ t => d.film i (dial s' φ (orbit f k t)) (cart f x)) := by
  rcases z.active with replay | ⟨full, hx⟩
  · unfold film
    split
    · exact d.r.vary_scored s.won (s.humming hi) s.coat replay.2 s' k
    · rename_i h
      have e : i = 0 := not_ne_iff.mp (fun ne => h ⟨hi, ne⟩)
      subst i
      conv => arg 3; ext φ t; dsimp only; rw [z.still _ k]
      exact .const s.won _
  · let y φ t := d.film i (dial s' φ (orbit f k t)) (cart f x)
    change Scored d.r s' y
    have e : y 0 = spinrow f (d.stack i) (cart f x) k := funext fun _ =>
      congrFun (s.film_rest i s' _) _
    apply Scored.of_axis s.won s.rate full
    · rw [e]; exact s.axis hi hx k
    · rw [e]; exact lift_spinrow f (s.wide hi).lifts ..
    · rw [e]; exact s.incoming_period hi hx k
    · intro φ t
      rw [e]
      dsimp only [y]
      rw [s.film_axis full hi z hx, spinrow_shift, add_comm]

theorem varying [HullTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
    {U : Set K4} (zone : ∀ X ∈ U, ∃ x, cart f x = X ∧ d.Zone x ∧ d.r.Here (x 2)) :
    Varying d.scene U d.w.slate.tape (Fiber d.r) where
  toSpins := by
    refine s.labeled.spins s.won s.valid s.rate ?_
    intro X hx
    obtain ⟨x, rfl, z, h⟩ := zone X hx
    exact ⟨_, rfl, z.window, h,
      fun n => (z.active.resolve_left (fun v => n v.1)).1⟩
  deck := s.cast.deck
  base := ⟨_, s.cast.script s.walk.inc, s.scene_rest⟩
  input hi X hx i j := by
    obtain ⟨x, rfl, z, _⟩ := zone X hx
    exact ⟨fun _ =>
      ((LiftsOn.id.pair (.const _)).post (s.film_width hi).lifts).entry _ _,
      fun t k => (s.scored hi z t k).linear (Matrix.entryLinearMap KC KC i j)⟩

theorem scored_metric (z : d.Zone x) (s' k) :
    Scored d.r s'
      (fun φ t => (d.scene ((), dial s' φ (orbit f k t))).g0 (cart f x)) := by
  simp only [Studio.Take.g0, Series.eval, Finset.sum_apply]
  exact Scored.sum s.won (fun _ hi => s.scored (MI.mem_cap.mp hi) z s' k)

omit [GenericTheory] [FourierTheory] in
theorem hums_home (hx : x ∈ f.c.box) (k) :
    f.road.Hums f.c.wall (spot f k x)
      (fun t => (d.home ((), orbit f k t)).g0 (cart f x)) := by
  simp only [Studio.Take.g0, Series.eval, Finset.sum_apply]
  exact Road.Hums.sum (fun _ hi => s.humming (MI.mem_cap.mp hi) x hx k)

theorem incoming_metric (full : d.r.part = none) (z : d.Zone x)
    (hx : Incoming f x) (s' φ k) :
    (d.scene ((), dial s' φ k)).g0 (cart f x) =
      (d.home ((), orbit f k (d.r.step s' φ))).g0 (cart f x) := by
  simp only [Studio.Take.g0, Series.eval, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ hi => s.film_axis full (MI.mem_cap.mp hi) z hx s' φ k)

end Sound
end Draft

def slowKey (t : K) : Key := Pi.single (.inl 2) t
def ctrlKey (t : K) : Key := Pi.single (.inr 1) t

def slowPitch (f : Gateway) : Pitch := ⟨f.c.η, {t | Turn t}⟩
def ctrlPitch : Pitch := ⟨0, ∅⟩

omit [Request] [Design] [Forecast] in
theorem pack_slow (c h a t) :
    Wave.pack c h a + t • slowKey 1 = Wave.pack c h (a+Pi.single 2 t) := by
  funext i
  rw [slowKey, ← Pi.single_smul, smul_eq_mul, mul_one, Pi.add_apply]
  rcases i with i|i
  · change a i + _ = a i + _
    simp [Pi.single_apply]
  · simp; rfl

omit [Request] [Design] [Forecast] in
theorem pack_ctrl (c h a t) :
    Wave.pack c h a + t • ctrlKey 1 = Wave.pack (c+t) h a := by
  funext i
  rw [ctrlKey, ← Pi.single_smul, smul_eq_mul, mul_one, Pi.add_apply]
  rcases i with i|i
  · simp; rfl
  · fin_cases i <;> simp <;> rfl

namespace Draft.Sound
variable {b f} {d : Draft b f} (s : d.Sound) {i : Wave.RowID b f}
include s

theorem stack_slow (hi : i.size ≤ b.blank.cap)
    {x} (hx : x ∈ f.c.window) (k) :
    OnPitch (slowPitch f) (fun t => d.stack i (k+t • slowKey 1) (cart f x)) := by
  rw [← Wave.unpack k]
  simp only [pack_slow]
  apply pitch_matrix.mpr
  intro m n
  constructor
  · exact (s.walk.row hi).air m n |>.back _ _ _ hx _
  · intro t ht
    simp only [Pi.single_zero, add_zero]
    rw [s.turn hi]
    · simp
    · simp [Turn, IntK.zero]
    · simpa only [Pi.single_eq_same] using! ht

theorem stack_ctrl (hi : i.size ≤ b.blank.cap) (X k) :
    OnPitch ctrlPitch (fun t => d.stack i (k+t • ctrlKey 1) X) := by
  rw [← Wave.unpack k]
  simp only [pack_ctrl]
  apply pitch_matrix.mpr
  intro m n
  refine ⟨((s.walk.row hi).air m n |>.ctrl (Wave.ctrl k) _ _ _).comp
    ((Hol.const _).add Hol.id) ?_, fun _ h => False.elim h⟩
  intro t ht
  simpa only [mem_disc, add_sub_cancel_left, sub_zero, ctrlPitch] using ht

variable [RawTheory] [IntegrationTheory] [GenericTheory]

theorem film_pitch (hi : i.size ≤ b.blank.cap) {U p v}
    (h : ∀ X ∈ U, ∀ k, OnPitch p (fun t => d.stack i (k+t • v) X)) :
    Plays p (dial 0 0 v) U (fun j => (d.scene j).g i) := by
  intro j X hx
  change OnPitch _ (fun t => d.film _ _ _)
  unfold film
  split
  · exact s.rate.vary_pitch s.won (s.wide hi).lifts d.M (h X hx) j
  · rw [← dial_read j]
    simp only [dial_step, read_dial]
    exact h X hx (read j)

theorem film_slow (hi : i.size ≤ b.blank.cap)
    {U : Set K4} (in_window : ∀ X ∈ U, ∃ x ∈ f.c.window, cart f x = X) :
    Plays (slowPitch f) (dial 0 0 (slowKey 1)) U (fun j => (d.scene j).g i) := by
  apply s.film_pitch hi
  intro X hx
  obtain ⟨x, h, rfl⟩ := in_window X hx
  exact s.stack_slow hi h

theorem film_ctrl (hi : i.size ≤ b.blank.cap) (U : Set K4) :
    Plays ctrlPitch (dial 0 0 (ctrlKey 1)) U (fun j => (d.scene j).g i) :=
  s.film_pitch hi (fun X _ => s.stack_ctrl hi X)

end Draft.Sound

/-!
## Dependence on the controls

At a single point of the control path, `film` only sees the controls
there. Same for the whole varied take.
-/

namespace Draft
variable {b f} (d : Draft b f)

def along (path : Wave.Rail.Path f) : Draft b f := {d with a := path}

namespace Sound
variable {d} (s : d.Sound) {path : Wave.Rail.Path f} {t t' : K} (e : d.a t = path t')
include s e

theorem stack_local (i θ v) :
    d.stack i (Wave.pack t θ v) =
      (d.along path).stack i (Wave.pack t' θ v) := by
  change d.w.slate.base _ _ + d.w.run (d.a t) i θ v =
     d.w.slate.base _ _ + d.w.run (path t') i θ v
  rw [e, s.sweep.base i t t']

theorem film_local (i s' φ θ v) :
    d.film i (dial s' φ (Wave.pack t θ v)) =
      (d.along path).film i (dial s' φ (Wave.pack t' θ v)) := by
  unfold film
  split
  · exact d.r.vary_local d.M s' φ (s.stack_local e i) θ v
  · simpa only [read_dial] using s.stack_local e i θ v

theorem scene_local (s' φ θ v) :
    d.scene ((), dial s' φ (Wave.pack t θ v)) =
      (d.along path).scene ((), dial s' φ (Wave.pack t' θ v)) := by
  exact congrArg (fun film => Studio.Take.mk v ⟨film⟩ 0) (funext fun i => s.film_local e i s' φ θ v)

end Sound
end Draft

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp
