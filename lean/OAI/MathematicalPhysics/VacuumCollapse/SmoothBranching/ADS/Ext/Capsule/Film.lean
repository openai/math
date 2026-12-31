module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageSolver

/-!
# Aperture theorem: replay of the optical averaging argument

For a pose in a pen packet the optical Hamiltonian after the
hard and mask axes admits **much larger angular holomorphy**.
On the null cone we will represent it by homogeneous extension
of its values at screen momenta, holomorphic and priced there even
on screen sets that are huge on the usual scale.

Compare ADS bchirp optical corrections and breact angular family.
See also `Pen.FocusTheory.studio` for the geometric part.

Here we set up the theorem and freeze slower clocks.
To reevaluate the solver in the large chamber, we need angular
denominators adapted even to huge momenta. That's geometry at
one wing pose, in one case and for fixed tile clock. We slice
through these inputs *before* rerunning the optical algorithm;
this considerably simplifies grammar hypotheses.

The statement is `Capsule.Theory`. We give the proof here up
to proposing suitable studio data: the geometric facts, ether
(angular background class), and a dilation law for the optical
solve. See `Film.Play.angular`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set ZoomCalc DSL Lucid Pen Score
open Avg (Port)
open Raw (PriceOn)
open OpticK (Phase)

variable [Zoom]
variable {s : Staff} {t : Tune} {σ β ρ : Type}

/-- Setting: a played score computation and evaluation parameters. -/
structure Film (s : Staff) (t : Tune) (σ β ρ : Type) where
  H : Hall σ β ρ
  L : Lines t σ β ρ
  G : Cuts t σ β ρ
  k : Inputs t σ β ρ
  b : Cases β ρ
  τ : Logic.Tariff σ
  w : ℝ
  key : Pen.Key
  snaps : Cases β ρ → Snap s K
  r : Stave.Gear
  hard : t.Note
  mask : t.Note
  tile : Clocks t.key → K
  θ : Clocks t.key

namespace Film
variable (F : Film s t σ β ρ)

def p := F.snaps F.b
def ct := F.tile F.θ
def g := F.p.nominal
def Y := F.H.Ω F.b
def score := F.H.score F.L F.b
def ink := F.k F.b
def lead := F.ink.lead
def visible (a) (kind) :=
  AxisVisible F.key F.snaps kind F.tile F.H.D (F.G ∅) a (F.L a).pilot

structure Play : Prop where
  played : F.H.Played F.L F.G F.k
  plan : F.H.PricePlan F.τ F.w
  funds : F.ink.Funds F.τ F.w
  fee : F.key.w 900000 ≤ F.w
  lead : F.lead = F.g
  illum : F.p.IllumAt F.key F.r F.Y
  wide : Avg.Wide (F.key.w 10) F.Y
  first : Iio F.hard = ∅
  second : Iio F.mask = Iic F.hard
  tile (θ) : (∀ c, F.mask < c → θ c = F.θ c) → F.tile θ = F.ct
  hard : F.visible F.hard .hard
  mask : F.visible F.mask .mask

def price (n) := F.τ.p n - 100 * F.w

variable [Finite σ]

def ham := F.score.ham F.ink
def trailing := F.score.trailing F.ink

/-- At fixed pose, Wide conclusions for both Hamiltonian and
trailing part (linear term subtracted). -/
def Angular (f : KnotFrame) (x : K4) (n : MI σ) : Prop :=
  let wide := Wide F.p.scale f (F.p.lamp F.key F.Y x f) (F.price n)
  wide (fun u => F.ham (Iic F.mask) n (F.θ, x, u)) ∧
  wide (fun u => F.trailing (Iic F.mask) n (F.θ, x, u))

end Film

class Theory : Prop where
  wide [Zoom] {s : Staff} {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
      {F : Film s t σ β ρ}
      (h : F.Play)
      {e : Bool} {x : K4} {z : K} {a : DSL.Coord K} {d : K4} :
    let f := (F.p.stave.wing e).poseFrame F.p.nom d z a
    (F.p.stave.wing e).Places e F.ct x z a → z ∈ F.r.band (1 / 10) (9 / 10) →
    f.Test F.r.b → ∀ n ∈ F.τ.D, n ≠ 0 → F.Angular f x n

/-! ## Freezing

Hard and mask clocks move during the replay. We freeze slower
clocks, as well as parameters. To minimize bureaucracy we keep
the original types but precompose by freezing.

We only need the sheet grammar `G` at the very start of the
algorithm. Take its **image** under freezing. It's not clear this is
closed under taking limits, but it is closed under products and
spatial derivatives, enough to enter the tensor construction.
-/

namespace Film
variable (F : Film s t σ β ρ)

/-- Complete slower clocks by the chosen values. -/
def fill (θ : Clocks t.key) : Clocks t.key :=
  fun c => if c ≤ F.mask then θ c else F.θ c

abbrev Page (t : Tune) (β ρ : Type) := Sheet β t.key ρ

def freeze (y : Page t β ρ) : Page t β ρ :=
  fun _ z => y.slice F.b (F.fill z.1, z.2.2)

/-- Image grammar. -/
def small : Gr t σ β ρ :=
  fun n f => ∃ y, F.G ∅ n y ∧ f = F.freeze y

theorem fill_self : F.fill F.θ = F.θ :=
  funext fun _ => ite_self _

theorem fill_update {a} (ha : a ≤ F.mask) (θ z) :
    F.fill (Function.update θ a z) = Function.update (F.fill θ) a z := by
  funext i
  by_cases h : i = a
  · subst i; rw [Function.update_self, fill, ite_eq_left ha, Function.update_self]
  · rw [Function.update_of_ne h, fill, fill, Function.update_of_ne h]

theorem focus_freeze {a} (ha : a ≤ F.mask) (y) (b : Cases β ρ) (θ) :
    Clocks.focus a ((F.freeze y).slice b) θ =
    Clocks.focus a (y.slice F.b) (F.fill θ) := by
  funext ⟨u, x⟩
  change y.slice F.b (F.fill _, x) = _
  rw [F.fill_update ha]
  rfl

theorem before_freeze {u} (hu : IsLowerSet u) (h : u ⊆ Iic F.mask) (y) :
    Sheet.before u (F.freeze y) = F.freeze (Sheet.before u y) := by
  funext b ⟨θ, v, x⟩
  change Clocks.before u _ (θ, v, x) =
    Clocks.before u _ (F.fill θ, F.b.2, x)
  induction u, hu using Clocks.cutInduction generalizing θ with
  | empty =>
    rw [Clocks.before_empty, Clocks.before_empty]
    rfl
  | step a ih =>
    rw [Clocks.before_Iic, Clocks.before_Iic]
    apply Clock.mean_congr
    intro z
    change Clocks.before _ _ (Function.update θ a z, _) = _
    rw [ih (Iio_subset_Iic_self.trans h), F.fill_update (h self_mem_Iic)]
    rfl

def freezeSite (z : Site t.key ρ) : Site t.key ρ :=
  (F.fill z.1, F.b.2, z.2.2)

theorem lifts_freezeSite : Lifts F.freezeSite :=
  (LiftsOn.pi (by
    intro c
    unfold fill
    by_cases h : c ≤ F.mask
    · simp only [ite_eq_left h]
      exact LiftsOn.id.fst.apply c
    · simp only [ite_eq_right h]
      exact .const _
  )).pair ((LiftsOn.const _).pair LiftsOn.id.snd.snd)

theorem hol_freezeSite {U} : Hol F.freezeSite U :=
  (hol_pi_iff.mpr (by
    intro c
    unfold fill
    by_cases h : c ≤ F.mask
    · simp only [ite_eq_left h]
      exact Hol.id.fst.apply c
    · simp only [ite_eq_right h]
      exact .const _
  )).pair ((Hol.const _).pair Hol.id.snd.snd)

theorem maps_freezeSite {w z} : MapsTo F.freezeSite (disc w z) (disc w (F.freezeSite z)) := by
  intro v hv
  change High w (v - z) at hv
  change High w (F.fill v.1 - F.fill z.1, F.b.2 - F.b.2, _)
  refine High.pair (high_pi_iff.mpr ?_) (.pair (sub_self F.b.2 ▸ High.zero) hv.snd.snd)
  intro c
  rw [Pi.sub_apply]
  unfold fill
  split
  · exact hv.fst.apply c
  · rw [sub_self]
    exact High.zero

def cost := 10 * F.w

namespace Play
variable {F} (h : F.Play)
include h

theorem stage : F.H.Stage (t.cut ∅) (F.G ∅) :=
  h.played.chain.stage isLowerSet_empty

theorem one : F.small 0 1 := ⟨_, h.stage.sound.one, rfl⟩

theorem wpos : 0 < F.w :=
  h.played.chain.ok.w_pos.trans_le h.plan.vac

theorem le_cost : F.w ≤ F.cost := by
  unfold cost
  linarith only [h.wpos]

theorem uniform {n f} (hn : n ∈ F.τ.D) (hf : F.small n f) (b) :
    UniformZ F.cost (f b) := by
  obtain ⟨y, hy, rfl⟩ := hf
  have k := h.stage.vigil.uniform (h.plan.through hn) hy F.b.1
  refine ⟨k.lifts.comp F.lifts_freezeSite (mapsTo_univ ..), fun z => ?_⟩
  have r := (k.hol (F.freezeSite z)).comp F.hol_freezeSite F.maps_freezeSite
  exact r.mono (disc_anti (h.plan.vac.trans h.le_cost))

theorem broad : Lucid.Broad F.τ.D F.small :=
  ⟨_, fun _ hn _ hf => h.uniform hn hf⟩

theorem master [ScopeTheory] [LucidTheory] [Finite ρ]
    {A : Ether β ρ} {Y : Panel β ρ → Port} {δ}
    (fluid : A.Fluid) (covers : A.Covers Y F.cost)
    (wide : ∀ b, Avg.Wide F.cost (Y b)) (hδ : 0 < δ) (hle : δ ≤ F.cost) :
    (frame A F.τ.D F.small Y F.cost δ).Master := by
  have room := Lucid.room_of (Ω := Y) (fun _ hn _ hf => h.uniform hn hf)
  refine ScopeTheory.master fluid h.broad covers room wide hδ hle
    h.plan.balanced.down h.one ?_ ?_
  · rintro n m hn _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y * z, h.stage.sound.mul (h.plan.through hn) hy hz, rfl⟩
  · rintro n hn _ ⟨y, hy, rfl⟩ j
    exact ⟨_, h.stage.sound.dx (h.plan.through hn) hy j, rfl⟩

variable [Score.Theory] [Finite σ] [Finite ρ]

theorem link : Link F.H.D ∅ univ (F.G ∅) (F.G univ) := by
  simpa only [Tune.cut_empty, Tune.cut_univ] using
    h.played.chain.guided.link isLowerSet_empty isLowerSet_univ (empty_subset _)

theorem before {n y u} (hu : IsLowerSet u)
    (hn : n ∈ F.H.D) (hy : F.G ∅ n y) :
    F.G ∅ n (Sheet.before u y) :=
  h.link.before hu (empty_subset _) (subset_univ _) hn hy

theorem before_small {n y u} (hu : IsLowerSet u) (hum : u ⊆ Iic F.mask)
    (hn : n ∈ F.τ.D) (hy : F.small n y) :
    F.small n (Sheet.before u y) := by
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨_, h.before hu (h.plan.through hn) hy, F.before_freeze hu hum _⟩

theorem stock {a} (ha : a ≤ F.mask) :
    Focus.Stock F.τ.D F.small a (fun _ => F.p) where
  zero_mem := h.plan.balanced.down.zero
  one := h.one
  sub := by
    rintro n _ _ hn ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨_, (h.stage.sound.stable (h.plan.through hn)).sub hy hz, rfl⟩
  before := h.before_small (isLowerSet_Iio _)
    (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr ha))
  mean := h.before_small (isLowerSet_Iic _) (Iic_subset_Iic.mpr ha)
  nominal i j := by
    refine ⟨_, h.link.lift h.stage.sound.down.zero (h.played.allowed.head.ok i j), ?_⟩
    funext b z
    change F.g _ _ _ = F.lead _ _ _
    rw [h.lead]
  broad := h.broad

/-- For a single-note observable in the image, we can take the
preimage to be single-note too. -/
theorem only {a} (ha : a ≤ F.mask) {n f}
    (hn : n ∈ F.τ.D) (hf : F.small n f) (ho : ∀ b, Clocks.Only a (f b)) :
    ∃ y, F.G ∅ n y ∧ (∀ b, Clocks.Only a (y b)) ∧ f = F.freeze y := by
  obtain ⟨y, hy, rfl⟩ := hf
  let u := Iio a
  let v := Iic a
  have hu : IsLowerSet u := isLowerSet_Iio _
  have hv : IsLowerSet v := isLowerSet_Iic _
  have vm : v ⊆ Iic F.mask := Iic_subset_Iic.mpr ha
  have hm := h.plan.through hn
  refine ⟨_, (h.stage.sound.stable hm).sub
    (h.before hu hm hy) (h.before hv hm hy), ?_, ?_⟩
  · intro b
    rw [Pi.sub_apply, Sheet.before, Sheet.before, ← Clocks.proj_eq]
    exact Clocks.only_proj ..
  · change _ = F.freeze (Sheet.before u y) - F.freeze (Sheet.before v y)
    rw [← F.before_freeze hu (Iio_subset_Iic_self.trans vm), ← F.before_freeze hv vm]
    funext b
    rw [Pi.sub_apply, Sheet.before, Sheet.before, ← Clocks.proj_eq]
    exact (Clocks.proj_eq_iff.mpr (ho b)).symm

/-- Freeze a focus. Both microscope coefficient bounds and
grammar/tint facts will now be available for use in the studio. -/
theorem focus {a kind} (ha : a ≤ F.mask) (hv : F.visible a kind) :
    ∃ f, Focus.Tint F.τ.D F.small a f ∧ ∀ b θ,
      let pilot := (F.L a).pilot F.b (F.fill θ)
      (f b θ).Align F.key F.p kind F.ct ∧
      pilot.device = (f b θ).device F.key F.p kind ∧
      pilot.guard = (f b θ).guard F.key F.p kind := by
  obtain ⟨f, tint, hgood⟩ := hv
  refine ⟨fun _ θ => f F.b (F.fill θ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ θ θ' ht
    apply tint.stable
    intro c hc
    unfold fill
    split
    · exact ht c hc
    · rfl
  · intro _ e
    apply (tint.lifts F.b.1 e).comp
      (f := fun p : Clock (t.key a) × Site t.key ρ => (p.1, F.freezeSite p.2))
    · exact LiftsOn.id.fst.pair (F.lifts_freezeSite.comp LiftsOn.id.snd (mapsTo_univ ..))
    · exact fun _ hp => hp
  · intro n y hn hy' ho' b θ
    obtain ⟨y, hy, ho, rfl⟩ := h.only ha hn hy' ho'
    rw [F.focus_freeze ha]
    exact tint.fine (h.plan.through hn) hy ho _ _
  · intro n y hn hy' ho' e
    obtain ⟨y, hy, ho, rfl⟩ := h.only ha hn hy' ho'
    refine ⟨_, tint.paint (h.plan.through hn) hy ho e, ?_⟩
    funext b ⟨θ, v, x⟩
    change Scope.paint ((f F.b (F.fill θ)).μ e)
      (Clocks.focus a ((F.freeze y).slice (b, v)) θ) (θ a, x) =
      Scope.paint ((f F.b (F.fill θ)).μ e)
      (Clocks.focus a (y.slice F.b) (F.fill θ)) (F.fill θ a, x)
    rw [F.focus_freeze ha, show F.fill θ a = θ a from ite_eq_left ha]
  · intro b θ
    have eq : F.tile (F.fill θ) = F.ct :=
      h.tile _ fun c hc => ite_eq_right (not_le.mpr hc)
    rw [← eq]
    exact hgood _ _

end Play

/-! ## Preparing to rerun the solve

In the large chamber we will rerun just two steps: the hard and
mask axes. We take as input the Hamiltonian of the original
formal metric, at the chosen case and settings of the slow clocks.
We run with a crude pricing, largely just retaining book values of
each metric input, not trying to identify or give sharp bounds for
any nonlinear (e.g., quadratic) gains here.
-/

theorem weather : F.p.Weather F.key F.g := by
  unfold g
  constructor
  all_goals intros; rw [sub_self]; exact Price.zero

def tariff : Avg.PayScale σ where
  degrees := F.τ.D
  fee := F.price
  w := F.cost
  reserve := F.τ.reserve - 100 * F.w

/-- Data for one aperture solve. -/
structure Room (β ρ : Type) where
  S : Focus.Studio
  A : Ether β ρ
  I : OH
  δ : ℝ

variable (R : Room β ρ)

def stage :=
  Lucid.frame R.A F.τ.D F.small (fun _ => R.S.Ω) F.cost R.δ

structure Open : Prop where
  pos : 0 < R.δ
  cheap : R.δ ≤ F.cost
  valid : R.S.Valid F.key F.p F.ct R.δ
  fluid : R.A.Fluid
  hol : ∀ c, R.A c → ∀ b r, Hol (Backdrop.slice c b) (R.S.stratum r)
  fee : R.A (fun _ z => R.I z.2)
  inverse : ∀ z ∈ R.S.Ω, R.I z = ((R.S.height z)⁻¹ : K)

def q : OH := Score.Q F.g

namespace Play
variable {F} (h : F.Play)
include h

theorem bg (x) : Logic.Background F.H.w (F.g x) := by
  rw [← h.lead]
  exact h.played.allowed.head.vac _ _

theorem low_det (x) : Low F.H.w (F.g x).det :=
  fun hx => (h.bg x).lower (High.re hx)

theorem inverse (x) : Price (-4 * F.w) (F.g x)⁻¹ := by
  refine ((h.bg x).price.matrix_invZ (h.low_det x)).mono ?_
  rw [Fintype.card_fin, Nat.cast_ofNat]
  linarith only [h.plan.vac]

theorem fits : F.tariff.Fits F.τ.D F.cost where
  down := h.plan.balanced.down
  subset := Subset.rfl
  cost := le_rfl
  reserve := by
    change 100 * (10 * F.w) ≤ _
    linarith only [show F.tariff.reserve = F.τ.reserve - 100 * F.w from rfl,
      h.wpos, h.plan.reserve]
  split := by
    intro m n hm hn hu
    simp only [tariff, price]
    linarith only [h.plan.balanced.add hu hm hn]

theorem uniform_g : UniformZ F.H.w F.g := by
  rw [← h.lead]
  let z : K4 → Site t.key ρ := fun x => (0, F.b.2, x)
  have hz : Lifts z := (LiftsOn.const _).pair ((LiftsOn.const _).pair LiftsOn.id)
  have he {U} : Hol z U := (Hol.const _).pair ((Hol.const _).pair Hol.id)
  have hz' (x) : MapsTo z (disc F.H.w x) (disc F.H.w (z x)) := by
    intro y hy
    change High F.H.w (0 - 0, F.b.2 - F.b.2, y - x)
    rw [sub_self, sub_self]
    exact High.zero.pair (High.zero.pair hy)
  have u (i j) : UniformZ F.H.w (fun x => F.lead x i j) := by
    have scale := (h.played.chain.stage isLowerSet_univ).vigil.uniform
      h.stage.sound.down.zero (h.played.allowed.head.ok i j) F.b.1
    exact ⟨scale.lifts.comp hz (mapsTo_univ ..),
      fun x => (scale.hol _).comp he (hz' x)⟩
  exact ⟨LiftsOn.matrix fun i j => (u i j).lifts,
    fun x _ ha hm i j => (u i j).hol x ha hm⟩

theorem width : F.key.w 500000 ≤ F.cost :=
  (F.key.mono (by decide : 500000 ≤ 900000)).trans (h.fee.trans h.le_cost)

variable {R} (r : F.Open R)
include r

theorem momentum (z) (hz : z ∈ R.S.Ω) : Price (-F.w) z.2 :=
  (r.valid.momentum z hz).mono (neg_le_neg ((F.key.mono (by decide)).trans h.fee))

theorem prepared [ScopeTheory] [LucidTheory] [Finite ρ] :
    (F.stage R).Master := by
  refine h.master r.fluid ?_ ?_ r.pos r.cheap
  · intro c hc b z hz
    obtain ⟨p, hp⟩ := between (r.valid.price z hz) (r.valid.low z hz)
    exact (r.hol c hc b p).mono
      ((disc_anti h.width).trans (r.valid.wide_stratum p z ⟨hz, hp⟩))
  · intro _ z hz
    exact (disc_anti h.width).trans (r.valid.wide z hz)

end Play

variable [Finite σ]

/-- Replay starts with the full principal Hamiltonian of the
formal metric. -/
def coeff :=
  Logic.upper (F.score.fabric F.ink)

def start : Cases β ρ → Series σ (GO t.key) :=
  fun _ => ⟨fun n z => form (F.coeff n (F.fill z.1, z.2.1)) z.2.2⟩

theorem ham_empty (n b θ x) :
    F.ham ∅ n (F.fill θ, x) = F.start b n (θ, x) := by
  rw [ham, Score.ham_empty]
  rfl

namespace Play
variable {F} (h : F.Play)
include h

theorem coeff_zero (z) : F.coeff 0 z = (F.g z.2)⁻¹ := by
  have e : F.score.fabric F.ink 0 z = F.g z.2 := by
    rw [Score.fabric_zero, ← h.lead]
    rfl
  rw [coeff, Logic.upper_zero, e]
  rw [e]
  exact (h.low_det _).ne_zero

variable [Score.PriceTheory] [Finite ρ]

theorem coeff_pay {n} (hn : n ∈ F.τ.D) (hn0 : n ≠ 0) :
    Price (F.τ.p n + -(30 * F.w)) (F.coeff n) :=
  h.played.upper_cost h.plan h.funds hn hn0

theorem coeff_bound {n} (hn : n ∈ F.τ.D) :
    ∃ p, ∀ z, Price p (F.coeff n z) := by
  by_cases hn0 : n = 0
  · exact ⟨_, fun _ => hn0 ▸ h.coeff_zero _ ▸ h.inverse _⟩
  · exact ⟨_, (h.coeff_pay hn hn0).apply⟩

theorem coeff_small {n} (hn : n ∈ F.τ.D) (i j) :
    F.small n (fun _ z => F.coeff n (F.fill z.1, z.2.2) i j) :=
  ⟨_, h.played.upper_ok (h.plan.through hn) i j, rfl⟩

end Play

theorem form_price {a b} {m : KM} {p : K4} (hm : Price a m) (hp : Price b p) :
    Price (a + b + b) (form m p) :=
  Price.sum fun i _ => Price.sum fun j _ =>
    ((hm.entry i j).mul (hp.apply i).ofK).mul (hp.apply j).ofK

theorem form_scale (m : KM) (p : K4) (c : K) :
    form m (c • p) = c ^ 2 • form m p := by
  unfold form
  simp only [Finset.smul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [KC.ofK_mul, KC.ofK_mul, KC.smul_def, KC.ofK_pow]
  ring

namespace Play
variable {F R} (h : F.Play) (r : F.Open R)
include h r

theorem pay [Score.PriceTheory] [Finite ρ] (b) :
    F.tariff.Pays (Avg.over R.S.Ω) (F.start b) := by
  intro n hn hn0 z hz
  refine (form_price ((h.coeff_pay hn hn0).apply _) (h.momentum r _ hz)).mono ?_
  change F.τ.p n - 100 * F.w ≤ _
  linarith only [h.wpos]

theorem start [ScopeTheory] [LucidTheory] [Score.PriceTheory] [Finite ρ] :
    (F.stage R).Start (fun _ => F.q) F.start where
  ok n hn := by
    have master := h.prepared r
    obtain ⟨p, hp⟩ := h.coeff_bound hn
    let X := Cases β ρ → GO t.key
    let ok (n) (x : X) := (F.stage R).G n x
    let u (i) : X := fun _ z => (z.2.2 i : KC)
    let v (i j) : X := fun _ z => F.coeff n (F.fill z.1, z.2.1) i j
    have momentum (i) : ok 0 (u i) :=
      tint.of_backdrop r.fluid h.one (r.fluid.momentum i)
        (fun _ _ _ => rfl) (fun _ _ hz => ((h.momentum r _ hz).apply i).ofK)
    have metric (i j) : ok n (v i j) :=
      let ham := h.coeff_small hn i j
      tint.of_record r.fluid ham (fun b => (h.uniform hn ham b).lifts)
        (fun _ _ _ => rfl) (fun _ _ _ => (hp _).entry i j)
    have mul {x} (hx : ok n x) (i) : ok n (x * u i) :=
      add_zero n ▸ master.mul ((add_zero n).symm ▸ hn) hx (momentum i)
    have sum {f : Fin 4 → X} (hf : ∀ i, ok n (f i)) : ok n (∑ i, f i) :=
      Finset.sum_induction _ _ (fun _ _ => master.add hn) (master.zero hn) (fun i _ => hf i)
    have eq : (fun b => F.start b n) = ∑ i, ∑ j, v i j * u i * u j := by
      funext b z
      simp only [X, GO, Finset.sum_apply]
      rfl
    rw [eq]
    exact sum (fun i => sum fun j => mul (mul (metric i j) i) j)
  lead _ z _ := by
    change form (F.coeff 0 _) _ = _
    rw [h.coeff_zero]
    rfl
  price _ z hz := by
    refine (form_price (h.inverse _) (h.momentum r _ hz)).mono ?_
    change -(10 * F.w) ≤ _
    linarith only [h.wpos]

end Play

/-! ## Rerunning and uniqueness

For the rerun on the chosen two axes, use shutter identically 1
and a new angular denominator (via studio height). Crucially
neither change prevents comparing outputs on overlap (near lamp
points). We have uniqueness there from a common solver equation
and guard contraction. We can use the **ordinary** contraction,
even on these little overlaps, in particular because admission of
the new generators can be converted to ordinary admission there.
-/

def Room.iris : Pen.Iris :=
  R.S.iris R.I

structure Overlap (U : Port) : Prop where
  wide : Avg.Wide (F.key.w 60000) U
  sub : U ⊆ F.Y
  cut : ∀ z ∈ U, F.p.glass.χH z = 1
  through : ∃ h, U ⊆ R.S.stratum h

-- Ordinary sessions may use the full downset.

def Ordinary {i : Type} [Finite i] (f : Focus i) (kind : Which) :=
  (f.device F.key F.p kind).Session (σ := σ) F.H.D F.Y F.H.ow F.H.gain
    (f.guard F.key F.p kind F.Y) F.q

def Aperture {i : Type} [Finite i] (f : Focus i) (kind : Which) :=
  (f.dev F.p kind R.iris).Session (σ := σ) F.τ.D R.S.Ω F.cost R.δ
    (f.watch R.iris R.S.Ω) F.q

namespace Play
variable {F R} (h : F.Play)
include h

theorem ordinary [Score.Theory] [Avg.SolverTheory] [Finite ρ]
    {a : t.Note} {kind} {f : Focus (t.key a)} {θ}
    (hd : ((F.L a).pilot F.b θ).device = f.device F.key F.p kind)
    (hg : ((F.L a).pilot F.b θ).guard = f.guard F.key F.p kind) :
    F.Ordinary f kind (Avg.focusS a (F.ham (Iio a)) θ) := by
  unfold Ordinary q
  rw [← hd, ← hg, ← h.lead]
  have k := h.played.correct
  exact (k.armed.average k.start).session F.b a θ

theorem overlap [Avg.SolverTheory] [FocusTheory] {i : Type} [Finite i]
    {f : Focus i} {kind} {U : Port} {H H'}
    (ha : f.Align F.key F.p kind F.ct) (hm : kind ≠ .tile) (u : F.Overlap R U)
    (s : F.Ordinary f kind H) (s' : F.Aperture R f kind H')
    (same : ∀ n ∈ F.τ.D, EqOn (H n) (H' n) (Avg.over U)) :
    ∀ n ∈ F.τ.D, EqOn ((f.device F.key F.p kind).turn H n)
      ((f.dev F.p kind R.iris).turn H' n) U := by
  have wide {w} (hw : F.key.w 60000 ≤ w) : Avg.Wide w U :=
    fun _ hz => (disc_anti hw).trans (u.wide _ hz)
  have um : Avg.Wide (kind.width F.key) U := wide (by
    rw [Which.width, ite_eq_right hm]
    exact F.key.mono (by decide))
  have secure := FocusTheory.secures ⟨_, h.illum.mono u.sub⟩ um F.weather
    (fun x => (h.bg x).symmetric) ⟨_, h.uniform_g⟩ ha
  have sub : U ⊆ R.S.Ω := by
    obtain ⟨_, up⟩ := u.through
    exact fun _ hz => (up hz).1
  unfold Ordinary at s
  unfold Aperture at s'
  have eq := s.equation.restrict h.plan.through u.sub
  have cut (z) (hz : z ∈ U) : F.p.cut kind z = 1 := by
    rw [Snap.cut, ite_eq_right hm]
    rw [u.cut z hz, KC.ofK_one]

  refine (eq.unique (s'.equation.restrict Subset.rfl sub) h.plan.balanced.down
    (wide (F.key.mono (by decide))) (F.key.pos _) secure
    (s.lead.mono (preimage_mono u.sub)) (fun _ => cut _) (fun _ _ _ _ => rfl) same ?_ ?_).turn
  · intro ℓ n hn
    exact Focus.admit_guard_mono (s.gen.admitG _ _ (h.plan.through hn)) u.sub
  · intro ℓ n hn
    exact Focus.Studio.admit_guard u.through cut
      (Focus.admit_mono (s'.gen.admitG _ _ hn) sub)

end Play

/-- Ray covariance where both points are in the chamber. -/
def Room.Homogeneous (f : OH) : Prop :=
  ∀ (x p : K4) (c : K), c ≠ 0 →
    (x, p) ∈ R.S.Ω → (x, c • p) ∈ R.S.Ω → f (x, c • p) = c ^ 2 • f (x, p)

/-- The dilation lemma, to be proved from rotation theory. -/
def Covariant : Prop :=
  ∀ {i : Type} [Finite i] {f : Focus i} {kind H}, F.Aperture R f kind H →
    (∀ n ∈ F.τ.D, ∀ t, R.Homogeneous (fun z => H n (t, z))) →
    ∀ n ∈ F.τ.D, R.Homogeneous ((f.dev F.p kind R.iris).turn H n)

/-- Invariant as we advance through the hard-mask solve
in the studio. -/
structure Replay (u : Set t.Note) (H : Cases β ρ → Series σ (GO t.key)) : Prop where
  start : (F.stage R).Start (fun _ => F.q) H
  free : ∀ b n, Clocks.Free u (H b n)
  pay (b) : F.tariff.Pays (Avg.over R.S.Ω) (H b)
  ray : ∀ n ∈ F.τ.D, ∀ b θ, R.Homogeneous (fun z => H b n (θ, z))
  eq {U} : F.Overlap R U → ∀ n ∈ F.τ.D, ∀ b θ z, z ∈ U →
    F.ham u n (F.fill θ, z) = H b n (θ, z)

namespace Play
variable {F R} [Finite ρ] [ScopeTheory] [LucidTheory]
variable (h : F.Play) (r : F.Open R)
include h r

theorem beginReplay [PriceTheory] : F.Replay R ∅ F.start where
  start := h.start r
  free _ _ := Clocks.free_empty
  pay := h.pay r
  ray _ _ _ _ _ _ _ _ _ _ := form_scale ..
  eq _ n _ b θ z _ := F.ham_empty n b θ z

variable [Score.Theory] [Avg.SolverTheory] [FocusTheory]

theorem step (cv : F.Covariant R) {a kind}
    (ha : a ≤ F.mask) (hv : F.visible a kind) (hm : kind ≠ .tile)
    {H} (p : F.Replay R (Iio a) H) :
    ∃ H', F.Replay R (Iic a) H' := by
  obtain ⟨f, tint, good⟩ := h.focus ha hv
  have axis := r.valid.axis (h.fee.trans h.le_cost) (h.stock ha) r.fluid
    r.hol r.fee r.inverse hm tint (fun b θ => (good b θ).1)
  have solved := axis.average_at (h.prepared r) p.start p.free
  refine ⟨_, solved.turn, solved.free, ?_, ?_, ?_⟩
  · intro b n hn h0 z hz
    have paid := (solved.session b z.1).pay h.fits ((p.pay b).focus a z.1)
    exact paid.turn n hn h0 z.2 hz
  · intro n hn b θ
    exact cv (solved.session b θ) (fun n hn t => p.ray n hn b (Function.update θ a t)) n hn
  · intro U u n hn b θ z hz
    obtain ⟨align, hd, hg⟩ := good b θ
    have sa := h.ordinary hd hg
    have eq := h.overlap align hm u sa (solved.session b θ)

    rw [ham, Score.ham_Iic]
    have dev : (F.score.pipe a (F.fill θ)).device = _ := hd
    rw [dev]
    refine eq ?_ n hn hz
    intro n hn y hy
    change F.ham (Iio a) n (Function.update (F.fill θ) a y.1, y.2) = _
    rw [← F.fill_update ha]
    exact p.eq u n hn b _ _ hy

theorem replay [PriceTheory] (cv : F.Covariant R) :
    ∃ H, F.Replay R (Iic F.mask) H := by
  have hard : F.hard < F.mask := show F.hard ∈ Iio F.mask from h.second.symm ▸ self_mem_Iic
  obtain ⟨H, k⟩ := h.step r cv hard.le h.hard (by decide)
    (by rw [h.first]; exact h.beginReplay r)
  rw [← h.second] at k
  exact h.step r cv le_rfl h.mask (by decide) k

end Play

end Film

/-! ## Extraction -/

/-- One scale in `Wide`. -/
def Extends (L : K) (f : KnotFrame) (ok : Set K4) (w δ : ℝ) (Y : K4 → KC) : Prop :=
  ∃ U : KnotFrame.Y → KC,
    LiftsOn U (angles δ) ∧ Hol U (angles δ) ∧ PriceOn (angles δ) w U ∧
    ∀ u ∈ ok, f.quad u = 0 → f.amp u ≠ 0 → f.screenArg L u ∈ angles δ →
      Y u = (f.factor u) ^ 2 • U (f.screenArg L u)

theorem wide_of {L f ok w Y} {p : ℝ} (hp : 0 < p)
    (h : ∀ δ, 0 < δ → δ ≤ p → Extends L f ok w δ Y) :
    Wide L f ok w Y := by
  constructor
  intro δ hδ
  obtain ⟨U, lift, hol, price, eq⟩ := h (min δ p) (lt_min hδ hp) (min_le_right ..)
  have sub : angles δ ⊆ angles (min δ p) := fun x hz =>
    (show Price δ x from hz).mono (min_le_left ..)
  exact ⟨U, lift.mono sub, hol.mono sub, price.subset sub,
    fun u hu hq ha hz => eq u hu hq ha (sub hz)⟩

theorem Extends.sub {L f ok w δ Y Z}
    (h : Extends L f ok w δ Y) (k : Extends L f ok w δ Z) :
    Extends L f ok w δ (fun u => Y u - Z u) := by
  obtain ⟨U, l, h, p, e⟩ := h
  obtain ⟨V, l', h', p', e'⟩ := k
  refine ⟨U - V, l.sub l', h.sub h', p.sub p', ?_⟩
  intro u hu q a z
  dsimp only
  rw [e u hu q a z, e' u hu q a z, Pi.sub_apply, smul_sub]

namespace Film

variable (F : Film s t σ β ρ)
variable (R : Room β ρ)

structure Access (x : K4) (f : KnotFrame) : Prop where
  valid : f.Valid F.r.b
  scale : F.p.scale ≠ 0
  entry : R.S.Entry F.key F.p x f F.Y R.δ

def send (f : KnotFrame) (z : KnotFrame.Y) :=
  f.send (F.p.scale • z)

def slit (x : K4) (f : KnotFrame) :=
  F.p.lamp F.key F.Y x f

namespace Access
variable {F R} {x : K4} {f : KnotFrame}
variable (h : F.Access R x f)
include h

theorem hol : Hol (F.send f) univ :=
  h.valid.send_hol.comp ((Hol.const _).smul Hol.id) (mapsTo_univ ..)

theorem decode {u} (q : f.quad u = 0) (a : f.amp u ≠ 0) :
    u = f.factor u • F.send f (f.screenArg F.p.scale u) := by
  rw [send, KnotFrame.screenArg, smul_inv_smul₀ h.scale]
  exact h.valid.null_eq q a

theorem overlap {u} (hu : u ∈ F.slit x f) :
    ∃ U, (x, u) ∈ U ∧ F.Overlap R U ∧ (x, u) ∈ R.S.Ω := by
  obtain ⟨sub, cut, v, str⟩ := h.entry.overlap u hu
  refine ⟨_, mem_disc_self, ⟨fun _ hz => disc_subset hz, sub, cut, ⟨v, str⟩⟩, ?_⟩
  exact (str mem_disc_self).1

theorem mem {z} (hz : z ∈ angles R.δ) : (x, F.send f z) ∈ R.S.Ω :=
  (h.entry.knots _ hz).1

theorem points : ∃ p, MapsTo (fun z => (x, F.send f z)) (angles R.δ) (R.S.stratum p) := by
  obtain ⟨p, hp⟩ := between h.valid.rho h.valid.rho_low
  refine ⟨p, fun z hz => ⟨h.mem hz, ?_⟩⟩
  change ExactPrice p (R.S.height (x, f.send _))
  rw [(h.entry.knots _ hz).2]
  exact hp

end Access

variable {F R} {x : K4} {f : KnotFrame} {n : MI σ}
variable [Finite σ] [Finite ρ] [ArcTheory]

theorem Replay.ham [LucidTheory]
    {u H} (g : F.Replay R u H) (r : F.Open R) (a : F.Access R x f)
    (hn : n ∈ F.τ.D) (hn0 : n ≠ 0) :
    Extends F.p.scale f (F.slit x f) (F.price n) R.δ
      (fun p => F.ham u n (F.θ, x, p)) := by
  let Y p := H F.b n (F.θ, x, p)
  have ok : tint R.A (F.small n) (fun _ => R.S.Ω) (fun b => H b n) := g.start.ok n hn
  refine ⟨fun z => Y (F.send f z), ?_, ?_, ?_, ?_⟩
  · exact (ok.lifts F.b.1).comp
      ((LiftsOn.const F.θ).pair ((LiftsOn.const F.b.2).pair ((LiftsOn.const x).pair
        (a.hol.lifts_univ.mono (subset_univ _))))) (fun _ hz => a.mem hz)
  · intro z arc path
    obtain ⟨p, through⟩ := a.points
    have curve := (Arc.const x).pair (a.hol arc (mapsTo_univ ..))
    exact ok.arc (b := F.b.1) ((Arc.const F.θ).pair ((Arc.const F.b.2).pair curve))
      (fun _ ht => a.mem (path ht))
      (fun c hc => r.hol c hc F.b p curve (through.comp path))
      (fun y _ => Arc.const (y F.b.1 (F.θ, F.b.2, x)))
  · intro z hz
    exact g.pay F.b n hn hn0 (F.θ, x, F.send f z) (a.mem hz)

  · intro p hp q amp z
    obtain ⟨_, mem, u, here⟩ := a.overlap hp
    have agree := g.eq u n hn F.b F.θ _ mem
    rw [F.fill_self] at agree
    have eq := a.decode q amp
    have ne : f.factor p ≠ 0 := div_ne_zero amp a.valid.rho_low.ne_zero
    exact agree.trans ((congrArg Y eq).trans (g.ray n hn F.b F.θ
      x _ _ ne (a.mem z) (by rw [← eq]; exact here)))

theorem Replay.trailing [LucidTheory] [PriceTheory] {u H}
    (g : F.Replay R u H) (hu : IsLowerSet u)
    (h : F.Play) (r : F.Open R) (a : F.Access R x f)
    (hn : n ∈ F.τ.D) (hn0 : n ≠ 0) :
    Extends F.p.scale f (F.slit x f) (F.price n) R.δ
      (fun p => F.trailing u n (F.θ, x, p)) := by
  let m := -(F.lead x)⁻¹ * F.score.h F.ink u n (F.θ, x) * (F.lead x)⁻¹
  change Extends _ _ _ _ _ (fun p => F.ham u n (F.θ, x, p) - form m p)
  refine (g.ham r a hn hn0).sub ?_
  let Y z := form m (F.send f z)
  have hol : Hol Y univ := by
    have t (i) : Hol (fun z => ((F.send f z i) : KC)) univ :=
      fun _ arc path => (a.hol.apply i arc path).ofK
    exact Hol.sum fun i _ => Hol.sum fun j _ => ((Hol.const _).mul (t i)).mul (t j)
  refine ⟨Y, hol.lifts_univ.mono (subset_univ _), hol.mono (subset_univ _), ?_, ?_⟩

  · have inv : Price (-4 * F.w) (F.lead x)⁻¹ := h.lead.symm ▸ h.inverse x
    have mid := ((h.played.cost h.plan h.funds hn hn0).h hu).apply (F.θ, x)
    have mat := (inv.neg.matMul mid).matMul inv
    intro z hz
    refine (form_price mat (h.momentum r _ (a.mem hz))).mono ?_
    unfold price
    linarith only [h.wpos]
  · intro p _ q amp _
    exact (congrArg (form m) (a.decode q amp)).trans (form_scale ..)

/-- Wide by angles individually. The room can depend on the
pose and scale. -/
theorem Play.angular
    [LucidTheory] [ScopeTheory] [PriceTheory] [Score.Theory]
    [FocusTheory] [Avg.SolverTheory]
    (h : F.Play)
    (access : ∀ δ, 0 < δ → δ ≤ F.key.w 0 →
      ∃ R, R.δ = δ ∧ F.Open R ∧ F.Access R x f ∧ F.Covariant R)
    (hn : n ∈ F.τ.D) (hn0 : n ≠ 0) :
    F.Angular f x n := by
  constructor
  · refine wide_of (F.key.pos 0) ?_
    intro δ pos le
    obtain ⟨R, rfl, r, a, c⟩ := access δ pos le
    obtain ⟨_, g⟩ := h.replay r c
    exact g.ham r a hn hn0
  · refine wide_of (F.key.pos 0) ?_
    intro δ pos le
    obtain ⟨R, rfl, r, a, c⟩ := access δ pos le
    obtain ⟨_, g⟩ := h.replay r c
    exact g.trailing (isLowerSet_Iic _) h r a hn hn0

end Film

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule
