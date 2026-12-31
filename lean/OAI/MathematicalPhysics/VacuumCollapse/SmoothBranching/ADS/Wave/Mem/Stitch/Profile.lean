module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Lane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad

/-!
# Profile kernel

ADS hmem. The profile kernel at a pair of angles, with a
regularization. This takes two frequencies and transverse states,
and returns the energy-weighted classical kernel product adjusted
(if necessary) for a persistent-crossing potential.

We justify angular changes on patch scale, with losses as specified
by the danger weight. Analyticity in frequencies is also important:
we can freeze angle denominators because they don't depend on
frequency.

* `Chip`: frequency and two states, on a ruling.
* `kernel`: profile kernel at two chips.
* Analyticity, prices and shift estimate.
* `tableClip` approximation of the global table, analytic along voyages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

/-! ## Chips -/

abbrev State := Y → KC

structure Chip where
  L : Line
  f : K
  u : State
  v : State

namespace Chip

structure Good (x : Chip) (m : ℝ) : Prop where
  valid : x.L.Valid
  freq : Freq m x.f
  ub : Band m x.u
  vb : Band m x.v

structure Stock (x : Chip) (m : ℝ) : Prop extends x.Good m where
  up : Price (-m) x.u
  vp : Price (-m) x.v

/-- A family on a fixed line. -/
structure Book (m : ℝ) {I R : Type} [Reps I R] (x : I → Chip) (U : Set I) : Prop where
  good (i : I) : i ∈ U → (x i).Good m
  fixed : ∃ L, ∀ i, (x i).L = L
  f : LiftsOn (fun i => (x i).f) U
  u : LiftsOn (fun z => (x z.1).u z.2) (U ×ˢ Set.univ)
  v : LiftsOn (fun z => (x z.1).v z.2) (U ×ˢ Set.univ)

structure Path (m : ℝ) (x : K → Chip) : Prop where
  good (t : K) : t ∈ delta → (x t).Good m
  radius : Arc (fun t => (x t).L.β)
  f : Arc (fun t => (x t).f)
  u : Arc (fun t => (x t).u)
  v : Arc (fun t => (x t).v)
  radius_inc (t : K) : t ∈ delta → High (100*m) ((x t).L.β-(x 0).L.β)
  freq_inc (t : K) : t ∈ delta → High (100*m) ((x t).f-(x 0).f)

variable (x : Chip)

def D : K := K.sqrt (|x.L.β| * x.f)
def width : K := |x.L.β| / x.D

def std (w : State) : State := K.sqrt x.f • qDil x.D w

def bright := x.std x.u
def dark := x.std x.v

def energy : KC := kip2 x.dark x.bright

def feed (y : Chip) (θ : K) : State :=
  logTrap x.width y.width (x.L.σ * θ/2) y.bright y.dark x.bright

def pit (y : Chip) (θ : K) : KC := kip2 x.dark (x.feed y θ)

def tuning (f : K) : Chip := { x with f }

def stain (a b : KC) : Chip := { x with u := a • x.u, v := b • x.v }

end Chip

/-! ## Kernel -/

def Trapped (k : Fabric) (x y : Chip) : Prop := k = .flat ∧ Opp x.L y.L

open Classical in
def harm (k : Fabric) (x y : Chip) (θ : K) : KC :=
  if Trapped k x y then (1-K.cos θ) • x.pit y θ else 0

def kernel (k : Fabric) (ε ℓ : K) (x y : Chip) (θ : K) : KC :=
  coast k ε ℓ x.L y.L θ • (x.energy*y.energy) - harm k x y θ

/-! ### Homogeneity -/

namespace Chip

variable (x : Chip)

theorem stain_bright (a b : KC) : (x.stain a b).bright = a • x.bright := by
  show K.sqrt x.f • qDil x.D (a • x.u) = _
  rw [qDil_smul,smul_comm]
  rfl

theorem stain_dark (a b : KC) : (x.stain a b).dark = b • x.dark := by
  show K.sqrt x.f • qDil x.D (b • x.v) = _
  rw [qDil_smul,smul_comm]
  rfl

theorem stain_energy (a b : KC) : (x.stain a b).energy = a * conj b * x.energy := by
  rw [energy,stain_dark,stain_bright,kip2_smul_right,kip2_smul_left,← mul_assoc]
  rfl

theorem stain_pit (y : Chip) (a b c d : KC) (θ : K) :
    (x.stain a b).pit (y.stain c d) θ = a * conj b * (c * conj d) * x.pit y θ := by
  rw [pit,feed,stain_bright,stain_bright,stain_dark,stain_dark,← logTrapβ_nil,
    logTrapβ_smul_u,logTrapβ_smul_w,logTrapβ_smul_v,
    kip2_smul_right,kip2_smul_left,kip2_smul_right,kip2_smul_right]
  simp only [← mul_assoc]
  rfl

end Chip

theorem stain_kernel (k : Fabric) (ε ℓ : K) (x y : Chip) (θ : K) (a b c d : KC) :
    kernel k ε ℓ (x.stain a b) (y.stain c d) θ =
      a * conj b * (c * conj d) * kernel k ε ℓ x y θ := by
  rw [kernel,kernel,Chip.stain_energy,Chip.stain_energy,mul_mul_mul_comm _ x.energy,
    mul_sub,mul_smul_comm]
  suffices harm k (x.stain a b) (y.stain c d) θ =
      a * conj b * (c * conj d) * harm k x y θ from by rw [this]; rfl
  rw [harm,harm,Chip.stain_pit]
  by_cases h : Trapped k x y
  · rw [ite_eq_left h, ite_eq_left (show Trapped k (x.stain a b) (y.stain c d) from h),mul_smul_comm]
  · rw [ite_eq_right h, ite_eq_right (show ¬ Trapped k (x.stain a b) (y.stain c d) from h),mul_zero]

/-! ## Good chips -/

namespace Chip
namespace Good

variable {x y : Chip} (h : x.Good m)
include h

theorem nonneg : 0 ≤ m := by zprice [h.freq.price,h.freq.low]

theorem mono {n : ℝ} (d : m ≤ n) : x.Good n :=
  ⟨h.valid,h.freq.mono d,h.ub.mono d d,h.vb.mono d d⟩

theorem D_freq : Freq m x.D := by
  unfold D
  constructor <;> zprice +sign [h.valid.radius,h.freq.price,h.freq.low,h.freq.pos]

theorem width_freq : Freq m x.width := by
  unfold width
  constructor <;> zprice +sign [h.valid.radius,h.D_freq.price,h.D_freq.low,h.D_freq.pos]

theorem ratio (g : y.Good m) : Price (2*m-4*m) (x.width/y.width) := by
  zprice [h.width_freq.price,g.width_freq.low]

theorem tuning {f : K} (d : High m (f - x.f)) : (x.tuning f).Good m := by
  refine ⟨h.valid,?_,h.ub,h.vb⟩
  change Freq m f
  constructor <;> zprice +sign [d,h.freq.price,h.freq.low,h.freq.pos]

variable [QuadTheory]

theorem energy_eq : x.energy = x.f • kip2 x.v x.u := by
  rw [energy,dark,bright,std,std,kip2_real_left,kip2_real_right,
    kip2_qDil h.vb.softZ h.ub.softZ h.D_freq.low.ne_zero,smul_smul,← sq,
    K.sq_sqrt h.freq.pos.le]

theorem std_band {w : State} (hw : Band m w) : Band (2*m) (x.std w) := by
  rw [std,two_mul]
  exact (band_qDil hw h.D_freq.price h.D_freq.low).const_smul (K.sqrt x.f)

theorem bright_band : Band (2*m) x.bright := h.std_band h.ub

theorem dark_band : Band (2*m) x.dark := h.std_band h.vb

theorem feed_band (g : y.Good m) (θ : K) : Band (4*m) (x.feed y θ) :=
  have d : 2*m ≤ 4*m := by price [h.nonneg]
  band_logTrapβ g.bright_band g.dark_band (h.bright_band.mono d d)
    (by price [h.nonneg]) (by price [h.nonneg]) h.width_freq.low.ne_zero
    g.width_freq.low.ne_zero (h.ratio g) [] _

theorem feed_per (g : y.Good m) : PeriodicAngle (x.feed y) := by
  intro θ n hn
  have d : IntK (x.L.σ*n) := by
    unfold Line.σ
    have e := h.valid.radius.ne_zero
    rcases lt_or_gt_of_ne e with q|q
    · rw [abs_of_neg q,div_neg,div_self e,neg_one_mul]
      exact hn.neg
    · rw [abs_of_pos q,div_self e,one_mul]
      exact hn
  unfold feed
  rw [show x.L.σ * (θ+2*K.pi*n)/2 = x.L.σ * θ/2 + K.pi * (x.L.σ * n) by ring]
  exact periodic_logTrapβ g.bright_band.softZ g.dark_band.softZ h.bright_band.softZ
    h.width_freq.low.ne_zero g.width_freq.low.ne_zero [] _ d

theorem pit_per (g : y.Good m) : PeriodicAngle (x.pit y) :=
  (h.feed_per g).post (kip2 x.dark)

theorem harm_per (g : y.Good m) (k : Fabric) : PeriodicAngle (harm k x y) := by
  unfold harm
  by_cases t : Trapped k x y
  · simp only [ite_eq_left t]; exact ((PeriodicAngle.const _).sub .cos).smul (h.pit_per g)
  · simp only [ite_eq_right t]; exact .const _

theorem kernel_per [CLogTheory] (g : y.Good m) (k : Fabric) (ε ℓ : K) :
    PeriodicAngle (kernel k ε ℓ x y) :=
  ((coast_per k ε ℓ _ _).smul (.const _)).sub (h.harm_per g k)

end Good

namespace Stock

variable {x y : Chip} (h : x.Stock m)
include h

theorem mono {n : ℝ} (d : m ≤ n) : x.Stock n :=
  ⟨h.toGood.mono d,h.up.mono (neg_le_neg d),h.vp.mono (neg_le_neg d)⟩

theorem tuning {f : K} (d : High m (f-x.f)) : (x.tuning f).Stock m :=
  ⟨h.toGood.tuning d,h.up,h.vp⟩

variable [Rack] [QuadTheory]

private theorem std_price {w : State} (hw : Band m w) (d : Price (-m) w) :
    Price (-(5*m)) (knorm2 (x.std w)) := by
  have e := h.toGood.D_freq
  have v : Price (-(3*m)) (x.std w) := by
    unfold std
    exact (h.freq.price.sqrt.smul (price_qDil d e.low)).mono (by price [h.toGood.nonneg])
  refine ((h.toGood.std_band hw).price_knorm2 v).mono ?_
  have s : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card ((i : Fin 2) × Unit) = 2
    simp
  rw [s]; norm_num; price []

theorem energy_price : Price (-(10*m)) x.energy :=
  ((h.toGood.dark_band.softZ.integrableZ).price_kip2
    h.toGood.bright_band.softZ.integrableZ
    (h.std_price h.vb h.vp) (h.std_price h.ub h.up)).mono (by price [])

theorem pit_price (g : y.Stock m) (θ : K) : Price (-(20*m)) (x.pit y θ) :=
  (h.toGood.dark_band.softZ.integrableZ.price_kip2
    (h.toGood.feed_band g.toGood θ).softZ.integrableZ
    (h.std_price h.vb h.vp)
    (price_knorm2_logTrap g.toGood.bright_band.softZ g.toGood.dark_band.softZ
      h.toGood.bright_band.softZ h.toGood.width_freq.low.ne_zero g.toGood.width_freq.low.ne_zero
      (g.std_price g.ub g.up) (g.std_price g.vb g.vp) (h.std_price h.ub h.up) _)).mono
    (by price [])

theorem harm_price (g : y.Stock m) (k : Fabric) (θ : K) :
    Price (-(20*m)) (harm k x y θ) := by
  unfold harm
  split
  · zprice [Price.cos θ,h.pit_price g θ]
  · zprice []

theorem kernel_price [CLogTheory] (g : y.Stock m) (k : Fabric) (ε ℓ θ : K) :
    Price (-(20*m)) (kernel k ε ℓ x y θ) := by
  unfold kernel
  zprice [h.energy_price,g.energy_price,h.harm_price g k θ,coast_price k ε ℓ x.L y.L θ]

end Stock

/-! ## Families -/

namespace Book

variable {I R : Type} [Reps I R] {x y : I → Chip} {U : Set I} (h : Book m x U)
include h

theorem comp {J S : Type} [Reps J S] {p : J → I} {V : Set J} (hp : LiftsOn p V)
    (d : Set.MapsTo p V U) : Book m (fun j => x (p j)) V :=
  let t : LiftsOn (fun z : J × Y => (p z.1,z.2)) (V ×ˢ Set.univ) :=
    (hp.comp (.fst .id) (fun _ hz => hz.1)).pair (.snd .id)
  { good := fun _ hi => h.good _ (d hi)
    fixed := let ⟨_,e⟩ := h.fixed; ⟨_,fun _ => e _⟩
    f := h.f.comp hp d
    u := h.u.comp t (fun _ hz => ⟨d hz.1,hz.2⟩)
    v := h.v.comp t (fun _ hz => ⟨d hz.1,hz.2⟩) }

theorem lifts_line {B S : Type} [Reps B S] (c : Line → B) :
    LiftsOn (fun i => c (x i).L) U := by
  obtain ⟨_,e⟩ := h.fixed
  simp only [e]
  exact .const _

theorem lifts_D : LiftsOn (fun i => (x i).D) U :=
  ((h.lifts_line (fun L => |L.β|)).mul h.f).sqrt

theorem lifts_width : LiftsOn (fun i => (x i).width) U :=
  (h.lifts_line (fun L => |L.β|)).div h.lifts_D
    (fun _ hi => (h.good _ hi).D_freq.low.ne_zero)

variable [QuadTheory]

theorem lifts_std {w : I → State} (hw : LiftsOn (Function.uncurry w) (U ×ˢ Set.univ)) :
    LiftsOn (fun z => (x z.1).std (w z.1) z.2) (U ×ˢ Set.univ) :=
  (h.f.sqrt.comp (.fst .id) (fun _ hz => hz.1)).smul
    (liftsOn_qDil h.lifts_D hw (fun _ hi => (h.good _ hi).D_freq.low.ne_zero))

theorem lifts_bright : LiftsOn (fun z => (x z.1).bright z.2) (U ×ˢ Set.univ) :=
  h.lifts_std (w := fun i => (x i).u) h.u

theorem lifts_dark : LiftsOn (fun z => (x z.1).dark z.2) (U ×ˢ Set.univ) :=
  h.lifts_std (w := fun i => (x i).v) h.v

theorem lifts_energy [Rack] : LiftsOn (fun i => (x i).energy) U :=
  liftsOn_kip2 h.lifts_dark h.lifts_bright
    (fun _ hi _ hx _ => (h.good _ hi).dark_band.support _ hx)

variable {θ : I → K}

theorem lifts_feed (g : Book m y U) (d : LiftsOn θ U) :
    LiftsOn (fun z => (x z.1).feed (y z.1) (θ z.1) z.2) (U ×ˢ Set.univ) :=
  liftsOn_logTrapβ g.lifts_bright g.lifts_dark h.lifts_bright
    h.lifts_width g.lifts_width
    (((h.lifts_line Line.σ).mul d).div (.const 2) (fun _ _ => two_ne_zero))
    (fun _ hi => (g.good _ hi).bright_band)
    (fun _ hi => (g.good _ hi).dark_band)
    (fun _ hi => (h.good _ hi).bright_band)
    (fun _ hi => (h.good _ hi).width_freq.low.ne_zero)
    (fun _ hi => (g.good _ hi).width_freq.low.ne_zero)
    (fun _ hi => (h.good _ hi).ratio (g.good _ hi)) []

variable [Rack]

theorem lifts_pit (g : Book m y U) (d : LiftsOn θ U) :
    LiftsOn (fun i => (x i).pit (y i) (θ i)) U :=
  liftsOn_kip2 h.lifts_dark (h.lifts_feed g d)
    (fun _ hi _ hx _ => (h.good _ hi).dark_band.support _ hx)

theorem lifts_harm (g : Book m y U) (d : LiftsOn θ U) (k : Fabric) :
    LiftsOn (fun i => harm k (x i) (y i) (θ i)) U := by
  obtain ⟨L,a⟩ := h.fixed
  obtain ⟨M,b⟩ := g.fixed
  have e i : Trapped k (x i) (y i) ↔ k = .flat ∧ Opp L M := by simp only [Trapped,a,b]
  unfold harm
  by_cases t : k = .flat ∧ Opp L M
  · simp only [ite_eq_left ((e _).mpr t)]; exact ((LiftsOn.const _).sub d.cos).smul (h.lifts_pit g d)
  · simp only [ite_eq_right ((e _).not.mpr t)]; exact .const _

theorem lifts_kernel [CLogTheory] (g : Book m y U) (d : LiftsOn θ U) (k : Fabric)
    {ε : K} (he : 0 < ε) (ℓ : K) :
    LiftsOn (fun i => kernel k ε ℓ (x i) (y i) (θ i)) U := by
  obtain ⟨L,a⟩ := h.fixed
  obtain ⟨M,b⟩ := g.fixed
  simp only [kernel,a,b]
  exact ((d.post (coast_lifts k he ℓ L M)).smul (h.lifts_energy.mul g.lifts_energy)).sub
    (h.lifts_harm g d k)

end Book

/-! ## Paths -/

namespace Path
variable {x y : K → Chip} (h : Path m x)
include h

theorem base : (x 0).Good m := h.good _ zero_mem_delta
theorem nonneg : 0 ≤ m := h.base.nonneg

private theorem abs_choice :
    (∀ t ∈ delta, |(x t).L.β| = (x t).L.β) ∨
      (∀ t ∈ delta, |(x t).L.β| = -(x t).L.β) := by
  have b := h.base.valid.radius
  rcases lt_or_gt_of_ne b.ne_zero with d|d
  · right
    exact fun t ht => abs_of_neg (by zprice +sign [b,d,h.radius_inc t ht,h.nonneg])
  · left
    exact fun t ht => abs_of_pos (by zprice +sign [b,d,h.radius_inc t ht,h.nonneg])

theorem sigma_eq {t : K} (ht : t ∈ delta) : (x t).L.σ = (x 0).L.σ := by
  unfold Line.σ
  rcases h.abs_choice with e|e <;>
    simp only [e t ht,e _ zero_mem_delta, div_neg, div_self (h.good _ ht).valid.radius.ne_zero,
      div_self h.base.valid.radius.ne_zero]

private theorem abs_arc : Arc (fun t => |(x t).L.β|) := by
  rcases h.abs_choice with e|e
  · exact h.radius.congr (fun _ ht => (e _ ht).symm)
  · exact h.radius.neg.congr (fun _ ht => (e _ ht).symm)

private theorem abs_inc {t : K} (ht : t ∈ delta) :
    High (100*m) (|(x t).L.β| - |(x 0).L.β|) :=
  (h.radius_inc _ ht).of_abs_le (abs_abs_sub_abs_le_abs_sub ..)

private theorem sq_inc {t : K} (ht : t ∈ delta) :
    High (99*m) (|(x t).L.β| * (x t).f - |(x 0).L.β| * (x 0).f) := by
  rw [show |(x t).L.β| * (x t).f - |(x 0).L.β| * (x 0).f = (|(x t).L.β| - |(x 0).L.β|) * (x t).f +
    |(x 0).L.β| * ((x t).f - (x 0).f) by ring]
  zprice [h.abs_inc ht,h.base.valid.radius,h.freq_inc t ht,(h.good t ht).freq.price,h.nonneg]

theorem D_inc {t : K} (ht : t ∈ delta) :
    High (98*m) ((x t).D - (x 0).D) := by
  have e : High (99*m) (((x t).D-(x 0).D)*((x t).D+(x 0).D)) := by
    rw [mul_comm (_ - _),← sq_sub_sq]
    unfold D
    rw [K.sq_sqrt (mul_nonneg (abs_nonneg _) (h.good _ ht).freq.pos.le),
      K.sq_sqrt (mul_nonneg (abs_nonneg _) h.base.freq.pos.le)]
    exact h.sq_inc ht
  zprice +sign [e,h.base.D_freq.low,h.base.D_freq.pos,(h.good _ ht).D_freq.pos]

theorem width_inc {t : K} (ht : t ∈ delta) :
    High (10*m) ((x t).width / (x 0).width - 1) := by
  have b := h.base.D_freq.low
  have d := (h.good _ ht).D_freq.low
  have w := h.base.width_freq.low
  have e : High (90*m) ((x t).width - (x 0).width) := by
    unfold width
    rw [div_sub_div _ _ d.ne_zero b.ne_zero]
    have aux (a b c d : K) : a*d-c*b = (a-b)*d-b*(c-d) := by ring
    rw [aux]
    zprice [b,d,h.abs_inc ht,h.D_inc ht,h.base.D_freq.price,h.base.valid.radius,h.nonneg]
  rw [div_sub_one w.ne_zero]
  zprice [w,e,h.nonneg]

variable [Rack]

theorem D_arc : Arc (fun t => (x t).D) :=
  (h.abs_arc.mul h.f).sqrt (p := m)
    (by zprice [h.base.freq.low,h.base.valid.radius])
    (fun _ ht => (h.sq_inc ht).price.mono (by price [h.nonneg]))

theorem width_arc : Arc (fun t => (x t).width) := by
  obtain ⟨p,e⟩ := exists_exact h.base.D_freq.low.ne_zero
  exact h.abs_arc.div h.D_arc (fun t ht => by
    zprice [e,h.base.D_freq.low,h.D_inc ht,h.nonneg]) e.low

variable [QuadTheory]

theorem std_arc {w : K → State} (a : Arc w) (d : ∀ t ∈ delta, Band m (w t)) :
    Arc (fun t => (x t).std (w t)) := by
  have f := h.f.sqrt h.base.freq.low
    (fun t ht => (h.freq_inc t ht).price.mono (by price [h.nonneg]))
  have c := arc_qDil h.D_arc a d (by price [h.nonneg]) (fun t ht => by
    rw [div_sub_one h.base.D_freq.low.ne_zero]
    zprice [h.base.D_freq.low,h.D_inc ht,h.nonneg])
  intro y
  exact f.smul (c y)

theorem bright_arc : Arc (fun t => (x t).bright) :=
  h.std_arc h.u (fun _ ht => (h.good _ ht).ub)

theorem dark_arc : Arc (fun t => (x t).dark) :=
  h.std_arc h.v (fun _ ht => (h.good _ ht).vb)

theorem energy_arc : Arc (fun t => (x t).energy) :=
  arc_kip2 h.dark_arc h.bright_arc
    (fun _ ht => (h.good _ ht).dark_band.softZ.integrableZ)
    (fun _ ht => (h.good _ ht).bright_band.softZ.integrableZ)

section

variable (g : Path m y) {θ : K → K} (a : Arc θ)
    (d : ∀ t ∈ delta, High (100*m) (θ t - θ 0))
include g a d

theorem feed_arc : Arc (fun t => (x t).feed (y t) (θ t)) := by
  have s : Arc (fun t => (x t).L.σ) :=
    (Arc.const _).congr (fun _ ht => (h.sigma_eq ht).symm)
  have q : 2*m ≤ 4*m := by price [h.nonneg]
  refine arc_logTrapβ g.bright_arc g.dark_arc h.bright_arc h.width_arc g.width_arc ?_
    (fun _ ht => (g.good _ ht).bright_band)
    (fun _ ht => (g.good _ ht).dark_band)
    (fun _ ht => (h.good _ ht).bright_band.mono q q)
    (by price [h.nonneg]) (by price [h.nonneg])
    (h.base.ratio g.base)
    (fun _ ht => (h.width_inc ht).mono (by price [h.nonneg]))
    (fun _ ht => (g.width_inc ht).mono (by price [g.nonneg])) ?_ []
  · simp only [div_eq_mul_inv]
    exact (s.mul a).mul (.const _)
  · intro t ht
    rw [h.sigma_eq ht, ← sub_div, ← mul_sub, max_eq_right q]
    unfold Line.σ
    zprice [d t ht,h.base.valid.radius,h.nonneg]

theorem pit_arc : Arc (fun t => (x t).pit (y t) (θ t)) :=
  arc_kip2 h.dark_arc (h.feed_arc g a d)
    (fun _ ht => (h.good _ ht).dark_band.softZ.integrableZ)
    (fun _ ht => ((h.good _ ht).feed_band (g.good _ ht) _).softZ.integrableZ)

theorem harm_arc (k : Fabric)
    (e : ∀ t ∈ delta, Opp (x t).L (y t).L ↔ Opp (x 0).L (y 0).L) :
    Arc (fun t => harm k (x t) (y t) (θ t)) := by
  have c t ht : Trapped k (x t) (y t) ↔ Trapped k (x 0) (y 0) :=
    and_congr_right (fun _ => e t ht)
  by_cases b : Trapped k (x 0) (y 0)
  · have ac := a.cos (fun t ht => (d t ht).price.mono (by price [h.nonneg]))
    exact (((Arc.const 1).sub ac).smul (h.pit_arc g a d)).congr
      fun t ht => (ite_eq_left ((c t ht).mpr b)).symm
  · exact (Arc.const 0).congr fun t ht => (ite_eq_right ((c t ht).not.mpr b)).symm

end

theorem kernel_arc (g : Path m y)
    (ex : ∀ t ∈ delta, (x t).L = (x 0).L)
    (ey : ∀ t ∈ delta, (y t).L = (y 0).L)
    (k : Fabric) (ε ℓ θ : K) :
    Arc (fun t => kernel k ε ℓ (x t) (y t) θ) := by
  have r := h.harm_arc g (.const θ) (fun _ _ => by zprice []) k
    (fun t ht => by rw [ex t ht,ey t ht])
  have c : Arc (fun t => coast k ε ℓ (x t).L (y t).L θ) :=
    (Arc.const (coast k ε ℓ (x 0).L (y 0).L θ)).congr fun t ht => by
      rw [ex t ht,ey t ht]
  exact (c.smul (h.energy_arc.mul g.energy_arc)).sub r

end Path

end Chip

/-! ## Shift estimate -/

theorem Chip.Good.tuning_path {x : Chip} (h : x.Good m) {f : K → K} (a : Arc f)
    (d : ∀ t ∈ delta, High (100*m) (f t - x.f)) :
    Chip.Path m (fun t => x.tuning (f t)) :=
  ⟨fun t ht => h.tuning ((d t ht).mono (by price [h.nonneg])),
    .const x.L.β,a,.const x.u,.const x.v,
    fun _ _ => by change High _ (x.L.β - x.L.β); zprice [],
    fun t ht => by
      change High _ (f t - f 0)
      rw [← sub_sub_sub_cancel_right (f t) (f 0) x.f]
      exact (d _ ht).sub (d _ zero_mem_delta)⟩

section

private def ramp (p : ℝ) (a b t : K) : K := a + (t/mon p)*(b-a)

private theorem ramp_begin (p : ℝ) (a b : K) : ramp p a b 0 = a := by
  simp [ramp]

private theorem ramp_end (p : ℝ) (a b : K) : ramp p a b (mon p) = b := by
  simp [ramp,(mon_pos p).ne']

private theorem ramp_arc (p : ℝ) (a b : K) : Arc (ramp p a b) := by
  unfold ramp
  simp only [div_eq_mul_inv]
  exact .add (.const _) (.mul (.mul .id (.const _)) (.const _))

private theorem ramp_inc {p : ℝ} {a b : K} (h : Price p (b-a)) (m : ℝ) :
    ∀ t ∈ delta, High (100*m) (ramp (p-100*m) a b t - a) := by
  intro t ht
  rw [ramp,add_sub_cancel_left]
  zprice [h, show High 0 t from ht]

variable [Rack] [CLogTheory] [QuadTheory]

/-- Changes of angle and both frequencies. -/
theorem kernel_shift (k : Fabric)
    {p : ℝ} {ε : K}
    (hm : 100*m < p) (he : 0 < ε) (hl : 0 < ℓ) (hp : Price p ℓ)
    {x y : Chip} (hx : x.Stock m) (hy : y.Stock m) (g : Gutters m x.L y.L)
    {a b : K} (ha : Price p (a-x.f)) (hb : Price p (b-y.f))
    {θ φ : K} (d : Price p (φ-θ)) :
    Price (p-120*m) ((warning ℓ x.L y.L θ)⁻¹ •
      (kernel k ε ℓ x y θ - kernel k ε ℓ (x.tuning a) (y.tuning b) φ)) := by
  have n := hx.toGood.nonneg
  have hot {a : K} : Hot (fun t => hot ℓ (t-a)) :=
    Hot.hit hl (hp.mono (by price [hm,n])) a
  have lw : Low 0 (warning ℓ x.L y.L θ) := ((hot.add hot).add hot).low θ
  let s := p-100*m
  let A := ramp s x.f a
  let B := ramp s y.f b
  let T := ramp s θ φ
  let X := fun t => x.tuning (A t)
  let Y := fun t => y.tuning (B t)
  have m100 : m ≤ 100*m := by price [n]
  have u t (ht : t ∈ delta) : (X t).Stock m := hx.tuning ((ramp_inc ha m t ht).mono m100)
  have v t (ht : t ∈ delta) : (Y t).Stock m := hy.tuning ((ramp_inc hb m t ht).mono m100)
  have ax : Chip.Path m X := hx.toGood.tuning_path (ramp_arc _ _ _) (ramp_inc ha m)
  have ay : Chip.Path m Y := hy.toGood.tuning_path (ramp_arc _ _ _) (ramp_inc hb m)
  let C := coast k ε ℓ x.L y.L
  have cp : Price 0 (C φ) := coast_price ..
  let f := fun t => C φ • ((X t).energy * (Y t).energy) - harm k (X t) (Y t) (T t)
  have arc : Arc f :=
    ((Arc.const _).smul (ax.energy_arc.mul ay.energy_arc)).sub
      (ax.harm_arc ay (ramp_arc _ _ _) (fun t ht => by
        rw [ramp_begin]
        exact ramp_inc d m t ht) k (fun _ _ => Iff.rfl))
  have pf t (ht : t ∈ delta) : Price (-(20*m)) (f t) := by
    unfold f
    zprice [cp,(u _ ht).energy_price,(v _ ht).energy_price,(u _ ht).harm_price (v _ ht) k (T t)]
  have m0 : mon s ∈ delta := show High 0 (mon s) by unfold s; zprice [hm]
  have df := arc.price_sub pf zero_mem_delta m0 (q := s) (by zprice [])
  have e : f (mon s) = kernel k ε ℓ (x.tuning a) (y.tuning b) φ := by
    simp only [f,X,Y,T,A,B,ramp_end]
    rfl
  have base : kernel k ε ℓ x y θ = (C θ - C φ) • (x.energy*y.energy) + f 0 := by
    simp only [f,X,Y,T,A,B,ramp_begin,sub_smul]
    exact (sub_add_sub_cancel _ _ _).symm
  have pc : Price (p-m) ((warning ℓ x.L y.L θ)⁻¹ * (C θ-C φ)) :=
    Coast.shift k hl hp he n hx.valid hy.valid g (by rw [← neg_sub]; exact d.neg) lw
  rw [base, ← e, add_sub_assoc, smul_add, smul_smul]
  have df' : Price (p-120*m) (f 0 - f (mon s)) := df.mono (by unfold s; price [])
  zprice [df',lw,n,pc,hx.energy_price,hy.energy_price]

end

end

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ε ℓ : K}

/-! ## Delays with a coefficient -/

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def delay (k : Fabric) (ℓ : K) (L M : Line) (a : K → A) (ψ : K) : A :=
  match k with
  | .flat => flatDelay ℓ L.shapeBowl M.shapeBowl a ψ
  | .through => thruDelay a ψ

def delayClip (k : Fabric) (ε ℓ : K) (L M : Line) (a : K → A) (ψ : K) : A :=
  ∫ᶻ t, coast k ε ℓ L M t • a (ψ-t) ∂circleZ

variable [CLogTheory] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem delay_approx {L M : Line} (hm : 0 ≤ m) (g : Gutters m L M) {p q : ℝ}
    {a : K → A} (ap : PeriodicAngle a) (al : Lifts a) (aq : Price q a)
    (he : 0 < ε) (hp : Price p ε) (k : Fabric) (ℓ ψ : K) :
    Price (p-m+q) (delay k ℓ L M a ψ - delayClip k ε ℓ L M a ψ) := by
  cases k
  · exact flatDelay_approx ap al aq he hp hm g ℓ ψ
  · exact (thruDelay_approx ap al aq he hp ψ).mono (by price [hm])

variable [Rack]

theorem lifts_delay {a : K → A} (al : Lifts a) (k : Fabric) (ℓ : K) (L M : Line) :
    Lifts (delay k ℓ L M a) := by
  have h : Lifts (hit a) := .integralZ_finite
    (((LiftsOn.const _).sub (LiftsOn.id.snd.cos)).smul
      ((LiftsOn.id.fst.sub (.snd .id)).post al))
  have l t : Lifts (hitLog t a) := lifts_hitLog ((LiftsOn.id.snd).post al) (.const _) .id
  cases k with
  | through => exact ((l _).sub (l _)).sub ((LiftsOn.const _).smul h)
  | flat =>
    refine ((l _).sub h).sub ?_
    by_cases o : L.shapeBowl.Opp M.shapeBowl
    · simp only [ite_eq_left o]; exact (LiftsOn.const _).smul h
    · simp only [ite_eq_right o]; exact (l _).add ((LiftsOn.const _).smul h)

theorem lifts_delayClip {a : K → A} (al : Lifts a) (he : 0 < ε) (k : Fabric) (ℓ : K) (L M : Line) :
    Lifts (delayClip k ε ℓ L M a) :=
  .integralZ_finite ((LiftsOn.id.snd.post (coast_lifts k he ℓ L M)).smul
    ((LiftsOn.id.fst.sub (.snd .id)).post al))

omit [CLogTheory] in
theorem circle_flip {f : K → A} (p : PeriodicAngle f) (h : Lifts f) (ψ : K) :
    (∫ᶻ t, f (ψ-t) ∂circleZ) = integralZ circleZ f := by
  simp only [sub_eq_add_neg,add_comm ψ]
  exact (circleZ_neg (p.translate ψ) ((LiftsOn.id.add (.const _)).post h)).trans
    (circleZ_translate ψ p h)

end

/-! ## Global chips -/

def frame (w : Wing) (ψ : K) : Chip :=
  ⟨w.L,w.ket.f ψ,w.u ψ,w.v ψ⟩

def charge (w : Wing) (ψ : K) : KC :=
  (frame w ψ).energy

section

variable {w : Wing} (h : w.Easy r m ℓ)
include h

theorem frame_stock (ψ : K) : (frame w ψ).Stock m :=
  ⟨⟨h.ketEasy.carrier.valid,h.ketEasy.carrier.freq _,
    h.ketEasy.web.band ψ,h.braEasy.web.band ψ⟩,
    h.ketEasy.amp ψ,h.braEasy.amp ψ⟩

theorem frame_book : Chip.Book m (frame w) Set.univ where
  good _ _ := (frame_stock h _).toGood
  fixed := ⟨w.L,fun _ => rfl⟩
  f := h.ketEasy.carrier.ribbon.lifts.div (.const _)
    (fun _ _ => h.ketEasy.carrier.valid.radius.ne_zero)
  u := h.ketEasy.web.lifts.restrict _
  v := h.braEasy.web.lifts.restrict _

theorem frame_bookOn {I R : Type} [Reps I R] {a : I → K} {U : Set I} (ha : LiftsOn a U) :
    Chip.Book m (fun i => frame w (a i)) U :=
  (frame_book h).comp ha (Set.mapsTo_univ ..)

theorem frame_per : PeriodicAngle (frame w) := by
  have t : PeriodicAngle w.g := h.ketEasy.carrier.ribbon.periodic
  have u : PeriodicAngle w.u := h.ketEasy.web.periodic
  have v : PeriodicAngle w.v := h.braEasy.web.periodic
  intro ψ k hk
  simp only [frame,Leaf.f,Wing.ket,t ψ hk,u ψ hk,v ψ hk]

theorem charge_per : PeriodicAngle (charge w) :=
  (frame_per h).post Chip.energy

variable [Rack] [QuadTheory]

theorem charge_lifts : Lifts (charge w) :=
  (frame_book h).lifts_energy

theorem charge_price : Price (-(10*m)) (charge w) :=
  fun _ => (frame_stock h _).energy_price

end

/-! ## Table using a clip -/

/-- Clipped profile integrand. -/
def fruit (k : Fabric) (ε ℓ : K) (x : Fold) (z : Spin) : KC :=
  kernel k ε ℓ (frame x.a z.1) (frame x.b z.2) (z.1-z.2)

def tableClip (k : Fabric) (ε ℓ : K) (x : Fold) : KC :=
  avg (fruit k ε ℓ x)

section

variable [Rack] [QuadTheory] {x : Fold} (h : x.Easy r m ℓ)
include h

theorem fruit_swirl [CLogTheory] (he : 0 < ε) (k : Fabric) :
    Swirl (fruit k ε ℓ x) where
  lifts := (frame_bookOn h.left (.fst .id)).lifts_kernel
    (frame_bookOn h.right (.snd .id)) (LiftsOn.id.fst.sub (.snd .id)) k he ℓ
  left β α _ hn := by
    simp only [fruit,frame_per h.left α hn,add_sub_right_comm α]
    exact ((frame_stock h.left α).toGood.kernel_per (frame_stock h.right β).toGood k ε ℓ) _ hn
  right α β _ hn := by
    simp only [fruit,frame_per h.right β hn,← sub_sub]
    exact ((frame_stock h.left α).toGood.kernel_per
      (frame_stock h.right β).toGood k ε ℓ).sub_period _ hn

private theorem eat (ψ : K) :
    kip2 (frame x.a ψ).dark
      (trap x.a.bowl x.b.bowl (x.b.bowl.std x.b.u) (x.b.bowl.std x.b.v)
        ψ (frame x.a ψ).bright) =
      ∫ᶻ t, (1-K.cos t) • (frame x.a ψ).pit (frame x.b (ψ-t)) t ∂circleZ := by
  let f := fun t => (1-K.cos t) • (frame x.a ψ).feed (frame x.b (ψ-t)) t
  have ag := (frame_stock h.left ψ).toGood
  have l : Lifts (Function.uncurry f) :=
    ((LiftsOn.const _).sub LiftsOn.id.fst.cos).smul
      (((frame_bookOn h.left (.const ψ)).lifts_feed
        (frame_bookOn h.right ((LiftsOn.const ψ).sub .id)) .id).mono
        (show Set.univ ⊆ Set.univ ×ˢ Set.univ by simp))
  have b t : Band (4*m) (f t) :=
    (ag.feed_band (frame_stock h.right (ψ-t)).toGood t).const_smul (1-K.cos t)
  change kip2 _ (fun y => ∫ᶻ t, f t y ∂circleZ) = _
  rw [kip2_integralZ ag.dark_band.lifts (l.restrict _)]
  · exact integralZ_congr' (fun _ _ => kip2_real_right ..)
  · refine (supportFamilyZ_of_phaseBand (fun t _ => b t)).uncurry ?_
    exact ⟨_, MeasureZ.Finite.compact_set, subset_rfl, fun _ _ _ hx _ => hx⟩

private theorem full_menu (k : Fabric) :
    x.table k ℓ = ∫ᶻ ψ, delay k ℓ x.a.L x.b.L (charge x.b) ψ * charge x.a ψ -
      (∫ᶻ t, harm k (frame x.a ψ) (frame x.b (ψ-t)) t ∂circleZ) ∂circleZ := by
  cases k with
  | through =>
    unfold Fold.table
    dsimp only
    rw [thruEntry]
    refine integralZ_congr' fun ψ _ => ?_
    simp only [harm, Trapped, reduceCtorEq, false_and, ↓reduceIte, integralZ_zero, sub_zero]
    exact kip2_smul_right ..
  | flat =>
    unfold Fold.table
    dsimp only
    rw [flatEntry]
    refine integralZ_congr' fun ψ _ => ?_
    rw [flatRate, kip2_sub_right, kip2_smul_right]
    congr 1
    split
    next o =>
      refine (eat h ψ).trans (integralZ_congr' fun _ _ => ?_)
      rw [harm,ite_eq_left ⟨rfl,o⟩]
    next n =>
      rw [kip2_zero_right]
      symm
      refine (integralZ_congr' ?_).trans (integralZ_zero _)
      intro t _
      rw [harm,ite_eq_right]
      exact fun o => n o.2

variable [CLogTheory]

private theorem clip_menu (he : 0 < ε) (k : Fabric) :
    tableClip k ε ℓ x =
      ∫ᶻ ψ, delayClip k ε ℓ x.a.L x.b.L (charge x.b) ψ * charge x.a ψ -
        (∫ᶻ t, harm k (frame x.a ψ) (frame x.b (ψ-t)) t ∂circleZ) ∂circleZ := by
  have fs := fruit_swirl h he k
  refine integralZ_congr' fun ψ _ => ?_
  refine (circle_flip (fs.right ψ) ((LiftsOn.pair (.const ψ) .id).post fs.lifts) ψ).symm.trans ?_
  rw [delayClip, ← integralZ_mul_const_c, ← integralZ_sub]
  refine integralZ_congr' fun t _ => ?_
  dsimp only [fruit,kernel]
  rw [sub_sub_cancel,mul_comm (frame x.a ψ).energy,← smul_mul_assoc]
  rfl

/-- The clip gives an arbitrarily good approximation.
Only circular log regularization is needed; the persistent
crossing contribution to the difference is zero. -/
theorem table_approx (he : 0 < ε) {p : ℝ} (hp : Price p ε) (k : Fabric) :
    Price (p - 20*m) (x.table k ℓ - tableClip k ε ℓ x) := by
  rw [full_menu h,clip_menu h he,← integralZ_sub]
  simp only [sub_sub_sub_cancel_right, ← sub_mul]
  have cl := charge_lifts h.right
  have mass : Price 0 circleZ.mass := by rw [circleZ_mass]; zprice []
  refine (price_integralZ_finite mass
    ((((lifts_delay cl _ _ _ _).sub (lifts_delayClip cl he _ _ _ _)).mul
      (charge_lifts h.left)).restrict _) ?_ (q := p-20*m)).mono (by rw [zero_add])
  intro ψ _
  exact ((delay_approx le_rfl
    (gutters h.geometry h.left.ketEasy.carrier.valid)
    (charge_per h.right) cl (charge_price h.right) he hp k ℓ ψ).mul
    (charge_price h.left ψ)).mono (by price [])

end

/-! ## Analyticity of the table -/

namespace Voyage

variable {x : K → Fold} (v : Voyage r m ℓ x)
include v

omit v in
private theorem frame_path [Rack] (l : Spool r m ℓ) {w : K → Wing}
    (hw : ∀ t ∈ delta, (w t).Easy r m ℓ)
    (a : Glides (glideCost m) (fun t => (w t).ket))
    (b : Glides (glideCost m) (fun t => (w t).bra))
    {φ : K → K} (h : Oar m w φ) :
    Chip.Path m (fun t => frame (w t) (φ t)) :=
  have p := l.oar_post hw a h
  have d : 100*m ≤ tick m 70 := by price [l.active]
  { good := fun _ ht => (frame_stock (hw _ ht) _).toGood
    radius := p.arc.1.2.2
    f := p.arc.2.2
    u := (LeafPath.u a.arc (φ 0)).congr (fun _ ht => (h.here ht).eq.2.1.symm)
    v := (LeafPath.u b.arc (φ 0)).congr (fun _ ht => (h.here ht).eq.2.2.symm)
    radius_inc := fun _ ht => (p.radius _ ht).mono d
    freq_inc := fun _ ht => (p.freq _ ht).mono d }

variable [Rack] [QuadTheory] [CLogTheory]

theorem tableClip_arc (he : 0 < ε) (k : Fabric) :
    Arc (fun t => tableClip k ε ℓ (x t)) := by
  have left := @frame_path _ _ _ _ _ v.spool _
    (fun _ ht => (v.easy _ ht).left) v.motion.aket v.motion.abra
  have right := @frame_path _ _ _ _ _ v.spool _
    (fun _ ht => (v.easy _ ht).right) v.motion.bket v.motion.bbra
  let B := fun t (z : Spin) =>
    reef k ε ℓ (x t).a.L (x t).b.L (z.1-z.2) • (charge (x t).a z.1 * charge (x t).b z.2)
  have s t (ht : t ∈ delta) : Swirl (B t) := by
    have a := (v.easy _ ht).left
    have b := (v.easy _ ht).right
    have p := reef_per k ε ℓ (x t).a.L (x t).b.L
    refine ⟨((LiftsOn.id.fst.sub (.snd .id)).post (reef_lifts k he ℓ _ _)).smul
      ((LiftsOn.id.fst.post (charge_lifts a)).mul (LiftsOn.id.snd.post (charge_lifts b))),
      ?_,?_⟩
    · intro β α n hn
      simp only [B,charge_per a α hn,add_sub_right_comm α,p _ hn]
    · intro α β n hn
      simp only [B,charge_per b β hn,← sub_sub,p.sub_period _ hn]
  have b : Arc (fun t => avg (B t)) := by
    obtain ⟨d,h⟩ := v.course
    exact avg_steer s d fun z => (v.reef_arc k (h z) he).smul
      ((left (h z).left).energy_arc.mul (right (h z).right).energy_arc)
  suffices f : Arc (fun t => avg (fun z => fruit k ε ℓ (x t) z - B t z)) from
    (f.add b).congr (fun _ _ => by simp only [avg_sub,sub_add_cancel,tableClip])
  refine avg_arc (fun t ht => (fruit_swirl (v.easy t ht) he k).lifts.sub (s t ht).lifts) ?_
  intro z
  have a := left (oar_const z.1)
  have b := right (oar_const z.2)
  refine (((Arc.const (shore k ε (z.1-z.2))).smul (a.energy_arc.mul b.energy_arc)).sub
    (a.harm_arc b (.const (z.1-z.2)) (fun _ _ => by zprice []) k (fun _ ht => v.opp ht))).congr
    fun t _ => ?_
  dsimp only [fruit,kernel]
  rw [coast_eq, add_smul, add_sub_right_comm]
  exact (add_sub_cancel_right _ (B t z)).symm

theorem table_arc (k : Fabric) : Arc (fun t => (x t).table k ℓ) := by
  refine arc_of_limZ (l := Filter.atTop)
    (Filter.Eventually.of_forall (fun p : ℝ => v.tableClip_arc (mon_pos p) k)) ?_
  intro t ht q
  refine (Filter.eventually_ge_atTop (q+20*m)).mono fun p hp => ?_
  simpa only [neg_sub] using
    ((table_approx (v.easy t ht) (mon_pos p) (ExactPrice.mon _).price k).mono
      (show q ≤ p-20*m by price [hp])).neg

end Voyage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
