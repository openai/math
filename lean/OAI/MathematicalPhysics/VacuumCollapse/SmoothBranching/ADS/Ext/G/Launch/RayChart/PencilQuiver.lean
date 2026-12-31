module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart.PencilFlight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The launching ODE in the strand palette

Reflecting proof (ADS ggeo, gend). Here we combine `Model` with
`Flight`:

* bundle the reference normals as a strand;
* estimate the Hamiltonian at each radius and show substitution
  (also for its state-gradient) preserves the palette;
* obtain characteristics from the wall by Picard iteration and get
  both chart directions on pulses;
* prove the contact identity and exact optical identities via the
  differential of the pencil.

For the screen metric estimates, see the next file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc Wave Wave.Pr Screen Screen.Pulse
open scoped Matrix FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Common hypotheses for this part of the pencil construction.

set_option linter.unusedSectionVars false
variable [DressBasic] [spoken : Spoke] [GlyphTheory] [Channel.Theory]
  [ArcTheory] [KmanTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [AxK.Theory]
include spoken

variable {σ : Bool} {x : K}

/-! ### Reference normal -/

def collar (σ : Bool) : Sheet (KV 4) :=
  fun z _ => normal (Shade.front z) (way σ)

lemma collar_eq (σ) (p : Page) (hx : x ∈ path) (n) :
    (collar σ)⌜p⌝ x n =
      -ktx (-1) ((stereo x * (face σ p.z).dx p.q p.θ x n) • n.val +
        (rt x)⁻¹ • KS2.grad ((face σ)⌜p⌝ x) n) := by
  rw [collar, normal, WGeo.Glass.conormal, (clean hx).radius]
  rfl

lemma collar_strand (σ) : Strand σ (collar σ) := by
  have f := Strand.face_field (σ := σ)
  have g : Strand σ (fun z q θ x n => KS2.grad (face σ z q θ x) n) :=
    (Strand.pi fun i => f.rot i).cross Strand.dir
  exact ((Strand.const _).event
    (((Strand.factor.mul f.dx).smul Strand.dir).add (Strand.radius_inv.smul g))).neg.congr
    fun z hz q hq θ x hx n => (collar_eq σ ⟨z, q, θ, hz, hq⟩ hx n).symm

lemma cross_dot (a b c : KV 3) : cross3 a b ⬝ᵥ c = a ⬝ᵥ cross3 b c := by
  simp [dotProduct, Fin.sum_univ_succ, cross3, arr3]
  ring

lemma grad_orth (f : KS2 → K) (n) : KS2.grad f n ⬝ᵥ n.val = 0 := by
  rw [KS2.grad, cross_dot, show cross3 n.val n.val = 0 by
    funext i; fin_cases i <;> simp [cross3, arr3, mul_comm], dotProduct_zero]

lemma grad_dot {f : KS2 → K} {r n} (h : Hol f (kBall r n)) (v) :
    KS2.grad f n ⬝ᵥ v = turn f n v := by
  rw [KS2.grad, cross_dot, dotProduct_comm]
  exact (hasDifZ_pull_ks2 h v).difZ.symm

lemma toSph_flip {y : KV 3} (hy : y ≠ 0) : KSph.toSph (-y) = -KSph.toSph y := by
  apply Subtype.ext
  apply smul_right_injective _ (KSph.krad_ne hy)
  beta_reduce
  change _ = _ • -(KSph.toSph y).val
  rw [smul_neg, KSph.krad_smul_toSph,
    show krad y = krad (-y) by rw [krad_def, krad_def, neg_dotProduct, dotProduct_neg, neg_neg],
    KSph.krad_smul_toSph]

lemma grad_flip {f : KS2 → K} {r} (h : ∀ n, Hol f (kBall r n))
    (e : ∀ n, f (-n) = f n) (n) : KS2.grad f (-n) = -(KS2.grad f n) := by
  have k v : KS2.grad f (-n) ⬝ᵥ (-v) = KS2.grad f n ⬝ᵥ v := by
    rw [grad_dot (h _), grad_dot (h _)]
    symm
    refine ((HasDifZ.id.neg.comp (h (-n)).pull_ksph_at).congr ?_).difZ
    filter_upwards [disc_mem_nhdsZ 0] with y hy
    rw [toSph_flip (by zprice [mem_disc.mp hy, KSph.exactPrice_val n]), e]
  funext i
  have d := k (Pi.single i 1)
  rw [dotProduct_neg, dotProduct_single, dotProduct_single, mul_one, mul_one] at d
  exact neg_eq_iff_eq_neg.mp d

lemma collar_flip (σ) (p : Page) (hx : x ∈ path) (n) :
    (collar σ)⌜p⌝ x (-n) = enlarge (-1) *ᵥ (collar σ)⌜p⌝ x n := by
  have even {x} (hx : x ∈ path) (n) : (face σ)⌜p⌝ x (-n) = (face σ)⌜p⌝ x n :=
    (Spoke.tablet p.vol).even _ p.θ hx n
  have d : (face σ p.z).dx p.q p.θ x (-n) = (face σ p.z).dx p.q p.θ x n :=
    difZ_congr ((path_mem_nhds hx).mono fun _ hy => even hy n) 1
  rw [collar_eq σ p hx, collar_eq σ p hx, Matrix.mulVec_neg, enlarge_ktx,
    grad_flip ((Strand.face_field.vista p.vol).angular _ p.price p.θ x hx) (even hx),
    d, show (-n).val = -n.val from rfl, Matrix.neg_mulVec, Matrix.one_mulVec,
    smul_neg, smul_neg, neg_add]

lemma enlarge_minus : enlarge (-1) = Lab.mirDisk := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [enlarge, Lab.mirDisk, ktx, Matrix.one_apply, Matrix.diagonal_apply]
  · exact (Fin.succ_ne_zero _).symm
  · split <;> simp

lemma stone_flip {z} (hz : Vol z) (θ) {t y} (hy : ktx t y ∈ moat) :
    stone z θ (ktx t (-y)) = spin (-1) (stone z θ (ktx t y)) := by
  rw [spin, enlarge_minus, show Lab.mirDiskᵀ = Lab.mirDisk from Matrix.diagonal_transpose _]
  exact (Spoke.tablet hz).invt _ t y hy

/-! ### Pointwise Hamiltonian -/

def bow (σ : Bool) (z : Dial) :=
  makeBow (stage (1+a₁) z) (Dress.g z) (way σ)

section

variable (σ) (p : Page) (hx : x ∈ path)
local notation "B" => (bow σ)⌜p⌝ x
include hx

lemma mirror : (B).Mirror where
  angle := collar_flip σ p hx
  metric n v _ := by
    let t (n : KS2) := (face σ)⌜p⌝ x n + pitch * (p.q + bridge * v)
    have e : t (-n) = t n :=
      congrArg (· + _) ((Spoke.tablet p.vol).even (way σ) p.θ hx n)
    change stone p.z p.θ (ktx (t (-n)) (rt x • -n.val)) = _
    rw [e, smul_neg]
    exact stone_flip p.vol p.θ (pack_moat σ true p.z (p.q + bridge * v) p.θ x n hx)

lemma tuned : (B).Tuned :=
  let ⟨_, k⟩ := armed p.vol (.top _)
  k.tuned hx fun t _ => (Spoke.tablet p.vol).symm p.θ
    (pack_moat σ true p.z (p.q + bridge * t.2.2) p.θ x (sight t) hx)

lemma muted {b} (hb : DialTier b p.z) (hf : x ∈ far (Shade.plan b)) :
    Muted (B).ham :=
  let ⟨_, k⟩ := armed p.vol hb
  k.muted (σ := way σ) (θ := p.θ) hf p.price (tuned σ p hx)

lemma gentle : Gentle Beacon.pilot Lens.tri (way σ) x (B).ham := by
  obtain ⟨_, k⟩ := armed p.vol (.top _)
  let eval (t : State) := (p.q + bridge * t.2.2, p.θ, x, sight t)
  refine k.gentle rfl (w₁.trans (by price [])) Spoke.worthy.toShape hx p.price
    (tuned σ p hx) ?_ ?_
  · have l : LiftsOn eval aboard :=
      ((LiftsOn.const _).add ((LiftsOn.const _).mul LiftsOn.id.snd.snd)).pair
        ((LiftsOn.const _).pair ((LiftsOn.const _).pair (liftsOn_toSph.comp
          LiftsOn.id.fst (fun _ ht => (Onboard.wide ht).ne_zero))))
    have d : Set.MapsTo eval aboard (onboard path) := fun _ ht =>
      ⟨page_price p.price (Onboard.price ht).2.2, hx⟩
    exact (tuned σ p hx).ham_lifts
      (((collar_strand σ).top p.vol).lifts.comp (f := eval) l d)
      ((Strand.top (stamp_inv σ) p.vol).lifts.comp (f := eval) l d)
  · intro t ht
    have l : Hol eval (disc (s 403) t) :=
      fun _ hf hm => ((Arc.const _).add ((Arc.const _).mul hf.snd.snd)).pair
        ((Arc.const _).pair ((Arc.const _).pair (sight_arc hf (fun _ h => ht.stay_small (hm h)))))
    have d : Set.MapsTo eval (disc (s 403) t)
        (kBall 0 p.q ×ˢ kBall 0 p.θ ×ˢ relBall (s 402) x ×ˢ kBall (s 402) (sight t)) := by
      intro y hy
      refine ⟨?_, mem_kBall, self_relBall, (sight_sub ht hy).mono (by price [])⟩
      show High 0 (p.q + bridge * y.2.2 - p.q)
      rw [add_sub_cancel_left]; zprice [bridge_price, (ht.stay_small hy).price.2.2]
    exact (tuned σ p hx).ham_hol ht
      ((((collar_strand σ).vista p.vol).hol _ p.price p.θ x hx _).comp (f := eval) l d)
      (((Strand.vista (stamp σ) p.vol).hol _ p.price p.θ x hx _).comp (f := eval) l d)

end

/-! ### Substitution in the Hamiltonian -/

lemma mulVec_strand {r c : ℕ} {g : Sheet (KMat r c)} {v : Sheet (KV c)}
    (hg : Strand σ g) (hv : Strand σ v) :
    Strand σ (fun z q θ x n => g z q θ x n *ᵥ v z q θ x n) :=
  Strand.pi fun i => (Strand.pi (fun j => hg.entry i j)).dot hv

lemma black_inv_strand : Strand σ (fun _ _ _ x _ => (black x)⁻¹) := by
  simp only [black, ← div_eq_mul_inv]
  exact Strand.simple fun _ hz _ hp => .lapse_inv (ok hz hp)

lemma delay_strand : Strand σ (fun _ _ _ x _ => delay (way σ) x) :=
  ((Strand.const _).mul Strand.factor).mul black_inv_strand

lemma cost_strand : Strand σ (fun _ _ _ x _ => cost x) := by
  simp only [cost, div_eq_mul_inv]
  exact (Strand.const _).mul Strand.sin_inv

lemma cost_inv_strand : Strand σ (fun _ _ _ x _ => (cost x)⁻¹) := by
  simp only [cost, inv_div]
  exact Strand.sin.div_const _

lemma root_strand {d : Sheet (KV 3)} {g : Sheet (KMat 4 4)} {u : Sheet (KV 4)}
    (hd : Strand σ d) (hg : Strand σ (fun z q θ x n => (g z q θ x n)⁻¹)) (hu : Strand σ u)
    (h : ∀ p : Page, ∀ x ∈ path, ∀ n,
      Trim 4000 (way σ) x (d⌜p⌝ x n) (g⌜p⌝ x n) (u⌜p⌝ x n)) :
    Strand σ (fun z q θ x n => root (way σ) x (d z q θ x n) (g z q θ x n) (u z q θ x n)) := by
  have ξ : Strand σ (fun z q θ x n => stick x (d z q θ x n)) :=
    Strand.factor.smul ((Strand.const _).event hd)
  have E := hu.dot (mulVec_strand hg hu)
  have R := hu.dot (mulVec_strand hg ξ)
  have D := ((R.pow 2).sub ((ξ.dot (mulVec_strand hg ξ)).mul E)).sqrt_one
    (p := 4000) (fun z hz q hq θ x hx n => (h ⟨z, q, θ, hz, hq⟩ x hx n).discr_one.diff) (by positivity)
  have e : ExactPrice 0 (-2 * (way σ).val) := by zprice [way_price σ]
  have V := (R.sub ((Strand.const (way σ).val).mul D)).inv_of_partner
    (Strand.const (-2 * (way σ).val)⁻¹) (p := 4000) (fun z hz q hq θ x hx n => by
      have a := ((h ⟨z, q, θ, hz, hq⟩ x hx n).denom.mul
        (Pair.same (show Price 0 (-2 * (way σ).val)⁻¹ by zprice [e]))).diff
      rwa [mul_inv_cancel₀ e.ne_zero] at a) (by positivity)
  simp only [root, fixup, div_eq_mul_inv]
  exact delay_strand.add ((E.mul V).mul cost_inv_strand)

/-- Displacement component. -/
def displacement (f : Sheet State) : Sheet (KV 3) :=
  fun z q θ x n => (f z q θ x n).1

def momentum (f : Sheet State) : Sheet (KV 3) :=
  fun z q θ x n => (f z q θ x n).2.1

def jogger (f : Sheet State) : Sheet K :=
  fun z q θ x n => bridge * (f z q θ x n).2.2

def initial (n : KS2) : State := (n.val, 0, 0)

/-- Absolute state. -/
def position (f : Sheet State) : Sheet State :=
  fun z q θ x n => (deviated (displacement f) z q θ x n, (f z q θ x n).2)

lemma position_eq (f : Sheet State) (z q θ x n) :
    position f z q θ x n = initial n + f z q θ x n :=
  Prod.ext rfl (zero_add _).symm

/-- Vector field on sheet quantities. -/
def field (σ : Bool) (f : Sheet State) : Sheet State :=
  fun z q θ x n => wind (bow σ z q θ x).ham (position f z q θ x n)

/-- Constraint set for the iteration. -/
structure Fit (σ : Bool) (f : Sheet State) : Prop where
  strand : Strand σ f
  pays : Pays 0 f
  glide : Glide 4000 f
  sway : Sway (displacement f)
  spin : Sway (momentum f)

namespace Fit

lemma zero : Fit σ 0 := ⟨Strand.const _, Pays.zero, Glide.zero, Sway.zero, Sway.zero⟩

lemma stable : Stable (Fit σ) := by
  intro f h
  refine ⟨Stable.strand.of_imp Fit.strand h, Stable.pays.of_imp Fit.pays h,
    Stable.glide.of_imp Fit.glide h, Stable.sway (fun r => ?_), Stable.sway (fun r => ?_)⟩
  · obtain ⟨_, k, d⟩ := h r
    exact ⟨_, k.sway, fun p x hx n => (d p x hx n).1⟩
  · obtain ⟨_, k, d⟩ := h r
    exact ⟨_, k.spin, fun p x hx n => (d p x hx n).2.1⟩

variable {f : Sheet State} (h : Fit σ f)
include h

lemma onboard (p : Page) (hx : x ∈ path) (n) : Onboard ((position f)⌜p⌝ x n) :=
  ⟨⟨(h.sway.unit p hx n).price, (h.pays p x hx n).2⟩, h.sway.unit p hx n⟩

lemma shift {v} (hv : Price (s 405) v) :
    Fit σ (fun z q θ x n => f z q θ x n + v) where
  strand := h.strand.add (Strand.const _)
  pays p x hx n := (h.pays p x hx n).add (hv.mono (by price []))
  glide p x hx _ _ _ hr hd := by rw [add_sub_add_right_eq_sub]; exact h.glide p x hx hr hd
  sway := h.sway.shift hv.1
  spin := h.spin.shift hv.2.1

lemma position_strand : Strand σ (position f) :=
  (Strand.dir.add h.strand.fst).pair h.strand.snd

lemma slip : Slip σ (jogger f) :=
  ⟨(Strand.const _).mul h.strand.snd.snd, fun p x hx n => by
    rw [jogger]; zprice [bridge_price, (h.pays p x hx n).2.2]⟩

lemma sight_strand : Strand σ (fun z q θ x n => (sight (position f z q θ x n)).val) :=
  h.sway.aim_strand h.strand.fst

lemma cov_strand : Strand σ (fun z q θ x n => (bow σ z q θ x).cov (position f z q θ x n)) :=
  h.sway.pull_angle h.strand.fst (collar_strand σ)

lemma inv_strand : Strand σ (fun z q θ x n => ((bow σ z q θ x).g (position f z q θ x n))⁻¹) := by
  have g : Strand σ (packed σ true (fun z θ y => (stone z θ y)⁻¹)) := stamp_inv σ
  exact h.sway.pull h.strand.fst g (Strand.pulse.add h.slip.strand) h.slip.rate (by price [])

lemma input_strand : Strand σ (fun z q θ x n => (bow σ z q θ x).input (position f z q θ x n)) := by
  have b := h.strand.snd.fst
  have d := h.sight_strand
  have ξ := Strand.factor.smul ((Strand.const 0).event d)
  have v := ((Strand.const (-charge)).mul Strand.factor).smul (b.sub ((b.dot d).smul d))
  exact (h.cov_strand.sub ((cost_strand.mul delay_strand).smul ξ)).add
    (cost_strand.smul ((Strand.const _).event v))

lemma ham_strand : Strand σ (fun z q θ x n => (bow σ z q θ x).ham (position f z q θ x n)) :=
  root_strand h.sight_strand h.inv_strand h.input_strand
    (fun p _ hx n => (tuned σ p hx).trim _ (h.onboard p hx n))

lemma ham_shift {v} (hv : Price (s 405) v) :
    Strand σ (fun z q θ x n => (bow σ z q θ x).ham (position f z q θ x n + v)) :=
  (h.shift hv).ham_strand.congr fun _ _ _ _ _ _ _ _ => by
    rw [position_eq, position_eq, add_assoc]

lemma grad_strand (v) :
    Strand σ (fun z q θ x n => difZ (bow σ z q θ x).ham (position f z q θ x n) v) := by
  refine Stable.strand (fun r => ?_)
  obtain ⟨d, hd, e⟩ := tiny_slope v (s 403) (s 405) 0 r
  refine ⟨_, (Strand.const d⁻¹).smul ((h.ham_shift hd.price).sub h.ham_strand),
    fun p _ hx n => ?_⟩
  exact (e ((gentle σ p hx).hol _ (h.onboard p hx n)) (fun _ hy =>
    (gentle σ p hx).price ((h.onboard p hx n).stay_small hy))).sub_symm

lemma field_strand : Strand σ (field σ f) := by
  have d : Strand σ (displacement (field σ f)) :=
    (Strand.const _).smul (Strand.pi fun _ => h.grad_strand _)
  have b := h.strand.snd.fst
  have k : Strand σ (momentum (field σ f)) :=
    ((Strand.const _).smul (Strand.pi fun _ => h.grad_strand _)).add
      ((h.grad_strand _).smul b)
  exact d.pair (k.pair (h.ham_strand.add ((Strand.const _).mul (b.dot d))))

/-! ### Estimates for iteration -/

lemma field_price (p : Page) (hx : x ∈ path) (n) :
    Price 4000 ((field σ f)⌜p⌝ x n).1 ∧ Price 4000 ((field σ f)⌜p⌝ x n).2.1 ∧
      Price 0 ((field σ f)⌜p⌝ x n).2.2 :=
  (gentle σ p hx).wind_price (h.onboard p hx n)

lemma field_pays : Pays 0 (field σ f) :=
  fun p _ hx n =>
    let ⟨a, b, c⟩ := h.field_price p hx n
    ⟨a.mono (by norm_num), b.mono (by norm_num), c⟩

lemma field_glide : Glide 4000 (field σ f) := by
  intro p x hx n n' r hr hd
  have e : Price r ((position f)⌜p⌝ x n' - (position f)⌜p⌝ x n) := by
    rw [position_eq, position_eq, add_sub_add_comm]
    exact Price.add ⟨hd, .sub .zero .zero⟩ ((h.glide p x hx hr hd).mono (by karith))
  exact (gentle σ p hx).lip (h.onboard p hx n') (h.onboard p hx n) (e.1.high hr) e

lemma field_still (p : Page) {b} (hb : DialTier b p.z) (hf : x ∈ far (Shade.plan b)) (n) :
    Price (s 405) ((field σ f)⌜p⌝ x n).1 ∧ Price (s 405) ((field σ f)⌜p⌝ x n).2.1 := by
  have hx := (ok p.vol hb).far_sub hf
  obtain ⟨a, b⟩ := (gentle σ p hx).wind_muted (muted σ p hx hb hf) (h.onboard p hx n)
  exact ⟨a.mono (by price []), b.mono (by price [])⟩

lemma field_yaw (p j : Page) (hx : x ∈ path) (φ) {n n' : KS2}
    (hd : Price (s 405) (n'.val - rotation φ *ᵥ n.val)) :
    Price (s 405) (((field σ f)⌜j⌝ x n').1 - rotation φ *ᵥ ((field σ f)⌜p⌝ x n).1) ∧
    Price (s 405) (((field σ f)⌜j⌝ x n').2.1 - rotation φ *ᵥ ((field σ f)⌜p⌝ x n).2.1) := by
  refine (gentle σ p hx).yaw (gentle σ j hx) φ (h.onboard p hx n)
    (h.onboard j hx n') ?_ (h.spin.yaw p j x hx φ hd)
  dsimp only [position, deviated]
  rw [Matrix.mulVec_add, add_sub_add_comm]
  exact hd.add (h.sway.yaw p j x hx φ hd)

lemma field_displacement : Rise (displacement (field σ f)) where
  pays p _ hx n := (h.field_price p hx n).1
  glide p x hx _ _ _ hr hd := (h.field_glide p x hx hr hd).1
  still p _ hb _ hf n := (h.field_still p hb hf n).1
  yaw p j _ hx φ _ _ hd := (h.field_yaw p j hx φ hd).1

lemma field_momentum : Rise (momentum (field σ f)) where
  pays p _ hx n := (h.field_price p hx n).2.1
  glide p x hx _ _ _ hr hd := (h.field_glide p x hx hr hd).2.1
  still p _ hb _ hf n := (h.field_still p hb hf n).2
  yaw p j _ hx φ _ _ hd := (h.field_yaw p j hx φ hd).2

lemma field_gain {g} (k : Fit σ g) {r} (d : Match r f g) :
    Match (r+1) (field σ f) (field σ g) := by
  intro p x hx n
  have e : Price r ((position f)⌜p⌝ x n - (position g)⌜p⌝ x n) := by
    rw [position_eq, position_eq, add_sub_add_left_eq_sub]
    exact d p x hx n
  refine ((gentle σ p hx).lip (h.onboard p hx n) (k.onboard p hx n) ?_ e).mono (by karith)
  exact ((h.sway.pair p hx n).trans (k.sway.pair p hx n).symm).diff.high (by positivity)

lemma step : Fit σ (evolve (field σ f)) := by
  have e := evolve_follows h.field_strand
  exact {
    strand := h.field_strand.primSin
    pays := e.pays h.field_pays
    glide := e.glide h.field_glide
    sway := (e.linear (.fst ..)).sway h.field_displacement
    spin := (e.linear ((LinearMap.fst ..).comp (.snd ..))).sway h.field_momentum
  }

end Fit

/-- Trajectory sheet for each leg, in relative state variables. -/
def traceSheet (σ : Bool) :=
  solveSheet (Fit σ) (fun f => evolve (field σ f))

lemma solver (σ) : Picard (Fit σ) (fun f => evolve (field σ f)) where
  zero := Fit.zero
  stable := Fit.stable
  price h := h.pays
  step h := h.step
  gain h k d := (evolve_follows h.field_strand).respects (evolve_follows k.field_strand)
    (h.field_gain k d)

lemma fit (σ) : Fit σ (traceSheet σ) := (solver σ).solves

/-- Euler derivative. -/
def force (σ : Bool) := field σ (traceSheet σ)

/-- Absolute trajectory. -/
def orbit (σ : Bool) := position (traceSheet σ)

/-- Chart data on this leg. -/
def atlas (σ : Bool) : Map σ := ⟨displacement (traceSheet σ), jogger (traceSheet σ)⟩

lemma follows (σ) : Follows (traceSheet σ) (force σ) := by
  intro p n
  have h := evolve_follows (fit σ).field_strand p n
  have eqn {x} (hx : x ∈ path) : (evolve (force σ))⌜p⌝ x n = (traceSheet σ)⌜p⌝ x n :=
    ((solver σ).eqn p hx n).symm
  exact {
    lifts := h.lifts.congr (fun _ hx => eqn hx)
    has hx := (h.has hx).congr ((path_mem_nhds hx).mono (fun _ hy => eqn hy))
    wall := (eqn (lane_wall w₀)).symm.trans h.wall
  }

section

variable (σ) (p : Page) (hx : x ∈ path) (n : KS2)

lemma runs : Run (fun x => (orbit σ)⌜p⌝ x n) (fun x => (force σ)⌜p⌝ x n) := by
  simp only [orbit, position_eq]
  have e := follows σ p n
  exact {
    lifts := (LiftsOn.const _).add e.lifts
    has hy := ((HasDifZ.const _).add (e.has hy)).congr_value (zero_add _)
  }

lemma orbit_wall : (orbit σ)⌜p⌝ wallAngle n = initial n := by
  rw [orbit, position_eq, (follows σ p n).wall, add_zero]

include hx

lemma onboard_orbit : Onboard ((orbit σ)⌜p⌝ x n) := (fit σ).onboard p hx n

lemma ham_regular : HolAt ((bow σ)⌜p⌝ x).ham ((orbit σ)⌜p⌝ x n) :=
  (gentle σ p hx).calm.regular (onboard_orbit σ p hx n)

lemma force_tangent : ((force σ)⌜p⌝ x n).1 ⬝ᵥ ((orbit σ)⌜p⌝ x n).1 = 0 :=
  (tuned σ p hx).wind_tangent (onboard_orbit σ p hx n) (ham_regular σ p hx n)

lemma orbit_unit : ((orbit σ)⌜p⌝ x n).1 ⬝ᵥ ((orbit σ)⌜p⌝ x n).1 = 1 := by
  have k : Run (fun x => ((orbit σ)⌜p⌝ x n).1 ⬝ᵥ ((orbit σ)⌜p⌝ x n).1) (fun _ => 0) := by
    have h := runs σ p n
    refine ⟨dot_lifts h.lifts.fst h.lifts.fst, fun {y} hy =>
      (dot_has (h.has hy).fst (h.has hy).fst).congr_value ?_⟩
    rw [force_tangent σ p hy, dotProduct_comm, force_tangent σ p hy, zero_add]
  obtain ⟨_, _, e⟩ := k.mean (lane_wall w₀) hx
  rw [orbit_wall, zero_div, zero_mul, sub_eq_zero] at e
  exact e.trans n.prop

end

lemma atlas_ok (σ) : (atlas σ).OK where
  steer := ⟨(fit σ).sway, (fit σ).strand.fst, fun p _ hx n => by
    show krad ((orbit σ)⌜p⌝ _ n).1 = _
    rw [krad_def, orbit_unit σ p hx n, K.sqrt_one]⟩
  slip := (fit σ).slip
  wall p n := by
    dsimp only [atlas, displacement, jogger]
    rw [(follows σ p n).wall]
    simp

lemma dir_orbit (σ) (p : Page) (hx : x ∈ path) (n) :
    (((atlas σ).dir)⌜p⌝ x n).val = ((orbit σ)⌜p⌝ x n).1 :=
  (atlas_ok σ).steer.val_aim p hx n

/-! ### Mirror property -/

lemma orbit_flip (σ) (p : Page) (hx : x ∈ path) (n) :
    (orbit σ)⌜p⌝ x (-n) = act (-1) ((orbit σ)⌜p⌝ x n) := by
  have d : Start (fun x => (orbit σ)⌜p⌝ x (-n) - act (-1) ((orbit σ)⌜p⌝ x n))
      (fun x => (force σ)⌜p⌝ x (-n) - act (-1) ((force σ)⌜p⌝ x n)) :=
    ⟨(runs σ p (-n)).sub ((runs σ p n).linear _),
     by rw [orbit_wall, orbit_wall, act_minus]; simp [initial, show (-n).val = -n.val from rfl]⟩
  have h (k : ℕ) : ∀ x ∈ path, Price k ((orbit σ)⌜p⌝ x (-n) - act (-1) ((orbit σ)⌜p⌝ x n)) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      exact fun _ hy => (onboard_orbit σ p hy (-n)).price.sub (onboard_orbit σ p hy n).minus.price
    | succ k ih =>
      intro x hx
      refine d.price hx fun y hy => ?_
      have g := gentle σ p hy
      have o := onboard_orbit σ p hy n
      show Price _ (_ - act _ (wind ((bow σ)⌜p⌝ y).ham ((orbit σ)⌜p⌝ y n)))
      rw [← (mirror σ p hy).wind_flip o (g.calm.regular o.minus)]
      refine (g.lip (onboard_orbit σ p hy (-n)) o.minus ?_ (ih y hy)).mono
        (by rw [Nat.cast_succ]; karith)
      rw [act_minus]
      exact (((fit σ).sway.pair p hy (-n)).trans
        ((fit σ).sway.pair p hy n).symm.neg).diff.high (by positivity)
  exact eq_of_price fun r => let ⟨_, hr⟩ := exists_nat_gt r; (h _ x hx).mono hr.le

lemma dir_flip (σ) (p : Page) (hx : x ∈ path) (n) :
    ((atlas σ).dir)⌜p⌝ x (-n) = -((atlas σ).dir)⌜p⌝ x n := by
  apply Subtype.ext
  change _ = -(((atlas σ).dir)⌜p⌝ x n).val
  rw [dir_orbit σ p hx, dir_orbit σ p hx, orbit_flip σ p hx, act_minus]

lemma jog_flip (σ) (p : Page) (hx : x ∈ path) (n) :
    (jog (atlas σ).d)⌜p⌝ x (-n) = (jog (atlas σ).d)⌜p⌝ x n :=
  let e := congrArg (fun t : State => p.q + bridge * t.2.2) (orbit_flip σ p hx n)
  e

/-! ### Angular variation -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f : Sheet A}

/-- Joint regularity in angle (via normalization) and radius. -/
lemma joint (hf : Strand σ f) (p : Page) (hx : x ∈ path) (n : KS2) :
    HolAt (fun t => f⌜p⌝ t.1 (KSph.toSph t.2)) (x, n.val) := by
  refine ⟨s 810, ?_⟩
  intro g hg hm
  have e := KSph.exactPrice_val n
  have d i (hi : i ∈ delta) : High (s 810) ((g i).2 - n.val) := (mem_disc.mp (hm hi)).snd
  have b : Arc (fun i => KSph.toSph (g i).2) :=
    hg.snd.toSph (p := 0) (fun i hi => by zprice [d i hi, e])
  refine (hf.vista p.vol).hol _ p.price p.θ x hx n
    ((Arc.const _).pair ((Arc.const _).pair (hg.fst.pair b))) (fun i hi => ⟨mem_kBall, mem_kBall, ?_, ?_⟩)
  · have a : High (s 810) ((g i).1 - x) := (mem_disc.mp (hm hi)).fst
    show (g i).1 ∈ _
    rw [mem_relBall]; zprice [(clean hx).low, a]
  · simpa only [KSph.toSph_val_self] using!
      dir_high_sub (b := s 402) e ((d i hi).mono (by price []))

lemma angle_has (hf : Strand σ f) (p : Page) (hx : x ∈ path) (n v) :
    HasDifZ (fun y => f⌜p⌝ x (KSph.toSph y)) n.val v (turn (f⌜p⌝ x) n v) :=
  turn_has ((hf.vista p.vol).angular _ p.price _ x hx n) _

lemma angle_price (hf : Strand σ f) {r} (h : Glide r f)
    (p : Page) (hx : x ∈ path) (n) {v} (hv : Price 0 v) :
    Price r (turn (f⌜p⌝ x) n v) := by
  have k : HolAt (fun y => f⌜p⌝ x (KSph.toSph y)) n.val :=
    ((hf.vista p.vol).angular _ p.price _ x hx n).pull_ksph_at
  obtain ⟨a, ha⟩ := k
  obtain ⟨b, hb⟩ := exists_gt (max 0 a)
  have e := (((ha.mono (disc_anti (max_lt_iff.mp hb).2.le)).sub
    (.const (f⌜p⌝ x n))).price_difZ_disc (p := b+r) (fun y hy =>
      h p x hx (max_lt_iff.mp hb).1 (by
        simpa only [KSph.toSph_val_self] using
          dir_price (KSph.exactPrice_val n) (mem_disc.mp hy).price))
    mem_disc_self hv)
  rw [((angle_has hf p hx n v).sub (.const _)).difZ, sub_zero] at e
  exact e.mono (by karith)

/-- Angular variation of the state. -/
def jac (σ : Bool) (v : KV 3) : Sheet State :=
  fun z q θ x n => turn (orbit σ z q θ x) n v

lemma orbit_strand (σ) : Strand σ (orbit σ) := (fit σ).position_strand

lemma jac_strand (σ v) : Strand σ (jac σ v) :=
  (orbit_strand σ).spin (Strand.const v)

def chargeForm (σ : Bool) (v : KV 3) : Sheet K :=
  fun z q θ x n => contact charge (orbit σ z q θ x n) (jac σ v z q θ x n)

lemma contact_strand (σ v) : Strand σ (chargeForm σ v) :=
  (jac_strand σ v).snd.snd.sub ((Strand.const _).mul
    ((orbit_strand σ).snd.fst.dot (jac_strand σ v).fst))

section

variable (σ) (p : Page) (hx : x ∈ path) (n : KS2)

lemma jac_wall (v) :
    (jac σ v)⌜p⌝ wallAngle n = (tangent n.val v, 0, 0) := by
  simp only [jac, turn, orbit_wall]
  exact ((toSph_has n v).pair ((HasDifZ.const _).pair (.const _))).difZ

include hx

lemma jac_has (v) :
    HasDifZ (fun y => (orbit σ)⌜p⌝ x (KSph.toSph y)) n.val v ((jac σ v)⌜p⌝ x n) :=
  angle_has (orbit_strand σ) p hx n v

lemma jac_euler (v) :
    HasDifZ (fun y => (jac σ v)⌜p⌝ y n) x x.sin (turn ((force σ)⌜p⌝ x) n v) := by
  obtain ⟨d, l, r⟩ := mixed (f := fun x y => (orbit σ)⌜p⌝ x (KSph.toSph y))
    (joint (orbit_strand σ) p hx n) x.sin v
  simp only [((runs σ p _).has hx).difZ] at r
  exact l.congr_value r.difZ.symm

lemma jac_rate {v} (hv : Price 0 v) : Price 4000 (turn ((force σ)⌜p⌝ x) n v) :=
  angle_price (fit σ).field_strand (fit σ).field_glide p hx n hv

lemma jac_price {v} (hv : Price 0 v) :
    Price 4000 ((jac σ v)⌜p⌝ x n - (tangent n.val v, 0, 0)) := by
  have h : Run (fun y => (jac σ v)⌜p⌝ y n) (fun y => turn ((force σ)⌜p⌝ y) n v) :=
    ⟨((jac_strand σ v).top p.vol).lifts_radial _ p.price p.θ n, fun hy => jac_euler σ p hy n v⟩
  rw [← jac_wall σ p]
  exact h.price (lane_wall w₀) hx fun _ hy =>
    jac_rate σ p ((lane_ord w₀).uIcc_subset (lane_wall w₀) hx hy) n hv

lemma contact_has (v) :
    HasDifZ (fun y => (chargeForm σ v)⌜p⌝ y n) x x.sin
      (difZ ((bow σ)⌜p⌝ x).ham ((orbit σ)⌜p⌝ x n) (0, 0, 1) *
        (chargeForm σ v)⌜p⌝ x n) := by
  refine (((contact_strand σ v).radial_at p.vol p.price _ hx n).hasDifZ x.sin).congr_value ?_
  have g := ham_regular σ p hx (KSph.toSph n.val)
  have e := contact_dif (p := fun x y => (orbit σ)⌜p⌝ x (KSph.toSph y))
    (joint (orbit_strand σ) p hx n) g (u := x.sin) (c := charge)
    (Filter.Eventually.of_forall fun _ => by
      rw [((runs σ p _).has hx).difZ]; exact wind_contact)
    (by dsimp only; rw [((runs σ p _).has hx).difZ]; exact wind_dual g) v
  simp only [KSph.toSph_val_self] at e
  exact e

lemma charge_zero (v) : (chargeForm σ v)⌜p⌝ x n = 0 := by
  let f y := (chargeForm σ v)⌜p⌝ y n
  have d : Start f (fun y => difZ ((bow σ)⌜p⌝ y).ham ((orbit σ)⌜p⌝ y n) (0, 0, 1) * f y) :=
    { lifts := ((contact_strand σ v).top p.vol).lifts_radial _ p.price p.θ n
      has := fun hy => contact_has σ p hy n v
      wall := by simp [f, chargeForm, jac_wall, orbit_wall, initial, contact] }
  obtain ⟨a, ha⟩ := (contact_strand σ v).bound
  have h (k : ℕ) : ∀ y ∈ path, Price (k+a) (f y) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_add]; exact fun _ hy => ha _ p.vol _ p.price _ _ hy n
    | succ k ih =>
      intro _ hy
      exact d.price hy fun z hz => (((gentle σ p hz).calm.grad (onboard_orbit σ p hz n)
        (0, 0, 1) ⟨.zero, .zero, .one⟩).mul (ih z hz)).mono (by rw [Nat.cast_succ]; karith)
  exact eq_of_price fun r => by
    obtain ⟨k, hk⟩ := exists_nat_gt (r-a)
    rw [sub_zero]; exact (h k x hx).mono (by karith [hk])

end

/-! ### Optical variations -/

lemma face_chain (σ) (p : Page)
    {T : Type} [Add T] [SMul K T] {t v : T}
    {X : T → K} {N : T → KS2} {u : K} {w : KV 3}
    (h : X t ∈ path)
    (hx : HasDifZ X t v u) (hn : HasDifZ (fun t => (N t).val) t v w) :
    HasDifZ (fun t => (face σ)⌜p⌝ (X t) (N t)) t v
      (u * (face σ p.z).dx p.q p.θ (X t) (N t) +
        KS2.grad ((face σ)⌜p⌝ (X t)) (N t) ⬝ᵥ w) := by
  have f := Strand.face_field (σ := σ)
  have k := joint f p h (N t)
  have e := (hx.pair hn).comp (f := fun t => (X t, (N t).val)) k
  rw [dif_split k] at e
  simp only [KSph.toSph_val_self] at e
  rw [grad_dot ((f.vista p.vol).angular _ p.price _ _ h _)]
  have d := (f.radial_at p.vol p.price p.θ h (N t)).difZ_dir_smul u 1
  rw [smul_eq_mul, mul_one] at d
  rwa [d] at e

lemma rt_at (hx : x ∈ path) : HolAt rt x :=
  Strand.radius (σ := true) |>.radial_at DressBasic.vol Price.zero 0 hx (KSph.toSph 0)

lemma rt_dif (hx : x ∈ path) (a : K) :
    difZ rt x (a*x.sin) = rt x * a := by
  have d := (rt_has hx).dir_smul (a*x.sin)
  rw [smul_eq_mul, mul_one] at d
  rw [d.difZ, smul_eq_mul, sin_rt hx, mul_assoc, mul_right_comm (stereo x),
    mul_inv_cancel₀ (clean hx).stereo_pos.ne', one_mul, mul_comm]

/-- Variation in stereographic space. -/
def spaceVar (x : K) (n : KS2) (a : K) (v : KV 3) := rt x • (a • n.val + v)

lemma space_chain
    {T : Type} [Add T] [SMul K T] {t v : T}
    {X : T → K} {N : T → KS2} {a : K} {w : KV 3}
    (h : X t ∈ path)
    (hx : HasDifZ X t v (a * (X t).sin)) (hn : HasDifZ (fun t => (N t).val) t v w) :
    HasDifZ (fun t => rt (X t) • (N t).val) t v (spaceVar (X t) (N t) a w) :=
  ((hx.comp (rt_at h)).smul hn).congr_value
    (by rw [rt_dif h, spaceVar, smul_add, smul_smul])

/-- Variation in the graph. -/
def graphVar (σ : Bool) (p : Page) (x : K) (n : KS2) (a : K) (w : KV 3) :=
  (a * x.sin) * (face σ p.z).dx p.q p.θ x n + KS2.grad ((face σ)⌜p⌝ x) n ⬝ᵥ w

lemma collar_dot (σ) (p : Page) (hx : x ∈ path) (n : KS2) (a) {w} (h : n.val ⬝ᵥ w = 0) (u) :
    (collar σ)⌜p⌝ x n ⬝ᵥ ktx (graphVar σ p x n a w + u) (spaceVar x n a w) = u := by
  rw [collar_eq σ p hx, neg_dotProduct, ktx_dotProduct, spaceVar, dotProduct_smul, add_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    n.prop, h, grad_orth, graphVar, sin_rt hx]
  simp only [smul_eq_mul]
  rw [mul_add (rt x), mul_inv_cancel_left₀ (rt_pos hx).ne']; ring

set_option genSizeOf false
set_option genInjectivity false

/-- A point of the shooting problem. -/
structure Shot (σ : Bool) extends Page where
  x : K
  n : KS2
  hx : x ∈ path

namespace Shot

variable (S : Shot σ)

def label := (pack σ false)⌜S.toPage⌝ S.x S.n
def event := ((atlas σ).jump false)⌜S.toPage⌝ S.x S.n
def dir := ((atlas σ).dir)⌜S.toPage⌝ S.x S.n
def state := (orbit σ)⌜S.toPage⌝ S.x S.n
def B := (bow σ)⌜S.toPage⌝ S.x

def forward := (atlas σ).change false S.z S.θ
def back := (atlas σ).change true S.z S.θ
def push := difZ S.forward S.label
def needle := S.B.needle S.state

lemma label_mem : (S.θ, S.label) ∈ rect σ false S.z :=
  pack_rect _ _ _ _ _ _ _ S.price S.hx

lemma forward_eq : S.forward S.label = S.event :=
  (atlas σ).jump_pack _ _ _ _ _ _ S.hx

lemma event_mem : (S.θ, S.event) ∈ rect σ true S.z := by
  rw [← S.forward_eq]; exact (atlas_ok σ).maps S.vol S.label_mem

lemma back_eq : S.back S.event = S.label :=
  (atlas_ok σ).undo false S.toPage S.hx S.n

lemma forward_hol : HolAt S.forward S.label :=
  field_at ((atlas_ok σ).change_strung false) S.vol S.label_mem

lemma back_hol : HolAt S.back S.event :=
  field_at ((atlas_ok σ).change_strung true) S.vol S.event_mem

lemma dir_val : S.dir.val = S.state.1 :=
  dir_orbit _ _ S.hx _

lemma board : Onboard S.state := onboard_orbit _ _ S.hx _
lemma tune : S.B.Tuned := tuned _ _ S.hx

/-- Incidence: label variation with pulse component `b`, radial
(Euler) component `a`, and state variation `w`. -/
structure Incidence (u : KV 4) (b a : K) (w : State) : Prop where
  orth : S.dir.val ⬝ᵥ w.1 = 0
  sp : ksp (S.push u) = spaceVar S.x S.dir a w.1
  gap : S.B.cov S.state ⬝ᵥ S.push u = pitch * (b + bridge * w.2.2)

lemma pairing {u b a w} (i : Incidence S u b a w) :
    S.needle ⬝ᵥ S.push u = pitch * (b +
      bridge * (contact charge S.state w - S.B.ham S.state * a)) := by
  rw [needle, S.tune.needle_dot (p := S.state) (a := a) (dn := w.1) i.sp i.orth,
    i.gap, ← bridge_eq, contact]; ring

lemma incidence
    {T : Type} [AddCommGroup T] [Module K T] [Prices T] [Arcs T] [Cart T]
    {t v : T} {q : T → K} {X : T → K} {N : T → KS2} {a b w u}
    (eq : q t = S.q) (ex : X t = S.x) (en : N t = S.n)
    (near : ∀ᶠ i in nhdsZ t, Price 0 (q i) ∧ X i ∈ path)
    (hq : HasDifZ q t v b)
    (hx : HasDifZ X t v (a * S.x.sin))
    (hl : HasDifZ (fun i => pack σ false S.z (q i) S.θ (X i) (N i)) t v u)
    (ho : HasDifZ (fun i => orbit σ S.z (q i) S.θ (X i) (N i)) t v w) :
    Incidence S u b a w := by
  let d i := (atlas σ).dir S.z (q i) S.θ (X i) (N i)
  have hd : HasDifZ (fun i => (d i).val) t v w.1 :=
    ho.fst.congr (near.mono fun i hi => (dir_orbit σ ⟨_, _, S.θ, S.vol, hi.1⟩ hi.2 (N i)).symm)
  have ed : d t = S.dir := by dsimp only [d]; rw [eq, ex, en]; rfl
  have orth := (dot_has hd hd).difZ
  simp only [show ∀ n : KS2, n.val ⬝ᵥ n.val = 1 from fun n => n.prop, difZ_const, ed] at orth
  rw [dotProduct_comm w.1, ← two_mul] at orth
  have o := (mul_eq_zero.mp orth.symm).resolve_left two_ne_zero
  have k := hl.comp (g := S.forward) (by rw [eq, ex, en]; exact S.forward_hol)
  rw [eq, ex, en] at k
  rw [← ex] at hx
  have m := ktx_has
    ((face_chain σ S.toPage (by rw [ex]; exact S.hx) hx hd).add
      ((hq.add (ho.snd.snd.const_smul bridge)).const_smul pitch))
    (space_chain (by rw [ex]; exact S.hx) hx hd)
  have j : S.push u = ktx (graphVar σ S.toPage S.x S.dir a w.1 +
      pitch * (b + bridge * w.2.2)) (spaceVar S.x S.dir a w.1) := by
    rw [ex, ed] at m
    exact (k.congr (near.mono fun _ hi => (atlas σ).jump_pack _ _ _ _ _ _ hi.2)).uniq m
  exact ⟨o, by rw [j, ksp_ktx], by rw [j]; exact collar_dot σ S.toPage S.hx _ a o _⟩

def radial := ktx 0 (rt S.x • S.n.val)
def angular (v) := ktx 0 (rt S.x • tangent S.n.val v)
def velocity := (force σ)⌜S.toPage⌝ S.x S.n
def jacobi (v) := (jac σ v)⌜S.toPage⌝ S.x S.n
def pulseVar := (orbit σ S.z).dq S.q S.θ S.x S.n

lemma radial_inc : Incidence S S.radial 0 1 S.velocity := by
  refine S.incidence (t := S.x) (v := S.x.sin)
    (q := fun _ => S.q) (N := fun _ => S.n) (X := id) rfl rfl rfl
    ((path_mem_nhds S.hx).mono fun _ hy => ⟨S.price, hy⟩) (.const _)
    (by rw [one_mul]; exact .id) ?_ ((runs σ S.toPage S.n).has S.hx)
  have d := rt_dif S.hx 1
  rw [one_mul, mul_one] at d
  exact ktx_has (.const _) ((((rt_at S.hx).hasDifZ _).smul (.const S.n.val)).congr_value
    (by rw [d, smul_zero, add_zero]))

lemma angular_inc (v) : Incidence S (S.angular v) 0 0 (S.jacobi v) :=
  S.incidence (t := S.n.val) (q := fun _ => S.q) (X := fun _ => S.x)
    rfl rfl (KSph.toSph_val_self _) (Filter.Eventually.of_forall fun _ => ⟨S.price, S.hx⟩)
    (.const _) (by rw [zero_mul]; exact .const _)
    (ktx_has (.const _) ((toSph_has S.n v).const_smul (rt S.x))) (jac_has σ S.toPage S.hx S.n v)

lemma pulse_hol : Hol (fun q => orbit σ S.z q S.θ S.x S.n) (disc 0 S.q) :=
  ((orbit_strand σ).vista S.vol).pulse _ S.price _ _ S.hx _

lemma pulse_inc : Incidence S (ktx 1 0) 1 0 S.pulseVar :=
  S.incidence (t := S.q) (v := 1) (q := id) (X := fun _ => S.x) (N := fun _ => S.n)
    rfl rfl rfl ((disc_mem_nhdsZ 0).mono (fun _ hy => ⟨Strand.q_ball S.price hy, S.hx⟩))
    .id (by rw [zero_mul]; exact .const _) (ktx_has .id (.const _))
    (HolAt.hasDifZ ⟨_, S.pulse_hol⟩ _)

lemma radial_pair : S.needle ⬝ᵥ S.push S.radial = 0 := by
  have e : contact charge S.state S.velocity = S.B.ham S.state := wind_contact
  rw [S.pairing S.radial_inc, e, mul_one, sub_self, mul_zero, zero_add, mul_zero]

lemma angular_pair (v) : S.needle ⬝ᵥ S.push (S.angular v) = 0 := by
  have e : contact charge S.state (S.jacobi v) = 0 := charge_zero σ S.toPage S.hx S.n v
  rw [S.pairing (S.angular_inc v), e, mul_zero, sub_self, mul_zero, zero_add, mul_zero]

def dialFactor := 1 + bridge * contact charge S.state S.pulseVar

lemma pulse_pair : S.needle ⬝ᵥ S.push (ktx 1 0) = pitch * S.dialFactor := by
  rw [S.pairing S.pulse_inc, mul_zero, sub_zero]; rfl

lemma pulse_price : Price 0 S.pulseVar :=
  (S.pulse_hol.price_difZ_disc (fun _ hy =>
    (onboard_orbit σ ⟨_, _, _, S.vol, Strand.q_ball S.price hy⟩ S.hx S.n).price)
    mem_disc_self Price.one).mono (by norm_num)

lemma factor_price : Pair 4000 S.dialFactor 1 :=
  Pair.of_right (by norm_num) (by
    rw [dialFactor, add_sub_cancel_left, contact]
    zprice [bridge_price, S.board.price.2.1, S.pulse_price.2.2, S.pulse_price.1]) .one

lemma factor_ne : S.dialFactor ≠ 0 :=
  (S.factor_price.unit (by norm_num) .one).ne_zero

lemma factor_inv : Pair 4000 S.dialFactor⁻¹ 1 := by
  simpa only [inv_one] using S.factor_price.inv (by norm_num) .one

lemma all_pair (u) : S.needle ⬝ᵥ S.push u = u 0 * (pitch * S.dialFactor) := by
  have e : u = u 0 • (ktx 1 0 : KV 4) +
      (rt S.x)⁻¹ • ((ksp u ⬝ᵥ S.n.val) • S.radial + S.angular (ksp u)) := by
    rw [radial, angular, ← ktx_smul, ← ktx_smul, ← ktx_add, ← ktx_smul, ← ktx_add, smul_zero,
      zero_add, mul_one, mul_zero, zero_add, mul_zero, add_zero, smul_comm, ← smul_add,
      inv_smul_smul₀ (rt_pos S.hx).ne', tangent, add_sub_cancel, ktx_ksp]
  have k := S.forward_hol
  conv_lhs => rw [e]
  rw [push, k.difZ_dir_add, k.difZ_dir_smul, k.difZ_dir_smul, k.difZ_dir_add, k.difZ_dir_smul]
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add, dotProduct_smul]
  rw [← push, S.radial_pair, S.angular_pair, S.pulse_pair, smul_zero, zero_add, smul_zero, add_zero, smul_eq_mul]

def drift := S.B.drift S.state
def sharp := S.B.sharp S.state

lemma outgoing : S.drift • S.push S.radial = S.x.sin • S.sharp := by
  have h := S.radial_inc.sp
  rw [spaceVar, one_smul] at h
  exact S.tune.route S.board (ham_regular _ S.toPage S.hx _) h S.radial_pair

lemma radial_push : S.drift • S.push (ktx 0 S.n.val) = stereo S.x • S.sharp := by
  have h : S.radial = rt S.x • ktx 0 S.n.val := by rw [radial, ← ktx_smul, mul_zero]
  have e := S.outgoing
  rw [h, push, S.forward_hol.difZ_dir_smul, smul_comm, sin_rt S.hx, mul_comm, ← smul_smul] at e
  exact smul_right_injective _ (rt_pos S.hx).ne' e

lemma push_back (v) : S.push (difZ S.back S.event v) = v := by
  rw [push, ← S.back_eq]; exact (atlas_ok σ).dif_back S.vol S.event_mem _

lemma back_push (v) : difZ S.back S.event (S.push v) = v := by
  rw [← S.forward_eq]; exact (atlas_ok σ).dif_back S.vol S.label_mem _

/-- Label-time differential in macro units. -/
def gradient (i : Fin 4) :=
  difZ (fun y => pitch * (S.back y 0)) S.event (Pi.single i 1)

lemma gradient_eq : S.gradient = S.dialFactor⁻¹ • S.needle := by
  funext i
  have e := S.all_pair (difZ S.back S.event (Pi.single i 1))
  rw [S.push_back, dotProduct_single, mul_one] at e
  have d := ((S.back_hol.hasDifZ (Pi.single i 1)).apply 0).const_smul pitch
  refine d.difZ.trans ?_
  rw [Pi.smul_apply, e, smul_eq_mul, smul_eq_mul, ← mul_assoc _ pitch, mul_comm _ S.dialFactor,
    inv_mul_cancel_left₀ S.factor_ne, mul_comm]

def ray := (stone S.z S.θ S.event)⁻¹ *ᵥ S.gradient

lemma ray_eq : S.ray = S.dialFactor⁻¹ • S.sharp := by
  rw [ray, S.gradient_eq, Matrix.mulVec_smul]
  rfl

open AxK

def speed := dr S.event ⬝ᵥ S.ray

lemma event_dr : dr S.event = ktx 0 S.dir.val :=
  dr_pack _ _ _ _ _ _ _ S.hx

lemma label_dr : dr S.label = ktx 0 S.n.val :=
  dr_pack _ _ _ _ _ _ _ S.hx

lemma event_factor : KSph.factor (ksp S.event) = stereo S.x :=
  factor_pack _ _ _ _ _ _ _ S.hx

lemma speed_times : stereo S.x * S.speed = S.dialFactor⁻¹ * S.drift := by
  rw [speed, S.ray_eq, dotProduct_smul, S.event_dr, smul_eq_mul, mul_left_comm,
    ← smul_eq_mul (stereo _), ← smul_dotProduct]
  rfl

lemma speed_eq : S.speed = (S.dialFactor⁻¹ * S.drift) / stereo S.x :=
  (eq_div_iff (clean S.hx).stereo_pos.ne').mpr ((mul_comm ..).trans S.speed_times)

lemma push_radial : S.push (S.speed • dr S.label) = S.ray := by
  apply smul_right_injective _ (clean S.hx).stereo_pos.ne'
  beta_reduce
  rw [push, S.forward_hol.difZ_dir_smul, S.label_dr, smul_smul, S.speed_times,
    ← smul_smul, ← push, S.radial_push, S.ray_eq, smul_comm]

lemma radial_back : difZ S.back S.event S.ray = S.speed • dr S.label := by
  rw [← S.push_radial, S.back_push]

lemma gradient_pair : Pair 4000 S.gradient (blade (way σ) S.x S.dir.val) := by
  rw [S.gradient_eq, ← one_smul K (blade _ _ _)]
  exact S.factor_inv.smul (S.tune.needle_pair S.board)

lemma speed_pair : Pair 4000 S.speed ((-(way σ).val) / stereo S.x) := by
  rw [S.speed_eq, ← one_mul (- _)]
  have e := (clean S.hx).stereo_exact
  exact (S.factor_inv.mul (S.tune.drift_pair S.board)).div (.same e.price) (by norm_num) e

lemma push_dr_price : Price 0 (S.push (dr S.label)) := by
  have e : ExactPrice 0 S.drift := S.tune.drift_exact S.board
  have p : Price 0 S.sharp := S.tune.sharp_price S.board
  rw [S.label_dr, ← inv_smul_smul₀ e.ne_zero (S.push _), S.radial_push]
  zprice [e, p, (clean S.hx).stereo_exact]

/-- Angular tangent in the pencil. -/
def aimVec (v : KV 3) := S.push (ktx 0 (tangent S.n.val v))

lemma angular_push (v) : S.push (S.angular v) = rt S.x • S.aimVec v := by
  rw [aimVec, push, ← S.forward_hol.difZ_dir_smul, angular, ← ktx_smul, mul_zero]

lemma aim_space (v) : ksp (S.aimVec v) = (S.jacobi v).1 := by
  have i := (S.angular_inc v).sp
  rw [S.angular_push, ksp_smul, spaceVar, zero_smul, zero_add] at i
  exact smul_right_injective _ (rt_pos S.hx).ne' i

lemma aim_orth (v) : S.dir.val ⬝ᵥ (S.jacobi v).1 = 0 := (S.angular_inc v).orth

/-- Error in the reference normal. -/
def dust := S.B.cov S.state - blank (way σ) S.x S.dir.val

lemma dust_price : Price (s 570) S.dust :=
  let ⟨_, h⟩ := armed S.vol (.top _)
  h.normal_blank S.hx (way σ) S.θ S.dir

lemma aim_time (v) : S.aimVec v 0 =
    stereo S.x * cost S.x * (S.jacobi v).2.2 - ksp S.dust ⬝ᵥ (S.jacobi v).1 := by
  have h := (S.angular_inc v).gap
  rw [S.angular_push, dotProduct_smul, smul_eq_mul, zero_add, ← mul_assoc, bridge_eq] at h
  have k : rt S.x * stereo S.x * cost S.x = massUnit := by
    rw [mul_comm (rt _), ← sin_rt S.hx, cost, mul_div_cancel₀ _ (sin_ne S.hx)]
  rw [← k, mul_assoc, mul_assoc, mul_right_inj' (rt_pos S.hx).ne'] at h
  have d : S.B.cov S.state ⬝ᵥ S.aimVec v =
      S.aimVec v 0 + ksp (S.B.cov S.state) ⬝ᵥ (S.jacobi v).1 := by
    rw [dotProduct, Fin.sum_univ_succ, S.tune.time, one_mul, ← S.aim_space]
    rfl
  rw [dust, blank, stick, dt_eq, ksp_sub, ksp_sub, ksp_ktx, ksp_smul, ksp_smul, ksp_ktx,
    sub_dotProduct, sub_dotProduct, zero_dotProduct, smul_dotProduct, smul_dotProduct, S.aim_orth,
    smul_zero, smul_zero, sub_self, sub_zero, eq_sub_iff_add_eq, ← d, h]
  ring

lemma tangent_price {v} (hv : Price 0 v) : Price 0 (tangent S.n.val v) := by
  rw [tangent]; zprice [hv, sphere_price S.n]

lemma jacobi_pair {v} (hv : Price 0 v) :
    Pair 4000 (S.jacobi v).1 (tangent S.n.val v) :=
  Pair.of_right (by norm_num) (jac_price σ S.toPage S.hx S.n hv).1 (S.tangent_price hv)

lemma jacobi_value {v} (hv : Price 0 v) : Price 4000 (S.jacobi v).2.2 :=
  sub_zero (S.jacobi v).2.2 ▸ (jac_price σ S.toPage S.hx S.n hv).2.2

lemma aim_small {v} (hv : Price 0 v) : Price 4000 (S.aimVec v 0) := by
  rw [S.aim_time]
  zprice [(clean S.hx).stereo_exact, (clean S.hx).cost_price, S.jacobi_value hv,
    S.dust_price.ksp, (S.jacobi_pair hv).left]

lemma aim_pair {v} (hv : Price 0 v) :
    Pair 4000 (S.aimVec v) (ktx 0 (tangent S.n.val v)) := by
  refine Pair.of_right (by norm_num) ?_ (Price.zero.ktx (S.tangent_price hv))
  rw [← ktx_ksp (S.aimVec v), S.aim_space, ← ktx_sub, sub_zero]
  exact (S.aim_small hv).ktx (S.jacobi_pair hv).diff

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart
