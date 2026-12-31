module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Coast
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Paint
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.AddressResponseByCauchyFormula


open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-- Bundled input for the nonempty case of fast control. -/
structure Concert (X : Type) [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {X₀ : ℕ → Type} [Model X X₀] extends Song X where
  k : Run X
  D : Set 𝓡
  s : X → Seat
  m : Mesh
  P : ℝ
  H : ℝ
  e : 𝓡
  g : 𝓡
  wave : 𝓡 → 𝓡
  amp : 𝓡 × X → Components
  A : ℝ
  B : ℝ
  ne : k.land.dom.Nonempty
  green : toSong.Green k D s m P H
  crest : Crest w h e g wave A
  left : a < e
  window : e ≤ g
  right : g < b
  room_left : H⁻¹ ≤ ‖e - a‖
  room_right : H⁻¹ ≤ ‖g - b‖
  bill : MovingDomain.LineExtensionBound k.sheet amp B

namespace Concert

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {x : X} {t : 𝓡}

variable {X₀ : ℕ → Type} [Model X X₀]
variable (c : Concert X)

lemma example_stamp : (c.atLabel c.ne.some).Stamp c.D (c.s c.ne.some) c.m c.P c.H :=
  c.green.shape _ c.ne.some_mem

lemma one : 1 < c.H := c.green.old.one_lt
lemma pos : 0 < c.H := zero_lt_one.trans c.one

/-- Tall testing width. -/
def v := (exists_col_pos (inv_pos.mpr c.pos)).choose

lemma v_pos : 0 < c.v := (exists_col_pos (inv_pos.mpr c.pos)).choose_spec.1
lemma nv : ‖c.v‖ = c.H⁻¹ := (exists_col_pos (inv_pos.mpr c.pos)).choose_spec.2

lemma height : 0 < c.h := c.example_stamp.taller_pos
lemma wide : 0 < c.w := c.example_stamp.width_pos

lemma fast : ‖c.w‖ < ‖c.h‖ ^ 4 := c.example_stamp.fast
lemma high : ‖c.h‖ < c.H⁻¹ ^ 1000 := c.example_stamp.higher

lemma wp : 0 < ‖c.w‖ := norm_pos_iff.mpr c.wide.ne'

lemma tiny : ‖c.w‖ < c.H⁻¹ ^ 4000 := by trop [c.fast, c.high, c.pos]

lemma kpos : 0 < c.κ := c.example_stamp.slower.1
lemma nk : ‖c.κ‖ = 1 := c.example_stamp.slower.2.2

lemma k_inf (r : ℝ) (hr : 0 < r) : c.κ < fixed r := by
  have e : 1 + c.κ < fixed (1 + r) * 1 :=
    c.example_stamp.slower.2.1 _ (lt_add_of_pos_right _ hr)
  rw [mul_one, fixed_add, fixed_one] at e
  exact lt_of_add_lt_add_left e

lemma ksmall : c.κ < 1 / 2 := by
  simpa only [fixed_div, fixed_ofNat, fixed_one] using c.k_inf (1 / 2) (by norm_num)

/-- Cauchy line and extra buffer. Both infinitesimally beyond critical. -/
def depth := (1 + 8 * c.κ) * c.w
def padded := (1 + 9 * c.κ) * c.w

lemma depth_gt : c.w < c.depth :=
  lt_mul_of_one_lt_left c.wide
    (lt_add_of_pos_right _ (mul_pos (by norm_num) c.kpos))

lemma pad_gap : c.padded - c.depth = c.κ * c.w := by unfold padded depth; ring

lemma pad_gt : c.depth < c.padded := by
  rw [← sub_pos, c.pad_gap]
  exact mul_pos c.kpos c.wide

lemma pad_brim : brim c.w c.padded := by
  intro r hr
  have e := c.k_inf ((r - 1) / 9) (by linarith)
  rw [fixed_div, fixed_sub, fixed_one, fixed_ofNat] at e
  exact mul_lt_mul_of_pos_right (by linarith) c.wide

lemma nd : ‖c.depth‖ = ‖c.w‖ := by
  refine le_antisymm ?_ (norm_mono c.wide.le c.depth_gt.le)
  unfold depth; trop [c.nk]

def p : Pane :=
  ⟨c.k.time.dom, Ioo (-c.padded) (2 * c.h), c.a, c.b, -c.depth, (c.h + 2 * c.h) / 2, c.e, c.g, c.h⟩

lemma ab : c.a < c.b := c.example_stamp.end_lt
lemma base : Icc c.a c.b ⊆ c.k.time.dom :=
  c.green.run.ord.out c.green.start c.green.last

lemma pane : c.p.OK where
  time := c.green.run.time.open_dom
  high := isOpen_Ioo
  horizontal := c.green.run.ord
  vertical := ordConnected_Ioo
  base := c.base
  wall := fun _ hy =>
    ⟨(neg_lt_neg c.pad_gt).trans_le hy.1, hy.2.trans_lt
      (add_div_two_lt_right.mpr (lt_two_mul_self c.height))⟩
  left := c.left
  window := c.window
  right := c.right
  bot := neg_neg_of_pos (c.wide.trans c.depth_gt)
  height := c.height
  top := left_lt_add_div_two.mpr (lt_two_mul_self c.height)

lemma diam : ‖c.b - c.a‖ ≤ 1 :=
  c.green.run.diameter _ c.green.start _ c.green.last

lemma heights {y} (hy : y ∈ c.p.high) : ‖y‖ ≤ ‖c.h‖ := by
  rcases le_total y 0 with e | e
  · rw [← norm_neg]
    apply (norm_mono (neg_nonneg.mpr e) (neg_le.mp hy.1.le)).trans
    unfold padded
    trop [c.one, c.nk, c.fast, c.high]
  · exact (norm_mono e hy.2.le).trans (by trop [])

lemma mast : c.p.Mast c.k c.v where
  ok := c.pane
  run := c.green.run
  active := subset_rfl
  tall t ht := c.green.tall t ht _ c.nv.le
  high _ hy := by trop [c.one, c.nv, c.heights hy, c.high]

/-- Depth of the chart domain below the address line. -/
def margin := c.w * c.v ^ 2

lemma margin_pos : 0 < c.margin := mul_pos c.wide (pow_pos c.v_pos _)
lemma nm : ‖c.margin‖ = ‖c.w‖ * c.H⁻¹ ^ 2 := by rw [margin, norm_mul, norm_pow, c.nv]

/-! ## The three rates -/

def pool (t : 𝓡) (x : X) := (c.s x).pool c.a t

-- coordinate names
def d (p : 𝓡 × X) := (c.pool p.1 p.2).d
def r (p : 𝓡 × X) := (c.pool p.1 p.2).r
def elapsed (p : 𝓡 × X) := lag c.s c.a p
def det (p : 𝓡 × X) := (c.pool p.1 p.2).D
def Q (p : 𝓡 × X) := ((c.s p.2).shape p.1).Q

lemma air : Air c.k c.a c.s c.D c.H :=
  ⟨c.green.stage, c.green.start, c.green.old⟩

lemma stamp (hx : x ∈ c.k.land.dom) : (c.atLabel x).Stamp c.D (c.s x) c.m c.P c.H :=
  c.green.shape x hx

lemma history (hx : x ∈ c.k.land.dom) : (c.s x).Good c.D :=
  c.green.scene x hx

lemma d_fee : MovingDomain.LineExtensionBound c.k.sheet c.d c.H := c.green.old.d

lemma Q_fee : MovingDomain.LineExtensionBound c.k.sheet c.Q c.H := c.green.old.Q

lemma D_fee : MovingDomain.LineExtensionBound c.k.sheet c.det c.H := c.green.old.D

lemma Q_pos {p} (hp : p ∈ c.k.sheet.dom) : 0 < c.Q p :=
  (c.history hp.2).Q_pos (c.green.active hp.1)

lemma D_pos {p} (hp : p ∈ c.k.sheet.dom) : 0 < c.det p :=
  (c.history hp.2).D_pos (c.green.active hp.1)

lemma Q_lower {p} (hp : p ∈ c.k.sheet.dom) : c.H⁻¹ ≤ ‖c.Q p‖ := by
  have b : ‖(c.Q p)⁻¹‖ ≤ c.H := c.green.old.iQ.bound hp
  trop [norm_pos_iff.mpr (c.Q_pos hp).ne', b]

lemma D_lower {p} (hp : p ∈ c.k.sheet.dom) : c.H⁻¹ ≤ ‖c.det p‖ := by
  have b : ‖(c.det p)⁻¹‖ ≤ c.H := c.green.old.iD.bound hp
  trop [norm_pos_iff.mpr (c.D_pos hp).ne', b]

lemma r_eq (p) : c.r p = c.Q p / c.det p := rfl

lemma r_fee : MovingDomain.LineExtensionBound c.k.sheet c.r (c.H ^ 2) := by
  rw [sq]
  exact (c.Q_fee.mul c.green.old.iD).congr (fun _ _ => div_eq_mul_inv ..)

lemma elapsed_fee [ModelVectorSpace X X₀] :
    MovingDomain.LineExtensionBound c.k.sheet c.elapsed c.H := c.air.clock

lemma lpos (hx : x ∈ c.k.land.dom) : 0 < c.l x := (c.stamp hx).l_pos

lemma rapid (hx : x ∈ c.k.land.dom) (ht : t ∈ Icc c.a c.b) :
    1 - c.κ ≤ c.det (t, x) * c.l x * c.w :=
  (c.stamp hx).rapid t ht

lemma l_bounds (hx : x ∈ c.k.land.dom) :
    c.H⁻¹ ≤ ‖c.l x‖ * ‖c.w‖ ∧ ‖c.l x‖ * ‖c.w‖ ≤ c.H := by
  refine ⟨?_, (c.stamp hx).clock_bound⟩
  have hb : (1 : 𝓡) / 2 ≤ 1 - c.κ := by linarith [c.ksmall]
  have hd := norm_mono (by norm_num)
    (hb.trans (c.rapid hx (left_mem_Icc.mpr c.ab.le)))
  trop [hd, c.pos, c.D_fee.bound (x := (c.a, x)) ⟨c.green.start, hx⟩]

/-! Clock represented as L = σ/K, where σ is a sign. -/

variable (i : 𝓡)

def sign (i : 𝓡) : 𝓡 := if i = 0 ∨ i = 1 then 1 else -1
def step := if i = 1 then 1 + c.κ else 1

def K (x) := c.step i * (c.l x)⁻¹
def L (x) := (c.atLabel x).beats.rate i

lemma sign_norm : ‖sign i‖ = 1 := by unfold sign; split <;> simp

lemma step_norm : ‖c.step i‖ = 1 := by
  unfold step
  split
  · exact c.example_stamp.slower.norm_add
  · exact norm_one

lemma step_pos : 0 < c.step i := by
  have := c.kpos
  unfold step; split <;> positivity

lemma L_eq (x) : c.L i x = (sign i / c.step i) * c.l x := by
  simp only [L, Chirp.beats, fastBeats, fastCoeff, sign, step, Song.atLabel]
  by_cases h : i = 0
  · subst i; simp
  simp only [h, ↓reduceIte, false_or]
  split <;> simp

lemma L_norm (x) : ‖c.L i x‖ = ‖c.l x‖ :=
  norm_fastBeats _ c.example_stamp.slower i

lemma K_norm (x) : ‖c.K i x‖ = ‖c.l x‖⁻¹ := by simp [K, norm_mul, c.step_norm]

lemma Km (hx : x ∈ c.k.land.dom) : ‖c.K i x‖ ≤ c.H * ‖c.w‖ := by
  rw [c.K_norm]
  trop [c.l_bounds hx, c.pos]

lemma L_ne (hx : x ∈ c.k.land.dom) : c.L i x ≠ 0 :=
  norm_pos_iff.mp (by rw [c.L_norm]; exact norm_pos_iff.mpr (c.lpos hx).ne')

lemma K_pos (hx : x ∈ c.k.land.dom) : 0 < c.K i x :=
  mul_pos (c.step_pos i) (inv_pos.mpr (c.lpos hx))

lemma LK (hx : x ∈ c.k.land.dom) : c.L i x * c.K i x = sign i := by
  rw [c.L_eq, K]
  field_simp [(c.step_pos i).ne', (c.lpos hx).ne']

lemma absLK (hx : x ∈ c.k.land.dom) : |c.L i x| * c.K i x = 1 := by
  nth_rw 1 [← abs_of_pos (c.K_pos i hx)]
  rw [← abs_mul, c.LK i hx, sign]
  split <;> simp

/-- The bottom lift will have imaginary part ≈-Q(depth-K/D). -/
lemma margin_ratio (hx : x ∈ c.k.land.dom) (ht : t ∈ Icc c.a c.b) :
    c.K i x / c.det (t, x) ≤ (1 + 4 * c.κ) * c.w := by
  rw [K, ← div_eq_mul_inv]
  rw [div_le_iff₀ (c.D_pos ⟨c.base ht, hx⟩), div_le_iff₀ (c.lpos hx)]
  calc
    _ ≤ 1 + c.κ := by
      unfold step; split
      · exact le_rfl
      · exact le_add_of_nonneg_right c.kpos.le
    _ ≤ _ := by
      -- Use 1+κ ≤ (1+4κ)(1−κ) and the matching condition.
      have := c.kpos
      linear_combination 4 * c.κ * c.ksmall + (1 + 4 * c.κ) * c.rapid hx ht

lemma room_below (hx : x ∈ c.k.land.dom) (ht : t ∈ Icc c.a c.b) :
    2 * c.margin ≤ c.Q (t, x) * c.depth - c.K i x * c.r (t, x) := by
  have hp : (t, x) ∈ c.k.sheet.dom := ⟨c.base ht, hx⟩
  calc
    _ ≤ c.Q (t, x) * (4 * c.κ * c.w) := by
      have hw := c.wide
      have hq := c.Q_pos hp
      have hk := c.kpos
      exact (col_lt (by positivity)
        (by trop [c.nm, c.nk, c.Q_lower hp, c.one, c.wp])).le
    _ ≤ c.Q (t, x) * (c.depth - c.K i x / c.det (t, x)) := by
      apply mul_le_mul_of_nonneg_left _ (c.Q_pos hp).le
      unfold depth; linarith [c.margin_ratio i hx ht]
    _ = _ := by rw [c.r_eq]; ring

lemma L_ni : NearlyInternalOn (c.L i) c.k.land.dom :=
  ((NearlyInternalOn.const _).mul c.green.speed.ni).congr (fun _ _ => c.L_eq i _)

/-- Rate variation across labels is tiny even absolutely. -/
lemma L_veer {v} (hr : MovingDomain.Ray c.k.land x v) :
    Veer (fun z => c.L i (x + z • v)) (c.H⁻¹ ^ 100) := by
  simp only [c.L_eq]
  exact ((Veer.const _).mul (c.green.beat.veer hr)).mono
    (by trop [sign_norm i, c.step_norm i, c.pos])

lemma L_fare {v} (hr : MovingDomain.Ray c.k.land x v) :
    Fare (fun z => c.L i (x + z • v)) ‖c.L i x‖ :=
  (c.L_veer i hr).full.mono (by
    simp only [zero_smul, add_zero, c.L_norm]
    trop [c.one, c.tiny, c.l_bounds hr.mem])

lemma K_fee : MovingDomain.LineExtensionBound c.k.land (c.K i) (c.H * ‖c.w‖) := by
  have n := c.green.speed.ni.inv (fun _ hx => (c.lpos hx).ne')
  refine LineExtensionBound.mk'
    (by trop [c.pos]) ((NearlyInternalOn.const _).mul n) (fun x v hr => ?_)
  have b := (c.green.beat.veer hr).fare_inv (by
    simp only [zero_smul, add_zero]; trop [c.l_bounds hr.mem, c.one, c.tiny])
  exact ((LineExtensionBound.const _ _).mul b).mono (by
    simp only [zero_smul, add_zero]; trop [c.l_bounds hr.mem, c.pos, c.step_norm i])

/-! ## Wave continuation -/

def voice :=
  (c.crest.continuation c.padded (c.depth_gt.trans c.pad_gt).le c.pad_brim).choose

lemma voice_spec :
    MovingDomain.Hol c.voice (slab c.padded (2 * c.h)) ∧
    (∀ t : 𝓡, cre (c.voice t) = c.wave t) ∧
    ∀ z ∈ slab c.padded (2 * c.h),
      ‖c.voice z‖ ≤ c.A / ‖c.w‖ ^ 2 ∧
      (0 ≤ cim z → ‖c.voice z‖ ≤ c.A) ∧
      (cre z ∉ Icc c.e c.g ∨ c.h ≤ cim z → c.voice z = 0) :=
  (c.crest.continuation _ (c.depth_gt.trans c.pad_gt).le c.pad_brim).choose_spec

lemma flash : c.p.Flash c.voice where
  ok := c.pane
  hol := c.voice_spec.1.mono (fun _ hz => hz.2)
  off z hz e := (c.voice_spec.2.2 z hz.2).2.2 (e.imp_right le_of_lt)

lemma voiced : c.p.Note c.k.land (fun _ => c.voice) (c.A / ‖c.w‖ ^ 2) :=
  Pane.Note.fixed c.pane _ c.flash.hol
    (fun _ ht => (c.voice_spec.2.2 _ (c.pane.footer ht).2).1)

/-- Derivative estimate on bottom only. Take a disk fitting in the
extra pad above and below. -/
lemma rate : c.p.Note c.k.land (fun _ => MovingDomain.cz c.voice) (c.A / ‖c.w‖ ^ 4) := by
  refine Pane.Note.fixed c.pane _ (c.flash.hol.differentiate c.pane.opens) (fun t ht => ?_)
  let w := MovingDomain.zz t c.p.bot
  let δ := (c.w : 𝓒) ^ 2
  have iw : cim w = -c.depth := MovingDomain.cim_zz ..
  have nd : ‖δ‖ = ‖c.w‖ ^ 2 := by simp [δ]
  have ok : MapsTo (fun z => w + δ * z) MovingDomain.disk (slab c.padded (2 * c.h)) := by
    intro z hz
    have small : |cim (δ * z)| < c.κ * c.w := col_abs_lt (mul_pos c.kpos c.wide).le
      (by trop [norm_cim_le (δ * z), MovingDomain.norm_le_of_disk hz, nd, c.wp, c.nk, c.tiny, c.one])
    have d : c.κ * c.w < c.depth := (mul_lt_of_lt_one_left c.wide
      (c.ksmall.trans (by norm_num))).trans c.depth_gt
    simp only [slab, mem_ofPred_eq, map_add, iw]
    constructor <;> linarith [abs_lt.mp small, c.pad_gap, c.height]
  have op : IsOpen (slab c.padded (2 * c.h)) := isOpen_Ioo.preimage cim.continuous
  have hol := c.voice_spec.1.comp ((Hol.const ..).add
    ((Hol.const ..).mul (.id _) MovingDomain.isOpen_disk)
      MovingDomain.isOpen_disk) op MovingDomain.isOpen_disk ok
  have bound := hol.cz_bound (fun _ hz => (c.voice_spec.2.2 _ (ok hz)).1) MovingDomain.zero_mem_disk
  have step : HasRegularDerivAlongAt 0 1 (fun z => w + δ * z) δ :=
    ((HasRegularDerivAlongAt.const _).add ((HasRegularDerivAlongAt.const _).mul .id)).of_eq (by simp)
  rw [MovingDomain.cz, ((c.voice_spec.1.cdat op (ok MovingDomain.zero_mem_disk) _).comp
    (f := fun z => w + δ * z) step).eqn] at bound
  simp only [mul_zero, add_zero] at bound
  change ‖MovingDomain.cz c.voice w‖ ≤ _
  trop [bound, c.wp, nd, c.crest.fee.nonneg]

/-- A complete wave times any tall amplitude has mean zero. -/
lemma ends {f A} (hf : MovingDomain.LineExtensionBound c.k.sheet f A) (hx : x ∈ c.k.land.dom) :
    intervalIntegral c.a c.b (fun t => c.wave t * f (t, x)) = 0 := by
  have source := c.flash.mul (c.mast.hol hf hx)
  have zero := source.primitive.dark (c.base (right_mem_Icc.mpr c.ab.le))
    (fun h => c.right.not_ge h.2)
  rw [source.real (c.base (right_mem_Icc.mpr c.ab.le))] at zero
  have sub : uIcc c.a c.b ⊆ c.p.time := c.pane.times
  have n := source.hol.reg.ni.comp NearlyInternalOn.id.ofReal (S := uIcc c.a c.b)
    (fun _ hu => c.pane.real (sub hu))
  refine (intervalIntegral_congr ?_).trans ((intervalIntegral_clm n cre).trans ?_)
  · intro t ht
    dsimp only
    rw [cre_mul, c.mast.real hf hx (sub ht), cre_ofReal, cim_ofReal, mul_zero, sub_zero,
      c.voice_spec.2.1]
  · exact (congrArg cre zero).trans (map_zero _)

end Concert
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
