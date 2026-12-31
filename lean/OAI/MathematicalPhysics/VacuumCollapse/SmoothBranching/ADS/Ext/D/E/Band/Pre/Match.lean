module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Access
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.OreSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dawn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineClimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandPreMatchClip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowFlip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# The match: encoding, then reading the microscopic contributions

Part of the cut full-product control (cf. F.D10). After
`Access`, here we focus on `Signed`.

* Cipher: cell-wise matrix pencil preparing one Igniter letter (two
  edges). Input matrix here is the **inverse** response matrix.
* Open desk: environment for the compiler which has calibrated rates,
  access to placements, and ignition service.
* Encoding: from the bid produce the letter and get microscopic delivery.
  Only the restriction of that inverse matrix where the tiled target
  doesn't vanish needs regularity here.
* Kicks: turn the bid into actual launches; invoice requirements other
  than earning.
* Reading: against a kernel estimate for sales (i.e., the sharp symbol
  theorem on active tuples at the screen), we control the cost of the
  cellwise discrepancy. In this step we account both for integration
  over the lattice of chits and over the clock. Putting cell estimates
  together costs only postage for a near integral (with Mosaic).
* Rate regularity: check the price quotation for the actual
  pilot-and-frame matrix.
* Reading at one spoke: now reading out of the full engine transaction;
  apply the encoding/decoding plus sale estimate. Combine through
  the cell and head sums of that transaction.

Result for `MatchLaw`. Key intermediate results are
`Desk.Opened.collect_cell`, `Color.quote`, `Color.broker`,
`Reading.Checked.paid`, `Broker.signed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Match

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 8192 -- curried Prices etc. on Rx

noncomputable section
open scoped XPay

section

open ZoomCalc T.Glide Place Engine.Microwave
open scoped Classical

variable [Zoom]
abbrev Duo := Fin 2 → KC
def half : K := (2 : K)⁻¹

def stencil (M : KMat 2 2) : Duo →ₗ[K] Duo where
  toFun x i := ∑ j, M i j • x j
  map_add' x y := by funext i; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by funext i; simp [smul_comm _ r]

section
variable (M N : KMat 2 2) (x : Duo)

theorem stencil_apply (i) : stencil M x i = ∑ j, M i j • x j := rfl

theorem stencil_mul : stencil (M * N) x = stencil M (stencil N x) := by
  funext i
  simp only [stencil_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem stencil_one : stencil 1 x = x := by
  funext i
  simp [stencil_apply, Matrix.one_apply]

def notch : Bool → Fin 2
| false => 0
| true => 1

def pat (e : Bool) : Duo := KC.ofK ∘ M.col (notch e)

theorem stencil_pat : ∑ e, x (notch e) • pat M e = stencil M x := by
  funext i
  simp only [stencil_apply, Fin.sum_univ_two, Fintype.sum_bool, notch, pat, Pi.add_apply,
    Pi.smul_apply, Function.comp_apply, smul_eq_mul, Matrix.col_apply]
  rw [add_comm]
  congr 1 <;> rw [mul_comm, Algebra.smul_def] <;> rfl

end

theorem price_half : Price 0 half := by
  unfold half
  zprice []

theorem price_pat {M : KMat 2 2} {q : ℝ} (h : Price q M) (e : Bool) : Price q (pat M e) :=
  fun i => by
    change Price q (((M i (notch e) : K) : KC))
    zprice [h i (notch e)]

theorem slow_K {f : K → KC} {ℓ : ℝ} (r : K) (hf : Slow ℓ f) :
    Slow ℓ (fun t => r • f t) := by
  simp only [Algebra.smul_def]
  exact .mul (.const _) hf

variable [Request] [Design] [Forecast] {b : Book} (a : Atlas b)

def mote (c : a.Cell) (p : KV 4) : K :=
  if a.purpose c = .cut then tile a c p else 0

def cipher (c : a.Cell) (M : KMat 2 2) (p : KV 4) : Duo →ₗ[K] Duo :=
  mote a c p • (half • stencil M)

theorem cipher_apply c M p x :
    cipher a c M p x = stencil M (mote a c p • half • x) := by
  rw [map_smul, map_smul]
  rfl

variable {a} {c : a.Cell} {p : KV 4}

theorem cipher_live {M x} (h : cipher a c M p x ≠ 0) :
    a.purpose c = .cut ∧ tile a c p ≠ 0 ∧ x ≠ 0 := by
  rw [cipher_apply] at h
  unfold mote at h
  split at h
  · exact ⟨‹_›, fun z => h (by simp [z]), fun z => h (by simp [z])⟩
  · simp at h

theorem cipher_back (x) (M : KMat 2 2) (hM : M.det ≠ 0) :
    ∑ e, cipher a c M⁻¹ p x (notch e) • pat M e = mote a c p • half • x := by
  rw [stencil_pat, cipher_apply, ← stencil_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), stencil_one]

theorem cipher_slow {ℓ} {x : K → Duo} {w : K → KC}
    (h : ∀ i, Slow ℓ (fun t => w t * x t i))
    (c : a.Cell) (M) (p) (i) :
    Slow ℓ (fun t => w t * cipher a c M p (x t) i) := by
  simp only [cipher_apply, stencil_apply, Finset.mul_sum, Pi.smul_apply, mul_smul_comm]
  exact .sum fun j _ => slow_K _ (slow_K _ (slow_K _ (h j)))

theorem cipher_price (hm : Mosaic a) {q r : ℝ} {x : Duo} {M : KMat 2 2}
    (hx : Price q x) (hM : a.purpose c = .cut → tile a c p ≠ 0 → x ≠ 0 → Price r M) :
    Price (r + q) (cipher a c M p x) := by
  rcases eq_or_ne (cipher a c M p x) 0 with h | h
  · rw [h]; exact Price.zero
  obtain ⟨h1, h2, h3⟩ := cipher_live h
  rw [cipher_apply, mote, ite_eq_left h1]
  have hz := (hm.price c p).smul (price_half.smul hx)
  rw [zero_add, zero_add] at hz
  intro i
  rw [stencil_apply]
  exact Price.sum fun j _ => (hM h1 h2 h3 i j).smul (hz j)

theorem cipher_lifts {X R : Type} [Reps X R] {s : Set X} {c : X → a.Cell}
    {p : X → KV 4} {u : X → Duo} {M : X → KMat 2 2}
    (hm : Mosaic a) (hr : a.Readable) (hc : LiftsOn c s) (hp : LiftsOn p s) (hu : LiftsOn u s)
    {q : ℝ}
    (mat : let t := {x ∈ s | a.purpose (c x) = .cut ∧ tile a (c x) (p x) ≠ 0 ∧ u x ≠ 0}
           LiftsOn M t ∧ ∀ x ∈ t, Price q (M x)) :
    LiftsOn (fun x => cipher a (c x) (M x) (p x) (u x)) s := by
  let g x := mote a (c x) (p x) • half • u x
  have live x (n : g x ≠ 0) :
      a.purpose (c x) = .cut ∧ tile a (c x) (p x) ≠ 0 ∧ u x ≠ 0 := by
    unfold g mote at n
    split at n
    · exact ⟨‹_›, fun z => n (by simp [z]), fun z => n (by simp [z])⟩
    · simp at n
  have m : LiftsOn (fun x => mote a (c x) (p x)) s :=
    .if_then_else ((hc.post hr.purpose).eq (.const _)) ((hc.pair hp).post hm.lift) (.const _)
  have hg : LiftsOn g s := m.smul ((LiftsOn.const _).smul hu)
  simp only [cipher_apply]
  refine clip hg ?_ ?_
  · refine LiftsOn.pi fun i => ?_
    simp only [stencil_apply]
    have l := mat.1.mono (show {x ∈ s | g x ≠ 0} ⊆ _ from fun x e => ⟨e.1, live x e.2⟩)

    exact LiftsOn.sum fun j _ => (l.entry i j).smul ((hg.apply j).mono (fun _ h => h.1))
  · intro r
    refine ⟨-q + r, fun x hx h => ?_⟩
    change High r (stencil (M x) (g x))
    rcases eq_or_ne (g x) 0 with n | n
    · rw [n, map_zero]; exact High.zero
    refine high_pi_iff.mpr fun i => ?_
    rw [stencil_apply, ← add_neg_cancel_left q r]
    exact High.sum fun j _ => (mat.2 x ⟨hx, live x n⟩ i j).smul_high (h.apply j)

theorem cipher_valid (hm : Mosaic a) {u : K → KV 4 → Duo} {w : Engine.Aurora.Widths}
    (hu : ∀ i, Text.Valid b (fun v p => u v p i) w)
    (wx : b.blank ≤ w.x)
    {M : KV 4 → KMat 2 2}
    (mat : ∀ v p, a.purpose c = .cut → tile a c p ≠ 0 → u v p ≠ 0 →
      Hol M (box (w.pocket b) p) ∧ ∀ t z, M (slide t z p) = M p)
    (i) (lift : Lifts (fun x : K × KV 4 => cipher a c (M x.2) x.2 (u x.1 x.2) i)) :
    Text.Valid b (fun v p => cipher a c (M p) p (u v p) i) w where
  lift := lift
  deck hv hz v' p := by
    rw [cipher_apply, cipher_apply,
      show u (_ + _) _ = u v' p from funext (fun j => (hu j).deck hv hz v' p)]
    unfold mote
    rw [hm.slide]
    split
    · rcases eq_or_ne (tile a c p) 0 with h | h
      · simp [h]
      rcases eq_or_ne (u v' p) 0 with h' | h'
      · simp [h']
      rw [(mat v' p ‹_› h h').2]
    · simp
  hol v p := by
    let s := disc w.pass v ×ˢ box (w.pocket b) p
    let f (x : K × KV 4) := cipher a c (M x.2) x.2 (u x.1 x.2)
    change Hol (fun x => f x i) s
    by_cases n : ∀ x ∈ s, f x = 0
    · exact (Hol.const 0).congr (fun x hx => congrFun (n x hx).symm i)
    push Not at n
    obtain ⟨x, hx, h⟩ := n
    obtain ⟨h1, h2, h3⟩ := cipher_live h
    have hg := (mat _ _ h1 h2 h3).1
    rw [box_eq hx.2] at hg
    have hm' : Hol (fun x => M x.2) s := hg.comp Hol.id.snd fun _ h => h.2
    have ht : Hol (fun x => tile a c x.2) s :=
      (hm.hol w wx c p).comp Hol.id.snd fun _ h => h.2
    simp only [f, cipher_apply, stencil_apply, mote, ite_eq_left h1, Pi.smul_apply]
    exact Hol.sum fun j _ => (hm'.entryZ i j).smul (ht.smul ((Hol.const _).smul ((hu j).hol v p)))

/-- Putting together individual cells. Each-cell errors earn `q`;
summing over neighbors we lose at most postage. One sign only, hence half. -/
theorem collect (hm : Mosaic a) (hr : a.Readable) (p : KV 4)
    (r : Duo) (support : r ≠ 0 → a.Zone .cut (a.day p) ∧ b.dial.Ap b.ann 601 (p 3))
    {f : a.Cell → Duo} (hl : Lifts f)
    (close : ∀ c, f c ≠ 0 → a.Close c p)
    {q : ℝ}
    (localBill : ∀ c, a.Close c p →
      Price q (f c - mote a c (a.pull c p) • half • r)) :
    Price (q - b.postage) ((∫ᶻ c, f c ∂tabZ _) - half • r) := by
  let g c := mote a c (a.pull c p)
  have cov : integralZ (tabZ _) g • half • r = half • r := by
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    obtain ⟨hz, ha⟩ := support h
    rw [show integralZ _ g = 1 from hm.cover hz ha, one_smul]
  have lg : Lifts g :=
    .if_then_else (hr.purpose.eq (.const _))
      ((LiftsOn.id.pair (.const _)).post hm.liftPull) (.const _)
  rw [← cov, ← integralZ_smul_const, ← integralZ_sub]
  have away c (h : ¬ a.Close c p) : f c - g c • half • r = 0 := by
    have h₁ : f c = 0 := by_contra fun n => h (close _ n)
    have h₂ : tile a c (a.pull c p) = 0 := by_contra fun n => h (hm.window (hm.focus n))
    simp [g, mote, h₁, h₂]

  refine hm.near (hl.sub (lg.smul (.const _))) (fun c => ?_) p ?_
  · by_cases h : a.Close c p
    · exact localBill c h
    rw [away c h]
    exact Price.zero
  · exact fun c n => by_contra fun h => n (away c h)

end

section

open ZoomCalc Place Engine Engine.Aurora Engine.Kiln Engine.Microwave Igniter
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! ## Compiling desired bid into launches

For modularity we reason about the desk doing the compilation against
a quoted price; we don't need to know how the matrix is computed
to write the bids and get all the Igniter guarantees.
-/

structure Booking (j : Jar b) (c : j.a.Cell) (t : Target b.page) (k T : K) : Prop where
  works : j.a.works c (.cut t)
  knot : k ≠ 0
  raw : ∃ z, RawBudget b.f j.g 0 (t.spoke k T z)

structure Quote (j : Jar b) (c : j.a.Cell) (t : Target b.page) (k T : K)
    (p : KV 4) : Prop extends Booking j c t k T where
  win : p ∈ Glass.window b.d (j.a.y c)
  spot : p ∈ Spot j t.hue

/-- Per-letter bookkeeping and calibration. -/
structure Desk (j : Jar b) where
  board : Board j.a
  kit : Kit j.a
  tariff : ℝ
  pigment : j.a.Cell → Target b.page → K → K → KV 4 → KMat 2 2

namespace Desk

variable {j : Jar b} (d : Desk j)

abbrev low := d.tariff - 100 * b.i 10
abbrev high := -d.tariff - 100 * b.i 10
abbrev postage := d.low + fee b
open T.Glide in
structure Open : Prop where
  sound : (agenda j 0.6).Sound
  kit : Kit.Valid j d.board 0.6 d.kit
  supply : Supply j d.board
  mosaic : Mosaic j.a
  view : j.a.View
  blink : Blink j.a
  auth : ∀ (t : Target b.page) (p : KV 4), p ∈ Spot j t.hue →
    j.hard .cut (b.ann.pocketChart p) t.hue → b.dial.Ap b.ann 601 (p 3) ∧
    ∀ c, j.a.purpose c = .cut → p ∈ Glass.window b.d (j.a.y c) →
      d.board c t ∧ Lit j.a (j.hard .cut) c t
  min : -(b.f * b.page.v 220) ≤ d.low - 4 * b.pulse
  rates {c t k T p} : Quote j c t k T p →
    Price d.high (d.pigment c t k T p) ∧ Price d.low (d.pigment c t k T p)⁻¹ ∧
    (d.pigment c t k T p).det ≠ 0
  lift (t) : LiftsOn
    (fun x : j.a.Cell × K × K × KV 4 => (d.pigment x.1 t x.2.1 x.2.2.1 x.2.2.2)⁻¹)
    {x | Quote j x.1 t x.2.1 x.2.2.1 x.2.2.2}
  regular {c t k T p} : Quote j c t k T p →
    Hol (fun p => (d.pigment c t k T p)⁻¹) (box ((age.widths b).pocket b) p) ∧
    ∀ τ z, d.pigment c t k T (slide τ z p) = d.pigment c t k T p

omit [Request] [Design] [Forecast] in
lemma shift {x y : K} (h : central x) (e : y - x ≺ₖ₀ 1) : central y := by
  have step {a b c : K} (ha : max a 0 ≺ₖ₀ 1) (hc : c ≺ₖ₀ 1) (he : b = a + c) :
      max b 0 ≺ₖ₀ 1 := by
    subst b
    exact KBound.trans_little (.of_le (le_max_right _ _) (max_le
      (add_le_add (le_max_left _ _) (le_abs_self _))
      (add_nonneg (le_max_right _ _) (abs_nonneg _)))) (ha.add hc.abs)
  exact ⟨step h.1 e.neg (by abel), step h.2 e (by abel)⟩

lemma zone (a : Atlas b) {x : K} (h : central x) : a.Zone .cut x := by
  have step {w : K} (hw : max w 0 ≺ₖ₀ 1) : w ≤ 1 / 10 := by
    apply (le_max_left w 0).trans ((le_abs_self _).trans ?_)
    simpa only [map_div₀, map_one, map_ofNat] using
      (kstrict_one_iff.mp (hw.strict one_ne_zero) (1 / 10) (by norm_num)).le
  have m := step h.1
  have n := step h.2
  exact abs_le.mpr ⟨le_trans (by norm_num) (sub_le_comm.mp m),
    le_trans (sub_le_iff_le_add.mp n) (by norm_num)⟩

lemma focused {a : Atlas b} (ha : Pane a) {p c} (h : Focus a c p)
    (hc : central (a.day p)) : central (a.rho c) := by
  apply shift hc
  have long : Low 0 a.stretch := by
    rw [low_iff_kbound, mon_zero]
    exact ha.venue.long.bound.mono (Ultra.Budget.base_le _)
  have δ : ExactPrice b.d b.δ := .mon _
  have scale : Low (2 * b.d) (a.stretch * b.δ ^ 2) := by
    simpa only [Nat.cast_ofNat, zero_add] using long.mul (δ.pow 2).low
  have h₁ := (h.1.div scale).high (show 0 < tileX b - 2 * b.d by
    unfold tileX; xpay b.yr.pos [])
  rw [high_iff_kstrict, mon_zero, a.depth_eq, sub_div, mul_div_cancel_right₀ _ scale.ne_zero,
    sub_sub_eq_add_sub] at h₁
  rw [Atlas.day, FieldData.day, sub_sub_eq_add_sub, add_comm]
  exact h₁.down.little

/-- The written bid on a cell. -/
def encode : Rx b.page →ₗ[K] Letter j.a where
  toFun r c t e k T z v p :=
    cipher j.a c (d.pigment c t k T p)⁻¹ p (r t k T z v p) (notch e)
  map_add' _ _ := by
    funext c t e k T z v p
    simp
  map_smul' _ _ := by
    funext c t e k T z v p
    simp

/-- Bid and open desk, together for convenience. -/
structure Opened (r : Rx b.page) : Prop extends d.Open where
  valid : Rx.Valid j r
  price : Price (fee b) r

structure Impression (c : j.a.Cell) (t : Target b.page) (k T z : K) (p : KV 4) : Prop
    extends Quote j c t k T p where
  focus : Focus j.a c p
  early : central (j.a.rho c)
  tone : Raw b.f j.g 0 t.hue (tone t k T z)
  lit : Lit j.a (j.hard .cut) c t
  board : d.board c t

variable {d} {r : Rx b.page} {c : j.a.Cell} {t : Target b.page}
  {e : Bool} {k T z v : K} {p : KV 4}

namespace Opened

variable (h : d.Opened r)
include h
lemma support (n : r t k T z v p ≠ 0) :
    j.a.Zone .cut (j.a.day p) ∧ b.dial.Ap b.ann 601 (p 3) := by
  obtain ⟨_, _, _, _, _, spot, hard, day⟩ := h.valid.supp n
  exact ⟨zone _ day, (h.auth _ _ spot hard).1⟩

lemma active (cut : j.a.purpose c = .cut) (f : tile j.a c p ≠ 0)
    (n : r t k T z v p ≠ 0) : d.Impression c t k T z p := by
  obtain ⟨_, _, _, knot, raw, spot, hard, day⟩ := h.valid.supp n
  have focus := h.mosaic.focus f
  have win := h.mosaic.window focus
  obtain ⟨board, lit⟩ := (h.auth _ _ spot hard).2 _ cut win
  exact {
    works := h.supply.works board
    knot
    raw := ⟨_, raw⟩
    win
    spot
    focus
    early := focused h.supply.pane focus day
    tone := by
      have t0 := raw t.hue
      rw [t.spoke_hue] at t0
      exact t0
    lit
    board
  }

lemma impression (n : d.encode r c t e k T z v p ≠ 0) :
    d.Impression c t k T z p := by
  change cipher j.a c (d.pigment c t k T p)⁻¹ p (r t k T z v p) (notch e) ≠ 0 at n
  obtain ⟨cut, f, live⟩ := cipher_live (Function.ne_iff.mpr ⟨_, n⟩)
  exact h.active cut f live

lemma impress (n : d.encode r c t e k T z ≠ 0) :
    ∃ p, d.Impression c t k T z p := by
  obtain ⟨v, m⟩ := Function.ne_iff.mp n
  exact ⟨_, h.impression (Function.ne_iff.mp m).choose_spec⟩

lemma lifts {X R : Type} [Reps X R] {s : Set X} {c : X → j.a.Cell} {k T z v : X → K}
    {p : X → KV 4}
    (hc : LiftsOn c s) (hk : LiftsOn k s) (hT : LiftsOn T s)
    (hz : LiftsOn z s) (hv : LiftsOn v s) (hp : LiftsOn p s)
    (map : ∀ x ∈ s, IntK (k x) ∧ IntK (T x) ∧ IntK (z x)) :
    LiftsOn (fun x => d.encode r (c x) t e (k x) (T x) (z x) (v x) (p x)) s := by
  refine (cipher_lifts (M := fun x => (d.pigment (c x) t (k x) (T x) (p x))⁻¹)
    h.mosaic h.supply.pane.venue.read hc hp
    ((h.valid.lifts t).comp (hk.pair (hT.pair (hz.pair (hv.pair hp)))) map)
    (q := d.low) ?_).apply (notch e)
  refine ⟨(h.lift t).comp (f := fun x => (c x, k x, T x, p x))
    ((hc.pair (hk.pair (hT.pair hp))).mono fun _ x => x.1) ?_, ?_⟩
  · exact fun x hx => (h.active hx.2.1 hx.2.2.1 hx.2.2.2).toQuote
  · exact fun x hx => (h.rates (h.active hx.2.1 hx.2.2.1 hx.2.2.2).toQuote).2.1

lemma one (hk : IntK k) (hT : IntK T) (hz : IntK z) :
    Letter.One j d.board 0.6 d.postage c t k T z (d.encode r c t e k T z) where
  text := cipher_valid h.mosaic (h.valid.text t k T z) h.sound.x.1
    (M := fun p => (d.pigment c t k T p)⁻¹)
    (fun _ _ cut f n =>
      let reg := h.regular (h.active cut f n).toQuote
      ⟨reg.1, fun τ z => congrArg Inv.inv (reg.2 τ z)⟩)
    (notch e)
    (h.lifts (.const _) (.const _) (.const _) (.const _)
      LiftsOn.id.fst LiftsOn.id.snd fun _ _ => ⟨hk, hT, hz⟩)
  focus n := (h.impression n).focus
  price v p := by
    have px : Price (fee b) (r t k T z v p) := h.price t k T z v p
    exact (cipher_price (M := (d.pigment c t k T p)⁻¹) h.mosaic px
      fun cut f n => (h.rates (h.active cut f n).toQuote).2.1).apply (notch e)
  install n := (h.impress n).choose_spec.board
  hard n := (h.impress n).choose_spec.lit
  knot n := (h.impress n).choose_spec.knot
  raw n := (h.impress n).choose_spec.tone

lemma letter : Letter.Valid j d.board 0.6 d.postage (d.encode r) where
  lift _ _ := h.lifts LiftsOn.id.fst LiftsOn.id.snd.fst.fst
    LiftsOn.id.snd.fst.snd.fst LiftsOn.id.snd.fst.snd.snd
    LiftsOn.id.snd.snd.fst LiftsOn.id.snd.snd.snd fun x (hx : CartInt _) => by
      simpa only [cartInt_prod, cartInt_k] using hx
  one _ _ _ := h.one
  slow c t e {k T z} v p hk hT hz :=
    cipher_slow (x := fun n => r t k T (z + n * k) v p)
      (h.valid.slow t hk hT hz v p)
      c (d.pigment c t k T p)⁻¹ p (notch e)

/-- Marker delivers the bid, including the live property we will use
to control any tuple which can contribute in decoding. -/
lemma sent :
    Shot.Sends j d.board 0.6 d.postage d.kit.spare (d.kit.draw (d.encode r)) (d.encode r) :=
  h.kit.sends h.letter

end Opened
end Desk

/-! ## Making kicks

The blanks do not depend on the bid; one marker carries the written bid.
The launch pair adding the flipped conjugate imposes the real condition;
our positive component already has half the desired output.
-/

def surcharge (b : Book) (i : Part) :=
  b.cutLeaf - if i = dims.mark then (Rung.order : ℝ) * b.cutLeaf else 0

def bonus (b : Book) (i : Part) : KC := KC.ofK (mon (surcharge b i))

def toneColor (b : Book) (i : Part) : Duo := ![bonus b i, 0]

lemma sum_surcharge (b : Book) : ∑ i, surcharge b i = 0 := by
  have : Fintype.card Part = Rung.order := ZMod.card dims.order
  simp [surcharge, Finset.sum_sub_distrib, this]

lemma prod_bonus (b : Book) : ∏ i, bonus b i = 1 := by
  have p (s : Finset Part) : ∏ i ∈ s, bonus b i = KC.ofK (mon (∑ i ∈ s, surcharge b i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ih, mon_add, KC.ofK_mul]; rfl
  rw [p, sum_surcharge, mon_zero, KC.ofK_one]

variable {a : Atlas b}

def positive (i : Part) : Shot a →ₗ[K] Kick a where
  toFun f := f.spark (fun _ _ => toneColor b i)
  map_add' _ _ := by funext k u; simp [Shot.spark, add_smul]
  map_smul' _ _ := by funext k u; simp [Shot.spark]

def burn (i : Part) : Shot a →ₗ[K] Kick a :=
  positive i + Kick.flipLinear.comp (positive i)

section
variable {j : Jar b} {A : Board j.a} {i : Part} {f : Shot j.a} {l : Stem j.a} {p : ℝ}

lemma burn_eq : burn i f = positive i f + (positive i f).flip := rfl

lemma positive_ne (n : positive i f l ≠ 0) : f l ≠ 0 :=
  Shot.spark_ne (P := fun _ _ => toneColor b i) n

lemma burn_ne (n : burn i f l ≠ 0) : f l ≠ 0 ∨ f l.flip ≠ 0 := by
  rw [burn_eq, Pi.add_apply] at n
  rcases eq_or_ne (positive i f l) 0 with h | h
  · rw [h, zero_add] at n
    exact Or.inr (positive_ne (Kick.flip_ne.mp n))
  exact Or.inl (positive_ne h)

lemma burn_price (h : Shot.Good j A 0.6 i p f) :
    Price (p + surcharge b i) (burn i f) := by
  have pol : Price (surcharge b i) (toneColor b i) := by
    intro z
    fin_cases z
    · exact (Price.mon _).ofK
    · exact Price.zero
  have pos : Price (p + surcharge b i) (positive i f) :=
    fun l u => (h.price l u).smul pol
  rw [burn_eq]
  exact pos.add (fun l u t => Price.conj (pos l.flip u t))

lemma burn_contract (h : Shot.Good j A 0.6 i p f) (s : (agenda j 0.6).Sound) :
    (agenda j 0.6).Contract (burn i f) :=
  (h.contract (P := fun _ _ => toneColor b i) s (.const _)).pair

lemma burn_cut (h : Shot.Good j A 0.6 i p f) (n : burn i f l ≠ 0) :
    (∃ t e, l.r = (sun t e).hit i) ∧
    (l.x (0, .head) = 1 ∨ l.x (0, .head) = -1) ∧ l.x (0, .knot) ≠ 0 := by
  rcases burn_ne n with m | m
  · obtain ⟨t, e, r, _⟩ := h.ray m
    exact ⟨⟨t, e, r⟩, .inl (h.head m), h.knot m⟩
  · obtain ⟨t, e, r, _⟩ := h.ray m
    exact ⟨⟨t, e, r⟩, .inr (neg_eq_iff_eq_neg.mp (h.head m)), neg_ne_zero.mp (h.knot m)⟩

lemma burn_pos (h : Shot.Good j A 0.6 i p f) (hl : l.x (0, .head) = 1) :
    burn i f l = fun u => f l u • toneColor b i := by
  have eq : (positive i f).flip l = 0 := by
    by_contra n
    have head : -l.x (0, .head) = 1 := h.head (positive_ne (Kick.flip_ne.mp n))
    rw [hl] at head
    norm_num at head
  rw [burn_eq, Pi.add_apply, eq, add_zero]
  rfl

end

namespace Desk
variable {j : Jar b} (d : Desk j) (r : Rx b.page)

/-- Loaded shots. -/
def lights : Salvo j.a :=
  load d.kit.spare (d.kit.draw (d.encode r))

def batch : Batch j.a := fun i => burn i (d.lights r i)

def deal : Match j.a where
  blank i := burn i (d.kit.spare i)
  mark := ((burn dims.mark).comp (d.kit.draw.restrictScalars K)).comp d.encode

lemma send : d.deal.send r = d.batch r := by
  funext i
  unfold Match.send batch lights load
  by_cases hi : i = dims.mark
  · subst i; rw [ite_eq_left rfl, Function.update_self]; rfl
  rw [ite_eq_right hi, Function.update_of_ne hi]
  rfl

def initial (i : Part) := if i = dims.mark then d.postage - 4 * b.pulse else 0

def rate (i : Part) := d.initial i + surcharge b i

lemma pair : (d.batch r).Self := fun _ => Kick.pair_add_flip _

lemma sum_rate : ∑ i, d.rate i = d.postage - 4 * b.pulse := by
  simp [rate, initial, Finset.sum_add_distrib, sum_surcharge]

namespace Opened
variable {d r} (h : d.Opened r)
include h

lemma goods (i : Part) :
    Shot.Good j d.board 0.6 i (d.initial i) (d.lights r i) := by
  unfold initial lights load
  by_cases hi : i = dims.mark
  · subst i; rw [ite_eq_left rfl, Function.update_self]; exact h.sent.good
  rw [ite_eq_right hi, Function.update_of_ne hi]
  exact h.kit.good hi

lemma cut : (d.batch r).Cut := fun {i _} => burn_cut (h.goods i)

lemma good : (d.batch r).Good j age := fun i => burn_contract (h.goods i) h.sound

lemma prices (i : Part) : Price (d.rate i) (d.batch r i) := burn_price (h.goods i)

lemma bound : ∃ q, Price q (d.batch r) := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d.rate, fun i => ?_⟩
  exact (h.prices i).mono (Finset.inf'_le _ (Finset.mem_univ _))

lemma blanks {i : Part} (hi : i ≠ dims.mark) : Price b.cutLeaf (d.batch r i) := by
  simpa only [rate, initial, surcharge, ite_eq_right hi, sub_zero, zero_add] using h.prices i

lemma cost : Price (markFloor b) (d.batch r dims.mark) := by
  refine (h.prices dims.mark).mono ?_
  unfold markFloor rate initial surcharge postage
  rw [ite_eq_left rfl, ite_eq_left rfl]
  linear_combination h.min

lemma spot {c t e x}
    (n : d.lights r dims.mark (c, (sun t e).hit dims.mark, x) ≠ 0) :
    Booking j c t (x (0, .knot)) (x (0, .tick)) ∧ central (j.a.rho c) := by
  rw [lights, load, Function.update_self] at n
  obtain ⟨_, m⟩ := h.impress (h.sent.live n)
  exact ⟨m.toQuote.toBooking, m.early⟩

lemma centered {l} (n : d.lights r dims.mark l ≠ 0) : central (j.a.rho l.c) := by
  obtain ⟨c, r', x⟩ := l
  obtain ⟨t, e, eq, _⟩ := (h.goods dims.mark).ray n
  change r' = _ at eq
  subst r'
  exact (h.spot n).2

lemma early {l} (n : d.batch r dims.mark l ≠ 0) : central (j.a.rho l.c) := by
  rcases burn_ne n with m | m
  · exact h.centered m
  exact h.centered (l := l.flip) m

lemma light (i : Part) {l} (head : l.x (0, .head) = 1) :
    d.batch r i l = fun u => d.lights r i l u • toneColor b i :=
  burn_pos (h.goods i) head

end Opened
end Desk

/-! ## Reading the ink -/

section
variable {m : Menu}

lemma lifts_dated (n : Node m) :
    LiftsOn (fun x : Chit m K => n.Dated x) gridZ.set := by
  have l : Lifts (fun x : Chit m K => n.dateCap x) := by
    refine .pi fun i => ?_
    unfold Node.dateCap
    split
    · exact LiftsOn.id.apply i
    · exact .const _
  refine ((LiftsOn.id.post l).eq_cartInt LiftsOn.id ?_
    (fun _ hx => mem_gridZ_set.mp hx)).congr ?_
  · intro x hx
    refine cartInt_pi.mpr fun i => ?_
    unfold Node.dateCap
    split
    · exact cartInt_pi.mp (mem_gridZ_set.mp hx) i
    · exact .zero
  · exact fun x _ => propext ⟨fun h => h ▸ n.dated x, Node.Dated.eq⟩

lemma lifts_order (t : Target m) {k T z} (hk : IntK k) (hT : IntK T) (hz : IntK z) :
    LiftsOn (Order t k T z) gridZ.set := by
  have h i {a : K} (ha : IntK a) : LiftsOn (fun x : Chit m K => x i = a) gridZ.set :=
    (LiftsOn.id.apply i).eq_cartInt (.const _)
      (fun _ hx => cartInt_pi.mp (mem_gridZ_set.mp hx) i) (fun _ _ => cartInt_k.mpr ha)
  have g : LiftsOn (fun x : Chit m K => (∑ γ, x (0, .foil γ)) = z) gridZ.set := by
    refine (LiftsOn.sum (f := fun γ (x : Chit m K) => x (0, .foil γ))
      (fun _ _ => LiftsOn.id.apply _)).eq_cartInt (.const _) ?_
      (fun _ _ => cartInt_k.mpr hz)
    intro x hx
    exact Finset.sum_induction _ CartInt (fun _ _ => CartInt.add) CartInt.zero
      fun _ _ => cartInt_pi.mp (mem_gridZ_set.mp hx) _
  refine ((lifts_dated (Node.root (.cut t))).and
    ((h (0, .head) .one).and ((h (0, .knot) hk).and ((h (0, .tick) hT).and g)))).congr ?_
  intro x _
  exact propext ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

lemma int_cap (r : Ray m) {x : Chit m K} (hx : CartInt x) : CartInt (r.cap x) := by
  refine cartInt_pi.mpr fun i => ?_
  rw [Ray.cap_at]
  split
  · exact cartInt_pi.mp hx i
  · exact .zero

lemma lifts_cap (r : Ray m) : Lifts (fun x : Chit m K => r.cap x) := by
  refine .pi fun i => ?_
  simp only [Ray.cap_at]
  split
  · exact LiftsOn.id.apply _
  · exact .const _

lemma price_chit {x : Chit m K} {q : ℝ} (h : Ask m) (date : h.node.Dated x)
    (hp : ∀ i, Price q ((h.hit i).cap x)) : Price q x := by
  intro j
  by_cases hj : h.node.Live j
  · have c : ∃ i, held i (tagAt h.node.date j) := by
      cases tagAt h.node.date j with
      | none => exact ⟨0, trivial⟩
      | some t => exact ⟨_, dims.sees_badge t⟩
    obtain ⟨i, hi⟩ := c
    have part : (h.hit i).part = i := dims.part_hit h.edge i
    have sees : (h.hit i).Sees j := ⟨hj, part.symm ▸ hi⟩
    have := (hp i).apply j
    rwa [Ray.cap_at, ite_eq_left sees] at this
  rw [date j hj]
  exact Price.zero

lemma cap_order {x : Chit m K} {k T z} {t : Target m}
    (o : Order t k T z x) (e : Bool) (i : Part) :
    let y := ((sun t e).hit i).cap x
    y (0, .head) = 1 ∧ y (0, .knot) = k ∧ y (0, .tick) = T := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Ray.cap_at, ite_eq_left ⟨le_rfl, trivial⟩, o.head]
  · rw [Ray.cap_at, ite_eq_left ⟨le_rfl, trivial⟩, o.knot]
  · rw [Ray.cap_at, ite_eq_left ⟨le_rfl, trivial⟩, o.tick]
end
/-- Target and cell for the estimate on a positive-head contribution,
including a choice of lift in pocket angle. -/
structure Case (j : Jar b) where
  c : j.a.Cell
  t : Target b.page
  k : K
  T : K
  z : K
  v : K
  p : KV 4

namespace Case
variable {j : Jar b} (q : Case j) (F : Batch j.a)

structure Right : Prop where
  knot : IntK q.k
  tick : IntK q.T
  foil : IntK q.z
  win : q.p ∈ j.a.window q.c
  spot : q.p ∈ Spot j q.t.hue

abbrev ask (e : Bool) := sun q.t e
abbrev order := Order q.t q.k q.T q.z
abbrev spark (e) := F.strike q.c (q.ask e)
abbrev loc (e i ξ) := Aurora.mark j.a q.c ((q.ask e).hit i) ξ q.p q.v

def color (x : Chit b.page K) (ξ : K) : KC :=
  KC.phase (j.a.bar q.c (.cut q.t) (x (0, .cash) * b.mz) ξ q.p -
    2 * K.pi * j.g.pool q.t.pool * q.z)

/-- Model sale, microscopic contribution. -/
def stroke (e : Bool) (x : Chit b.page K) (ξ : K) : KC :=
  q.color x ξ * ∏ i, q.spark F e x i (q.loc e i ξ) 0

def ink (e : Bool) (x : Chit b.page K) (ξ : K) : KC :=
  if q.order x then q.stroke F e x ξ else 0

def Active (e x) := q.order x ∧ ∀ i, q.spark F e x i ≠ 0

variable {q F} {e : Bool} {x : Chit b.page K}

lemma Active.of_ink (n : q.ink F e x ≠ 0) : q.Active F e x := by
  obtain ⟨ξ, hx⟩ := Function.ne_iff.mp n
  rw [ink, Pi.zero_apply] at hx
  split at hx
  · refine ⟨‹_›, fun i h => ?_⟩
    unfold stroke at hx
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) i (Finset.mem_univ _)
      (by rw [h]; rfl)
  exact (hx rfl).elim

-- Here we adapt the microwave wallet beam-lifting argument.

lemma Right.lifts_loc (r : q.Right) (w : j.a.View) (e i) : Lifts (q.loc e i) := by
  have l := (LiftsOn.const q.c).pair
    ((LiftsOn.const ((q.ask e).hit i).node.job).pair
      ((LiftsOn.id (A := K) (U := Set.univ)).pair (.const q.p)))
  have y k := (w.unroll.comp l (fun _ _ => r.win)).apply k
  refine .pi fun k => ?_
  fin_cases k
  · exact ((y _).sub ((LiftsOn.const _).mul (y _))).sub (.const _)
  · exact ((y _).sub ((LiftsOn.const _).mul (y _))).sub ((LiftsOn.const _).mul (y _))
  · exact l.post w.time
  · exact .const _

lemma Right.lifts_color (r : q.Right) (w : j.a.View) :
    Lifts (Function.uncurry q.color) := by
  have l : Lifts (fun x : Chit b.page K × K =>
      (q.c, Job.cut q.t, x.1 (0, .cash) * b.mz, x.2, q.p)) :=
    .pair (.const _) (.pair (.const _) (.pair ((LiftsOn.id.fst.apply _).mul (.const _))
      (LiftsOn.id.snd.pair (.const _))))
  exact ((w.bar.comp l (fun _ _ => r.win)).sub (.const _)).phase

lemma Right.lifts_ink (r : q.Right) (w : j.a.View) (g : F.Good j age) (e) :
    LiftsOn (Function.uncurry (q.ink F e)) (gridZ.set ×ˢ unitZ.set) := by
  have l (i) : LiftsOn (fun x : Chit b.page K × K => q.spark F e x.1 i (q.loc e i x.2) 0)
      (gridZ.set ×ˢ unitZ.set) := by
    have a : LiftsOn (fun x : Chit b.page K × K =>
        (leg q.c (q.ask e) x.1 i, q.loc e i x.2)) (gridZ.set ×ˢ unitZ.set) :=
      .pair (.pair (.const _) (.pair (.const _) (LiftsOn.id.fst.post (lifts_cap _))))
        (LiftsOn.id.snd.post (r.lifts_loc w _ _))
    exact ((g i).call.setUp.lift.comp a fun x hx k => cartInt_k.mp <| cartInt_pi.mp
      (int_cap _ (mem_gridZ_set.mp hx.1)) k).apply _
  exact LiftsOn.if_then_else ((lifts_order q.t r.knot r.tick r.foil).comp LiftsOn.id.fst
    (fun _ hx => hx.1)) ((LiftsOn.id.post (r.lifts_color w)).mul (Bridges.lifts_prod l))
    (.const _)

lemma Active.price (a : q.Active F e x) (g : F.Good j age)
    (s : (agenda j 0.6).Sound) : Price (-b.i 4) x := by
  apply price_chit (q.ask e) a.1.dated
  intro i
  refine ((g i).call.setUp.fit (a.2 i)).budget.price.mono ?_
  change -b.i 4 ≤ -cost b (agenda j 0.6).program.level
  unfold Engine.Aurora.cost
  apply neg_le_neg
  exact le_trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl s.program.level.2) (by eprice [b.yr.pos])) (by eprice [b.yr.pos])

end Case

namespace Desk.Opened

variable {j : Jar b} {d : Desk j} {r : Rx b.page} (h : d.Opened r)
variable {q : Case j} {x : Chit b.page K} {e : Bool}

include h

lemma spark_eq (o : q.order x) (i) :
    q.spark (d.batch r) e x i = fun u =>
      d.lights r i (leg q.c (q.ask e) x i) u • toneColor b i :=
  h.light _ (cap_order o e i).1

lemma booked (a : q.Active (d.batch r) e x) : Booking j q.c q.t q.k q.T := by
  have n := a.2 dims.mark
  rw [h.spark_eq a.1] at n
  have m : d.lights r dims.mark (leg q.c (q.ask e) x dims.mark) ≠ 0 :=
    fun he => n (by rw [he]; funext u; simp)
  obtain ⟨_, k, t⟩ := cap_order a.1 e dims.mark
  rw [← k, ← t]
  exact (h.spot m).1

lemma stroke_eq (o : q.order x) (ξ) :
    q.stroke (d.batch r) e x ξ =
      q.color x ξ * flakes (d.lights r) q.c (q.ask e) x ξ q.p q.v := by
  unfold Case.stroke
  simp only [h.spark_eq o, Pi.smul_apply, toneColor, Matrix.cons_val_zero, smul_eq_mul,
    Finset.prod_mul_distrib, prod_bonus, mul_one]
  rfl

lemma imprint (q : Case j) (e) (ξ) :
    (∫ᶻ x, q.ink (d.batch r) e x ξ ∂gridZ) =
    receipt j (d.lights r) q.c q.t e q.k q.T q.z ξ q.p q.v := by
  apply integralZ_congr
  intro x _
  simp only [Case.ink, Case.order]
  split
  · exact h.stroke_eq ‹_› _
  · rfl

end Desk.Opened

abbrev bonusPrice (b : Book) := fee b + 2 * b.i 10

lemma bonus_pay (b : Book) :
    fee b + b.i 10 ≤ bonusPrice b - b.postage := by eprice [b.yr.pos]

namespace Desk
variable {j : Jar b} (d : Desk j) (r : Rx b.page)

abbrev income := (∑ i, d.rate i) - d.tariff + b.i 11

lemma sale_gain : bonusPrice b + b.i 9 ≤ d.income := by
  rw [income, d.sum_rate]
  eprice [b.yr.pos]

lemma postage_gain : bonusPrice b ≤ d.postage + 0.1 * b.d + d.high := by
  have g : 202 * b.i 10 ≤ 0.1 * b.d := by eprice [b.yr.pos]
  unfold bonusPrice postage high low
  linear_combination g

abbrev imprintAt (q : Case j) (e) := d.encode r q.c q.t e q.k q.T q.z q.v q.p

abbrev column (q : Case j) := pat (d.pigment q.c q.t q.k q.T q.p)

structure Sold (q : Case j) (e : Bool) (f : Chit b.page K → Duo) : Prop where
  lift : LiftsOn f gridZ.set
  active {x} : CartInt x → f x ≠ 0 → q.Active (d.batch r) e x
  sale {x} : CartInt x → q.Active (d.batch r) e x →
    Price d.income (f x - integralZ unitZ (q.stroke (d.batch r) e x) • d.column q e)

variable {d r} {q : Case j} {e : Bool} {f : Chit b.page K → Duo}

lemma Sold.stroke (s : d.Sold r q e f) (x) (hx : CartInt x) :
    Price (bonusPrice b + b.i 9)
      (f x - integralZ unitZ (q.ink (d.batch r) e x) • d.column q e) := by
  by_cases a : q.Active (d.batch r) e x
  · have : q.ink (d.batch r) e x = q.stroke (d.batch r) e x :=
      funext fun _ => ite_eq_left a.1
    rw [this]
    exact (s.sale hx a).mono d.sale_gain
  have h₁ : f x = 0 := by_contra fun n => a (s.active hx n)
  have h₂ : q.ink (d.batch r) e x = 0 := by_contra fun n => a (.of_ink n)
  change q.ink _ _ _ = fun _ => 0 at h₂
  rw [h₁, h₂, integralZ_zero, zero_smul, sub_self]
  exact Price.zero

namespace Opened
variable (h : d.Opened r)
include h

lemma support_ink (s : d.Sold r q e f) (x) (hx : CartInt x) (n : ¬ Price (-b.i 4) x) :
    f x = 0 ∧ q.ink (d.batch r) e x = 0 := by
  have m : ¬ q.Active (d.batch r) e x := fun a => n (a.price h.good h.sound)
  exact ⟨by_contra fun u => m (s.active hx u), by_contra fun u => m (.of_ink u)⟩

variable [GenericTheory] [IntegrationTheory]

lemma read (u : q.Right) (s : d.Sold r q e f) (bkg : Booking j q.c q.t q.k q.T) :
    Price (bonusPrice b) (integralZ gridZ f - d.imprintAt r q e • d.column q e) := by
  have vis : Visit j.a q.c (q.ask e) := ⟨bkg.works, rfl⟩
  have ls : LiftsOn (fun ξ => stamp j.a q.c (q.ask e) ξ q.p) unitZ.set :=
    ((LiftsOn.const q.c).pair ((LiftsOn.const (q.ask e)).pair (LiftsOn.id.pair (.const q.p)))).post
      h.blink.stamp_lift
  refine decoding b h.supply.pane.pos s.lift (u.lifts_ink h.view h.good e)
    (h.support_ink s) _ ls (h.blink.stamp_unit vis u.win)
    (price_pat (h.rates ⟨bkg, u.win, u.spot⟩).1 _) s.stroke ?_ d.postage_gain
  intro ξ hξ
  rw [h.imprint]
  exact h.sent.delivered u.knot u.tick u.foil hξ u.win

/-- Both edges on one cell. If either an integrand or the tiled
target is nonzero we have a booking. -/
lemma collect_cell (u : q.Right) (F : Bool → Chit b.page K → Duo)
    (s : ∀ e, d.Sold r q e (F e)) :
    Price (bonusPrice b) ((∑ e, integralZ gridZ (F e)) -
      mote j.a q.c q.p • half • r q.t q.k q.T q.z q.v q.p) := by
  by_cases bk : Booking j q.c q.t q.k q.T
  · have det := (h.rates ⟨bk, u.win, u.spot⟩).2.2
    rw [← cipher_back _ _ det, ← Finset.sum_sub_distrib]
    exact Price.sum fun e _ => h.read u (s e) bk
  have l : ∀ e, integralZ gridZ (F e) = 0 := fun e => by
    refine Eq.trans (integralZ_congr fun x hx => ?_) (integralZ_zero gridZ)
    exact by_contra fun n => bk (h.booked ((s e).active (mem_gridZ_set.mp hx) n))
  rw [Finset.sum_eq_zero fun e _ => l e]
  have zero : mote j.a q.c q.p = 0 ∨ r q.t q.k q.T q.z q.v q.p = 0 := by
    unfold mote
    split
    · by_contra! n
      exact bk (h.active ‹_› n.1 n.2).toQuote.toBooking
    · exact Or.inl rfl
  rcases zero with z | z
  · rw [z, zero_smul, sub_self]; exact Price.zero
  · rw [z, smul_zero, smul_zero, sub_self]; exact Price.zero
end Opened
end Desk

end

open ZoomCalc Place Engine Engine.Aurora Engine.Kiln Engine.Microwave Igniter
open G.Head G.Lyre
open scoped Classical Matrix

open Elastic Elastic.ScopeGlass Elastic.Symbol

section
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! ## Pilot quote -/

def pilot (a : Atlas b) (c : a.Cell) (t : Target b.page) :=
  a.pennant c (.root (.cut t)) none

section
variable [Boards] {a : Atlas b}

structure PilotRates (a : Atlas b) (c : a.Cell) (t : Target b.page) : Prop where
  price : Price (-(2*b.i 10)) (pilot a c t)
  inv : Price (-(10*b.i 10)) (pilot a c t)⁻¹
  det : (pilot a c t).det ≠ 0

lemma pilot_rates {c t} (prints : ∀ n, Prints a n) (works : a.works c (.cut t)) :
    PilotRates a c t := by
  have h := (prints (.root (.cut t))).verified (x := none) works trivial (.inl rfl)
  refine ⟨fun i j => ?_, h.inv, h.det.ne_zero⟩
  fin_cases j
  · exact h.badge false 0 i
  · exact h.badge true 0 i

lemma pilot_lifts (prints : ∀ n, Prints a n) (t) :
    LiftsOn (fun c => pilot a c t) {c | a.works c (.cut t)} := by
  have h := (prints (.root (.cut t))).looks (.inl rfl)
  refine .matrix fun i j => ?_
  fin_cases j
  · exact (h false 0).apply i
  · exact (h true 0).apply i

end

/-! ## Rate regularity -/

def pigment (σ : Skin b.page) (a : Atlas b) (c : a.Cell)
    (t : Target b.page) (k T : K) (p : KV 4) :=
  banner σ a c t k T p * pilot a c t

abbrev shelf (b : Book) := (age.widths b).pocket b

lemma small (h : b.Ready) : Atlas.paneWidth b ≤ shelf b := by
  intro i
  fin_cases i <;>
    simp [Atlas.paneWidth, shelf, Widths.pocket, age, Age.cut, Age.widths, Widths.day,
      h.width, Book.fare] <;>
      xpay b.yr.pos []

lemma sticker (b : Book) :
    -(b.f * b.page.v 220) ≤ bannerFee b - 100 * b.i 10 - 4 * b.pulse := by
  eprice [b.yr.pos]

lemma loom {j : Jar b} {σ : Skin b.page} (access : Access j σ)
    {c t k T p} (q : Quote j c t k T p) {r} (hr : r ∈ box (shelf b) p) :
    Quote j c t k T r := by
  have on := (access.pitchfork _).wide q.spot hr
  have bill : Price b.d (r 3 - p 3) :=
    (hr 3).price.mono (show _ ≤ b.d + b.dayX 0.6 by xpay b.yr.pos [])
  exact ⟨q.toBooking, ⟨on.1.depth, (sub_add_sub_cancel (r 3) (p 3) _ ▸ bill.add q.win.2)⟩, on⟩

variable [E.Size] [Socket] {o : Office b} {σ : Skin b.page}

structure Broker (σ : Skin b.page) (d : Desk o.toJar) : Prop extends d.Open where
  shop : Ore.Shop o σ
  dawn : Dawn o
  geometry : o.Geometry
  fee_eq : d.tariff = bannerFee b
  pig : d.pigment = pigment σ o.a

omit [E.Size] [Socket] in
lemma age_ok (b : Book) : age.Valid b := Age.cut_valid b (by norm_num)

section
variable [Boards]

structure Color (o : Office b) (σ : Skin b.page) : Prop where
  access : Access o.toJar σ
  shop : Ore.Shop o σ
  dawn : Dawn o
  ready : b.Ready
  geometry : o.Geometry
  view : o.a.View
  register : o.g.Register b.f
  pane : o.a.Pane
  prints (n) : Prints o.a n

namespace Color
variable {c : o.a.Cell} {t : Target b.page} {k T : K} {p : KV 4}

variable (h : Color o σ)
include h

lemma Rates (q : Quote o.toJar c t k T p) : Ore.Rates σ o.a c t k T p :=
  let raw := q.raw.choose_spec
  h.shop.rates q.works q.knot
    (raw.range h.register (by norm_num) (t.unison_spoke q.knot _ _))
    q.win q.spot

lemma quote (q : Quote o.toJar c t k T p) :
    Price (-bannerFee b - 100 * b.i 10) (pigment σ o.a c t k T p) ∧
    Price (bannerFee b - 100 * b.i 10) (pigment σ o.a c t k T p)⁻¹ ∧
    (pigment σ o.a c t k T p).det ≠ 0 := by
  have f := h.Rates q
  have g := pilot_rates h.prints q.works
  have e : b.i 5 ≤ b.i 10 := by eprice [b.yr.pos]
  have pos : 0 < b.i 10 := by eprice [b.yr.pos]
  rw [pigment, Matrix.mul_inv_rev, Matrix.det_mul]
  refine ⟨(f.price.mul g.price).mono ?_, (g.inv.mul f.inv).mono ?_, mul_ne_zero f.det g.det⟩
  · linear_combination e + 97 * pos.le
  · linear_combination e + 89 * pos.le

abbrev du (σ : Skin b.page) (t : Target b.page) :=
  σ.kit.du t.hue ∘ pin σ t.hue ∘ b.ann.pocketChart
abbrev cov (σ : Skin b.page) (t : Target b.page) :=
  σ.kit.cov t.hue ∘ pin σ t.hue ∘ b.ann.pocketChart
abbrev amp (σ : Skin b.page) (t : Target b.page) :=
  σ.kit.amp t.hue ∘ pin σ t.hue ∘ b.ann.pocketChart

omit h [Boards] [E.Size] [Socket] in
lemma flag (a : Atlas b) (c : a.Cell) :
    banner σ a c t k T p = Bridges.flag
      (a.freq (Node.root (.cut t)))
      (σ.b.reed (t.spoke k T 0)) (a.paneUnit c)
      (a.paneJac c p) (du σ t p) (cov σ t p) (amp σ t p) := rfl

lemma hol [ArcTheory] (q : Quote o.toJar c t k T p) :
    Hol (fun r => (pigment σ o.a c t k T r)⁻¹) (box (shelf b) p) := by
  have f := h.access.pitchfork t.hue
  obtain ⟨u, cv, a⟩ := f.hol q.spot
  have le : box (shelf b) p ⊆ box (Atlas.paneWidth b) p :=
    fun _ hr i => (hr i).mono (small h.ready i)
  have v := h.pane.here q.win
  simp only [pigment, Matrix.mul_inv_rev, flag]
  exact (Hol.const _).mul (Bridges.hol_flag_inv _ _ _
    (v.hol.mono le) (v.hol_det.mono le) u cv a
    (fun _ hr => f.amp (loom h.access q hr).spot)
    (fun _ hr => (h.Rates (loom h.access q hr)).du)
    (fun _ hr => (h.Rates (loom h.access q hr)).compass))

open Rotate T.Glide in
lemma deck (q : Quote o.toJar c t k T p) (τ z : K) :
    pigment σ o.a c t k T (slide τ z p) = pigment σ o.a c t k T p := by
  let R := Iso.az (τ * b.ann.pocketUnit * b.ann.red) (z * b.ann.pocketUnit / 3)
  have turn := (h.access.pitchfork t.hue).turn q.spot τ z
  have u : du σ t (slide τ z p) = R.m *ᵥ du σ t p := turn.1
  have g : cov σ t (slide τ z p) = fun i => R.m *ᵥ cov σ t p i := funext turn.2.1
  have a : amp σ t (slide τ z p) = amp σ t p := turn.2.2
  have m : R.m = _ := Iso.azMat_eq_rotM (z * b.ann.pocketUnit / 3)
  rw [pigment, pigment, flag, flag, (h.pane.here q.win).slide_eq, u, g, a, ← m,
    Bridges.flag_rot _ R.orth]

lemma lift (t) : LiftsOn
    (fun x : o.a.Cell × K × K × KV 4 => (pigment σ o.a x.1 t x.2.1 x.2.2.1 x.2.2.2)⁻¹)
    {x | Quote o.toJar x.1 t x.2.1 x.2.2.1 x.2.2.2} := by
  let s := {x : o.a.Cell × K × K × KV 4 | Quote o.toJar x.1 t x.2.1 x.2.2.1 x.2.2.2}
  have l : LiftsOn id s := LiftsOn.id
  have reed : LiftsOn (fun x => σ.b.reed (t.spoke x.2.1 x.2.2.1 0)) s := by
    refine ((LiftsOn.const (σ.b.hard t.hue / σ.b.alpha ^ 2)).mul
      (l.snd.fst.mul (.const (σ.b.ref t.pool t.vertex)))).congr ?_
    intro x (hx : Quote ..)
    dsimp only [id_eq]
    rw [Roll.reed, Roll.trunk, t.anchor_spoke hx.knot, t.count_spoke hx.knot,
      t.pool_spoke hx.knot, t.vertex_spoke hx.knot]
  obtain ⟨u, cv, a⟩ := (h.access.pitchfork t.hue).lifts
  have map : Set.MapsTo (fun x => x.2.2.2) s (Spot o.toJar t.hue) := fun _ hx => hx.spot
  apply Bridges.lifts_inv _ fun _ hx => (h.quote hx).2.2
  simp only [pigment, flag]
  refine LiftsOn.mul ?_ ((pilot_lifts h.prints _).comp l.fst fun _ hx => hx.works)
  exact Bridges.lifts_flag (.const _) reed (l.fst.post h.pane.unit_lifts)
    (fun _ hx => (h.Rates hx).reed) (fun _ _ => (h.pane.unit _).ne')
    (h.pane.lifts.comp (l.fst.pair l.snd.snd.snd) fun _ hx => hx.win)
    (fun _ hx => (h.pane.here hx.win).det_ne)
    (u.comp l.snd.snd.snd map)
    (cv.comp l.snd.snd.snd map)
    (a.comp l.snd.snd.snd map)
    (fun _ hx => (h.Rates hx).du.ne_zero)

end Color

lemma Color.broker [MosaicLaw] [BlinkLaw] [Igniter.Law] [ArcTheory] (h : Color o σ) :
    ∃ d, Broker (o := o) σ d := by
  obtain ⟨A, supply, auth⟩ := h.access.auth
  obtain ⟨k, hk⟩ := Igniter.Law.get supply (s := 0.6) (by norm_num)
  exact ⟨⟨A, k, bannerFee b, pigment σ o.a⟩, {
    sound := ((age_ok b).showing supply.pane.pos _).sound
    kit := hk
    supply
    mosaic := supply.pane.mosaic
    view := h.view
    blink := supply.pane.blink
    auth
    min := sticker b
    rates := h.quote
    lift := h.lift
    regular := fun q => ⟨h.hol q, h.deck q⟩
    shop := h.shop
    dawn := h.dawn
    geometry := h.geometry
    fee_eq := rfl
    pig := rfl
  }⟩

end

/-! ## Reading at one spoke -/

structure Reading (o : Office b) where
  skin : Skin b.page
  d : Desk o.toJar
  r : Rx b.page
  t : Target b.page
  k : K
  T : K
  z : K
  v : K
  p : KV 4

namespace Reading
variable (q : Reading o)

structure Checked : Prop extends q.d.Opened q.r, Broker q.skin q.d where
  knot_int : IntK q.k
  tick_int : IntK q.T
  foil_int : IntK q.z
  knot : q.k ≠ 0
  spot : q.p ∈ Spot o.toJar q.t.hue

abbrev F := q.d.batch q.r
abbrev X := b.ann.pocketChart q.p
abbrev a := Sky.rest q.v
abbrev bid := q.r q.t q.k q.T q.z q.v q.p
abbrev heard := hear o.toJar q.skin (q.F.fac o).F q.t q.k q.T q.z q.v q.p
abbrev channel := earLin o.toJar q.skin q.t q.k q.T q.z q.v q.p

abbrev pull (c) := o.a.pull c q.p
abbrev near (c) := o.a.Close c q.p

def slot (c : o.a.Cell) : Case o.toJar :=
  ⟨c, q.t, q.k, q.T, q.z, q.v, q.pull c⟩

abbrev coin := Dawn.coin o q.F q.t q.k q.T q.z q.a q.X
abbrev purse := Dawn.purse o q.F q.t q.k q.T q.z q.a q.X
abbrev share := q.channel q.purse
abbrev nib (c e x) := q.channel (q.coin e c x)

def sale (c : o.a.Cell) (e : Bool) (x : Chit b.page K) : Ore.Sun o :=
  ⟨q.F, q.t, e, c, q.k, q.T, q.z, x⟩

namespace Checked
variable {q} (h : q.Checked) {c : o.a.Cell} {e : Bool} {x : Chit b.page K}

include h
lemma solar : Dawn.Solar o age q.F := ⟨age_ok b, rfl, h.good, h.cut, h.bound⟩
lemma invoice : Dawn.Invoice o age q.F q.t q.k q.T q.z q.a q.X :=
  h.dawn.invoice h.solar h.knot h.knot_int h.tick_int h.foil_int _ _ _

lemma orifice : q.p ∈ b.orifice := h.geometry.aperture.shutter h.spot.1

lemma cart (c) : b.ann.pocketChart (q.pull c) = q.X :=
  (h.geometry.atlas.pull h.orifice c).2

lemma spot_pull (c) : q.pull c ∈ Spot o.toJar q.t.hue :=
  ⟨(h.geometry.aperture.lit (h.geometry.atlas.pull h.orifice c).1).mp
    ⟨q.p, h.spot.1, (h.cart c).symm⟩, by rw [h.cart]; exact h.spot.2⟩

lemma right (hc : q.near c) : (q.slot c).Right :=
  ⟨h.knot_int, h.tick_int, h.foil_int, hc, h.spot_pull c⟩

lemma bid_pull (c) : q.r q.t q.k q.T q.z q.v (q.pull c) = q.bid := by
  dsimp only [pull, Atlas.pull]
  rw [mul_left_comm _ b.ann.a]
  refine h.valid.period ?_ _ _ _ _ _ _
  unfold T.Glide.Turn
  rw [mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) K.pi_ne_zero)]
  exact IntK.floor _

omit h [Socket] in
lemma fly (p) : b.fly q.a p = p := by
  funext i
  fin_cases i <;> simp [Book.fly, a, Sky.rest, T.Glide.slide]

-- Speaking implies close cell; compare the Microwave wallet application.

lemma close {θ job} (u : (age.showing o.toJar).Active (q.a, θ, q.X) c job) :
    q.near c := by
  have eye : b.Shutter (b.eye q.X) ∧ b.ann.pocketChart (b.eye q.X) = q.X :=
    Classical.epsilon_spec u.lit
  refine h.geometry.atlas.pull_window h.orifice u.slot.window ?_
  dsimp only [Jar.here]
  rw [fly]
  exact ((h.geometry.atlas.pull (h.geometry.aperture.shutter eye.1) c).2.trans eye.2).symm

lemma live (hx : CartInt x) (n : q.coin e c x ≠ 0) :
    (q.slot c).Active q.F e x ∧ q.near c := by
  obtain ⟨l, _, θ, s⟩ := h.invoice.live hx n
  refine ⟨⟨?_, l⟩, h.close (s dims.mark).active⟩
  unfold coin Dawn.coin at n
  split at n
  · exact ‹Order ..›
  · exact (n rfl).elim

/-- Estimate on one positive-head contribution. -/
lemma right_sale (hx : CartInt x) (a : (q.slot c).Active q.F e x) :
    (q.sale c e x).Right where
  good := h.good
  cut := h.cut
  bound := h.bound
  order := a.1
  int := hx
  knot := h.knot
  active := a.2
  white i u := by
    change (q.slot c).spark (q.d.batch q.r) e x i u 1 = 0
    rw [h.spark_eq a.1]
    simp [toneColor]

lemma bright :
    (KC.ofK ∘ (q.sale c e x).bright q.skin (q.pull c)) =
      q.d.column (q.slot c) e := by
  rw [Desk.column, h.pig, pigment]
  cases e <;> rfl

lemma nib_sale (u : (q.slot c).order x) :
    hear o.toJar q.skin (q.sale c e x).chip.F q.t q.k q.T q.z q.v (q.pull c) =
    q.nib c e x := by
  rw [hear, ite_eq_left ⟨h.knot_int, h.tick_int, h.foil_int⟩, nib, coin, Dawn.coin,
    ite_eq_left (show Order q.t q.k q.T q.z x from u)]
  change _ = ear o.toJar q.skin q.t q.k q.T q.z q.v q.p _
  simp only [ear, ite_eq_left (And.intro h.knot h.spot),
    ite_eq_left (And.intro h.knot (h.spot_pull c)), h.cart]
  rfl

lemma sold (hc : q.near c) (e) : q.d.Sold q.r (q.slot c) e (q.nib c e) where
  lift := ((h.invoice.lift e).comp ((LiftsOn.const c).pair LiftsOn.id)
    (fun _ hx => mem_gridZ_set.mp hx)).linear (q.channel.restrictScalars K)
  active hx n := (h.live hx (fun z => n (by rw [nib, z, map_zero]))).1
  sale {x} hx a := by
    have px := h.shop.sale (q.sale c e x) (h.right_sale hx a)
      (q := q.d.rate) (fun i => h.prices i _) q.v hc (h.spot_pull c)
    rw [h.bright] at px
    rw [← h.nib_sale a.1, Desk.income, h.fee_eq]
    exact px

end Checked

open scoped ZoomCalc.Tablet

def cash (c : o.a.Cell) : Duo :=
  ∑ e, integralZ gridZ (q.nib c e)

lemma read :
    q.share = integralZ (tabZ _) q.cash := by
  simp only [share, purse, Dawn.purse, map_sum, map_integralZ_c]
  exact (integralZ_sum _ _ (fun e c => integralZ gridZ (q.nib c e))).symm

namespace Checked
variable {q} (h : q.Checked)
include h

lemma close_cash (c) (n : q.cash c ≠ 0) : q.near c := by
  by_contra far
  apply n
  refine Finset.sum_eq_zero (f := fun e => integralZ gridZ (q.nib c e)) fun e _ => ?_
  refine Eq.trans (integralZ_congr fun x hx => ?_) (integralZ_zero gridZ)
  have zero : q.coin e c x = 0 :=
    by_contra fun m => far (h.live (mem_gridZ_set.mp hx) m).2
  rw [nib, zero, map_zero]

variable [GenericTheory] [IntegrationTheory]

lemma cash_lift : Lifts q.cash := by
  obtain ⟨t, u, v, w⟩ := compact_grid (A := Chit b.page K) (-b.i 3)
  refine LiftsOn.sum (f := fun e c => integralZ gridZ (q.nib c e)) fun e _ =>
    LiftsOn.integralZ ?_ ⟨t, u, v, ?_⟩
  · exact ((h.invoice.lift e).mono fun _ hx => mem_gridZ_set.mp hx.2).linear
      (q.channel.restrictScalars K)
  · intro c _ x hx n
    change q.nib c e x ≠ 0 at n
    have m : q.coin e c x ≠ 0 := fun z => n (by rw [nib, z, map_zero])
    exact w x hx (h.invoice.live (mem_gridZ_set.mp hx) m).2.1

lemma pays : Price (fee b + b.i 10) (q.share - half • q.bid) := by
  rw [q.read]
  refine (collect h.mosaic h.supply.pane.venue.read q.p q.bid h.support
    h.cash_lift h.close_cash ?_).mono (bonus_pay b)
  intro c hc
  rw [← h.bid_pull c]
  exact h.collect_cell (h.right hc) _ (h.sold hc)

end Checked
/-- Reverse the spoke. -/
def rev : Reading o :=
  { q with k := -q.k, T := -q.T, z := -q.z }

namespace Checked
variable {q} (h : q.Checked)
include h

lemma total : q.heard = q.share + star q.rev.share := by
  rw [heard, hear, ite_eq_left ⟨h.knot_int, h.tick_int, h.foil_int⟩]
  change q.channel (Dawn.charge o q.F q.t q.k q.T q.z q.a q.X) = _
  rw [h.invoice.total (q.d.pair q.r), map_add]
  exact congrArg _ (ear_neg ..)

lemma reverse : q.rev.Checked :=
  { h with
    knot_int := h.knot_int.neg
    tick_int := h.tick_int.neg
    foil_int := h.foil_int.neg
    knot := neg_ne_zero.mpr h.knot }

lemma real : q.rev.bid = star q.bid :=
  funext fun i => h.valid.real _ _ _ _ _ _ i

lemma paid [GenericTheory] [IntegrationTheory] :
    Price (fee b + b.i 10) (q.heard - q.bid) := by
  have a : Price (fee b + b.i 10) (star (q.rev.share - half • q.rev.bid)) :=
    fun i => Price.conj (h.reverse.pays i)
  have e : half • q.bid + star (half • q.rev.bid) = q.bid := by
    rw [h.real, star_smul, star_star, star_trivial, ← add_smul,
      show half + half = (1 : K) by unfold half; norm_num, one_smul]
  rw [h.total, ← e, ← sub_add_sub_comm, ← star_sub]
  exact h.pays.add a

end Checked
end Reading

variable [GenericTheory] [IntegrationTheory]

lemma Broker.signed {d} (h : Broker (o := o) σ d) : Signed o σ d.deal := by
  intro r v price
  rw [d.send]
  have g : d.Opened r := ⟨h.toOpen, v, price⟩
  refine ⟨g.cut, g.good, d.pair r, g.early, g.blanks, g.cost, ?_⟩
  intro t k T z a p
  let q : Reading o := ⟨σ, d, r, t, k, T, z, a, p⟩
  change Price _ (q.heard - q.bid)
  by_cases listen : (IntK k ∧ IntK T ∧ IntK z) ∧ k ≠ 0 ∧ p ∈ Spot o.toJar t.hue
  · exact Reading.Checked.paid (q := q) {
      g, h with
      knot_int := listen.1.1
      tick_int := listen.1.2.1
      foil_int := listen.1.2.2
      knot := listen.2.1
      spot := listen.2.2
    }
  have bid : q.bid = 0 := by
    by_contra n
    obtain ⟨i, j, l, u, _, s, _⟩ := v.supp n
    exact listen ⟨⟨i, j, l⟩, u, s⟩
  have hear : q.heard = 0 := by
    unfold Reading.heard hear
    split
    · rename_i ints
      exact ite_eq_right fun r => listen ⟨ints, r⟩
    · rfl
  rw [bid, hear, sub_self]
  exact Price.zero

omit [E.Size] [Socket] [GenericTheory] [IntegrationTheory] in
lemma stage [FrameTheory] [ShowtimeTheory] {j : Jar b} {r} {s : Sprite b r} {p tests}
    (c : j.a.Record s p tests) (roll : j.g = r) : j.Geometry := by
  subst r
  exact ShowtimeTheory.geometry c

end

public theorem broker
    [Request] [Design] [Forecast] [E.Size] [Socket] [Charter]
    [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
    [Geo.Camera] [Pen.Press] [G.Heads] [Binder]
    [PaneTheory] [BadgeTheory] [ShowtimeTheory]
    [GenericTheory] [IntegrationTheory] [ArcTheory]
    [MosaicLaw] [BlinkLaw] [Igniter.Law] [OreVein]
    [KilnLaw] :
    MatchLaw where
  sell h e access := by
    obtain ⟨s, _, c⟩ := h.guide.sprite
    have color : Color _ _ := {
      access
      shop := OreVein.shop h e
      dawn := KilnLaw.dawn h
      ready := c.ready
      geometry := stage c.toRecord h.guide.roll
      view := c.view
      register := by rw [h.guide.roll]; exact h.guide.credible.receipt.well.register
      pane := PaneTheory.pane c.toRecord
      prints := BadgeTheory.prints c rfl rfl
    }
    obtain ⟨_, start⟩ := color.broker
    exact ⟨_, start.signed⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.Pre.Match.broker

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Match
