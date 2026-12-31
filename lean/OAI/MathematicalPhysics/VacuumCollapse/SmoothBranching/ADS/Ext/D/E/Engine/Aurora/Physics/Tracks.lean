module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics.Fitting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Plane drivers

Prove the driver condition in a secular window. On rails the ruling
vector is constant and approximates the model transport vector; the
stripped amplitude has good width. For sockets the extra oscillations
are permitted but localized to a single speed `κ`, so the ruling
derivative is estimated by the derivative of that plane wave.

Everything is done on top of observable price, width and lift hypotheses
on the field. In particular there's no version of these analytic estimates
for each term in a particular representation, and no need to know that a
price or width is obtained termwise.

We also derive exact speeds and this width on the G tones in a suitable
weather; and prepare the necessary geometric estimates for the windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-! ## Model drivers -/

section

open ZoomCalc Axis Ext.Raw
open scoped Matrix FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

def pulse (κ : K) (z : K4) := KC.phase (κ * z 3)

/-- Width after stripping *both* the secular wave and the residual tone. -/
def Painted (w : Window) (y : MF) (κ : K) (r : ℝ) : Prop :=
  ∀ z ∈ w.S, ∀ i j, Hol (fun z => (pulse κ z)⁻¹ * (w.e z)⁻¹ * y (w.chart z) i j) (disc r z)

/-- Plane geometry. The direction is normalized to last component one.
The accuracy `a` controls the connection and the deviation from
pure plane transport. -/
structure Stripe (w : Window) (v : K4) (a : ℝ) : Prop where
  good : w.Good
  sec : w.secular = true
  amp z : w.amp z = 1
  rich {z} : z ∈ w.S →
    Hol w.jac (disc 0 z) ∧ Hol w.u (disc 0 z) ∧ Hol w.h (disc 0 z)
  direction : Price 0 v
  last : v 3 = 1
  aligned {z} : z ∈ w.S →
    Price a (w.b z • (w.u z *ᵥ w.p z) - fun i => (v i : KC)) ∧
    Price a (w.conn z)

variable {w : Window} {v : K4} {y : MF} {κ : K} {a p r R : ℝ} {D : Set K4}

lemma pulse_ne (κ : K) (z : K4) : pulse κ z ≠ 0 := KC.phase_ne_zero _

lemma pulse_hol [ElemTheory] (cheap : Price (-r) κ) (z : K4) :
    Hol (pulse κ) (disc r z) := by
  refine (hol_phase (κ * z 3)).comp ((Hol.const κ).mul (Hol.id.apply 3)) ?_
  intro u hu
  change High 0 (κ * u 3 - κ * z 3)
  rw [← mul_sub]
  exact neg_add_cancel r ▸ cheap.mul_high (High.apply hu 3)

lemma pulse_dif [ElemTheory] (z : K4) (hv : v 3 = 1) :
    HasDifZ (pulse κ) z v (pulse κ z * (KC.I * ↑κ)) := by
  unfold pulse
  simpa only [zero_mul, zero_add, hv, mul_one, mul_assoc] using
    ((HasDifZ.const κ).mul (HasDifZ.id (x := z) (v := v) |>.apply 3)).phase

lemma soft_of_strip [ElemTheory] {y : K4 → KC}
    (h : ∀ z ∈ w.S, Hol (fun z => (pulse κ z)⁻¹ * (w.e z)⁻¹ * y (w.chart z)) (disc r z))
    (cheap : Price (-w.rate) κ) (hr : r ≤ w.rate) :
    w.Soft y := by
  intro z hz
  refine ((pulse_hol cheap z).mul ((h z hz).mono (disc_anti hr))).congr ?_
  intro u _
  dsimp only
  rw [mul_assoc ((pulse ..)⁻¹), mul_inv_cancel_left₀ (pulse_ne κ u)]

namespace Stripe

private theorem lifts_read {S : Set K4} {u : MF} {h : Screen}
    (hu : LiftsOn u S) (hh : LiftsOn h S) (hy : LiftsOn y S) :
    LiftsOn (fun z => SW.readTT (u z) (h z) (y z)) S := by
  refine .pi fun i => .mul (.const _) ?_
  have hra : LiftsOn (fun z => EE.raise (u z) (h z i)) S :=
    (hu.matMul (hh.apply i)).matMul hu
  exact LiftsOn.sum fun m _ => LiftsOn.sum fun n _ =>
    (hra.entry m n).mul (hy.entry m n)

theorem lifts_label (h : Stripe w v a) (hy : Lifts y) :
    LiftsOn (w.label y) w.S := by
  have g := h.good
  have jt : LiftsOn (fun z => (w.jac z)ᵀ) w.S :=
    .matrix fun i j => g.jac.lifts.entry j i
  have yy := hy.comp g.chart.lifts (fun _ _ => Set.mem_univ _)
  have field : LiftsOn (w.Y y) w.S :=
    g.lifts_inv_e.smul ((LiftsOn.const _).smul ((jt.matMul yy).matMul g.jac.lifts))
  exact (g.inv_amp h.sec).lifts.smul (lifts_read (g.lifts_u h.sec) (g.h h.sec).lifts field)

private theorem hol_matrix {S : Set K4} :
    Hol y S ↔ ∀ i j, Hol (fun z => y z i j) S := by
  change Hol (fun z i j => y z i j) S ↔ _
  simp only [hol_pi_iff]

private theorem hol_read {S : Set K4} {u : MF} {h : Screen}
    (hu : Hol u S) (hh : Hol h S) (hy : Hol y S) :
    Hol (fun z => SW.readTT (u z) (h z) (y z)) S := by
  refine hol_pi_iff.mpr fun i => .mul (.const _) ?_
  have hra : Hol (fun z => EE.raise (u z) (h z i)) S :=
    (hu.mul (hh.apply i)).mul hu
  exact Hol.sum fun m _ => Hol.sum fun n _ =>
    (hol_matrix.mp hra m n).mul (hol_matrix.mp hy m n)

theorem hol_strip (h : Stripe w v a) (nr : 0 ≤ r)
    (hy : Painted w y κ r) {z} (hz : z ∈ w.S) :
    Hol (fun z => (pulse κ z)⁻¹ • w.label y z) (disc r z) := by
  obtain ⟨hj, hu, hh⟩ := h.rich hz
  have d : disc r z ⊆ disc 0 z := disc_anti nr
  have yt : Hol (fun z => ((pulse κ z)⁻¹ * (w.e z)⁻¹) • y (w.chart z)) (disc r z) :=
    hol_matrix.mpr (hy z hz)
  have jt : Hol (fun z => (w.jac z)ᵀ) (disc r z) :=
    hol_matrix.mpr fun i j => (hol_matrix.mp hj j i).mono d
  refine (hol_read (hu.mono d) (hh.mono d)
    ((Hol.const w.scale).smul' ((jt.mul yt).mul (hj.mono d)))).congr ?_
  intro x _
  dsimp only
  rw [mul_smul_comm, smul_mul_assoc, smul_comm w.scale, mul_smul, (SW.lin_readTT _ _).map_smul,
      Window.label, h.amp, inv_one, one_smul]
  rfl

theorem hol_label [ElemTheory] (h : Stripe w v a) (nr : 0 ≤ r) (rR : r ≤ R)
    (cheap : Price (-R) κ) (hy : Painted w y κ r) {z} (hz : z ∈ w.S) :
    Hol (w.label y) (disc R z) :=
  ((pulse_hol cheap z).smul' ((h.hol_strip nr hy hz).mono (disc_anti rR))).congr
    fun x _ => smul_inv_smul₀ (pulse_ne κ x) _

theorem price_label (h : Stripe w v a) {z} (hz : z ∈ w.S)
    (hy : Price p (w.Y y z)) :
    Price (p - 3*w.fee) (w.label y z) := by
  rw [Window.label, h.amp, inv_one, one_smul]
  intro i
  have half : Price 0 (EE.half : KC) := by
    simpa only [EE.half, map_inv₀, map_ofNat] using Price.complex 2⁻¹
  have hu := h.good.light_u z hz
  have hh := (h.good.light_h h.sec z hz).apply i
  have hra := (hu.matMul hh).matMul hu
  refine (half.mul (Price.sum fun m _ => Price.sum fun n _ =>
    (hra.entry m n).mul (hy.entry m n))).mono ?_
  karith

variable [ArcTheory]

private lemma expansion {f : Lane} {z} (hf : HolAt f z) (v : K4) :
    difZ f z v = ∑ i, (v i : KC) • difZ f z (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v, hf.difZ_dir_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (v i) : K4) = v i • Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  rw [e, hf.difZ_dir_smul]
  exact (algebraMap_smul KC _ _).symm

private lemma dv {f : Lane} {z} (hf : HolAt f z) (i : Fin 4) :
    EE.Spot.dv f z i = difZ f z (Pi.single i 1) := by
  funext j
  exact ((hf.hasDifZ (Pi.single i 1)).apply j).difZ

private lemma drive_comparison {z R P} (h : Stripe w v a) (hz : z ∈ w.S)
    (nr : 0 ≤ R)
    (hf : Hol (w.label y) (disc R z))
    (pf : PriceOn (disc R z) P (w.label y)) :
    Price (P - R + a) (w.drive y z - difZ (w.label y) z v) := by
  have ho := hf.at_disc mem_disc_self
  obtain ⟨dir, err⟩ := h.aligned hz
  rw [Window.drive, expansion ho v, add_sub_right_comm, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Price.add (Price.sum fun i _ => ?_)
    ((err.mulVec (pf z mem_disc_self)).mono (by karith [nr]))
  rw [dv ho, ← mul_smul, ← sub_smul]
  refine ((dir.apply i).smul (hf.price_difZ_disc pf mem_disc_self (q := 0) ?_)).mono (by karith)
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

private lemma sound [ElemTheory] {z P} (h : Stripe w v a)
    (hf : Hol (fun z => (pulse κ z)⁻¹ • w.label y z) (disc r z))
    (pf : PriceOn (disc r z) P (w.label y)) :
    Price (P - r) (difZ (w.label y) z v - (KC.I * ↑κ) • w.label y z) := by
  let g : Lane := fun z => (pulse κ z)⁻¹ • w.label y z
  change Hol g _ at hf
  have e (x) : pulse κ x • g x = w.label y x := smul_inv_smul₀ (pulse_ne κ x) _
  have eq := ((pulse_dif z h.last (κ := κ)).smul' ((hf.at_disc mem_disc_self).hasDifZ v)).difZ
  rw [funext e, mul_comm (pulse ..), mul_smul, e] at eq
  rw [eq, add_sub_cancel_left]
  have pg : PriceOn (disc r z) P g := by
    intro x hx
    have q : Price 0 (pulse κ x)⁻¹ := by rw [pulse, ← KC.phase_neg]; exact .phase _
    exact (q.smul (pf x hx)).mono (by karith)
  exact ((Price.phase _).smul (hf.price_difZ_disc pg mem_disc_self h.direction)).mono (by karith)

omit [ArcTheory] in
private theorem price_on (h : Stripe w v a)
    (sub : D ⊆ w.S) (weight : w.Weight D p y) :
    PriceOn D (p - 3*w.fee) (w.label y) :=
  fun z hz => h.price_label (sub hz) (weight.main z hz)

variable [ElemTheory]

theorem tracks_rail [TransferTheory] [FilterTheory] (h : Stripe w v a)
    (rails : ∀ z ∈ w.S, ∃ l, w.rail z = some l ∧ ∀ t, HasDifZ l.curve t 1 v)
    (nr : 0 ≤ r) (rate : r ≤ w.rate) (gap : r + 10003*w.fee ≤ a)
    (paint : Painted w y 0 r) (ly : Lifts y)
    (sub : D ⊆ w.S) (wide : ∀ z ∈ D, disc r z ⊆ D) (cls : w.Closed D)
    (weight : w.Weight D p y) :
    w.Tracks D p y where
  socket _ _ hz e := by obtain ⟨_, e', _⟩ := rails _ (sub hz); rw [e'] at e; cases e
  along _ z hz l hl := by
    have valid := h.good.rail h.sec z (sub hz) l hl
    have hol {x} := h.hol_label nr le_rfl Price.zero paint (z := x)
    refine ⟨fun t => difZ (w.label y) (l.curve t) v, ?_, ?_, ?_⟩
    · have lift := (h.lifts_label ly).difZ_local fun x hx =>
        ⟨h.good.wide x hx, (hol hx).mono (disc_anti rate)⟩
      have step := lift.comp (valid.curve.pair (.const v)) (fun _ ht => ⟨valid.maps ht, trivial⟩)
      exact step
    · obtain ⟨l', hl', slope⟩ := rails z (sub hz)
      rw [hl] at hl'
      cases hl'
      exact fun t ht => (slope t).comp ((hol (valid.maps ht)).at_disc mem_disc_self)
    · intro t ht
      have hx := cls h.sec z hz l hl ht
      have err := h.drive_comparison (sub hx) nr (hol (sub hx))
        ((h.price_on sub weight).subset (wide _ hx))
      dsimp only
      rw [← neg_sub]
      exact err.neg.mono (by karith [gap])

theorem tracks_socket (h : Stripe w v a)
    (rails : ∀ z ∈ w.S, w.rail z = none)
    (nr : 0 ≤ r) (room : 10003*w.fee ≤ a)
    (gap : r + 10003*w.fee ≤ R)
    (cheap : Price (-R) κ)
    (small : PriceOn w.S R w.socket)
    (error : ∀ z ∈ w.S, Price (10003*w.fee) (w.socket z * (KC.I * ↑κ) - 1))
    (paint : Painted w y κ r)
    (sub : D ⊆ w.S) (wide : ∀ z ∈ D, disc r z ⊆ D)
    (weight : w.Weight D p y) :
    w.Tracks D p y where
  socket _ z hz _ := by
    have leR : r ≤ R := by karith [gap, h.good.fee]
    have hs := sub hz
    have cost := h.price_on sub weight
    have pf := cost.subset (wide z hz)
    have beam := h.drive_comparison hs (nr.trans leR) (h.hol_label nr leR cheap paint hs)
      (pf.subset (disc_anti leR))
    have plane := h.sound (h.hol_strip nr paint hs) pf
    rw [← sub_add_sub_cancel (w.socket z • w.drive y z)
      (w.socket z • ((KC.I * ↑κ) • w.label y z)) _, ← smul_sub]
    apply Price.add
    · rw [← sub_add_sub_cancel (w.drive y z) (difZ (w.label y) z v) _, smul_add]
      exact (((small z hs).smul beam).mono (by karith [room])).add
        (((small z hs).smul plane).mono (by karith [gap]))
    · rw [← mul_smul]
      have q := (error z hs).smul (cost z hz)
      rw [sub_smul, one_smul] at q
      exact q.mono (by karith)
  along _ _ hz _ e := by rw [rails _ (sub hz)] at e; cases e

end Stripe

/-- A socket with no speed information is still fine if the input is dark there. -/
lemma dark_soft {y : K4 → KC} (hw : w.Good) (black : ∀ z ∈ w.S, y (w.chart z) = 0) :
    w.Soft y := by
  intro z hz
  refine (Hol.const 0).congr ?_
  intro t ht
  dsimp only
  rw [black t (hw.wide z hz ht), mul_zero]

theorem dark (hw : w.Good)
    (rails : ∀ z ∈ w.S, w.rail z = none)
    (black : ∀ z ∈ w.S, y (w.chart z) = 0) :
    D ⊆ w.S → w.Tracks D p y := by
  intro sub
  have lbl (x) (hx : x ∈ w.S) : w.label y x = 0 := by
    rw [Window.label, Window.Y, Window.metric, black x hx, mul_zero, zero_mul, smul_zero,
      smul_zero, (SW.lin_readTT _ _).map_zero, smul_zero]
  constructor
  · intro _ z hz _
    have dz (i) : EE.Spot.dv (w.label y) z i = 0 := by
      funext j
      suffices HasDifZ (fun x => w.label y x j) z (Pi.single i 1) 0 from this.difZ
      refine (HasDifZ.const 0).congr ?_
      filter_upwards [mem_nhdsZ.mpr (NearZ.disc w.rate z)] with x hx
      rw [lbl x (hw.wide z (sub hz) hx), Pi.zero_apply]
    rw [Window.drive, lbl z (sub hz)]
    simp only [dz, smul_zero, Finset.sum_const_zero, Matrix.mulVec_zero, add_zero, sub_self]
    exact Price.zero
  · intro _ z hz l e
    rw [rails z (sub hz)] at e
    cases e

end

/-! ## Socket speeds

For the secular wave modulated also by a nonzero extra G
score, compute its speed in the ruling direction. In fact derive
analyticity of the G tone, in patch coordinates, through a larger
disc than the inverse speed after stripping just the longitudinal
plane phase with this speed.
-/

section

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

open G.Head
open scoped Classical Matrix

abbrev zeta (b : Book) := b.f / b.page.v 241.5
abbrev roof (b : Book) := (c 11.8 : ℝ) * b.d
abbrev fees (b : Book) := Set.Icc (1e9*b.d) (roof b)

private theorem hardFee (b : Book) (s : Score b.page K) :
    Roll.hardFee b.f s ∈ fees b := by
  unfold Roll.hardFee
  split <;> constructor <;> eprice [b.yr.pos]

open scoped G.BandPrice in
private theorem softFee (b : Book) (h : G.Hue b.page) :
    1e9*b.d ≤ Roll.softFee b.f h ∧ Roll.softFee b.f h + 512*b.d ≤ roof b ∧
      b.f * h.band.cap ≤ 512*b.d ∧ zeta b ≤ b.f * (100000 * h.band.gap) := by
  unfold Roll.softFee zeta roof Book.d
  have p : 0 ≤ b.f := by eprice [b.yr.pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_left_comm]; apply mul_le_mul_of_nonneg_left _ p; eprice []
  · rw [mul_left_comm 512, ← mul_add, mul_left_comm (_ : ℝ) b.f]
    apply mul_le_mul_of_nonneg_left _ p
    eprice []
  · rw [mul_left_comm 512]; apply mul_le_mul_of_nonneg_left _ p; eprice []
  · rw [div_eq_mul_inv]; apply mul_le_mul_of_nonneg_left _ p; eprice []

theorem zeta_bounds (b : Book) :
    0 < zeta b ∧ zeta b ≤ Roll.clarity b.page b.f ∧ Roll.clarity b.page b.f ≤ 0.3*b.d := by
  refine ⟨?_, ?_, ?_⟩ <;> eprice [b.yr.pos]

variable {s : Score b.page K}

/-- Inverse-jet terminology throughout in radians. -/
def harmonics (j : Jar b) (s : Score b.page K) (x : KV 4) :=
  j.g.additiveHz s x + j.g.mom s false x

theorem soft_plays {m : Menu} {s : Score m K} {g : Roll m K} {f} (r : g.Range f s)
    (n : s ≠ 0) (e : s.pegs = ∅) :
    s.play = true := by
  refine Score.play_iff.mpr (.inr ?_)
  by_contra v
  apply n
  funext h
  have t : s.mask h = 0 := by_contra fun nz => v ⟨h, Score.mem_masks.mpr nz⟩
  have em : s.hard h = 0 := by
    apply (r.hard h).2.mute
    rw [Bool.eq_false_iff, Ne, ← Score.mem_pegs, e]
    exact Finset.notMem_empty _
  exact Prod.ext em t

private theorem tiny_mask (r : j.g.Range b.f s) (h) : Price (-(512*b.d)) (s.mask h) :=
  (r.mask h).2.mono (neg_le_neg (softFee b h).2.2.1)

omit [Request] [Design] [Forecast] in
private theorem int_low {x} (i : IntK x) (n : x ≠ 0) : Low 0 x := by
  refine ExactPrice.one.low.of_abs_le ?_
  rw [abs_one]
  rcases lt_or_gt_of_ne n with h | h
  · rw [abs_of_neg h]
    simpa only [zero_add] using IntK.zero.add_one_le i.neg (neg_pos.mpr h)
  · rw [abs_of_pos h]
    simpa only [zero_add] using IntK.zero.add_one_le i h

/-- Test the rate of change along **any** incoming direction,
even without proximity to a particular rail. -/
private theorem listens (radio : j.g.Radio b.f) (r : j.g.Range b.f s) (n : s ≠ 0) :
    ∃ P ∈ fees b, ExactPrice (-P) (j.g.listen s 0) ∧
      ∀ x v, j.g.Shining s x → j.g.Incoming b.f x 0 v →
        Price (zeta b - P) (harmonics j s x ⬝ᵥ v - j.g.listen s 0) := by
  have safe (h) : j.g.Away h 0 := Or.inl (by norm_num)
  have decoding := radio.decode s r
  have clarity := (zeta_bounds b).2.1
  rcases s.pegs.eq_empty_or_nonempty with hp | hp
  case inr =>
    have hr := decoding.hard hp
    refine ⟨_, hardFee b s, hr.listen 0 (fun h _ => safe h), ?_⟩
    exact fun x v lit coming => (hr.both x 0 v (lit.live true) (lit.live false) coming .zero).mono
      (sub_le_sub_right clarity _)
  rw [Roll.listen_soft _ (Score.soft_iff.mpr hp)]
  let h := s.anchor
  have hn := Score.mem_masks.mp (Score.anchor_mask (Score.soft_iff.mpr hp) (soft_plays r n hp))
  obtain ⟨L, hm⟩ := exists_exact hn
  have hb := softFee b h
  have hL := hm.price_iff.mp (tiny_mask r h)
  have hL' := hm.low_iff.mp (int_low (r.mask h).1 hn)
  have ping := radio.ping h
  refine ⟨Roll.softFee b.f h - L, ⟨by karith [hb.1, hL'], by karith [hb.2.1, hL]⟩, ?_, ?_⟩
  · rw [neg_sub, sub_eq_add_neg]
    exact hm.mul (ping.listen 0 (safe h))
  intro x v lit coming
  have live : j.g.On h x := lit.live false h (Score.mem_masks.mpr hn)
  have t := radio.rest s r hp x 0 v (lit.live false) coming .zero
  have total : j.g.total s x = harmonics j s x := by
    rw [Roll.total, harmonics, decoding.mute hp, radio.mute _ hp]
  rw [total] at t
  change Price (b.f * (100000 * h.band.gap) - Roll.softFee b.f h) _ at t
  rw [← sub_add_sub_cancel (harmonics j s x ⬝ᵥ v) (s.mask h * (j.g.pingHz h x ⬝ᵥ v)) _]
  refine (t.mono ?_).add ?_
  · karith [hb.2.2.2, hL']
  rw [← mul_sub]
  exact (hm.price.mul (ping.speed x 0 v live coming .zero)).mono (by karith [clarity])

open scoped ComplexConjugate

section
variable [ArcTheory]

private theorem melody (radio : j.g.Radio b.f) (r : j.g.Range b.f s)
    {x} (lit : j.g.Shining s x) :
    Roll.Wrap (j.g.stream s) (harmonics j s) (Roll.scope b.page b.f) x := by
  obtain ⟨φ, hφ, dφ⟩ := (radio.decode s r).unwrap x (lit.live true)
  obtain ⟨ψ, hψ, dψ⟩ := radio.unwrap s r false x (lit.live false)
  refine ⟨_, hφ.add hψ, fun y hy => ?_⟩
  constructor
  · rw [r.stream, (dφ y hy).1, (dψ y hy).1, KC.phase_add]
  intro v
  rw [(((hφ.at_disc hy).hasDifZ v).add ((hψ.at_disc hy).hasDifZ v)).difZ,
    (dφ y hy).2, (dψ y hy).2, harmonics, add_dotProduct]

omit [Request] [Design] [Forecast] in
private theorem span {φ : KV 4 → K} {q} {p : ℝ} (h : HolAt φ q)
    (t : ∀ v : KV 4, Price 0 v → v 3 = 1 → Price p (difZ φ q v))
    (v) (pv : Price 0 v) : Price p (difZ φ q v) := by
  let e : KV 4 := fun _ => 1
  let d := v 3 - 1
  have pe : Price 0 e := fun _ => Price.one
  have pd : Price 0 d := (pv.apply 3).sub .one
  rw [← sub_add_cancel v (d • e), h.difZ_dir_add, h.difZ_dir_smul]
  refine (t _ (pv.sub ?_) ?_).add ?_
  · simpa only [add_zero] using pd.smul pe
  · simp [e,d]
  · simpa only [zero_add] using pd.smul (t _ pe rfl)

omit [Request] [Design] [Forecast] in
private theorem coherent [ElemTheory] {C : KV 4 → KV 4} {r s : ℝ} {q} {κ : K} {w hz}
    (h : Roll.Wrap w hz s (C q))
    (hol : Hol C (disc r q)) (maps : Set.MapsTo C (disc r q) (disc s (C q)))
    (test : ∀ x ∈ disc r q, ∀ v : KV 4, Price 0 v → v 3 = 1 →
      Price (-r) (hz (C x) ⬝ᵥ difZ C x v - κ)) :
    Hol (fun x => pulse κ x * conj (w (C x))) (disc r q) := by
  obtain ⟨φ, hφ, mφ⟩ := h
  let g := fun x => κ * x 3 - φ (C x)
  have hg : Hol g (disc r q) := ((Hol.const κ).mul (Hol.id.apply _)).sub (hφ.comp hol maps)
  refine ((hol_phase (g q)).comp hg ?_).congr ?_
  · intro y hy
    refine neg_add_cancel r ▸ hg.high_sub_of_difZ ?_ hy mem_disc_self hy
    intro x hx
    refine span (hg.at_disc hx) ?_
    intro v pv v3
    have d := ((hol.at_disc hx).hasDifZ v).comp (hφ.at_disc (maps hx))
    rw [(((HasDifZ.const κ).mul ((HasDifZ.id (x := x) (v := v)).apply 3)).sub d).difZ,
      (mφ _ (maps hx)).2, zero_mul, zero_add, v3, mul_one, ← neg_sub]
    exact (test x hx v pv v3).neg
  · intro y hy
    dsimp only [g]
    rw [(mφ _ (maps hy)).1, KC.conj_phase, pulse, ← KC.phase_add, ← sub_eq_add_neg]

omit [Request] [Design] [Forecast] in
lemma has_jac {f : KV 4 → KV 4} {q} (h : HolAt f q) (v) :
    HasDifZ f q v (T.Glide.jac f q *ᵥ v) := by
  suffices T.Glide.jac f q *ᵥ v = difZ f q v by rw [this]; exact h.hasDifZ v
  funext i
  conv_rhs => rw [← Finset.univ_sum_single v, h.difZ_dir_sum, Finset.sum_apply]
  change (∑ k, T.Glide.jac f q i k * v k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (Pi.single k (v k) : KV 4) = v k • Pi.single k 1 := by
    funext j
    simp [Pi.single_apply]
  rw [e, h.difZ_dir_smul, Pi.smul_apply, smul_eq_mul, mul_comm (v k),
    ← ((h.hasDifZ (Pi.single k 1)).apply i).difZ]
  rfl

omit [Request] [Design] [Forecast] [ArcTheory] in
theorem price_az (t z : K) : Price 0 (Rotate.Iso.az t z).m := by
  intro i k
  rw [Rotate.Iso.m_az, Rotate.Iso.azMat, Matrix.of_apply]
  split
  · exact .one
  · exact .one
  · exact .cos _
  · exact .cos _
  · exact .sin _
  · exact (Price.sin _).neg
  · exact .zero

structure Shifter (j : Jar b) (c : j.a.Cell) (α : K) : Prop where
  panel : (Physics.panel j.a c).Law
  layout : j.a.Layout
  radio : j.g.Radio b.f
  az {p} : b.Shutter p → ∀ t z,
    let f := Rotate.Iso.az t z
    ∃ q, b.Shutter q ∧ b.ann.pocketChart q = f.pos (b.ann.pocketChart p) ∧
      Weather.axes b q = f.m * Weather.axes b p
  frame {p} : b.Shutter p → j.g.Frame b.f (b.ann.pocketChart p) (Weather.axes b p)
  factor : ExactPrice b.d α
  west {q} : q ∈ Glass.patch → ∀ v : KV 4, Price (-0.5*b.d) v → v 3 = 1 →
    ∃ z, Price (0.3*b.d) (z - Pi.single 0 1) ∧
      α⁻¹ • (T.Glide.jac (j.a.screen c) q *ᵥ v) =
        Weather.axes b ((j.a.lensAt c).port q) *ᵥ z

variable {c : j.a.Cell} {α : K} {q : KV 4} {t z : K}

private theorem Shifter.incoming (g : Shifter j c α) (hq : q ∈ j.a.Stalls c)
    (v : KV 4) (pv : Price 0 v) (v3 : v 3 = 1) :
    let C := (Rotate.Iso.az t z).pos ∘ j.a.screen c
    j.g.Incoming b.f (C q) 0 (α⁻¹ • difZ C q v) := by
  let φ := Rotate.Iso.az t z
  obtain ⟨w, price, d⟩ := g.west hq.1 v (pv.mono (by karith [zeta_bounds b])) v3
  obtain ⟨p, hp, space, frame⟩ := g.az hq.2 t z
  refine ⟨Weather.axes b p, w, ?_, ?_, ?_⟩
  · have h := g.frame hp
    rw [space] at h
    exact h
  · have e : Roll.tangent 0 = Pi.single 0 1 := by
      funext i; fin_cases i <;> simp [Roll.tangent]
    rw [e]
    exact price.mono (zeta_bounds b).2.2
  · have hol : Hol (j.a.screen c) (disc 0 q) := g.panel.chart.hol q hq.1
    have df := has_jac (hol.at_disc mem_disc_self) v
    have de := ((df.linear φ.m.mulVecLin).add (.const φ.a)).difZ
    rw [add_zero] at de
    change difZ (φ.pos ∘ j.a.screen c) q v = φ.m *ᵥ _ at de
    rw [frame, ← Matrix.mulVec_mulVec, ← d, Matrix.mulVec_smul, de]

/-- Socket use with speed κ. Its Price determines p. The
oscillator with speed κ leaves analytic residue at width p − zeta. -/
structure Whistle (j : Jar b) (c : j.a.Cell) (s : Score b.page K) (κ : K) (p : ℝ) : Prop where
  bounds : p ∈ Set.Icc (1e8*b.d) (roof b)
  exact_speed : ExactPrice (-p) κ
  strips (u q) : q ∈ j.a.Stalls c →
    let D := disc (p - zeta b) q
    (∀ x ∈ D, j.g.Shining s (flight u (j.a.screen c x))) →
    Hol (fun x => pulse κ x * conj (j.g.stream s (flight u (j.a.screen c x)))) D

theorem Shifter.whistle [ElemTheory] (g : Shifter j c α)
    (r : j.g.Range b.f s) (n : s ≠ 0) :
    ∃ p, Whistle j c s (α * j.g.listen s 0) p := by
  obtain ⟨P, ⟨lo, hi⟩, speed, listens⟩ := listens g.radio r n
  refine ⟨P-b.d, ⟨by karith [lo, zeta_bounds b], by karith [hi, zeta_bounds b]⟩, ?_, ?_⟩
  · rw [neg_sub, sub_eq_add_neg]
    exact g.factor.mul speed
  intro u q hq
  let φ := Rotate.Iso.az (u 0) (u 1)
  have eq : flight u = φ.pos := funext fun _ => (Rotate.Iso.pos_az_eq ..).symm
  rw [eq]
  intro D lit
  let d := P - b.d - zeta b
  let C := φ.pos ∘ j.a.screen c
  have sub : disc d q ⊆ disc 0 q :=
    disc_anti (by unfold d; karith [lo, zeta_bounds b])
  have hol : Hol (j.a.screen c) (disc d q) := (g.panel.chart.hol q hq.1).mono sub
  refine coherent (C := C) (r := d) (melody g.radio r (lit q mem_disc_self))
    ((hol.linear φ.m.mulVecLin).add (.const φ.a)) ?_ ?_
  · intro x hx
    change High (Roll.scope ..) (φ.pos _ - φ.pos _)
    rw [Rotate.Iso.pos_sub]
    have e : Price (d + 0.9*b.d) (j.a.screen c x - j.a.screen c q) :=
      g.panel.lip hq.1 (sub hx) (High.price hx)
    refine ((price_az _ _).mulVec e).high ?_
    have a : Roll.scope b.page b.f = 1e7*b.d := mul_left_comm ..
    rw [a]
    unfold d
    karith [lo, zeta_bounds b]
  · intro x hx v pv v3
    have coming := g.incoming (t := u 0) (z := u 1)
      (g.layout.neighbors hq (sub hx)).1 v pv v3
    have a := g.factor.price.mul (listens (C x) _ (lit x hx) coming)
    rw [dotProduct_smul, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ g.factor.ne_zero] at a
    exact a.mono (by unfold d; karith)

end

variable {c : j.a.Cell} {α : K}

/-- The regularized socket still reads this speed. The error hypothesis
here is on the **denominator**: in particular an inexpensive real
shift is allowed. -/
theorem Whistle.socket {κ p} (w : Whistle j c s κ p)
    (pole : KC) (err : Price 0 (pole - KC.I * ↑κ)) :
    Price p pole⁻¹ ∧ Price (zeta b) (pole⁻¹ * (KC.I * ↑κ) - 1) := by
  have e : ExactPrice (-p) (KC.I * ↑κ) := by
    simpa only [zero_add] using ExactPrice.I.mul w.exact_speed.ofK
  have line := e.add (err.high (by karith [w.bounds.1, zeta_bounds b]))
  rw [add_sub_cancel] at line
  have good := line.inv.price
  rw [neg_neg] at good
  refine ⟨good, ?_⟩
  rw [← inv_mul_cancel₀ line.ne_zero, ← mul_sub, ← neg_sub]
  exact (good.mul err.neg).mono (by karith [w.bounds.1, zeta_bounds b])

theorem Shifter.mask (g : Shifter j c α) (h) :
    Low 0 (α * j.g.listenMask h 0) := by
  have safe : j.g.Away h 0 := Or.inl (by norm_num)
  exact (g.factor.mul ((g.radio.ping h).listen 0 safe)).low.mono
    (by karith [(softFee b h).1, zeta_bounds b])

omit [Request] [Design] [Forecast] in
private theorem cheap {z : KC} (h : Low 0 z) : z⁻¹ ≠ 0 ∧ Price 0 z⁻¹ :=
  ⟨inv_ne_zero h.ne_zero, neg_zero (G := ℝ) ▸ h.inv⟩

theorem Shifter.cheap_soft (g : Shifter j c α) (e : s.pegs = ∅) (p : s.play = true)
    (i : IntK (s.mask s.anchor)) :
    let z := (KC.I * ↑(α * j.g.listen s 0))⁻¹
    z ≠ 0 ∧ Price 0 z := by
  have h := Score.soft_iff.mpr e
  have m := int_low i (Score.mem_masks.mp (Score.anchor_mask h p))
  apply cheap
  rw [Roll.listen_soft _ h, mul_left_comm α]
  simpa only [zero_add] using ExactPrice.I.low.mul (m.mul (g.mask s.anchor)).ofK

omit [Request] [Design] [Forecast] in
lemma cheap_regular (κ : K) :
    (1 + KC.I * ↑κ)⁻¹ ≠ 0 ∧ Price 0 (1 + KC.I * ↑κ)⁻¹ := by
  apply cheap
  intro h
  exact (ExactPrice.one (A := K)).low (by simpa using h.re)

end

/-! ## Windows

Assemble scene estimates once the schedule, socket, and price
parameters are chosen.
-/

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

open Showtime Pane
open scoped Matrix

structure Setpiece (a : Atlas b) (c : a.Cell) (e : Code b.page K)
    (s : Pane.Scene) : Prop extends Refraction a c e s where
  φ : s.φ = a.tel c (paper e)
  speed : ExactPrice (-s.speed) s.n
  fee : 0 < s.fee
  tiny : 1e12*s.fee ≤ b.d
  room : ¬e.Single → clipFee b ≤ s.fee
  rate : 0 ≤ s.rate
  slow : s.rate ≤ 0.1 * Fq b
  sub : s.S ⊆ a.Stalls c
  wide : ∀ z ∈ s.S, disc 0 z ⊆ s.S
  rail : e.Single → ∀ z ∈ s.S, ∀ r, s.rail z = some r → r.Good s.fee s.S z
  socket : e.Single → ∀ z ∈ s.S, s.rail z = none → s.socket z ≠ 0 ∧ Price 0 (s.socket z)
  taper : ∀ z ∈ s.S, Price 0 (s.taper z)

namespace Setpiece

variable {c : a.Cell} {e : Code b.page K} {s : Pane.Scene}
variable (h : LampRig a) (g : Flash a c e) (r : Setpiece a c e s)
include h g r

variable [Wire]

theorem speeds : Fq b - padq b ≤ s.speed ∧ s.speed ≤ Fq b + b.i 21 := by
  have ex := r.speed
  rw [r.n] at ex
  exact ⟨by karith [ex.low_iff.mp (g.hz_low h)], by karith [ex.price_iff.mp (g.hz_price h)]⟩

theorem target (sec : s.sec = true) :
    ((panel a c).window s).target ∈ Set.Icc (0.09*b.d) (Fq b + 0.09*b.d) := by
  simp only [Axis.Window.target, Axis.Window.slack, Plate.window, sec, ↓reduceIte]
  have t := r.speeds h g
  unfold padq at t
  constructor <;> karith [t, gaps b, r.fee, r.tiny]

theorem ready : (panel a c).Ready s where
  fee := r.fee
  rate := r.rate
  speed := by
    have t := (r.speeds h g).1
    unfold padq at t
    change _ + 10^9 * s.fee ≤ _
    split <;> karith [t, gaps b, r.slow, r.tiny]
  sub := fun _ m => (r.sub m).1
  wide := fun z m => (disc_anti r.rate).trans (r.wide z m)
  taper := fun z m => (r.taper z m).mono (neg_nonpos.mpr r.fee.le)
  rail := fun sec => r.rail (r.sec.mp sec)
  socket sec z m ne := by
    obtain ⟨n, p⟩ := r.socket (r.sec.mp sec) z m ne
    exact ⟨n, p.mono (neg_nonpos.mpr r.fee.le)⟩
  n := r.speed
  φ := by
    rw [r.φ]
    constructor
    · exact ((LiftsOn.const c).pair ((LiftsOn.const (paper e)).pair .id)).post h.tel
    · intro _ _ _ k _
      exact pair_arc (h.hol c) (.const _) k
  k := by
    rw [r.k]
    constructor
    · exact (LiftsOn.const _).smul
        (((LiftsOn.const c).pair ((LiftsOn.const (paper e)).pair .id)).post h.bell)
    · intro _ _ _ k _
      exact (Arc.const _).smul (pair_arc (h.hol_bell c) (.const _) k)
  grad _ _ i := by
    rw [r.φ, h.gradient, dotProduct_single_one, r.n, r.k,
      wave, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (g.nonzero h)]
  virtual n z m := by
    have v : ¬e.Single := mt r.sec.mpr (by simp [n])
    have x := (r.sub m).1
    rw [Plate.sq, r.k, r.v v]
    exact ⟨(g.virtual h v x).mono
        ((neg_le_neg (r.room v)).trans (by unfold clipFee; karith [gaps b])),
      (g.grip_price h v x).mono (neg_le_neg (r.room v)), g.grip h v x,
      (g.virtual_square h v x).mono (le_trans (by unfold padq clipFee; karith [gaps b]) (r.room v))⟩
  secular n z m := by
    have v := r.sec.mp n
    rw [Plate.sq, r.k]
    exact ⟨g.secular h v m, g.leading h v,
      (g.secular_square h v m).mono (r.target h g n).2⟩

omit h g r [Wire] in
private theorem steers {m} (l : Line m) :
    cv (Glass.plane *ᵥ l.momentum) = -cv l.ruling := by
  rw [plane_vec]
  funext i
  simp only [cv, Pi.neg_apply, ← KC.ofK_neg]
  fin_cases i <;> rfl

variable [Factory]

theorem ticket : (panel a c).Ticket s :=
  Factory.ticket (ink h.toRig _) (r.ready h g)

theorem stripe [ArcTheory] (sec : e.Single) :
    Stripe ((panel a c).window s) (a.line c e.point).ruling (0.09*b.d) where
  good := (r.ticket h g).good
  sec := r.sec.mpr sec
  amp _ := rfl
  rich m := by
    obtain ⟨hu, hh⟩ := r.toRefraction.layers h g
    have sub := (r.wide _ m).trans (r.ready h g).sub
    exact ⟨((panel_law h.toRig c).jac.hol _ (r.sub m).1).cmat, hu.mono sub, hh.mono sub⟩
  direction := h.ruling (g.unit sec)
  last := rfl
  aligned {z} m := by
    have ns := r.sec.mpr sec
    have k z (m : z ∈ Glass.patch) : Price (0.09*b.d) (s.k z - (a.line c e.point).momentum) := by
      rw [r.k]
      exact g.aligned h sec m
    obtain ⟨_, conn, d⟩ := (r.ticket h g).aligned ns _ (by karith [gaps b])
      (by change 0.09*b.d ≤ 0.79*b.d; karith [gaps b]) (r.target h g ns).1 k z (r.sub m).1
    refine ⟨?_, conn⟩
    rw [steers] at d
    change Price _ ((-1 : KC) • _ - _)
    rw [neg_smul, one_smul]
    have e := d.neg
    rw [neg_sub', neg_neg] at e
    exact e

end Setpiece

theorem rail_speed (i : Schedule a) (c : a.Cell) (r : Ray b.page) (q : KV 4) (t) :
    HasDifZ (i.rail c r q).curve t 1 (a.line c r).ruling := by
  have d := ((HasDifZ.id (x := t) (v := 1)).sub (.const (q 3))).smul
    (.const (a.line c r).ruling)
  rw [sub_zero, one_smul, smul_zero, add_zero] at d
  have a := (HasDifZ.const q).add d
  rw [zero_add] at a
  exact a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics
