module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Release
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFMixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysTiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Geometry at the desk

Reflecting proof, ADS hcell (mixed block).
Mixed rays are indexed by non-pure positive words and,
at a primary site, a bit for the extended row.

* `Desk`: a corrected cell. `Speck`: mixed index.
  `pin`: frozen ray at a longitude.
* Gaps: scaled frequency (also by the genericity conditions)
  and ruling pair parameters between mixed rays and pure ones.
  We have finer asymptotics in the primary case (`Sides`).
* `tariff`: kinematic term to be used in ray testing.
  We calculate its large logarithmic gap. In particular even
  the smaller primary subfrequency gives a sufficient mismatch.
  The shift in frequency on the extended row is allowed for.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KGrow

open ZoomCalc Pack Hunt
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Block] [Loom] [Through]

/-- An actual cell for the mixed block problem. -/
structure Desk extends Seat where
  primary : Bool
  r : ℝ
  sat : ℝ
  z : Vars
  hardy : toSeat.Hardy primary r sat z
  frame : toSeat.Frame primary r sat r z 0
  ready₀ : (toSeat.ember primary z).Ready primary r

namespace Desk

variable (D : Desk)

def x : Vars := D.atZ D.z

def v : Venue := D.venue D.r D.sat D.r

/-- Actual canopy (`roof`). -/
def C : Canopy :=
  D.can (if D.primary then D.base else D.x)

def lamp : Stem :=
  ⟨D.bud 0 D.x, D.C⟩

theorem roof_eq : D.roof D.primary D.x = D.C := by
  change (if D.primary then D.board else D.can D.x) = _
  unfold C
  split <;> rfl

theorem ember_eq : D.ember D.primary D.z = D.lamp :=
  congrArg (Stem.mk _) D.roof_eq

theorem ready : D.lamp.Ready D.primary D.r :=
  D.ember_eq ▸ D.ready₀

theorem sound : D.Sound D.primary D.r D.sat :=
  D.hardy.toHot.toSound

theorem view : D.View D.primary D.r D.sat D.r D.x :=
  D.frame.view

theorem skew : D.Skew D.primary D.r := D.hardy.skew

def A : ℝ := weaveScale D.primary

theorem budget :
    (a₁ ≤ D.A ∧ D.A ≤ a₀) ∧ 1-D.A ≤ D.r ∧ D.r ≤ D.sat ∧ D.sat ≤ auxTop := by
  refine ⟨?_, ?_, D.sound.sat_ge, D.sound.sat_le⟩
  · unfold A weaveScale
    split <;> price []
  · cases hp : D.primary with
    | false =>
      have hr := (D.skew.ord hp).1
      rw [A, hp]
      change 1-a₁ ≤ _
      price [hr]
    | true =>
      rw [A, hp]
      exact D.sound.left

theorem apos : 0 < D.A := by price [D.budget]

/-- Keep slot expressions out of most price calls. -/
theorem funds : 0 < D.A ∧ D.r > 10^220 * D.A ∧ auxTop ≤ D.r + 2*D.A ∧
    D.r ≤ D.sat ∧ D.sat ≤ auxTop := by price [D.budget]

theorem ell_pay : ExactPrice D.r D.ell := D.sound.ell

theorem basic : D.C.Basic D.primary :=
  D.ready.deck.valid.basic

theorem board_iff (w) : D.C.Positive w ↔ D.board.Positive w :=
  D.roof_eq ▸ D.view.positive w

theorem width_iff (q) :
    D.C.Fits q ↔ D.r ≤ q ∧ (D.Active 0 → D.sat ≤ q) :=
  D.roof_eq ▸ D.view.fits q

theorem opening :
    D.Opening D.primary D.r D.sat D.r D.z D.r :=
  ⟨le_rfl, D.ready.deck.tier.2, .inr D.hardy.normal⟩

theorem window : D.Window D.primary D.r D.sat D.r D.x D.r :=
  D.frame.window D.opening

variable {w : Word} {i : Clr}

theorem impact (hi : D.Active i) : D.C.impact i = D.β i :=
  D.sound.beta hi

theorem ew (w) : D.r ≤ D.v.ew w ∧ D.v.ew w ≤ auxTop := by
  simp only [Venue.ew,v,Seat.venue]
  split <;> price [D.budget]

theorem ec (i) : D.r ≤ D.v.ec i ∧ D.v.ec i ≤ auxTop :=
  D.ew _

theorem pw_eq (w) : D.v.pw w = D.v.ew w := by
  simp only [Venue.pw, Venue.ew, v, Seat.venue, max_eq_right D.sound.sat_ge]

theorem pc_eq (i) : D.v.pc i = D.v.ec i := D.pw_eq _

/-! ## Bands of frequency -/

theorem board_scaled (i) (φ) :
    D.ell^2 * D.board.f i φ = D.base.f i 0 φ := by
  change _ * ((_+_)/2 /_) = _
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 D.ell_pay.ne_zero), ← (D.sound.twin i).2.1]
  ring

theorem drift (i) (φ) :
    Price (D.r - 100*D.A*c 19) (D.ell^2 * D.C.f i φ - D.base.f i 0 φ) := by
  by_cases hp : D.primary = true
  · have h : D.C = D.board := by rw [C,ite_eq_left hp]; rfl
    rw [h,D.board_scaled,sub_self]
    exact .zero
  rw [C, ite_eq_right hp]
  change Price _ (_ * (((_+_)+(_+_))/2 /_) - _ : K)
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 D.ell_pay.ne_zero), ← (D.sound.twin i).2.1]
  have f (j) : Price (D.r - 100*D.A*c 19) (D.z.f i j φ) := D.hardy.freq i j φ
  suffices Price (D.r - 100*D.A*c 19) ((D.z.f i 0 φ + D.z.f i 1 φ)/2) by
    convert this using 1
    ring
  zprice [f 0,f 1]

theorem base_freq (hi : D.Active i) (φ) :
    ExactPrice (2*D.r-2*D.v.ec i) (D.base.f i 0 φ) := by
  rw [← D.board_scaled]
  have h : ExactPrice (-2*D.v.ec i) (D.board.f i 0) := D.sound.scales _ hi
  zprice [D.sound.valid.basic.f_ratio hi φ, h, D.ell_pay]

theorem freq (hi : D.Active i) (φ) :
    ExactPrice (-2*D.v.ec i) (D.C.f i φ) := by
  zprice [D.base_freq hi φ,D.drift i φ,D.ell_pay,D.ec i,D.budget]

theorem low_freq (hi : D.Active i) (φ) :
    Low (-2*D.r) (D.C.f i φ) :=
  (D.freq hi φ).low.mono (by price [D.ec i])

omit [Through] [Loom] in
theorem int_large {x : K} (hx : IntK x) (h : x ≠ 0) : (1:K) ≤ |x| := by
  rcases lt_or_gt_of_ne h with e|e
  · rw [abs_of_neg e, ← zero_add 1]
    exact IntK.zero.add_one_le hx.neg (neg_pos.mpr e)
  · rw [abs_of_pos e, ← zero_add 1]
    exact IntK.zero.add_one_le hx e

theorem ec_eq (i) : D.v.ec i = if i = 0 then D.sat else D.r := by
  simp [Venue.ec, Venue.ew,Stem.car,Pi.single_apply,@eq_comm _ (0 : Clr),v,Seat.venue]

theorem ec_le (hi : w i ≠ 0) : D.v.ec i ≤ D.v.ew w := by
  rw [D.ec_eq]
  split
  · subst i
    rw [Venue.ew, ite_eq_right hi]
    exact le_rfl
  · exact (D.ew w).1

theorem span (hw : D.C.Shot w) : ExactPrice (-2*D.v.ew w) (D.C.span w) := by
  constructor
  · apply Price.sum
    intro i _
    by_cases hi : w i = 0
    · rw [hi,zero_mul,abs_zero]; exact .zero
    zprice [D.freq (hw.uses hi).2.1 0,hw.1.price i,D.ec_le hi]
  · obtain ⟨i,hi,he⟩ : ∃ i, w i ≠ 0 ∧ D.v.ew w ≤ D.v.ec i := by
      by_cases hs : w 0 = 0
      · obtain ⟨i,h⟩ := hw.2
        exact ⟨i,h.1,by rw [Venue.ew, ite_eq_left hs]; exact (D.ec i).1⟩
      exact ⟨0,hs,by rw [Venue.ew,ite_eq_right hs,D.ec_eq, ite_eq_left rfl]; exact le_rfl⟩
    have hw' : Low 0 (w i) := ExactPrice.one.low.of_abs_le
      (by rw [abs_one]; exact int_large (hw.1.int i) hi)
    suffices Low (-2*D.v.ew w) (w i * D.C.f i 0) from
      this.of_abs_le ((D.C.piece_le_span w i).trans (le_abs_self _))
    zprice [hw',D.freq (hw.uses hi).2.1 0,he]

/-- Freeze one ray. -/
def pin (w : Word) (e : Bool) (φ : K) : Post :=
  let row := D.C.row e w
  ⟨⟨D.frm, row.τ,row.G φ / row.F φ⟩,φ,D.ell^2 * row.F φ⟩

section
variable (hw : D.C.Shot w)
include hw

theorem row_freq (e φ) : ExactPrice (-2*D.v.ew w) ((D.C.row e w).F φ) :=
  D.basic.exact_row_F hw (D.span hw) e φ

theorem row_angular (e φ) : ExactPrice (-2*D.v.ew w) ((D.C.row e w).G φ) :=
  D.basic.exact_G hw (D.span hw) φ

theorem pin_exact (e φ) : ExactPrice (2*D.r-2*D.v.ew w) (D.pin w e φ).f := by
  simp only [pin]
  zprice [D.ell_pay,D.row_freq hw e φ]

theorem pin_valid (e φ) : (D.pin w e φ).L.Valid := by
  refine ⟨D.basic.price_row_tau hw e, ?_⟩
  simp only [pin]
  zprice [D.row_freq hw e φ,D.row_angular hw e φ]

theorem pin_low (e φ) : Low 0 (D.pin w e φ).f :=
  (D.pin_exact hw e φ).low.mono (by price [(D.ew w).1])

theorem pin_period (e φ) {n} (hn : IntK n) :
    (D.pin w e (φ + K.pi*n)).L = (D.pin w e φ).L ∧
    (D.pin w e (φ + K.pi*n)).f = (D.pin w e φ).f := by
  have hg : (D.C.row e w).G (φ+K.pi*n) = (D.C.row e w).G φ := D.basic.period_G hw φ hn
  simp only [pin,hg,D.basic.period_row_F hw e φ hn]
  exact ⟨trivial,trivial⟩

theorem pin_lip {p φ ψ} (hp : Price p (φ-ψ)) (e) :
    Price p ((D.pin w e φ).L.β - (D.pin w e ψ).L.β) ∧
    Price (p-4*D.A) ((D.pin w e φ).f - (D.pin w e ψ).f) := by
  have f := D.basic.lip_row_F hw (D.span hw).price hp e
  have g : Price (-2*D.v.ew w+p) ((D.C.row e w).G φ - (D.C.row e w).G ψ) :=
    D.basic.lip_G hw (D.span hw).price hp
  simp only [pin]
  constructor
  · rw [div_sub_div _ _ (D.row_freq hw e φ).ne_zero (D.row_freq hw e ψ).ne_zero,
        show ∀ a b c d : K, a*d-b*c = (a-c)*d - (b-d)*c from by intros; ring]
    zprice [D.row_freq hw e φ,D.row_freq hw e ψ,D.row_angular hw e ψ,g,f]
  · rw [← mul_sub]
    zprice [D.ell_pay,f,(D.ew w).2,D.funds.2.2.1]

theorem freq_gap [Echo.Rays.RowSeparation] {v} (hv : D.C.Shot v) (hne : w ≠ v)
    {e e'} (he : e ≤ D.primary) (he' : e' ≤ D.primary) (φ) :
    Low 0 ((D.pin w e φ).f - (D.pin v e' φ).f) := by
  simp only [pin]
  rw [← mul_sub]
  have gap := Echo.Rays.RowSeparation.gap (C := D.C) D.ready.deck.valid
    (fun i hi => D.low_freq hi 0) hw hv hne (Bool.le_iff_imp.mp he) (Bool.le_iff_imp.mp he') φ
  zprice [gap,D.ell_pay]

end

theorem pin_pos (hw : D.C.Positive w) (e φ) : 0 < (D.pin w e φ).f :=
  mul_pos (sq_pos_of_ne_zero D.ell_pay.ne_zero) (D.basic.pos_row_F hw e φ)

theorem pin_mild (hw : D.C.Positive w) (e φ) {q : ℝ} (hq : 4*D.A ≤ q) :
    (D.pin w e φ).Mild q :=
  ⟨D.pin_valid hw.1 e φ, D.pin_pos hw e φ,
    (D.pin_exact hw.1 e φ).price.mono (by price [(D.ew w).2,D.funds.2.2.1,hq]),
    (D.pin_low hw.1 e φ).mono (by price [hq,D.apos])⟩

/-- Mixed angular row tag (bit for the extended row). -/
structure Speck (w : Word) (e : Bool) : Prop where
  pos : D.C.Positive w
  mix : ¬ D.C.Pure w
  ext : e ≤ D.primary

/-! ## Splitting the flags -/

variable {e : Bool} {j : Clr}

theorem valid_line (hi : D.Active i) : (D.line i).Valid := by
  have h := D.basic.exact_impact hi
  rw [D.impact hi] at h
  exact ⟨D.basic.τ_price hi,h⟩

theorem chamber (hi : D.Active i) (he : |D.flag i| = |D.flag j|) :
    D.τ i = D.τ j ∧ |D.β i| = |D.β j| :=
  D.basic.chamber hi he

theorem line_eq (hi : D.Active i) (he : D.flag i = D.flag j) :
    D.line i = D.line j := by
  have hj : D.Active j := fun t => hi (he.trans t)
  obtain ⟨ht,hb⟩ := D.basic.chamber hi (show |D.flag i| = |D.flag j| by rw [he])
  unfold Menu.line
  rw [← D.impact hi, ← D.impact hj, (show D.τ i = D.τ j from ht)]
  rw [Canopy.impact, Canopy.impact, hb, (show D.C.flag i = D.C.flag j from he)]

theorem line_split (hi : D.Active i) (hj : D.Active j) :
    Split 0 (D.line i) (D.line j) := by
  by_cases he : |D.flag i| = |D.flag j|
  · obtain ⟨ht,hb⟩ := D.chamber hi he
    rcases abs_eq_abs.mp hb with h|h
    · left; unfold Menu.line; rw [ht,h]
    · right
      simp only [Apart, Menu.line,h, ← neg_add', ← two_mul]
      have p : ExactPrice 0 (D.β j) := (D.valid_line hj).radius
      zprice [p]
  right
  cases hp : D.primary with
  | false => exact (he (D.basic.one_chamber hp _ _ hi hj)).elim
  | true =>
    have p : ExactPrice 0 (D.τ i - D.τ j) := D.basic.τ_apart hp _ _ hi hj he
    simp only [Apart,Menu.line]
    zprice [p]

structure Sides (w : Word) (i j : Clr) : Prop where
  shot : D.C.Shot w
  l : w i ≠ 0
  r : w j ≠ 0
  major : 0 < D.flag i
  minor : D.flag j < 0

variable {D}

theorem Speck.sides (h : D.Speck w e) : ∃ i j, D.Sides w i j := by
  obtain ⟨i,j,l,r,ne⟩ : ∃ i j, w i ≠ 0 ∧ w j ≠ 0 ∧ D.flag i ≠ D.flag j := by
    have hn := h.mix
    unfold Canopy.Pure at hn
    push Not at hn
    exact hn
  have hi := h.pos.1.uses l
  have he : D.flag j = -D.flag i := (abs_eq_abs.mp (hi.2.2 j r)).resolve_left (Ne.symm ne)
  rcases lt_or_gt_of_ne (show D.flag i ≠ 0 from hi.2.1) with s|s
  · exact ⟨_,_,h.pos.1,r,l,by rwa [he,neg_pos],s⟩
  · exact ⟨_,_,h.pos.1,l,r,s,by rwa [he,neg_neg_iff_pos]⟩

namespace Sides

variable (h : D.Sides w i j)
include h

theorem left : D.Active i := h.major.ne'
theorem right : D.Active j := h.minor.ne

theorem neg : D.flag j = -D.flag i :=
  (abs_eq_abs.mp ((h.shot.uses h.l).2.2 j h.r)).resolve_left (h.minor.trans h.major).ne

theorem ne : i ≠ j := ne_of_apply_ne _ (h.minor.trans h.major).ne'

theorem radius_l : D.β i = D.C.rad w := by
  rw [← D.impact h.left, Canopy.impact, D.basic.rad (h.shot.uses h.l),
    ite_eq_right (show ¬ D.C.flag i < 0 from not_lt_of_ge h.major.le), mul_one]

theorem radius_r : D.β j = -D.C.rad w := by
  rw [← D.impact h.right, Canopy.impact, D.basic.rad (h.shot.uses h.r),
      ite_eq_left (show D.C.flag j < 0 from h.minor),mul_neg_one]

theorem beta_neg : D.β j = -D.β i := h.radius_r.trans (by rw [h.radius_l])

/-- Split off words by sign of impact. This gives a quantitative gap
between mixed and pure impacts. -/
theorem cross {b : K} (hb : |b| = |D.β i|) (φ : K) :
    Low (4*D.A) ((D.pin w false φ).L.β + b) := by
  let v : Word := fun k => if D.C.impact k = b then w k else 0
  have shot : D.C.Shot v := by
    have vs : Short v := by
      constructor
      · intro k; dsimp only [v]; split
        · exact h.shot.1.int k
        · exact .zero
      · intro k n; dsimp only [v]; split
        · exact h.shot.1.bound k n
        · rw [abs_zero,mul_zero]; exact Loom.L_pos
    have use {k} (l : w k ≠ 0) (e : D.β k = b) : D.C.Shot v := by
      have u := h.shot.uses l
      refine ⟨vs,k,?_,u.2.1,fun p hp => u.2.2 p ?_⟩
      · rwa [show v k = w k from ite_eq_left ((D.impact u.2.1).trans e)]
      · intro t; exact hp (by simp [v,t])
    rcases abs_eq_abs.mp hb with g|g
    · exact use h.l g.symm
    · exact use h.r (h.beta_neg.trans g.symm)
  have eq : D.C.G w φ + b * D.C.F w φ = 2*b*D.C.F v φ := by
    rw [Canopy.G,Canopy.F,Canopy.F,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases t : w k = 0
    · simp [v,t]
    have u := h.shot.uses t
    have f : |D.C.impact k| = |b| := by
      rw [hb,D.impact u.2.1]
      exact (D.chamber u.2.1 (u.2.2 i h.l).symm).2
    dsimp only [v]
    split
    next e => rw [e]; ring
    next e => rw [(abs_eq_abs.mp f).resolve_left e]; ring
  have p : ExactPrice 0 (D.β i) := (D.valid_line h.left).radius
  have f := D.basic.exact_F h.shot (D.span h.shot) φ
  change Low _ (D.C.G w φ / D.C.F w φ + b)
  rw [div_add' _ _ _ f.ne_zero, eq]
  zprice [p,hb,f,D.basic.exact_F shot (D.span shot) φ,D.ew v,D.ew w,D.funds.2.2.1]

end Sides

/-! ## Finer primary gap

Every mixed word has just two colors; although they have
comparable frequencies up to sub-logarithmic losses, in a short
word the minority subfrequency is negligible compared with
the majority one in the ordinary sense.
-/

omit [Through] in
theorem short_strict (hw : Short w) (k) : w k ≺ₖ Loom.L := by
  intro h
  obtain ⟨c,hc⟩ := kbound_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt c
  have lt : K.real c < n := by kgrow [hn]
  exact (hw.bound k n).not_ge ((le_abs_self _).trans <| hc.2.trans <|
    mul_le_mul_of_nonneg_right lt.le (abs_nonneg _))

theorem primary_basic (hp : D.primary = true) : D.C.Basic true :=
  hp ▸ D.basic

theorem primary_eq (hp : D.primary = true) : D.C = D.board := by
  rw [C,ite_eq_left hp]; rfl

namespace Sides
variable (h : D.Sides w i j) (hp : D.primary = true)
include h hp

theorem only {k} (hk : w k ≠ 0) : k = i ∨ k = j := by
  have hi := h.shot.uses hk
  rcases abs_eq_abs.mp (show |D.flag k| = |D.flag i| from (hi.2.2 i h.l).symm) with g|g
  · exact .inl (D.basic.single hp _ _ hi.2.1 g)
  · exact .inr (D.basic.single hp _ _ hi.2.1 (g.trans h.neg.symm))

theorem sum (g : Clr → K) (zero : ∀ k, w k = 0 → g k = 0) :
    ∑ k, g k = g i + g j := by
  rw [← Finset.sum_subset (Finset.subset_univ {i,j})]
  · rw [Finset.sum_pair h.ne]
  · intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    exact zero k (not_ne_iff.mp fun he => hk (h.only hp he))

theorem freq (φ) : D.C.F w φ = w i * D.C.f i φ + w j * D.C.f j φ := by
  rw [Canopy.F,h.sum hp]
  intro k hk
  rw [hk,zero_mul]

theorem drift (φ) :
    w j * D.C.f j φ ≺ₖ w i * D.C.f i φ ∧
    w j * D.C.f j φ ≐ₖ[haze] w i * D.C.f i φ := by
  have r : D.C.f j φ ≐ₖ[haze] D.C.f i φ ∧ Loom.L * D.C.f j φ ≲ₖ D.C.f i φ := by
    rw [D.basic.f_const hp _ h.left φ,D.basic.f_const hp _ h.right φ,D.primary_eq hp]
    exact (D.skew.prim hp).ratio h.major h.neg
  have sl := int_large (h.shot.1.int i) h.l
  have sr := int_large (h.shot.1.int j) h.r
  constructor
  · kgrow [r.2,short_strict h.shot.1 j,sl,D.basic.f_pos h.left φ]
  · kgrow [r.1,short_strict h.shot.1 i,short_strict h.shot.1 j,sl,sr,(D.skew.prim hp).length]

theorem heavy (φ) : D.C.F w φ ≐ₖ w i * D.C.f i φ := by
  rw [h.freq hp]
  kgrow [(h.drift hp φ).1]

theorem skew (φ) :
    D.C.G w φ / D.C.F w φ - D.β i ≺ₖ 1 ∧
    D.C.G w φ / D.C.F w φ - D.β i ≐ₖ[haze] 1 := by
  have f := (D.basic.exact_F h.shot (D.span h.shot) φ).ne_zero
  have eq : D.C.G w φ - D.β i * D.C.F w φ = -2 * D.β i * (w j * D.C.f j φ) := by
    rw [Canopy.G,h.sum hp,h.freq hp,D.impact h.left,D.impact h.right,h.beta_neg]
    · ring
    · intro k hk; rw [hk,zero_mul,zero_mul]
  rw [div_sub' f,mul_comm _ (D.β i),eq]
  kgrow [h.drift hp φ,h.heavy hp φ,(D.skew.prim hp).radius h.left]

theorem bulk (φ) :
    D.C.G w φ / D.C.F w φ ≐ₖ 1 ∧ D.C.G w φ / D.C.F w φ + D.β i ≐ₖ 1 := by
  kgrow [(h.skew hp φ).1,(D.skew.prim hp).radius h.left]

theorem time : D.C.time w ≐ₖ 1 := by
  rw [D.basic.time (h.shot.uses h.l)]
  exact (D.skew.prim hp).time h.left

theorem shift : D.C.extRatio w - 1 ≺ₖ 1 ∧ D.C.extRatio w - 1 ≐ₖ[haze] 1 := by
  have den : D.C.time w ^2 + D.β i ^2 ≐ₖ 1 := by
    kgrow [h.time hp,(D.skew.prim hp).radius h.left]
  rw [Canopy.extRatio, ← h.radius_l, div_sub_one (den.2.nz one_ne_zero),
      add_sub_add_left_eq_sub,sq_sub_sq]
  kgrow [den,(h.bulk hp 0).2,h.skew hp 0]

theorem ratio : D.C.extRatio w ≐ₖ 1 := by
  kgrow [(h.shift hp).1]

theorem time_gap :
    (D.C.row true w).τ - D.C.time w ≺ₖ 1 ∧
    (D.C.row true w).τ - D.C.time w ≐ₖ[haze] 1 := by
  simp only [Canopy.row,↓reduceIte]
  rw [div_sub' (D.basic.exact_ratio h.shot).ne_zero,
    show D.C.time w - D.C.extRatio w * D.C.time w =
      -D.C.time w * (D.C.extRatio w-1) by ring]
  kgrow [h.time hp,h.ratio hp,h.shift hp]

theorem freq_gap (φ) : Low 0 ((D.pin w true φ).f - (D.pin w false φ).f) := by
  rw [show (D.pin w true φ).f - (D.pin w false φ).f =
      (D.pin w false φ).f * (D.C.extRatio w-1) from ?_]
  · simpa only [zero_add] using (D.pin_low h.shot false φ).mul
      (show Low 0 (D.C.extRatio w - 1) by kgrow [(h.shift hp).2])
  · simp only [pin,Canopy.row,↓reduceIte,Bool.false_eq_true]
    ring

theorem light (e φ) : (D.C.row e w).F φ ≐ₖ[haze] w j * D.C.f j φ := by
  have f : D.C.F w φ ≐ₖ[haze] w j * D.C.f j φ := by
    kgrow [h.heavy hp φ,(h.drift hp φ).2]
  cases e
  · exact f
  · change D.C.F w φ * D.C.extRatio w ≐ₖ[haze] _
    kgrow [f,h.ratio hp]

theorem pin_time (e φ) : (D.pin w e φ).L.τ ≐ₖ 1 ∧
    (D.pin w e φ).L.τ - D.τ i ≺ₖ 1 := by
  rw [← show D.C.time w = D.τ i from D.basic.time (h.shot.uses h.l)]
  cases e
  · change D.C.time w ≐ₖ 1 ∧ D.C.time w - _ ≺ₖ 1
    kgrow [h.time hp]
  · change (D.C.row true w).τ ≐ₖ 1 ∧ (D.C.row true w).τ - _ ≺ₖ 1
    kgrow [h.time hp,(h.time_gap hp).1]

theorem pin_radius (e φ) : (D.pin w e φ).L.β ≐ₖ 1 := by
  cases e
  · exact (h.bulk hp φ).1
  · change D.C.G w φ / (D.C.F w φ * D.C.extRatio w) ≐ₖ 1
    kgrow [(h.bulk hp φ).1,h.ratio hp]

theorem distinct {k} (hk : D.Active k) {b : K} (hb : |b| = |D.β k|) (e φ) :
    (D.pin w e φ).L.τ - D.τ k ≐ₖ[haze] 1 ∨ (D.pin w e φ).L.β + b ≐ₖ[haze] 1 := by
  by_cases he : |D.flag i| = |D.flag k|
  · obtain ⟨ht,hb'⟩ := D.chamber h.left he
    cases e
    · right
      change D.C.G w φ / D.C.F w φ + b ≐ₖ[haze] 1
      rcases abs_eq_abs.mp (hb.trans hb'.symm) with g|g
      · rw [g]
        kgrow [(h.bulk hp φ).2]
      · rw [g,← sub_eq_add_neg]
        exact (h.skew hp φ).2
    · left
      rw [← ht, ← show D.C.time w = D.τ i from D.basic.time (h.shot.uses h.l)]
      exact (h.time_gap hp).2
  left
  rw [← sub_add_sub_cancel _ (D.τ i)]
  kgrow [(h.pin_time hp e φ).2,(D.skew.prim hp).times h.left hk he]

end Sides

/-! ## Separation of rays -/

namespace Speck
variable (h : D.Speck w e)
include h

theorem split (hi : D.Active i) {b : K} (hb : |b| = |D.β i|) (φ) :
    Low (4*D.A) ((D.pin w e φ).L.τ - D.τ i) ∨ Low (4*D.A) ((D.pin w e φ).L.β + b) := by
  obtain ⟨k,j,s⟩ := h.sides
  cases hp : D.primary with
  | false =>
    right
    have he : e = false := le_antisymm (hp ▸ h.ext) (by cases e <;> decide)
    rw [he]
    exact s.cross (hb.trans (D.chamber hi (D.basic.one_chamber hp _ _ hi s.left)).2) _
  | true =>
    rcases s.distinct hp hi hb e φ with g | g
    · left; kgrow [g,D.apos]
    · right; kgrow [g,D.apos]

theorem apart (hi : D.Active i) (φ) :
    Apart (4*D.A) (D.pin w e φ).L (D.line i) := by
  have g := h.split hi (abs_neg _) φ
  rw [← sub_eq_add_neg] at g
  simp only [Apart,Menu.line]
  zprice [g]

theorem span (hi : D.Active i) (φ) :
    Price 0 ((D.pin w e φ).L.shapeBowl.span (D.line i).shapeBowl) ∧
    Low (4*D.A) ((D.pin w e φ).L.shapeBowl.span (D.line i).shapeBowl) := by
  simp only [Bowl.span,Line.shapeBowl,Menu.line]
  have p := D.pin_valid h.pos.1 e φ
  kgrow [p.time,p.radius,D.sound.price.2.1 i,D.sound.price.2.2 i,h.split hi rfl φ]

theorem span_prim (hp : D.primary = true) (hi : D.Active i) (φ) :
    (D.pin w e φ).L.shapeBowl.span (D.line i).shapeBowl ≐ₖ[haze] 1 := by
  obtain ⟨k,j,s⟩ := h.sides
  simp only [Bowl.span,Line.shapeBowl,Menu.line]
  kgrow [s.distinct hp hi rfl e φ,(s.pin_time hp e φ).1,s.pin_radius hp e φ,
    (D.skew.prim hp).time hi,(D.skew.prim hp).radius hi]

theorem times (hp : D.primary = true) :
    Low 0 ((D.C.row true w).τ - (D.C.row false w).τ) := by
  obtain ⟨_,_,s⟩ := h.sides
  change Low 0 (_ - D.C.time w)
  kgrow [(s.time_gap hp).2]

end Speck

end Desk

/-- Period π. -/
def Double {T : Type} (g : K → T) : Prop :=
  ∀ φ, ∀ {n}, IntK n → g (φ+K.pi*n) = g φ

omit [Through] [Loom] in
theorem Double.periodic {T : Type} {g : K → T} (h : Double g) : PeriodicAngle g := by
  intro φ n hn
  rw [mul_comm 2,mul_assoc]
  exact h φ (by rw [two_mul]; exact hn.add hn)

omit [Through] [Loom] in
theorem Double.wrap {T : Type} {g : K → T} (h : Double g) (φ ψ : K) :
    g (ψ + wrapAngle (φ-ψ)) = g φ := by
  have hp : PeriodicAngle (fun t => g (ψ+t)) :=
    fun t n hn => by dsimp only; rw [← add_assoc]; exact h.periodic _ hn
  simpa only [add_sub_cancel] using hp.wrapAngle_eq (φ-ψ)

namespace Desk

variable {D : Desk} {w v : Word} {e b : Bool}

theorem pin_freq_double (hw : D.C.Shot w) (e) : Double (fun φ => (D.pin w e φ).f) :=
  fun φ _ hn => (D.pin_period hw e φ hn).2

theorem pin_line_double (hw : D.C.Shot w) (e) : Double (fun φ => (D.pin w e φ).L) :=
  fun φ _ hn => (D.pin_period hw e φ hn).1

theorem Speck.same [Echo.Rays.RowSeparation] (h : D.Speck w e) (k : D.Speck v b)
    {p φ ψ} (hp : 4*D.A < p) (hn : Near p (D.pin w e φ) (D.pin v b ψ)) :
    w = v ∧ e = b := by
  have gap : High 0 ((D.pin w e ψ).f - (D.pin v b ψ).f) := by
    have sw : Price p ((ψ + wrapAngle (φ-ψ))-ψ) := by rw [add_sub_cancel_left]; exact hn.1
    have r := (D.pin_lip h.pos.1 sw e).2
    rw [(D.pin_freq_double h.pos.1 e).wrap φ ψ] at r
    rw [← sub_add_sub_cancel _ (D.pin w e φ).f]
    exact (r.sub_symm.high (by price [hp])).add (hn.2.high (by price [D.apos,hp]))
  by_cases eq : w = v
  swap
  · exact (D.freq_gap h.pos.1 k.pos.1 eq h.ext k.ext ψ gap).elim
  subst v
  refine ⟨rfl,?_⟩
  obtain ⟨_,_,s⟩ := h.sides
  cases e <;> cases b
  · rfl
  · exact (s.freq_gap (Bool.le_iff_imp.mp k.ext rfl) ψ gap.sub_symm).elim
  · exact (s.freq_gap (Bool.le_iff_imp.mp h.ext rfl) ψ gap).elim
  · rfl

/-! ## Detuning versus ruling kinematics -/

variable (D)

def Λ : K := -D.ell.log

def level (φ : K) := D.W (KS2.longitude φ 0)

def tariff (w : Word) (e : Bool) (φ : K) :=
  (D.pin w e φ).f * (D.level φ - D.x.b) -
  D.w 2 * D.ell^2 * D.C.G w φ - w ⬝ᵥ D.x.nu

/-- The missed part of the frequency budget. -/
def bill (w : Word) (φ : K) :=
  ∑ i, w i * D.base.f i 0 φ * D.miss i φ

def refF (w : Word) (φ : K) :=
  ∑ i, w i * D.base.f i 0 φ

theorem refF_eq (w φ) : D.refF w φ = D.ell^2 * D.board.F w φ := by
  rw [Canopy.F,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← D.board_scaled]; ring

theorem log_band : K.logSize/2 ≤ D.Λ ∧ D.Λ ≤ 2*K.logSize := by
  have g : mon 2 ≤ D.ell ∧ D.ell ≤ mon (1/2) := by
    kgrow [D.sound.ell_pos,D.ell_pay,D.ready.deck.tier.1,D.ready.deck.tier.2]
  have a := K.log_le_log (mon_pos _) g.1
  have b := K.log_le_log D.sound.ell_pos g.2
  rw [K.log_mon] at a b
  unfold Λ
  kgrow [a,b]

theorem log_large : 0 < D.Λ ∧ D.Λ ≐ₖ K.logSize := by kgrow [D.log_band]

theorem log_pay : ExactPrice 0 D.Λ := by kgrow [D.log_large]

theorem haze_Λ : 1 ≺ₖ[haze] D.Λ := by kgrow [D.log_large]

theorem w_pay : Price (-D.r+1000*D.A*c 19) D.w := D.skew.w

theorem level_pay (φ) : Price 0 (D.level φ) := D.skew.W _

theorem z_pay : Price (D.A*c 18) D.z := D.hardy.hardy_price

theorem level_delta : Price (D.A*c 18) (D.x.b - D.base.b) := by
  change Price _ ((D.base.b+D.z.b)-_)
  rw [add_sub_cancel_left]
  exact D.z_pay.2.2.2.2.1

theorem b_pay : Price 0 D.x.b := by
  zprice [D.level_delta,D.skew.b,D.apos]

theorem nu_delta : Price (D.A*c 18) (D.x.nu - D.base.nu) := by
  change Price _ ((D.base.nu+D.z.nu)-_)
  rw [add_sub_cancel_left]
  exact D.z_pay.2.2.2.1

theorem flow (hw : D.C.Shot w) (φ) :
    Price (D.r-100*D.A*c 19) ((D.pin w false φ).f - D.refF w φ) ∧
    Price (D.r-100*D.A*c 19) (D.ell^2 * D.C.G w φ - D.ell^2 * D.board.G w φ) := by
  constructor
  · change Price _ (D.ell^2 * D.C.F w φ - _)
    rw [Canopy.F,refF,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Price.sum
    intro i _
    rw [mul_left_comm,← mul_sub]
    zprice [hw.1.price i,D.drift i φ]
  · rw [Canopy.G,Canopy.G,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Price.sum
    intro i _
    by_cases hi : w i = 0
    · rw [hi,zero_mul,zero_mul,zero_mul,zero_mul,mul_zero,sub_self]
      exact .zero
    have hi' := (hw.uses hi).2.1
    rw [D.impact hi',D.sound.beta hi',mul_left_comm,
      mul_left_comm _ _ (D.board.f i φ),← mul_sub,D.board_scaled]
    simpa only [zero_add] using ((hw.1.price i).mul (D.sound.price.2.2 i)).mul (D.drift i φ)

theorem ref_gap (hw : D.C.Shot w) (φ) : D.refF w φ ≐ₖ (D.pin w false φ).f := by
  have g : High 0 ((D.pin w false φ).f - D.refF w φ) :=
    (D.flow hw φ).1.high (by price [D.budget])
  kgrow [g,D.pin_low hw false φ]

theorem invoice (hw : D.C.Shot w) (φ) :
    D.Λ * D.bill w φ =
      w ⬝ᵥ D.base.nu + D.w 2 * D.ell^2 * D.board.G w φ -
      D.refF w φ * (D.level φ - D.base.b) := by
  rw [dotProduct,Canopy.G,bill,refF,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · rw [hi]; ring
  have ai := (hw.uses hi).2.1
  have f := (D.base_freq ai φ).ne_zero
  change _ * (_ * ((_ / _ + _ - D.level φ + _) / D.Λ)) = _
  rw [mul_left_comm,mul_div_cancel₀ _ D.log_pay.ne_zero,D.sound.beta ai]
  field_simp
  rw [← D.board_scaled i φ]
  ring

theorem residual (hw : D.C.Shot w) (e φ) :
    High 0 (D.tariff w e φ + D.Λ * D.bill w φ -
      ((D.pin w e φ).f - (D.pin w false φ).f) * (D.level φ - D.base.b)) := by
  have g : High 0
      ( ((D.pin w false φ).f - D.refF w φ) * (D.level φ - D.base.b)
      - (D.pin w e φ).f * (D.x.b - D.base.b)
      - D.w 2 * (D.ell^2*D.C.G w φ - D.ell^2*D.board.G w φ)
      - w ⬝ᵥ (D.x.nu-D.base.nu) ) := by
    apply High.sub _ (by zprice [hw.1.price,D.nu_delta,D.apos])
    apply High.sub _ (by zprice [(D.flow hw φ).2,D.w_pay 2,D.apos])
    exact High.sub
      (by zprice [(D.flow hw φ).1,D.level_pay φ,D.skew.b,D.budget])
      (by zprice [D.pin_exact hw e φ,D.level_delta,D.ew w,D.budget])
  convert g using 1
  rw [D.invoice hw,tariff,dotProduct_sub]
  ring

omit [Through] in
theorem strict_sum {x : Clr → K} {y : K} (hne : y ≠ 0) (h : ∀ i, x i ≺ₖ[haze] y) :
    ∑ i, x i ≺ₖ[haze] y := by
  generalize (Finset.univ : Finset Clr) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact kstrict_zero_iff.mpr hne
  | insert i _ hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- Ordinary gap has a common coefficient. -/
theorem tariff_ord (hp : D.primary = false) (hw : D.C.Shot w) (φ) :
    D.tariff w false φ + D.Λ * ((D.pin w false φ).f * D.halfBallast)
      ≺ₖ[haze] D.Λ * (D.pin w false φ).f := by
  have s := (D.skew.ord hp).2
  have f := D.pin_low hw false φ
  have r := D.ref_gap hw φ
  have b : D.bill w φ - D.refF w φ * D.halfBallast ≺ₖ[haze] D.refF w φ := by
    nth_rw 1 [bill,refF]
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    have hn : D.refF w φ ≠ 0 := by kgrow [f,r]
    refine strict_sum hn (fun i => ?_)
    rw [← mul_sub]
    by_cases hi : w i = 0
    · rw [hi,zero_mul,zero_mul]; exact kstrict_zero_iff.mpr hn
    have g : w i * D.base.f i 0 φ ≲ₖ[haze] D.refF w φ := by
      rw [← D.board_scaled, D.refF_eq]
      kgrow [s.span (w := w) hw i φ]
    kgrow [g,s.gap (hw.uses hi).2.1 φ,hn]
  have fit : D.bill w φ - (D.pin w false φ).f * D.halfBallast ≺ₖ[haze]
      (D.pin w false φ).f := by
    rw [← sub_add_sub_cancel _ (D.refF w φ * D.halfBallast),← sub_mul]
    have tiny := (D.flow hw φ).1.sub_symm.high (show 0 < _ by price [D.budget])
    exact KStrict.add (by kgrow [b,r]) (by kgrow [tiny,s.ballast,f])
  have t := D.residual hw false φ
  rw [sub_self,zero_mul,sub_zero] at t
  have eq (x l a b : K) : x + l*a = (x+l*b)-l*(b-a) := by ring
  rw [eq _ _ _ (D.bill w φ)]
  exact KStrict.sub (by kgrow [t,f,D.log_pay]) (by kgrow [fit,D.log_pay])

variable {D}

/-- Primary gap. -/
theorem Speck.tariff_primary (h : D.Speck w e) (hp : D.primary = true) (φ) :
    D.tariff w e φ ≐ₖ[haze] D.Λ * (D.pin w e φ).f := by
  have p := D.skew.prim hp
  have f := D.pin_low h.pos.1 e φ
  obtain ⟨i,j,s⟩ := h.sides
  have match_f (b) : (D.pin w b φ).f ≐ₖ[haze] w j * D.base.f j 0 φ := by
    rw [← D.board_scaled,← D.primary_eq hp]
    simp only [pin]
    kgrow [s.light hp b φ]
  have bill : D.bill w φ ≐ₖ[haze] (D.pin w e φ).f := by
    rw [Desk.bill,s.sum hp]
    swap
    · intro k hz; rw [hz,zero_mul,zero_mul]
    have eq : w i * D.base.f i 0 φ ≐ₖ[haze] w j * D.base.f j 0 φ := by
      rw [← D.board_scaled,← D.board_scaled,← D.primary_eq hp]
      kgrow [(s.drift hp φ).2]
    kgrow [eq,p.major s.major φ,p.minor s.minor φ,match_f e,f]
  have tiny : D.tariff w e φ + D.Λ * D.bill w φ ≺ₖ[haze] D.Λ * (D.pin w e φ).f := by
    have fld : D.level φ - D.base.b ≺ₖ[haze] D.Λ := by
      unfold level Λ
      kgrow [p.field φ]
    have t := D.residual h.pos.1 e φ
    rw [← sub_add_cancel (_ + _) (((D.pin w e φ).f - (D.pin w false φ).f) *
      (D.level φ - D.base.b))]
    exact KStrict.add (by kgrow [t,D.log_pay,f]) (by kgrow [fld,match_f e,match_f false,f])
  kgrow [tiny,bill]

theorem Speck.tariff_close (h : D.Speck w e) {φ ψ}
    (hp : Price (D.r-10^6*D.A) (φ-ψ)) :
    Price (D.A*c 19) (D.tariff w e φ - D.tariff w e ψ) := by
  have hw := h.pos.1
  have lvl : Price 0.5 (D.level φ - D.level ψ) := by
    have g := D.skew.field ψ (hp.mono (by price [D.budget])) (show Price _ (0 : K) from .zero)
    rwa [add_sub_cancel] at g
  rw [tariff,tariff,sub_sub_sub_cancel_right,sub_sub_sub_comm,
    ← sub_add_sub_cancel (_ * _) ((D.pin w e φ).f * (D.level ψ - D.x.b)),
    ← mul_sub,sub_sub_sub_cancel_right,← sub_mul,← mul_sub]
  refine Price.sub (Price.add ?_ ?_) ?_
  · zprice [D.pin_exact hw e φ,D.ew w,lvl,D.budget]
  · zprice [(D.pin_lip hw hp e).2,D.level_pay ψ,D.b_pay,D.budget]
  · zprice [D.w_pay 2,D.ell_pay,D.basic.lip_G hw (D.span hw).price hp,D.ew w,D.budget]

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed
