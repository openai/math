module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Cloth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Bridge chart

Reflecting proof, ADS hcell: coordinate choices for traversing the stress balance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra WGeo Hart Tine Twin

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [RimTheory]
variable [Limit] [Selection] [Hart.Theory] [Stages]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]

-- Uniform parameters on this internal namespace

set_option linter.unusedSectionVars false

/-! ## Widths for both charts -/

abbrev vmax : ℝ := -1+a₀/2

/-- Joining rotation speed. -/
def V : K := mon vmax

structure Width where
  ell : K
  ts : K

namespace Width
variable (b : Width)

def Good := ∃ c v, (Port.mk b.ell b.ts c v).Admits
def plate : Reel := ⟨b.ell,b.ts,0,V,0,1,1,0⟩

/-- Root of asymmetric Hartree tuning. -/
def root : K := Hart.Theory.root b.plate.freq

/-- Square root of large logarithm. -/
def S : K := K.sqrt b.plate.Λ

def g : K := (Theory.slope / Hart.mu) / b.S

def tune (ζ : K) := b.root + ζ/b.S

namespace Good
variable {b} (h : b.Good)
include h

omit h in
theorem priceS : Price 0 b.S := by
  simpa only [Width.S,Reel.Λ,zero_div] using (Price.log b.plate.ell).neg.sqrt

omit h in
theorem versusV : b.S ≺ₖ V :=
  (high_iff_kstrict.mp (priceS.high (by unfold vmax; price [] : vmax < 0))).down

theorem reach : b.plate.Reach := by
  have e : b.plate.k = V := by simp [Reel.k,Width.plate]
  exact
    { widths := h
      circle := by norm_num [Width.plate]
      sine := by norm_num [Width.plate]
      cosine := by norm_num [Width.plate]
      mass := by constructor <;> norm_num [Width.plate]
      imbal := by simp only [Width.plate,zero_mul]; exact .zero
      left := by rw [e]; exact versusV.bound.up
      right := .mon _
      tube := by rw [e]; exact .rfl
      tune := by simpa [Width.plate] using slip_pos.le.trans Selection.room }

theorem ellpos : 0 < b.ell := h.reach.ell_pos
theorem ell : Price 1 b.ell := h.reach.ell_price.price.mono h.reach.r_lo

theorem tuned : Selection.kit.Tuned b.plate.freq := Stages.tuned h.reach

theorem sq : b.S^2 = b.plate.Λ := K.sq_sqrt h.reach.Λ_pos.le

theorem large : 1 ≺ₖ b.S := h.reach.root_large.down

theorem one : 1 ≤ b.S := by
  simpa only [abs_one, abs_of_nonneg (show 0 ≤ b.S from K.sqrt_nonneg _)] using h.large.lt.le

theorem pos : 0 < b.S := zero_lt_one.trans_le h.one

theorem exactS : ExactPrice 0 b.S := by
  exact ⟨priceS, low_iff_kbound.mpr (by rw [mon_zero]; exact h.large.bound.up)⟩

theorem price_g : ExactPrice 0 b.g := by
  have m : ExactPrice 0 Hart.mu := by
    simpa only [Hart.mu,zero_div,neg_zero] using (halo_price.sqrt halo_pos.le).inv
  have l := Theory.laws.slope.priceu
  simpa only [Width.g, sub_zero] using (l.div m).div h.exactS

theorem gpos : 0 < b.g :=
  div_pos (div_pos Theory.laws.slope_pos
    (inv_pos.mpr (K.sqrt_pos.mpr halo_pos))) h.pos

theorem margin : |b.root| ≤ Selection.margin/4 := (Theory.laws.stress h.tuned).size

theorem root : b.root ≲ₖ 1 :=
  (KBound.of_abs_le (h.margin.trans (le_abs_self _))).trans
    (Selection.small.bound.divu (kUnit 4).2)

theorem tune {ζ} (d : ζ ≲ₖ 1) : |b.tune ζ| ≤ Selection.margin := by
  suffices |ζ/b.S| ≤ slip/2 by
    exact (abs_add_le ..).trans ((add_le_add h.margin this).trans
      (by linarith only [slip_pos,Selection.room]))
  rw [abs_div, abs_of_pos h.pos]
  apply (div_le_div_iff₀ h.pos (by norm_num : (0:K) < 2)).mpr
  rw [mul_comm slip, ← div_le_iff₀ slip_pos, div_eq_mul_inv]
  apply le_trans (le_abs_self _)
  have v := ((d.up.abs.mul_right (kSmall 2)).mul_right haze_slip_inv).trans_strict h.reach.root_large
  exact (v.lt.trans_eq (abs_of_pos h.pos)).le

theorem untune (ζ) : b.S * (b.tune ζ - b.root) = ζ := by
  rw [Width.tune,add_sub_cancel_left,mul_div_cancel₀ _ h.pos.ne']

end Good

section
variable {A R : Type} [Reps A R]

structure Joint (B : A → Width) (U : Set A) : Prop where
  good : ∀ a ∈ U, (B a).Good
  ell : LiftsOn (fun a => (B a).ell) U
  ts : LiftsOn (fun a => (B a).ts) U

namespace Joint
variable {b : A → Width} {U : Set A} (l : Joint b U)
include l

theorem comp {X Y : Type} [Reps X Y] {f : X → A} {s : Set X}
    (a : LiftsOn f s) (m : Set.MapsTo f s U) :
    Joint (fun x => b (f x)) s :=
  ⟨fun _ hx => l.good _ (m hx), l.ell.comp a m,l.ts.comp a m⟩

omit l in
theorem const {b} (h : Good b) : Joint (fun _ => b) U :=
  ⟨fun _ _ => h,.const _,.const _⟩

theorem S : LiftsOn (fun x => (b x).S) U :=
  (l.ell.log (fun x hx => (l.good x hx).ellpos.ne')).neg.sqrt

theorem g : LiftsOn (fun x => (b x).g) U :=
  (LiftsOn.const _).div l.S (fun x hx => (l.good x hx).pos.ne')

theorem ghost : LiftsOn (fun x => (b x).plate.ghost) U := by
  apply LiftsOn.glue₂ (.highK l.ts a₁) (.neK l.ts (.const 0))
  · intro x _
    by_cases z : (b x).ts = 0
    · left; rw [z]; exact .zero
    · right; exact z
  · refine (LiftsOn.const (mon a₁)).congr (fun x hx => ?_)
    refine (ite_eq_left ?_).symm
    by_contra ne
    obtain ⟨_,_,ok⟩ := l.good x hx.1
    have k := ok.ts_inv.inv (inv_ne_zero ne)
    rw [neg_neg,inv_inv] at k
    exact k hx.2
  · exact (l.ts.mono (fun _ hx => hx.1)).congr (fun _ hx => (ite_eq_right hx.2).symm)

theorem freq : LiftsOn (fun x => (b x).plate.freq) U := by
  apply LiftsOn.pi
  intro i
  unfold Reel.freq
  split
  · exact (LiftsOn.const _).div (l.ghost.pow 2)
      (fun x hx => pow_ne_zero _ (l.good x hx).reach.ghost_pos.ne')
  exact .const _

theorem root : LiftsOn (fun x => (b x).root) U :=
  Theory.laws.root.comp l.freq (fun _ hx => (l.good _ hx).tuned)

theorem tune {ζ : A → K} (a : LiftsOn ζ U) : LiftsOn (fun x => (b x).tune (ζ x)) U :=
  l.root.add (a.div l.S (fun x hx => (l.good x hx).pos.ne'))

end Joint
end

/-- Widths fixed on the arc. -/
def Fixed (B : K → Width) := ∀ t ∈ delta, B t = B 0

end Width

/-- Ordinary (as opposed to haze or Price-level) bounds through order three. -/
abbrev Gauged := Fog Budget.base 3 (A := K)

namespace Width.Fixed
variable {b : K → Width}

theorem gauged (e : Fixed b) (f : Width → K) :
    Gauged (f (b 0)) (fun t => f (b t)) :=
  (Fog.constK .rfl).congr (fun _ ht => congrArg f (e _ ht).symm)

theorem tune (e : Fixed b) (d : (b 0).Good) {ζ : K → K} (h : Fair ζ) :
    Fair (fun t => (b t).tune (ζ t)) :=
  ((e.gauged Width.root).mono d.root).add
    ((h.div (e.gauged Width.S) .rfl).mono (.divu .rfl d.large.bound))

theorem shrink (e : Fixed b) {r} (hr : 0 ≤ r) :
    Fixed (fun t => b (mon r*t)) := by
  intro t ht
  simp only [mul_zero]; exact e _ (Delay.mem hr ht)

end Width.Fixed

/-! ## Coordinates on the bridge

Write `S` for the square root of the large logarithm associated to a width.
On this part of the path the inclination sine will be appreciable. The speed
will transition from very high to order `S` (or much lower still).

Use a varying scale `M` for both k and the reciprocal of the imbalance.
We will tune a dimensionless energy-like parameter Y to order one.
The stress has **two** principal effects:
the longitude stress, which is directly tuned by Y; and the asymmetric
Hartree stress, tuned by the mass fractions (coordinate ζ).
Our surface relates ζ to Y, to keep a good single effective tuning coordinate
for the combination, even though one or the other effect might dominate.

Simultaneously we must balance external-field torque: opening-times-cotangent
balanced by angular speed times imbalance (in suitable mass units).
-/

structure Spot where
  b : Width
  M : K
  σ : K
  Q : K
  d : K
  R : K

namespace Spot
variable (p : Spot)

def a := p.b.S / p.M
def J := p.d*p.R
def w := p.M * (p.Q/p.R)
def C := p.σ*p.Q / P
def s := (K.sqrt (1+p.C^2))⁻¹
def c := p.C * p.s

/-- Ratio k/M. -/
def h := p.a^2 * p.J / 2 + (p.Q/p.R)*p.c

def Y := (p.a^2*p.J^2 + p.Q*p.c*p.d)/2

def L := p.σ*p.s / (P*p.h^3)

def ζ := p.R*p.L*(p.Y-1)

def cell : Reel :=
  ⟨p.b.ell, p.b.ts, p.J/p.M, p.w, p.s, p.c, p.σ, p.b.tune p.ζ⟩

/-- Stress scale (apart from a degeneration at Q=0). -/
def N := 1/p.M^3 + p.b.ell * p.M * p.b.g

def X := (1/p.M^3)/p.N

structure Good : Prop where
  width : p.b.Good
  min : p.b.S ≤ p.M
  speed : Price vmax p.M
  σ : p.σ ∈ Set.Icc 0.5 2
  d : p.d ∈ Set.Icc 0.4 3
  R : p.R ∈ Set.Icc 5e-5 50000
  Q : p.Q ≲ₖ 1
  sign : 0 ≤ p.Q ∨ p.Q ≺ₖ 1
  split : 0.5 ≤ p.a ∨ 0.5*p.R ≤ p.Q

theorem base : 1 ≤ 1+p.C^2 := le_add_of_nonneg_right (sq_nonneg _)

theorem basepos : 0 < 1+p.C^2 := zero_lt_one.trans_le p.base

theorem spos : 0 < p.s := inv_pos.mpr (K.sqrt_pos.mpr p.basepos)

theorem circle : p.s^2 + p.c^2 = 1 := by
  rw [c, mul_pow, ← one_add_mul, s, inv_pow, K.sq_sqrt p.basepos.le, mul_inv_cancel₀ p.basepos.ne']

theorem unit_s : p.s ≤ 1 := by
  rw [← sq_le_sq₀ p.spos.le zero_le_one,one_pow,← p.circle]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem unit_c : |p.c| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow,← p.circle]
  exact le_add_of_nonneg_left (sq_nonneg _)

namespace Good
variable {p} (g : p.Good)
include g

theorem Mpos : 0 < p.M := g.width.pos.trans_le g.min
theorem S_le : p.b.S ≲ₖ p.M := .of_le g.width.pos.le g.min

theorem lowM : Low 0 p.M := by
  rw [low_iff_kbound,mon_zero]; exact (g.width.large.bound.trans g.S_le).up

theorem apos : 0 < p.a := div_pos g.width.pos g.Mpos
theorem unit_a : p.a ≤ 1 := (div_le_one g.Mpos).mpr g.min
theorem a : p.a ≲ₖ 1 := .of_le g.apos.le g.unit_a

theorem σpos : 0 < p.σ := lt_of_lt_of_le (by norm_num) g.σ.1
theorem σsame : p.σ ≐ₖ 1 := kSqueeze g.σ
theorem dpos : 0 < p.d := lt_of_lt_of_le (by norm_num) g.d.1
theorem dsame : p.d ≐ₖ 1 := kSqueeze g.d
theorem Rpos : 0 < p.R := lt_of_lt_of_le (by norm_num) g.R.1
theorem Rsame : p.R ≐ₖ 1 := kSqueeze g.R

theorem J : p.J ≐ₖ 1 := g.dsame.mulu g.Rsame

theorem qr : p.Q/p.R ≲ₖ 1 := g.Q.divu g.Rsame.2
theorem w : p.w ≲ₖ p.M := KBound.rfl.mul_right g.qr

theorem C : p.C ≲ₖ 1 := (g.σsame.1.mul_left g.Q).divu Psame.2

theorem s : p.s ≐ₖ 1 :=
  (KSame.sqrtu ⟨.add .rfl (g.C.powu 2),kFloor p.base⟩ p.basepos.le).invu

theorem c_nonneg (q : 0 ≤ p.Q) : 0 ≤ p.c :=
  mul_nonneg (div_nonneg (mul_nonneg g.σpos.le q) Ppos.le) p.spos.le

theorem cosine : -0.01 ≤ p.c := by
  rcases g.sign with q|q
  · exact le_trans (by norm_num) (g.c_nonneg q)
  have v : p.c ≺ₖ 1 := by
    rw [Spot.c,Spot.C,div_eq_mul_inv,mul_comm p.σ, mul_assoc p.Q,mul_assoc]
    simpa only [mul_one] using
      q.mul_bound ((g.σsame.1.mul_left Psame.invu.1).mul_left g.s.1) one_ne_zero
  exact (abs_le.mp (v.less 0.01).le).1

/-- Appreciable cosine when the second term will control k. -/
theorem dominant (q : 0.5*p.R ≤ p.Q) : 100 ≤ p.C ∧ p.s ≤ 0.01 ∧ 0.5 ≤ p.c := by
  have v : 2.5e-5 ≤ p.Q := le_trans (by norm_num)
    ((mul_le_mul_of_nonneg_left g.R.1 (by norm_num : (0:K) ≤ 0.5)).trans q)
  have big : 100 ≤ p.C := by
    apply (le_div_iff₀ Ppos).mpr
    have := mul_le_mul g.σ.1 v (by norm_num) g.σpos.le
    exact ((mul_le_mul_of_nonneg_left Psmall (by norm_num : (0:K) ≤ 100)).trans
      (le_trans (by norm_num) this))
  have s : p.s ≤ 0.01 := by
    have l : p.C*p.s ≤ 1 := (le_abs_self p.c).trans p.unit_c
    exact le_of_mul_le_mul_left
      (((mul_le_mul_of_nonneg_right big p.spos.le).trans l).trans (by norm_num))
      (by norm_num : (0:K) < 100)
  refine ⟨big,s,(sq_le_sq₀ (by norm_num) (g.c_nonneg (le_trans (by norm_num) v))).mp ?_⟩
  rw [show p.c^2 = 1-p.s^2 from (eq_sub_iff_add_eq').mpr p.circle]
  exact le_trans (by norm_num) (sub_le_sub_left (pow_le_pow_left₀ p.spos.le s 2) 1)

theorem min_h : 2e-6 ≤ p.h := by
  unfold Spot.h Spot.J
  rcases g.split with a|q
  · have c : 0 ≤ p.Q/p.R*p.c := by
      rw [Spot.c,Spot.C,← mul_assoc,← mul_div_assoc, div_mul_eq_mul_div p.Q, mul_left_comm p.Q,
        ← sq]
      exact mul_nonneg (div_nonneg (div_nonneg (mul_nonneg g.σpos.le (sq_nonneg _))
        g.Rpos.le) Ppos.le) p.spos.le
    apply le_add_of_le_of_nonneg _ c
    have := mul_le_mul (pow_le_pow_left₀ (by norm_num) a 2)
      (mul_le_mul g.d.1 g.R.1 (by norm_num) g.dpos.le) (by norm_num) (sq_nonneg _)
    exact (le_div_iff₀ (by norm_num : (0:K) < 2)).mpr (le_trans (by norm_num) this)
  · have c := (g.dominant q).2.2
    have v := (le_div_iff₀ g.Rpos).mpr q
    have l := mul_le_mul v c (by norm_num) (le_trans (by norm_num) v)
    refine le_add_of_nonneg_of_le ?_ ((le_trans (by norm_num) l))
    have := g.dpos; have := g.Rpos; positivity

theorem hpos : 0 < p.h := lt_of_lt_of_le (by norm_num) g.min_h

theorem h : p.h ≐ₖ 1 :=
  ⟨(((g.a.powu 2).mul_left g.J.1).divu (kUnit 2).2).add
    (g.qr.mul_left (kCeil p.unit_c)),kFloor g.min_h⟩

theorem L : p.L ≐ₖ 1 :=
  (g.σsame.mulu g.s).divu (Psame.mulu (g.h.powu 3))

theorem Lpos : 0 < p.L :=
  div_pos (mul_pos g.σpos p.spos) (mul_pos Ppos (pow_pos g.hpos _))

theorem Y : p.Y ≲ₖ 1 :=
  (((g.a.powu 2).mul_left (g.J.1.powu 2)).add
    ((g.Q.mul_left (kCeil p.unit_c)).mul_left g.dsame.1)).divu (kUnit 2).2

theorem ζ : p.ζ ≲ₖ 1 :=
  (g.Rsame.1.mul_left g.L.1).mul_left (g.Y.sub .rfl)

theorem wj : p.w * p.cell.j = p.Q*p.d := by
  change p.M * (p.Q/p.R) * (p.d*p.R/p.M) = _
  field_simp [g.Mpos.ne',g.Rpos.ne']

theorem k : p.cell.k = p.M*p.h := by
  change p.J/p.M * p.b.plate.Λ/2 + p.M*(p.Q/p.R)*p.c = _
  rw [Spot.h,Spot.a, mul_add,← g.width.sq]
  congr 1
  · field_simp [g.Mpos.ne']
  · rw [mul_assoc]

theorem jk : p.cell.j * p.cell.k = p.J*p.h := by
  change p.J/p.M*p.cell.k = _
  rw [g.k,← mul_assoc,div_mul_cancel₀ p.J g.Mpos.ne']

theorem Y_eq : (p.cell.Λ * p.cell.j^2 + p.cell.w*p.cell.c*p.cell.j)/2 = p.Y := by
  change (_ + p.w*p.c*p.cell.j)/2 = _
  rw [mul_right_comm p.w,g.wj,mul_right_comm p.Q,Spot.Y]
  congr 2
  change p.b.plate.Λ * (p.J/p.M)^2 = _
  rw [Spot.a,← g.width.sq,div_pow,div_pow]
  ring

theorem kpos : 0 < p.cell.k := g.k ▸ mul_pos g.Mpos g.hpos

theorem ksame : p.cell.k ≐ₖ p.M := by
  simpa [g.k] using (KSame.refl p.M).mul g.h

theorem reach : p.cell.Reach where
  widths := g.width
  circle := p.circle
  sine := le_trans (by norm_num) p.spos.le
  cosine := g.cosine
  mass := g.σ
  imbal := by
    change p.J/p.M * p.b.S ≲ₖ[haze] 1
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact (g.J.1.mul_left g.a).up
  left := (g.S_le.trans g.ksame.2).up
  tube := (g.w.trans g.ksame.2).up
  right := price_iff_kbound.mpr (g.w.up.trans (price_iff_kbound.mp g.speed))
  tune := g.width.tune g.ζ

theorem part1 : 0 < 1/p.M^3 := one_div_pos.mpr (pow_pos g.Mpos _)

theorem part2 : 0 < p.b.ell*p.M*p.b.g :=
  mul_pos (mul_pos g.width.ellpos g.Mpos) g.width.gpos

theorem Npos : 0 < p.N := add_pos g.part1 g.part2

theorem major : 1/p.M^3 ≤ p.N := le_add_of_nonneg_right g.part2.le

theorem major2 : p.b.ell*p.M*p.b.g ≤ p.N := le_add_of_nonneg_left g.part1.le

theorem X : p.X ∈ Set.Icc 0 1 :=
  ⟨(div_pos g.part1 g.Npos).le,(div_le_one g.Npos).mpr g.major⟩

theorem compl : 1-p.X = p.b.ell*p.M*p.b.g / p.N := by
  rw [Spot.X,sub_eq_iff_eq_add',← add_div]
  exact (div_self g.Npos.ne').symm

theorem lowN : Low 3 p.N := by
  have w := ExactPrice.one.low.div (g.speed.pow 3) (pow_ne_zero _ g.Mpos.ne')
  exact (w.mono (by unfold vmax; price [])).of_abs_le
    (by rw [abs_of_pos g.part1,abs_of_pos g.Npos]; exact g.major)

/-- Comparing the stress remainder scale to the normalizer. -/
theorem scale :
    p.b.ell*|p.cell.k| + 1/|p.cell.k|^3 ≲ₖ[thin] p.N := by
  rw [abs_of_pos g.kpos]
  apply KBound.add
  · refine ((KBound.rfl (x := p.b.ell)).mul g.ksame.1).up.trans ?_
    refine KBound.trans ?_ (.of_le g.part2.le g.major2)
    have w := exactPrice_iff_ksame.mp g.width.price_g
    rw [mon_zero] at w
    simpa only [mul_one] using (KBound.rfl (x := p.b.ell*p.M)).mul w.2
  · refine KBound.trans ?_ (.of_le g.part1.le g.major)
    rw [one_div,one_div]
    exact ((g.ksame.2.pow 3).inv_rev (pow_ne_zero _ g.Mpos.ne')).up

end Good

/-! ### Families -/

section
variable {A R' : Type} [Reps A R']

structure Joint (x : A → Spot) (U : Set A) : Prop where
  good : ∀ t ∈ U, (x t).Good
  b : Width.Joint (fun t => (x t).b) U
  M : LiftsOn (fun t => (x t).M) U
  σ : LiftsOn (fun t => (x t).σ) U
  Q : LiftsOn (fun t => (x t).Q) U
  d : LiftsOn (fun t => (x t).d) U
  R : LiftsOn (fun t => (x t).R) U

namespace Joint
variable {p : A → Spot} {U : Set A} (l : Joint p U)
include l

theorem a : LiftsOn (fun t => (p t).a) U :=
  l.b.S.div l.M (fun t ht => (l.good t ht).Mpos.ne')

theorem J : LiftsOn (fun t => (p t).J) U :=
  l.d.mul l.R

theorem w : LiftsOn (fun t => (p t).w) U :=
  l.M.mul (l.Q.div l.R (fun t ht => (l.good t ht).Rpos.ne'))

theorem C : LiftsOn (fun t => (p t).C) U :=
  (l.σ.mul l.Q).div (.const P) (fun _ _ => Ppos.ne')

theorem s : LiftsOn (fun t => (p t).s) U :=
  ((LiftsOn.const 1).add (l.C.pow 2)).sqrt.inv
    (fun t _ => (K.sqrt_pos.mpr (p t).basepos).ne')

theorem c : LiftsOn (fun t => (p t).c) U :=
  l.C.mul l.s

theorem h : LiftsOn (fun t => (p t).h) U :=
  (((l.a.pow 2).mul l.J).div (.const 2) (fun _ _ => by norm_num)).add
    ((l.Q.div l.R (fun t ht => (l.good t ht).Rpos.ne')).mul l.c)

theorem Y : LiftsOn (fun t => (p t).Y) U :=
  (((l.a.pow 2).mul (l.J.pow 2)).add ((l.Q.mul l.c).mul l.d)).div (.const 2)
    (fun _ _ => by norm_num)

theorem L : LiftsOn (fun t => (p t).L) U :=
  (l.σ.mul l.s).div ((LiftsOn.const P).mul (l.h.pow 3))
    (fun t ht => mul_ne_zero Ppos.ne' (pow_ne_zero _ (l.good t ht).hpos.ne'))

theorem ζ : LiftsOn (fun t => (p t).ζ) U :=
  (l.R.mul l.L).mul (l.Y.sub (.const 1))

theorem N : LiftsOn (fun t => (p t).N) U :=
  ((LiftsOn.const 1).div (l.M.pow 3)
    (fun t ht => pow_ne_zero _ (l.good t ht).Mpos.ne')).add ((l.b.ell.mul l.M).mul l.b.g)

theorem cell : LiftsOn (fun t => (p t).cell) U :=
  Reel.lifts_iff.mpr
    ((l.b.ell.pair (l.b.ts.pair
      ((l.J.div l.M (fun t ht => (l.good t ht).Mpos.ne')).pair l.w))).pair
    (l.s.pair (l.c.pair (l.σ.pair (l.b.tune l.ζ)))))

end Joint
end

structure Path (x : K → Spot) : Prop where
  good : ∀ t ∈ delta, (x t).Good
  b : Width.Fixed (fun t => (x t).b)
  M : Gauged (x 0).M (fun t => (x t).M)
  σ : Fair (fun t => (x t).σ)
  Q : Fair (fun t => (x t).Q)
  d : Fair (fun t => (x t).d)
  R : Fair (fun t => (x t).R)

namespace Path
variable {p : K → Spot} (l : Path p)
include l

theorem center : (p 0).Good := l.good _ zero_mem_delta

theorem qr : Fair (fun t => (p t).Q/(p t).R) :=
  l.Q.divu l.R l.center.Rsame.2

theorem w : Gauged (p 0).cell.k (fun t => (p t).w) :=
  (l.M.mul_right l.qr).mono l.center.ksame.2

theorem a : Fair (fun t => (p t).a) :=
  ((l.b.gauged Width.S).div l.M .rfl).mono l.center.a

theorem J : Fair (fun t => (p t).J) :=
  l.d.mul_right l.R

theorem C : Fair (fun t => (p t).C) :=
  (l.σ.mul_right l.Q).divu (.constK Psame.1) Psame.2

theorem s : Fair (fun t => (p t).s) :=
  (((Fog.num 1).add (l.C.powu 2)).sqrtu (kFloor (p 0).base) (p 0).basepos).invu
    (kFloor (by
      exact (sq_le_sq₀ zero_le_one (K.sqrt_nonneg _)).mp
        (by rw [one_pow,K.sq_sqrt (p 0).basepos.le]; exact (p 0).base)))

theorem c : Fair (fun t => (p t).c) :=
  l.C.mul_right l.s

theorem h : Fair (fun t => (p t).h) :=
  (((l.a.powu 2).mul_right l.J).divu (.num 2) (kUnit 2).2).add
    (l.qr.mul_right l.c)

theorem Y : Fair (fun t => (p t).Y) :=
  (((l.a.powu 2).mul_right (l.J.powu 2)).add ((l.Q.mul_right l.c).mul_right l.d)).divu
    (.num 2) (kUnit 2).2

theorem L : Fair (fun t => (p t).L) :=
  (l.σ.mul_right l.s).divu ((Fog.constK Psame.1).mul_right (l.h.powu 3))
    (Psame.mulu (l.center.h.powu 3)).2

theorem ζ : Fair (fun t => (p t).ζ) :=
  (l.R.mul_right l.L).mul_right (l.Y.sub (.num 1))

theorem j : Gauged ((p 0).b.S)⁻¹ (fun t => (p t).cell.j) := by
  refine (l.J.div l.M .rfl).mono ?_
  rw [one_div]
  exact l.center.S_le.inv_rev l.center.width.pos.ne'

theorem jk : Fair (fun t => (p t).cell.j * (p t).cell.k) :=
  (l.J.mul_right l.h).congr (fun t ht => (l.good t ht).jk.symm)

theorem sweep : Reel.Sweep 3 (fun t => (p t).cell) where
  reach t ht := (l.good t ht).reach
  ell t ht := congrArg Width.ell (l.b t ht)
  ts t ht := congrArg Width.ts (l.b t ht)
  j := l.j.up (Budget.base_le _)
  w := l.w.up (Budget.base_le _)
  s := by
    have big : 1 ≲ₖ (p 0).cell.size :=
      l.center.s.2.trans (.of_abs_le (le_trans (le_add_of_nonneg_right plume_pos.le)
        (le_abs_self _)))
    exact (l.s.mono big).up (Budget.base_le _)
  c := l.c.up (Budget.base_le _)
  σ := l.σ.up (Budget.base_le _)
  z := (l.b.tune l.center.width l.ζ).up (Budget.base_le _)

theorem part1 : Gauged (1 / (p 0).M ^ 3) (fun t => 1 / (p t).M ^ 3) :=
  (Fog.num 1).div (l.M.pow 3) .rfl

theorem N : Gauged (p 0).N (fun t => (p t).N) :=
  (l.part1.mono (.of_le l.center.part1.le l.center.major)).add
    ((((l.b.gauged Width.ell).mul l.M).mul (l.b.gauged Width.g)).mono
      (.of_le l.center.part2.le l.center.major2))

theorem X : Fair (fun t => (p t).X) :=
  (l.part1.div l.N .rfl).mono (kBox l.center.X)

end Path

theorem Good.const {p} (g : Good p) : Path (fun _ => p) where
  good _ _ := g
  b _ _ := rfl
  M := .constK .rfl
  σ := .constK g.σsame.1
  Q := .constK g.Q
  d := .constK g.dsame.1
  R := .constK g.Rsame.1

end Spot

theorem tiny {t : K} (ht : t ∈ delta) : t ≺ₖ 1 := by
  simpa only [mon_zero] using (high_iff_kstrict.mp (mem_delta.mp ht)).down

theorem Spot.Good.scan {p} (g : Good p) (sm : p.Q ≺ₖ 1) :
    Path (fun t => {p with Q := t}) :=
  { g.const with
    Q := .id
    good := fun _ ht =>
      { g with
        Q := (tiny ht).bound
        sign := .inr (tiny ht)
        split := .inl (g.split.resolve_right (by
          linarith only [g.R.1,(abs_lt.mp (sm.less 1e-5)).2])) } }

/-! ## Parameter region and unknown rectangle -/

/-- Mass variation. -/
def lake : Twin.Interval := ⟨0.79,1.21,by norm_num⟩

abbrev masses := Set.Icc (0.5 : K) 2

private theorem pad_aux {a b t : K} [PlainK a] [PlainK b]
    (l : a < b) (ht : t ≺ₖ 1) : t ≤ b-a := by
  have : PlainK (b-a) := by
    obtain ⟨r,rfl⟩ := PlainK.eq (x := a)
    obtain ⟨s,rfl⟩ := PlainK.eq (x := b)
    exact ⟨s-r,(map_sub _ _ _).symm⟩
  exact (le_abs_self _).trans (ht.less _ (sub_pos.mpr l)).le

theorem pad {a b u v x t : K} [PlainK a] [PlainK b] [PlainK u] [PlainK v]
    (h : x ∈ Set.Icc a b) (ht : t ≺ₖ 1)
    (l : u < a := by norm_num) (r : b < v := by norm_num) : x+t ∈ Set.Icc u v := by
  constructor
  · have k := neg_le_neg (pad_aux l ht.neg)
    rw [neg_sub,neg_neg] at k
    exact le_trans (sub_le_iff_le_add'.mp k) (add_le_add h.1 le_rfl)
  · exact (add_le_add h.2 le_rfl).trans (le_sub_iff_add_le'.mp (pad_aux r ht))

theorem lake_masses {x} (h : x ∈ lake.seg) : x ∈ masses :=
  ⟨le_trans (by norm_num [lake]) h.1, h.2.trans (by norm_num [lake])⟩

theorem lake_shift {x t} (h : x ∈ lake.seg) (ht : t ∈ delta) : x+t ∈ masses := by
  change x ∈ Set.Icc 0.79 1.21 at h
  exact pad h (tiny ht)

/-- Bridge parameters. `u` is a tiny control in each equation, for
constructing correcting directions at our membranes later. -/
structure Bridge where
  b : Width
  M : K
  σ : K
  r : K
  m : K
  u : K × K

namespace Bridge

def box : Rect where
  X := ⟨0.5, 2, by norm_num⟩
  Y := ⟨1e-4, 40000, by norm_num⟩

def Wide (z : K × K) :=
  z.1 ∈ Set.Icc 0.4 3 ∧ z.2 ∈ Set.Icc 5e-5 50000

theorem wide {z} (h : z ∈ box.region) : Wide z :=
  ⟨⟨le_trans (by norm_num [box]) h.1.1, h.1.2.trans (by norm_num [box])⟩,
    ⟨le_trans (by norm_num [box]) h.2.1, h.2.2.trans (by norm_num [box])⟩⟩

variable (p : Bridge)

/-- Size of cotangent input. -/
def size := p.r+p.m

/-- Parameterize Q in terms of R. Using only the proportional term
keeps speed fixed (important for corrections and for joining charts).
Using only the constant term fixes inclination instead (important
for the final target). -/
def spot (z : K × K) : Spot :=
  ⟨p.b,p.M,p.σ,p.r*z.2+p.m/p.σ,z.1,z.2⟩

structure Good : Prop where
  width : p.b.Good
  min : p.b.S ≤ p.M
  speed : Price vmax p.M
  σ : p.σ ∈ masses
  r : p.r ∈ Set.Icc 0 2
  m : p.m ∈ Set.Icc 0 1e-6
  low : Low 6 p.size
  split : 0.5 ≤ p.b.S/p.M ∨ 0.5 ≤ p.r
  u : Price 100 p.u

namespace Good
variable {p} (g : p.Good) {z : K × K}
include g

theorem σsame : p.σ ≐ₖ 1 := kSqueeze g.σ

theorem σpos : 0 < p.σ := lt_of_lt_of_le (by norm_num) g.σ.1

theorem lowM : Low 0 p.M :=
  g.width.exactS.low.of_abs_le
    (by rw [abs_of_pos g.width.pos]; exact g.min.trans (le_abs_self _))

theorem rs : p.r ≲ₖ p.size := .of_le g.r.1 (le_add_of_nonneg_right g.m.1)
theorem ms : p.m ≲ₖ p.size := .of_le g.m.1 (le_add_of_nonneg_left g.r.1)

theorem size : p.size ≲ₖ 1 := (kBox g.r).add (kBox g.m)

theorem Qnonneg (h : Wide z) : 0 ≤ (p.spot z).Q :=
  add_nonneg (mul_nonneg g.r.1 (le_trans (by norm_num) h.2.1)) (div_nonneg g.m.1 g.σpos.le)

theorem Q (h : Wide z) : (p.spot z).Q ≐ₖ p.size := by
  refine ⟨(g.rs.mul_right (kBox h.2)).add (g.ms.divu g.σsame.2), ?_⟩
  have r : p.r ≲ₖ p.r*z.2 := by
    simpa only [mul_one] using (KBound.rfl (x := p.r) (b := Budget.base)).mul (kFloor h.2.1)
  have m : p.m ≲ₖ p.m/p.σ := by
    rw [div_eq_mul_inv]
    simpa only [mul_one] using (KBound.rfl (x := p.m)).mul g.σsame.invu.2
  have rp := mul_nonneg g.r.1 (le_trans (by norm_num) h.2.1)
  have mp := div_nonneg g.m.1 g.σpos.le
  exact (r.trans (.of_le rp (le_add_of_nonneg_right mp))).add
    (m.trans (.of_le mp (le_add_of_nonneg_left rp)))

theorem Qlow (h : Wide z) : Low 6 (p.spot z).Q :=
  low_iff_kbound.mpr ((low_iff_kbound.mp g.low).trans (g.Q h).2.up)

theorem Qpos (h : Wide z) : 0 < (p.spot z).Q :=
  lt_of_le_of_ne (g.Qnonneg h) (Ne.symm (g.Qlow h).ne_zero)

theorem split2 (h : Wide z) (l : 0.5 ≤ p.r) :
    0.5*z.2 ≤ (p.spot z).Q :=
  le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right l (le_trans (by norm_num) h.2.1))
    (div_nonneg g.m.1 g.σpos.le)

theorem spot (h : Wide z) : (p.spot z).Good where
  width := g.width
  min := g.min
  speed := g.speed
  σ := g.σ
  d := h.1
  R := h.2
  Q := (g.Q h).1.trans g.size
  sign := .inl (g.Qnonneg h)
  split := g.split.imp id (g.split2 h)

theorem c_nonneg (h : Wide z) : 0 ≤ (p.spot z).c :=
  (g.spot h).c_nonneg (g.Qnonneg h)

theorem wpos (h : Wide z) : 0 < (p.spot z).w :=
  mul_pos (g.spot h).Mpos (div_pos (g.Qpos h) (g.spot h).Rpos)

theorem low_w (h : Wide z) : Low 6 (p.spot z).w := by
  have v := g.lowM.mul
    ((g.Qlow h).div (g.spot h).Rsame.1.priceu (g.spot h).Rpos.ne')
  rw [sub_zero, zero_add] at v
  exact v

theorem mass {x} (h : x ∈ masses) : Good {p with σ := x} := { g with σ := h }

end Good

section
variable {A R : Type} [Reps A R]

structure Joint (x : A → Bridge) (U : Set A) : Prop where
  good : ∀ t ∈ U, (x t).Good
  b : Width.Joint (fun t => (x t).b) U
  M : LiftsOn (fun t => (x t).M) U
  σ : LiftsOn (fun t => (x t).σ) U
  r : LiftsOn (fun t => (x t).r) U
  m : LiftsOn (fun t => (x t).m) U
  u : LiftsOn (fun t => (x t).u) U

namespace Joint

variable {p : A → Bridge} {U : Set A}

theorem const {p} (g : Good p) : Joint (fun _ => p) U :=
  ⟨fun _ _ => g,.const g.width,.const _,.const _,.const _,.const _,.const _⟩

theorem comp (l : Joint p U) {X Y : Type} [Reps X Y] {f : X → A} {s : Set X}
    (a : LiftsOn f s) (h : Set.MapsTo f s U) :
    Joint (fun x => p (f x)) s :=
  ⟨fun _ hx => l.good _ (h hx),l.b.comp a h,
    l.M.comp a h, l.σ.comp a h, l.r.comp a h, l.m.comp a h, l.u.comp a h⟩

theorem spot (l : Joint p U) {z : A → K × K} (zl : LiftsOn z U)
    (h : ∀ t ∈ U, Wide (z t)) :
    Spot.Joint (fun t => (p t).spot (z t)) U where
  good t ht := (l.good t ht).spot (h t ht)
  b := l.b
  M := l.M
  σ := l.σ
  d := zl.fst
  R := zl.snd
  Q := (l.r.mul zl.snd).add (l.m.div l.σ (fun t ht => (l.good t ht).σpos.ne'))

theorem mass {p} (g : Good p) :
    Joint (fun t => {p with σ := t}) lake.seg :=
  { const g with
    good := fun _ ht => g.mass (lake_masses ht)
    σ := .id }

end Joint
end

structure Path (x : K → Bridge) : Prop where
  good : ∀ t ∈ delta, (x t).Good
  b : Width.Fixed (fun t => (x t).b)
  M : Gauged (x 0).M (fun t => (x t).M)
  σ : Fair (fun t => (x t).σ)
  r : Gauged (x 0).size (fun t => (x t).r)
  m : Gauged (x 0).size (fun t => (x t).m)
  u : Arc (fun t => (x t).u)

namespace Path

theorem center {p} (l : Path p) : (p 0).Good := l.good _ zero_mem_delta

theorem const {p} (g : Good p) : Path (fun _ => p) :=
  ⟨fun _ _ => g, fun _ _ => rfl,.constK .rfl,.constK g.σsame.1,.constK g.rs,
    .constK g.ms,.const _⟩

theorem mass {p} (g : Good p) {x} (hx : x ∈ lake.seg) :
    Path (fun t => {p with σ := x+t}) :=
  { const g with
    good := fun _ ht => g.mass (lake_shift hx ht)
    σ := .add_id (kBox (lake_masses hx)) }

end Path

structure Line (z : K → K × K) : Prop where
  wide : ∀ t ∈ delta, Wide (z t)
  fst : Fair (fun t => (z t).1)
  snd : Fair (fun t => (z t).2)

namespace Line
variable {z : K × K} (h : z ∈ box.region)
include h

theorem fixed : Line (fun _ => z) :=
  ⟨fun _ _ => Bridge.wide h,.constK (kBox (Bridge.wide h).1),
    .constK (kBox (Bridge.wide h).2)⟩

theorem x : Line (fun t => (z.1+t,z.2)) :=
  { fixed h with
    fst := .add_id (kBox (Bridge.wide h).1)
    wide := fun t ht => by
      refine ⟨show z.1+t ∈ Set.Icc 0.4 3 from ?_,(Bridge.wide h).2⟩
      have d : z.1 ∈ Set.Icc 0.5 2 := h.1
      exact pad d (tiny ht) }

theorem y : Line (fun t => (z.1,z.2+t)) :=
  { fixed h with
    snd := .add_id (kBox (Bridge.wide h).2)
    wide := fun t ht => by
      refine ⟨(Bridge.wide h).1,show z.2+t ∈ Set.Icc 5e-5 50000 from ?_⟩
      have d : z.2 ∈ Set.Icc 1e-4 40000 := h.2
      exact pad d (tiny ht) }

end Line

namespace Path
variable {p : K → Bridge} {z : K → K × K}
variable (l : Path p) (v : Line z)
include l v

theorem Q : Gauged ((p 0).spot (z 0)).Q (fun t => ((p t).spot (z t)).Q) :=
  ((l.r.mul_right v.snd).add (l.m.divu l.σ l.center.σsame.2)).mono
    (l.center.Q (v.wide _ zero_mem_delta)).2

theorem spot : Spot.Path (fun t => (p t).spot (z t)) where
  good t ht := (l.good t ht).spot (v.wide t ht)
  b := l.b
  M := l.M
  σ := l.σ
  Q := (l.Q v).mono (l.center.spot (v.wide _ zero_mem_delta)).Q
  d := v.fst
  R := v.snd

theorem beta : Gauged ((p 0).spot (z 0)).cell.beta (fun t => ((p t).spot (z t)).cell.beta) := by
  have g := (l.spot v).center
  exact (l.σ.mono g.σsame.2).mul
    (l.M.mul ((l.Q v).div (v.snd.mono g.Rsame.2) .rfl))

end Path
end Bridge

theorem fog_rate {b} {f : K → K} (h : Fog b 3 1 f) : Twin.Rate b f :=
  ⟨_, (After.of_arc h.arc).holAt.hasDifZ 1, by rw [← coeffZ_one]; exact h.coef 1 (by decide)⟩

theorem log_rate {f} (h : Gauged (f 0) f) (ne : ∀ t ∈ delta, f t ≠ 0) :
    Twin.Rate Budget.base (fun t => K.log (f t)) := by
  have z := ne 0 zero_mem_delta
  have a : Fair (fun t => K.log (f t) - K.log (f 0)) :=
    ((h.div (.constK .rfl) .rfl).log .rfl (by rw [div_self z,K.log_one]; exact .zero)).congr
      (fun t ht => K.log_div (ne t ht) z)
  obtain ⟨d,k,p⟩ := fog_rate a
  exact ⟨d, by
    simpa only [sub_add_cancel,add_zero] using k.add (.const (K.log (f 0))),p⟩

/-! ## From general analytic arcs to macro paths -/

/-- Twenty price units suffice to enter the Gauged regime, up to moderate
scale factors. This lets us show analyticity on arbitrary paths after
some shrinking, by reusing macro results. -/
theorem enter {M} {f : K → K}
    (a : Arc f) (v : f 0 ≲ₖ M) (low : Low 10 M)
    (d : ∀ t ∈ delta, Price (-1) (f t)) :
    Gauged M (fun t => f (mon 20*t)) := by
  refine ClothCalc.fog_tiny (Delay.of_arc a (by norm_num)).arc
    (by simpa only [mul_zero] using v) ?_ low (show 10 < -1+20 by norm_num)
  intro t ht
  rw [mul_zero]
  simpa only [zero_add] using (Delay.zero_iff.mpr a).price le_rfl d
    (by norm_num : (0:ℝ) ≤ 20) ht

theorem enter_base {f : K → K} (a : Arc f) (d : ∀ t ∈ delta, f t ≲ₖ 1) :
    Fair (fun t => f (mon 20*t)) :=
  enter a (d _ zero_mem_delta) (ExactPrice.one.low.mono (by norm_num))
    (fun t ht => (d t ht).priceu.mono (by norm_num))

namespace Bridge

structure Film (p : K → Bridge) : Prop where
  good : ∀ t ∈ delta, (p t).Good
  b : Width.Fixed (fun t => (p t).b)
  M : Arc (fun t => (p t).M)
  σ : Arc (fun t => (p t).σ)
  r : Arc (fun t => (p t).r)
  m : Arc (fun t => (p t).m)
  u : Arc (fun t => (p t).u)

namespace Film
variable {p : K → Bridge}

theorem shrink (a : Film p) {r} (hr : 0 ≤ r) : Film (fun t => p (mon r*t)) where
  good _ ht := a.good _ (Delay.mem hr ht)
  b := a.b.shrink hr
  M := (Delay.of_arc a.M hr).arc
  σ := (Delay.of_arc a.σ hr).arc
  r := (Delay.of_arc a.r hr).arc
  m := (Delay.of_arc a.m hr).arc
  u := (Delay.of_arc a.u hr).arc

theorem path (a : Film p) : Path (fun t => p (mon 20*t)) := by
  have s := a.shrink (by norm_num : (0:ℝ) ≤ 20)
  have g := a.good _ zero_mem_delta
  refine ⟨s.good,s.b,?_,enter_base a.σ (fun t ht => (a.good t ht).σsame.1),?_,?_,s.u⟩
  · simpa only [mul_zero] using enter a.M .rfl (g.lowM.mono (by norm_num))
      (fun t ht => (a.good t ht).speed.mono (by unfold vmax; price []))
  · simpa only [mul_zero] using enter a.r g.rs (g.low.mono (by norm_num))
      (fun t ht => (kBox (a.good t ht).r).priceu.mono (by norm_num))
  · simpa only [mul_zero] using enter a.m g.ms (g.low.mono (by norm_num))
      (fun t ht => (kBox (a.good t ht).m).priceu.mono (by norm_num))

end Film

theorem Line.enter {z : K → K × K} (a : Arc z) (d : ∀ t ∈ delta, Wide (z t)) :
    Line (fun t => z (mon 20*t)) where
  wide _ ht := d _ (Delay.mem (by norm_num) ht)
  fst := enter_base a.fst (fun t ht => kBox (d t ht).1)
  snd := enter_base a.snd (fun t ht => kBox (d t ht).2)

end Bridge

/-! ## Checking the model stress profile

Two terms of the stress will have weights `X` and `1-X`. We need a
bracket and sufficient slope for any proportion.
-/

namespace Spot

def profile (p : Spot) (D d H : K) :=
  p.X * ((D/p.σ^2) * (p.Y - d + H*p.s/p.σ)) + (1-p.X) * (p.Y-1)

end Spot

namespace Bridge

structure Coeff (D d H : K) : Prop where
  pos : 0 < D
  same : D ≐ₖ 1
  d : d ∈ Set.Icc 0.001 100
  H : |H| ≤ 1e-20

namespace Coeff
variable {D d H : K} (f : Coeff D d H)
include f

theorem fair {x} (l : Spot.Path x) : Fair (fun t => (x t).profile D d H) :=
  (l.X.mul_right (((Fog.constK f.same.1).divu (l.σ.powu 2) (l.center.σsame.powu 2).2).mul_right
    ((l.Y.sub (.constK (kBox f.d))).add
      (((Fog.constK (kCeil f.H)).mul_right l.s).divu l.σ l.center.σsame.2)))).add
    (((Fog.num 1).sub l.X).mul_right (l.Y.sub (.num 1)))

theorem tiny {x} (h : Spot.Good x) {s : K} (hs : |s| ≤ 1e5) : |H*s/x.σ| ≤ 1e-10 := by
  rw [abs_div,abs_of_pos h.σpos,abs_mul]
  apply (div_le_iff₀ h.σpos).mpr
  apply (mul_le_mul f.H hs (abs_nonneg _) (by norm_num)).trans
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h.σ.1 (by norm_num))

abbrev Strong (x : K) := 0 ≤ x ∧ 1 ≲ₖ x

omit f in
theorem strong {x : K} (hx : 1e-8 ≤ x) : Strong x :=
  ⟨le_trans (by norm_num) hx,kFloor hx⟩

/-- Neither scale loses all the slope when mixed with the other. -/
theorem mix {x} (h : Spot.Good x) {y z} (hy : Strong y) (hz : Strong z) :
    Strong (x.X * ((D/x.σ^2)*y) + (1-x.X)*z) := by
  have a := mul_nonneg h.X.1
    (mul_nonneg (div_pos f.pos (pow_pos h.σpos 2)).le hy.1)
  have b := mul_nonneg (sub_nonneg.mpr h.X.2) hz.1
  refine ⟨add_nonneg a b,?_⟩
  rcases le_total 0.5 x.X with g|g
  · refine KBound.trans ?_ (.of_le a (le_add_of_nonneg_right b))
    simpa only [mul_one] using (kFloor g).mul
      ((f.same.divu (h.σsame.powu 2)).2.mul hy.2)
  · refine KBound.trans ?_ (.of_le b (le_add_of_nonneg_left a))
    have v : 0.5 ≤ 1-x.X := le_trans (by norm_num) (sub_le_sub_left g 1)
    simpa only [mul_one] using (kFloor v).mul hz.2

theorem lower {x} (h : Spot.Good x) (hy : x.Y ≤ 0.0005) :
    Strong (-x.profile D d H) := by
  rw [Spot.profile,neg_add,← mul_neg,← mul_neg,← mul_neg]
  apply f.mix h
  · have e := f.tiny h (s := x.s) (by rw [abs_of_pos x.spos]; exact x.unit_s.trans (by norm_num))
    exact strong (le_trans (by norm_num)
      (neg_le_neg (add_le_add (sub_le_sub hy f.d.1) (abs_le.mp e).2)))
  exact strong (le_trans (by norm_num) (neg_le_neg (sub_le_sub_right hy 1)))

theorem upper {x} (h : Spot.Good x) (hy : 500 ≤ x.Y) :
    Strong (x.profile D d H) := by
  apply f.mix h
  · have e := f.tiny h (s := x.s) (by rw [abs_of_pos x.spos]; exact x.unit_s.trans (by norm_num))
    exact strong (le_trans (by norm_num)
      (add_le_add (sub_le_sub hy f.d.2) (abs_le.mp e).1))
  exact strong (le_trans (by norm_num) (sub_le_sub_right hy 1))

end Coeff

namespace Good
variable {p : Bridge} (g : p.Good)
include g

theorem small {z} (w : Wide z) (r : z.2 = 1e-4) : (p.spot z).Y ≤ 0.0005 := by
  let x := p.spot z
  have h : x.Good := g.spot w
  have jm : 0 < x.J := mul_pos h.dpos h.Rpos
  have j : x.J ≤ 3 * 1e-4 :=
    mul_le_mul h.d.2 r.le h.Rpos.le (by norm_num)
  have q : x.Q ≤ 2*1e-4 + 1e-6/0.5 :=
    add_le_add (mul_le_mul g.r.2 r.le h.Rpos.le (by norm_num))
      (div_le_div₀ (by norm_num) g.m.2 (by norm_num) g.σ.1)
  have v := mul_le_mul (pow_le_pow_left₀ h.apos.le h.unit_a 2)
    (pow_le_pow_left₀ jm.le j 2) (sq_nonneg _) (sq_nonneg _)
  have u := mul_le_mul (mul_le_mul q ((le_abs_self _).trans x.unit_c)
    (g.c_nonneg w) (by norm_num)) h.d.2 h.dpos.le (by norm_num)
  apply (div_le_iff₀ (by norm_num : (0:K) < 2)).mpr
  exact (add_le_add v u).trans (by norm_num)

theorem large {z} (w : Wide z) (r : z.2 = 40000) : 500 ≤ (p.spot z).Y := by
  let x := p.spot z
  have h : x.Good := g.spot w
  apply (le_div_iff₀ (by norm_num : (0:K) < 2)).mpr
  rcases h.split with a|q
  · have j : 0.4*40000 ≤ x.J :=
      mul_le_mul h.d.1 r.ge (by norm_num) h.dpos.le
    have l := mul_le_mul (pow_le_pow_left₀ (by norm_num) a 2)
      (pow_le_pow_left₀ (by norm_num) j 2) (sq_nonneg _) (sq_nonneg _)
    exact le_add_of_le_of_nonneg (le_trans (by norm_num) l)
      (mul_nonneg (mul_nonneg (g.Qnonneg w) (g.c_nonneg w)) h.dpos.le)
  · have c := (h.dominant q).2.2
    rw [show x.R = 40000 from r] at q
    have m := mul_nonneg (g.Qnonneg w) (g.c_nonneg w)
    have l := mul_le_mul (mul_le_mul q c (by norm_num) (g.Qnonneg w))
      h.d.1 (by norm_num) m
    exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (le_trans (by norm_num) l)

theorem bracket {D d H} (f : Coeff D d H) {x} (hx : x ∈ box.X.seg) :
    Bracket box.Y (fun y => (p.spot (x,y)).profile D d H) := by
  have a := wide (z := (x,box.Y.a)) ⟨hx,box.Y.left⟩
  have b := wide (z := (x,box.Y.b)) ⟨hx,box.Y.right⟩
  have l := f.lower (g.spot a) (g.small a rfl)
  have u := f.upper (g.spot b) (g.large b rfl)
  exact ⟨neg_nonneg.mp l.1,l.2.trans (.of_abs_le (abs_neg _).le),u.1,u.2⟩

end Good

/-! ### Slope in R -/

namespace Tangent

abbrev Has (f : K → K) (v : K) := HasDifZ f 0 1 v

variable {f : K → K} {v : K}

private theorem left (a) (j : Has f v) : Has (fun t => a*f t) (a*v) :=
  j.const_smul a

private theorem right (j : Has f v) (a) : Has (fun t => f t*a) (v*a) := by
  simpa only [mul_zero,add_zero] using j.mul (.const a)

private theorem div (j : Has f v) (a) : Has (fun t => f t/a) (v/a) := by
  simpa only [div_eq_mul_inv] using right j a⁻¹

private theorem add (j : Has f v) (a) : Has (fun t => f t+a) v := by
  simpa only [add_zero] using j.add (.const a)

private theorem sub (j : Has f v) (a) : Has (fun t => f t-a) v := by
  simpa only [sub_zero] using j.sub (.const a)

private theorem angle {x} (l : Spot.Path x)
    (j : Has (fun t => (x t).C) v) :
    Has (fun t => (x t).s) (- (x 0).c * (x 0).s^2 * v) ∧
    Has (fun t => (x t).c) ((x 0).s^3 * v) := by
  obtain ⟨ds,s,-⟩ := fog_rate l.s
  let u := x 0
  let dc := v*u.s + u.C*ds
  have c : Has (fun t => (x t).c) dc := j.mul s
  have m : u.s*ds + u.c*dc = 0 := by
    have h := (s.pow 2).add (c.pow 2)
    rw [show (fun t => (x t).s^2 + (x t).c^2) = (fun _ => 1) from funext fun t => (x t).circle] at h
    have e := h.difZ.symm.trans (HasDifZ.const _).difZ
    norm_num at e
    change 2*u.s*ds + 2*u.c*dc = 0 at e
    linear_combination e/2
  have eqc : dc = u.s^3*v := by
    have idc : u.c = u.C*u.s := rfl
    have r : dc = v*u.s + u.C*ds := rfl
    linear_combination -dc*u.circle + u.s^2*r + u.c*m - u.s*ds*idc
  have eqs : ds = -u.c*u.s^2*v := by
    apply mul_left_cancel₀ u.spos.ne'
    rw [eqc] at m
    linear_combination m
  rw [eqs] at s
  rw [eqc] at c
  exact ⟨s,c⟩

variable (p : Bridge) (z : K × K)

private def line (t) := p.spot (z.1,z.2+t)
private theorem zero : line p z 0 = p.spot z := by simp [line]

private def vC := p.σ*p.r/P
private def vs :=
  let x := p.spot z; -x.c*x.s^2*vC p
private def vc := (p.spot z).s^3*vC p
private def vY :=
  let x := p.spot z
  (x.a^2*(2*x.J*x.d) + (p.r*x.c+x.Q*vc p z)*x.d)/2

private theorem R : Has (fun t => z.2+t) 1 := by
  simpa only [zero_add] using
    ((HasDifZ.const z.2).add (HasDifZ.id (x := 0) (v := (1:K))))

private theorem Q : Has (fun t => (line p z t).Q) p.r := by
  have h := add (left p.r (R z)) (p.m/p.σ)
  rw [mul_one] at h
  exact h

variable {p z} (g : p.Good) (w : z ∈ box.region)
include g w

private theorem sc :
    Has (fun t => (line p z t).s) (vs p z) ∧ Has (fun t => (line p z t).c) (vc p z) := by
  have l : Spot.Path (line p z) := (Path.const g).spot (Line.y w)
  have h := angle l (v := vC p) (div (left p.σ (Q p z)) P)
  rw [zero] at h
  exact h

private theorem Y : Has (fun t => (line p z t).Y) (vY p z) := by
  let x := p.spot z
  have j : Has (fun t => (line p z t).J) x.d := by
    have h := left x.d (R z)
    rw [mul_one] at h
    exact h
  have j2 := j.pow 2
  norm_num at j2
  have q := (Q p z).mul (sc g w).2
  rw [zero] at j2 q
  exact div ((left (x.a^2) j2).add (right q x.d)) 2

omit w in
private theorem nonneg : 0 ≤ vC p :=
  div_nonneg (mul_nonneg g.σpos.le g.r.1) Ppos.le

private theorem vs_bound : |vs p z| ≤ 1e5 := by
  let x := p.spot z
  have h : x.Good := g.spot (wide w)
  have j : p.r*x.R ≤ x.Q :=
    le_add_of_nonneg_right (div_nonneg g.m.1 g.σpos.le)
  have a : vC p*x.R ≤ x.C := by
    rw [vC,div_mul_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j g.σpos.le) Ppos.le
  have c : 0 ≤ x.c := g.c_nonneg (wide w)
  have b : (vC p*x.R)*x.s ≤ x.c := mul_le_mul_of_nonneg_right a x.spos.le
  apply le_of_mul_le_mul_right _ h.Rpos
  calc
    |vs p z| * x.R = (x.c*x.s)*(vC p*x.R*x.s) := by
      change |-x.c*x.s^2*vC p| * _ = _
      rw [neg_mul,neg_mul,abs_neg,abs_of_nonneg
        (mul_nonneg (mul_nonneg c (sq_nonneg _)) (nonneg g))]
      ring
    _ ≤ x.c*x.s := mul_le_of_le_one_right (mul_nonneg c x.spos.le)
      (b.trans ((le_abs_self _).trans x.unit_c))
    _ ≤ x.c := mul_le_of_le_one_right c x.unit_s
    _ ≤ _ := ((le_abs_self _).trans x.unit_c).trans
      (le_trans (by norm_num) (mul_le_mul_of_nonneg_left h.R.1 (by norm_num)))

private theorem riseY : 1e-6 ≤ vY p z := by
  let x := p.spot z
  have h : x.Good := g.spot (wide w)
  have j : 0.4*5e-5 ≤ x.J :=
    mul_le_mul h.d.1 h.R.1 (by norm_num) h.dpos.le
  have d : 2*(0.4*5e-5)*0.4 ≤ 2*x.J*x.d := by
    have j' := mul_le_mul_of_nonneg_left j (by norm_num : (0:K) ≤ 2)
    exact mul_le_mul j' h.d.1 (by norm_num) (le_trans (by norm_num) j')
  have q : 0 ≤ x.Q*vc p z :=
    mul_nonneg (g.Qnonneg (wide w)) (mul_nonneg (pow_nonneg x.spos.le _) (nonneg g))
  apply (le_div_iff₀ (by norm_num : (0:K) < 2)).mpr
  rcases g.split with a|r
  · have a : 0.5 ≤ x.a := a
    have l := mul_le_mul (pow_le_pow_left₀ (by norm_num) a 2) d
      (by norm_num) (sq_nonneg _)
    exact le_add_of_le_of_nonneg (le_trans (by norm_num) l)
      (mul_nonneg (add_nonneg (mul_nonneg g.r.1 (g.c_nonneg (wide w))) q) h.dpos.le)
  · have c := (h.dominant (g.split2 (wide w) r)).2.2
    have v := le_add_of_le_of_nonneg (mul_le_mul r c (by norm_num) g.r.1) q
    have l := mul_le_mul v h.d.1 (by norm_num) (le_trans (by norm_num) v)
    exact le_add_of_nonneg_of_le
      (mul_nonneg (sq_nonneg _) (le_trans (by norm_num) d)) (le_trans (by norm_num) l)

theorem rise {D d H} (f : Coeff D d H) :
    substantial (difZ (fun t => (p.spot (z.1,z.2+t)).profile D d H) 0 1) := by
  constructor
  · obtain ⟨u,e,k⟩ := fog_rate (f.fair ((Path.const g).spot (Line.y w)))
    rw [e.difZ]; exact k
  let x := p.spot z
  have h : x.Good := g.spot (wide w)
  have y := Y g w
  have j : Has (fun t => (p.spot (z.1,z.2+t)).profile D d H)
      (x.X * ((D/x.σ^2) * (vY p z + H*vs p z/x.σ)) + (1-x.X)*vY p z) :=
    (left x.X (left (D/x.σ^2) ((sub y d).add (div (left H (sc g w).1) x.σ)))).add
      (left (1-x.X) (sub y 1))
  have e := abs_le.mp (f.tiny h (vs_bound g w))
  rw [j.difZ]
  have r := riseY g w
  exact (f.mix h (Coeff.strong (le_trans (by norm_num) (add_le_add r e.1)))
    (Coeff.strong (le_trans (by norm_num) r))).2

end Tangent

theorem center : Twin.Bracket box.X (fun x => x-1) := by
  have a : 1 ≲ₖ -(box.X.a-1) := kFloor (show 0.4 ≤ _ by norm_num [box])
  exact ⟨by norm_num [box],a.trans (.of_abs_le (abs_neg _).le),
    by norm_num [box],kFloor (show 1 ≤ _ by norm_num [box])⟩

theorem bounded {z} (h : z ∈ box.region) : Price 0 z :=
  (kBox (wide h).1).priceu.pair (kBox (wide h).2).priceu

end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion
