module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Raster
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Annular angular grids

Here we build the `Raster` geometry. We place the grids of chord centers
at very nearly the target spacing, taking complete blocks between the
two aperture bounds (whole-circle blocks for ring geometry).
Cf. ADS dann.

There are discrete choices to be made, including by floor and round.
They're harmless. For example when aperture placement or a count is
ambiguous, one simply reads the actual choices made at raw level.
For the distance functions we check more: that we can read them jointly
in all arguments.

At the end we also verify scanning in a ribbon (`Scanner`).

We use angular coordinates scaled into pocket units. Thus the period
is `circuit b`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide

namespace Weft
open scoped KArith
variable [Zoom]
section

/-! ## Basic gap and integer calculations -/

structure Gap (P : K → Prop) (δ : K → K) : Prop where
  nearest (x) : ∃ y, P y ∧ δ x = |x - y|
  le (x) {y} : P y → δ x ≤ |x - y|

namespace Gap
variable {P : K → Prop} {δ : K → K} (h : Gap P δ) {x y : K}
include h

theorem nonneg (x) : 0 ≤ δ x := by
  obtain ⟨_,_,e⟩ := h.nearest x
  exact e.symm ▸ abs_nonneg _

theorem zero_iff : δ x = 0 ↔ P x := by
  constructor
  · intro g
    obtain ⟨y,hy,e⟩ := h.nearest x
    exact sub_eq_zero.mp (abs_eq_zero.mp (e.symm.trans g)) ▸ hy
  · intro hx
    exact (show δ x ≤ 0 by simpa using h.le x hx).antisymm (h.nonneg _)

theorem sub (x y) : δ x ≤ δ y + |x - y| := by
  obtain ⟨z,hz,e⟩ := h.nearest y
  rw [e, add_comm]
  exact (h.le x hz).trans (abs_sub_le ..)

theorem lip (x y) : |δ x - δ y| ≤ |x - y| :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (h.sub x y), by
    rw [abs_sub_comm]
    exact sub_le_iff_le_add'.mpr (h.sub y x)⟩

theorem neg (g : ∀ z, P z → P (-z)) (x) : δ (-x) = δ x := by
  have H (w) : δ (-w) ≤ δ w := by
    obtain ⟨y,hy,e⟩ := h.nearest w
    have hy := h.le (-w) (g y hy)
    rwa [neg_sub_neg, abs_sub_comm, ← e] at hy
  exact (H x).antisymm (by simpa only [neg_neg] using H (-x))

theorem add (t : K) (g : ∀ z, P (z + t) ↔ P z) (x) : δ (x + t) = δ x := by
  apply le_antisymm
  · obtain ⟨y,hy,e⟩ := h.nearest x
    have hy := h.le (x+t) ((g y).mpr hy)
    rwa [add_sub_add_right_eq_sub, ← e] at hy
  · obtain ⟨y,hy,e⟩ := h.nearest (x+t)
    rw [e, ← sub_sub_eq_add_sub]
    exact h.le x ((g _).mp (by rwa [sub_add_cancel]))

end Gap

def Multiples (p y : K) : Prop := ∃ i, IntK i ∧ y = i*p

namespace Multiples
variable {p i x y : K}
theorem zero : Multiples p 0 := ⟨0,.zero,(zero_mul p).symm⟩
theorem self : Multiples p p := ⟨1,.one,(one_mul p).symm⟩
theorem mk (h : IntK i) : Multiples p (i*p) := ⟨_,h,rfl⟩

theorem neg (h : Multiples p x) : Multiples p (-x) := by
  obtain ⟨_,hi,rfl⟩ := h
  exact ⟨_,hi.neg,(neg_mul ..).symm⟩

theorem add (h : Multiples p x) (g : Multiples p y) : Multiples p (x+y) := by
  obtain ⟨_,hi,rfl⟩ := h
  obtain ⟨_,hj,rfl⟩ := g
  exact ⟨_,hi.add hj,(add_mul ..).symm⟩

theorem sub (h : Multiples p x) (g : Multiples p y) : Multiples p (x-y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

theorem of (h : Multiples p x) (g : Multiples x y) : Multiples p y := by
  obtain ⟨_,hi,rfl⟩ := h
  obtain ⟨_,hj,rfl⟩ := g
  exact ⟨_,hj.mul hi,(mul_assoc ..).symm⟩

theorem sep (hp : 0 < p) (h : Multiples p x) (g : Multiples p y)
    (e : x ≠ y) : p ≤ |x-y| := by
  obtain ⟨i,hi,hi'⟩ := h.sub g
  rcases lt_trichotomy i 0 with u|rfl|u
  · exact le_trans (by karith [mul_le_mul_of_nonneg_right (hi.add_one_le .zero u) hp.le, hi'])
      (neg_le_abs _)
  · exact (e (sub_eq_zero.mp (hi'.trans (zero_mul _)))).elim
  · exact le_trans (by karith [mul_le_mul_of_nonneg_right (IntK.zero.add_one_le hi u) hp.le, hi'])
      (le_abs_self _)

end Multiples

def tri (p x : K) : K := |x - (x/p + 1/2).floor * p|

def triR (p x : ℝ) : ℝ := |x - ⌊x/p + 1/2⌋ * p|

variable {p x y : K}

theorem half_round (hp : 0 < p) {i : K} (l : i ≤ x/p + 1/2)
    (u : x/p + 1/2 ≤ i+1) : |x - i*p| ≤ p/2 := by
  have l := (le_div_iff₀ hp).mp (sub_le_iff_le_add.mpr l)
  have u := (div_le_iff₀ hp).mp (le_sub_iff_add_le.mpr u)
  exact abs_le.mpr ⟨by karith [l], by karith [u]⟩

theorem tri_half (hp : 0 < p) (x : K) : tri p x ≤ p/2 :=
  half_round hp (K.floor_le _) (K.lt_floor_add_one _).le

private theorem nearest_of_half {z} (hp : 0 < p) (hy : Multiples p y) (hz : Multiples p z)
    (h : |x-y| ≤ p/2) : |x-y| ≤ |x-z| := by
  rcases eq_or_ne y z with rfl|e
  · exact le_rfl
  · have g := abs_sub_le y x z
    rw [abs_sub_comm y x] at g
    karith [hy.sep hp hz e,g,h]

theorem tri_gap (hp : 0 < p) : Gap (Multiples p) (tri p) where
  nearest _ := ⟨_, .mk (IntK.floor _), rfl⟩
  le x _ hy := nearest_of_half hp (.mk (IntK.floor _)) hy (tri_half hp x)

theorem tri_eq (hp : 0 < p) (hy : Multiples p y) (h : |x-y| ≤ p/2) :
    tri p x = |x-y| :=
  ((tri_gap hp).le x hy).antisymm (nearest_of_half hp hy (.mk (IntK.floor _)) h)

theorem tri_neg (hp : 0 < p) (x : K) : tri p (-x) = tri p x :=
  (tri_gap hp).neg (fun _ hy => hy.neg) x

theorem tri_add (hp : 0 < p) (hy : Multiples p y) (x) : tri p (x + y) = tri p x :=
  (tri_gap hp).add _ (fun z => ⟨fun g => (add_sub_cancel_right z y) ▸ g.sub hy,
    fun g => g.add hy⟩) x

-- Cf. IntK.exists_floor.

theorem floor_reads {u : Hy ℝ} (h : Reads x u) :
    ∃ i, Reads i (↑⌊u⌋) ∧ IntK i ∧ i ≤ x ∧ x ≤ i+1 := by
  have hm : Moderate ↑⌊u⌋ := by
    have : Moderate (u - ↑⌊u⌋) :=
      (Moderate.const 1).of_bound (.of_le
        (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
        (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
    simpa only [sub_sub_cancel] using h.moderate.sub this
  obtain ⟨i,hi⟩ := hm.exists_value
  exact ⟨_, hi, ⟨_,hi⟩, hi.le h (.of_forall (Int.floor_le _)),
    h.le (hi.add .one) (.of_forall (Int.lt_floor_add_one _).le)⟩

theorem tri_reads (hp : 0 < p) {u v : Hy ℝ} (h : Reads p u) (g : Reads x v) :
    Reads (tri p x) (triR u v) := by
  have r := (g.div h hp.ne').add (Reads.one.div (.ofNat 2) (by norm_num))
  obtain ⟨_,hi,j,l,b⟩ := floor_reads r
  rw [tri_eq hp (.mk j) (half_round hp l b)]
  exact (g.sub (hi.mul h)).abs

theorem tri_lifts (hp : 0 < p) : Lifts (tri p) :=
  ⟨triR (rep p), fun _ _ _ hx => tri_reads hp (Reads.rep _) hx⟩

/-! ## Post gaps -/

def mark (b : Ann K) (i : Fin 4) := b.a * b.center i

def markR (b : Ann ℝ) (i : Fin 4) :=
  b.a * ![b.offR, Real.pi - b.offL, Real.pi + b.offL, 2*Real.pi - b.offR] i

def circuitR (b : Ann ℝ) := b.a * (2 * Real.pi)

def least4 {R : Type} [Min R] (f : Fin 4 → R) :=
  min (min (f 0) (f 1)) (min (f 2) (f 3))

def postGapR (p : ℝ) (z : Fin 4 → ℝ) (x : ℝ) :=
  least4 (fun i => triR p (x - z i))

def apertureR (b : Ann ℝ) := postGapR (circuitR b) (markR b)

def Gate (b : Ann K) (i : Fin 4) (x : K) :=
  Multiples (circuit b) (x - mark b i)

variable {b : Ann K} {i j : Fin 4} {w : ℝ}

theorem tau_pos : 0 < 2*K.pi := mul_pos zero_lt_two K.pi_pos

theorem circuit_pos (hb : b.Regular w) : 0 < circuit b := mul_pos hb.a.pos tau_pos

theorem of_turn (b : Ann K) (ht : Turn x) : Multiples (circuit b) (b.a * x) :=
  ⟨_, ht, by rw [circuit, mul_left_comm _ b.a, div_mul_cancel₀ _ tau_pos.ne']⟩

theorem to_turn (hx : Multiples (circuit b) x) : ∃ t, Turn t ∧ b.a*t = x := by
  obtain ⟨n,hn,rfl⟩ := hx
  exact ⟨n * (2*K.pi), by rwa [Turn, mul_div_cancel_right₀ _ tau_pos.ne'], mul_left_comm ..⟩

theorem gate_iff : Gate b i x ↔ ∃ t, Turn t ∧ x = b.a * (b.center i + t) := by
  constructor
  · intro h
    obtain ⟨t,ht,e⟩ := to_turn h
    exact ⟨t,ht,by rw [mul_add,e,mark,add_sub_cancel]⟩
  · rintro ⟨t,ht,rfl⟩
    rw [Gate,mark,mul_add,add_sub_cancel_left]
    exact of_turn b ht

theorem post_iff : Post b x ↔ ∃ i, Gate b i x :=
  exists_congr fun _ => gate_iff.symm

theorem Gate.post (h : Gate b i x) : Post b x := post_iff.mpr ⟨_,h⟩

theorem Gate.neg (h : Gate b i x) : Gate b i.rev (-x) := by
  rw [Gate, mark, Dial.center_rev,
    show -x - b.a * _ = -(x - mark b i) - circuit b by unfold mark circuit; ring]
  exact (Multiples.neg h).sub .self

theorem Gate.add (h : Gate b i x) (g : Multiples (circuit b) y) :
    Gate b i (x + y) := by
  rw [Gate, add_sub_right_comm]
  exact Multiples.add h g

theorem post_neg (h : Post b x) : Post b (-x) := by
  obtain ⟨_,hx⟩ := post_iff.mp h
  exact hx.neg.post

theorem post_add (h : Post b x) (g : Multiples (circuit b) y) : Post b (x+y) := by
  obtain ⟨_,hx⟩ := post_iff.mp h
  exact (hx.add g).post

theorem pi_gt : 2 < K.pi := by
  have : 3 ≤ K.pi := (Reads.ofNat 3).le Reads.pi_const (.of_forall Real.pi_gt_three.le)
  exact lt_of_lt_of_le (by norm_num) this

private theorem center_range (hb : b.Regular w) (i : Fin 4) :
    10 * b.door < b.center i ∧ b.center i < 2*K.pi - 10*b.door := by
  fin_cases i
  · exact ⟨hb.offR.1, show b.offR < _ by karith [hb.offR,pi_gt]⟩
  · change _ < K.pi - _ ∧ K.pi - _ < _; constructor <;> karith [hb.offL,pi_gt]
  · change _ < K.pi + _ ∧ K.pi + _ < _; constructor <;> karith [hb.offL,pi_gt]
  · change _ < _ - b.offR ∧ _ - b.offR < _; constructor <;> karith [hb.offR,pi_gt]

private theorem center_gap (hb : b.Regular w) (h : i < j) :
    10 * b.door < b.center j - b.center i := by
  fin_cases i <;> fin_cases j
  all_goals try exact ((by decide : ¬ _ < _) h).elim
  · change _ < K.pi - b.offL - b.offR; karith [hb.offR,hb.offL,pi_gt]
  · change _ < K.pi + b.offL - b.offR; karith [hb.offR,hb.offL,pi_gt]
  · change _ < 2*K.pi - b.offR - b.offR; karith [hb.offR,pi_gt]
  · change _ < K.pi + b.offL - (K.pi - b.offL); karith [hb.offL,hb.door.pos]
  · change _ < 2*K.pi - b.offR - (K.pi - b.offL); karith [hb.offR,hb.offL,pi_gt]
  · change _ < 2*K.pi - b.offR - (K.pi + b.offL); karith [hb.offR,hb.offL,pi_gt]

theorem scale_pos (hb : b.Regular w) : 0 < b.a*b.door := mul_pos hb.a.pos hb.door.pos

theorem mark_range (hb : b.Regular w) (i : Fin 4) :
    10 * (b.a*b.door) < mark b i ∧ mark b i < circuit b - 10*(b.a*b.door) := by
  rw [mark,circuit,mul_left_comm 10,← mul_sub]
  simpa only [mul_lt_mul_iff_right₀ hb.a.pos] using center_range hb i

theorem gate_sep (hb : b.Regular w) (hx : Gate b i x) (hy : Gate b j y)
    (h : |x-y| ≤ 10*(b.a*b.door)) : i = j ∧ x = y := by
  have g := abs_le.mp h
  have e : x - mark b i = y - mark b j := by
    by_contra n
    apply (Multiples.sep (circuit_pos hb) hx hy n).not_gt
    apply abs_lt.mpr
    constructor <;> karith [g, mark_range hb i,mark_range hb j,scale_pos hb]
  unfold mark at e
  rcases lt_trichotomy i j with a|rfl|a
  · exfalso
    karith [mul_lt_mul_of_pos_left (center_gap hb a) hb.a.pos,g,e]
  · exact ⟨rfl,sub_left_inj.mp e⟩
  · exfalso
    karith [mul_lt_mul_of_pos_left (center_gap hb a) hb.a.pos,g,e]

theorem post_sep (hb : b.Regular w) (hx : Post b x) (hy : Post b y)
    (h : |x-y| ≤ 10*(b.a*b.door)) : x = y := by
  obtain ⟨_,hx⟩ := post_iff.mp hx
  obtain ⟨_,hy⟩ := post_iff.mp hy
  exact (gate_sep hb hx hy h).2

private theorem least_spec (f : Fin 4 → K) :
    (∃ i, least4 f = f i) ∧ ∀ i, least4 f ≤ f i := by
  have reduce {a b : K} (ha : ∃ i, a = f i) (hb : ∃ i, b = f i) :
      ∃ i, min a b = f i := by
    rcases le_total a b with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  unfold least4
  refine ⟨reduce (reduce ⟨_,rfl⟩ ⟨_,rfl⟩) (reduce ⟨_,rfl⟩ ⟨_,rfl⟩), fun i => ?_⟩
  fin_cases i
  · exact min_le_of_left_le (min_le_left ..)
  · exact min_le_of_left_le (min_le_right ..)
  · exact min_le_of_right_le (min_le_left ..)
  · exact min_le_of_right_le (min_le_right ..)

private theorem post_min (hb : b.Regular w) :
    Gap (Post b) (apGap b) ∧
    ∀ x, apGap b x = least4 (fun i => tri (circuit b) (x - mark b i)) := by
  let F x i := tri (circuit b) (x - mark b i)
  let δ x := least4 (F x)
  have h : Gap (Post b) δ := by
    have h := tri_gap (circuit_pos hb)
    constructor
    · intro x
      obtain ⟨i,e⟩ := (least_spec (F x)).1
      obtain ⟨y,hy,g⟩ := h.nearest (x - mark b i)
      refine ⟨mark b i + y, Gate.post (i := i) (by rwa [Gate, add_sub_cancel_left]), ?_⟩
      rw [← sub_sub]
      exact e.trans g
    · intro x y hy
      obtain ⟨i,hy⟩ := post_iff.mp hy
      have d := h.le (x - mark b i) hy
      rw [sub_sub_sub_cancel_right] at d
      exact ((least_spec (F x)).2 i).trans d
  have e (x) : apGap b x = δ x := by
    have g : (∃ y, Post b y ∧ apGap b x = |x-y|) ∧ ∀ y, Post b y → apGap b x ≤ |x-y| := by
      unfold apGap
      exact Classical.epsilon_spec (p := fun r =>
        (∃ y, Post b y ∧ r = |x-y|) ∧ ∀ y, Post b y → r ≤ |x-y|)
        ⟨_,h.nearest x, fun _ hy => h.le x hy⟩
    obtain ⟨_,hy,ey⟩ := g.1
    obtain ⟨_,hz,ez⟩ := h.nearest x
    exact ((g.2 _ hz).trans_eq ez.symm).antisymm ((h.le x hy).trans_eq ey.symm)
  exact ⟨(funext e).symm ▸ h, e⟩

theorem circuit_reads {u : Hy (Ann ℝ)} (h : b.Link u) : Reads (circuit b) (circuitR u) :=
  h.a.mul ((Reads.ofNat _).mul .pi_const)

theorem mark_reads {u : Hy (Ann ℝ)} (h : b.Link u) (i) :
    Reads (mark b i) (markR u i) := by
  fin_cases i
  · exact h.a.mul h.offR
  · exact h.a.mul (Reads.pi_const.sub h.offL)
  · exact h.a.mul (Reads.pi_const.add h.offL)
  · exact h.a.mul (((Reads.ofNat _).mul .pi_const).sub h.offR)

theorem post_models (hb : b.Regular w) {p : Hy ℝ} {z : Hy (Fin 4 → ℝ)}
    (hp : Reads (circuit b) p) (hz : ∀ i, Reads (mark b i) (z i)) :
    Models (apGap b) (postGapR p z) := by
  intro x u _ hx
  rw [(post_min hb).2]
  have g (i) := tri_reads (circuit_pos hb) hp (hx.sub (hz i))
  exact ((g 0).min (g 1)).min ((g 2).min (g 3))

theorem aperture_models (hb : b.Regular w) {u : Hy (Ann ℝ)} (h : b.Link u) :
    Models (apGap b) (apertureR u) :=
  post_models hb (circuit_reads h) (mark_reads h)

theorem posts (hb : b.Regular w) : Posts b where
  sep := post_sep hb
  nearest := (post_min hb).1.nearest
  le := (post_min hb).1.le
  near := by
    intro x y hy h
    obtain ⟨z,hz,e⟩ := (post_min hb).1.nearest x
    have d := abs_sub_le z x y
    rw [abs_sub_comm z x] at d
    rwa [← post_sep hb hz hy (by karith [d,h,e,(post_min hb).1.le x hy, scale_pos hb])]
  lip := (post_min hb).1.lip
  turn y t ht := by
    apply (post_min hb).1.add
    have g := of_turn b ht
    exact fun z => ⟨fun h => add_neg_cancel_right z _ ▸ post_add h g.neg,
      fun h => post_add h g⟩
  rev := (post_min hb).1.neg (fun _ => post_neg)
  ap d k x := by
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨i,t,ht,h⟩ r hr
      exact ((post_min hb).1.le x ⟨i,t,ht,rfl⟩).trans (h r hr)
    · intro h
      obtain ⟨_,⟨i,t,ht,rfl⟩,e⟩ := (post_min hb).1.nearest x
      exact ⟨i,t,ht,e ▸ h⟩
  lifts :=
    ⟨postGapR (rep (circuit b)) (fun i => rep (mark b i)),
      post_models hb (Reads.rep _) (fun _ => Reads.rep _)⟩

omit [Zoom] in
theorem makePostTheory : PostTheory where
  posts := posts
  reader := ⟨apertureR, fun hb h => aperture_models hb h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.Weft.makePostTheory

end

/-! ## Finite combs

Here is the compass data, or layout parameters. We use groups of
`M` ribbons. Thus starting at an origin use intervals
`[0, count * step)`, with `step = M*v`, and the last tooth at
`count * step - v`.
-/

structure Loom (R : Type) where
  v : R
  radius : R
  count : R
  closed : Bool

namespace Loom

section
variable {R : Type} [Field R]

def step (l : Loom R) (M : ℕ) : R := M * l.v

def width (l : Loom R) (M : ℕ) : R := l.count * l.step M

end

def distMain (b : Ann K) (v r y : K) : K :=
  let d := apGap b y - r
  max d (tri v d)

def comb (l : Loom K) (b : Ann K) : Comb where
  v := l.v
  radius := l.radius
  gap := if l.closed then tri l.v else distMain b l.v l.radius

def gapR (l : Loom ℝ) (b : Ann ℝ) (shell : Bool) (y : ℝ) : ℝ :=
  let d := apertureR b y - l.radius
  if shell then
    if l.closed then 0 else max 0 d
  else
    if l.closed then triR l.v y else max d (triR l.v d)

def gap (l : Loom K) (b : Ann K) (shell : Bool) : K → K :=
  if shell then (l.comb b).hull b else (l.comb b).gap

structure Link (l : Loom K) (d : Hy (Loom ℝ)) : Prop where
  v : Reads l.v d.v
  radius : Reads l.radius d.radius
  count : Reads l.count d.count
  closed : Ev (d.closed = l.closed)

structure Good (l : Loom K) (p : Pattern) (k : K) (M : ℕ) : Prop where
  valid : p.Valid
  size : 0 < M
  pos : 0 < l.v
  small : l.v ≤ p.ℓ
  radius : High p.room (l.radius - p.d.edge p.b k)
  bound : l.radius ∈ Set.Icc (0.49 * (p.b.a * p.b.door)) (0.51 * (p.b.a * p.b.door))
  count : IntK l.count
  nonneg : 0 ≤ l.count
  closed : l.closed = true ↔ p.b.orient = 1
  divides : Multiples (l.step M) (circuit p.b)
  spacing : 1000 * p.ℓ ≤ l.step M
  ring : l.closed = true → l.width M = circuit p.b
  main : l.closed = false → l.width M - l.v = 2 * l.radius

/-! ### Gaps on a segment -/

structure On (v r x : K) : Prop where
  range : |x| ≤ r
  discrete : Multiples v (x+r)

namespace On
variable {v r x y : K}

theorem left (hr : 0 ≤ r) : On v r (-r) where
  range := by rw [abs_neg, abs_of_nonneg hr]
  discrete := by rw [neg_add_cancel]; exact .zero

theorem right (hd : Multiples v (2*r)) (hr : 0 ≤ r) : On v r r where
  range := by rw [abs_of_nonneg hr]
  discrete := two_mul r ▸ hd

theorem sep (hv : 0 < v) (hx : On v r x) (hy : On v r y) (h : |x-y| < v) : x = y := by
  apply add_right_cancel (b := r)
  by_contra g
  have := hx.discrete.sep hv hy.discrete g
  rw [add_sub_add_right_eq_sub] at this
  exact h.not_ge this

theorem prev (hv : 0 < v) (hx : On v r x) (h : x ≠ -r) : On v r (x-v) := by
  have a := abs_le.mp hx.range
  have g : 0 < x+r := by karith [a.1.lt_of_ne (Ne.symm h)]
  have s := hx.discrete.sep hv .zero g.ne'
  rw [sub_zero, abs_of_pos g] at s
  exact ⟨abs_le.mpr ⟨by karith [s], by karith [a,hv]⟩, by
    rw [sub_add_eq_add_sub]
    exact hx.discrete.sub .self⟩

theorem succ (hv : 0 < v) (hd : Multiples v (2*r)) (hx : On v r x)
    (h : x ≠ r) : On v r (x+v) := by
  have a := abs_le.mp hx.range
  have g : x+r < 2*r := by karith [a.2.lt_of_ne h]
  have s := hd.sep hv hx.discrete g.ne'
  rw [abs_of_pos (sub_pos.mpr g)] at s
  exact ⟨abs_le.mpr ⟨by karith [a,hv], by karith [s]⟩, by
    rw [add_right_comm]
    exact hx.discrete.add .self⟩

def dist (v r x : K) : K := max (|x|-r) (tri v (|x|-r))

theorem phase (hv : 0 < v) (hd : Multiples v (2*r)) (x) :
    tri v (|x|-r) = tri v (x+r) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, ← tri_add hv hd (x-r), show (x-r)+2*r = x+r by ring]
  · rw [abs_of_nonpos h, show -x - r = -(x+r) by ring, tri_neg hv]

theorem outer (hv : 0 < v) (h : r ≤ |x|) : dist v r x = |x|-r := by
  apply max_eq_left
  have := (tri_gap hv).le (|x|-r) .zero
  rwa [sub_zero,abs_of_nonneg (sub_nonneg.mpr h)] at this

theorem zero_iff (hv : 0 < v) (hd : Multiples v (2*r)) :
    dist v r x = 0 ↔ On v r x := by
  rw [dist,phase hv hd]
  have g := tri_gap hv
  constructor
  · intro h
    obtain ⟨a,b⟩ := max_le_iff.mp h.le
    exact ⟨sub_nonpos.mp a,g.zero_iff.mp (b.antisymm (g.nonneg _))⟩
  · intro hx
    rw [g.zero_iff.mpr hx.discrete, max_eq_right (sub_nonpos.mpr hx.range)]

theorem nearest (hv : 0 < v) (hd : Multiples v (2*r)) (hr : 0 ≤ r) (x) :
    ∃ y, On v r y ∧ dist v r x = |x-y| := by
  rcases le_total r |x| with h|h
  · rw [outer hv h]
    rcases le_total 0 x with g|g
    · rw [abs_of_nonneg g] at h ⊢
      exact ⟨_, right hd hr, (abs_of_nonneg (sub_nonneg.mpr h)).symm⟩
    · rw [abs_of_nonpos g] at h ⊢
      exact ⟨_, left hr, by rw [abs_of_nonpos (by karith [h])]; ring⟩
  · have g := tri_gap hv
    have u := sub_nonpos.mpr h
    rw [dist, phase hv hd, max_eq_right (u.trans (g.nonneg _))]
    obtain ⟨y,hy,e⟩ := g.nearest (x+r)
    refine ⟨y-r, ⟨?_, by rwa [sub_add_cancel]⟩, by rwa [sub_sub_eq_add_sub]⟩
    have b := g.le (|x|-r) .zero
    rw [sub_zero, abs_of_nonpos u, phase hv hd, e] at b
    exact abs_le.mpr (by constructor <;> karith [abs_le.mp b,le_abs_self x,neg_le_abs x])

end On

variable {p : Pattern} {k : K} {M : ℕ} {l : Loom K} {x y z : K}

namespace Good
variable (h : l.Good p k M)
include h

theorem posts : Posts p.b := Weft.posts h.valid.regular

omit h [Zoom] in
private theorem false_iff {b : Bool} : b = false ↔ b ≠ true := by cases b <;> decide

theorem main_iff : l.closed = false ↔ p.b.orient = -1 :=
  false_iff.trans ((not_congr h.closed).trans
    ⟨h.valid.regular.orient.resolve_left, fun g f => (by norm_num : (-1:K) ≠ 1)
      (g.symm.trans f)⟩)

theorem lower : 0 < l.radius :=
  lt_of_lt_of_le (mul_pos (by norm_num) (scale_pos h.valid.regular)) h.bound.1

omit h in
theorem stride (_h : l.Good p k M) : Multiples l.v (l.step M) := .mk (.natCast M)

theorem double (d : l.closed = false) : Multiples l.v (2*l.radius) := by
  rw [← h.main d]
  exact (h.stride.of (.mk h.count)).sub .self

omit h in
theorem ring_gap (_h : l.Good p k M) (d : l.closed = true) : (l.comb p.b).gap = tri l.v :=
  ite_eq_left d

omit h in
theorem main_gap (_h : l.Good p k M) (d : l.closed = false) :
    (l.comb p.b).gap = distMain p.b l.v l.radius :=
  ite_eq_right (false_iff.mp d)

theorem ring_tooth (d : l.closed = true) :
    (l.comb p.b).Tooth x ↔ Multiples l.v x := by
  rw [Comb.Tooth,h.ring_gap d]
  exact (tri_gap h.pos).zero_iff

theorem of_post (d : l.closed = false) (g : apGap p.b x = |x-z|) :
    (l.comb p.b).gap x = On.dist l.v l.radius (x-z) := by
  rw [h.main_gap d, distMain, g, On.dist]

theorem tooth (d : l.closed = false) (hz : Post p.b z) (g : On l.v l.radius (x-z)) :
    (l.comb p.b).Tooth x := by
  rw [Comb.Tooth,h.of_post d (h.posts.near hz (g.range.trans
    (by karith [h.bound.2,h.lower])))]
  exact (On.zero_iff h.pos (h.double d)).mpr g

theorem main_tooth (d : l.closed = false) (g : (l.comb p.b).Tooth x) :
    ∃ z, Post p.b z ∧ On l.v l.radius (x-z) := by
  obtain ⟨z,hz,e⟩ := h.posts.nearest x
  rw [Comb.Tooth,h.of_post d e] at g
  exact ⟨z,hz,(On.zero_iff h.pos (h.double d)).mp g⟩

theorem nearest (x) : ∃ y, (l.comb p.b).Tooth y ∧ (l.comb p.b).gap x = |x-y| := by
  cases d : l.closed
  · obtain ⟨z,hz,e⟩ := h.posts.nearest x
    obtain ⟨y,hy,f⟩ := On.nearest h.pos (h.double d) h.lower.le (x-z)
    exact ⟨z+y, h.tooth d hz (by rwa [add_sub_cancel_left]), by
      rwa [h.of_post d e, ← sub_sub]⟩
  · obtain ⟨y,hy,f⟩ := (tri_gap h.pos).nearest x
    exact ⟨y,(h.ring_tooth d).mpr hy, by rwa [h.ring_gap d]⟩

theorem range (r : ℝ) (hr : 0 < r) :
    |l.radius - p.d.edge p.b k| < K.real r * p.d.Δ := by
  have g := (ExactPrice.real hr.ne').low.mul h.valid.Δ.low
  rw [zero_add] at g
  exact (h.radius.abs_lt g).trans_eq (abs_of_pos
    (mul_pos (by simpa using K.real_strictMono hr) h.valid.Δ_pos))

end Good

/-! ### Comparing sizes -/

theorem low_of_pos {w : ℝ} (h : Pos w x) : Low w x := by
  simpa only [neg_neg, inv_inv] using h.inv.inv (inv_ne_zero h.pos.ne')

theorem tiny (hp : p.Valid) (hx : Price p.room x) : |x| < p.b.a * p.b.door := by
  have g := (low_of_pos hp.regular.a).mul (low_of_pos hp.regular.door)
  exact ((hx.high (by karith [hp.buffer_ge,hp.room_ge,hp.cost_pos])).abs_lt g).trans_eq
    (abs_of_pos (scale_pos hp.regular))

theorem room_fee (hp : p.Valid) : p.room < p.fee := by
  karith [hp.room_pos,hp.pitch_ge,hp.fee_ge]

theorem tiny_length (hp : p.Valid) : 1000 * p.ℓ < p.b.a * p.b.door := by
  apply (le_abs_self _).trans_lt
  apply tiny hp
  exact ((Price.ofNat 1000).mul hp.length.price).mono (by karith [room_fee hp])

namespace Good
variable (h : l.Good p k M)
include h

theorem close {y' z' : K} (gy : |y-z| ≤ l.radius) (gy' : |y'-z'| ≤ l.radius)
    (g : |y-y'| ≤ 1000 * p.ℓ) : |z-z'| ≤ 10 * (p.b.a * p.b.door) := by
  apply abs_le.mpr
  constructor <;> karith [abs_le.mp gy, abs_le.mp gy', abs_le.mp g,
    h.bound.2,h.lower,tiny_length h.valid]

theorem sep (gx : (l.comb p.b).Tooth x) (gy : (l.comb p.b).Tooth y)
    (g : |x-y| < l.v) : x = y := by
  cases d : l.closed
  · obtain ⟨_,px,ox⟩ := h.main_tooth d gx
    obtain ⟨_,py,oy⟩ := h.main_tooth d gy
    obtain rfl := h.posts.sep px py (h.close ox.range oy.range
      (by karith [g,h.small,h.pos]))
    exact sub_left_inj.mp (ox.sep h.pos oy (by rwa [sub_sub_sub_cancel_right]))
  · rw [h.ring_tooth d] at gx gy
    by_contra e
    exact g.not_ge (gx.sep h.pos gy e)

theorem comb : (l.comb p.b).Good p k where
  posts := h.posts
  pos := h.pos
  small := h.small
  radius := h.radius
  bound := h.bound
  sep := h.sep
  nearest := h.nearest
  lip x y := by
    cases d : l.closed
    · rw [h.main_gap d, distMain, distMain]
      have g := h.posts.lip x y
      exact (abs_max_sub_max_le_max ..).trans (by
        rw [sub_sub_sub_cancel_right]
        refine max_le g (( (tri_gap h.pos).lip ..).trans ?_)
        rwa [sub_sub_sub_cancel_right])
    · rw [h.ring_gap d]; exact (tri_gap h.pos).lip x y
  turn x t ht := by
    cases d : l.closed
    · rw [h.main_gap d, distMain, distMain, h.posts.turn x ht]
    · rw [h.ring_gap d,tri_add h.pos ((h.stride.of h.divides).of (of_turn _ ht))]
  rev x := by
    cases d : l.closed
    · rw [h.main_gap d, distMain, distMain, h.posts.rev]
    · rw [h.ring_gap d,tri_neg h.pos]
  inside := by
    intro x g
    cases d : l.closed
    · rw [h.main_gap d, distMain]
      rw [Comb.hull, ite_eq_right (h.closed.not.mp (false_iff.mp d))] at g
      exact max_le ((max_le_iff.mp g.le).2.trans (half_pos h.pos).le) (tri_half h.pos _)
    · rw [h.ring_gap d]; exact tri_half h.pos _
  outside := by
    intro x g
    unfold Comb.hull at g ⊢
    split
    · rename_i d; exact (g (ite_eq_left d)).elim
    · rename_i d
      rw [ite_eq_right d] at g
      obtain ⟨z,_,e⟩ := h.posts.nearest x
      have g' : 0 ≤ apGap p.b x - l.radius :=
        le_of_not_gt fun e => g (max_eq_left e.le)
      rw [h.of_post (false_iff.mpr (h.closed.not.mpr d)) e]
      change _ = max 0 (apGap p.b x - l.radius)
      rw [max_eq_right g', e]
      exact On.outer h.pos (sub_nonneg.mp (e ▸ g'))
  west := by
    rintro x ⟨d,z,hz,rfl⟩
    apply h.tooth (h.main_iff.mpr d) hz
    change On _ _ (z - l.radius - z)
    rw [sub_right_comm,sub_self,zero_sub]
    exact On.left h.lower.le
  east := by
    rintro x ⟨d,z,hz,rfl⟩
    have d := h.main_iff.mpr d
    apply h.tooth d hz
    rw [add_sub_cancel_left]
    exact On.right (h.double d) h.lower.le
  left := by
    intro x gx e
    cases d : l.closed
    · obtain ⟨z,pz,ox⟩ := h.main_tooth d gx
      apply h.tooth d pz
      rw [sub_right_comm]
      apply ox.prev h.pos
      intro g
      exact e ⟨h.main_iff.mp d,z,pz,show x = z - l.radius by karith [g]⟩
    · rw [h.ring_tooth d] at gx ⊢
      exact gx.sub .self
  right := by
    intro x gx e
    cases d : l.closed
    · obtain ⟨z,pz,ox⟩ := h.main_tooth d gx
      apply h.tooth d pz
      rw [add_sub_right_comm]
      apply ox.succ h.pos (h.double d)
      intro g
      exact e ⟨h.main_iff.mp d,z,pz,show x = z + l.radius by karith [g]⟩
    · rw [h.ring_tooth d] at gx ⊢
      exact gx.add .self
  ap := by
    intro x gx
    rw [h.posts.ap]
    cases d : l.closed
    · obtain ⟨z,pz,ox⟩ := h.main_tooth d gx
      right
      intro r hr
      exact (h.posts.le x pz).trans (ox.range.trans (by karith [abs_lt.mp (h.range r hr)]))
    · exact .inl (h.closed.mp d)
  inner := by
    intro x gx
    rw [h.posts.ap] at gx
    rw [Comb.hull]
    split
    · rfl
    · rename_i d
      apply max_eq_left
      change apGap p.b x - l.radius ≤ 0
      have g := (gx.resolve_left d) (1/2) (by norm_num)
      have a := h.range (1/2) (by norm_num)
      rw [Dial.edge,map_div₀,map_one,map_ofNat] at g a
      karith [g,abs_lt.mp a]
  lifts := by
    cases d : l.closed
    · rw [h.main_gap d]
      obtain ⟨f,hf⟩ := h.posts.lifts
      refine ⟨(fun x => let z := f x - rep l.radius; max z (triR (rep l.v) z)), ?_⟩
      intro x hx y g
      have b := (hf hx g).sub (Reads.rep l.radius)
      exact b.max (tri_reads h.pos (Reads.rep _) b)
    · rw [h.ring_gap d]; exact tri_lifts h.pos

theorem gaps {a : Hy (Ann ℝ)} {r : Hy (Loom ℝ)}
    (ha : p.b.Link a) (hr : l.Link r) (shell : Bool) :
    Models (l.gap p.b shell) (r.gapR a shell) := by
  intro x hx y g
  have u := (aperture_models h.valid.regular ha hx g).sub hr.radius
  cases shell <;> cases d : l.closed
  case false.false =>
    change Reads ((l.comb p.b).gap x) _
    rw [h.main_gap d]
    refine (u.max (tri_reads h.pos hr.v u)).congr (hr.closed.mono ?_)
    intro i e
    dsimp only [gapR]
    rw [e,d]
    rfl
  case false.true =>
    change Reads ((l.comb p.b).gap x) _
    rw [h.ring_gap d]
    refine (tri_reads h.pos hr.v g).congr (hr.closed.mono ?_)
    intro i e
    dsimp only [gapR]
    rw [e,d]
    rfl
  all_goals
    change Reads ((l.comb p.b).hull p.b x) _
    simp only [Comb.hull, ← h.closed,d]
  · refine (Reads.zero.max u).congr (hr.closed.mono ?_)
    intro i e
    dsimp only [gapR]
    rw [e,d]
    rfl
  · refine Reads.zero.congr (hr.closed.mono ?_)
    intro i e
    dsimp only [gapR]
    rw [e,d]
    rfl

end Good

/-! ### Choosing the loom -/

structure Target (M : ℕ) (β : ℝ) : Prop where
  size : 0 < M
  pos : 0 < β
  small : β ≤ 1/2
  enough : 1000 ≤ M * β

namespace Target
variable {β : ℝ}

def inRange (β : ℝ) (p : Pattern) (v : K) : Prop :=
  K.real β * p.ℓ ≤ v ∧ v ≤ 1.1 * (K.real β * p.ℓ)

def raw (M : ℕ) (β : ℝ) (b : Ann ℝ) (d : Dial ℝ) (ℓ k : ℝ) : Loom ℝ :=
  let c := circuitR b
  let e := d.edge b k
  let n : ℝ := ⌊c / (M * (β * ℓ))⌋
  let v := (c / n) / M
  let u := M * v
  let m : ℝ := ⌊2*e / u⌋
  let r := (m * u - v)/2
  let closed := decide (0 < b.orient)
  ⟨v, r, if closed then n else m, closed⟩

theorem circuit_ge (hp : p.Valid) : 10 * (p.b.a*p.b.door) < circuit p.b := by
  karith [mark_range hp.regular 0,scale_pos hp.regular]

variable (hp : p.Valid) (ht : Target M β)
include hp ht

private theorem target_range :
    let s := K.real β * p.ℓ
    0 < s ∧ s ≤ p.ℓ/2 ∧ 1000 * p.ℓ ≤ M * s ∧ Price p.fee s := by
  have u := K.real_strictMono.monotone ht.small
  have l := K.real_strictMono.monotone ht.enough
  rw [map_div₀,map_one,map_ofNat] at u
  rw [map_ofNat,map_mul,map_natCast] at l
  exact ⟨mul_pos (by simpa using K.real_strictMono ht.pos) hp.ℓ_pos,
    by karith [mul_le_mul_of_nonneg_right u hp.ℓ_pos.le],
    by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right l hp.ℓ_pos.le,
    by simpa only [zero_add] using (Price.real β).mul hp.length.price⟩

omit hp ht in
private theorem round_up {c s n M : K} (hp : 0 < M) (hs : 0 < s) (hc : 11*(M*s) ≤ c)
    (hn : n ≤ c / (M*s)) (hu : c / (M*s) ≤ n+1) :
    let v := (c / n) / M
    0 < n ∧ s ≤ v ∧ v ≤ 1.1*s ∧ n * (M*v) = c := by
  have p := mul_pos hp hs
  have l := ((le_div_iff₀ p).mpr hc).trans hu
  have q : 0 < n := by karith [l]
  refine ⟨q,(le_div_iff₀ hp).mpr ((le_div_iff₀ q).mpr ?_),
    (div_le_iff₀ hp).mpr ((div_le_iff₀ q).mpr ?_), ?_⟩
  · karith [(le_div_iff₀ p).mp hn]
  · karith [hc,(div_le_iff₀ p).mp hu]
  · rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ q.ne']

private theorem eleven : 11*(M * (K.real β * p.ℓ)) ≤ circuit p.b := by
  apply le_trans _ (circuit_ge hp).le
  have g := (Price.ofNat 11).mul ((Price.natCast M).mul (target_range hp ht).2.2.2)
  have t := tiny hp (g.mono (by karith [room_fee hp]))
  exact (abs_lt.mp t).2.le.trans (le_mul_of_one_le_left (scale_pos hp.regular).le (by norm_num))

private theorem spacing {v : K} (hv : inRange β p v) :
    0 < v ∧ v ≤ p.ℓ ∧ 1000 * p.ℓ ≤ M*v ∧ Price p.fee v := by
  obtain ⟨a,b,c,d⟩ := target_range hp ht
  have s := a.trans_le hv.1
  have t : v ≤ p.ℓ := by karith [hv.2,a,b]
  exact ⟨s,t,c.trans (by gcongr; exact hv.1),hp.length.price.of_abs_le
    ((abs_of_pos s).trans_le (t.trans (le_abs_self _)))⟩

omit ht in
private theorem outer {r : K} (hk : Price 0 k)
    (hr : High p.room (r - p.d.edge p.b k)) :
    |r - p.b.a * p.b.door / 2| ≤ 0.01 * (p.b.a*p.b.door) := by
  have g := hr.price.sub ((hk.mul hp.Δ.price).mono (zero_add _).ge)
  rw [Dial.edge,sub_sub,sub_add_cancel] at g
  have t := tiny hp (((Price.ofNat 100).mul g).mono (zero_add _).ge)
  rw [abs_mul,abs_of_pos (by norm_num : (0:K)<100)] at t
  karith [t]

private theorem good_loom (hk : Price 0 k)
    {n v m : K} (hn : IntK n) (n_pos : 0 < n) (hv : inRange β p v)
    (hc : n * (M * v) = circuit p.b)
    (hm : IntK m) (ml : m ≤ 2 * p.d.edge p.b k / (M * v))
    (mu : 2 * p.d.edge p.b k / (M * v) ≤ m+1)
    {closed : Bool} (d : closed = true ↔ p.b.orient = 1) :
    let r := (m * (M * v) - v) / 2
    Good ⟨v,r,if closed then n else m, closed⟩ p k M := by
  intro r
  obtain ⟨a,b,c,f⟩ := spacing hp ht hv
  have g : v ≤ M * v := by karith [a,b,c]
  have e := a.trans_le g
  have w : High p.room (M * v) := ((Price.natCast M).mul f).high
    (by karith [room_fee hp])
  have t : High p.room (r - p.d.edge p.b k) := by
    apply w.of_abs_le
    rw [abs_of_pos e]
    dsimp only [r]
    apply abs_le.mpr
    constructor <;> karith [a,g,(le_div_iff₀ e).mp ml,(div_le_iff₀ e).mp mu]
  have t' := abs_le.mp (outer hp hk t)
  have z : 0 < r := by karith [t',scale_pos hp.regular]
  have mnn : 0 ≤ m := nonneg_of_mul_nonneg_left
    (by dsimp only [r] at z; karith [a,z]) e
  refine {
    valid := hp
    size := ht.size
    pos := a
    small := b
    radius := t
    bound := show r ∈ _ from ⟨by karith [t'], by karith [t']⟩
    count := ?_
    nonneg := ?_
    closed := d
    divides := ⟨_,hn,hc.symm⟩
    spacing := c
    ring := ?_
    main := ?_ }
  · cases closed; exact hm; exact hn
  · cases closed; exact mnn; exact n_pos.le
  · rintro (h : closed = true)
    subst closed; exact hc
  · rintro (h : closed = false)
    subst closed
    exact (mul_div_cancel₀ _ zero_lt_two.ne').symm

omit ht in
private theorem closes {a : Hy (Ann ℝ)} (ha : p.b.Link a) :
    ∃ d : Bool, (d = true ↔ p.b.orient = 1) ∧ Ev (decide (0 < a.orient) = d) := by
  rcases hp.regular.orient with g|g
  · exact ⟨true,iff_of_true rfl g,(ha.orient.ev_pos (g.symm ▸ one_pos)).mono decide_eq_true⟩
  · have n : p.b.orient < 0 := by rw [g]; norm_num
    exact ⟨false,iff_of_false (by decide) (n.trans one_pos).ne,
      (ha.orient.ev_lt Reads.zero n).mono fun e => decide_eq_false e.not_gt⟩

theorem loom (hk : Price 0 k)
    {a : Hy (Ann ℝ)} {d : Hy (Dial ℝ)} {u t : Hy ℝ}
    (ha : p.b.Link a) (hd : Reads p.d d) (hu : Reads p.ℓ u) (hr : Reads k t) :
    ∃ l, Good l p k M ∧ inRange β p l.v ∧ l.Link (raw M β a d u t) := by
  obtain ⟨b,hb,eb⟩ := closes hp ha
  have Mpos : (0:K) < M := Nat.cast_pos.mpr ht.size
  have sp := (target_range hp ht).1
  have C := circuit_reads ha
  have E : Reads (p.d.edge p.b k) (d.edge a t) :=
    ((ha.a.mul ha.door).div (.ofNat _) zero_lt_two.ne').sub
      (hr.mul (Dial.Renders.Δ hd))
  obtain ⟨n,N,hn,nl,nu⟩ := floor_reads (C.div
    ((Reads.natCast M).mul ((Reads.real β).mul hu)) (mul_pos Mpos sp).ne')
  let v := circuit p.b / n / M
  obtain ⟨np,vl,vu,vc⟩ := round_up Mpos sp (eleven hp ht) nl nu
  have V := (C.div N np.ne').div (.natCast M) Mpos.ne'
  have U := (Reads.natCast M).mul V
  obtain ⟨m,R,hm,ml,mu⟩ := floor_reads (((Reads.ofNat 2).mul E).div U
    (mul_pos Mpos (sp.trans_le vl)).ne')
  refine ⟨_,good_loom hp ht hk hn np (v := v) ⟨vl,vu⟩ vc hm ml mu hb,⟨vl,vu⟩,
    V, ((R.mul U).sub V).div (.ofNat _) zero_lt_two.ne', ?_, eb⟩
  cases b
  · refine R.congr (eb.mono ?_)
    intro i e
    dsimp only [raw]
    rw [e]
    rfl
  · refine N.congr (eb.mono ?_)
    intro i e
    dsimp only [raw]
    rw [e]
    rfl

end Target

/-! ### Stripes -/

section
variable {R : Type} [Field R]

def offset (l : Loom R) (j : Fin M) : R := (j.val : R) * l.v

def base (l : Loom R) (f : Fin 4 → R) (i : Fin 4) : R :=
  if l.closed then 0 else f i - l.radius

def stripe (l : Loom R) (f : Fin 4 → R) (flag : Bool) (i : Fin 4) (j : Fin M) :
    Ribbon R where
  first := l.base f i + l.offset j
  step := l.step M
  count := if l.closed ∧ i ≠ 0 then 0 else l.count
  west := flag && !l.closed && j.val == 0
  east := flag && !l.closed && j.val + 1 == M

end

abbrev ribbon (l : Loom K) (b : Ann K) (flag : Bool) (i : Fin 4) (j : Fin M) :=
  l.stripe (mark b) flag i j

abbrev ribbonR (l : Loom ℝ) (b : Ann ℝ) (flag : Bool) (i : Fin 4) (j : Fin M) :=
  l.stripe (markR b) flag i j

private theorem read_if {u v : Hy ℝ} {P : Prop} [Decidable P]
    {q : Hy Bool} (h : Ev (q = true ↔ P))
    (a : Reads x u) (b : Reads y v) : Reads (if P then x else y) (fun [UIdx] => if q then (u:ℝ) else v) := by
  split
  · rename_i g; exact a.congr (h.mono fun t => (ite_eq_left (t.mpr g)).symm)
  · rename_i g; exact b.congr (h.mono fun t => (ite_eq_right (t.not.mpr g)).symm)

theorem stripe_reads {a : Hy (Ann ℝ)} {r : Hy (Loom ℝ)} {b : Ann K}
    (ha : b.Link a) (hr : l.Link r) (flag : Bool) (i : Fin 4) (j : Fin M) :
    (l.ribbon b flag i j).Renders (r.ribbonR a flag i j) where
  first := (read_if (P:=l.closed = true) (q:=r.closed)
    (hr.closed.mono (by intro _ e; rw [e]))
    Reads.zero ((mark_reads ha i).sub hr.radius)).add ((Reads.natCast _).mul hr.v)
  step := (Reads.natCast _).mul hr.v
  count := by
    change Reads (if l.closed ∧ i ≠ 0 then 0 else l.count)
      (if r.closed ∧ i ≠ 0 then 0 else r.count)
    split
    · rename_i g
      refine Reads.zero.congr (hr.closed.mono fun e => (ite_eq_left ?_).symm)
      rwa [e]
    · rename_i g
      refine hr.count.congr (hr.closed.mono fun e => (ite_eq_right ?_).symm)
      rwa [e]
  west := hr.closed.mono (by intro _ e; dsimp only [ribbon,ribbonR,stripe]; rw [e])
  east := hr.closed.mono (by intro _ e; dsimp only [ribbon,ribbonR,stripe]; rw [e])

theorem live {flag} {i} {j : Fin M} {b : Ann K}
    (hx : (l.ribbon b flag i j).Center x) : ¬ (l.closed ∧ i ≠ 0) := by
  obtain ⟨s,_,u,t,_⟩ := hx
  intro g
  have e : (l.ribbon b flag i j).count = 0 := ite_eq_left g
  exact u.not_gt (t.trans_eq e)

/-- Being in one particular aperture. In the ring case
there's just the one zone (index 0). -/
def Zone (l : Loom K) (b : Ann K) (i : Fin 4) (x : K) :=
  if l.closed then i = 0 else ∃ z, Gate b i z ∧ |x-z| ≤ l.radius

theorem Zone.neg {b : Ann K} {i} (hx : l.Zone b i x) (d : l.closed = false) :
    l.Zone b i.rev (-x) := by
  rw [Zone,ite_eq_right (Good.false_iff.mp d)] at hx ⊢
  obtain ⟨z,hz,g⟩ := hx
  exact ⟨-z,hz.neg,by rwa [neg_sub_neg,abs_sub_comm]⟩

namespace Good
variable (h : l.Good p k M) {i i' : Fin 4} {j j' : Fin M} {f : Bool}
include h

theorem zone_sep (hx : l.Zone p.b i x) (hy : l.Zone p.b i' y)
    (g : |x-y| ≤ 1000*p.ℓ) : i = i' := by
  unfold Zone at hx hy
  cases d : l.closed <;> rw [d] at hx hy
  · obtain ⟨z,hz,e⟩ := hx
    obtain ⟨z',hz',e'⟩ := hy
    exact (gate_sep h.valid.regular hz hz' (h.close e e' g)).1
  · exact Eq.trans hx (Eq.symm hy)

theorem zone_same (hx : l.Zone p.b i x) (hy : l.Zone p.b i' x) : i = i' :=
  h.zone_sep hx hy (by rw [sub_self,abs_zero]; karith [h.valid.ℓ_pos])

theorem step_pos : 0 < l.step M := mul_pos (Nat.cast_pos.mpr h.size) h.pos

theorem offset_range (j : Fin M) :
    0 ≤ l.offset j ∧ l.offset j + l.v ≤ l.step M := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h.pos.le, ?_⟩
  rw [offset, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) h.pos.le

theorem width_le : l.width M ≤ circuit p.b := by
  cases d : l.closed
  · karith [h.main d,h.bound.2,h.lower,h.small,
      tiny_length h.valid,Target.circuit_ge h.valid]
  · exact (h.ring d).le

/-- Displayed centers, relative to their base. The last
property distinguishes the residue, even after a period shift. -/
structure From (l : Loom K) (j : Fin M) (x : K) : Prop where
  lower : l.offset j ≤ x
  upper : x ≤ l.width M - l.step M + l.offset j
  spacing : Multiples l.v x
  residue : Multiples (l.step M) (x - l.offset j)

theorem from_range (g : From l j x) :
    0 ≤ x ∧ x ≤ l.width M - l.v :=
  ⟨(h.offset_range j).1.trans g.lower, by karith [g.upper,h.offset_range j]⟩

theorem from_center (hx : (l.ribbon p.b f i j).Center x) :
    From l j (x - l.base (mark p.b) i) := by
  have c : (l.ribbon p.b f i j).count = l.count := ite_eq_right (live hx)
  obtain ⟨n,a,b,e,g⟩ := hx
  rw [c] at e
  change x = l.base (mark p.b) i + l.offset j + n*l.step M at g
  rw [g,add_assoc,add_sub_cancel_left]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg b h.step_pos.le)
  · unfold width
    karith [mul_le_mul_of_nonneg_right (a.add_one_le h.count e) h.step_pos.le]
  · exact (Multiples.mk (.natCast _)).add (h.stride.of (.mk a))
  · rw [add_sub_cancel_left]
    exact .mk a

theorem on_center (d : l.closed = false) (hx : (l.ribbon p.b f i j).Center x) :
    On l.v l.radius (x - mark p.b i) := by
  have g := h.from_center hx
  rw [base, ite_eq_right (false_iff.mp d), sub_sub_eq_add_sub,add_sub_right_comm] at g
  exact ⟨abs_le.mpr (by constructor <;> karith [h.from_range g,h.main d]), g.spacing⟩

omit h in
theorem gate (b : Ann K) (i) : Gate b i (mark b i) := by
  rw [Gate,sub_self]; exact .zero

theorem center_tooth (hx : (l.ribbon p.b f i j).Center x) : (l.comb p.b).Tooth x := by
  cases d : l.closed
  · exact h.tooth d (gate ..).post (h.on_center d hx)
  · have g := (h.from_center hx).spacing
    rw [base,ite_eq_left d,sub_zero] at g
    exact (h.ring_tooth d).mpr g

theorem tooth_of_show (g : (l.ribbon p.b f i j).Shows p.b false x) :
    (l.comb p.b).Tooth x := by
  obtain ⟨y,t,hy,ht,rfl⟩ := g
  rw [Comb.Tooth,h.comb.turn _ ht]
  exact h.center_tooth hy

theorem ribbon_good (f i) (j : Fin M) :
    (l.ribbon p.b f i j).Good p := by
  let r := l.ribbon p.b f i j
  have c : IntK r.count ∧ 0 ≤ r.count ∧ r.count ≤ l.count := by
    dsimp only [r,ribbon,stripe]
    split
    · exact ⟨.zero,le_rfl,h.nonneg⟩
    · exact ⟨h.count,h.nonneg,le_rfl⟩
  refine ⟨h.spacing, ?_, c.1, c.2.1,
    (mul_le_mul_of_nonneg_right c.2.2 h.step_pos.le).trans h.width_le, ?_⟩
  · obtain ⟨s,g,e⟩ := h.divides
    change IntK (circuit p.b / l.step M)
    rwa [e,mul_div_cancel_right₀ _ h.step_pos.ne']
  intro y hy
  cases d : l.closed
  · right
    refine ⟨i,0,by rw [Turn,zero_div]; exact .zero,?_⟩
    have a := h.valid.regular.a.pos
    rw [add_zero, ← mul_lt_mul_iff_right₀ a, ← abs_of_pos a, ← abs_mul,
      abs_of_pos a,mul_sub,mul_div_cancel₀ _ a.ne']
    exact (h.on_center d hy).range.trans_lt (by karith [h.bound.2,h.lower])
  · exact .inl (h.closed.mp d)

theorem zone (g : (l.ribbon p.b f i j).Shows p.b false x) : l.Zone p.b i x := by
  obtain ⟨y,t,hy,ht,rfl⟩ := g
  cases d : l.closed
  · rw [Zone,ite_eq_right (false_iff.mp d)]
    exact ⟨_, (gate ..).add (of_turn p.b ht), by
      rw [add_sub_add_right_eq_sub]; exact (h.on_center d hy).range⟩
  · rw [Zone,ite_eq_left d]
    exact not_ne_iff.mp (fun u => live hy ⟨d,u⟩)

theorem residue (g : (l.ribbon p.b f i j).Shows p.b false x) :
    Multiples (l.step M) (x - l.base (mark p.b) i - l.offset j) := by
  obtain ⟨y,t,hy,ht,rfl⟩ := g
  rw [add_sub_right_comm,add_sub_right_comm _ (p.b.a*t)]
  exact (h.from_center hy).residue.add (h.divides.of (of_turn p.b ht))

theorem unique (g : (l.ribbon p.b f i j).Shows p.b false x)
    (g' : (l.ribbon p.b f i' j').Shows p.b false x) : i = i' ∧ j = j' := by
  obtain rfl := h.zone_same (h.zone g) (h.zone g')
  have e : x - l.base (mark p.b) i - l.offset j =
      x - l.base (mark p.b) i - l.offset j' := by
    by_contra n
    apply ((h.residue g).sep h.step_pos (h.residue g') n).not_gt
    apply abs_lt.mpr
    constructor <;> karith [h.offset_range j,h.offset_range j',h.pos]
  have e : l.offset j = l.offset j' := sub_right_inj.mp e
  exact ⟨rfl,Fin.ext (Nat.cast_inj.mp (mul_right_cancel₀ h.pos.ne' e))⟩

omit h in
private theorem divide (p x : K) (hp : 0 < p) :
    ∃ n y, IntK n ∧ 0 ≤ y ∧ y < p ∧ x = y + n*p := by
  obtain ⟨n,g,a,b⟩ := IntK.exists_floor (x/p)
  exact ⟨n,x-n*p,g,sub_nonneg.mpr ((le_div_iff₀ hp).mp a),
    by karith [(div_lt_iff₀ hp).mp b],(sub_add_cancel ..).symm⟩

omit h in
private theorem small_int (hx : IntK x) (l : 0 ≤ x) (u : x < M) :
    ∃ i : Fin M, x = i.val := by
  induction M with
  | zero => rw [Nat.cast_zero] at u; exact (u.not_ge l).elim
  | succ M ih =>
    rcases lt_trichotomy x M with a|e|a
    · obtain ⟨i,g⟩ := ih a
      exact ⟨i.castSucc,g⟩
    · exact ⟨Fin.last M,e⟩
    · rw [Nat.cast_succ] at u
      exact (u.not_ge ((IntK.natCast M).add_one_le hx a)).elim

theorem into_center (f : Bool) (d : ¬ (l.closed ∧ i ≠ 0))
    (hx : Multiples l.v x) (b : 0 ≤ x) (c : x < l.width M) :
    ∃ j : Fin M, (l.ribbon p.b f i j).Center (l.base (mark p.b) i + x) := by
  obtain ⟨n,y,hn,a,g,e⟩ := divide _ x h.step_pos
  have b' : 0 ≤ n := by
    by_contra! t
    karith [mul_le_mul_of_nonneg_right (hn.add_one_le .zero t) h.step_pos.le,b,e,g]
  have c' : n < l.count :=
    (mul_lt_mul_iff_left₀ h.step_pos).mp ((show n*l.step M ≤ x by karith [a,e]).trans_lt c)
  have hy : Multiples l.v y :=
    (show y = x - n*l.step M by karith [e]) ▸ hx.sub (h.stride.of (.mk hn))
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨j,rfl⟩ := small_int hv (nonneg_of_mul_nonneg_left a h.pos)
    ((mul_lt_mul_iff_left₀ h.pos).mp g)
  exact ⟨j,n,hn,b',lt_of_lt_of_eq c' (Eq.symm (ite_eq_right d)), by rw [e,← add_assoc]; rfl⟩

theorem full (f : Bool) (gx : (l.comb p.b).Tooth x) :
    ∃ (i : Fin 4) (j : Fin M), (l.ribbon p.b f i j).Shows p.b false x := by
  cases d : l.closed
  · obtain ⟨z,hz,g⟩ := h.main_tooth d gx
    obtain ⟨i,hi⟩ := post_iff.mp hz
    obtain ⟨j,c⟩ := h.into_center f (i := i) (fun hd => false_iff.mp d hd.1) g.discrete
      (by karith [abs_le.mp g.range]) (by karith [abs_le.mp g.range,h.main d,h.pos])
    obtain ⟨t,ht,e⟩ := to_turn hi
    refine ⟨i,j,_,t,c,ht,?_⟩
    rw [e,base,ite_eq_right (false_iff.mp d),mirror,ite_eq_right (by decide)]
    ring
  · obtain ⟨n,y,hn,a,g,e⟩ := divide _ x (circuit_pos h.valid.regular)
    have hy : Multiples l.v y := by
      rw [show y = x - n*circuit p.b by karith [e]]
      exact ((h.ring_tooth d).mp gx).sub ((h.stride.of h.divides).of (.mk hn))
    obtain ⟨j,c⟩ := h.into_center f (i := 0) (fun hd => hd.2 rfl) hy a (by rwa [h.ring d])
    obtain ⟨t,ht,u⟩ := to_turn (.mk (p := circuit p.b) hn)
    exact ⟨0,j,_,t,c,ht,by rw [base,ite_eq_left d,zero_add,u]; exact e⟩

private theorem same_post (d : l.closed = false)
    (hx : (l.ribbon p.b f i j).Center x)
    (hz : Post p.b z) (g : |x-z| ≤ l.radius) : z = mark p.b i :=
  h.posts.sep hz (gate ..).post (h.close g (h.on_center d hx).range
    (by rw [sub_self,abs_zero]; karith [h.valid.ℓ_pos]))

private theorem west (hx : (l.ribbon p.b true i j).Center x) :
    (l.comb p.b).West p.b x ↔
    ((l.ribbon p.b true i j).west ∧ x = (l.ribbon p.b true i j).first) := by
  have b : (l.ribbon p.b true i j).west ↔ l.closed = false ∧ j.val = 0 := by
    simp [ribbon,stripe]
  rw [b]
  change _ ↔ (_ ∧ x = l.base (mark p.b) i + l.offset j)
  constructor
  · rintro ⟨d,z,hz,(e : x = z - l.radius)⟩
    have d := h.main_iff.mpr d
    obtain rfl := h.same_post d hx hz (abs_le.mpr (by constructor <;> karith [e,h.lower]))
    have a := (h.from_center hx).lower
    rw [base,ite_eq_right (false_iff.mp d),← e] at a ⊢
    rw [sub_self] at a
    have t := a.antisymm (h.offset_range j).1
    exact ⟨⟨d, Nat.cast_eq_zero.mp ((mul_eq_zero.mp t).resolve_right h.pos.ne')⟩,
      by rw [t,add_zero]⟩
  · rintro ⟨⟨d,t⟩,e⟩
    rw [base,ite_eq_right (false_iff.mp d),offset,t,Nat.cast_zero,zero_mul,add_zero] at e
    exact ⟨h.main_iff.mp d,_,(gate ..).post,e⟩

private theorem last_eq (d : l.closed = false) (t : j.val + 1 = M) :
    (l.ribbon p.b f i j).last = mark p.b i + l.radius := by
  have c : (l.ribbon p.b f i j).count = l.count :=
    ite_eq_right (fun u => false_iff.mp d u.1)
  have b : l.offset j + l.v = l.step M := by
    rw [offset, ← add_one_mul, ← Nat.cast_succ, show j.val.succ = M from t]
    rfl
  rw [Ribbon.last,c]
  change l.base (mark p.b) i + l.offset j + (l.count-1)*l.step M = _
  rw [base,ite_eq_right (false_iff.mp d)]
  have g := h.main d
  unfold width at g
  karith [b,g]

private theorem east (hx : (l.ribbon p.b true i j).Center x) :
    (l.comb p.b).East p.b x ↔
    ((l.ribbon p.b true i j).east ∧ x = (l.ribbon p.b true i j).last) := by
  have b : (l.ribbon p.b true i j).east ↔ l.closed = false ∧ j.val + 1 = M := by
    simp [ribbon,stripe]
  rw [b]
  constructor
  · rintro ⟨d,z,hz,(e : x = z + l.radius)⟩
    have d := h.main_iff.mpr d
    obtain rfl := h.same_post d hx hz (abs_le.mpr (by constructor <;> karith [e,h.lower]))
    have a := (h.from_center hx).upper
    rw [base,ite_eq_right (false_iff.mp d)] at a
    have t : j.val + 1 = M := by
      have g : l.offset j + l.v = l.step M := by karith [a,e,h.main d,(h.offset_range j).2]
      rw [offset, ← add_one_mul, ← Nat.cast_succ] at g
      exact Nat.cast_inj.mp (mul_right_cancel₀ h.pos.ne' g)
    exact ⟨⟨d,t⟩,by rw [h.last_eq d t]; exact e⟩
  · rintro ⟨⟨d,t⟩,e⟩
    rw [h.last_eq d t] at e
    exact ⟨h.main_iff.mp d,_,(gate ..).post,e⟩

theorem side (hx : (l.ribbon p.b f i j).Center x) :
    (l.ribbon p.b f i j).side x = if f then (l.comb p.b).side p.b x else 0 := by
  cases f
  · simp [Ribbon.side,ribbon,stripe]
  · rw [ite_eq_left rfl, Ribbon.side, Comb.side]
    simp only [h.west hx,h.east hx]

end Good
end Loom
end Weft

end
end

/-! ## Scanning in a ribbon -/

noncomputable section

open Ultra ZoomCalc T.Glide

/-! We only ask for a positive response if there's a strict margin in
the search radius. More than one candidate could work if the radius
is set too large; we also record spacing, to control which sector is
found if the radius is small. -/

namespace Ribbon

def test (d : Ribbon ℝ) (e : Bool) (u v z : ℝ) (j m : ℤ) : Prop :=
  0 ≤ (j : ℝ) ∧ (j : ℝ) + 1/2 ≤ d.count ∧ (e = false → m = 0) ∧
  |z - (d.first + j * d.step + m * u)| ≤ v

theorem test_of_found {d e u v z j m} (h : scan d e u v z = some (j,m)) :
    test d e u v z j m := by
  unfold scan at h
  split at h
  · rename_i g
    have hg := g.choose_spec
    rw [Option.some.inj h] at hg
    exact hg
  · contradiction

theorem found_of_test {d e u v z j m} (h : test d e u v z j m) :
    scan d e u v z ≠ none := by
  unfold scan
  rw [dite_eq_left ⟨(j,m),h⟩]
  exact nofun

variable [Zoom] {d : Hy (Ribbon ℝ)} {e : Bool} {u v z : Hy ℝ} {j m : Hy ℤ}
variable {r : Ribbon K} {p dist y : K}

theorem test_fee (hr : r.Renders d) (hp : Reads p u) (hpos : 0 < p)
    (hv : Reads dist v) (hy : Reads y z)
    (h : Ev (test d e u v z j m)) :
    ∃ i n : K, Reads i (↑j) ∧ Reads n (↑m) := by
  have hj : Moderate (↑j) := by
    refine hr.count.moderate.of_bound (.of_abs_le ?_)
    filter_upwards [h] with k g
    exact le_trans (by rw [abs_of_nonneg g.1]
                       exact (le_add_of_nonneg_right (by norm_num)).trans g.2.1)
      (le_abs_self d.count)
  obtain ⟨i,hi⟩ := hj.exists_value
  have hl : Moderate (z - (d.first + j * d.step + m * u)) :=
    hv.moderate.of_bound (.of_abs_le (h.mono fun g => g.2.2.2.trans (le_abs_self _)))
  obtain ⟨b,hb⟩ := hl.exists_value
  have ht := ((hy.sub (hr.first.add (hi.mul hr.step))).sub hb).div hp hpos.ne'
  refine ⟨i,_,hi,ht.congr ?_⟩
  filter_upwards [hp.ev_pos hpos] with k g
  exact (div_eq_iff g.ne').mpr (by ring)

theorem zero_z : Reads (0:K) (fun [UIdx] => ((0:ℤ) : ℝ)) := by
  simpa using (Reads.intCast (A := K) 0)

theorem half : Reads (1/2 : K) (fun [UIdx] => (1/2 : ℝ)) :=
  Reads.one.div (.ofNat _) (by norm_num)

theorem touch_of_test (hr : r.Renders d) (hp : Reads p u) (hpos : 0 < p)
    (hv : Reads dist v) (hy : Reads y z)
    (h : Ev (test d e u v z j m)) :
    ∃ i n : K, Reads i (↑j) ∧ Reads n (↑m) ∧ r.Touch e i n ∧ |y - r.loc p i n| ≤ dist := by
  obtain ⟨i,n,hi,hn⟩ := test_fee hr hp hpos hv hy h
  have hl := (hr.first.add (hi.mul hr.step)).add (hn.mul hp)
  have hc := (hi.add half).le hr.count (h.mono fun g => g.2.1)
  refine ⟨i,n,hi,hn,⟨⟨_,hi⟩,⟨_,hn⟩,hi.nonneg (h.mono fun g => g.1),
    lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) hc, ?_⟩,
    (hy.sub hl).abs.le hv (h.mono fun g => g.2.2.2)⟩
  exact fun he => (hn.eq_int_iff zero_z).mpr (h.mono fun g => g.2.2.1 he)

theorem radius_of_miss (hr : r.Renders d) (hc : IntK r.count) (hp : Reads p u)
    (hv : Reads dist v) (hy : Reads y z)
    (h : Ev (scan d e u v z = none)) (i n : K) (hi : r.Touch e i n) :
    dist ≤ |y - r.loc p i n| := by
  by_contra! hbad
  obtain ⟨j,hj⟩ := hi.index
  obtain ⟨m,hm⟩ := hi.turn
  have hlt : i + 1/2 < r.count :=
    lt_of_lt_of_le (by norm_num) (hi.index.add_one_le hc hi.lt)
  have hz : Ev (e = false → m = 0) := by
    by_cases he : e = false
    · exact ((hm.eq_int_iff zero_z).mp (hi.zero he)).mono (fun g _ => g)
    · exact .of_forall fun g => (he g).elim
  have hl := (hr.first.add (hj.mul hr.step)).add (hm.mul hp)
  have ht : Ev (test d e u v z j m) := by
    filter_upwards [(zero_z.le_int_iff hj).mp hi.nonneg, (hj.add half).ev_lt hr.count hlt,
      hz, (hy.sub hl).abs.ev_lt hv hbad] with k h₁ h₂ h₃ h₄
    exact ⟨by exact_mod_cast h₁,h₂.le,h₃,h₄.le⟩
  exact (ev_not.mp (ht.mono found_of_test)) h

variable {i k s t : K} {q : Pattern}

theorem step_pos (hp : q.Valid) (hr : r.Good q) : 0 < r.step :=
  lt_of_lt_of_le (mul_pos (by norm_num) hp.ℓ_pos) hr.spacing

theorem circuit_pos (hp : q.Valid) : 0 < circuit q.b :=
  mul_pos hp.regular.a.pos (mul_pos (by norm_num) K.pi_pos)

theorem turn_lt (hp : q.Valid) (hr : r.Good q)
    (hi : r.Touch true i s) (hk : r.Touch true k t) (hs : s < t) :
    r.loc (circuit q.b) i s + r.step ≤ r.loc (circuit q.b) k t := by
  have hn := mul_le_mul_of_nonneg_right
    (hi.turn.add_one_le hk.turn hs) (circuit_pos hp).le
  have hu := mul_le_mul_of_nonneg_right
    (hi.index.add_one_le hr.count_int hi.lt) (step_pos hp hr).le
  have hl := mul_nonneg hk.nonneg (step_pos hp hr).le
  have hc : r.count * r.step ≤ circuit q.b := hr.count_le
  unfold loc
  linarith only [hn,hu,hl,hc]

theorem sep (hp : q.Valid) (hr : r.Good q)
    (hi : r.Touch true i s) (hk : r.Touch true k t)
    (h : |r.loc (circuit q.b) i s - r.loc (circuit q.b) k t| < r.step) :
    i = k ∧ s = t := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have e : s = t := by
    rcases lt_trichotomy s t with g | g | g
    · linarith only [turn_lt hp hr hi hk g,hl]
    · exact g
    · linarith only [turn_lt hp hr hk hi g,hu]
  refine ⟨?_,e⟩
  subst s
  unfold loc at hl hu
  rcases lt_trichotomy i k with g | g | g
  · have hh := mul_le_mul_of_nonneg_right (hi.index.add_one_le hk.index g) (step_pos hp hr).le
    linarith only [hh,hl]
  · exact g
  · have hh := mul_le_mul_of_nonneg_right (hk.index.add_one_le hi.index g) (step_pos hp hr).le
    linarith only [hh,hu]

theorem separate (hp : q.Valid) (hr : r.Good q)
    {y y' : K} (hy : r.Center y) (hy' : r.Center y') (ht : Turn t)
    (h : |y + q.b.a * t - y'| < r.step) : y = y' ∧ t = 0 := by
  obtain ⟨i,hi,li,ui,rfl⟩ := hy
  obtain ⟨k,hk,lk,uk,rfl⟩ := hy'
  have hn : 2*K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  have e : t / (2*K.pi) * circuit q.b = q.b.a * t := by
    rw [circuit,mul_left_comm,div_mul_cancel₀ _ hn]
  have hl : r.Touch true i (t / (2*K.pi)) := ⟨hi,ht,li,ui,nofun⟩
  have hu : r.Touch true k 0 := ⟨hk,.zero,lk,uk,nofun⟩
  obtain ⟨rfl,g⟩ := sep hp hr hl hu (by rwa [loc,e,loc,zero_mul,add_zero])
  exact ⟨rfl,(div_eq_zero_iff.mp g).resolve_right hn⟩

end Ribbon

public section

theorem makeScanner : Scanner where
  scan := by
    intro _ r d hr hc e p u hp hpos dist v hv y z hy
    by_cases h : Ev (d.scan e u v z = none)
    · exact .inr ⟨h,Ribbon.radius_of_miss hr hc hp hv hy h⟩
    left
    let w : Hy (ℤ × ℤ) := (d.scan e u v z).getD (0,0)
    have he : Ev (d.scan e u v z = some (w.1,w.2)) := by
      filter_upwards [ev_not.mpr h] with k g
      change d.scan e u v z = some ((d.scan e u v z).getD _)
      cases eh : d.scan e u v z with
      | none => exact (g eh).elim
      | some => rfl
    obtain ⟨i,n,hi,hn,ht,hl⟩ := Ribbon.touch_of_test hr hp hpos hv hy
      (he.mono Ribbon.test_of_found)
    exact ⟨i,n,_,_,hi,hn,ht,hl,he⟩
  sep hp hr _ _ _ _ hi hj := Ribbon.sep hp hr hi hj
  separate hp hr _ _ _ hy hy' ht := Ribbon.separate hp hr hy hy' ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeScanner

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
