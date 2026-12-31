module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsDrape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsRiptide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Sector proximity

Angular proximity estimates and constructible cutoffs around ribbon sectors.
Also through poses and roof-preserving movement. Used in both
D footprints and G palettes, ADS `dann`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Shore

section

open ZoomCalc

open T.Glide Set

variable [Zoom]

/-! ## Angular proximity -/

/-- Standard generous allowance for factors. -/
theorem allowance {p : ℝ} {d x : K} (h : Price p d) (le : |x| ≤ 10000*d) :
    Price p x :=
  (((Price.ofNat 10000).mul h).of_abs_le (le.trans (le_abs_self _))).mono (zero_add _).ge

theorem scale10 {p : ℝ} {x : K} (h : Price p x) : Price p (10*x) :=
  ((Price.ofNat 10).mul h).mono (zero_add _).ge

theorem turn_zero : Turn 0 := by rw [Turn, zero_div]; exact IntK.zero

theorem turn_neg {x : K} (h : Turn x) : Turn (-x) := by rw [Turn, neg_div]; exact h.neg

theorem turn_add {x y : K} (h : Turn x) (g : Turn y) : Turn (x+y) := by
  rw [Turn, add_div]
  exact h.add g

theorem turn_sub {x y : K} (h : Turn x) (g : Turn y) : Turn (x-y) := by
  rw [Turn, sub_div]
  exact h.sub g

namespace Pattern.Valid

variable {p : Pattern} (h : p.Valid) {x y j : K}
include h

theorem allowanceℓ (le : |x| ≤ 10000 * p.ℓ) : Price p.fee x :=
  allowance h.length.price le

theorem allowanceD (le : |x| ≤ 10000 * p.diam) : Price (2*p.fee) x :=
  allowance h.diam.price le

theorem buffer_room : p.buffer < p.room := by
  linarith only [h.buffer_pos,h.room_ge]

theorem room_fee : p.room < p.fee := by
  linarith only [h.room_pos,h.pitch_ge,h.fee_ge]

theorem ap_nudge (k : p.d.Ap p.b j x) (u : Price p.fee (y-x)) :
    p.d.Ap p.b j y :=
  k.perturb h.Δ_pos.le h.Δ.low (u.high h.room_fee)

variable [Locate]

theorem bends : BendOK p.b p.cost := Locate.bend_ok h.regular

theorem bend_range (k : p.d.Ap p.b j y) (hj : 1 ≤ j) :
    bend p.b y ∈ Icc 0.499 0.501 :=
  h.bends.range (k.pocket_of_one_le h.regular h.Δ_pos.le hj)

omit [Locate] in
theorem bend_cost : 1e5 * p.cost < p.room :=
  (show 1e5 * p.cost < p.buffer by linarith only [h.buffer_ge,h.cost_pos]).trans h.buffer_room

theorem bend_high [ArcTheory] (u : Price p.room (y-x)) : High 0 (bend p.b y - bend p.b x) :=
  let l : 1e5 * p.cost ≤ p.buffer := by linarith only [h.buffer_ge,h.cost_pos]
  (h.bends.rate.high_diff trivial (u.high h.buffer_room) l).mono
    (by linarith only [h.cost_pos,h.buffer_ge])

theorem bend_lap [ArcTheory] (u : Price p.fee (y-x)) :
    LapEq 1 (bend p.b y) (bend p.b x) :=
  .of_high (h.bend_high (u.mono h.room_fee.le)) ExactPrice.one.low

end Pattern.Valid

/-! ## Using a ribbon to prepare sector masks

Work signed: the target offset is `(y-center)/ℓ`. If outside
ten units of every ribbon center, the recipe at `11`.
Recipe must be constant for offsets of absolute value at least nine.
-/

theorem mirror_mirror (e : Bool) (x : K) : mirror e (mirror e x) = x := by
  cases e
  · rfl
  · exact neg_neg x

theorem mirror_distance (e : Bool) (x y : K) :
    |mirror e x - mirror e y| = |x-y| := by
  unfold mirror; split <;> kshore

theorem turn_mirror (e : Bool) {t} (h : Turn t) : Turn (mirror e t) := by
  unfold mirror; split; exact turn_neg h; exact h

namespace Ribbon

variable {p : Pattern} {r : Ribbon K} {e : Bool} {x y z : K}

theorem Shows.turn {b : Ann K} (hy : r.Shows b e y) {t} (ht : Turn t) :
    r.Shows b e (y + b.a * t) := by
  obtain ⟨u,s,h,g,rfl⟩ := hy
  exact ⟨u,_,h,turn_add g ht,by ring⟩

theorem Center.shows (h : r.Center y) (b : Ann K) (e : Bool) :
    r.Shows b e (mirror e y) :=
  ⟨_,_,h,turn_zero,by rw [mul_zero, add_zero]⟩

open Classical in
def offset (p : Pattern) (r : Ribbon K) (e : Bool) (x : K) : K :=
  if h : ∃ y, r.Shows p.b e y ∧ |x-y| ≤ 10 * p.ℓ then (x-h.choose)/p.ℓ else 11

theorem offset_or (p : Pattern) (r : Ribbon K) (e : Bool) (x : K) :
    (∃ y, r.Shows p.b e y ∧ |x-y| ≤ 10 * p.ℓ ∧ r.offset p e x = (x-y)/p.ℓ) ∨
    (r.offset p e x = 11 ∧ ∀ y, r.Shows p.b e y → 10 * p.ℓ < |x-y|) := by
  unfold offset
  split
  · rename_i h
    exact Or.inl ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · rename_i h
    exact Or.inr ⟨rfl, fun y k => lt_of_not_ge fun j => h ⟨_,k,j⟩⟩

theorem offset_limit (p : Pattern) (r : Ribbon K) (e : Bool) (x : K)
    (hp : 0 < p.ℓ) : |r.offset p e x| ≤ 11 := by
  rcases r.offset_or p e x with ⟨_,_,h,k⟩ | ⟨k,_⟩
  · kshore (units := [hp]) [h,k]
  · kshore [k]

namespace Good

variable [Scanner] (hp : p.Valid) (h : r.Good p)
include h hp

theorem separate (f : r.Shows p.b e y) (g : r.Shows p.b e z)
    (a : |y-z| < 1000 * p.ℓ) : y = z := by
  obtain ⟨u,s,hu,hs,rfl⟩ := f
  obtain ⟨v,t,hv,ht,rfl⟩ := g
  obtain ⟨rfl,w⟩ := Scanner.separate hp h hu hv (turn_mirror e (turn_sub hs ht))
    (by unfold mirror at *; split at a <;> rename_i j
        · rw [ite_eq_left j]; kshore [a,h.spacing]
        · rw [ite_eq_right j]; kshore [a,h.spacing])
  have e : s = t := by unfold mirror at w; split at w <;> kshore [w]
  rw [e]

theorem offset_eq (g : r.Shows p.b e y) (k : |x-y| ≤ 10 * p.ℓ) :
    r.offset p e x = (x-y)/p.ℓ := by
  rcases r.offset_or p e x with ⟨z,hz,a,w⟩ | ⟨_,l⟩
  · rwa [← h.separate hp hz g (by kshore [k,a,hp.ℓ_pos])]
  · exact ((l _ g).not_ge k).elim

theorem offset_turn (x : K) {t} (ht : Turn t) :
    r.offset p e (x + p.b.a * t) = r.offset p e x := by
  rcases r.offset_or p e x with ⟨z,hz,a,w⟩ | ⟨w,l⟩
  · rw [w,h.offset_eq hp (hz.turn ht) (by kshore [a]), add_sub_add_right_eq_sub]
  rcases r.offset_or p e (x+p.b.a*t) with ⟨z,hz,a,_⟩ | ⟨j,_⟩
  · kshore [l _ (hz.turn (turn_neg ht)),a]
  · exact j.trans w.symm

end Good

section
open Ultra

private theorem touch_iff (p : Pattern) :
    r.Shows p.b e y ↔
    ∃ i n, r.Touch true i n ∧ y = mirror e (r.loc (circuit p.b) i n) := by
  have a : 0 < 2 * K.pi := mul_pos (by norm_num) K.pi_pos
  constructor
  · rintro ⟨z,t,⟨i,hi,hj,hk,rfl⟩,ht,rfl⟩
    refine ⟨i, _, ⟨hi, turn_mirror e ht, hj,hk, fun _ => by contradiction⟩, ?_⟩
    unfold loc circuit mirror
    split <;> kshore (units := [K.pi_pos])
  · rintro ⟨i,n,h,rfl⟩
    have t : Turn (n*(2*K.pi)) := by
      rw [Turn,mul_div_cancel_right₀ _ a.ne']; exact h.turn
    exact ⟨_,_, ⟨i,h.index,h.nonneg,h.lt,rfl⟩, turn_mirror e t,
      by unfold loc circuit mirror; split <;> ring⟩

private def sign (e : Bool) (x : ℝ) : ℝ := if e then -x else x

private theorem read_s (e : Bool) {x : K} {y : Hy ℝ} (h : Reads x y) :
    Reads (mirror e x) (sign e y) := by
  cases e; exact h; exact h.neg

private def locator (e : Bool) (d : Ribbon ℝ) (u l z : ℝ) : ℝ :=
  match d.scan true u (10*l) (sign e z) with
  | none => 11
  | some (i,n) => (z - sign e (d.first + i*d.step + n*u))/l

theorem Good.lifts [Scanner] (hp : p.Valid) (h : r.Good p) (e : Bool)
    {f : K → K} (hf : Lifts f) (far : ∀ s, 9 ≤ |s| → f s = f 11) :
    Lifts (fun x => f (r.offset p e x)) := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨d,hd⟩ : ∃ d, r.Renders d := ⟨⟨rep r.first, rep r.step, rep r.count,
    rep r.west, rep r.east⟩, .mk (.rep _) (.rep _) (.rep _) (.rep _) (.rep _)⟩
  let C := circuit p.b
  have pos : 0 < C := mul_pos hp.regular.a.pos (mul_pos (by norm_num) K.pi_pos)
  have dist (x y) : |mirror e x - y| = |x - mirror e y| :=
    by simpa only [mirror_mirror] using mirror_distance e x (mirror e y)
  refine ⟨g ∘ locator e d (rep C) (rep p.ℓ), ?_⟩
  intro x _ z hz
  dsimp only [Function.comp_apply]
  rcases Scanner.scan hd h.count_int true (.rep _) pos
      (.mul (.ofNat 10) (.rep p.ℓ)) (read_s e hz) with
    ⟨i,n,ii,nn,hi,hn,hT,k,s⟩ | ⟨s,k⟩
  · have hw := (touch_iff p (e:=e)).mpr ⟨i,n,hT,rfl⟩
    rw [dist] at k
    rw [h.offset_eq hp hw k]
    apply hg trivial
    have num := read_s e ((hd.first.add (hi.mul hd.step)).add (hn.mul (.rep C)))
    exact ((hz.sub num).div (.rep p.ℓ) hp.ℓ_pos.ne').congr
      (s.mono fun g => by rw [locator,g])
  · have fx : f (r.offset p e x) = f 11 := by
      rcases r.offset_or p e x with ⟨y,hy,_,a⟩ | ⟨a,_⟩
      · obtain ⟨i,n,g,rfl⟩ := (touch_iff p).mp hy
        have j := k i n g
        rw [dist] at j
        change 10 * p.ℓ ≤ _ at j
        apply far
        kshore (units := [hp.ℓ_pos]) [a,j]
      rw [a]
    rw [fx]
    exact hg trivial ((Reads.ofNat 11).congr (s.mono fun g => by rw [locator, g]))

end

theorem posted (k : |r.offset p e x| < 11) :
    ∃ y, r.Shows p.b e y ∧ r.offset p e x = (x-y)/p.ℓ := by
  rcases r.offset_or p e x with ⟨_,h,_,g⟩ | ⟨h,_⟩
  · exact ⟨_,h,g⟩
  · exfalso; kshore [h,k]

theorem Good.uniform [Scanner] (hp : p.Valid) (h : r.Good p) (e : Bool)
    {f : K → K} (hf : UniformZ 0 f) (far : ∀ s, 9 ≤ |s| → f s = f 11) :
    UniformZ p.fee (fun x => f (r.offset p e x)) := by
  refine ⟨h.lifts hp e hf.lifts far, fun x => ?_⟩
  by_cases k : ∃ u ∈ disc p.fee x, |r.offset p e u| < 9
  swap
  · exact (Hol.const (f 11)).congr fun u hu =>
      (far _ (le_of_not_gt fun g => k ⟨u,hu,g⟩)).symm
  obtain ⟨u,hu,g⟩ := k
  obtain ⟨y,hy,d⟩ := posted (g.trans (by norm_num))
  refine ((hf.hol ((x-y)/p.ℓ)).comp (f := fun z => (z-y)/p.ℓ) ?_ ?_).congr ?_
  · simp only [div_eq_mul_inv]
    exact .mul (.sub .id (.const _)) (.const _)
  · intro z hz
    apply mem_disc.mpr
    dsimp only
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact ((mem_disc.mp hz).div hp.length.low).mono (sub_self _).ge
  · intro z hz
    have k : |z-y| ≤ 10*p.ℓ := by
      kshore (units := [hp.ℓ_pos])
        [d,g,LapEq.of_high (mem_disc.mp hu) hp.length.low,
          LapEq.of_high (mem_disc.mp hz) hp.length.low]
    exact congrArg f (h.offset_eq hp hy k).symm

end Ribbon

/-! ## Sector partitions -/

structure Shares {ι : Type} (p : Pattern) (s : Finset ι) (j : K)
    (ok : ι → K → Prop) (f : ι → K → K) : Prop where
  blind (i) : Blind p.fee (f i)
  turn (i y) {t} : Turn t → f i (y+p.b.a*t) = f i y
  support {i y} : f i y ≠ 0 → p.d.Ap p.b j y ∧ ok i y
  sum {y} : p.d.Ap p.b (j+1) y → ∑ i ∈ s, f i y = 1

namespace Shares

variable [VisorTheory] {ι : Type} {p : Pattern} (hp : p.Valid)
variable {s : Finset ι} {j : K}

include hp in
/-- Construct weights from masks of used sites, cutting off at the aperture edge. -/
theorem allocate (hj : 0 ≤ j)
    {ok : ι → K → Prop} {used : ι → Prop} {f : ι → K → K}
    (hs : ∀ i, used i → i ∈ s)
    (b : ∀ i, used i → Blind p.fee (f i))
    (turn : ∀ i, used i → ∀ y, ∀ {t}, Turn t → f i (y+p.b.a*t) = f i y)
    (cover : ∀ y, p.d.Ap p.b (j+1) y → ∃ i, used i ∧ f i y = 1)
    (legit : ∀ i, used i → ∀ y, p.d.Ap p.b j y → f i y ≠ 0 → ok i y) :
    ∃ w, Shares p s j ok w := by
  classical
  obtain ⟨m,v⟩ := VisorTheory.visor hp.regular hp.fee_pos hp.Δ_pos
    (hp.Δ.low.mono hp.room_fee.le) hj
  let g (i) := if used i then (fun y => f i y * m y) else fun _ => 0
  have gb (i) : Blind p.fee (g i) := by
    unfold g; split
    · rename_i h; exact (b i h).mul ⟨v.uniform,v.range⟩
    · exact .zero
  obtain ⟨w,d,le,e,u⟩ := Blind.allocate (s:=s) (fun i _ => gb i)
  refine ⟨fun i => if i ∈ s then w i else (fun _ => 0), ?_, ?_, ?_, ?_⟩
  · intro i; split
    · exact d _ ‹_›
    · exact .zero
  · intro i y t ht; split
    · apply e i ‹_›
      intro k _
      unfold g; split
      · dsimp only; rw [turn k ‹_› _ ht,v.turn _ ht]
      · rfl
    · rfl
  · intro i y ny
    split at ny
    swap; · exact (ny rfl).elim
    have pos := (lt_of_le_of_ne ((d i ‹_›).range y).1 (Ne.symm ny)).trans_le (le i ‹_› y)
    unfold g at pos
    split at pos
    · have a := v.support (right_ne_zero_of_mul pos.ne')
      exact ⟨a, legit i ‹_› y a (left_ne_zero_of_mul pos.ne')⟩
    · exact (lt_irrefl _ pos).elim
  · intro y hy
    obtain ⟨i,hi,k⟩ := cover y hy
    rw [Finset.sum_congr rfl (g:=fun i => w i y) (fun _ h => by rw [ite_eq_left h]), u,
      Finset.prod_eq_zero (hs i hi), sub_zero]
    unfold g
    rw [ite_eq_left hi,k,v.on hy, one_mul, sub_self]

end Shares

namespace Comb

variable {ι : Type} {p : Pattern} {g : Comb} {k : K}
  {used : ι → Prop} {e : ι → Bool} {r : ι → Ribbon K}
variable (hp : p.Valid) (hg : g.Good p k) (d : g.Displays p used e r)

def Aligned (p : Pattern) (used : ι → Prop) (e : ι → Bool) (r : ι → Ribbon K) : Prop :=
  ∀ ⦃i j y z⦄, used i → used j →
    (r i).Shows p.b (e i) y → (r j).Shows p.b (e j) z →
    |y-z| ≤ 10 * p.ℓ → e i = e j

include hp hg d

theorem find_target (align : Aligned p used e r)
    {y a} (hy : p.d.Ap p.b (k+1) y) (ha : |a| ≤ 1) :
    ∃ i, used i ∧ ∃ z, (r i).Shows p.b (e i) z ∧
      |(y-z) - mirror (e i) a * p.ℓ| ≤ g.v / 2 := by
  obtain ⟨w,hw,eq⟩ := hg.nearest y
  obtain ⟨i,hi,f⟩ := d.full hw
  have dy := hg.inside (hg.inner hy)
  let x := y - mirror (e i) a * p.ℓ
  have close : |x-y| ≤ p.ℓ := by
    unfold x mirror; split <;> kshore (units := [hp.ℓ_pos]) [ha]
  have hx := hp.ap_nudge hy (hp.allowanceℓ (x:=x-y) (by kshore [close]))
  obtain ⟨z,hz,ex⟩ := hg.nearest x
  have dz := hg.inside (hg.inner hx)
  obtain ⟨j,hj,t⟩ := d.full hz
  rw [eq] at dy
  rw [ex] at dz
  refine ⟨j,hj,z,t,?_⟩
  rw [align hj hi t f (by
    kshore [abs_le.mp close, abs_le.mp dy, abs_le.mp dz,hg.small])]
  unfold x at dz
  kshore [dz]

omit hp hg d in
/-- Signed target in sector offset units. -/
def Aims (p : Pattern) (used : ι → Prop) (e : ι → Bool) (r : ι → Ribbon K)
    (a b : K) (i : ι) (y : K) : Prop :=
  used i ∧ ∃ z, (r i).Shows p.b (e i) z ∧ |(y-z)/p.ℓ - mirror (e i) a| ≤ b

theorem slices [ElemTheory] [Scanner] [VisorTheory]
    {s : Finset ι} (hs : ∀ i, used i → i ∈ s)
    (align : Aligned p used e r) {j a b c : K} (hj : 0 ≤ j) (hjk : k ≤ j)
    (ha : |a| ≤ 1) (hb : g.v / 2 ≤ b * p.ℓ)
    (hc : c ≤ 1) (lt : b < c) (low : Low 0 (c-b)) :
    ∃ f, Shares p s j (Aims p used e r a c) f := by
  let m (i) := mirror (e i) a
  have size (i) : |m i| ≤ 1 := by unfold m mirror; split <;> kshore [ha]
  let f (i x) := Signals.slot b c (x-m i)
  have zero (i x) (h : 9 ≤ |x|) : f i x = 0 :=
    Signals.slot_zero lt (by kshore [size i,h,hc])
  have blind (i) : Blind 0 (f i) := (Blind.slot low).sub_const _
  refine Shares.allocate hp hj (f := fun i y => f i ((r i).offset p (e i) y)) hs
    (fun i hi => ⟨(d.ribbon hi).uniform hp _ (blind i).toUniformZ
      (fun _ h => (zero i _ h).trans (zero i 11 (by norm_num)).symm),
      fun _ => (blind i).range _⟩)
    (fun i hi _ _ ht => congrArg _ ((d.ribbon hi).offset_turn hp _ ht)) ?_ ?_
  · intro y hy
    obtain ⟨i,hi,z,hz,h⟩ := find_target hp hg d align
      (hy.mono hp.Δ_pos.le (by kshore [hjk])) ha
    refine ⟨i,hi,Signals.slot_one lt ?_⟩
    change |(y-z) - m i * _| ≤ _ at h
    rw [(d.ribbon hi).offset_eq hp hz]
    · kshore (units := [hp.ℓ_pos]) [h,hb]
    · kshore (units := [hp.ℓ_pos]) [h,hg.small,size i]
  · intro i hi y _ h
    have k := Signals.slot_support lt h
    obtain ⟨z,hz,eq⟩ := Ribbon.posted (r:=r i) (e:=e i) (x:=y) (p:=p)
      (by kshore [k,hc,size i])
    rw [eq] at k
    exact ⟨hi,z,hz,k.le⟩

end Comb

end

/-!
## Short-chord placement in physical coordinates

In a through sector we can target a specified pocket point, and on
the short window read the parabolic formula in these physical pocket
coordinates. This includes both reversal and the possible ambiguity
in the coordinate read at a point of the Cartesian chart.
-/

section

open ZoomCalc

open T.Glide DSL Set

variable [Zoom]

theorem pocket_turn {b : Ann K} {w : ℝ} (h : b.Regular w) {u : Vec K}
    (hu : u ∈ b.pocketBand) {t} (ht : Turn t) :
    b.pocketChart ![u 0,u 1,u 2,u 3 + b.a * t] = b.pocketChart u := by
  suffices ∀ v : Vec K, v 0 = u 0 → v 1 = u 1 → v 2 = u 2 →
      v 3 = u 3 + b.a*t → b.pocketChart v = b.pocketChart u from
    this _ rfl rfl rfl rfl
  intro v e f g k
  unfold Ann.pocketChart
  rw [Function.comp_apply,Function.comp_apply]
  apply (h.chart_eq _ hu).mpr
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change v 0 * _ * _ - u 0 * _ * _ = 0
      rw [e,sub_self]
    · change Turn (v 1 * _ / _ - u 1 * _ / _)
      rw [f,sub_self]; exact turn_zero
    · change b.atDepth (v 2) - b.atDepth (u 2) = 0
      rw [g,sub_self]
    · change Turn (v 3/b.a - u 3/b.a)
      rwa [k,add_div,mul_div_cancel_left₀ _ h.a.pos.ne',add_sub_cancel_left]
  · change b.Wide (b.atDepth (v 2))
    rw [g]
    exact hu

namespace Coil

variable (c : Coil) (a : Coord K)

/-- Physical pocket meridian and center of that placement,
not compensating for turns. -/
def mer : K := mirror c.rev (c.Y a)
def pole : K := mirror c.rev (c.spindle.center a.1)

theorem place_mer (u : Vec K) : c.place u 3 = mirror c.rev (u 3) := by
  unfold place mirror
  split <;> rfl

theorem pocket_mer : c.pocket a 3 = c.mer a := c.place_mer _

theorem place_place (u : Vec K) : c.place (c.place u) = u := by
  unfold place; split
  · funext i
    fin_cases i
    · exact neg_neg _
    · exact neg_neg _
    · rfl
    · exact neg_neg _
  · rfl

/-- Facade coordinates x (depth), y (meridian), z (center). -/
structure Face (x y z : K) : Prop where
  wavy : c.Wavy a
  depth : c.depth a = x
  turn : ∃ t, Turn t ∧ c.mer a + c.b.a*t = y ∧ c.pole a + c.b.a*t = z

variable {c a} {x y z : K}

theorem Wavy.face (ha : c.Wavy a) : c.Face a (c.depth a) (c.mer a) (c.pole a) :=
  ⟨ha,rfl,_,turn_zero,by rw [mul_zero,add_zero],by rw [mul_zero,add_zero]⟩

namespace Tuned

variable (h : c.Tuned)
include h

theorem sight (g : c.Wavy a) : Sight c.b (c.wing.chart.pos a) (c.mer a) := by
  rw [← pocket_mer, (h.place_at g).pos]
  exact Sight.of_pocket h.pattern.regular (h.band g)

theorem face (g : c.Wavy a) (s : Sight c.b (c.wing.chart.pos a) y) :
    ∃ z, c.Face a (c.depth a) y z := by
  obtain ⟨_,ht,eq⟩ := Viewfinder.sight_turn h.pattern.regular (h.sight g) s
  exact ⟨_,g,rfl,_,ht,eq,rfl⟩

/-- Target a pocket point from one of the displayed centers. -/
theorem hit (hz : c.Shows z) {q : Vec K} (hq : c.short z q) :
    ∃ a, c.Face a (q 2) (q 3) z ∧
      c.wing.chart.pos a = c.b.pocketChart q ∧
      ∃ t, Turn t ∧ c.pocket a = ![q 0,q 1,q 2,q 3 + c.b.a*t] := by
  obtain ⟨s,t,hs,ht,eq⟩ := hz
  let u := ![q 0,q 1,q 2,q 3 + c.b.a * -t]
  have g : c.short s (c.place u) := by
    constructor
    · rw [place_depth]; exact hq.1
    rw [place_mer]
    apply hq.2.of_abs_le
    change |mirror _ (q 3 + _) - _| ≤ _
    unfold mirror at *
    split <;> rename_i e
    · rw [ite_eq_left e] at eq; kshore [eq]
    · rw [ite_eq_right e] at eq; kshore [eq]
  let a := (c.chord s).back (c.place u)
  have wa := (h.safe hs).wavy g
  have w : c.pocket a = u := by
    rw [pocket,(h.place hs wa).play,(h.safe hs).pos_back (h.pattern.region g),place_place]
  refine ⟨a, ⟨⟨_,hs,wa⟩,?_,_,ht,?_,?_⟩, ?_, _,turn_neg ht,w⟩
  · rw [← pocket_depth,w]; rfl
  · rw [← pocket_mer,w]
    change q 3 + _ + _ = _
    kshore
  · rw [pole, (h.labels hs wa.1).center, eq]
  · rw [(h.place hs wa).pos, cart, w]
    exact pocket_turn h.pattern.regular (h.pattern.band_region (h.pattern.region hq)) (turn_neg ht)

end Tuned

namespace Face

variable (f : c.Face a x y z)
include f

theorem offset : (y-z)/c.ℓ = mirror c.rev (c.relY a) := by
  obtain ⟨_,_,rfl,rfl⟩ := f.turn
  rw [add_sub_add_right_eq_sub]
  unfold mer pole mirror relY; split <;> ring

theorem distance : |y-z| = |c.Y a - c.spindle.center a.1| := by
  obtain ⟨_,_,rfl,rfl⟩ := f.turn
  rw [add_sub_add_right_eq_sub]
  exact mirror_distance ..

theorem distance_lit (g : c.Glint a) : |y-z| ≤ 3*c.ℓ :=
  f.distance.trans_le g.angle

variable (h : c.Tuned)
include h

theorem shows : c.Shows z := by
  obtain ⟨_,ht,_,e⟩ := f.turn
  exact ⟨_,_,h.pure_center f.wavy.isPure,ht,e.symm⟩

theorem bend_eq [Locate] : bend c.b z = bend c.b (c.spindle.center a.1) := by
  obtain ⟨_,ht,_,rfl⟩ := f.turn
  rw [h.pattern.bends.turn _ ht]
  unfold pole mirror
  split; exact h.pattern.bends.rev _
  rfl

theorem bend_range [Locate] : bend c.b z ∈ Icc 0.499 0.501 := by
  rw [f.bend_eq h]
  exact h.pattern.bends.range (h.thread.ribbon.pocket (h.pure_center f.wavy.isPure))

theorem defect [Locate] :
    High 0 (x/c.diam + bend c.b z * ((y-z)/c.ℓ)^2 - c.crest a.1) := by
  have hs := h.pure_center f.wavy.isPure
  have w := h.wavy_at f.wavy
  have g : (mirror c.rev (c.relY a))^2 = c.relY a ^ 2 := by
    unfold mirror; split; exact neg_sq _; rfl
  rw [← f.depth, ← relX, f.offset,g,f.bend_eq h,
      h.relX_eq hs w,h.relY_eq hs w,h.height_eq hs w.1]
  exact ((h.safe hs).from_vertex h.pattern w).2.high h.pattern.buffer_pos

theorem parabola [Locate] :
    LapEq 1 (x/c.diam + bend c.b z * ((y-z)/c.ℓ)^2) (c.crest a.1) :=
  .of_high (f.defect h) ExactPrice.one.low

theorem angle [Jump] :
    ∃ v ∈ Icc (0.99 : K) 1.01, LapEq 1 (mirror c.rev ((y-z)/c.ℓ)) (v * (a.2/c.ℓ)) := by
  have hs := h.pure_center f.wavy.isPure
  have w := h.wavy_at f.wavy
  have g := Jump.chord _ h.pattern h.thread.k (h.thread.ribbon.pocket hs) (h.safe hs)
  rw [f.offset,mirror_mirror,h.relY_eq hs w]
  exact ⟨_,g.speed,g.angle w⟩

end Face

open Signals

theorem Face.full [Jump] (f : c.Face a x y z) (h : c.Tuned)
    (v : c.crest a.1 ∈ Icc (C c.roof) (Signals.M c.roof)) (g : c.taper.hi ≤ x) :
    c.wing.chart.light a = 1 ∧ c.wing.canvas a = 1 ∧ c.wing.shine a.1 = 1 :=
  let s := (h.lit.beam f.wavy.isPure).trans (beam_one v)
  let t := (Jump.coil h).full (zero_lt_one.trans_eq s.symm) f.wavy (f.depth.symm ▸ g)
  ⟨h.canvas_implies_lit (zero_lt_one.trans_eq t.symm), t, s⟩

end Coil

/-! ## Stability at short-chord anisotropic scales -/

theorem low_guard {p : ℝ} {x y : K} (h : Low p x) (k : ¬ LapEq x y 0) : Low p y :=
  fun g => k (lap_zero g h)

theorem low_const {x : K} (k : ¬ LapEq 1 x 0) : Low 0 x :=
  low_guard ExactPrice.one.low k

theorem high_square {x y : K} (h : Price 0 x) (g : High 0 (y-x)) :
    High 0 (y^2-x^2) := by
  rw [show y^2-x^2 = (y-x)*((y-x) + x + x) by ring]
  exact (g.mul_price ((g.price.add h).add h)).mono (add_zero _).ge

theorem Blind.high_diff [ArcTheory] {p : ℝ} {f : K → K} (h : Blind p f)
    {x y} (d : High p (y-x)) : High 0 (f y - f x) :=
  (h.shift.high_diff trivial d le_rfl).mono (sub_self _).ge

namespace Signals

theorem fuzz_real : K.real ((2^(10240:ℕ) : ℝ)⁻¹) = fuzz := by
  rw [map_inv₀,map_pow,map_ofNat,fuzz]

theorem fuzz_low : Low 0 fuzz :=
  fuzz_real ▸ (ExactPrice.real (inv_ne_zero (pow_ne_zero _ (by norm_num)))).low

variable [ElemTheory]

theorem seat_blind (r : Bool) : Blind 0 (seat r) :=
  .mul (Blind.rise (low_const (by kshore [C_range r])))
    (Blind.fall (low_guard fuzz_low (by kshore [fuzz_pos])))

theorem light_high [ArcTheory] (r : Bool) {t : Taper K} {p : ℝ} {v w x y}
    (l : Low p (t.hi-t.lo)) (d : High 0 (w-v)) (e : High p (y-x)) :
    High 0 (light r t w y - light r t v x) := by
  have mid : Low p (t.mid-t.lo) := by
    apply low_guard l
    unfold Taper.mid
    have k : t.hi ≠ t.lo := sub_ne_zero.mp (fun eq => l (eq.symm ▸ High.zero))
    kshore [k]
  have a := seat_blind r
  have b := Blind.rise mid
  have h := ((a.high_diff d).mul_price (b.price y)).add ((a.price v).mul_high (b.high_diff e))
  rw [add_zero,sub_mul,mul_sub,sub_add_sub_cancel] at h
  exact h

end Signals

namespace Coil

variable {c : Coil} {x y z x' y' : K} {a b : Coord K}
variable (h : c.Tuned)
include h

theorem Face.short_depth (f : c.Face a x y z) : Price (2*c.fee) x := by
  have hs := h.pure_center f.wavy.isPure
  rw [← f.depth,h.depth_eq hs (h.wavy_at f.wavy)]
  exact ((h.safe hs).short (h.wavy_at f.wavy)).1

theorem Face.short_angle (f : c.Face a x y z) : Price c.fee (y-z) := by
  have hs := h.pure_center f.wavy.isPure
  have w := h.wavy_at f.wavy
  exact (((h.safe hs).short w).2).of_abs_le (by rw [f.distance,h.Y_eq hs w]; exact le_rfl)

variable [Locate]

theorem Face.steady (f : c.Face a x y z) (g : c.Face b x' y' z)
    (hx : High (2*c.fee) (x'-x)) (hy : High c.fee (y'-y)) :
    High 0 (c.crest b.1 - c.crest a.1) := by
  have dx : High 0 (x'/c.diam-x/c.diam) := by
    rw [← sub_div]
    exact (hx.div h.pattern.diam.low).mono (sub_self _).ge
  have dy : High 0 (((y'-z)/c.ℓ)^2 - ((y-z)/c.ℓ)^2) := by
    apply high_square (((f.short_angle h).div h.pattern.length.low).mono (sub_self _).ge)
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact (hy.div h.pattern.length.low).mono (sub_self _).ge
  have κ : Price 0 (bend c.b z) := Price.one.of_abs_le (by kshore [f.bend_range h])
  have m := dx.add ((κ.mul_high dy).mono (add_zero _).ge)
  rw [mul_sub, sub_add_sub_comm] at m
  have r := ((g.defect h).sub_symm.add m).add (f.defect h)
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at r

omit h [Locate] in
private theorem shot {c : Chart K} (k : c.Legal) {x} (h : 0 < c.pad x) :
    ∃ a, c.pos a = x ∧ c.light a = c.pad x := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < c.share i x := by
    by_contra g
    exact zero_lt_one.not_ge ((k.sum_share h).symm.trans_le
      (Finset.sum_nonpos fun _ _ => le_of_not_gt fun j => g ⟨_,j⟩))
  exact ⟨_, k.pos_back h hi,k.light_back h hi⟩

variable [ArcTheory] [ElemTheory]

private theorem steady_pad (l : Low (2*c.fee) (c.taper.hi-c.taper.lo))
    {q q' : Vec K} (g : q ∈ c.b.pocketBand)
    (hx : High (2*c.fee) (q' 2-q 2)) (hy : High c.fee (q' 3-q 3))
    (lt : c.wing.chart.pad (c.b.pocketChart q') < c.wing.chart.pad (c.b.pocketChart q)) :
    High 0 (c.wing.chart.pad (c.b.pocketChart q') - c.wing.chart.pad (c.b.pocketChart q)) := by
  have k := h.chart_legal
  have p := lt_of_le_of_lt (k.pad _).1 lt
  obtain ⟨a,u,e⟩ := shot k p
  have w := h.lit.wavy (p.trans_eq e.symm)
  have s := Sight.of_pocket h.pattern.regular g
  obtain ⟨z,f⟩ := h.face w (u.symm ▸ s)
  rw [← h.level w, u,Cove.level h.pattern.regular g] at f
  have d : c.short z q' := by
    constructor
    · simpa only [sub_add_cancel] using hx.price.add (f.short_depth h)
    · simpa only [sub_add_sub_cancel] using hy.price.add (f.short_angle h)
  obtain ⟨b,m,v,_⟩ := h.hit (f.shows h) d
  have j : High 0 (c.wing.chart.light b - c.wing.chart.light a) := by
    rw [h.lit.light w,h.lit.light m.wavy,f.depth,m.depth]
    exact Signals.light_high _ l (f.steady h m hx hy) hx
  have le : c.wing.chart.light b ≤ c.wing.chart.pad (c.b.pocketChart q') := by
    rcases lt_or_ge 0 (c.wing.chart.light b) with r|r
    · rw [← v, k.pad_at r]
    exact r.trans (k.pad _).1
  exact j.of_abs_le (by kshore [le,e,lt])

theorem Tuned.pad_steady (l : Low (2*c.fee) (c.taper.hi-c.taper.lo))
    {q q' : Vec K} (g : q ∈ c.b.pocketBand) (g' : q' ∈ c.b.pocketBand)
    (hx : High (2*c.fee) (q' 2-q 2)) (hy : High c.fee (q' 3-q 3)) :
    High 0 (c.wing.chart.pad (c.b.pocketChart q') - c.wing.chart.pad (c.b.pocketChart q)) := by
  rcases lt_trichotomy (c.wing.chart.pad (c.b.pocketChart q'))
    (c.wing.chart.pad (c.b.pocketChart q)) with k|k|k
  · exact steady_pad h l g hx hy k
  · rw [k,sub_self]; exact High.zero
  · exact (steady_pad h l g' hx.sub_symm hy.sub_symm k).sub_symm

end Coil

end

/-!
## Carrying roof scores on a transmission

A ride consists of two endpoints and a parabolic transmission law,
all in pocket coordinates including the effect of possible reversal.

A main score measures distance in depth from a scalloped roof
(circular grid or pocket interval). We compare at the two endpoints
of a ride. Used for both D footprints and G palettes in ADS `dann`.
-/

section

open ZoomCalc

open T.Glide DSL Set

variable [Zoom]

namespace Pattern

/-- Physical coordinates of a lit point. -/
structure Spot (p : Pattern) (H x y z : K) : Prop where
  angle : |y-z| ≤ 3*p.ℓ
  lo : -0.2 * p.diam ≤ x
  launch : H ∈ Icc 5e-7 3
  bend : Geo.bend p.b z ∈ Icc 0.499 0.501
  parabola : LapEq 1 (x / p.diam + Geo.bend p.b z * ((y-z)/p.ℓ)^2) H

/-- Parabolic transmission in physical coordinates.
H is the section crest in depth units; s the normalized switch shift. -/
structure Ride (p : Pattern) (H s x y u v z : K) : Prop where
  spot : p.Spot H x y z
  spot' : p.Spot H u v z
  slope : |x-u| ≤ 4*p.ℓ*|v-y|
  swell : Swell (bend p.b z) H s (x/p.diam) (u/p.diam) ((y-z)/p.ℓ) ((v-z)/p.ℓ)

/-- Roof-dent dimensions. -/
def dent (p : Pattern) (y a : K) : K := bend p.b y * a^2

theorem sq_ℓ (p : Pattern) : p.diam = p.ℓ ^ 2 := rfl

variable {p : Pattern} (hp : p.Valid)
variable {H s x y z u v : K}

namespace Spot

variable (a : p.Spot H x y z)
include hp a

theorem cap : Lap p.diam x (H*p.diam) := by
  have pos : 0 ≤ Geo.bend p.b z := by kshore [a.bend.1]
  kshore (units := [hp.diam_pos]) [pos * sq_nonneg ((y-z)/p.ℓ),a.parabola]

theorem near : Price p.fee (y-z) :=
  hp.allowanceℓ (by kshore [a.angle])

theorem depth : Price (2*p.fee) x :=
  hp.allowanceD (by
    kshore (units := [hp.diam_pos]) [a.lo,a.cap hp,a.launch])

end Spot

namespace Ride

variable (r : p.Ride H s x y u v z)
include hp r

omit hp in
theorem angle : |v-y| ≤ 6*p.ℓ := by
  kshore [r.spot.angle,r.spot'.angle]

theorem descends (h : s = 0 ∨ x ≤ 0.009*p.diam ∨ u ≤ 0.009*p.diam) : Lap p.diam u x :=
  (Lap.ratio_iff hp.diam_pos).mpr (r.swell.descends (h.imp_right fun g =>
    g.imp (div_le_iff₀ hp.diam_pos).mpr (div_le_iff₀ hp.diam_pos).mpr))

theorem gap (h : x ≤ 1e-7*p.diam ∨ u ≤ 1e-7*p.diam) :
    u ≤ x - 1e-4*p.ℓ*|v-y| := by
  have k := r.swell.gap (c:=1e-7) (by norm_num)
    (by kshore [r.spot.launch.1]) (by kshore (units := [hp.diam_pos]) [h])
  kshore (units := [hp.ℓ_pos,p.sq_ℓ]) [k]

end Ride

/-! ## Dent of a roof -/

variable [Locate] [ArcTheory]

include hp

theorem Valid.dent_lap (g : Price p.fee (y-z)) {a}
    (b : |a| ≤ 100*p.ℓ) :
    LapEq p.diam (p.dent y a) (p.dent z a) := by
  have q : a^2 ∈ Icc 0 (10000*p.diam) := by
    kshore (units := [hp.ℓ_pos,p.sq_ℓ])
      [(abs_le.mp b).1 * (abs_le.mp b).2,sq_nonneg a]
  unfold dent
  kshore [hp.bend_lap g * a^2,q]

namespace Spot

variable (a : p.Spot H x y z)
include a

theorem local_dent {r} (d : |r| ≤ |y-z|) :
    LapEq p.diam (p.dent y r) (p.dent z r) :=
  hp.dent_lap (a.near hp) (d.trans (a.angle.trans (by kshore [hp.ℓ_pos])))

omit hp [ArcTheory] [Locate] in
theorem dent_mono {r t : K} (d : |r| ≤ |t|) :
    p.dent z r ≤ p.dent z t :=
  mul_le_mul_of_nonneg_left (sq_le_sq.mpr d) (by kshore [a.bend.1])

theorem bound {r} (d : |r| ≤ |y-z|) :
    Lap p.diam (x + p.dent y r) (H*p.diam) := by
  have e := a.local_dent hp d
  have m := a.dent_mono d
  unfold dent at *
  kshore (units := [hp.ℓ_pos,p.sq_ℓ]) [e,m,a.parabola]

end Spot

/-- Carry a roof score by comparing the centers at the endpoints.
The gap used is distance to a family containing the ride center `z`.
We assume the local comparisons directly, needing only the
nearest center `w` at the start of the ride. -/
theorem Ride.carry (r : p.Ride H s x y u v z) {a b w : K}
    (e : a = |y-w|) (d : a ≤ |y-z|)
    (new : |b| ≤ |v-w|) (own : |b| ≤ |v-z|)
    (side : |w-z| ≤ 10*p.ℓ → s * (w-z) ≤ 0) :
    Lap p.diam (u + p.dent v b) (x + p.dent y a) := by
  have aa : |a| ≤ |y-z| := (abs_of_nonneg (e.symm ▸ abs_nonneg _)).trans_le d
  have o := r.spot.local_dent hp aa
  have n := r.spot'.local_dent hp own
  have j : |w-z| ≤ 10*p.ℓ := by kshore [r.spot.angle,e,d]
  have sq : a^2 = (y-w)^2 := e.symm ▸ sq_abs _
  apply Lap.trans _ (Lap.add Lap.rfl o.symm.le)
  apply (Lap.add Lap.rfl n.le).trans
  rcases r.swell.carry (r:=(w-z)/p.ℓ) (by kshore (units := [hp.ℓ_pos]) [j])
    (by kshore (units := [hp.ℓ_pos]) [side j]) Lap.rfl with k|k
  · apply (Lap.add Lap.rfl (.of_le (r.spot'.dent_mono own))).trans
    unfold dent; rw [sq]
    kshore (units := [hp.ℓ_pos,p.sq_ℓ]) [k]
  · apply (Lap.add Lap.rfl (.of_le (r.spot'.dent_mono new))).trans
    unfold dent; rw [sq]
    kshore (units := [hp.ℓ_pos,p.sq_ℓ]) [k]

theorem Ride.gaps (r : p.Ride H s x y u v z) {g : Comb} {k} (h : g.Good p k)
    (hz : g.Tooth z)
    (side : ∀ w, g.Tooth w → |w-z| ≤ 10*p.ℓ → s * (w-z) ≤ 0) :
    Lap p.diam (u + p.dent v (g.gap v)) (x + p.dent y (g.gap y)) := by
  obtain ⟨w,t,e⟩ := h.nearest y
  have a := abs_of_nonneg (h.nonneg v)
  exact r.carry hp e (h.le _ hz) (a.trans_le (h.le _ t)) (a.trans_le (h.le _ hz)) (side _ t)

end Pattern

/-! ## Extracting rides -/

namespace Coil

open Signals

/-- Normalized switch in physical coordinates. -/
def shove (c : Coil) (l : Launch K) : K :=
  mirror c.rev (swing c.toPattern c.toThread (c.spindle.center l) (c.crest l))

variable {c : Coil} {a b : Coord K}

theorem shove_zero {l : Launch K} (h : c.ribbon.side (c.spindle.center l) = 0) :
    c.shove l = 0 := by
  rw [shove,swing_zero (.inr h)]
  unfold mirror
  split; exact neg_zero; rfl

/-- Two lit labels and the transmission direction. -/
structure Run (c : Coil) (a b : Coord K) : Prop where
  lit : 0 < c.wing.chart.light a
  lit' : 0 < c.wing.chart.light b
  lab : a.1 = b.1
  sends : sends c.toPattern (c.switch a.1) a.2 b.2

variable [Jump] (h : c.Tuned)
include h

theorem Tuned.run {X X'} (s : Swoop c.wing X X') :
    ∃ a b, c.Run a b ∧ c.wing.chart.pos a = X ∧ c.wing.chart.pos b = X' := by
  obtain ⟨_,_,_,k,j,rfl,rfl,d⟩ := s
  have w := (h.lit.wavy k).isPure
  exact ⟨_,_,⟨k,j,rfl,d.imp (fun e => ⟨(Jump.coil h).minus w e.2,e.1⟩)
    (fun e => ⟨(Jump.coil h).plus w e.2,e.1⟩)⟩, rfl,rfl⟩

variable [Locate]

theorem Face.spot {x y z} (f : c.Face a x y z) (k : 0 < c.wing.chart.light a) :
    c.toPattern.Spot (c.crest a.1) x y z := by
  have g := (Jump.coil h).glint k
  exact ⟨f.distance_lit g,h.taper.lo.trans (g.depth.trans_eq f.depth),
    by kshore [g.launch,C_range c.roof, M_range c.roof,fuzz_small],
    f.bend_range h,f.parabola h⟩

theorem Tuned.spot (k : 0 < c.wing.chart.light a) :
    c.toPattern.Spot (c.crest a.1) (c.depth a) (c.mer a) (c.pole a) :=
  (h.lit.wavy k).face.spot h k

theorem Run.ride (r : c.Run a b) :
    c.toPattern.Ride (c.crest a.1) (c.shove a.1)
      (c.depth a) (c.mer a) (c.depth b) (c.mer b) (c.pole a) where
  spot := h.spot r.lit
  spot' := by rw [pole,r.lab]; exact h.spot r.lit'
  slope := by
    rw [mer,mer,mirror_distance,abs_sub_comm]
    exact (Jump.coil h).upper r.lit r.lit' r.lab
  swell := by
    have f := (h.lit.wavy r.lit).face
    have g := (h.lit.wavy r.lit').face
    rw [← show c.pole a = c.pole b by rw [pole,pole,r.lab]] at g
    rw [f.bend_eq h,f.offset,g.offset,shove]
    have d := (Jump.coil h).swell r.lit r.lit' r.lab r.sends
    unfold mirror; split
    · exact d.flip
    · exact d

end Coil

end

/-! ## Transmission in the Cartesian chart -/

namespace Coil.Tuned

open ZoomCalc

variable [Zoom] [Jump] {c : Coil} (h : c.Tuned) {X X' : Fin 4 → K}
include h

/-- Angular displacement across any lit transmission. -/
theorem angular (s : Swoop c.wing X X') :
    ∃ y z, Sight c.b X y ∧ Sight c.b X' z ∧ |z-y| ≤ 6*c.ℓ := by
  obtain ⟨_,_,r,rfl,rfl⟩ := h.run s
  refine ⟨_,_,h.sight (h.lit.wavy r.lit),h.sight (h.lit.wavy r.lit'),?_⟩
  rw [mer,mer,mirror_distance]
  have d := ((Jump.coil h).glint r.lit).angle
  rw [r.lab] at d
  kshore [d,((Jump.coil h).glint r.lit').angle]

/-- One shallow endpoint (through `c.floor`): descending exactly. -/
theorem shallow (s : Swoop c.wing X X')
    (d : c.b.level X ≤ c.floor ∨ c.b.level X' ≤ c.floor) :
    c.b.level X' ≤ c.b.level X := by
  obtain ⟨_,_,r,rfl,rfl⟩ := h.run s
  rw [h.level (h.lit.wavy r.lit),h.level (h.lit.wavy r.lit')] at d ⊢
  kshore (units := [h.pattern.ℓ_pos]) [(Jump.coil h).gap r.lit r.lit' r.lab r.sends d]

end Coil.Tuned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
