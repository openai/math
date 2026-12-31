module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchAlchemy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Transport through the ring

We solve a constant-coefficient transport problem preserving the sharp
two-phase class, as well as perturbations of it. This file introduces
the domain and regularity classes. We give the elementary straight
transport (pump/FTC) results, the integration argument for the zero
charge (analytic time slew to align a crossing), and analytic regularity
for very short transport chords in all charges. The remaining (Fourier)
part of pump regularity is proved later.

Reference: ADS ("First take straight rulings").
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove KArith

section
open ZoomCalc
open Luma
open Set

variable [Request] [Design] [Block]

/-- Parameters. Longitudinal direction a; transverse b. Phase drift P
has speed paying N and does so even when tested against any nonzero
standard torus frequency. Extra memory transport at speed −c costs m. -/
structure Rig where
  a : KV 2
  b : KV 2
  aa : a ⬝ᵥ a = 1
  bb : b ⬝ᵥ b = 1
  ab : a ⬝ᵥ b = 0
  wind : KV 2
  wind_int : CartInt wind
  wind_price : Price (-(3 * τVal)) wind
  az : K
  az_price : Price 0 az
  P : KV 2
  N : ℝ
  rapid : 3 * τVal < N
  nonres (k : KV 2) : CartInt k → Limited k → k ≠ 0 → Low (-N) (pairZ k P)
  memory : Bool
  m : ℝ
  cost : 0 ≤ m
  c : KV 2
  drift : Price (-m) c
  forward : 0 ≤ c 0
  speed : 0 < m → Low (-m) (c 0)
  free : memory = false → c = 0

abbrev Base := KV 2 × K × KV 2
/-- Base point (meridian, azimuth, two memory variables); phases. -/
abbrev Site := Base × KV 2

namespace Rig
open scoped ZoomCalc.ZMove.Side

variable (r : Rig)

def x (Z : KV 2) := r.a ⬝ᵥ Z
def y (Z : KV 2) := r.b ⬝ᵥ Z

/-- External domain. -/
structure Here (z : Base) : Prop where
  core : Core z.1
  impact : ∃ s, Shadows (r.y z.1) s ∧ |s| < 0.63
  back : r.memory = true → ∃ s : ℝ, -1 < s ∧ K.real s < z.2.2 0

def D : Set Site := {z | r.Here z.1}

/-- Test through the domain, for sharp analyticity. -/
structure Test (z : K → Base) : Prop where
  arc : Arc z
  here : r.Here (z 0)
  close : ∀ t ∈ delta, High 0 (z t - z 0)
  mer : Curve fun t => (z t).1

def lock (z : Base) (ψ : KV 2) : Site :=
  (z, ψ - turn r.wind z.1)

/-- Regularity in these variables. -/
structure Reg (f : Site → K) : Prop where
  lift : LiftsOn f r.D
  trig : ∀ {z}, r.Here z → Trig (fun ψ => f (z,ψ))
  soft : ∀ {z}, r.Here z → ¬ Ring z.1 → ∀ ψ, f (z,ψ) = f (z,0)
  arc : ∀ {z}, r.Test z → ∀ ψ, Arc (fun t => f (r.lock (z t) ψ))

structure Good (p : ℝ) (f : Site → K) : Prop extends Reg r f where
  price : ∀ z ∈ r.D, Price p (f z)

/-- Vanishing condition, when using the memory variables. -/
def Off (z : Base) : Prop :=
  r.memory = true ∧ (r.x z.1 < -0.22 ∨ 2 < z.2.2 0)

structure Kid (p : ℝ) (f : Site → K) : Prop extends Good r p f where
  off : ∀ {z}, z ∈ r.D → r.Off z.1 → f z = 0

/-- Transport direction. -/
def v : Site := ((r.a, r.az, -r.c), r.P)

def launch : K := if r.memory then -0.25 else 0

def Launched (f : Site → K) : Prop :=
  ∀ z ∈ r.D, r.x z.1.1 = r.launch → f z = 0

/-! ## Meridional coordinates -/

theorem τpos : 0 < τVal := by zprice []

theorem Npos : 0 < r.N := by karith [r.rapid, τpos]

theorem ba : r.b ⬝ᵥ r.a = 0 := (dotProduct_comm ..).trans r.ab

theorem pyth (Z : KV 2) : r.x Z ^ 2 + r.y Z ^ 2 = Z ⬝ᵥ Z := by
  have h := r.aa
  have g := r.bb
  have k := r.ab
  simp only [x,y,dot_two] at *
  grind

theorem price_a : Price 0 r.a := by
  apply price_radius.mp
  zprice [(sq_radius r.a).trans r.aa]

theorem price_b : Price 0 r.b := by
  apply price_radius.mp
  zprice [(sq_radius r.b).trans r.bb]

theorem x_sub (Z Y : KV 2) : r.x (Z - Y) = r.x Z - r.x Y := dotProduct_sub ..

theorem y_sub (Z Y : KV 2) : r.y (Z - Y) = r.y Z - r.y Y := dotProduct_sub ..

variable {Z Y : KV 2} {p : ℝ}

theorem x_high (h : High p (Y - Z)) : High p (r.x Y - r.x Z) := by
  rw [← x_sub, x]
  zprice [r.price_a, h]

theorem y_high (h : High p (Y - Z)) : High p (r.y Y - r.y Z) := by
  rw [← y_sub, y]
  zprice [r.price_b, h]

theorem slide_x (Z : KV 2) (s : K) : r.x (Z - s • r.a) = r.x Z - s := by
  simp [x, dotProduct_smul, r.aa]

theorem slide_y (Z : KV 2) (s : K) : r.y (Z - s • r.a) = r.y Z := by
  simp [y, dotProduct_smul, r.ba]

theorem launch_small : |r.launch| ≤ 0.25 := by
  unfold launch
  split <;> rw [abs_le] <;> constructor <;> karith

theorem free_cost (h : r.memory = false) : r.m = 0 := by
  by_contra he
  have := (r.speed (lt_of_le_of_ne r.cost (Ne.symm he))).ne_zero
  exact this (by rw [r.free h]; rfl)

/-! ## The domain -/

variable {r} {z w : Base}

namespace Here

theorem xprice (h : r.Here z) : Price 0 (r.x z.1) := by
  rw [x]
  zprice [r.price_a, h.core.price]

theorem impact_small (h : r.Here z) : |r.y z.1| < 0.63 := by
  obtain ⟨_,hy,e⟩ := h.impact
  have := hy.abs.lt (.real 0.63) e
  norm_num [map_ofNat] at this ⊢
  exact this

theorem qmin (h : r.Here z) (m : r.memory = true) : -1 < z.2.2 0 := by
  obtain ⟨_,a,b⟩ := h.back m
  exact lt_trans (by simpa using K.real_strictMono a) b

theorem move (h : r.Here z) (d : High 0 (w - z)) : r.Here w where
  core := h.core.move d.fst
  impact := by
    obtain ⟨s,a,b⟩ := h.impact
    refine ⟨s,?_,b⟩
    have dy := r.y_high (Y := w.1) (Z := z.1) d.fst
    simpa using dy.shadows.add a
  back m := by
    obtain ⟨s,a,b⟩ := h.back m
    obtain ⟨t,c,e⟩ := exists_between a
    refine ⟨t,c,?_⟩
    have dq : High 0 (w.2.2 0 - z.2.2 0) := d.snd.snd.apply 0
    karith [(Shadows.real t).lt (dq.shadows.add (.real s)) (by rwa [zero_add]), b]

end Here

theorem D_disc {z : Site} (h : z ∈ r.D) : disc 0 z ⊆ r.D :=
  fun _ d => Here.move h d.fst

theorem Test.mem {z : K → Base} (h : r.Test z) {t} (ht : t ∈ delta) :
    r.Here (z t) :=
  h.here.move (h.close _ ht)

theorem D_nhds {z : Site} (h : z ∈ r.D) : r.D ∈ nhdsZ z :=
  Filter.mem_of_superset (disc_mem_nhdsZ 0) (D_disc h)

open Filter in
theorem Off.near {z : Site} (h : r.Off z.1) : ∀ᶠ w in nhdsZ z, r.Off w.1 := by
  rcases h with ⟨m,e|e⟩
  · obtain ⟨p,hp⟩ := exists_low (sub_ne_zero.mpr e.ne)
    filter_upwards [eventually_high_nhdsZ p] with w d
    have hx := (r.x_high (Y := w.1.1) (Z := z.1.1) d.fst.fst).abs_lt hp
    rw [abs_of_neg (sub_neg.mpr e)] at hx
    exact ⟨m,.inl (by karith [(abs_lt.mp hx).2])⟩
  · obtain ⟨p,hp⟩ := exists_low (sub_ne_zero.mpr e.ne)
    filter_upwards [eventually_high_nhdsZ p] with w d
    have dq : High p (w.1.2.2 0 - z.1.2.2 0) := d.fst.snd.snd.apply 0
    have hx := dq.abs_lt hp
    rw [abs_of_neg (sub_neg.mpr e)] at hx
    exact ⟨m,.inr (by karith [(abs_lt.mp hx).1])⟩

theorem half_zone (hx : |r.x Z| ≤ 0.5) (hy : |r.y Z| < 0.63) : Z ⬝ᵥ Z ≤ 3/4 := by
  karith [r.pyth Z, sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2,
    sq_le_sq' (abs_lt.mp hy).1.le (abs_lt.mp hy).2.le]

theorem Here.gap_far (h : r.Here z) (hx : |r.x z.1| ≤ 0.5) :
    Low 0 (gap z.1) := by
  apply Low.of_abs_le (a := 1/4) (by zprice [])
  rw [abs_of_pos (by karith : (0 : K) < 1/4)]
  exact le_trans (by rw [gap]; karith [half_zone hx h.impact_small]) (neg_le_abs _)

theorem Here.no_ring (h : r.Here z) (hx : |r.x z.1| ≤ 0.5) : ¬ Ring z.1 :=
  fun e => (lt_irrefl _) (e.gap_high.lt (h.gap_far hx))

private theorem core_of_le {a : K} {s : ℝ} (e : Z ⬝ᵥ Z ≤ a)
    (h : Shadows a s) (b : s < (7 / 5)^2) : Core Z := by
  obtain ⟨t,u⟩ := h.limited.of_le (by rw [← sq_radius]; exact sq_nonneg _) e
  exact ⟨_,u,(u.le h e).trans_lt b⟩

theorem Here.keep (h : r.Here z) (hy : r.y w.1 = r.y z.1)
    (hx : |r.x w.1| ≤ 0.5 ∨ |r.x w.1| ≤ |r.x z.1|)
    (hq : r.memory = true → z.2.2 0 ≤ w.2.2 0) : r.Here w where
  core := by
    rcases hx with e|e
    · exact core_of_le (half_zone e (hy ▸ h.impact_small))
        (s := 3/4) (by simpa [map_ofNat] using Shadows.real (3/4)) (by karith)
    · obtain ⟨_,a,b⟩ := h.core
      refine core_of_le ?_ a b
      rw [← r.pyth, ← r.pyth z.1, hy]
      exact add_le_add_left (sq_le_sq.mpr e) _
  impact := hy ▸ h.impact
  back m := by
    obtain ⟨s,a,b⟩ := h.back m
    exact ⟨s,a,b.trans_le (hq m)⟩

/-! ## Transport chords -/

variable (r)

/-- Looking back for time `s` along transport. -/
def back (z : Base) (s : K) : Base :=
  (z.1 - s • r.a, z.2.1 - s * r.az, z.2.2 + s • r.c)

def follow (z : Site) (s : K) : Site :=
  (r.back z.1 s, z.2 - s • r.P)

/-- Time since launch (clipped for memory transport). -/
def age (z : Base) : K :=
  let d := r.x z.1 - r.launch
  if r.memory then max 0 d else d

theorem back_x (z s) : r.x (r.back z s).1 = r.x z.1 - s :=
  r.slide_x ..

theorem back_y (z s) : r.y (r.back z s).1 = r.y z.1 :=
  r.slide_y ..

@[simp] theorem back_zero (z) : r.back z 0 = z := by simp [back]

theorem back_q (z s) :
    (r.back z s).2.2 0 = z.2.2 0 + s * r.c 0 :=
  rfl

theorem follow_eq (z s) : r.follow z s = z - s • r.v := by
  rcases z with ⟨⟨Z,u,q⟩,ψ⟩
  simp [follow,back,v,Prod.smul_mk]

theorem follow_lift : Lifts (Function.uncurry r.follow) := by
  zmove [r.follow_eq]

theorem age_launch (h : r.x z.1 = r.launch) : r.age z = 0 := by simp [age,h]

theorem age_nonneg (m : r.memory = true) : 0 ≤ r.age z := by
  simp [age,m]

theorem age_eq (h : r.memory = true → r.launch ≤ r.x z.1) :
    r.age z = r.x z.1 - r.launch := by
  unfold age
  dsimp only
  split
  · exact max_eq_right (sub_nonneg.mpr (h ‹_›))
  · rfl

theorem age_lift : Lifts r.age := by
  unfold age x
  dsimp only
  split <;> zmove

theorem clock (z : Base) :
    r.age z = r.x z.1 - r.launch ∨ r.age z = 0 := by
  unfold age
  dsimp only
  split
  · rcases max_choice (0 : K) (r.x z.1 - r.launch) with h|h
    · exact .inr h
    · exact .inl h
  · exact .inl rfl

variable {r}

theorem Here.age_price (h : r.Here z) : Price 0 (r.age z) := by
  rcases r.clock z with e|e
  · rw [e]
    exact h.xprice.sub (by unfold launch; split <;> zprice [])
  · rw [e]
    exact .zero

variable {a b s : K}

theorem Here.chord (h : r.Here z) (ha : |r.x z.1 - a| ≤ 0.5)
    (hs : s ∈ uIcc 0 a) (pos : r.memory = true → 0 ≤ a) :
    r.Here (r.back z s) := by
  apply h.keep (r.back_y z s)
  · rw [r.back_x]
    have b := le_max_right (0.5:K) |r.x z.1|
    have c := ha.trans (le_max_left _ |r.x z.1|)
    rw [← le_max_iff]
    rcases mem_uIcc.mp hs with hs|hs <;>
      rw [abs_le] at b c ⊢ <;>
      constructor <;> karith [hs.1,hs.2,b.1,b.2,c.1,c.2]
  · intro m
    rw [r.back_q]
    rw [uIcc_of_le (pos m)] at hs
    exact le_add_of_nonneg_right (mul_nonneg hs.1 r.forward)

theorem Here.travel (h : r.Here z) (hs : s ∈ uIcc 0 (r.age z)) :
    r.Here (r.back z s) := by
  rcases r.clock z with e|e
  · exact h.chord (by rw [e,sub_sub_cancel]; karith [r.launch_small]) hs r.age_nonneg
  · have : s = 0 := by simpa [e] using hs
    simpa [this]

theorem Off.travel (h : r.Off z) (hs : 0 ≤ s) : r.Off (r.back z s) := by
  rcases h with ⟨m,e|e⟩
  · exact ⟨m,.inl (by rw [r.back_x]; karith [e,hs])⟩
  · exact ⟨m,.inr (by rw [r.back_q]; karith [e,mul_nonneg hs r.forward])⟩

theorem travel {z : Site} (h : z ∈ r.D) (hs : s ∈ uIcc 0 (r.age z.1)) :
    r.follow z s ∈ r.D :=
  Here.travel h hs

/-! ### Short-memory cutoff -/

def cap (r : Rig) := 4 / r.c 0

theorem memory_true (m : 0 < r.m) : r.memory = true :=
  Bool.eq_true_of_not_eq_false fun h => m.ne' (r.free_cost h)

theorem cap_price (m : 0 < r.m) : Price r.m r.cap := by
  unfold cap
  zprice [r.speed m]

theorem cap_pos (m : 0 < r.m) : 0 < r.cap :=
  div_pos (by karith) (lt_of_le_of_ne' r.forward (r.speed m).ne_zero)

theorem Here.cap_off (h : r.Here z) (m : 0 < r.m) (hs : r.cap ≤ s) :
    r.Off (r.back z s) := by
  refine ⟨memory_true m,.inr ?_⟩
  have q := h.qmin (memory_true m)
  have a : 4 ≤ s * r.c 0 :=
    (div_le_iff₀ (lt_of_le_of_ne' r.forward (r.speed m).ne_zero)).mp hs
  rw [r.back_q]
  karith [q,a]

theorem tiny {a : K} (h : High 0 a) : |a| < 0.001 := by
  simpa only [abs_of_pos (by karith : (0:K) < 0.001)] using
    h.abs_lt (by zprice [] : Low 0 (0.001 : K))

theorem cap_age (m : 0 < r.m) (hx : -0.24 ≤ r.x z.1) : r.cap ≤ r.age z := by
  have e : r.launch = -0.25 := by simp [launch,memory_true m]
  rw [r.age_eq (fun _ => by karith [e,hx])]
  karith [e,hx,(abs_lt.mp (tiny ((cap_price m).high m))).2]

/-- Along a test, we either stay entirely before the memory source, or
always have the true launch as endpoint and may integrate to the cap. -/
theorem Test.safe {z : K → Base} (h : r.Test z) :
    (∀ t ∈ delta, r.Off (z t)) ∨
    (r.memory = true → ∀ t ∈ delta, -0.24 ≤ r.x (z t).1) := by
  have d (t) (ht : t ∈ delta) :=
    abs_lt.mp (tiny (r.x_high (Y := (z t).1) (Z := (z 0).1) (h.close _ ht).fst))
  by_cases a : r.memory = true ∧ r.x (z 0).1 < -0.23
  · exact .inl fun t ht => ⟨a.1,.inl (by karith [a.2,(d t ht).2])⟩
  · refine .inr fun m t ht => ?_
    have b : -0.23 ≤ r.x (z 0).1 := le_of_not_gt fun e => a ⟨m,e⟩
    karith [b,(d t ht).1]

/-! ## Straight transport -/

/-- Exact constant-drift primitive with zero launch data. -/
@[no_expose] def pump (r : Rig) (f : Site → K) (z : Site) : K :=
  ∫ᶻ s in 0..r.age z.1, f (r.follow z s)

def shift (d : KV 2) (f : Site → K) (z : Site) :=
  f (z.1,z.2 + d)

theorem pump_shift (r : Rig) (d f) : r.pump (shift d f) = shift d (r.pump f) := by
  funext z
  unfold pump shift
  refine integralZ_congr ?_
  intro s _
  simp only [follow]
  rw [sub_add_eq_add_sub]

variable {f g : Site → K}

theorem pump_congr (e : EqOn f g r.D) : EqOn (r.pump f) (r.pump g) r.D := by
  intro z hz
  unfold pump
  refine integralZ_congr ?_
  rw [boxZ_set_k]
  exact fun _ hs => e (travel hz hs)

theorem pump_add (r : Rig) (f g) : r.pump (f + g) = r.pump f + r.pump g :=
  funext fun _ => integralZ_add ..

theorem pump_sub (r : Rig) (f g) : r.pump (f - g) = r.pump f - r.pump g :=
  funext fun _ => integralZ_sub ..

theorem pump_smul (r : Rig) (c : K) (f : Site → K) : r.pump (c • f) = c • r.pump f :=
  funext fun _ => integralZ_smul ..

theorem pump_formula (r : Rig) (f z) :
    r.pump f z = ∫ᶻ s in 0..r.age z.1, f (r.follow z s) := by rfl

theorem pump_launch (r : Rig) (f) : r.Launched (r.pump f) := by
  intro z _ e
  rw [pump_formula,r.age_launch e]
  trans ∫ᶻ _s in (0:K)..0, f (r.follow z 0)
  · apply integralZ_congr
    rw [boxZ_set_k,uIcc_self]
    exact fun s h => by rw [mem_singleton_iff.mp h]
  · rw [integralZ_const_boxZ,Cart.content_k,sub_self,zero_smul]

theorem Kid.pump_off (h : r.Kid p f) {z : Site} (hz : z ∈ r.D) (off : r.Off z.1) :
    r.pump f z = 0 := by
  rw [pump_formula]
  refine Eq.trans ?_ (integralZ_zero (boxZ 0 (r.age z.1)))
  apply integralZ_congr
  rw [boxZ_set_k]
  intro s hs
  apply h.off (travel hz hs)
  rw [uIcc_of_le (r.age_nonneg off.1)] at hs
  exact off.travel hs.1

theorem trace_lift (h : LiftsOn f r.D) {z : Site} {U : Set K}
    (e : MapsTo (r.follow z) U r.D) : LiftsOn (fun s => f (r.follow z s)) U :=
  h.comp (by zmove [r.follow_lift]; zside) e

variable [IntegrationTheory]

theorem pump_lift (h : LiftsOn f r.D) : LiftsOn (r.pump f) r.D := by
  unfold pump
  refine liftsOn_boxZ (.const _) (by zmove [r.age_lift]; zside) ?_
  refine h.comp (r.follow_lift.restrict _) ?_
  rintro ⟨z,s⟩ ⟨hz,hs⟩
  rw [boxZ_set_k] at hs
  exact travel hz hs

theorem Kid.pump_cap (h : r.Kid p f) {z : Site} (hz : z ∈ r.D) (m : 0 < r.m)
    (e : r.cap ≤ r.age z.1) :
    r.pump f z = ∫ᶻ s in 0..r.cap, f (r.follow z s) := by
  have u : uIcc 0 r.cap ∪ uIcc r.cap (r.age z.1) ⊆ uIcc 0 (r.age z.1) := by
    rw [uIcc_of_le (cap_pos m).le, uIcc_of_le e, uIcc_of_le ((cap_pos m).le.trans e)]
    exact union_subset (Icc_subset_Icc le_rfl e) (Icc_subset_Icc (cap_pos m).le le_rfl)
  have t := trace_lift h.lift (fun _ hs => travel hz (u hs))
  rw [pump_formula, ← boxZ_add_k t]
  refine (add_eq_left).mpr ?_
  refine Eq.trans ?_ (integralZ_zero (boxZ r.cap (r.age z.1)))
  apply integralZ_congr
  rw [boxZ_set_k]
  intro s hs
  apply h.off (travel hz (u (.inr hs)))
  rw [uIcc_of_le e] at hs
  exact Here.cap_off hz m hs.1

theorem Kid.pump_price [GenericTheory] (h : r.Kid p f) {z : Site} (hz : z ∈ r.D) :
    Price (p + r.m) (r.pump f z) := by
  have bound (a : K) (pa : Price r.m a) (s : uIcc 0 a ⊆ uIcc 0 (r.age z.1)) :
      Price (p + r.m) (∫ᶻ t in 0..a, f (r.follow z t)) := by
    have g : MapsTo (r.follow z) (boxZ 0 a).set r.D := by
      rw [boxZ_set_k]
      exact fun _ ht => travel hz (s ht)
    rw [add_comm]
    exact price_integralZ_finite (by rwa [boxZ_mass_k,sub_zero])
      (trace_lift h.lift g) (fun _ ht => h.price _ (g ht))
  rcases r.cost.eq_or_lt with e|m
  · exact (pump_formula ..) ▸ bound (r.age z.1) (by rw [← e]; exact Here.age_price hz) Subset.rfl
  have a := r.age_nonneg (z := z.1) (memory_true m)
  rcases le_total r.cap (r.age z.1) with e|e
  · rw [h.pump_cap hz m e]
    apply bound _ (cap_price m)
    rw [uIcc_of_le (cap_pos m).le,uIcc_of_le a]
    exact Icc_subset_Icc le_rfl e
  rw [pump_formula]
  exact bound _ ((cap_price m).of_abs_le
    (by rwa [abs_of_nonneg a,abs_of_pos (cap_pos m)])) Subset.rfl

open Filter

omit [IntegrationTheory] in
theorem follow_near {z : Site} (hz : z ∈ r.D) :
    ∀ᶠ t in nhdsZ 0, r.follow z t ∈ r.D := by
  obtain ⟨p,hp⟩ := exists_price r.v
  filter_upwards [eventually_high_nhdsZ (-p)] with t ht
  apply D_disc hz
  rw [sub_zero] at ht
  rw [follow_eq]
  show High 0 (_ - _)
  rw [sub_sub_cancel_left]
  zprice [ht,hp]

omit [IntegrationTheory] in
theorem age_follow {z : Base} (h : ¬ r.Off z) {t : K} (ht : High 0 t) :
    r.age (r.back z t) + t = r.age z := by
  have x (m : r.memory = true) : r.launch + 0.02 ≤ r.x z.1 := by
    have : -0.22 ≤ r.x z.1 := le_of_not_gt fun e => h ⟨m,.inl e⟩
    simp only [launch,m,ite_true]
    karith [this]
  rw [r.age_eq (fun m => by rw [r.back_x]; karith [x m,(abs_lt.mp (tiny ht)).2]), r.back_x,
    r.age_eq (fun m => by karith [x m])]
  ring

omit [IntegrationTheory] in
theorem follow_add (r : Rig) (z s t) :
    r.follow z (s+t) = r.follow (r.follow z t) s := by
  simp only [follow_eq,add_smul]
  abel

theorem Kid.pump_drift (h : r.Kid p f) {z : Site} (hz : z ∈ r.D) :
    HasDifZ (r.pump f) z r.v (f z) := by
  by_cases off : r.Off z.1
  · rw [h.off hz off]
    refine (HasDifZ.const (0:K)).congr ?_
    filter_upwards [off.near, D_nhds hz] with w a b
    exact (h.pump_off b a).symm
  suffices HasDifZ (r.pump f) z (-r.v) (-(f z)) by
    simpa using this.dir_smul (-1)
  have e := hasDifZ_primitive (a := r.age z.1) (b := 0)
    (trace_lift h.lift (U := r.follow z ⁻¹' r.D) (fun _ a => a))
    (by rw [uIcc_comm]; exact fun _ hs => travel hz hs) (mem_nhdsZ.mp (follow_near hz))
  have rz : r.follow z 0 = z := by simp [follow_eq]
  rw [rz] at e
  refine e.neg.congr_line ?_
  filter_upwards [follow_near hz,eventually_high_nhdsZ 0] with t ht pt
  rw [zero_add,smul_eq_mul,mul_one,smul_neg,← sub_eq_add_neg,← follow_eq,pump_formula]
  have age' : r.age (r.follow z t).1 + t = r.age z.1 :=
    age_follow off (by simpa using pt)
  have maps : MapsTo (r.follow z) (uIcc t (r.age z.1)) r.D := by
    intro s hs
    rw [← sub_add_cancel s t,r.follow_add]
    apply travel ht
    rcases mem_uIcc.mp hs with h'|h'
    · exact mem_uIcc.mpr (.inl ⟨by karith [h'.1], by karith [h'.2,age']⟩)
    · exact mem_uIcc.mpr (.inr ⟨by karith [h'.1,age'], by karith [h'.2]⟩)
  have l := trace_lift h.lift maps
  rw [boxZ_symm_k l,neg_neg]
  have u := boxZ_translate (a := 0) (b := r.age (r.follow z t).1) (t := t)
    (f := fun s => f (r.follow z s)) (by rwa [boxZ_set_k,zero_add,age'])
  simp only [follow_add,zero_add,age'] at u
  exact u.symm

theorem Kid.pumped (h : r.Kid p f) (l : r.Launched f) (lift : LiftsOn g r.D)
    (e : ∀ z ∈ r.D, HasDifZ f z r.v (g z)) :
    EqOn (r.pump g) f r.D := by
  intro z hz
  have end0 : f (r.follow z (r.age z.1)) = 0 := by
    have t := travel hz right_mem_uIcc
    by_cases a : r.memory = true → r.launch ≤ r.x z.1.1
    · apply l _ t
      show r.x (r.back _ _).1 = _
      rw [back_x,r.age_eq a,sub_sub_cancel]
    · push Not at a
      refine h.off t ⟨a.1,.inl ?_⟩
      show r.x (r.back _ _).1 < _
      rw [back_x]
      have : r.launch = -0.25 := by simp [launch,a.1]
      karith [a.2,this,r.age_nonneg (z := z.1) a.1]
  have dif (s) (hs : s ∈ uIoo 0 (r.age z.1)) :
      HasDifZ (fun t => f (r.follow z t)) s 1 (-g (r.follow z s)) := by
    have d := (e _ (travel hz (uIoo_subset_uIcc_self hs))).dir_smul (-1)
    rw [neg_one_smul,neg_one_smul] at d
    apply d.congr_line
    exact Eventually.of_forall fun t => by
      rw [smul_neg,← sub_eq_add_neg,← follow_eq,smul_eq_mul,mul_one,
        add_comm s t,follow_add]
  have t := integralZ_eq_sub (trace_lift h.lift (fun _ a => travel hz a))
    (trace_lift lift (fun _ a => travel hz a)).neg dif
  rw [integralZ_neg,end0,zero_sub,neg_inj,follow_eq,zero_smul,sub_zero] at t
  exact t

end Rig
end

/-!
## A chord through the core: moving the time integral analytically

For transporting nonoscillatory (“soft”) sources we have to integrate
along a chord ending at a sharp test curve. A clipped arc argument at
fixed transport time would not work: a very structured crossing of the
thin ring may occur at times separated by many ring thicknesses. We
analytically rescale the time in the integral so the crossings align.
The change in time is small *relative to travel time*, which matters
for the memory variables.

This file proves preservation of sharp analyticity for soft sources.
It also gives the tests for fast transport through a very short time
and some calculus of reading the phase at varying points.
-/

open ZoomCalc
open Luma
open Set

variable [Request] [Design] [Block]

namespace Rig

variable {r : Rig}

/-! ### Root geometry -/

/-- Root of the radial gap on the chord. Which root we take (σ = ±1)
depends on the starting side. -/
def root (r : Rig) (σ : K) (Z : KV 2) : K :=
  σ * (1 - r.y Z ^ 2).sqrt

def offset (r : Rig) (σ : K) (Z : KV 2) : K :=
  r.x Z - r.root σ Z

/-- Zone where radial width is measured by distance to this root. -/
structure Side (r : Rig) (σ : K) (z : Base) : Prop where
  sign : σ ^ 2 = 1
  here : r.Here z
  same : -0.4 ≤ σ * r.x z.1

variable {σ : K} {z w : Base}

theorem offset_back (r : Rig) (σ z s) :
    r.offset σ (r.back z s).1 = r.offset σ z.1 - s := by
  rw [offset,back_x,offset,root,back_y]
  exact sub_right_comm ..

theorem Here.well (h : r.Here z) : (0.7:K)^2 < 1 - r.y z.1 ^ 2 := by
  have d := abs_lt.mp h.impact_small
  karith [sq_le_sq' d.1.le d.2.le]

theorem Here.factor (h : r.Here z) (s : σ ^ 2 = 1) :
    gap z.1 = r.offset σ z.1 * (r.x z.1 + r.root σ z.1) := by
  rw [gap, ← r.pyth,offset,mul_comm,← sq_sub_sq,root,mul_pow,s,one_mul,K.sq_sqrt (by karith [h.well])]
  ring

theorem Here.cosine (h : r.Here z) : Price 0 (1 - r.y z.1 ^ 2) := by
  rw [y]; zprice [h.core.price,r.price_b]

theorem Here.fprice (h : r.Here z) (s : σ ^ 2 = 1) :
    Price 0 (r.x z.1 + r.root σ z.1) := by
  rw [root]
  zprice [s, h.xprice, h.cosine]

theorem Side.low (h : r.Side σ z) :
    Low 0 (r.x z.1 + r.root σ z.1) := by
  have a := (K.sqrt_le_left (by karith : (0:K) ≤ 0.7)).not.mpr (not_le.mpr h.here.well)
  push Not at a
  have e : 0.3 ≤ σ * (r.x z.1 + r.root σ z.1) := by
    rw [root,mul_add,← mul_assoc σ σ,← sq,h.sign]
    karith [a,h.same]
  zprice +sign [e,h.sign]

theorem Side.price (h : r.Side σ z) :
    Price (breadth z.1) (r.offset σ z.1) := by
  have a := (le_breadth.mp (le_refl (breadth z.1))).2
  rw [h.here.factor h.sign] at a
  zprice [a,h.low]

theorem Side.breadth (h : r.Side σ z)
    (e : ¬ Low (Luma.breadth z.1) (r.offset σ z.1)) :
    Luma.breadth z.1 = 2 * τVal := by
  have a : High (Luma.breadth z.1) (gap z.1) := by
    rw [h.here.factor h.sign]
    zprice [e,h.here.fprice h.sign]
  refine (breadth_le _).eq_of_not_lt ?_
  intro he
  unfold High at a
  obtain ⟨q,hq,g⟩ := a
  have : min q (2*τVal) ≤ Luma.breadth z.1 :=
    le_breadth.mpr ⟨min_le_right ..,g.mono (min_le_left ..)⟩
  exact this.not_gt (lt_min hq he)

/-! ### Alignment along a test -/

/-- Time stretch with the ring crossing aligned to ring resolution. -/
structure Slew (r : Rig) (z : K → Base) (σ : K) (μ : K → K) : Prop extends Test r z where
  safe : r.memory = true → ∀ t ∈ delta, -0.24 ≤ r.x (z t).1
  side : r.Side σ (z 0)
  smooth : Arc μ
  price : ∀ t ∈ delta, Price 0 (μ t)
  one : μ 0 = 1
  aligned : ∀ t ∈ delta,
    Price (2*τVal) (r.offset σ (z t).1 - μ t * r.offset σ (z 0).1)

variable {z : K → Base}

theorem Test.offset_arc [ElemTheory] (h : r.Test z) (σ) :
    Arc (fun t => r.offset σ (z t).1) := by
  have rt : Arc (fun t => (1 - r.y (z t).1 ^ 2).sqrt) := by
    apply Arc.sqrt (p := 0)
    · unfold y; zmove [h.arc]
    · zprice +sign [h.here.well]
    · exact fun _ ht => (h.mem ht).cosine.sub h.here.cosine
  unfold offset root x
  zmove [rt,h.arc]

theorem Test.slew [ElemTheory] (h : r.Test z)
    (safe : r.memory = true → ∀ t ∈ delta, -0.24 ≤ r.x (z t).1) :
    ∃ σ μ, r.Slew z σ μ := by
  -- Aim for the root on our side of the launch.
  obtain ⟨σ,hσ,s⟩ : ∃ σ : K, σ ^ 2 = 1 ∧ 0 ≤ σ * r.x (z 0).1 := by
    rcases le_total 0 (r.x (z 0).1) with p|p
    · exact ⟨1, by simp [p]⟩
    · exact ⟨-1, by simp [p]⟩
  have side (t) (ht : t ∈ delta) : r.Side σ (z t) := by
    refine ⟨hσ,h.mem ht,?_⟩
    have d : High 0 (σ * (r.x (z t).1 - r.x (z 0).1)) := by
      zprice [hσ,r.x_high (h.mer.close _ ht)]
    karith [(abs_lt.mp (tiny d)).1,s]
  have side0 := side 0 zero_mem_delta
  have pc (t) (ht : t ∈ delta) : Price (breadth (z 0).1) (r.offset σ (z t).1) := by
    rw [← (h.mer.friend ht).breadth_eq]
    exact (side t ht).price
  by_cases lo : Low (breadth (z 0).1) (r.offset σ (z 0).1)
  · -- Stretch to match an actual crossing.
    refine ⟨σ,fun t => r.offset σ (z t).1 * (r.offset σ (z 0).1)⁻¹,
      h,safe,side0,(h.offset_arc σ).mul (.const _),?_,mul_inv_cancel₀ lo.ne_zero,?_⟩
    · intro t ht; zprice [pc t ht,lo]
    · intro t _
      rw [mul_assoc,inv_mul_cancel₀ lo.ne_zero,mul_one,sub_self]
      exact .zero
  · -- Already within ring resolution, no stretch needed.
    refine ⟨σ,fun _ => 1,h,safe,side0,.const _,fun _ _ => by zprice [],rfl,?_⟩
    intro t ht
    rw [one_mul,← side0.breadth lo]
    exact (pc t ht).sub side0.price

variable [ArcTheory]

theorem Test.child (h : r.Test z) {s : K → K} (ha : Arc s)
    (here : ∀ t ∈ delta, r.Here (r.back (z t) (s t)))
    (ps : ∀ t ∈ delta, Price r.m (s t))
    (rad : ∀ t ∈ delta, Price (breadth (r.back (z 0) (s 0)).1)
        (gap (r.back (z t) (s t)).1)) :
    r.Test (fun t => r.back (z t) (s t)) := by
  let w := fun t => r.back (z t) (s t)
  have ar : Arc w := by unfold w back; zmove [h.arc,ha]
  have mer := ar.fst
  have close (t) (ht : t ∈ delta) : High 0 (w t - w 0) := by
    rw [Prod.mk_sub_mk]
    refine (mer.high_sub (fun u hu => (here u hu).core.price) ht zero_mem_delta).pair ?_
    dsimp only [back]
    rw [Prod.mk_sub_mk]
    refine High.pair ?_ ?_
    · rw [sub_sub_sub_comm,← sub_mul]
      apply (h.close t ht).snd.fst.sub
      zprice [ha.high_sub ps ht zero_mem_delta,r.az_price,r.cost]
    rw [add_sub_add_comm, ← sub_smul]
    apply (h.close t ht).snd.snd.add
    zprice [ha.high_sub ps ht zero_mem_delta, r.drift]
  refine ⟨ar,here _ zero_mem_delta,close,?_⟩
  have ag : Arc (fun t => gap (w t).1) := by unfold gap; zmove [mer]
  exact Curve.build (here _ zero_mem_delta).core mer fun t ht =>
    ⟨(close t ht).fst, ag.high_sub rad ht zero_mem_delta⟩

namespace Slew
variable {μ : K → K} (h : r.Slew z σ μ) {t : K}
include h

omit [ArcTheory] in
theorem age (ht : t ∈ delta) : r.age (z t) = r.x (z t).1 - r.launch := by
  apply r.age_eq
  intro m
  rw [launch, ite_eq_left m]
  karith [h.safe m t ht]

omit [ArcTheory] in
theorem arc_age : Arc (fun t => r.age (z t)) := by
  have a : Arc (fun t => r.x (z t).1 - r.launch) := by unfold x; zmove [h.arc]
  exact a.congr fun _ ht => (h.age ht).symm

theorem unit_close (ht : t ∈ delta) : High 0 (μ t - 1) := by
  rw [← h.one]
  exact h.smooth.high_sub h.price ht zero_mem_delta

theorem unit_low (ht : t ∈ delta) : Low 0 (μ t) := by
  zprice [h.unit_close ht]

theorem unit_pos (ht : t ∈ delta) : 0 < μ t := by
  karith [(abs_lt.mp (tiny (h.unit_close ht))).1]

/-- The end of the stretched time interval is close to the correct launch. -/
theorem end_close (ht : t ∈ delta) : High 0 (μ t * r.age (z 0) - r.age (z t)) := by
  have ar := (h.smooth.mul (.const (r.age (z 0)))).sub h.arc_age
  simpa [h.one] using ar.high_sub
    (fun u hu => by zprice [h.price _ hu,h.here.age_price,(h.mem hu).age_price]) ht zero_mem_delta

theorem seam (ht : t ∈ delta) {s} (hs : s ∈ uIcc (μ t * r.age (z 0)) (r.age (z t))) :
    r.Here (r.back (z t) s) ∧ Price 0 s ∧
      |r.x (r.back (z t) s).1| ≤ 0.5 ∧
      (r.memory = true → r.Off (r.back (z t) s)) := by
  have d : High 0 (s - r.age (z t)) := by
    apply (h.end_close ht).of_abs_le
    rcases mem_uIcc.mp hs with b|b
    · rw [abs_of_nonpos (sub_nonpos.mpr b.2)]
      exact le_trans (by karith [b.1]) (neg_le_abs _)
    · rw [abs_of_nonneg (sub_nonneg.mpr b.1)]
      exact le_trans (by karith [b.2]) (le_abs_self _)
  have e := abs_lt.mp (tiny d)
  have g := abs_le.mp r.launch_small
  have x : |r.x (z t).1 - s| ≤ 0.5 :=
    abs_le.mpr ⟨by karith [e.2,h.age ht,g.1], by karith [e.1,h.age ht,g.2]⟩
  rw [back_x]
  refine ⟨(h.mem ht).chord x right_mem_uIcc ?_, ?_, x, ?_⟩
  · intro m
    have g' := r.age_nonneg (z := z t) m
    have g'' := mul_nonneg (h.unit_pos ht).le (r.age_nonneg (z := z 0) m)
    exact (le_min g'' g').trans hs.1
  · zprice [d,(h.mem ht).age_price]
  · intro m
    refine ⟨m,.inl ?_⟩
    rw [back_x]
    have : r.launch = -0.25 := ite_eq_left m
    karith [e.1,h.age ht,this]

theorem trunk (ht : t ∈ delta) {s} (hs : s ∈ uIcc 0 (μ t * r.age (z 0))) :
    r.Here (r.back (z t) s) := by
  refine (h.mem ht).chord ?_ hs fun m => mul_nonneg (h.unit_pos ht).le (r.age_nonneg m)
  simpa only [back_x] using (h.seam ht left_mem_uIcc).2.2.1

theorem trunk_mul (ht : t ∈ delta) {s} (hs : s ∈ uIcc 0 (r.age (z 0))) :
    r.Here (r.back (z t) (μ t * s)) := by
  apply h.trunk ht
  rcases mem_uIcc.mp hs with e|e
  · exact mem_uIcc.mpr (.inl ⟨mul_nonneg (h.unit_pos ht).le e.1,
      mul_le_mul_of_nonneg_left e.2 (h.unit_pos ht).le⟩)
  · exact mem_uIcc.mpr (.inr ⟨mul_le_mul_of_nonneg_left e.1 (h.unit_pos ht).le,
      mul_nonpos_of_nonneg_of_nonpos (h.unit_pos ht).le e.2⟩)

omit [ArcTheory] in
theorem trunk_side {s} (hs : s ∈ uIcc 0 (r.age (z 0))) :
    r.Side σ (r.back (z 0) s) := by
  refine ⟨h.side.sign,h.here.travel hs,?_⟩
  rw [back_x]
  rw [h.age zero_mem_delta] at hs
  have a := h.side.same
  have b := abs_le.mp r.launch_small
  rcases sq_eq_one_iff.mp h.side.sign with rfl|rfl <;>
    rcases mem_uIcc.mp hs with e|e <;> karith [e.1,e.2,a,b.1,b.2]

theorem trunk_test {s} (hs : s ∈ uIcc 0 (r.age (z 0))) (ps : Price r.m s) :
    r.Test (fun t => r.back (z t) (μ t * s)) := by
  refine h.toTest.child (h.smooth.mul (.const _)) (fun _ ht => h.trunk_mul ht hs)
    (fun _ ht => by zprice [h.price _ ht,ps]) ?_
  intro t ht
  have here := h.trunk_mul ht hs
  rw [here.factor h.side.sign,h.one,one_mul]
  let p := breadth (r.back (z 0) s).1
  have d : Price p (r.offset σ (r.back (z t) (μ t*s)).1) := by
    rw [show r.offset σ (r.back (z t) (μ t*s)).1 =
      r.offset σ (z t).1 - μ t * r.offset σ (z 0).1 + μ t * r.offset σ (r.back (z 0) s).1 by
      rw [offset_back,offset_back]; ring]
    exact ((h.aligned t ht).mono (breadth_le _)).add
      (by zprice [h.price _ ht,(h.trunk_side hs).price])
  unfold p at d
  zprice [d,here.fprice h.side.sign]

theorem seam_test (m : r.memory = false) {s : K → K} (ar : Arc s)
    (hs : ∀ t ∈ delta, s t ∈ uIcc (μ t * r.age (z 0)) (r.age (z t))) :
    r.Test (fun t => r.back (z t) (s t)) := by
  have e (t) (ht : t ∈ delta) := h.seam ht (hs t ht)
  refine h.toTest.child ar (fun _ ht => (e _ ht).1)
    (fun _ ht => by rw [r.free_cost m]; exact (e _ ht).2.1) ?_
  obtain ⟨here,_,x,_⟩ := e 0 zero_mem_delta
  intro t ht
  apply (gap_price (e _ ht).1.core.price).mono
  exact (le_breadth.mp le_rfl).2.le (here.gap_far x)

/-- A memory integrand at a fixed rescaled time outside the short scale
vanishes identically along the arc. -/
theorem trunk_off {s} (hs : s ∈ uIcc 0 (r.age (z 0))) (ps : ¬ Price r.m s)
    (ht : t ∈ delta) : r.Off (r.back (z t) (μ t * s)) := by
  have p : Price 0 s := by
    apply h.here.age_price.of_abs_le
    rcases mem_uIcc.mp hs with e|e
    · rw [abs_of_nonneg e.1]; exact e.2.trans (le_abs_self _)
    · rw [abs_of_nonpos e.2]; exact (neg_le_neg e.1).trans (neg_le_abs _)
  have m : 0 < r.m := lt_of_not_ge fun g => ps (p.mono g)
  apply (h.mem ht).cap_off m
  rw [uIcc_of_le (r.age_nonneg (memory_true m))] at hs
  by_contra! g
  have a : Price r.m (μ t * s) := by
    apply (cap_price m).of_abs_le
    rw [abs_of_nonneg (mul_nonneg (h.unit_pos ht).le hs.1)]
    exact g.le.trans (le_abs_self _)
  zprice [ps,a,h.unit_low ht]

end Slew

/-! ### Pumping a soft source -/

variable {p : ℝ} {f : Site → K}

/-- Phase-independent. -/
def Soft (r : Rig) (f : Site → K) : Prop :=
  ∀ ⦃z⦄, r.Here z → ∀ ψ, f (z,ψ) = f (z,0)

omit [ArcTheory] in
theorem Soft.arc (soft : r.Soft f) (h : r.Reg f) (e : r.Test z) (ψ : K → KV 2) :
    Arc (fun t => f (z t, ψ t)) :=
  (h.arc e 0).congr fun _ ht =>
    (soft (e.mem ht) _).trans (soft (e.mem ht) _).symm

omit [ArcTheory] in
theorem Soft.pump (h : r.Soft f) : r.Soft (r.pump f) := by
  intro z hz ψ
  rw [pump_formula,pump_formula]
  apply integralZ_congr
  rw [boxZ_set_k]
  intro s hs
  exact (h (hz.travel hs) _).trans (h (hz.travel hs) _).symm

omit [ArcTheory] in
private theorem boxMap (a b x : K) : Cart.boxMap a b x = a + (b - a) * x := by
  rfl

theorem Kid.pump_soft_arc [ElemTheory] [IntegrationTheory] (h : r.Kid p f) (soft : r.Soft f) (e : r.Test z) (ψ : KV 2) :
    Arc (fun t => r.pump f (r.lock (z t) ψ)) := by
  rcases e.safe with off|safe
  · exact (Arc.const 0).congr fun t ht =>
      (h.pump_off (z := r.lock (z t) ψ) (e.mem ht) (off _ ht)).symm
  obtain ⟨σ,μ,w⟩ := e.slew safe
  let a := fun t => μ t * r.age (z 0)
  let g := fun t s => f (r.follow (r.lock (z t) ψ) s)
  have ar : Arc a := w.smooth.mul (.const _)
  have lift (t) (ht : t ∈ delta) :
      LiftsOn (g t) (uIcc 0 (a t) ∪ uIcc (a t) (r.age (z t))) :=
    trace_lift h.lift fun _ hs => hs.elim (w.trunk ht) (fun h' => (w.seam ht h').1)
  have trunk : Arc (fun t => integralZ (boxZ 0 (a t)) (g t)) := by
    apply arc_boxZ (.const _) ar
    · intro t ht
      rw [boxZ_set_k]
      exact (lift t ht).mono subset_union_left
    intro x hx
    have b := Cart.mapsTo_boxMap 0 (r.age (z 0)) hx
    simp only [boxMap,boxZ_set_k,sub_zero,zero_add] at b
    simp only [boxMap,a,sub_zero,zero_add,mul_assoc]
    unfold g follow
    by_cases ps : Price r.m (r.age (z 0)*x)
    · exact soft.arc h.toReg (w.trunk_test b ps) _
    · refine (Arc.const 0).congr fun _ ht => ?_
      symm
      apply h.off
      · exact w.trunk_mul ht b
      · exact w.trunk_off b ps ht
  have seam : Arc (fun t => integralZ (boxZ (a t) (r.age (z t))) (g t)) := by
    apply arc_boxZ ar w.arc_age
    · intro t ht
      rw [boxZ_set_k]
      exact (lift t ht).mono subset_union_right
    intro x hx
    have b (t) := Cart.mapsTo_boxMap (a t) (r.age (z t)) hx
    simp only [boxZ_set_k] at b
    unfold g follow
    cases m : r.memory
    · have tt : r.Test (fun t => r.back (z t) (Cart.boxMap (a t) (r.age (z t)) x)) := by
        apply w.seam_test m _ (fun t _ => b t)
        simp only [boxMap]
        exact ar.add ((w.arc_age.sub ar).mul (.const _))
      exact soft.arc h.toReg tt _
    · refine (Arc.const 0).congr fun t ht => ?_
      have q := w.seam ht (b t)
      symm; apply h.off; exact q.1; exact q.2.2.2 m
  refine (trunk.add seam).congr fun t ht => ?_
  rw [pump_formula]
  exact boxZ_add_k (lift t ht)

/-! ## Short chords and moving phases -/

variable [FourierTheory]

theorem Reg.diag (h : r.Reg f) (e : r.Test z) {ψ : K → KV 2} (a : Arc ψ)
    {c : KV 2} (m : MapsTo ψ delta (disc 0 c)) :
    Arc (fun t => f (r.lock (z t) (ψ t))) := by
  refine arc_diag (fun t u => f (r.lock (z t) (ψ u))) ?_ (fun _ _ => h.arc e _)
  intro t ht
  refine (h.trig (e.mem ht)).hol (c - turn r.wind (z t).1) (a.sub (.const _)) ?_
  intro s hs
  show High 0 (_ - _)
  rw [sub_sub_sub_cancel_right]; exact m hs

abbrev costMer := 3 * τVal

variable [ElemTheory]

/-- Changing where the turn is read, by an amount small even against
the angular frequencies, preserves sharp analyticity. -/
theorem Reg.tilt (h : r.Reg f) (e : r.Test z)
    {y : K → KV 2} (ay : Arc y) (dy : ∀ t ∈ delta, High costMer (y t - (z t).1))
    {ψ : K → KV 2} (a : Arc ψ) {c : KV 2} (m : MapsTo ψ delta (disc 0 c)) :
    Arc (fun t => f (z t, ψ t - turn r.wind (y t))) := by
  by_cases r0 : Ring (z 0).1
  swap
  · refine (h.arc e 0).congr fun t ht => ?_
    have g := h.soft (e.mem ht) (mt (e.mer.ring_iff ht).mp r0)
    exact (g _).trans (g _).symm
  have rd (t) (ht : t ∈ delta) := ((e.mer.ring_iff ht).mpr r0).exact
  have d (t) (ht : t ∈ delta) : High 0 (y t - (z t).1) :=
    (dy t ht).mono (by unfold costMer; karith [τpos])
  let w := fun t => twist r.wind (sweep (z t).1 (y t))
  have s := arc_sweep e.mer.arc ay rd d
  have wa : Arc w := by unfold w twist; zmove [s]
  have wh (t) (ht : t ∈ delta) : High 0 (w t) := by
    have v := high_sweep (rd t ht) (d t ht) (dy t ht)
    unfold costMer at v
    unfold w twist
    zprice [v,r.wind_price]
  have m' : MapsTo (fun t => ψ t - w t) delta (disc 0 c) := by
    intro t ht
    show High 0 (_ - _)
    rw [sub_right_comm]
    exact High.sub (m ht) (wh t ht)
  refine (h.diag e (a.sub wa) m').congr fun t ht => ?_
  have e' := (h.trig (e.mem ht)).periodic (ψ t - turn r.wind (y t)) _
    (sweep_turn r.wind_int (rd t ht) (d t ht))
  refine Eq.trans ?_ e'
  unfold lock w
  dsimp only
  congr 2
  abel

omit [ArcTheory] [FourierTheory] [ElemTheory] in
theorem costMer_ge : 2 * τVal ≤ costMer := by unfold costMer; karith [τpos]

omit [ArcTheory] [FourierTheory] [ElemTheory] in
theorem Test.translate (h : r.Test z) (b : Base) (d : High costMer b.1)
    (at0 : r.Here (z 0 + b)) : r.Test (fun t => z t + b) where
  arc := h.arc.add (.const _)
  here := at0
  close t ht := by simpa using h.close t ht
  mer := h.mer.tweak (h.mer.arc.add (.const b.1))
    (fun _ _ => by simpa using d.mono costMer_ge)

theorem Reg.arc_add (h : r.Reg f) (e : r.Test z) (ψ : KV 2) (b : Site)
    (d : High costMer b.1.1) (at0 : r.Here (z 0 + b.1)) :
    Arc (fun t => f (r.lock (z t) ψ + b)) := by
  have g := e.translate _ d at0
  have d' (t) (_ : t ∈ delta) : High costMer ((z t).1 - (z t + b.1).1) := by
    simpa using d.neg
  refine (h.tilt g e.mer.arc d' (Arc.const (ψ+b.2)) (fun _ _ => mem_disc_self)).congr ?_
  intro t _
  dsimp only
  rw [add_sub_right_comm]
  rfl

theorem Reg.unlocked (h : r.Reg f) {z : K → Site} (a : Arc z) (a0 : z 0 ∈ r.D)
    (d : ∀ t ∈ delta, High 0 (z t - z 0))
    (dy : ∀ t ∈ delta, High costMer ((z t).1.1 - (z 0).1.1)) :
    Arc (fun t => f (z t)) := by
  have c := (show r.Here _ from a0).core
  have e : r.Test (fun t => (z t).1) :=
    ⟨a.fst,a0,fun _ ht => (d _ ht).fst,
      Curve.build c a.fst.fst (fun _ ht => .of_tiny c.price ((dy _ ht).mono costMer_ge))⟩
  let u := turn r.wind (z 0).1.1
  have m : MapsTo (fun t => (z t).2 + u) delta (disc 0 ((z 0).2 + u)) :=
    fun t ht => show High 0 (_ - _) from (by rw [add_sub_add_right_eq_sub]; exact (d _ ht).snd)
  refine (h.tilt e (.const _) (fun _ ht => (dy _ ht).sub_symm)
    (a.snd.add (.const u)) m).congr ?_
  intro t _
  dsimp only [u]
  rw [add_sub_cancel_right]

omit [ArcTheory] [FourierTheory] [ElemTheory] in
theorem cap_small (m : r.N ≤ r.m) {s} (hs : s ∈ uIcc 0 r.cap) :
    High costMer (s • r.a) := by
  have p := r.Npos.trans_le m
  rw [uIcc_of_le (cap_pos p).le] at hs
  have ps := (cap_price p).of_abs_le (a := s) (by
    rw [abs_of_nonneg hs.1, abs_of_pos (cap_pos p)]
    exact hs.2)
  unfold costMer
  zprice [ps,m,r.rapid,r.price_a]

variable [IntegrationTheory]

theorem Kid.pump_fast_arc (h : r.Kid p f) (m : r.N ≤ r.m) (e : r.Test z) (ψ : KV 2) :
    Arc (fun t => r.pump f (r.lock (z t) ψ)) := by
  have p := r.Npos.trans_le m
  rcases e.safe with off|safe
  · exact (Arc.const 0).congr fun t ht =>
      (h.pump_off (z := r.lock (z t) ψ) (e.mem ht) (off _ ht)).symm
  have dur (t) (ht : t ∈ delta) := cap_age p (safe (memory_true p) t ht)
  have path (t) (ht : t ∈ delta) :
      MapsTo (r.follow (r.lock (z t) ψ)) (boxZ 0 r.cap).set r.D := by
    rw [boxZ_set_k]
    intro s hs
    apply travel (z := r.lock (z t) ψ) (e.mem ht)
    show s ∈ uIcc 0 (r.age (z t))
    rw [uIcc_of_le (cap_pos p).le] at hs
    exact mem_uIcc.mpr (.inl ⟨hs.1,hs.2.trans (dur t ht)⟩)
  suffices Arc (fun t => ∫ᶻ s in 0..r.cap, f (r.follow (r.lock (z t) ψ) s)) from
    this.congr fun t ht => (h.pump_cap (z := r.lock (z t) ψ) (e.mem ht) p (dur _ ht)).symm
  apply arc_integralZ_finite _ (fun t ht => trace_lift h.lift (path t ht))
  intro s hs
  simp only [follow_eq,sub_eq_add_neg]
  refine h.arc_add e ψ _ ?_ ?_
  · rw [boxZ_set_k] at hs
    exact (cap_small m hs).neg
  · have a := path _ zero_mem_delta hs
    rw [follow_eq,sub_eq_add_neg] at a
    exact a

omit [ArcTheory] [FourierTheory] [ElemTheory] [IntegrationTheory] in
theorem Kid.pump_fast_soft (h : r.Kid p f) (m : r.N ≤ r.m)
    {z} (hz : r.Here z) (e : ¬ Ring z.1) (ψ : KV 2) :
    r.pump f (z,ψ) = r.pump f (z,0) := by
  have p := r.Npos.trans_le m
  rw [pump_formula,pump_formula]
  apply integralZ_congr
  rw [boxZ_set_k]
  intro s hs
  have g := hz.travel hs
  rcases le_total r.cap s with d|d
  · have k (ψ) := h.off (z := r.follow (z,ψ) s) g (hz.cap_off p d)
    exact (k ψ).trans (k 0).symm
  rw [uIcc_of_le (r.age_nonneg (memory_true p))] at hs
  have a : High (2 * τVal) ((r.back z s).1 - z.1) := by
    rw [back]; dsimp only
    rw [sub_right_comm,sub_self,zero_sub]
    exact ((cap_small m (mem_uIcc.mpr (.inl ⟨hs.1,d⟩))).mono costMer_ge).neg
  have b := h.soft g (mt (ring_iff a).mp e)
  exact (b _).trans (b _).symm

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Duhamel
