module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.FieldsData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatFieldsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Boost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfFilter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatPertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Meet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The statistical residual estimate ([V] D7)

After the statistical estimates and Wick expansions of D4–5, there
remains a deterministic verification. It uses a single critical boost
on the coherent cubic (D6), and takes cap bookkeeping for granted.

For fields within the upper packet cutoff the direct test uses
.505 frequency weight plus a tiny loss (`<1e-17` from the tiny extension
beyond hard). We organize the input remainder and part of the statistical
waves as superpositions on which it reduces to linear arithmetic.
Where necessary, we apply the bilinear gain.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped StableAttractors.Price

open Stat
attribute [local instance] Run.curr
attribute [local instance] finite_mat4 -- performance

variable [Cut] [Run]

/-! ## Direct tests and superpositions -/

section

/-- Superposition of fields satisfying P, as tested by our two endpoints. -/
structure Mix (P : ℋ Met → Prop) (f : ℋ Met) : Prop where
  pass (g : ℋ Met) (L : ℋ MOp) :
    (∀ x : ℋ Met, P x → Pass g (L x)) → Pass g (L f)
  cost {i j : ℝ} {m : Mode} {a : ℝ} :
    (∀ x : ℋ Met, P x → Cost i j m a x) → Cost i j m a f

namespace Mix

variable {P Q R : ℋ Met → Prop} {f h g : ℋ Met}

lemma congr (hf : Mix P f) (he : Ev (f = h)) : Mix P h where
  pass g L t := (hf.pass g L t).congr (he.mono fun e => congrArg _ e)
  cost t := (hf.cost t).congr he

lemma sum {s : ℋ (Finset ℕ)} {p : ℋ (ℕ → Met)}
    (hs : N.Bd 0 (Nat.cast (R := ℝ) s.card))
    (hp : ∀ i : ℋ ℕ, Ev (i ∈ s) → P (p i)) : Mix P (∑ i ∈ s, p i) where
  pass g L t := by
    simp only [map_sum]
    exact Pass.sum hs (fun i hi => t _ (hp i hi))
  cost t := Cost.sum hs (fun i hi => t _ (hp i hi))

lemma passQ (hf : Mix P f) (hh : Mix Q h)
    (t : ∀ x y : ℋ Met, P x → Q y → Pass g (Tay.Qop g x y)) :
    Pass g (Tay.Qop g f h) :=
  hf.pass g ((Tay.Qop g).flip h) fun x hx =>
    hh.pass g (Tay.Qop g x) fun y hy => t x y hx hy

lemma passT {k : ℋ Met} (hf : Mix P f) (hh : Mix Q h) (hk : Mix R k)
    (t : ∀ x y z : ℋ Met, P x → Q y → R z → Pass g (Tay.Top g x y z)) :
    Pass g (Tay.Top g f h k) :=
  hf.pass g (((Tay.Top g).flip h).flip k) fun x hx =>
    hh.pass g ((Tay.Top g x).flip k) fun y hy =>
      hk.pass g (Tay.Top g x y) fun z hz => t x y z hx hy hz

end Mix

variable {i j k : ℝ}

omit [Run] in
lemma surcharge_le (hi : i ≤ Uexp) : surcharge i ≤ 1e-18 := by
  unfold surcharge
  unfold Uexp at hi
  price

lemma direct (g : ℋ Met) {x : ℋ Met} {e : ℝ} (hx : Cost j i .slice e x)
    (h : 0 ≤ i ∧ i ≤ Uexp ∧ e + 0.505*i + 1e-18 < radExp) : Pass g x :=
  Pass.direct g h.1 hx.toSlab
    (lt_of_le_of_lt (add_le_add_right (surcharge_le h.2.1) _) h.2.2)

variable {c : ℋ Cell} {i' j' k' a b d : ℝ} {x y z : ℋ Met}

lemma directQ (hc : Roll.Background c)
    (hx : Cost i' i .sup a x) (hy : Cost j' j .slice b y)
    (h : 0 ≤ i ∧ 0 ≤ j ∧ max i j ≤ Uexp ∧
      a + b + 2.505 * max i j + 1e-18 < radExp) :
    Pass c.g (Tay.Qop c.g x y) :=
  direct c.g (hx.Qop hy hc trivial h.1 h.2.1 (.inl le_rfl)) (by price)

lemma directT (hc : Roll.Background c)
    (hx : Cost i' i .sup a x) (hy : Cost j' j .sup b y) (hz : Cost k' k .slice d z)
    (h : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ max i (max j k) ≤ Uexp ∧
      a + b + d + 2.505 * max i (max j k) + 1e-18 < radExp) :
    Pass c.g (Tay.Top c.g x y z) :=
  direct c.g (hx.Top hy hz hc trivial h.1 h.2.1 h.2.2.1 (.inl le_rfl)) (by price)

lemma passQ_flip (hc : Roll.Background c) (h : Pass c.g (Tay.Qop c.g y x)) :
    Pass c.g (Tay.Qop c.g x y) := h.congr (hc.sym_verts.mono fun s => s.Q_comm ..)

lemma passT_cycle (hc : Roll.Background c) (h : Pass c.g (Tay.Top c.g y z x)) :
    Pass c.g (Tay.Top c.g x y z) :=
  h.congr (hc.sym_verts.mono fun s => (s.T_right ..).trans (s.T_left ..))

/-- Part of the input remainder above a lower exponent. -/
def DewAtom (c : ℋ Cell) (lo : ℝ) (x : ℋ Met) : Prop :=
  ∃ i : ℝ, 0 ≤ i ∧ lo ≤ i ∧ i ≤ Uexp ∧ Cost i i .sup radExp x ∧
    Cost i i .slice (radExp - 1.505*i) x ∧
    Cost i i .slab (radExp + 0.465*i) (Tay.Lop c.g c.g x)

def Dew (c : ℋ Cell) (lo : ℝ) := Mix (DewAtom c lo)

/-- Price covering either Z or V dyads (second and cubic response). -/
def SprayAtom (x : ℋ Met) : Prop :=
  ∃ i : ℝ, 0.46 ≤ i ∧ i ≤ 1 ∧ Cost i i .sup (-1.5 - 0.499*i) x

def Spray := Mix SprayAtom

variable {lo : ℝ}

lemma Dew.bare (hx : Dew c lo x) : Cost 0 Uexp .sup radExp x :=
  hx.cost fun _ ⟨_, hi, _, hi', h, _⟩ => h.band_mono hi hi'

lemma Dew.slice (hx : Dew c lo x) :
    Cost 0 Uexp .slice (radExp - 1.505*lo) x :=
  hx.cost fun _ ⟨_, hi, hlo, hi', _, h, _⟩ => h.mono hi hi' (by price)

lemma Spray.bare (hx : Spray x) : Cost 0.46 1 .sup (-1.729) x :=
  hx.cost fun _ ⟨_, hi, hi', h⟩ => h.mono (by price) hi' (by price)

lemma Dew.selfQ (hx : Dew c lo x) (hc : Roll.Background c) :
    Pass c.g (Tay.Qop c.g x x) := by
  refine Mix.passQ hx hx ?_
  rintro _ _ ⟨i, hi, -, hi', x, X, -⟩ ⟨j, hj, -, hj', y, Y, -⟩
  rcases le_total i j with h|h
  · exact directQ hc x Y (by price [threshold])
  · exact passQ_flip hc (directQ hc y X (by price [threshold]))

lemma Dew.selfT (hx : Dew c lo x) (hc : Roll.Background c) :
    Pass c.g (Tay.Top c.g x x x) := by
  refine Mix.passT hx hx hx ?_
  rintro _ _ _ ⟨i, hi, -, hi', x, X, -⟩ ⟨j, hj, -, hj', y, Y, -⟩ ⟨k, hk, -, hk', z, Z, -⟩
  by_cases h : max i j ≤ k
  · exact directT hc x y Z (by price [threshold])
  rcases le_total j i with h'|h'
  · exact passT_cycle hc (directT hc y z X (by price [threshold]))
  · exact passT_cycle hc (passT_cycle hc (directT hc z x Y (by price [threshold])))

lemma Spray.selfQ (hx : Spray x) (hc : Roll.Background c) :
    Pass c.g (Tay.Qop c.g x x) := by
  refine Mix.passQ hx hx ?_
  rintro _ _ ⟨i, hi, hi', x⟩ ⟨j, hj, hj', y⟩
  exact directQ hc x y.toSlice (by price [threshold])

lemma Spray.cross (hx : Spray x) (hy : Dew c 0.39 y) (hc : Roll.Background c) :
    Pass c.g (Tay.Qop c.g x y) := by
  refine Mix.passQ hx hy ?_
  rintro _ _ ⟨i, hi, hi', x⟩ ⟨j, hj, hj₀, hj', -, y, -⟩
  exact directQ hc x y (by price [threshold])

/-! ## Budgeted remainder -/

variable {p : ℋ Inlet}

open Finset

lemma dew_sum (hp : Feeds c.g p) {s : ℋ (Finset ℕ)}
    (hlo : 0 ≤ lo) (hs : Ev (∀ j ∈ s, cut lo ≤ j ∧ j ≤ Ktop)) :
    Dew c lo (∑ j ∈ s, p.piece j) := by
  refine Mix.sum ?_ ?_
  · refine (cut_range Uexp).mono_left ?_
    evt [hs]
    have h : s.card ≤ (range (cut Uexp + 1)).card :=
      card_le_card fun j hj => mem_range.mpr <| Nat.lt_succ_of_le (hs j hj).2
    price
  · intro j hj
    have hb : Ev (cut lo ≤ j ∧ j ≤ Ktop) := by evt [hs, hj]; exact hs j hj
    have hj' := hb.mono fun h => h.2
    obtain ⟨i, hi, hi', hm⟩ := cut_interval hlo (by price [threshold] : 0 ≤ Uexp) hb
    have hz := hp.size hj' hm
    have hi₀ := hlo.trans hi
    refine ⟨i, hi₀, hi, hi', (hz.bern hi₀).up (by price), hz, ?_⟩
    exact (hp.eqn hj' hm).congr ((hz.packet.Lop_eq ..).mono fun h => h.symm)

lemma dew_base (hp : Feeds c.g p) (h : lo ≤ Uexp) : Dew c 0 (baseAt lo p) := by
  refine dew_sum hp le_rfl ?_
  evt [cut_top h] with hm
  intro j hj
  refine ⟨?_, (Nat.le_of_lt_succ (mem_range.mp hj)).trans hm⟩
  rw [cut, Real.rpow_zero]
  exact DSS.level_mono.le_iff_le.mp ((DSS.index_le le_rfl).trans (DSS.level_one j))

lemma dew (hp : Feeds c.g p) : Dew c 0 p.sum :=
  dew_base hp le_rfl

lemma dew_high (hp : Feeds c.g p) (h : 0 ≤ lo ∧ lo ≤ Uexp) :
    Dew c lo (p.sum - baseAt lo p) := by
  refine Mix.congr (dew_sum hp (s := range (Ktop+1) \ range (cut lo + 1))
    h.1 ?_) ?_
  · evt []
    simp only [mem_sdiff, mem_range]
    omega
  · evt [cut_top h.2] with hm
    exact sum_sdiff_eq_sub (range_mono (Nat.succ_le_succ hm))

lemma dew_normal (hc : Roll.Background c)
    (hx : Cost 1 1 .sup (-1) x) (hX : Cost 1 1 .sup 0 (Tay.Lop c.g c.g x))
    (hy : Dew c Iexp y) :
    Pass c.g (Tay.Qop c.g x y) := by
  refine hy.pass c.g (Tay.Qop c.g x) ?_
  rintro _ ⟨i, -, hi, hi', -, y, Y⟩
  refine normal hc hx y hX Y ?_
  obtain ⟨hu, hu', he, hI⟩ := threshold
  refine ⟨by price, hi', by price, by price, ?_⟩
  intro r hr hr' _
  price [surcharge_le (by price : r ≤ Uexp)]

/-! ## Polarization -/

lemma twice {g f : ℋ Met} (h : Pass g f) : Pass g ((2 : ℝ) • f) :=
  h.smul (N.const_bd _)

def sq (g x : Met) := Tay.Qop g x x

omit [Cut] [Run] in
lemma sq_add {g : Met} (h : Tay.SymVerts g) (x y : Met) :
    sq g (x+y) = sq g x + sq g y + (2 : ℝ) • Tay.Qop g x y := by
  simp only [sq, map_add, LinearMap.add_apply, h.Q_comm y x, two_smul ℝ]
  abel

omit [Cut] [Run] in
lemma cube_add {g : Met} (h : Tay.SymVerts g) (x y : Met) :
    Tay.Top g (x+y) (x+y) (x+y) =
      ((Tay.Top g x x x + (3 : ℝ) • Tay.Top g y x x) + (3 : ℝ) • Tay.Top g y y x) +
        Tay.Top g y y y := by
  simp only [map_add, LinearMap.add_apply, h.T_left x y, h.T_right _ x y]
  module

lemma pass_cube_diff (hc : Roll.Background c)
    (hx : Cost 0 Uexp .sup (-1) x)
    (hy : Cost 0 Uexp .sup (-1) y)
    (hd : Cost 0 Uexp .slice (-1.55) (y-x)) :
    Pass c.g (Tay.Top c.g y y y - Tay.Top c.g x x x) := by
  obtain ⟨hu, hu', hr, _⟩ := threshold
  refine (((directT hc hy hy hd (by price)).add
    (directT hc hx hy hd (by price))).add
    (directT hc hx hx hd (by price))).congr ?_
  evt [hc.sym_verts] with h
  simp only [map_sub, h.T_left y x, h.T_right _ y x]
  abel

end

/-! ## Field bounds -/

variable {J : ℋ Type} [∀ [Cur], Fintype J]
variable {s : ℋ (Scene J)} {p : ℋ Inlet} {x : ℋ (J → ℝ)}

local notation "A" => (s.A p x)
local notation "Z" => (s.Z p x)
local notation "H" => (s.H p x)
local notation "W" => (s.W p x)
local notation "V" => (s.V p x)
local notation "r★" => (s.rStar p x)

local notation "y" => (s.wave p x)
local notation "u" => (y+p.sum)
local notation "R" => (A+H+W)
local notation "F" => (Z+V)

omit [Cut] in
lemma high_tail {i a : ℝ} (ha : 0.56 ≤ a) (hi' : i ≤ 1)
    {w : ℋ Met} (h : Cost i i .sup (-1.5 - 0.5*i) w) :
    Cost 0 1 .sup (-1.78) (w - DSS.loPass (freq ^ a) w) := by
  have h₁ : Cost (max i a) i .sup (-1.5 - 0.5*i) (w - DSS.loPass (freq ^ a) w) :=
    Price.hiPass h (.const _) (.const _)
      (by evt []; exact Real.one_le_rpow one_lt_freq.le (by price)) (N.pow_mag a)
  rcases lt_or_ge i a with hi₀|hi₀
  · exact h₁.void (by price)
  · exact h₁.mono (by price) hi' (by price)

section
variable (hw : Scene.Win s x p)
include hw

lemma spray : Spray F := by
  simp only [Scene.Z, Scene.V, ← Finset.sum_add_distrib]
  refine Mix.sum highSet_card ?_
  intro k hk
  obtain ⟨_, l⟩ := Scene.high_exists hk
  exact ⟨_, l.lo, l.hi, ((hw.Z l).up (by price [l.lo])).add
    ((hw.V l).up (by unfold Dexp; price [l.lo, l.hi]))⟩

/-- For mixed term `HZ`: the part of F above the cutoff has just enough
extra decay. Here we can simply include all of V. -/
lemma high_tail_sum : Cost 0 1 .sup (-1.78) (F - r★) := by
  simp only [Scene.rStar, Scene.r, Scene.Z, Scene.V, map_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Cost.sum highSet_card ?_
  intro k hk
  obtain ⟨i, l⟩ := Scene.high_exists hk
  have h := hw.Z l
  have hm := l.hi
  have ha : 0.56 ≤ Iexp := by price [threshold]
  have hl : Cost i i .sup (-1.5 - 0.5*i) (lowI (s.Zk p x k)) :=
    (Price.loPass h (.const _) (.const _)
      (by evt []; exact Real.one_le_rpow one_lt_freq.le (by price)) (N.pow_mag Iexp)).band_mono
        le_rfl (min_le_left ..)
  have hv := hw.V l
  refine (((high_tail ha hm h).add (high_tail le_rfl hm hl)).add
    (hv.mono (by price [l.lo]) hm (by unfold Dexp; price))).congr ?_
  evt []
  unfold lowI
  abel

/-- Tail part of amplitude control; frequency lower bound for the cap. -/
public lemma wave_tail : Cost 0.46 1 .sup (-1.55) (s.wave p x - s.A p x) := by
  have hz := (spray hw).bare
  refine (((hz.up (by price)).add (hw.H.mono (by price) le_rfl (by price))).add
    (hw.W.mono (by price) le_rfl (by price))).congr ?_
  evt []
  unfold Scene.wave
  abel

lemma wave_sup : Cost 0 Uexp .sup (-1) y :=
  (((wave_tail hw).mono (by price) threshold.1.le (by price)).add
    (hw.A.band_mono zero_le_one threshold.1.le)).congr (by evt []; exact sub_add_cancel ..)

variable (hc : Roll.Background s.c) (hp : Feeds s.g p)

include hp in
lemma whole_sup : Cost 0 Uexp .sup (-1) u :=
  (wave_sup hw).add ((dew hp).bare.up (by price [threshold]))

include hc

/-! ## Cubic -/

local notation "L" => (Tay.Lop s.g s.g)
local notation "S" => (sq s.g)
local notation "Q" => (Tay.Qop s.g)
local notation "T" => (Tay.Top s.g)

include hp in
lemma cubic : Pass s.g (T u u u -
    (T A A A + (3 : ℝ) • T (base p) A A + (3 : ℝ) • T (base p) (base p) A)) := by
  obtain ⟨hu, -, hr, hI⟩ := threshold
  have hb : Dew s.c 0 (base p) := dew_base hp (by price)
  have hx := (hw.A.band_mono zero_le_one hu.le).add (hb.bare.up (by price))
  have hd : Cost 0 Uexp .slice (-1.55) (u - (A + base p)) := by
    refine (((wave_tail hw).toSlice.band_mono (by price) hu.le).add
      ((dew_high hp (lo := Iexp) (by price)).slice.up (by price))).congr ?_
    evt []
    unfold base
    abel
  refine ((pass_cube_diff hc hx (whole_sup hw hp) hd).add (hb.selfT hc)).congr ?_
  evt [hc.sym_verts] with h
  rw [cube_add h A]
  abel

/-! ## Quadratic

Group into hard waves R, spray F and inlet remainder. We pay for their
square minus the terms already in the wave equations. -/

include hp in
lemma inlet_cross : Pass s.g (Q (R+F) p.sum -
    (Q (base p) R + Q (baseAt 0.39 p) F)) := by
  obtain ⟨hu, hu', he, hi⟩ := threshold
  have hd := dew_high hp (lo := Iexp) (by price)
  have ha := dew_normal hc hw.A hw.LA hd
  have hr := directQ hc ((hw.H.up (by price)).add hw.W) hd.slice (by price)
  have hs := (spray hw).cross (dew_high hp (by price)) hc
  refine ((ha.add hr).add hs).congr ?_
  evt [hc.sym_verts] with h
  rw [h.Q_comm (base p), h.Q_comm (baseAt _ _) F]
  simp only [base, map_add, map_sub, LinearMap.add_apply]
  abel

-- Outer pairs AH and AV: after Wick the issue is the contraction.
-- For sub-hard V use the gain directly. Use D6 only for AV both hard.

variable [∀ [Cur], Nonempty J]
variable (hJ : Few N J) (hs : Scene.HS s p)
include hJ hs

lemma outer_H : Pass s.g (s.Q A H) := by
  have h := normal_contraction hc hJ hs.A hs.h1 hs.LA hs.Lh1.toSlab
    (meet_hard (by price [threshold]))
  exact (hw.outer_H.add h).congr (by evt []; exact sub_add_cancel ..)

lemma outer_V (hperk : Perk s p) : Pass s.g (s.Q A V) := by
  simp only [Scene.V, map_sum]
  refine Pass.sum highSet_card ?_
  intro k hk
  obtain ⟨i, l⟩ := Scene.high_exists hk
  have hi₀ := l.lo
  obtain ⟨hu, _, he, _⟩ := threshold
  have hd : Dexp = -1 + 3e-10 := rfl
  rcases l.hi.lt_or_eq with hi|rfl
  · refine normal hc hw.A (hw.V l).toSlice hw.LA (hw.LV l).toSlice.toSlab ?_
    refine ⟨by price, by price, by price, by price, ?_⟩
    intro r _ hr' hl
    have hr := hl hi
    price [surcharge_zero (by price : r ≤ 1)]
  · have h := normal_contraction hc hJ hs.A (hperk k l) hs.LA (hs.Lvk1 l).toSlab
      (meet_hard (by price))
    exact ((hw.outer_V l).add h).congr (by evt []; exact sub_add_cancel ..)

lemma hard : Pass s.g (S R - S A) := by
  obtain ⟨hu, hu', he, _⟩ := threshold
  have hHH := normal hc hw.H hw.H.toSlice hw.LH hw.LH.toSlice.toSlab (meet_hard (by price))
  have hWW := directQ hc hw.W hw.Wslice (by price)
  have hAH := outer_H hw hc hJ hs
  have hl : Cost 1 1 .sup 0 (L (A+H)) :=
    (hw.LA.add (hw.LH.up (by price))).congr (by evt []; rw [map_add])
  have hr := normal hc (hw.A.add (hw.H.up (by price))) hw.Wslice hl hw.LW.toSlab
    (meet_hard (by price))
  refine (((hHH.add (twice hAH)).add hWW).add (twice hr)).congr ?_
  evt [hc.sym_verts] with hv
  rw [sq_add hv, sq_add hv]
  unfold sq
  abel

variable (hperk : Perk s p)
include hperk

lemma mixed : Pass s.g (Q R F - (Q A Z + Q r★ H)) := by
  obtain ⟨hu, hu', he, _⟩ := threshold
  have hl := directQ hc hw.H (high_tail_sum hw).toSlice (by price)
  have hr := passQ_flip hc (directQ hc (spray hw).bare hw.Wslice (by price))
  refine (((outer_V hw hc hJ hs hperk).add hl).add hr).congr ?_
  evt [hc.sym_verts] with hv
  rw [map_sub, hv.Q_comm r★]
  simp only [map_add, LinearMap.add_apply]
  abel

include hp in
lemma quadratic :
    Pass s.g (S u - (S A + (2 : ℝ) • (Q A Z + Q r★ H +
      (Q (base p) R + Q (baseAt 0.39 p) F)))) := by
  have h := hard hw hc hJ hs
  have hf : Pass s.g (S F) := (spray hw).selfQ hc
  have he : Pass s.g (S p.sum) := (dew hp).selfQ hc
  have hh := twice ((mixed hw hc hJ hs hperk).add (inlet_cross hw hc hp))
  refine (((h.add hf).add he).add hh).congr ?_
  evt [hc.sym_verts] with hv
  rw [show y = R + F by unfold Scene.wave; abel, sq_add hv _ p.sum, sq_add hv R]
  simp only [two_smul ℝ]
  abel

end

/-! ## Assembling -/

/-- The residual with linear cap modeled by a mass. -/
public lemma pass_residual [∀ [Cur], Nonempty J] (hw : Scene.Win s x p)
    (hc : Roll.Background s.c) (hp : Feeds s.g p) (hJ : Few N J)
    (hs : Scene.HS s p) (hperk : Perk s p) :
    Pass s.g
      (Red.G s.c + Red.dG s.c p.cell + Tay.L s.g s.g y +
       (s.total - s.M) A + Tay.Q s.g u u + Tay.T s.g u u u) := by
  have err := (quadratic hw hc hp hJ hs hperk).add (cubic hw hc hp)
  have a := ((hw.eq_A.add hw.eq_Z).add hw.eq_H).add (hw.eq_W.add hw.eq_V)
  refine (a.add err).congr ?_
  have hw' := (wave_sup hw).packet
  have hu := (whole_sup hw hp).packet
  evt [hc.sym_verts, hw'.Lop_eq s.g s.g, hu.Qop_eq hu s.g, hu.Top_eq hu hu s.g]
    with h l q t
  -- Keep the common cubic and quadratic arguments u folded as we expand.
  simp only [← l, ← q, ← t]
  generalize u = uu
  simp only [Scene.Q, Scene.T, Scene.L, Scene.wave, sq, Scene.g, KOp, Qw, Lw, outer,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
  rw [h.Q_comm (s.r p x) A]
  simp only [map_add, map_sub, smul_add, smul_sub]
  abel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh
