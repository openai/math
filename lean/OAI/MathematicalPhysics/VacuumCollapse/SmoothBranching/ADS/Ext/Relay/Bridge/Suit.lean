module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Cistern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Gauge

/-!
# Through a casement

Single-year utilities for poses in a bridge chart.
In particular this puts the clearance calculations at the gates in
the context of our tracks and launches. No mention of score, depth
or paint in applications is needed for using these.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KLinear

open Ultra Set ZoomCalc

open Zinc Silo

variable [Request] [Design] [Forecast] [Block] [Grain] [Zoom]

/-! ## Size assumptions -/

structure Tiny (h : Hall K) : Prop where
  arith : (2:K) ^ (2 ^ 256 : ℕ) ≤ p⁻¹
  pp : p ≤ 1 / 10 ^ 4096
  d_pos : 0 < h.d
  d_tiny : h.d ≤ p ^ (10 ^ 1024 : ℕ)
  s_lo : h.d ^ s 400 ≤ h.s
  s_hi : h.s ≤ h.d ^ s 399
  h_eq : h.h = h.d ^ s 400
  m_eq : h.m = h.d ^ s 800

section Size
omit [Forecast]

omit [Request] [Design] [Block] in
lemma p_pos : 0 < (p:K) := by unfold p; klinear [Grain.pos]

omit [Request] [Design] [Block] in
lemma p_small : p ≤ (1e-20:K) := board.scale.1

namespace Tiny
variable {h : Hall K} (t : Tiny h)
include t

set_option exponentiation.threshold 1024 in
lemma d_pow (n : ℕ) (hn : n ≤ 10 ^ 100 := by decide) : h.d ≤ p ^ n :=
  t.d_tiny.trans (pow_le_pow_of_le_one p_pos.le (p_small.trans (by norm_num))
    (hn.trans (Nat.pow_le_pow_right (by decide) (by decide))))

lemma d_p : h.d ≤ p := by simpa using t.d_pow 1

lemma d_small : h.d ≤ 1e-20 :=
  t.d_p.trans p_small

lemma d_one : h.d ≤ 1 := t.d_small.trans (by norm_num)

lemma d_slot (n : ℕ) (hn : 0 < n) : h.d ^ n ≤ h.d :=
  pow_le_of_le_one t.d_pos.le t.d_one hn.ne'

lemma s_pos : 0 < h.s := (pow_pos t.d_pos _).trans_le t.s_lo

lemma s_d : h.s ≤ h.d := t.s_hi.trans (t.d_slot _ (ADS.s_pos (by decide)))

lemma s_one : h.s ≤ 1 := t.s_d.trans t.d_one

lemma stripe_pos : 0 < stripe h := pow_pos t.d_pos _

lemma stripe_small : stripe h ≤ 1e-20 :=
  (t.d_slot (s 621) (ADS.s_pos (by decide))).trans t.d_small

end Tiny
end Size

/-! ## A year -/

section

variable [Aperture] [Vista] [Bell] [Rider]
  [Geod.RoundTheory] [Margin]
  [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Province.Trust] [Shelf]
  [AlmanacTables] [Desk] [Calendar]

lemma tiny {v : Province} (hv : v.OK) : Tiny v.hall := by
  have t := hv.depot.toPantry
  refine ⟨?_, ?_, t.d_pos, hv.margin.trans ?_, ?_, ?_, ?_, ?_⟩
  · have a := (K.real_strictMono.monotone Shelf.arithmetic)
    rwa [map_pow,map_inv₀,map_ofNat] at a
  · have a := (K.real_strictMono.monotone Shelf.p)
    rwa [map_div₀,map_pow,map_one,map_ofNat] at a
  · have a := (K.real_strictMono.monotone Shelf.ceiling)
    rwa [map_pow] at a
  · rw [t.s_eq, ← t.pow_d]
    exact season.anti (show T.sVal ≤ _ by eprice [])
  · rw [t.s_eq, ← t.pow_d]
    exact season.anti (show _ ≤ T.sVal by eprice [])
  · rw [t.h_eq, ← t.pow_d]
  · rw [t.m_eq, t.d_eq]
    rfl
end

variable [Tube]

structure Locale (b : Brochure) : Prop where
  tiny : Tiny b.hall
  curves : ∃ g : Gate, rail b = g.rail
  shape (i e v) : (plate i).Shape (Wing.sign e) (b.hall.d ^ s 280) (run i b e v)
  start {i q} : q ∈ (plate i).slab 0 → q 3 = 0 → ∀ e v,
    run i b e v q 3 = Wing.sign e * K.real (plate i).lat

namespace Locale
variable {b : Brochure} (l : Locale b) {i : Track} {e : Bool} {v : K} {q : KV 4}

/-- The gate data inlining the rail itself. -/
def dowel : Gate where
  rail := rail b
  lifts := l.curves.choose_spec ▸ l.curves.choose.lifts
  hol := l.curves.choose_spec ▸ l.curves.choose.hol
  deriv := l.curves.choose_spec ▸ l.curves.choose.deriv
  box := l.curves.choose_spec ▸ l.curves.choose.box
  low := l.curves.choose_spec ▸ l.curves.choose.low
  mid := l.curves.choose_spec ▸ l.curves.choose.mid
  tall := l.curves.choose_spec ▸ l.curves.choose.tall

include l

lemma gate_eq (i e v q) :
    gate i b e v q = sill i l.dowel (run i b e v q 2) (Wing.sign e * run i b e v q 3) /
      stripe b.hall :=
  rfl

lemma sill_nonneg (a : 0 ≤ gate i b e v q) :
    0 ≤ sill i l.dowel (run i b e v q 2) (Wing.sign e * run i b e v q 3) := by
  rwa [l.gate_eq, le_div_iff₀ l.tiny.stripe_pos, zero_mul] at a

lemma berth (a : q ∈ (plate i).slab 0) (h : board.viable i (q 2)) (e v) :
    board.Berth i (run i b e v q 2) (Wing.sign e * run i b e v q 3) :=
  Board.berth (l.shape ..) a h

lemma on (a : q ∈ (plate i).slab 0) (h : board.viable i (q 2))
    (j : 0 ≤ gate i b e v q) :
    let x := run i b e v q
    q ∈ (plate i).slab 0.004 ∧ |x 3| < 0.93 ∧ x 2 ∈ Icc 0.021 0.2401 ∧
    (i ≠ 0 → 0.47 ≤ Wing.sign e * x 3 ∧ x 2 ≤ 0.212) := by
  have g := l.sill_nonneg j
  have w := l.berth a h e v
  obtain ⟨t,r,_⟩ := w.on _ ((show (-1e-5:K) ≤ 0 by norm_num).trans g)
  rw [abs_mul,(l.shape i e v).sign_abs,one_mul] at t
  refine ⟨⟨board.width i h, ((l.shape i e v).aff_bounds a (t.trans (by norm_num))).trans
    (by norm_num)⟩,t,⟨r,?_⟩,?_⟩
  · exact w.cap.trans (by norm_num)
  · intro hi
    rw [sill, ite_eq_right hi] at g
    exact ⟨by klinear [g],w.bound (by klinear [g])⟩

section

open Plate
variable [ArcTheory] [IntegrationTheory]

def path (e : Bool) (v : K) (h : board.viable i (q 2)) : board.Path i :=
  Board.passage (l.shape i e v) h (by
    rw [l.start (atTime_mem (board.width₀ i h) (board.ready i).range_zero) rfl]
    rw [show (plate i).lat = Board.launch i from rfl]
    cases e <;> simp [Wing.sign]
  )

lemma depth (h : board.viable i (q 2)) (e v t) :
    (l.path e v h).depth l.dowel t =
      gate i b e v (Plate.atTime q t) * stripe b.hall := by
  rw [l.gate_eq, div_mul_cancel₀ _ l.tiny.stripe_pos.ne']
  rfl

lemma center (h : board.viable i (q 2)) (e v)
    (a : |q 3| ≤ 0.01) :
    q ∈ (plate i).slab 0 ∧ 1e8 ≤ gate i b e v q := by
  have r : q 3 ∈ (plate i).range 0 := by
    have w := (show (plate i).Ready from board.ready i).startK
    klinear (expand := [Plate.range]) [w,a]
  have d := (l.path e v h).center l.dowel r a
  rw [l.depth, atTime_self] at d
  refine ⟨slab_iff.mpr ⟨board.width₀ i h, r⟩,
    le_of_mul_le_mul_right ?_ l.tiny.stripe_pos⟩
  klinear [d,l.tiny.stripe_small]

lemma shave (h : board.viable i (q 2))
    (s : q ∈ (plate i).slab 0) (e v) {t : K} (a : t ∈ uIcc 0 (q 3)) :
    Plate.atTime q t ∈ (plate i).slab 0 ∧
    min 1e8 (gate i b e v q) ≤ gate i b e v (Plate.atTime q t) := by
  have d := (l.path e v h).prefix_depth l.dowel (slab_iff.mp s).2 a
  rw [l.depth,l.depth,atTime_self] at d
  refine ⟨atTime_mem (slab_iff.mp s).1
    (uIcc_subset_Icc (board.ready i).range_zero (slab_iff.mp s).2 a),
    le_of_mul_le_mul_right ?_ l.tiny.stripe_pos⟩
  refine le_trans (le_min ((mul_le_mul_of_nonneg_right (min_le_left ..)
    l.tiny.stripe_pos.le).trans ?_) (mul_le_mul_of_nonneg_right (min_le_right ..)
    l.tiny.stripe_pos.le)) d
  klinear [l.tiny.stripe_small]

lemma witness (h : board.viable i (q 2)) (e v)
    {z : K} (a : |z| ≤ 1e8) :
    (∃ t ∈ (plate i).range 0, 0 ≤ t ∧ gate i b e v (Plate.atTime q t) = z) ∧
    (∃ t ∈ (plate i).range 0, t ≤ 0 ∧ gate i b e v (Plate.atTime q t) = z) := by
  have d : |z * stripe b.hall| ≤ 1e-5 := by
    rw [abs_mul,abs_of_pos l.tiny.stripe_pos]
    refine (mul_le_mul_of_nonneg_right a l.tiny.stripe_pos.le).trans ?_
    klinear [l.tiny.stripe_small]
  simpa only [l.depth,mul_left_inj' l.tiny.stripe_pos.ne'] using
    (l.path e v h).witness l.dowel d

end

end Locale

/-! ## Putting a locale together -/

section
variable [Desk] [Calendar] [AlmanacTables]

lemma locale_of {a : Stagebill} (t : Tiny a.b.hall)
    (m : Arch.Markers a)
    {w : ℝ} (g : ∀ i, Lantern.Glows (stick i) a.b w) : Locale a.b where
  tiny := t
  shape i := (g i).shape
  start := by
    intro i q s h e v
    exact congrFun ((g i).start s h e v) 3
  curves := by
    exact ⟨{
      rail := rail a.b
      lifts := ⟨_,m.hook⟩
      hol := fun h => ⟨_,(m.curb _ h).1⟩
      deriv := fun h => (m.curb _ h).2.slope
      box := fun h => (m.curb _ h).2.value
      low := fun h => (m.curb _ (by klinear (expand := [Arch.curbY]) [h])).2.low h.2
      mid := fun h => (m.curb _ (by klinear (expand := [Arch.curbY]) [h])).2.mid h.2
      tall := fun h => (m.curb _ (by klinear (expand := [Arch.curbY]) [h])).2.high h.1
    },rfl⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
