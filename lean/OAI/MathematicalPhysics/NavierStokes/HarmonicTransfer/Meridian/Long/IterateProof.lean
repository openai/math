module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Seed
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Turns.ExpansionAndMaterialJets
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.Param
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DiskBasic
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.MVT


open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Meridian.Long

open Analysis.AsymptoticField

namespace Turns
open Set Filter
open scoped FastCol Topology
open Transit (stage₀ tick prev)

variable [Scale] {F : Plane → Plane} {G : 𝓡 → Plane → Plane} {i j : 𝓡}

/-! ## An approximate potential -/

lemma intervalIntegral_period_cInt {f : 𝓡 → 𝓡} (hf : NearlyInternal f)
    (per : Function.Periodic f 1) {k} (hk : k ∈ cInt) :
    intervalIntegral 0 k f = k * intervalIntegral 0 1 f := by
  have step y : intervalIntegral 0 (y + 1) f = intervalIntegral 0 y f + intervalIntegral 0 1 f := by
    rw [← intervalIntegral_period hf per y,
      hf.intervalIntegral_adjacent ordConnected_univ trivial trivial trivial]
  simpa using shift_cInt (ni_intervalIntegral_right hf 0) step hk 0

lemma deck₁ : Deck (1, 0) := ⟨one_mem _, zero_mem _⟩
lemma deck₂ : Deck (0, 1) := ⟨zero_mem _, one_mem _⟩

/-- A periodic 1-form `u ↦ wedge u V` with cheap curl. -/
structure Mild (V : Plane → Plane) : Prop where
  reg : Regular V
  periodic : LatticePeriodic V
  curl (x) : div2 V x ≼ₚ 1

/-- Integrate along left edge, then horizontally. -/
abbrev P (V : Plane → Plane) := Disk.streamPot V 0

lemma origin (V : Plane → Plane) : P V 0 = 0 := by simp [P, Disk.streamPot]

lemma pot_ni {V : 𝓡 → Plane → Plane}
    (n : NearlyInternalOn (fun p : 𝓡 × Plane => V p.1 p.2) (stages ×ˢ univ)) :
    NearlyInternalOn (fun p : 𝓡 × Plane => P (V p.1) p.2) (stages ×ˢ univ) := by
  unfold P Disk.streamPot
  refine NearlyInternalOn.add ?_ ?_
  · refine NearlyInternalOn.ci (F := fun (p : 𝓡 × Plane) t => -(V p.1 (0, t)).1)
      ?_ (.const 0) NearlyInternalOn.id.snd.snd
    exact n.fst.neg.comp (NearlyInternalOn.id.fst.fst.prod
      ((NearlyInternalOn.const 0).prod NearlyInternalOn.id.snd))
      (fun _ h => ⟨h.1.1, trivial⟩)
  · refine NearlyInternalOn.ci (F := fun (p : 𝓡 × Plane) t => (V p.1 (t, p.2.2)).2)
      ?_ (.const 0) NearlyInternalOn.id.snd.fst
    exact n.snd.comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd.snd))
      (fun _ h => ⟨h.1.1, trivial⟩)

lemma small_increment {f : Plane → 𝓡} (r : Regular f)
    (d : ∀ y, Limited y → ∀ u, Limited u → fderiv 𝓡 f y u ≼ₚ 1)
    {x} (hx : Limited x) : f x - f 0 ≼ₚ 1 := by
  obtain ⟨t, ht, e⟩ := exists_cmag_line (x := 0) (y := x) r.ni
    (fun _ _ => (r.regAt univ_mem).diff) (fun _ _ => trivial)
  rw [sub_zero, zero_add] at e
  have h := limited_zero.uIcc limited_one (Icc_subset_uIcc ht)
  ptrop [e, d _ (h.smul hx) _ hx]

namespace Mild
variable {V : Plane → Plane} (v : Mild V)
include v

lemma pot_regular : Regular (P V) :=
  (RegularOn.ci (f := fun (_ : Plane) t => -(V (0, t)).1)
    (v.reg.fst.neg.after ((RegularOn.const 0).prod RegularOn.id.snd))
    (.const 0) RegularOn.id.snd (.of_isOpen isOpen_univ) uniqueDiffOn_univ).add
  (RegularOn.ci (f := fun (x : Plane) t => (V (t, x.2)).2)
    (v.reg.snd.after (RegularOn.id.snd.prod RegularOn.id.fst.snd))
    (.const 0) RegularOn.id.fst (.of_isOpen isOpen_univ) uniqueDiffOn_univ)

lemma deck {d} (hd : Deck d) :
    P V d = d.1 * P V (1, 0) + d.2 * P V (0, 1) := by
  rcases d with ⟨x, y⟩
  have e t : V (t, y) = V (t, 0) := by
    simpa using v.periodic (0, y) ⟨zero_mem _, hd.2⟩ (t, 0)
  simp only [P, Disk.streamPot, e, intervalIntegral_same, zero_add, add_zero]
  rw [add_comm]
  refine congrArg₂ (· + ·)
    (intervalIntegral_period_cInt (v.reg.ni.snd.after (NearlyInternalOn.id.prod (.const 0))) ?_ hd.1)
    (intervalIntegral_period_cInt
      (v.reg.ni.fst.neg.after ((NearlyInternalOn.const 0).prod .id)) ?_ hd.2)
  · exact fun t => by simpa using congrArg Prod.snd (v.periodic _ deck₁ (t, 0))
  · exact fun t => by simpa using congrArg (fun z => -z.1) (v.periodic _ deck₂ (0, t))

lemma cost {z u} (hz : Limited z) (hu : Limited u) :
    fderiv 𝓡 (P V) z u - wedge u (V z) ≼ₚ 1 := by
  obtain ⟨y, -, e⟩ := Disk.streamPot_error (v.reg.mono (subset_univ _))
    (v.pot_regular.mono (subset_univ _)) limited_zero hz
  rw [← wedge_ham, sub_eq_iff_eq_add.mp e, wedge_add_right,
    ← sub_sub, sub_right_comm, sub_self]
  ptrop [v.curl y, hu, hz]

-- Potentials on both sides of one step differ by an approximate constant.
lemma compare_pull {W : Plane → Plane} (w : Mild W)
    {F : Plane → Plane} (r : Regular F)
    (b : ∀ x, Limited x → Limited (F x))
    (d : ∀ x u, Limited u → Limited (fderiv 𝓡 F x u))
    (e : ∀ x u, wedge u (V x) = wedge (fderiv 𝓡 F x u) (W (F x)))
    {x} (hx : Limited x) : P V x - P W (F x) + P W (F 0) ≼ₚ 1 := by
  rw [← sub_neg_eq_add, show -P W (F 0) = P V 0 - P W (F 0) by rw [origin, zero_sub]]
  refine small_increment (v.pot_regular.sub (w.pot_regular.after r)) (fun y hy u hu => ?_) hx
  rw [fderiv_fun_sub (v.pot_regular.regAt univ_mem).diff
      ((w.pot_regular.after r).regAt univ_mem).diff,
    fderiv_fun_comp _ (w.pot_regular.regAt univ_mem).diff (r.regAt univ_mem).diff,
    sub_apply, ContinuousLinearMap.comp_apply,
    ← sub_sub_sub_cancel_right _ _ (wedge u (V y))]
  have c := w.cost (b y hy) (d y u hu)
  rw [← e] at c
  ptrop [v.cost hy hu, c]

lemma period {x d} (hd : Deck d) (ld : Limited d) (hx : Limited x) :
    P V x - P V (x + d) + P V d ≼ₚ 1 := by
  simpa using v.compare_pull v (RegularOn.id.add (.const d)) (fun _ h => h.add ld)
    (fun _ _ h => by simpa using h)
    (fun y u => by simp [v.periodic d hd y]) hx

-- Compare the integral with the potential along a short arc on the seed.
lemma seed_arc {w} (h : Shoot w)
    {r : 𝓡 → 𝓡} (n : NearlyInternal r)
    (eq : ∀ s, wedge (deriv w s) (V (w s)) = r s)
    (x) (hx : Limited x) :
    P V (w x) - intervalIntegral 0 x r - P V (w 0) ≼ₚ 1 := by
  have s := (v.pot_regular.after h.reg).ni.sub (ni_intervalIntegral_right n 0)
  obtain ⟨y, hy, e⟩ := (s.mono (subset_univ (uIcc 0 x))).mvt
    (f' := fun t => fderiv 𝓡 (P V) (w t) (deriv w t) - r t)
    fun t _ => ((v.pot_regular.regAt univ_mem).diff.hasFDerivAt.comp_hasDerivAt t
      (h.reg.regAt univ_mem).diff.hasDerivAt).sub (hasDerivAt_intervalIntegral n 0 t)
  have l := h.limited (limited_zero.uIcc hx hy)
  have d : Limited (deriv w y) := by
    change Limited (speed w y, (deriv w y).2)
    exact (h.rate y).limited.prod (by ptrop [h.tilt y])
  rw [intervalIntegral_same, sub_zero, ← eq] at e
  rw [e]
  ptrop [v.cost l d, hx]

end Mild

/-! ## Two discrete maximum principles -/

-- Split cat into two shears: nextB = 10*a + b; nextA = 10*nextB + a.
lemma absorbed {x y z : 𝓡} (hy : |y| ≤ |x|) (hz : |z| ≤ |x|)
    (h : z - (10 * x + y) ≼ₚ 1) : x ≼ₚ 1 := by
  rw [add_comm, sub_add_eq_sub_sub] at h
  have e : |x| ≤ |z - y - 10 * x| := by
    have b := abs_sub (z - y) (z - y - 10 * x)
    rw [sub_sub_cancel, abs_mul] at b
    norm_num at b
    linarith only [b, abs_sub z y, hy, hz, abs_nonneg x]
  ptrop [e, h]

-- Cat-map orbit modulo cheap errors: bound all components using
-- the left endpoint of the b component and right endpoint of a.
lemma maximum_split (hj : j ∈ stages)
    {a b : 𝓡 → 𝓡} (na : NearlyInternalOn a stages) (nb : NearlyInternalOn b stages)
    (left : b 0 ≼ₚ 1) (right : a j ≼ₚ 1)
    (step : ∀ t ∈ stages,
      a (t + 1) - (10 * b (t + 1) + a t) ≼ₚ 1 ∧ b (t + 1) - (10 * a t + b t) ≼ₚ 1)
    (hi : i ∈ irange 0 j) :
    a i ≼ₚ 1 ∧ b i ≼ₚ 1 := by
  let m t := max |a t| |b t|
  have n : NearlyInternalOn m (irange 0 j) := (na.abs.max nb.abs).mono (prev hj)
  obtain ⟨t, ht, h⟩ := kSet_irange.exists_isMaxOn ⟨_, hi⟩ n
  have A x (hx : x ∈ irange 0 j) : |a x| ≤ m t := le_trans (le_max_left ..) (h hx)
  have B x (hx : x ∈ irange 0 j) : |b x| ≤ m t := le_trans (le_max_right ..) (h hx)
  suffices m t ≼ₚ 1 from ⟨by ptrop [this, A i hi], by ptrop [this, B i hi]⟩
  rcases (show m t = |a t| ∨ m t = |b t| from max_choice ..) with e | e
  · rw [e] at A B ⊢
    suffices a t ≼ₚ 1 from by ptrop [this]
    rcases ht.2.2.eq_or_lt with rfl | lt
    · exact right
    have nxt := irange_succ ((mem_irange_sub_one hj.2).mpr ⟨ht.1, ht.2.1, lt⟩)
    exact absorbed (B _ ht) (B _ nxt) (step t (prev hj ht)).2
  · rw [e] at A B ⊢
    suffices b t ≼ₚ 1 from by ptrop [this]
    rcases ht.2.1.eq_or_lt with eq | lt
    · rwa [← eq]
    have pre := irange_here (irange_pred (zero_mem _) ht lt)
    have h := step _ (prev hj pre)
    rw [sub_add_cancel] at h
    exact absorbed (A _ pre) (A _ ht) h.1

-- A family of values kept cheap via a backward chain of comparisons
-- allowing a cheap error per step. No NI selection of points needed.
lemma maximum_box (hj : j ∈ stages) {B : Set Plane} (kb : KSet B)
    {p : 𝓡 → Plane → 𝓡}
    (n : NearlyInternalOn (fun z : 𝓡 × Plane => p z.1 z.2) (stages ×ˢ univ))
    (init : ∀ x ∈ B, p 0 x ≼ₚ 1)
    (step : ∀ t ∈ irange 0 j, ∀ x ∈ B, ∃ y ∈ B, p (t + 1) x - p t y ≼ₚ 1)
    {z} (hz : z ∈ B) : p j z ≼ₚ 1 := by
  -- Multiply by a tiny factor; penalize later values so that
  -- the maximum must occur at zero.
  have pos : 0 < j + 1 := add_pos_of_nonneg_of_pos hj.1.2 zero_lt_one
  rw [← one_mul (1 : 𝓡)]
  refine dual pos (by ptrop [time hj]) (fun δ hδ => ?_)
  rw [mul_one] at hδ
  let S := irange 0 j ×ˢ B
  have endpt : (j, z) ∈ S := ⟨(span_zero hj).right, hz⟩
  have nf : NearlyInternalOn (fun x : 𝓡 × Plane => δ * p x.1 x.2 - x.1) S :=
    (((NearlyInternalOn.const δ).mul n).sub NearlyInternalOn.id.fst).mono
      (prod_mono (prev hj) (subset_univ _))
  obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, m⟩ := (kSet_irange.prod kb).exists_isMaxOn ⟨_, endpt⟩ nf
  change t ∈ _ at ht
  have max s (hs : s ∈ irange 0 j) y (hy : y ∈ B) :
      δ * p s y - s ≤ δ * p t x - t := m (show (s, y) ∈ S from ⟨hs, hy⟩)
  rcases ht.2.1.eq_or_lt with rfl | h
  · rw [← sub_le_iff_le_add']
    exact (max j endpt.1 z hz).trans
      (show _ ≤ 1 by rw [sub_zero]; ctrop (mode := polylog) [init x hx, hδ])
  have pre := irange_here (irange_pred (zero_mem _) ht h)
  obtain ⟨y, hy, e⟩ := step _ pre x hx
  rw [sub_add_cancel] at e
  have c := max _ pre y hy
  rw [← sub_nonneg, sub_sub_sub_comm, ← mul_sub, sub_sub_cancel, sub_nonneg] at c
  exfalso
  ctrop (mode := polylog) [c, e, hδ]

/-! ## Evolution of a 1-form by pullback -/

structure Transport (F : Plane → Plane) (V : 𝓡 → Plane → Plane) : Prop where
  ni : NearlyInternalOn (fun p : 𝓡 × Plane => V p.1 p.2) (stages ×ˢ univ)
  mild {i : 𝓡} : i ∈ stages → Mild (V i)
  pull {i : 𝓡} (hi : i ∈ stages) (x u) :
    wedge u (V (i + 1) x) = wedge (fderiv 𝓡 F x u) (V i (F x))
  init (x) : cmag (V 0 x) ≼ₚ 1

lemma Motion.limited (g : Motion F G) {x} (hx : Limited x) : Limited (F x) := by
  have h := regular_lip g.reg g.deriv_bound x 0
  rw [fixed_zero g.toRide, sub_zero, sub_zero] at h
  ptrop [h, hx, amp.limited]

namespace Transport

variable {V : 𝓡 → Plane → Plane} (s : Transport F V) (g : Motion F G)
include s

lemma initial {x} (hx : Limited x) : P (V 0) x ≼ₚ 1 := by
  have m := s.mild stage₀
  suffices P (V 0) x - P (V 0) 0 ≼ₚ 1 by simpa [origin]
  refine small_increment m.pot_regular (fun y hy u hu => ?_) hx
  have w : wedge u (V 0 y) ≼ₚ 1 := by unfold wedge; ptrop [s.init y, hu]
  ptrop [w, m.cost hy hu]

include g

lemma cocycle (hi : i ∈ stages) {x} (hx : Limited x) :
    P (V (i + 1)) x - P (V i) (F x) ≼ₚ 1 := by
  simpa [fixed_zero g.toRide, origin] using
    (s.mild (tick hi)).compare_pull (s.mild hi) g.reg (fun _ => g.limited)
      (fun y u hu => by ptrop [hu, g.deriv_bound y u, amp.limited])
      (s.pull hi) hx

variable (hj : j ∈ stages) (last : P (V j) (1, 0) ≼ₚ 1)
include hj last

-- The two periods follow the cat-map recurrence. We access the two
-- shears directly by testing the cocycle relation on two decks:
-- (1,-10) ↦ (1,0) and (0,1) ↦ (10,1).
lemma period_bounds (hi : i ∈ irange 0 j) :
    P (V i) (1, 0) ≼ₚ 1 ∧ P (V i) (0, 1) ≼ₚ 1 := by
  have n d : NearlyInternalOn (fun i => P (V i) d) stages :=
    (pot_ni (V := V) s.ni).comp (f := fun i => (i, d)) (NearlyInternalOn.id.prod (.const d))
      (fun _ h => ⟨h, trivial⟩)
  refine maximum_split hj (n (1, 0)) (n (0, 1)) (s.initial (by ptrop)) last (fun t ht => ?_) hi
  constructor
  · let d : Plane := (1, -10)
    have hd : Deck d := ⟨one_mem _, neg_mem (ofNat_mem _ _)⟩
    have e := s.cocycle g ht (x := d) (by unfold d; ptrop)
    have cat : cat 1 d = (1, 0) := by norm_num [cat_one, d]
    rw [g.center (show Center d from hd.add hd), cat, (s.mild (tick ht)).deck hd] at e
    rw [sub_add_eq_sub_sub]
    simpa [d, sub_eq_add_neg] using e
  · have e := s.cocycle g ht (x := (0, 1)) (by ptrop)
    rw [g.center (show Center (0, 1) from deck₂.add deck₂),
      (s.mild ht).deck (cat_deck clock_one (one_mem _) deck₂), cat_one] at e
    simpa using e

-- Reduce the comparison point F x back into the box, using period bounds.
lemma bounded {z} (hz : Limited z) : P (V j) z ≼ₚ 1 := by
  let B := {x : Plane | cmag x ≤ max (cmag z) 1}
  have kb : KSet B := by simpa only [sub_zero] using kSet_cmag_ball (0 : Plane) (max (cmag z) 1)
  have lim x (h : x ∈ B) : Limited x := by
    change cmag x ≤ max (cmag z) 1 at h
    ptrop [h, hz]
  refine maximum_box hj kb (p := fun t => P (V t)) (pot_ni (V := V) s.ni)
    (fun x h => s.initial (lim x h))
    (fun t ht x h => ?_) (le_max_left ..)
  obtain ⟨d, hd, near⟩ := deck_reduce (F x)
  let y := F x - d
  have hy : y ∈ B := near.trans (le_max_of_le_right (by norm_num))
  refine ⟨y, hy, ?_⟩
  have ld : Limited d := (sub_sub_cancel (F x) d) ▸ (g.limited (lim x h)).sub (lim y hy)
  have next := s.cocycle g (prev hj ht) (lim x h)
  have m := s.mild (prev hj ht)
  have e := m.period hd ld (lim y hy)
  rw [show y + d = F x from sub_add_cancel _ _, m.deck hd] at e
  obtain ⟨a, b⟩ := s.period_bounds g hj last ht
  have pd : P (V t) y - P (V t) (F x) ≼ₚ 1 := by ptrop [ld, e, a, b]
  rw [← sub_sub_sub_cancel_right _ _ (P (V t) (F x))]
  ptrop [next, pd]

end Transport

/-! ## Discrepancy -/

section

variable {w : 𝓡 → Plane} {f : Plane → 𝓡}

lemma arcs {V : 𝓡 → Plane → Plane}
    (v : Transport F V) (g : Motion F G) (h : Shoot w) (hj : j ∈ stages)
    {r : 𝓡 → 𝓡}
    (zero : intervalIntegral 0 1 r = 0) (eq : ∀ s, wedge (deriv w s) (V j (w s)) = r s)
    (s t) :
    intervalIntegral s t r ≼ₚ 1 := by
  have m := v.mild hj
  have l := h.limited limited_zero

  have n : NearlyInternal r := by
    rw [← funext eq]
    have a : NearlyInternal (deriv w) := deriv_as_dirDerivWithin w ▸ (h.reg.cd uniqueDiffOn_univ 1).ni
    have b := (m.reg.after h.reg).ni
    exact (a.fst.mul b.snd).sub (a.snd.mul b.fst)
  have period : Function.Periodic r 1 := fun s => by
    rw [← eq, ← eq, h.circuit, m.periodic _ deck₁, ← deriv_comp_add_const,
      funext h.circuit, deriv_add_const]

  have test := m.seed_arc h n eq

  -- One circuit supplies the terminal horizontal period.
  have last : P (V j) (1, 0) ≼ₚ 1 := by
    have k := test 1 limited_one
    have e := h.circuit 0
    rw [zero_add] at e
    rw [zero, sub_zero, e, ← neg_sub] at k
    ptrop [k, m.period deck₁ (by ptrop) l]
  -- So potential is cheap; the same test then bounds every short integral.
  have arc (x) (hx : Limited x) : intervalIntegral 0 x r ≼ₚ 1 := by
    ptrop [test x hx, v.bounded g hj last l, v.bounded g hj last (h.limited hx)]
  have all x : intervalIntegral 0 x r ≼ₚ 1 := by
    obtain ⟨y, hy, e⟩ := exists_Ico_period (ni_intervalIntegral_right n 0)
      (intervalIntegral_right_periodic n period zero _) zero_lt_one 0 x
    rw [e]
    rw [zero_add] at hy
    exact arc y (limited_zero.uIcc limited_one (Icc_subset_uIcc ⟨hy.1, hy.2.le⟩))
  rw [← n.intervalIntegral_sub_intervalIntegral (a := 0) ordConnected_univ trivial trivial trivial]
  ptrop [all t, all s]

/-- Pullback of f dx by the iterate. -/
def pull (G : 𝓡 → Plane → Plane) (f : Plane → 𝓡) (i : 𝓡) (x : Plane) : Plane :=
  (-(f (G i x) * (fderiv 𝓡 (G i) x (0, 1)).1),
     f (G i x) * (fderiv 𝓡 (G i) x (1, 0)).1)

lemma wedge_pull (x u) :
    wedge u (pull G f i x) = f (G i x) * (fderiv 𝓡 (G i) x u).1 := by
  rw [plane_apply _ u]
  simp [pull, wedge]
  ring

namespace Motion
variable (g : Motion F G) (hf : Observable f)
include g hf

lemma transport_pull : Transport F (pull G f) := by
  have n := hf.reg.ni.after g.ni
  refine ⟨(n.mul (g.ni_d (0, 1)).fst).neg.prod (n.mul (g.ni_d (1, 0)).fst), ?_, ?_, ?_⟩
  · intro i hi
    have r := hf.reg.after (g.slice hi)
    have d u : Regular (fun x => fderiv 𝓡 (G i) x u) := by
      simp_rw [← dirDerivWithin_univ]
      exact (g.slice hi).cd uniqueDiffOn_univ u
    refine ⟨(r.mul (d (0, 1)).fst).neg.prod (r.mul (d (1, 0)).fst), ?_, ?_⟩
    · intro d hd x
      rw [pull, pull, g.periodic_d hi d hd, g.deck_G hi x hd,
        hf.periodic _ (cat_deck (time hi) hi.2 hd)]
    · have e x u : wedge u (pull G f i x) = wedge (fderiv 𝓡 (G i) x u) (vec 0 f (G i x)) := by
        rw [wedge_pull]; simp [wedge, vec, mul_comm]
      intro x
      rw [g.div_map hi (vec_regular _ hf.reg) e, div_vec _ hf.reg]
      exact hf.curl _
  · intro i hi x u
    rw [wedge_pull, wedge_pull, g.backward_step hi,
      fderiv_comp _ (g.diff hi _) (g.diff_F _)]
    rfl
  · intro x
    simp [pull, g.zero]
    ptrop [hf.bound x]

end Motion

end

/-! ## Conclusion of iteration argument -/

lemma length (hi : i ∈ stages) :
    Like (cat i (1, 0)).1 (advance i) := by
  have m : (1 : 𝓡) ≤ advance i :=
    advance_zero ▸ advance_mono (time hi) hi.1.2
  have e : (cat i (1, 0)).1 =
      advance i * eu.1^2 + (advance i)⁻¹ * ev.1^2 := by
    rw [cat, stretch_apply, u_eq_dot, v_eq_dot]
    simp [dot]; ring
  have fat : 1 ≼ₐ eu.1 := by
    simp [eu]
    unfold tilt
    ptrop
  rw [e]
  constructor
  · ptrop [m, rad_eu, rad_ev]
  · have p := advance_pos (time hi)
    ptrop [p, fat]

variable {w : 𝓡 → Plane} {b : Plane → 𝓡}
    (g : Motion F G) (h : Seed w b)
include g h

lemma jet (hi : i ∈ stages) (s) :
    VJetOffset .poly {v | v * speed (G i ∘ w) s ≼ₚ 1} (G i ∘ w) s 1 := by
  let d := (push G (w s) (b (w s)) i).1
  have p : Above d := g.gain _ (h.thin _) hi
  have seed : VJetOffset .poly (VScale.poly.ball 1) w s 1 :=
    (h.jet s).mono_set fun v hv => by
      change cmag v ≼ₚ 1 at hv
      change v ≼ₚ 1
      ptrop [hv]
  have small : VJetOffset .poly (VScale.poly.ball d⁻¹) w s d⁻¹ := by
    simpa using seed.shrink_ball (B := d⁻¹) (by ptrop [p.2])
  refine ((g.jets _ (h.thin _) hi).comp small.map).mono_set fun v hv => ?_
  rw [mem_ofPred, g.speed_circuit h hi] at hv
  change v * (speed w s * d) ≼ₚ 1 at hv
  change cmag v ≼ₚ d⁻¹
  ptrop [hv, p.1, (h.rate s).unit]

lemma isWinding (hi : i ∈ stages) : Winding (G i ∘ w) i := by
  have safe s : Safe ((G i ∘ w) s) := g.safe (h.safe s) hi
  have step s : (G i ∘ w) (s + 1) = (G i ∘ w) s + cat i (1, 0) := by
    simp only [Function.comp_apply, h.circuit, g.deck_G hi _ deck₁]
  exact
    { reg := (g.slice hi).after h.reg
      clearance := fun s _ => (safe s).clearance
      slope := g.slope_circuit h hi
      circuit := ⟨_, cat_deck (time hi) hi.2 deck₁, step⟩
      speed_pos := fun s => by
        rw [g.speed_circuit h hi]
        exact mul_pos (h.rate s).pos (g.gain _ (h.thin _) hi).1
      length := by
        have e := step 0
        rw [zero_add] at e
        rw [e, Prod.fst_add, add_sub_cancel_left]
        exact length hi
      jet := jet g h hi
      discrepancy := fun hf hz => arcs (g.transport_pull hf) g h.toShoot hi hz fun s => by
        rw [wedge_pull, speed, fderiv_comp_deriv _ (g.diff hi _) (h.reg.regAt univ_mem).diff]
        rfl }

lemma turns : Turns F (fun i => G i ∘ w) where
  ni s := g.track (w s)
  step hi s := by simp only [g.forward_step hi, Function.comp_apply]
  safe hi s := g.safe (h.safe s) hi
  winding := isWinding g h
  lo hi hj e s := by
    rw [g.speed_circuit h hi, g.speed_circuit h hj]
    ptrop [g.expand_lo (w s) (h.thin (w s)) hi hj e]
  hi hi hj e s := by
    rw [g.speed_circuit h hi, g.speed_circuit h hj]
    rw [show (1.000001 : 𝓡) = κ from rfl]
    ptrop [g.expand_hi (w s) (h.thin (w s)) hi hj e]

end Turns

/-- Long circuits on the torus cover, by iterating the return map. -/
public theorem iteration [Scale] {F : Plane → Plane} (hf : Ride F weight 1.000001)
    {w₀ b} (seed : Seed w₀ b) : ∃ w, Turns F w ∧ w 0 = w₀ := by
  obtain ⟨G, g⟩ := Turns.motion hf
  exact ⟨_, Turns.turns g seed, by simp [g.zero]⟩

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
