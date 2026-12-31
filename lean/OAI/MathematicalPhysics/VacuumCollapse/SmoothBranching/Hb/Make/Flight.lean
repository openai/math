module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Stencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Solving for center and wing orbits

We now define the bridge recurrence (using the update template in
`Hb.Stencil`), and prove its dynamical meaning.

We work in a rescaled linear box. The input (`System.F`) is a return
there, including a real rotation angle read at each step. (We will
arrange that the return has forward and backward barriers at the
ends of the box.)

First solve on the doubly infinite line for an orbit X, prescribing
its longitudinal coordinate at row 0; this will give the center manifold.
On one half-line (say, stable), also solve for an orbit exponentially
approaching X toward the tail, including in rotation angle; prescribe the stable
coordinate displacement at row 0. This will give the wing.

We solve both simultaneously: this lets us use a single stencil solver
(with uniform smoothness bounds on updates), on augmenting the state by
the *scaled* displacement, including relative angle. We need not assume
that this new unknown decays; rather the scale itself is
exponentially decaying. The updates involve divided differences at this scale.

This is the weighted sequence contraction argument of Hb3.1,
including the same weight ladder for regularity, with these variations:

* We do not use a global extension; in the sequel we install
  barriers by a tiny contact kick off the central region.
* Rather than first forming two invariant sheets, intersecting, and
  integrating a Frobenius system to get their Legendrian foliations,
  we do it in one shot: X and the orbits exponentially following
  it above. The same tail-decay vs multiplier argument used for
  Frobenius now gives Legendrianity directly.
* This method simultaneously trivializes the spin cocycle relative
  to X for the wing (the relative turn has exponential decay).

Key results:

* `Ready` (principally open tests of `Stencil`) implies the
  existence, uniqueness and shift laws, giving preliminary coordinates
  on the wings (`Ready.embed_next`).
* `Motion` gives persistence of the open tests (`Motion.plot` and then
  `Plot.tests`), and smooth variation of outputs under `Ready`.
* `Ready.legend`: Legendrianity.
* `Rates.margins`, `Rates.embed_model`: calculations in the linear model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set
open scoped FastInstances FastInstances.Normed
open Filter
open scoped ContDiff Topology

section
open Stencil

@[expose] public section

def tail (s : End) (i : ℤ) : Prop :=
  match s with
  | .stable => 0 ≤ i
  | .unstable => i ≤ 0

def ratio (r : ℝ) (s : End) : ℝ :=
  match s with
  | .stable => r
  | .unstable => r⁻¹

structure System where
  /-- Return and turn. -/
  F : BP → Offset
  /-- Backward preconditioner (approximate inverse unstable block). -/
  H : Block

namespace System

/-- Step for physical offsets (including relative angle). -/
def carry (D : System) (x : BP) (o : Offset) : Offset :=
  D.F (x + o.1) - D.F x + (0, o.2)

/-- A divided difference for scaled offsets. -/
def delta (D : System) (b : ℝ) (x : BP) (u : BP) : Offset :=
  if b = 0 then fderiv ℝ D.F x u else b⁻¹ • (D.F (x + b • u) - D.F x)

/-- Defect across one edge, in scaled units. -/
def defect (D : System) (l b : ℝ) (z z' : State) : Offset :=
  D.delta b z.1 z.2.1 + (0, z.2.2) - l • z'.2

/-- How to apply the two defects to update the middle offset.
Stable coordinate propagated forward, unstable backward. Longitudinal
and angle propagated from the tail (backward on the stable wing). -/
def correct (s : End) (l : ℝ) (H : Block) (p q : Offset) : Offset :=
  let a := l⁻¹ • p
  let b := -q
  let m := match s with
    | .stable => b
    | .unstable => a
  (bp m.1.1.1 a.1.1.2 (H b.1.2), m.2)

def parts (D : System) (r : ℝ) : Parts where
  fw x := (D.F x).1.1.1
  rev x := 2 * x.1.1 - (D.F x).1.1.1
  pack s a z :=
    let p := z.1
    let q := z.2.1
    let n := z.2.2
    let l := ratio r s
    (((D.F p.1).1.1.2, q.1.2 + D.H (n.1.2 - (D.F q.1).1.2)),
      q.2 + correct s l D.H (D.defect l a.1 p q) (D.defect l a.2 q n))

end System

structure Centered (D : System) (t : ℝ) (X : ℤ → BP) : Prop where
  step i : (D.F (X i)).1 = X (i + 1)
  start : (X 0).1.1 = t
  box i : X i ∈ box (limitA i)

structure Following (D : System) (r : ℝ) (s : End) (v : Side)
    (X : ℤ → BP) (Y : ℤ → Offset) : Prop where
  step i : tail s i → tail s (i+1) → D.carry (X i) (Y i) = Y (i+1)
  start : side s (Y 0).1 = v
  bound i : tail s i → ‖Y i‖ ≤ expn r i

structure Ready (D : System) (r : ℝ) (c : Control) : Prop where
  rate : r ∈ Ioo (0 : ℝ) 1
  inj : Function.Injective D.H
  tests : Tests (D.parts r) c.ρ c.L

end

variable {D : System} {c : Control} {s : End} {r t : ℝ}
  {v : Side} {i : ℤ}

public lemma tail_zero (s : End) : tail s 0 := by cases s <;> exact le_rfl

public lemma expn_zero (r : ℝ) : expn r 0 = 1 := by simp [expn]

public lemma expn_pos (hr : 0 < r) (i : ℤ) : 0 < expn r i := pow_pos hr _

public lemma expn_step (hr : 0 < r) (hi : tail s i) (hi' : tail s (i+1)) :
    expn r (i+1) = ratio r s * expn r i := by
  cases s with
  | stable =>
    change 0 ≤ i at hi
    rw [expn, show (i+1).natAbs = i.natAbs + 1 by omega, pow_succ']
    rfl
  | unstable =>
    change i + 1 ≤ 0 at hi'
    rw [ratio, expn, expn, show i.natAbs = (i+1).natAbs + 1 by omega, pow_succ',
      inv_mul_cancel_left₀ hr.ne']

public lemma side_norm (s : End) (z : BP) : ‖side s z‖ ≤ ‖z‖ := by
  cases s
  · exact (norm_snd_le z.1).trans (norm_fst_le z)
  · exact norm_snd_le z

private lemma zone_zero : zone 0 = .seam := by simp [zone]

private lemma trim_zero (s : End) (v : Side) (y : Offset) :
    side s (trim s (zone 0) v y).1 = v := by
  rw [zone_zero]; cases s <;> rfl

private lemma trim_off (hi : ¬ tail s i) (v : Side) (y : Offset) :
    trim s (zone i) v y = 0 := by
  cases s with
  | stable =>
    change ¬ 0 ≤ i at hi
    rw [zone, ite_eq_left (by omega)]; rfl
  | unstable =>
    change ¬ i ≤ 0 at hi
    rw [zone, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

private lemma trim_on (hi : tail s i) (hi' : i ≠ 0) (v : Side) (y : Offset) :
    trim s (zone i) v y = y := by
  cases s with
  | stable =>
    change 0 ≤ i at hi
    rw [zone, ite_eq_right (by omega), ite_eq_right hi']; rfl
  | unstable =>
    change i ≤ 0 at hi
    rw [zone, ite_eq_left (by omega)]; rfl

namespace System

/-! ### Reading fixed-point equations -/

private lemma re_trim {y p : Offset} (hi : tail s i)
    (h : trim s (zone i) v p = y) :
    trim s .seam (side s y.1) p = y := by
  subst y
  by_cases h : i = 0
  · subst i; rw [zone_zero]; cases s <;> rfl
  · rw [trim_on hi h]; cases s <;> rfl

private lemma edge_zero {l : ℝ} {H : Block} (hl : l ≠ 0) (hH : Function.Injective H)
    {y y' p q q' : Offset} (hi : tail s i) (hi' : tail s (i+1))
    (a : trim s (zone i) v (y + correct s l H p q) = y)
    (b : trim s (zone (i+1)) v (y' + correct s l H q q') = y') :
    q = 0 := by
  have hk (u : Side) : H u = 0 ↔ u = 0 := by rw [← H.map_zero, hH.eq_iff, H.map_zero]
  cases s with
  | stable =>
    replace a := re_trim hi a
    rw [trim_on hi' (by change 0 ≤ i at hi; omega)] at b
    simp [trim, correct, bp, Prod.ext_iff, hl, hk] at a b ⊢
    exact ⟨⟨⟨a.1.1.1, b.1.1.2⟩, a.1.2⟩, a.2⟩
  | unstable =>
    replace b := re_trim hi' b
    rw [trim_on hi (by change i + 1 ≤ 0 at hi'; omega)] at a
    simp [trim, correct, bp, Prod.ext_iff, hl, hk] at a b ⊢
    exact ⟨⟨b.1.1, a.1.2⟩, b.2⟩

private lemma edge_fill {l : ℝ} {H : Block}
    {y p q : Offset}
    (off : ¬tail s i → y = 0) (start : i = 0 → side s y.1 = v)
    (hp : tail s (i-1) → tail s i → p = 0)
    (hq : tail s i → tail s (i+1) → q = 0) :
    trim s (zone i) v (y + correct s l H p q) = y := by
  by_cases hi : tail s i
  · by_cases h : i = 0
    · rw [← start h]
      subst i
      rw [zone_zero]
      cases s with
      | stable =>
        rw [hq hi (by simp [tail])]
        simp [trim, correct, bp, side]
      | unstable =>
        rw [hp (by simp [tail]) hi]
        simp [trim, correct, bp, side]
    · have hs : tail s (i-1) ∧ tail s (i+1) := by
        cases s <;> simp only [tail] at hi ⊢ <;> omega
      rw [trim_on hi h, hp hs.1 hi, hq hi hs.2]
      cases s <;> simp [correct, bp]
  · rw [trim_off hi, off hi]

private def physical (r : ℝ) (z : ℤ → State) (i : ℤ) : Offset :=
  expn r i • (z i).2

private def err (D : System) (r : ℝ) (s : End) (z : ℤ → State) (i : ℤ) : Offset :=
  D.defect (ratio r s) (expn r i) (z i) (z (i+1))

private lemma carry_iff (hr : 0 < r) (hi : tail s i) (hi' : tail s (i+1)) (z : ℤ → State) :
    D.carry (z i).1 (physical r z i) = physical r z (i+1) ↔ D.err r s z i = 0 := by
  rw [err, defect, delta, ite_eq_right (expn_pos hr i).ne', sub_eq_zero]
  symm
  rw [← smul_right_inj (expn_pos hr i).ne', smul_add,
    smul_inv_smul₀ (expn_pos hr i).ne', smul_smul, mul_comm, ← expn_step hr hi hi']
  simp [carry, physical]

private lemma update_snd (z : ℤ → State) (i : ℤ) :
    (update (D.parts r) r s t v i (tray z i)).2 =
      trim s (zone i) v
        ((z i).2 + correct s (ratio r s) D.H (D.err r s z (i-1)) (D.err r s z i)) := by
  rw [err, sub_add_cancel]
  rfl

variable {z : ℤ → State}

private lemma to_following (h : Ready D r c)
    (hz : Solves c.frame (update (D.parts r) r s t v) z) :
    Following D r s v (fun j => (z j).1) (physical r z) := by
  have hu j := (update_snd z j).symm.trans (congrArg Prod.snd (hz.eqn j))
  constructor
  · intro i hi hi'
    have hu' := hu (i+1)
    rw [add_sub_cancel_right] at hu'
    exact (carry_iff h.rate.1 hi hi' z).mpr
      (edge_zero (by cases s <;> simp [ratio, h.rate.1.ne']) h.inj hi hi' (hu i) hu')
  · rw [physical, expn_zero, one_smul]
    exact (congrArg (fun y : Offset => side s y.1) (hu 0).symm).trans (trim_zero ..)
  · intro i _
    have hp := (expn_pos h.rate.1 i).le
    rw [physical, norm_smul, Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_right hp (mem_cube.mp (hz.mem i)).2

private lemma update_fst (z : ℤ → State) (i : ℤ) :
    (update (D.parts r) r s t v i (tray z i)).1 =
      bp (along (D.parts r) (zone i) t (tray z i))
        (D.F (z (i-1)).1).1.1.2
        ((z i).1.2 + D.H ((z (i+1)).1.2 - (D.F (z i).1).1.2)) :=
  rfl

private lemma to_centered (h : Ready D r c)
    (hz : Solves c.frame (update (D.parts r) r s t v) z) :
    Centered D t (fun j => (z j).1) := by
  have hu j := (update_fst z j).symm.trans (congrArg Prod.fst (hz.eqn j))
  have ha j : along (D.parts r) (zone j) t (tray z j) = (z j).1.1.1 :=
    congrArg (fun x : BP => x.1.1) (hu j)
  constructor
  · intro i
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · by_cases hi : i < 0
      · have he := ha i
        rw [zone, ite_eq_left hi] at he
        change 2⁻¹ * (2 * (z i).1.1.1 - (D.F (z i).1).1.1.1 + (z (i+1)).1.1.1) = _ at he
        linarith only [he]
      · have he := ha (i+1)
        rw [zone, ite_eq_right (by omega), ite_eq_right (by omega), along, tray, add_sub_cancel_right] at he
        exact he
    · have he := hu (i+1)
      rw [add_sub_cancel_right] at he
      have := congrArg (fun x : BP => x.1.2) he
      exact this
    · have hh : D.H ((z (i+1)).1.2 - (D.F (z i).1).1.2) = 0 :=
        (add_eq_left (a := (z i).1.2)).mp (congrArg Prod.snd (hu i))
      exact (sub_eq_zero.mp (h.inj (hh.trans D.H.map_zero.symm))).symm
  · simpa only [zone_zero, along] using (ha 0).symm
  · exact fun i => (hz.mem i).1

private lemma centered_fst
    (hx : Centered D t (fun j => (z j).1)) (i : ℤ) :
    (update (D.parts r) r s t v i (tray z i)).1 = (z i).1 := by
  have hp := hx.step (i-1)
  rw [sub_add_cancel] at hp
  have ha : along (D.parts r) (zone i) t (tray z i) = (z i).1.1.1 := by
    unfold zone
    split
    · change 2⁻¹ * (2 * (z i).1.1.1 - (D.F (z i).1).1.1.1 + (z (i+1)).1.1.1) = _
      rw [hx.step]; ring
    · split
      · subst i; exact hx.start.symm
      · exact congrArg (fun x : BP => x.1.1) hp
  rw [update_fst, ha, hp, hx.step, sub_self, map_zero, add_zero]
  rfl

private lemma identify (h : Ready D r c) (ht : ‖t‖ ≤ 1) (hv : ‖v‖ ≤ 1) {X Y}
    (hx : Centered D t X) (hy : Following D r s v X Y) :
    let path := path (D.parts r) r s t v
    (fun i => (path i).1) = X ∧
      ∀ i, tail s i → expn r i • (path i).2 = Y i := by
  classical
  let z : ℤ → State := fun i =>
    (X i, if tail s i then (expn r i)⁻¹ • Y i else 0)
  have he i (hi : tail s i) : expn r i • (z i).2 = Y i := by
    simp only [z, ite_eq_left hi, smul_inv_smul₀ (expn_pos h.rate.1 i).ne']
  suffices path (D.parts r) r s t v = z by dsimp only; rw [this]; exact ⟨rfl, he⟩
  have cut i (hi : tail s i) (hi' : tail s (i+1)) : D.err r s z i = 0 := by
    rw [← carry_iff h.rate.1 hi hi', physical, physical, he _ hi, he _ hi']
    exact hy.step i hi hi'
  apply (h.tests.good h.rate s ht hv le_rfl).unique
  constructor
  · intro i
    refine mem_cube.mpr ⟨hx.box i, ?_⟩
    by_cases hi : tail s i
    · have hb := hy.bound i hi
      have hp := expn_pos h.rate.1 i
      rw [← he _ hi, norm_smul, Real.norm_of_nonneg hp.le] at hb
      exact le_of_mul_le_mul_left (hb.trans (mul_one _).ge) hp
    · simp [z, hi]
  · intro i
    refine Prod.ext (centered_fst hx i) ?_
    rw [update_snd]
    refine edge_fill (fun hi => by simp [z, hi]) ?_ ?_ (cut i)
    · rintro rfl
      apply Eq.trans _ hy.start
      rw [← he _ (tail_zero s), expn_zero, one_smul]
    · simpa only [sub_add_cancel] using cut (i-1)

end System

/-! ## Orbits from the solver -/

@[expose] public section

namespace System

def center (D : System) (r t : ℝ) (i : ℤ) : BP :=
  (path (D.parts r) r .stable t 0 i).1

def offset (D : System) (r : ℝ) (s : End) (t : ℝ) (v : Side) (i : ℤ) : Offset :=
  expn r i • (path (D.parts r) r s t v i).2

end System

lemma following_zero (hr : 0 < r) (s : End) (X : ℤ → BP) :
    Following D r s 0 X (fun _ => 0) where
  step i _ _ := by simp [System.carry]
  start := by cases s <;> rfl
  bound i _ := (norm_zero).trans_le (expn_pos hr i).le

namespace Ready

variable (h : Ready D r c) (ht : ‖t‖ ≤ 1)
include h ht

private lemma solves (s : End) (hv : ‖v‖ ≤ 1) :
    Solves c.frame (update (D.parts r) r s t v) (path (D.parts r) r s t v) :=
  (h.tests.good h.rate s ht hv le_rfl).solves

lemma centered : Centered D t (D.center r t) :=
  System.to_centered h (h.solves ht .stable (show ‖(0 : Side)‖ ≤ 1 by simp))

lemma center_eq {X} (hx : Centered D t X) : D.center r t = X :=
  (System.identify h ht (by simp) hx (following_zero h.rate.1 .stable X)).1

private lemma center_path (s : End) (hv : ‖v‖ ≤ 1) :
    D.center r t = fun i => (path (D.parts r) r s t v i).1 :=
  h.center_eq ht (System.to_centered h (h.solves ht s hv))

lemma following (s : End) (hv : ‖v‖ ≤ 1) :
    Following D r s v (D.center r t) (D.offset r s t v) := by
  rw [h.center_path ht s hv]
  exact System.to_following h (h.solves ht s hv)

lemma offset_eq (hv : ‖v‖ ≤ 1) {Y}
    (hy : Following D r s v (D.center r t) Y) :
    ∀ i, tail s i → D.offset r s t v i = Y i :=
  (System.identify h ht hv (h.centered ht) hy).2

lemma offset_zero (hi : tail s i) : D.offset r s t 0 i = 0 :=
  h.offset_eq ht (by simp) (following_zero h.rate.1 _ _) i hi

lemma offset_lip {v' : Side} (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) (s : End) (i : ℤ) :
    ‖D.offset r s t v i - D.offset r s t v' i‖ ≤ expn r i * ‖v - v'‖ := by
  have hp := (expn_pos h.rate.1 i).le
  rw [System.offset, System.offset, ← smul_sub, norm_smul, Real.norm_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left (h.tests.offsets h.rate
    (h.solves ht s hv) (h.solves ht s hv') ?_ i) hp
  exact congrFun ((h.center_path ht s hv).symm.trans (h.center_path ht s hv'))

lemma offset_small (hv : ‖v‖ ≤ 1) (hi : tail s i) :
    ‖D.offset r s t v i‖ ≤ expn r i * ‖v‖ := by
  simpa only [h.offset_zero ht hi, sub_zero] using
    h.offset_lip (v' := 0) ht hv (by simp) s i

end Ready

/-! ## One-step shift -/

namespace System

def next (D : System) (r t : ℝ) : ℝ :=
  (D.F (D.center r t 0)).1.1.1

def out (D : System) (r : ℝ) (s : End) (t : ℝ) (v : Side) : Offset :=
  D.carry (D.center r t 0) (D.offset r s t v 0)

end System

private lemma limitA_anti (i : ℤ) : limitA (i+1) ≤ limitA i := by
  unfold limitA
  split
  · rw [ite_eq_left (by omega)]
  · split <;> norm_num

namespace Ready
variable (h : Ready D r c) (ht : ‖t‖ ≤ 1)
include h ht

lemma center_shift (hn : ‖D.next r t‖ ≤ 1) :
    D.center r (D.next r t) = fun i => D.center r t (i+1) := by
  apply h.center_eq hn
  exact ⟨fun i => (h.centered ht).step (i+1),
    congrArg (fun x : BP => x.1.1) ((h.centered ht).step 0).symm,
    fun i => box_mono (limitA_anti i) ((h.centered ht).box _)⟩

lemma offset_shift (hn : ‖D.next r t‖ ≤ 1) (hv : ‖v‖ ≤ r)
    (hout : ‖D.out r s t v‖ ≤ 1) :
    D.offset r s (D.next r t) (side s (D.out r s t v).1) 0 = D.out r s t v := by
  let X := D.center r t
  let Y := D.offset r s t v
  let Y' i := D.carry (X i) (Y i)
  have hv' := hv.trans h.rate.2.le
  have step i (hi : tail s i) (hi' : tail s (i+1)) : Y' i = Y (i+1) :=
    (h.following ht s hv').step i hi hi'
  refine h.offset_eq hn ((side_norm s _).trans ((norm_fst_le _).trans hout))
    (Y := Y') ?_ 0 (tail_zero s)
  rw [h.center_shift ht hn]
  refine ⟨fun i hi hi' => ?_, rfl, fun i hi => ?_⟩
  · rw [step i hi hi']
  by_cases hz : i = 0
  · rw [hz, expn_zero]
    exact hout
  have hi' : tail s (i+1) := by
    cases s <;> simp only [tail] at hi ⊢ <;> omega
  rw [step i hi hi']
  refine (h.offset_small ht hv' hi').trans ?_
  calc
    _ ≤ expn r (i+1) * r := mul_le_mul_of_nonneg_left hv (expn_pos h.rate.1 _).le
    _ ≤ _ := by
      rw [expn, expn, ← pow_succ]
      exact pow_le_pow_of_le_one h.rate.1.le h.rate.2.le (by omega)

end Ready

/-- Preliminary coordinates: extend both wing embeddings additively,
including the spin gauge. -/
def System.embed (D : System) (r : ℝ) (x : BP) : Offset :=
  (D.center r x.1.1 0, 0) +
    D.offset r .stable x.1.1 x.1.2 0 + D.offset r .unstable x.1.1 x.2 0

namespace Ready

lemma embed_wing (h : Ready D r c) (ht : ‖t‖ ≤ 1) (s : End) (v : Side) :
    D.embed r (wing s t v) = (D.center r t 0, 0) + D.offset r s t v 0 := by
  cases s <;> simp [System.embed, wing, bp,
    h.offset_zero ht (tail_zero .stable), h.offset_zero ht (tail_zero .unstable)]

lemma embed_axis (h : Ready D r c) (ht : ‖t‖ ≤ 1) :
    D.embed r (axis t) = (D.center r t 0, 0) := by
  rw [show axis t = wing .stable t 0 from rfl, h.embed_wing ht,
    h.offset_zero ht (tail_zero _), add_zero]

lemma embed_next (h : Ready D r c) (ht : ‖t‖ ≤ 1) (hn : ‖D.next r t‖ ≤ 1) (hv : ‖v‖ ≤ r)
    (hout : ‖D.out r s t v‖ ≤ 1) :
    D.embed r (wing s (D.next r t) (side s (D.out r s t v).1)) =
      D.F (D.embed r (wing s t v)).1 +
        (0, (D.embed r (wing s t v)).2 - (D.F (D.center r t 0)).2) := by
  rw [h.embed_wing hn, h.embed_wing ht, h.offset_shift ht hn hv hout, h.center_shift ht hn,
    System.out, System.carry]
  dsimp only
  rw [← (h.centered ht).step 0]
  ext1 <;> simp
  abel

end Ready

end
end

/-!
# Variation of the center and wings

Smooth dependence reduces to the recurrence theorem, using smooth
variation of divided differences. We also deduce the Legendrian
property of the wings from tail decay.
-/

section
open SmoothBranching.Extensions

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public structure Motion (m : ℕ) (l : Filter I) (D : I → E → System)
    (D₀ : E → System) (e : E) : Prop where
  step : ∀ x : BP, ‖x‖ ≤ 4 →
    TendsCAt m l (fun j y => (D j y.1).F y.2) (fun y => (D₀ y.1).F y.2) (e, x)
  block : TendsCAt m l (fun j y => (D j y).H) (fun y => (D₀ y).H) e

variable {l : Filter I} {D : I → E → System} {D₀ : E → System} {e : E}
  {m n : ℕ} {c : Control} {r : ℝ}

namespace Motion

public lemma of_le (h : Motion n l D D₀ e) (hm : m ≤ n) :
    Motion m l D D₀ e :=
  ⟨fun x hx => (h.step x hx).of_le (Nat.cast_le.mpr hm), h.block.of_le (Nat.cast_le.mpr hm)⟩

public lemma pull {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : G}
    {f : I → G → E} {f₀ : G → E} (h : Motion m l D D₀ (f₀ g)) (hf : TendsCAt m l f f₀ g) :
    Motion m l (fun j y => D j (f j y)) (fun y => D₀ (f₀ y)) g :=
  ⟨fun x hx => (hf.fst'.prodMk (tendsCAt_snd (p := (g, x)))).andThen (h.step x hx),
    hf.andThen h.block⟩

private lemma eq_delta {d : E → System} {x : BP} {b : ℝ} {u : BP} :
    let f := fun z : E × BP => (d z.1).F z.2
    let p := (e, x)
    let q := (e, x + b • u)
    DifferentiableAt ℝ f p →
    segDeriv f p q (q - p) = f q - f p →
    segDeriv f p q (0, u) = (d e).delta b x u := by
  intro f p q hd h
  by_cases hb : b = 0
  · rw [System.delta, ite_eq_left hb, show q = p by simp [p, q, hb], segDeriv_self]
    exact (DFunLike.congr_fun (fderiv_slice2 hd) u).symm
  · have he : q - p = b • (0, u) := by simp [p, q]
    rw [he, map_smul] at h
    rw [System.delta, ite_eq_right hb]
    exact (inv_smul_eq_iff₀ hb |>.mpr h.symm).symm

private lemma event {x}
    (h : TendsCAt 1 l (fun j y => (D j y.1).F y.2) (fun y => (D₀ y.1).F y.2) (e, x))
    (u : BP) :
    ∀ᶠ z in l ×ˢ 𝓝 (e, (0 : ℝ), x, u),
      segDeriv (fun y => (D z.1 y.1).F y.2) (z.2.1, z.2.2.2.1)
        (z.2.1, z.2.2.2.1 + z.2.2.1 • z.2.2.2.2) (0, z.2.2.2.2) =
        (D z.1 z.2.1).delta z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  let L := l ×ˢ 𝓝 (e, (0 : ℝ), x, u)
  have t := tendsto_snd (f := l) (g := 𝓝 (e, (0 : ℝ), x, u))
  have hp := t.fst_nhds.prodMk_nhds t.snd_nhds.snd_nhds.fst_nhds
  have hq : Tendsto (fun z => (z.2.1, z.2.2.2.1 + z.2.2.1 • z.2.2.2.2)) L (𝓝 (e, x)) := by
    simpa only [zero_smul, add_zero] using
      t.fst_nhds.prodMk_nhds (t.snd_nhds.snd_nhds.fst_nhds.add
        (t.snd_nhds.fst_nhds.smul t.snd_nhds.snd_nhds.snd_nhds))
  filter_upwards [
    (tendsto_fst.prodMk hp).eventually (h.eventually_differentiableAt le_rfl),
    (tendsto_fst.prodMk (hp.prodMk_nhds hq)).eventually h.eventually_segDeriv]
    with z hd he using eq_delta hd he

private lemma delta (h : Motion (m+1) l D D₀ e)
    {b : ℝ} {x u : BP} (hx : ‖x‖ ≤ 4) (hu : ‖x + b • u‖ ≤ 4) :
    TendsCAt m l (fun j z => (D j z.1).delta z.2.1 z.2.2.1 z.2.2.2)
      (fun z => (D₀ z.1).delta z.2.1 z.2.2.1 z.2.2.2) (e, b, x, u) := by
  have t := tendsCAt_id (n := m) (l := l) (x := (e, b, x, u))
  have p := t.fst.prodMk t.snd.snd.fst
  have q := t.fst.prodMk (t.snd.snd.fst.add (t.snd.fst.smul t.snd.snd.snd))
  by_cases hb : b = 0
  · subst b
    have ht : TendsCOn (↑(m+1 : ℕ)) l (fun j y => (D j y.1).F y.2) (fun y => (D₀ y.1).F y.2)
        (segment ℝ (e, x) (e, x + (0 : ℝ) • u)) := by
      rw [zero_smul, add_zero, segment_same]
      rintro _ rfl
      exact h.step x hx
    have hv := (tendsCAt_fixed (c := (0 : E))).prodMk t.snd.snd.snd
    have he := (h.step x hx).of_le (m := 1) (by simp)
    exact ((p.segDeriv q ht (by simp) (by simp)).clm_apply hv).congr
      (event he u)
      (mem_pure.mp (event (l := pure ()) he.contDiffAt.tendsCAt u).curry)
  · have h' := h.of_le (Nat.le_succ m)
    refine ((t.snd.fst.inv hb).smul ((q.andThen (h'.step _ hu)).sub
      (p.andThen (h'.step _ hx)))).congr ?_ ?_
    · filter_upwards [t.snd.fst.tendsto.eventually (isOpen_ne.mem_nhds hb)] with z hz
      rw [System.delta, ite_eq_right hz]
    · filter_upwards [t.snd.fst.contDiffAt.continuousAt.eventually
        (isOpen_ne.mem_nhds hb)] with z hz
      rw [System.delta, ite_eq_right hz]

private lemma small {z : State} (hz : z ∈ cube 3) : ‖z.1‖ ≤ 4 :=
  (box_norm hz.1).trans (by norm_num)

private lemma defect (h : Motion (m+1) l D D₀ e) (a : ℝ)
    {b} (hb : b ∈ Icc (0:ℝ) 1) {z : State} (hz : z ∈ cube 3) (y : State) :
    TendsCAt m l (fun j w => (D j w.1).defect a w.2.1 w.2.2.1 w.2.2.2)
      (fun w => (D₀ w.1).defect a w.2.1 w.2.2.1 w.2.2.2) (e, b, z, y) := by
  have hu : ‖z.1 + b • z.2.1‖ ≤ 4 := by
    have h1 := (norm_fst_le z.2).trans (mem_cube.mp hz).2
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hb.1]
    linarith only [box_norm hz.1, (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans h1]
  have t := tendsCAt_id (n := m) (l := l) (x := (e, b, z, y))
  have q := t.snd.snd.fst
  have hd := (t.fst.prodMk (t.snd.fst.prodMk (q.fst.prodMk q.snd.fst))).andThen
    (h.delta (small hz) hu)
  exact (hd.add ((tendsCAt_fixed (c := (0:BP))).prodMk q.snd.snd)).sub
    ((tendsCAt_fixed (c := a)).smul t.snd.snd.snd.snd)

private lemma correct_cd (s : End) (a : ℝ) (x : Block × Offset × Offset) :
    ContDiffAt ℝ m (fun y => System.correct s a y.1 y.2.1 y.2.2) x := by
  cases s <;> simp only [System.correct, bp] <;> fun_prop

public lemma plot (h : Motion (m+1) l D D₀ e) (r : ℝ) :
    Plot m l (fun j y => (D j y).parts r) (fun y => (D₀ y).parts r) e := by
  have h' := h.of_le (Nat.le_succ m)
  have ht x (hx : x ∈ box 3) :=
    (h'.step x ((box_norm hx).trans (by norm_num))).fst.fst.fst
  refine ⟨ht, fun x hx => ?_, fun s a ha z hz => ?_⟩
  · have had := (tendsCAt_snd (n := m) (l := l) (p := (e, x))).fst.fst
    exact ((tendsCAt_fixed (c := (2:ℝ))).mul had).sub (ht x hx)
  · have t := tendsCAt_id (n := m) (l := l) (x := (e, a, z))
    have p := t.snd.snd.fst
    have q := t.snd.snd.snd.fst
    have n := t.snd.snd.snd.snd
    have hp := (t.fst.prodMk p.fst).andThen (h'.step _ (small hz.1))
    have hq := (t.fst.prodMk q.fst).andThen (h'.step _ (small hz.2.1))
    have H := t.fst.andThen h'.block
    have d₁ := (t.fst.prodMk (t.snd.fst.fst.prodMk (p.prodMk q))).andThen
      (h.defect (ratio r s) ha.1 hz.1 _)
    have d₂ := (t.fst.prodMk (t.snd.fst.snd.prodMk (q.prodMk n))).andThen
      (h.defect (ratio r s) ha.2 hz.2.1 _)
    have hc := (H.prodMk (d₁.prodMk d₂)).post (correct_cd s (ratio r s) _)
    have ht' := H.clm_apply (n.fst.snd.sub hq.fst.snd)
    exact (hp.fst.fst.snd.prodMk (q.fst.snd.add ht')).prodMk (q.snd.add hc)

public section
variable (h : Motion (m+2) l D D₀ e) (hm : m ≤ c.k) (h₀ : Ready (D₀ e) r c)
    {t : ℝ} {v : Side}
include h hm h₀

lemma center (ht : ‖t‖ < 1) (i : ℤ) :
    TendsCAt m l (fun j y => (D j y.1).center r y.2 i) (fun y => (D₀ y.1).center r y.2 i)
      (e, t) :=
  (((h.pull (tendsCAt_fst (p := (e,t)))).plot r).path_tends h₀.rate hm h₀.tests
    tendsCAt_snd (tendsCAt_fixed (c := 0)) ht (by simp) .stable i).fst

lemma offset (ht : ‖t‖ < 1) (hv : ‖v‖ < 1) (s : End) (i : ℤ) :
    TendsCAt m l (fun j y => (D j y.1).offset r s y.2.1 y.2.2 i)
      (fun y => (D₀ y.1).offset r s y.2.1 y.2.2 i) (e, t, v) :=
  (tendsCAt_fixed (c := expn r i)).smul
    (((h.pull (tendsCAt_fst (p := (e,t,v)))).plot r).path_tends h₀.rate hm h₀.tests
      tendsCAt_snd.fst tendsCAt_snd.snd ht hv s i).snd

lemma next (ht : ‖t‖ < 1) :
    TendsCAt m l (fun j y => (D j y.1).next r y.2) (fun y => (D₀ y.1).next r y.2)
      (e, t) := by
  have hz := box_norm (box_mono (limitA_le 0) ((h₀.centered ht.le).box 0))
  have hx := h.center hm h₀ ht 0
  exact ((tendsCAt_fst.prodMk hx).andThen
    ((h.of_le (Nat.le_add_right m 2)).step _ (hz.trans (by norm_num)))).fst.fst.fst

lemma embed {x : BP} (hx : ‖x‖ < 1) :
    TendsCAt m l (fun j y => (D j y.1).embed r y.2) (fun y => (D₀ y.1).embed r y.2)
      (e, x) := by
  simp only [Prod.norm_def, max_lt_iff] at hx
  obtain ⟨⟨ht, hp⟩, hq⟩ := hx
  have hy := tendsCAt_id (n := m) (l := l) (x := (e,x))
  have hz := (hy.fst.prodMk hy.snd.fst.fst).andThen (h.center hm h₀ ht 0)
  have hs := (hy.fst.prodMk hy.snd.fst).andThen (h.offset hm h₀ ht hp .stable 0)
  have hu := (hy.fst.prodMk (hy.snd.fst.fst.prodMk hy.snd.snd)).andThen
    (h.offset hm h₀ ht hq .unstable 0)
  exact ((hz.prodMk (tendsCAt_fixed (c := (0:ℝ)))).add hs).add hu

lemma out (ht : ‖t‖ < 1) (hv : ‖v‖ < 1) (s : End) :
    TendsCAt m l (fun j y => (D j y.1).out r s y.2.1 y.2.2)
      (fun y => (D₀ y.1).out r s y.2.1 y.2.2) (e, t, v) := by
  have hy := tendsCAt_id (n := m) (l := l) (x := (e,t,v))
  have hz := (hy.fst.prodMk hy.snd.fst).andThen (h.center hm h₀ ht 0)
  have ho := h.offset hm h₀ ht hv s 0
  have hx := box_norm (box_mono (limitA_le 0) ((h₀.centered ht.le).box 0))
  have hq := (h₀.following ht.le s hv.le).bound 0 (tail_zero s)
  rw [expn_zero] at hq
  have hxy := (norm_add_le ..).trans (add_le_add hx ((norm_fst_le _).trans hq))
  norm_num at hxy
  have step := (h.of_le (Nat.le_add_right m 2)).step
  have f := (hy.fst.prodMk (hz.add ho.fst)).andThen (step _ hxy)
  have g := (hy.fst.prodMk hz).andThen (step _ (hx.trans (by norm_num)))
  exact (f.sub g).add ((tendsCAt_fixed (c := (0:BP))).prodMk ho.snd)
end
end Motion

/-! ## Legendrian property -/

private lemma vanish {s : End} {q C : ℝ} (hr : 0 < r) (hq : r < q) {f : ℤ → ℝ}
    (base : ∀ i, tail s i → ‖f i‖ ≤ expn r i * C)
    (step : ∀ i, tail s i → tail s (i+1) →
      ∃ m ∈ Icc q q⁻¹, f (i+1) = m * f i) : f 0 = 0 := by
  have hq' := hr.trans hq
  have sharp (n : ℕ) (i : ℤ) (hi : tail s i) :
      ‖f i‖ ≤ expn r i * (C * (r/q)^n) := by
    induction n generalizing i with
    | zero => rw [pow_zero, mul_one]; exact base i hi
    | succ n ih =>
      cases s with
      | stable =>
        have hi' : tail .stable (i+1) := by simp only [tail] at hi ⊢; omega
        obtain ⟨m, hm, he⟩ := step i hi hi'
        have := ih (i+1) hi'
        rw [expn_step hr hi hi', ratio, he, norm_mul,
          Real.norm_of_nonneg (hq'.le.trans hm.1)] at this
        apply le_of_mul_le_mul_left _ hq'
        refine (mul_le_mul_of_nonneg_right hm.1 (norm_nonneg _)).trans (this.trans ?_)
        exact le_of_eq (by rw [pow_succ]; field_simp)
      | unstable =>
        have hi' : tail .unstable (i-1) := by simp only [tail] at hi ⊢; omega
        have hh := step (i-1) hi'
        rw [sub_add_cancel] at hh
        obtain ⟨m, hm, he⟩ := hh hi
        rw [he, norm_mul, Real.norm_of_nonneg (hq'.le.trans hm.1)]
        refine (mul_le_mul hm.2 (ih (i-1) hi') (norm_nonneg _) (by positivity)).trans ?_
        have : expn r (i-1) = r * expn r i := by
          rw [expn, expn, show (i-1).natAbs = i.natAbs+1 by change i ≤ 0 at hi; omega, pow_succ']
        rw [this, pow_succ]
        exact le_of_eq (by ring)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hq'.le)
    ((div_lt_one hq').mpr hq)).const_mul C
  rw [mul_zero] at ht
  have : ‖f 0‖ ≤ 0 := ge_of_tendsto ht (.of_forall
    (fun n => by simpa [expn_zero] using sharp n 0 (tail_zero _)))
  exact norm_le_zero_iff.mp this

/-- The wing slice at fixed t is tangent to the contact structure.
We allow any invariant hyperplane field with mildly changing coorientation. -/
public lemma Ready.legend {d : System} (h : Ready d r c) (hk : 1 ≤ c.k)
    (hd : ∀ x, ‖x‖ ≤ 4 → ContDiffAt ℝ 3 d.F x)
    {α : BP → BP →L[ℝ] ℝ} (ha : Continuous α) {q} (hq : r < q)
    (law : ∀ x, ‖x‖ ≤ 4 → ∃ m ∈ Icc q q⁻¹, ∀ w,
      α (d.F x).1 (fderiv ℝ d.F x w).1 = m * α x w)
    (s : End) {t : ℝ} (ht : ‖t‖ < 1) {v : Side} (hv : ‖v‖ < 1) (w : Side) :
    α (d.embed r (wing s t v)).1 (fderiv ℝ (fun y => (d.embed r (wing s t y)).1) v w) = 0 := by
  let X := d.center r t
  let Y := d.offset r s t
  let p (i : ℤ) y := X i + (Y y i).1
  have e : (fun y => (d.embed r (wing s t y)).1) = p 0 := by
    funext y
    rw [h.embed_wing ht.le]; rfl
  have pm i (hi : tail s i) : ‖p i v‖ ≤ 4 := by
    have hx := box_norm (box_mono (limitA_le i) ((h.centered ht.le).box i))
    have hy := ((h.following ht.le s hv.le).bound i hi).trans (expn_mem h.rate i).2
    exact (norm_add_le ..).trans ((add_le_add hx ((norm_fst_le _).trans hy)).trans (by norm_num))
  have pd i : DifferentiableAt ℝ (p i) v := by
    have hm : Motion (1+2) (pure ()) (fun _ (_ : Side) => d) (fun _ => d) v :=
      ⟨fun x hx => ((hd x hx).comp (v,x) contDiffAt_snd).tendsCAt, tendsCAt_fixed⟩
    have h₁ := (hm.offset hk h ht hv s i).contDiffAt
    have h₂ := h₁.comp v (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    exact (contDiffAt_const.add h₂.fst).differentiableAt (by simp)
  have nb : ∀ᶠ y in 𝓝 v, ‖y‖ ≤ 1 :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds hv)
  obtain ⟨C, hb⟩ := (isCompact_closedBall (0 : BP) 4).exists_bound_of_continuousOn ha.continuousOn
  rw [e, show (d.embed r (wing s t v)).1 = p 0 v by exact congrFun e v]
  refine vanish (s := s) (C := C * ‖w‖) (f := fun i => α (p i v) (fderiv ℝ (p i) v w))
    h.rate.1 hq ?_ ?_
  · intro i hi
    have hl : ‖fderiv ℝ (p i) v‖ ≤ expn r i := by
      refine (pd i).hasFDerivAt.le_of_lip' (expn_pos h.rate.1 _).le ?_
      filter_upwards [nb] with y hy
      simp only [p, add_sub_add_left_eq_sub]
      exact (norm_fst_le (Y y i - Y v i)).trans (h.offset_lip ht.le hy hv.le s i)
    have hx := hb (p i v) (by simpa using pm i hi)
    refine ((α _).le_of_opNorm_le hx _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ (p i) v).le_of_opNorm_le hl _)
      ((norm_nonneg _).trans hx)
  · intro i hi hi'
    obtain ⟨m, hm, he⟩ := law _ (pm i hi)
    have eq : p (i+1) =ᶠ[𝓝 v] (fun y => (d.F (p i y)).1) := by
      filter_upwards [nb] with y hy
      have hh : d.carry (X i) (Y y i) = Y y (i+1) := (h.following ht.le s hy).step i hi hi'
      have hh' : (d.F (X i)).1 = X (i+1) := (h.centered ht.le).step i
      simp only [p, ← hh, System.carry, Prod.fst_add, Prod.fst_sub, hh']
      abel
    have hh := ((hd _ (pm i hi)).differentiableAt (by simp)).hasFDerivAt
    have pd' := ((hh.comp v (pd i).hasFDerivAt).fst.congr_of_eventuallyEq eq).fderiv
    refine ⟨m, hm, ?_⟩
    rw [eq.eq_of_nhds, pd']
    exact he _

end

/-!
# Linear model for the bridge recurrence

The linear model passes all open tests except the barriers.
If modified away from the center (we will use a contact barrier in
the rescaling limit), its orbits sufficiently near the origin still
give the identity embedding: stable and unstable proposed half-orbits
suffice, by uniqueness.
-/

/-- Bounds for the model, with H inverse to B. -/
public structure Rates (A B H : Block) (r : ℝ) : Prop where
  inv v : H (B v) = v
  inv' v : B (H v) = v
  stable : ‖A‖ ≤ r^2
  unstable : ‖H‖ ≤ r^2
  rate : r ∈ Ioo (0 : ℝ) 1

@[expose] public def lin (A B : Block) : BP →L[ℝ] BP :=
  ((ContinuousLinearMap.id ℝ ℝ).prodMap A).prodMap B

@[expose] public def model (A B H : Block) (θ : ℝ) : System :=
  ⟨fun z => (lin A B z, θ), H⟩

variable {A B H : Block} {r θ : ℝ}

namespace Rates

private lemma delta (b : ℝ) (x u : BP) :
    (model A B H θ).delta b x u = (lin A B u, 0) := by
  rw [System.delta, model]
  dsimp only
  split
  · rw [((lin A B).hasFDerivAt.prodMk (hasFDerivAt_const θ x)).fderiv]
    rfl
  · simp [inv_smul_smul₀ ‹b ≠ 0›]

private def take (s : End) (z : T) : Offset :=
  match s with
  | .stable => z.2.2.2
  | .unstable => z.1.2

private def packet (A H : Block) (r : ℝ) (s : End) (z : T) : Rest :=
  let p := z.1
  let n := z.2.2
  let l := ratio r s
  let w := r • take s z
  ((A p.1.1.2, H n.1.2), (bp w.1.1.1 (l⁻¹ • A p.2.1.1.2) (l • H n.2.1.2), w.2))

private lemma lin_apply (x : BP) :
    lin A B x = bp x.1.1 (A x.1.2) (B x.2) := rfl

private lemma pack (h : Rates A B H r) (θ : ℝ) (s : End) (a : Scale) :
    ((model A B H θ).parts r).pack s a = packet A H r s := by
  funext z
  simp only [System.parts, System.defect, delta]
  cases s <;>
    simp [model, System.correct, ratio, bp, packet, take, lin_apply, Prod.ext_iff,
      h.inv, smul_sub, h.rate.1.ne']

private lemma norm_sub_packet (s : End) (y z : T) :
    packet A H r s y - packet A H r s z = packet A H r s (y - z) := by
  cases s <;> simp [packet, take, bp, smul_sub]

variable (h : Rates A B H r)
include h

private lemma sq_le : r ^ 2 ≤ r := by
  rw [sq]
  exact mul_le_of_le_one_right h.rate.1.le h.rate.2.le

public lemma norm_A : ‖A‖ ≤ r := h.stable.trans h.sq_le
public lemma norm_H : ‖H‖ ≤ r := h.unstable.trans h.sq_le

private lemma packet_bound {s : End} {z : T} {C : ℝ}
    (hp : ‖z.1.1.1.2‖ ≤ C) (hq : ‖z.2.2.1.2‖ ≤ C)
    (h₁ : ‖z.1.2‖ ≤ C) (h₂ : ‖z.2.2.2‖ ≤ C) :
    ‖packet A H r s z‖ ≤ r * C := by
  have normRe : ‖r‖ ≤ r⁻¹ :=
    (Real.norm_of_nonneg h.rate.1.le).trans_le (h.rate.2.le.trans
      ((one_le_inv₀ h.rate.1).mpr h.rate.2.le))
  have normInv : ‖r⁻¹‖ ≤ r⁻¹ := by rw [norm_inv, Real.norm_of_nonneg h.rate.1.le]
  have hl : ‖ratio r s‖ ≤ r⁻¹ ∧ ‖(ratio r s)⁻¹‖ ≤ r⁻¹ := by
    cases s <;> simp only [ratio, inv_inv] <;> constructor <;> assumption
  have aux (L : Block) (hL : ‖L‖ ≤ r^2) {a : ℝ} (ha : ‖a‖ ≤ r⁻¹) {v} (hv : ‖v‖ ≤ C) :
      ‖a • L v‖ ≤ r * C := by
    rw [norm_smul]
    calc
      _ ≤ r⁻¹ * (r^2 * C) := mul_le_mul ha ((L.le_of_opNorm_le hL v).trans
        (mul_le_mul_of_nonneg_left hv (sq_nonneg _))) (norm_nonneg _) (inv_nonneg.mpr h.rate.1.le)
      _ = _ := by rw [sq, mul_assoc, inv_mul_cancel_left₀ h.rate.1.ne']
  have hw : ‖r • take s z‖ ≤ r * C := by
    rw [norm_smul, Real.norm_of_nonneg h.rate.1.le]
    exact mul_le_mul_of_nonneg_left (by cases s; exact h₂; exact h₁) h.rate.1.le
  simp only [Prod.norm_def, max_le_iff] at h₁ h₂ hw
  simp only [packet, bp, Prod.norm_def, max_le_iff]
  exact ⟨⟨(A.le_of_opNorm_le h.norm_A _).trans (mul_le_mul_of_nonneg_left hp h.rate.1.le),
    (H.le_of_opNorm_le h.norm_H _).trans (mul_le_mul_of_nonneg_left hq h.rate.1.le)⟩,
    ⟨⟨hw.1.1.1, aux A h.stable hl.2 h₁.1.1.2⟩, aux H h.unstable hl.1 h₂.1.2⟩, hw.2⟩

private lemma packet_lip (s : End) (x y : T) :
    ‖packet A H r s x - packet A H r s y‖ ≤ r * ‖x - y‖ := by
  rw [norm_sub_packet]
  generalize x - y = z
  have hp := norm_fst_le z
  have hn := (norm_snd_le z.2).trans (norm_snd_le z)
  exact h.packet_bound ((norm_snd_le _).trans ((norm_fst_le _).trans ((norm_fst_le _).trans hp)))
    ((norm_snd_le _).trans ((norm_fst_le _).trans hn)) ((norm_snd_le _).trans hp)
    ((norm_snd_le _).trans hn)

public lemma margins {ρ L : ℝ} (hρ : r < ρ) (hL : 1 < L) (θ : ℝ) :
    Margins ((model A B H θ).parts r) ρ L := by
  let p := (ContinuousLinearMap.fst ℝ ℝ Side).comp (ContinuousLinearMap.fst ℝ (ℝ × Side) Side)
  have ha (x : BP) : DifferentiableAt ℝ p x ∧ ‖fderiv ℝ p x‖ < L := by
    rw [p.fderiv]
    exact ⟨p.differentiableAt, lt_of_le_of_lt (p.opNorm_le_bound zero_le_one
      (fun z => by rw [one_mul]; exact (norm_fst_le z.1).trans (norm_fst_le z))) hL⟩
  have e : ((model A B H θ).parts r).rev = p := by
    funext x
    change 2 * x.1.1 - x.1.1 = x.1.1
    ring
  refine ⟨fun x _ => ha x, ?_, ?_⟩
  · rw [e]
    exact fun x _ => ha x
  · intro s a _ z hz
    rw [h.pack]
    have hd : DifferentiableAt ℝ (packet A H r s) z := by
      unfold packet
      cases s <;> simp only [bp, take] <;> fun_prop
    refine ⟨hd, (hd.hasFDerivAt.le_of_lip' h.rate.1.le
      (.of_forall fun y => h.packet_lip s y z)).trans_lt hρ, ?_⟩
    refine (h.packet_bound (mem_box.mp hz.1.1).1.2 (mem_box.mp hz.2.2.1).2
      (mem_cube.mp hz.1).2 (mem_cube.mp hz.2.2).2).trans_lt ?_
    rw [mul_one]
    exact h.rate.2

end Rates

namespace Rates

private def stepIn (A H : Block) : End → Block
  | .stable => A
  | .unstable => H

private def orbit (A H : Block) (s : End) (v : Side) (i : ℤ) : Offset :=
  (wing s 0 ((stepIn A H s)^[i.natAbs] v), 0)

variable (h : Rates A B H r)
include h

private lemma orbit_norm (s : End) (v : Side) (i : ℤ) :
    ‖orbit A H s v i‖ ≤ expn r i * ‖v‖ := by
  have aux (n : ℕ) : ‖(stepIn A H s)^[n] v‖ ≤ r ^ n * ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hb : ‖stepIn A H s‖ ≤ r := by cases s; exact h.norm_A; exact h.norm_H
      exact ((stepIn A H s).le_of_opNorm_le hb _).trans
        (mul_le_mul_of_nonneg_left ih h.rate.1.le)
  have hw (u : Side) : ‖((wing s 0 u, 0) : Offset)‖ = ‖u‖ := by
    cases s <;> simp [Prod.norm_def, wing, bp]
  rw [orbit, hw]
  exact aux _

private lemma orbit_step (s : End) (v : Side) {i}
    (hi : tail s i) (hi' : tail s (i+1)) :
    lin A B (orbit A H s v i).1 = (orbit A H s v (i+1)).1 := by
  cases s with
  | stable =>
    have he : (i+1).natAbs = i.natAbs + 1 := by change 0 ≤ i at hi; omega
    simp [orbit, wing, lin_apply, bp, he, Function.iterate_succ_apply', stepIn]
  | unstable =>
    have he : i.natAbs = (i+1).natAbs + 1 := by change i+1 ≤ 0 at hi'; omega
    simp [orbit, wing, lin_apply, bp, he, Function.iterate_succ_apply', stepIn, h.inv']

public lemma embed_model {D : System} {c}
    (hd : Ready D r c) (he : D.F =ᶠ[𝓝 0] fun x => (lin A B x, θ)) :
    D.embed r =ᶠ[𝓝 0] fun x => (x, 0) := by
  obtain ⟨ε, heps, hs⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds (0 : BP) (lt_min (half_pos heps) zero_lt_one)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  let t := x.1.1
  have ht : ‖t‖ ≤ ‖x‖ := (norm_fst_le x.1).trans (norm_fst_le x)
  obtain ⟨hsmall, h1⟩ := lt_min_iff.mp hx
  have ht' := ht.trans h1.le
  have ha : ‖axis t‖ ≤ ‖x‖ := by simpa [axis, bp] using ht
  have loc y (hy : ‖y‖ < ε) : D.F y = (lin A B y, θ) :=
    hs (by simpa using hy)
  have lin_axis := loc _ (ha.trans_lt (hsmall.trans (half_lt_self heps)))
  have hc : D.center r t = fun _ => axis t := by
    apply hd.center_eq ht'
    refine ⟨?_, rfl, ?_⟩
    · intro i
      rw [lin_axis]
      simp [lin_apply, axis, bp]
    · intro i
      refine mem_box.mpr ⟨⟨ht'.trans ((show (1:ℝ) ≤ 2 by norm_num).trans (limitA_ge _)),
        ?_⟩, ?_⟩ <;> simp [axis, bp]
  have ho (s) (v) (hv : ‖v‖ ≤ ‖x‖) :
      D.offset r s t v 0 = (wing s 0 v, 0) := by
    have hv' := hv.trans h1.le
    suffices hh : Following D r s v (D.center r t) (orbit A H s v) by
      simpa [orbit] using hd.offset_eq ht' hv' hh 0 (tail_zero s)
    rw [hc]
    refine ⟨fun i hi hi' => ?_, ?_, fun i _ => (h.orbit_norm _ _ _).trans
      (mul_le_of_le_one_right (expn_pos h.rate.1 _).le hv')⟩
    · have hb : ‖(orbit A H s v i).1‖ ≤ ‖x‖ := (norm_fst_le _).trans
        ((h.orbit_norm s v i).trans ((mul_le_of_le_one_left (norm_nonneg _)
          (expn_mem h.rate _).2).trans hv))
      rw [System.carry, loc _ ((norm_add_le ..).trans_lt
        (by linarith only [hb, ha, hsmall])), lin_axis, map_add, h.orbit_step s v hi hi']
      simp [orbit]
    · cases s <;> simp [side, orbit, wing, bp]
  rw [System.embed, hc, ho _ _ ((norm_snd_le x.1).trans (norm_fst_le x)),
    ho _ _ (norm_snd_le x)]
  simp [axis, bp, wing, t, Prod.ext_iff]

end Rates

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make
