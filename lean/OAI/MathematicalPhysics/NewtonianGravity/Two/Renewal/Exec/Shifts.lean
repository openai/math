module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Voyage
import OAI.MathematicalPhysics.NewtonianGravity.Read

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Set

variable {d : ℕ} {c : Config d}

@[expose] public section

/-- Role count `Q` and shift amounts `H = J+1` and `J`. -/
structure Wheel where
  Q : ℕ
  J : ℕ
  lt : J + 1 < Q

namespace Wheel

variable (w : Wheel)

def H : ℕ := w.J + 1

theorem J_lt : w.J < w.Q := (Nat.lt_succ_self _).trans w.lt

theorem H_lt : w.H < w.Q := w.lt

theorem two_le : 2 ≤ w.Q := Nat.lt_of_le_of_lt (Nat.succ_pos _) w.lt

theorem pos : 0 < w.Q := (Nat.zero_le _).trans_lt w.J_lt

abbrev Role := Fin w.Q

def first : w.Role := ⟨0, w.pos⟩

/-- Pivot for forward shift, leaving `H` roles in the tail. -/
def pivot : ℕ := w.Q - w.H

/-- Rotate role indices, putting the block starting at `p` first. -/
def roll (p : ℕ) : Equiv.Perm w.Role :=
  letI : NeZero w.Q := ⟨w.pos.ne'⟩
  Equiv.addRight (Fin.ofNat w.Q (w.Q - p))

theorem roll_eq_mod (p : ℕ) (i : w.Role) :
    (w.roll p i).val = (i.val + (w.Q - p)) % w.Q :=
  Nat.add_mod_mod ..

theorem roll_val {p : ℕ} (hp : p ≤ w.Q) (i : w.Role) :
    (w.roll p i).val = if i.val < p then i.val + (w.Q - p) else i.val - p := by
  rw [roll_eq_mod]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Move into next or previous label if crossing the seam in such a rotation. -/
def advance (e : Env c) (back : Bool) (p : ℕ) (j : c.Label) (i : w.Role) : c.Label :=
  if i.val < p then (if back then e.next.symm j else j)
  else (if back then j else e.next j)

/-- After shifting, use the destination's placement. -/
def dest (e : Env c) (back : Bool) (p : ℕ) (f : FleetPos c w.Role) :
    FleetPos c w.Role :=
  fun j i => f (w.advance e back p j i) (w.roll p i)

/-- Argument is `G z` on the tail, `z` otherwise. -/
def tail (p : ℕ) (G : Aut d) (i : w.Role) : Aut d :=
  if i.val < p then .refl _ else G

def gaps (x : Scene c) : Set w.Role :=
  {i | x.gap ∧ i.val + 1 = w.Q}

theorem tail_frame (s : Setup c) (x : Scene c) (p : ℕ) (i : w.Role) :
    Frame s x.D (w.tail p x.G i) := by
  rw [tail]
  split
  · exact Frame.refl (x.sub_disk s)
  · exact x.frame s

end Wheel

/-- Precompose placements with frames. -/
def reframe {ι : Type} (F : ι → Aut d) (f : FleetPos c ι) : FleetPos c ι :=
  fun j i => (F i).trans (f j i)

/-! ## Input -/

/-- Nominal base charts. -/
structure Baseline (c : Config d) (f : c.Label → Aut d) : Prop where
  placement (j) : IsPlacement c.M (f j)
  inside (j) : MapsTo (f j) c.disk (interior c.disk)
  separate (j j') : j ≠ j' → Disjoint (f j '' c.disk) (f j' '' c.disk)
  shrink (j) : ∀ z ∈ c.disk, ‖fderiv ℝ (f j) z‖ ≤ c.N⁻¹

/-- A scalar coefficient indexed like a payoff. -/
abbrev Fee (e : Env c) := c.Label → Samples e.machine → ℝ

def scalePay {e : Env c} (fee : Fee e) (G : Aut d) : Bill e :=
  fun j Y => fee j Y • scaleError G

structure Shifts (s : Setup c) (e : Env c) (w : Wheel) where
  valid : e.Valid
  turn : c.Label
  nA : ℕ
  nB : ℕ
  pos : 1 ≤ nA + nB
  duration : Nat.card c.Label = nA + nB
  budget : ((8 * (w.Q * (nA + nB)) : ℕ) : ℝ) ≤ c.M
  cutPos : FleetPos c w.Role
  turnPos : FleetPos c w.Role
  base : Baseline c (fun j => cutPos j w.first)
  place (j i) : IsPlacement c.M (turnPos j i)
  meter : Meter e
  fee : Fee e
  exact_fee (Y : Samples e.machine) :
    Y.Valid s.k → e.sharing.Shared Y → e.sharing.Fixed Y → ∀ j, fee j Y = meter.charge Y
  front (x : Scene c) :
    Voyage s e x.mission e.cut turn nA (4 * nA)
      (reframe (w.tail (w.Q - w.J) x.G) cutPos)
      (reframe (w.tail w.pivot x.G) (w.dest e false w.pivot turnPos))
      (scalePay fee x.G) (w.gaps x)
  back (t : c.Tok) :
    Voyage s e (.full c t) turn e.cut nB (4 * nB)
      turnPos (w.dest e true w.J cutPos) 0

end

variable {s : Setup c} {e : Env c} {w : Wheel}

/-! ## Wheel splicing arithmetic -/

namespace Wheel

variable (w)

/-- Crossing into the next label at the forward shift? Exactly when the
new index lies in its head (`< H`). -/
theorem carry (i : w.Role) :
    (w.roll w.pivot i).val < w.H ↔ ¬i.val < w.pivot := by
  have := w.H_lt
  rw [w.roll_val (show w.pivot ≤ w.Q from Nat.sub_le _ _)]
  unfold pivot
  split <;> omega

/-- Position to visit at each cut in the long excursion. -/
def posAt (e : Env c) (f : FleetPos c w.Role) (G : Aut d)
    (j : c.Label) (i : Fin (w.Q + 1)) : Aut d :=
  if h : i.val < w.Q then reframe (w.tail (w.Q - w.J) G) f j ⟨i, h⟩
  else G.trans (f (e.next j) w.first)

theorem pos_zero (e : Env c) (f : FleetPos c w.Role) (G : Aut d) (j : c.Label) :
    w.posAt e f G j 0 = f j w.first := by
  rw [posAt, dite_eq_left (show (0 : Fin (w.Q + 1)).val < w.Q from w.pos), reframe, tail, ite_eq_left]
  · rfl
  · exact Nat.sub_pos_of_lt w.J_lt

theorem permanent_role (i : w.Role) :
    (w.roll w.J (w.roll w.pivot i)).val = if i.val + 1 < w.Q then i.val + 1 else 0 := by
  have add : (w.Q - w.pivot) + (w.Q - w.J) = 1 + w.Q := by
    have := w.lt
    unfold pivot H
    omega
  rw [roll_eq_mod, roll_eq_mod, Nat.mod_add_mod, add_assoc, add, ← add_assoc, Nat.add_mod_right]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show i.val + 1 = w.Q by omega, Nat.mod_self]

/-- Crossing on the back shift? Exactly for temporary departures
(crossed at forward shift, but not final period). -/
theorem temporary (i : w.Role) :
    (w.roll w.pivot i).val < w.J ↔ ¬i.val < w.pivot ∧ i.val + 1 < w.Q := by
  rw [w.roll_val (show w.pivot ≤ w.Q from Nat.sub_le _ _)]
  have := w.lt
  unfold pivot H
  split <;> omega

/-- Suppose we start at role `i`, go to its forward-shift destination,
then from there take the back shift. Suppose the data are advanced iff we
crossed labels in the forward shift. Then we're at the next position. -/
theorem pos_next (e : Env c) (f : FleetPos c w.Role) (G : Aut d) (j : c.Label)
    (i : w.Role) :
    (w.tail w.pivot G i).trans
      (w.dest e true w.J f (w.advance e false w.pivot j i) (w.roll w.pivot i))
      = w.posAt e f G j i.succ := by
  simp only [tail, dest, advance, Bool.false_eq_true, ↓reduceIte, temporary, posAt,
    Fin.val_succ]
  by_cases hn : i.val + 1 < w.Q
  · rw [dite_eq_left hn, reframe, tail]
    have hr : w.roll w.J (w.roll w.pivot i) = ⟨_, hn⟩ :=
      Fin.ext ((w.permanent_role i).trans (ite_eq_left hn))
    have ht : i.val + 1 < w.Q - w.J ↔ i.val < w.pivot := by
      have := w.lt
      unfold pivot H
      omega
    simp only [hr, ht, hn, and_true, ite_not]
    split
    · rfl
    · rw [Equiv.symm_apply_apply]
  · rw [dite_eq_right hn]
    have hr : w.roll w.J (w.roll w.pivot i) = w.first :=
      Fin.ext ((w.permanent_role i).trans (ite_eq_right hn))
    have ht : ¬i.val < w.pivot := by unfold pivot H; omega
    simp only [hr, ht, hn, and_false, ↓reduceIte]

end Wheel

/-! ## Collecting lists of reads -/

section

variable {l : ℕ}

def collect {α : Type} (rs : Fin l → List α) : List α :=
  (List.ofFn rs).flatten

theorem tally_collect {m : Machine d} (Y : Samples m) (rs : Fin l → List (Read m)) :
    tally Y (collect rs) = ∑ i, tally Y (rs i) := by
  rw [collect, tally, List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn,
    List.sum_ofFn]
  rfl

theorem length_collect_le {α : Type} {rs : Fin l → List α} {n : ℕ}
    (h : ∀ i, (rs i).length ≤ n) : (collect rs).length ≤ l * n := by
  rw [collect, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  apply le_trans (Finset.sum_le_sum (fun i _ => h i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem trip_collect {D pin} {ρ : ℝ} {p : c.Label} {n} {gap : Prop}
    (f : Fin (l + 1) → Aut d) {rs : Fin l → List (Read e.machine)}
    (hpos : gap → 0 < l)
    (ht : ∀ i : Fin l, Trip s D pin ρ p p n (f i.castSucc) (f i.succ) (rs i)
      (gap ∧ i.val + 1 = l)) :
    Trip s D pin ρ p p (l * n) (f 0) (f (Fin.last l)) (collect rs) gap := by
  induction l generalizing gap with
  | zero =>
    rw [Nat.zero_mul, collect, List.ofFn_zero,
      eq_false (fun hg => (Nat.lt_irrefl _ (hpos hg)))]
    exact Leg.nil.trip
  | succ l ih =>
    have hl := ih (gap := False) (fun i => f i.castSucc)
      (rs := fun i => rs i.castSucc) False.elim (by
        intro i
        rw [false_and]
        exact ((ht i.castSucc).straight
          (fun h => (Nat.succ_lt_succ i.isLt).ne h.2)).trip)
    have hr := ht (Fin.last l)
    rw [Fin.val_last, and_iff_left rfl] at hr
    rw [Nat.succ_mul, collect, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
      List.flatten_singleton]
    exact hl.leg.then_trip hr

end

namespace Shifts

variable (S : Shifts s e w)

/-! ## The chosen paths -/

def A (x : Scene c) : c.Label → w.Role → List (Read e.machine) :=
  (S.front x).choose

def Btoken (t : c.Tok) : c.Label → w.Role → List (Read e.machine) :=
  (S.back t).choose

def B (j : c.Label) : w.Role → List (Read e.machine) :=
  S.Btoken (e.token j) j

theorem leg_B (j : c.Label) (i : w.Role) :
    Leg s c.disk (c.N ^ 2)⁻¹ S.turn e.cut S.nB (S.turnPos j i)
      (w.dest e true w.J S.cutPos j i) (S.B j i) :=
  ((S.back _).choose_spec.1 j rfl i).leg

theorem placement_B (j : c.Label) (i : w.Role) :
    ∀ r ∈ S.B j i, IsPlacement c.M r.before :=
  ((S.leg_B j i).along.placement S.valid.enlarges.toRegular (.inl (S.place j i))).2.2

/-- Period path: A followed by B, possibly already in the next label. -/
def period (x : Scene c) (j : c.Label) (i : w.Role) : List (Read e.machine) :=
  S.A x j i ++ preReads (w.tail w.pivot x.G i)
    (S.B (w.advance e false w.pivot j i) (w.roll w.pivot i))

theorem trip_period (x : Scene c) (j : c.Label) (hj : e.token j = x.token) (i : w.Role) :
    Trip s x.D x.pin c.N⁻¹ e.cut e.cut (S.nA + S.nB)
      (w.posAt e S.cutPos x.G j i.castSucc)
      (w.posAt e S.cutPos x.G j i.succ)
      (S.period x j i) (i ∈ w.gaps x) := by
  rw [← w.pos_next, Wheel.posAt, dite_eq_left (show i.castSucc.val < w.Q from i.isLt)]
  exact (((S.front x).choose_spec.1 j hj i).relax c.inv_sq).then_leg
    ((S.leg_B _ _).pre (w.tail_frame s x _ _))

def root (j : c.Label) : Aut d := S.cutPos j w.first

def len : ℕ := w.Q * (S.nA + S.nB)

theorem trip_full (x : Scene c) (j : c.Label) (hj : e.token j = x.token) :
    Trip s x.D x.pin c.N⁻¹ e.cut e.cut S.len
      (S.root j) (x.G.trans (S.root (e.next j))) (collect (S.period x j)) x.gap := by
  have h := trip_collect (gap := x.gap) (w.posAt e S.cutPos x.G j)
    (fun _ => w.pos) (S.trip_period x j hj)
  rw [w.pos_zero, Wheel.posAt, Fin.val_last, dite_eq_right (Nat.lt_irrefl _)] at h
  exact h

/-! ## The scheme -/

/-- Portion of B for the coboundary. -/
def headB (j : c.Label) (i : w.Role) : List (Read e.machine) :=
  if i.val < w.H then S.B j i else []

def scheme (links : Bool → List (Read e.machine)) : Scheme e.machine where
  base := S.root
  len := S.len
  reads a := collect (S.period (e.scene a) a.src)
  chart j := collect (S.headB j)
  cal := S.meter.cal
  links := links

/-! ## The coboundary -/

theorem carry_tally (x : Scene c) (j : c.Label) (i : w.Role) (Y : Samples e.machine) :
    tally Y (S.headB j (w.roll w.pivot i)) + tally Y (S.period x j i)
      - readField x.G (tally Y (S.headB (e.next j) (w.roll w.pivot i)))
    = tally Y (S.A x j i) + tally Y (S.B j (w.roll w.pivot i)) := by
  rw [period, tally_append, tally_pre (w.tail_frame s x w.pivot i).exact (S.placement_B _ _)]
  simp only [Wheel.tail, Wheel.advance, Bool.false_eq_true, ↓reduceIte, headB, w.carry, ite_not]
  split
  · rw [tally_nil, readField_refl, map_zero, sub_zero, zero_add]
  · rw [← add_assoc, add_sub_cancel_right, add_comm]

def totalA (x : Scene c) : Bill e := fun j Y => ∑ i, tally Y (S.A x j i)

def totalB : Bill e := fun j Y => ∑ i, tally Y (S.B j i)

theorem splice_tally (x : Scene c) (j : c.Label) (Y : Samples e.machine) :
    tally Y (collect (S.headB j)) + tally Y (collect (S.period x j))
      - readField x.G (tally Y (collect (S.headB (e.next j))))
    = S.totalA x j Y + S.totalB j Y := by
  have rot (f : w.Role → List (Read e.machine)) :
      ∑ i, tally Y (f i) = ∑ i, tally Y (f (w.roll w.pivot i)) :=
    (Equiv.sum_comp (w.roll w.pivot) (fun i => tally Y (f i))).symm
  rw [tally_collect, tally_collect, tally_collect, totalA, totalB,
    rot (S.headB j), rot (S.headB (e.next j)), rot (S.B j), map_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => S.carry_tally x j i Y)

/-- Symbolic response simplifies after chart and scale corrections. -/
theorem response (links : Bool → List (Read e.machine)) (Y : Samples e.machine)
    (a : e.machine.Edge) :
    (S.scheme links).response Y a =
      S.totalA (e.scene a) a.src Y + S.totalB a.src Y
      - S.meter.charge Y • scaleError (e.scene a).G := by
  rw [← S.splice_tally]
  rfl

/-! ## Tests -/

theorem ledgerB (x : Scene c) :
    Ledger s x.mission (Fintype.card w.Role * (4 * S.nB)) S.totalB 0 := by
  obtain ⟨sig, h⟩ := (S.back x.token).choose_spec.2
  refine ⟨sig, fun _ j hj Y hY => ?_⟩
  change e.token j = x.token at hj
  obtain ⟨h₁, h₂⟩ := h trivial j hj Y hY
  simp only [totalB, B, hj]
  exact ⟨fun ha => (h₁ ha).restrict (x.sub_disk s),
    fun hy => (h₂ hy).restrict (x.sub_disk s)⟩

theorem ledger (x : Scene c) :
    Ledger s x.mission (4 * S.len) (S.totalA x + S.totalB) (scalePay S.fee x.G) := by
  have ha : Ledger s x.mission (Fintype.card w.Role * (4 * S.nA))
      (S.totalA x) (scalePay S.fee x.G) :=
    (S.front x).choose_spec.2
  have h := ha.add (S.ledgerB x)
  rw [add_zero, ← Nat.mul_add, ← Nat.mul_add, Fintype.card_fin, Nat.mul_left_comm] at h
  exact h

theorem match_response (links : Bool → List (Read e.machine)) {Y : Samples e.machine}
    (hY : Y.Valid s.k) {a b : e.machine.Edge} (hr : e.sharing.rel a b) :
    Near s a.K (8 * S.len) ((S.scheme links).response Y a) ((S.scheme links).response Y b) := by
  rcases hr.2.2 with rfl | ⟨ha, hb⟩
  · exact .refl
  obtain ⟨sig, h⟩ := S.ledger (e.scene a)
  have h₁ := (h id _ rfl Y hY).1 ha
  have h₂ := (h id _ hr.2.1.symm Y hY).1 hb
  rw [S.response, S.response, ← e.scene_eq hr, show 8 = 4 + 4 from rfl, Nat.add_mul]
  exact (h₁.trans h₂.symm).sub_right _

theorem shared_response (links : Bool → List (Read e.machine)) {Y : Samples e.machine}
    (hY : Y.Valid s.k) (hs : e.sharing.Shared Y) (a : e.machine.Edge) :
    Near s a.K (8 * S.len) ((S.scheme links).response Y a)
      ((S.fee a.src Y - S.meter.charge Y) • scaleError a.G) := by
  obtain ⟨_, h⟩ := S.ledger (e.scene a)
  have h' := (h id _ rfl Y hY).2 hs
  rw [S.response, sub_smul]
  exact (h'.sub_right _).mono (Nat.mul_le_mul_right _ (by decide))

theorem bound {K} {f g} (hf : Near s K (8 * S.len) f g) :
    ∀ x ∈ K, CBound s.k (f - g) x (c.M * s.ε) :=
  fun x hx => (hf x hx).mono (mul_le_mul_of_nonneg_right S.budget s.ε_nn)

theorem tests (links : Bool → List (Read e.machine)) :
    (S.scheme links).Tests e.sharing s.k (c.M * s.ε) where
  first hY _ _ hr := S.bound (S.match_response links hY hr)
  second {Y} hY hs a ha := by
    obtain ⟨z, hz⟩ := e.special_scaleError ha
    have h := S.shared_response links hY hs a
    rw [hz] at h
    exact ⟨_, S.bound h⟩
  third hY hs hf a := by
    have h := S.bound (S.shared_response links hY hs a)
    rw [S.exact_fee _ hY hs hf, sub_self, zero_smul, sub_zero] at h
    exact h

/-! ## Geometry -/

theorem through (links) (a : e.machine.Edge) :
    Leg s a.K c.N⁻¹ e.cut e.cut S.len (S.root a.src) (a.G.trans (S.root a.tgt))
      ((S.scheme links).reads a) :=
  (S.trip_full (e.scene a) a.src rfl).leg

theorem len_lb : 2 ≤ S.len :=
  w.two_le.trans (Nat.le_mul_of_pos_right _ S.pos)

theorem len_ub : (S.len : ℝ) ≤ c.M :=
  le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))) S.budget

theorem chart (links) (j : c.Label) :
    ∀ r ∈ (S.scheme links).chart j,
      IsPlacement c.M r.before ∧ r.Small s.k c.N⁻¹ c.disk := by
  intro r hr
  change r ∈ (List.ofFn (S.headB j)).flatten at hr
  obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  rw [headB] at hr
  split at hr
  · exact ⟨S.placement_B j i r hr, ((S.leg_B j i).relax c.inv_sq).small r hr⟩
  · exact (List.not_mem_nil hr).elim

theorem chart_length (links) (j : c.Label) : (((S.scheme links).chart j).length : ℝ) ≤ c.M := by
  apply le_trans (Nat.cast_le.mpr _) S.len_ub
  change (collect (S.headB j)).length ≤ w.Q * (S.nA + S.nB)
  apply length_collect_le
  intro i
  rw [headB]
  split
  · rw [(S.leg_B j i).length]
    exact Nat.le_add_left _ _
  · exact Nat.zero_le _

/-! ## Output -/

theorem unshift (a : Door d) {p q : c.Label} {f g : Aut d} {rs : List (Read e.machine)}
    (h : Reach c (a.band c.M false) p (a.ghost.G.trans f) rs q (a.ghost.G.trans g)) :
    Reach c (a.band c.M true) p f (preReads a.ghost.G.symm rs) q g where
  toPathOn := by
    have hp := h.toPathOn.pre (a.ghost_band_maps c.M)
    rwa [← Equiv.trans_assoc, Equiv.symm_trans_self,
      ← Equiv.trans_assoc, Equiv.symm_trans_self] at hp
  cost := by
    intro _ hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    intro x hx
    change ‖fderiv ℝ (fun z => r.before (a.ghost.G.symm z)) x‖ ≤ _
    have h' := h.cost r hr _ (a.ghost_band_maps c.M hx)
    rw [a.ghost_G] at h' ⊢
    simpa only [Equiv.addRight_symm_apply, fderiv_comp_add_right] using h'

theorem paths (a : Door d) (ha : a ∈ c.req.doors) :
    ∃ l r : List (Read e.machine), l ≠ [] ∧ r ≠ [] ∧ S.len = l.length + 1 + r.length ∧
      Reach c (a.band c.M false) e.cut (S.root c.gate) l c.gate (a.model c.M false) ∧
      Reach c (a.band c.M true) (e.next c.gate) (a.model c.M true) r e.cut
        (S.root (e.next c.gate)) := by
  -- Split the ghost excursion. Shift receiving arguments back to receiving coordinates.
  have h : c.N⁻¹ ≤ c.M ^ 2 :=
    (inv_le_one_of_one_le₀ c.one_le_N).trans (one_le_pow₀ c.one_le_M)
  obtain ⟨l, r, hl, hr, len, hl', hr'⟩ :=
    (S.trip_full (.ghost ⟨a, ha⟩) c.gate ((S.valid.air _).mpr rfl)).via h trivial
  exact ⟨l, _, hl, by simpa only [preReads, ne_eq, List.map_eq_nil_iff] using hr,
    by rwa [length_preReads], hl', unshift a hr'⟩

/-- A two-shift schedule yields a certified reproduction scheme. -/
public theorem certified :
    ∃ sch : Scheme e.machine,
      sch.base = (fun j => S.cutPos j w.first) ∧
      ∀ a ∈ c.req.doors, ∃ links,
        (sch.withLinks links).Certified c.req a s.k s.R c.N c.M (c.M * s.ε) := by
  refine ⟨S.scheme (fun _ => []), rfl, fun a ha => ?_⟩
  obtain ⟨l, r, hl0, hr0, hlen, hl, hr⟩ := S.paths a ha
  let links := fun b : Bool => if b then r else l
  refine ⟨links, show (S.scheme links).Certified _ _ _ _ _ _ _ from {
    valid := s.roomy.problem
    door := ha
    clean := fun i => s.config.clean _
    divides := by
      change Nat.card c.Label ∣ S.len
      rw [S.duration]
      exact dvd_mul_left ..
    link_cost := by rintro (_ | _); exact hl.cost; exact hr.cost
    link_convex := by rintro (_ | _); exact hl.convex; exact hr.convex
    convex_q := S.meter.convex_q
    convex_p := S.meter.convex_p
    radix := s.two_le_M
    enlarges := S.valid.enlarges
    len_lb := S.len_lb
    len_ub := S.len_ub
    length := fun a => (List.length_map _).trans (S.through links a).length
    trail := fun a => (S.through links a).trail
    send := hl.trail
    recv := hr.trail
    link_length := ?_
    base := S.base.placement
    chart := fun j r hr => (S.chart links j r hr).1
    coeff := S.meter.coeff
    cal_q := S.meter.q
    cal_p := S.meter.p
    through_along := fun a => (S.through links a).along
    send_along := hl.along
    recv_along := hr.along
    disk_size := s.roomy.radius
    bounded := fun a => ((e.scene a).frame s).bound
    base_in := S.base.inside
    separate := S.base.separate
    shrink := S.base.shrink
    through_small := fun a => (S.through links a).small
    chart_small := fun j r hr => (S.chart links j r hr).2
    link_inside := by rintro (_ | _); exact hl.fits; exact hr.fits
    chart_length := S.chart_length links
    coeff_bound := S.meter.coeff_bound
    tests := ⟨_, S.tests links⟩
  }⟩
  intro b
  have hb : links b ≠ [] ∧ (links b).length ≤ S.len := by
    cases b
    · exact ⟨hl0, show l.length ≤ S.len by omega⟩
    · exact ⟨hr0, show r.length ≤ S.len by omega⟩
  rw [Scheme.linkPath, List.length_map]
  exact ⟨List.length_pos_iff.mpr hb.1, (Nat.cast_le.mpr hb.2).trans S.len_ub⟩

end Shifts
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
