module
public import OAI.MathematicalPhysics.NewtonianGravity.One.Control

/-!
# Route operations and propagation of reachable subspaces

Paper I §B. Elementary concatenation, reversal, and rank
monotonicity. A `Tour` bundles a round trip with durations (common
units).
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM
    OAI.MathematicalPhysics.NewtonianGravity.One.FastRow

namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {p P Q : ℕ} {m : Mass (SplitIx p)} {g : Gain}

open RowEnd

namespace Route

variable {r : Route p P} {s : Route p Q} {j : Fin p}
variable {t : Fin P → ℝ} {u : Fin Q → ℝ}

def Pos (t : Fin P → ℝ) : Prop := ∀ i, 0 < t i

def Visits (r : Route p P) (j : Fin p) : Prop := ∃ i, (r i).leaf = j

def Starts (r : Route p P) (j : Fin p) : Prop :=
  ∃ h : 0 < P, r ⟨0, h⟩ = ⟨j, false⟩

lemma Starts.visits (h : r.Starts j) : r.Visits j := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, congrArg Leg.leaf h⟩

lemma Visits.pos (h : r.Visits j) : 0 < P :=
  let ⟨i, _⟩ := h; i.pos

lemma symplectic_total (r : Route p P) (hm : m.Pos) (ht : Pos t) :
    (r.total m 1 t).Symplectic := by
  rw [symplectic_iff_multiplies]
  simpa only [Gain.multiplier_one, one_pow] using r.multiplies_total hm ht 1

lemma station_last (r : Route p P) : r.station (Fin.last _) = none :=
  Fin.lastCases_last

lemma station_at (r : Route p P) (i : Fin P) :
    r.station i.castSucc = (r i).src :=
  Fin.lastCases_castSucc _

/-! ### Append -/

def append (r : Route p P) (s : Route p Q) : Route p (P+Q) := Fin.append r s

lemma append_left (r : Route p P) (s : Route p Q) (i : Fin P) :
    r.append s (i.castAdd Q) = r i := Fin.append_left ..

lemma append_right (r : Route p P) (s : Route p Q) (i : Fin Q) :
    r.append s (i.natAdd P) = s i := Fin.append_right ..

lemma Visits.left (h : r.Visits j) (s : Route p Q) : (r.append s).Visits j := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.castAdd Q, by rw [append_left, hi]⟩

lemma Visits.right (h : s.Visits j) (r : Route p P) : (r.append s).Visits j := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.natAdd P, by rw [append_right, hi]⟩

lemma Starts.append (h : r.Starts j) (s : Route p Q) : (r.append s).Starts j := by
  obtain ⟨hp, h0⟩ := h
  exact ⟨by omega, (append_left _ _ ⟨0, hp⟩).trans h0⟩

lemma Pos.append (ht : Pos t) (hu : Pos u) : Pos (Fin.append t u) := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact ht _
  | right i => rw [Fin.append_right]; exact hu _

-- Same inclusions, at visits rather than edges.
def left (Q : ℕ) (i : Fin (P+1)) : Fin (P+Q+1) :=
  ⟨i, by omega⟩

def right (P : ℕ) (i : Fin (Q+1)) : Fin (P+Q+1) :=
  i.natAdd P

lemma left_zero : left (P := P) Q 0 = 0 := rfl

lemma left_last : left Q (Fin.last P) = right P (Q := Q) 0 := rfl

lemma right_last : right P (Fin.last Q) = Fin.last _ := rfl

lemma left_castSucc (i : Fin P) : left Q i.castSucc = (i.castAdd Q).castSucc := rfl

lemma right_castSucc (i : Fin Q) : right P i.castSucc = (i.natAdd P).castSucc := rfl

lemma left_succ (i : Fin P) : left Q i.succ = (i.castAdd Q).succ := rfl

lemma right_succ (i : Fin Q) : right P i.succ = (i.natAdd P).succ := rfl

lemma Round.append (hr : r.Round) (hs : s.Round) : (r.append s).Round := by
  have rgt (i) : (r.append s).station (right P i) = s.station i := by
    cases i using Fin.lastCases with
    | last => rw [right_last, station_last, station_last]
    | cast i => rw [right_castSucc, station_at, station_at, append_right]
  have lft (i) : (r.append s).station (left Q i) = r.station i := by
    cases i using Fin.lastCases with
    | last => rw [left_last, rgt, hs.start, station_last]
    | cast i => rw [left_castSucc, station_at, station_at, append_left]
  refine ⟨(lft 0).trans hr.start, fun i => ?_⟩
  cases i using Fin.addCases with
  | left i => rw [append_left, hr.arrives, ← left_succ, lft]
  | right i => rw [append_right, hs.arrives, ← right_succ, rgt]

section
variable (r s m g t u)

lemma pre_left (i) :
    (r.append s).pre m g (Fin.append t u) (left Q i) = r.pre m g t i := by
  induction i using Fin.induction with
  | zero => rw [left_zero, pre_zero, pre_zero]
  | succ i ih =>
    rw [left_succ, pre_succ, pre_succ, append_left, Fin.append_left, ← left_castSucc, ih]

lemma pre_right (i) :
    (r.append s).pre m g (Fin.append t u) (right P i) = s.pre m g u i * r.total m g t := by
  induction i using Fin.induction with
  | zero => rw [← left_last, pre_left, pre_zero, one_mul]; rfl
  | succ i ih =>
    rw [right_succ, pre_succ, pre_succ, append_right, Fin.append_right, ← right_castSucc, ih,
      mul_assoc]

lemma total_append :
    (r.append s).total m g (Fin.append t u) = s.total m g u * r.total m g t := by
  rw [total, ← right_last, pre_right]
  rfl

end

/-! ### Reverse -/

def reverse (r : Route p P) : Route p P :=
  fun i => (r i.rev).reverse

def rt (t : Fin P → ℝ) (i : Fin P) : ℝ := t i.rev

lemma Visits.reverse (h : r.Visits j) : r.reverse.Visits j := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.rev, by rw [Route.reverse, Fin.rev_rev, Leg.reverse_leaf, hi]⟩

lemma Round.reverse (h : r.Round) : r.reverse.Round := by
  have st (i) : r.reverse.station i = r.station i.rev := by
    cases i using Fin.lastCases with
    | last => rw [station_last, Fin.rev_last, h.start]
    | cast i => rw [station_at, Fin.rev_castSucc, Route.reverse, Leg.reverse_src, h.arrives]
  refine ⟨by rw [st, Fin.rev_zero, station_last], fun i => ?_⟩
  rw [st, Fin.rev_succ, station_at, Route.reverse, Leg.reverse_dst]

local notation "J" => (SiteRow.rev : RowEnd p)

lemma reverse_total (r : Route p P) (hm : m.Pos) (ht : Pos t) :
    r.reverse.total m 1 (rt t) = J * (r.total m 1 t).inverse * J := by
  have h (x) (i) :
      r.reverse.pre m 1 (rt t) i (J (r.total m 1 t x)) = J (r.pre m 1 t i.rev x) := by
    induction i using Fin.induction with
    | zero => rw [pre_zero, Fin.rev_zero]; rfl
    | succ i ih =>
      rw [pre_succ, mul_apply_eq_comp, ih, Fin.rev_castSucc, Fin.rev_succ, pre_succ,
        mul_apply_eq_comp, reverse, rt, Leg.stepS_one, Leg.stepS_one]
      exact (r i.rev).S_reverse hm (ht _) _
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  have hx := h ((r.total m 1 t).inverse (J x)) (Fin.last _)
  rw [(r.symplectic_total hm ht).isInvertible.self_apply_inverse, SiteRow.rev_rev, Fin.rev_last,
      pre_zero] at hx
  exact hx

end Route

/-! ### Reach propagation -/

namespace RowEnd

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → RowEnd p} {h : F → RowEnd p} {x : E} {y : F}
  {A B X : RowEnd p} {u : E → F}

def reach (f : E → RowEnd p) (x : E) : Submodule ℝ (RowEnd p) :=
  LinearMap.range (logDiff f x).toLinearMap

lemma full_iff : Full f x ↔ Symp.spAlg (Ω p) ≤ reach f x :=
  ⟨fun hf X => hf X, fun hf _ hx => hf hx⟩

lemma full_of_transport (hf : Full f x) {c : ℝ} (ha : A.Multiplies c) (hc : c ≠ 0)
    (hr : ∀ X ∈ reach f x, transport A X ∈ reach h y) :
    Full h y := by
  intro X hX
  have hz := (ha.inverse hc).ham_transport (inv_ne_zero hc) hX
  rw [← transport_transport_inverse (ha.isInvertible hc) X]
  exact hr _ (hf _ hz)

-- Pull along a parameter map. We need left and right propagation,
-- and both (rescaling).
lemma reach_pull (ha : A.IsInvertible) (hi : (f x).IsInvertible)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h (u x))
    (hu : DifferentiableAt ℝ u x) (he : ∀ z, h (u z) = A * (f z * B))
    (hX : X ∈ reach f x) :
    transport B X ∈ reach h (u x) := by
  obtain ⟨v, rfl⟩ := hX
  refine ⟨fderiv ℝ u x v, ?_⟩
  change logDiff h (u x) _ = transport B (logDiff f x v)
  have hb : DifferentiableAt ℝ (fun z => f z * B) x := hf.mul_const _
  rw [← logDiff_comp hh hu, funext he, logDiff_mul (differentiableAt_const A) hb ha,
    logDiff_const, map_zero, add_zero, logDiff_mul hf (differentiableAt_const B) hi,
    logDiff_const, zero_add]

lemma reach_left (ha : A.IsInvertible) (hi : (f x).IsInvertible)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h (u x))
    (hu : DifferentiableAt ℝ u x) (he : ∀ z, h (u z) = A * f z) :
    reach f x ≤ reach h (u x) := by
  intro X hX
  rw [← transport_one X]
  exact reach_pull ha hi hf hh hu (fun z => by rw [he, mul_one]) hX

end RowEnd

namespace Route

section
variable (r : Route p P) (s : Route p Q) {t : Fin P → ℝ} {u : Fin Q → ℝ}
    (hm : m.Pos) (hg : g.Pos) (ht : Pos t) (hu : Pos u)
include hm hg ht hu

lemma reach_append_left :
    reach (r.total m g) t ≤ reach ((r.append s).total m g) (Fin.append t u) := by
  refine reach_left (u := fun v => Fin.append v u) (s.isInvertible_total hm hg hu)
    (r.isInvertible_total hm hg ht) (r.differentiableAt_total hm hg ht)
    ((r.append s).differentiableAt_total hm hg (ht.append hu)) ?_ (fun v => total_append ..)
  rw [differentiableAt_pi]
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact differentiableAt_apply ..
  | right i => simp only [Fin.append_right]; exact differentiableAt_const _

lemma reach_append_right {X : RowEnd p} (hX : X ∈ reach (s.total m g) u) :
    transport (r.total m g t) X ∈ reach ((r.append s).total m g) (Fin.append t u) := by
  refine reach_pull (u := Fin.append t) symplectic_one.isInvertible
    (s.isInvertible_total hm hg hu) (s.differentiableAt_total hm hg hu)
    ((r.append s).differentiableAt_total hm hg (ht.append hu)) ?_ ?_ hX
  · rw [differentiableAt_pi]
    intro i
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact differentiableAt_const _
    | right i => simp only [Fin.append_right]; exact differentiableAt_apply ..
  · intro v
    rw [total_append, one_mul]

lemma full_append_left (h : Full (r.total m g) t) :
    Full ((r.append s).total m g) (Fin.append t u) :=
  full_iff.mpr ((full_iff.mp h).trans (r.reach_append_left s hm hg ht hu))

lemma full_append_right (h : Full (s.total m g) u) :
    Full ((r.append s).total m g) (Fin.append t u) :=
  full_of_transport h (r.multiplies_total hm ht g) (pow_ne_zero _ hg.multiplier_pos.ne')
    (fun _ => r.reach_append_right s hm hg ht hu)

end

lemma reach_le (r : Route p P) {t : Fin P → ℝ} (hm : m.Pos) (hg : g.Pos) (ht : Pos t) :
    reach (r.total m g) t ≤ Symp.spAlg (Ω p) := by
  rintro _ ⟨v, rfl⟩
  exact ham_logDiff (r.differentiableAt_total hm hg ht)
    (pow_ne_zero _ hg.multiplier_pos.ne')
    ((eventually_pos ht).mono fun _ hu => r.multiplies_total hm hu g) v

end Route

/-! ### Tours -/

/-- A base-to-base route and positive durations, in common units. -/
structure Tour (p : ℕ) where
  len : ℕ
  r : Route p len
  round : r.Round
  t : Fin len → ℝ
  pos : Route.Pos t

namespace Tour

variable (U V : Tour p)

def append : Tour p :=
  ⟨_, U.r.append V.r, U.round.append V.round, _, U.pos.append V.pos⟩

def reverse : Tour p :=
  ⟨_, U.r.reverse, U.round.reverse, Route.rt U.t, fun i => U.pos i.rev⟩

def mat (m : Mass (SplitIx p)) := U.r.total m 1 U.t

def space (m : Mass (SplitIx p)) := reach (U.r.total m 1) U.t

def Full (m : Mass (SplitIx p)) := RowEnd.Full (U.r.total m 1) U.t

lemma mat_append (m) :
    (U.append V).mat m = V.mat m * U.mat m :=
  Route.total_append ..

lemma len_append : (U.append V).len = U.len + V.len := rfl

variable (hm : m.Pos)
include hm

lemma symplectic : (U.mat m).Symplectic :=
  U.r.symplectic_total hm U.pos

lemma mat_reverse :
    U.reverse.mat m = SiteRow.rev * (U.mat m).inverse * SiteRow.rev :=
  U.r.reverse_total hm U.pos

lemma space_append_left :
    U.space m ≤ (U.append V).space m :=
  U.r.reach_append_left V.r hm Gain.pos_one U.pos V.pos

lemma space_append_right {X : RowEnd p} (h : X ∈ V.space m) :
    transport (U.mat m) X ∈ (U.append V).space m :=
  U.r.reach_append_right V.r hm Gain.pos_one U.pos V.pos h

lemma full_append_left (h : U.Full m) :
    (U.append V).Full m :=
  U.r.full_append_left V.r hm Gain.pos_one U.pos V.pos h

lemma full_append_right (h : V.Full m) :
    (U.append V).Full m :=
  U.r.full_append_right V.r hm Gain.pos_one U.pos V.pos h

end Tour

/-! ### Elementary loop -/

def Leg.out (j : Fin p) : Leg p := ⟨j, false⟩

-- In common units.
lemma Leg.step_one_eq (l : Leg p) (m) :
    l.stepS m 1 = l.S m :=
  funext fun t => ContinuousLinearMap.ext (l.stepS_one m t)

lemma Leg.isInvertible_S (l : Leg p) (hm : m.Pos) {t : ℝ} (ht : 0 < t) :
    (l.S m t).IsInvertible := by
  rw [← step_one_eq]
  exact l.isInvertible_stepS hm Gain.pos_one ht

lemma Leg.differentiableAt_S (l : Leg p) (hm : m.Pos) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (l.S m) t := by
  rw [← step_one_eq]
  exact (l.hasDerivAt_stepS hm Gain.pos_one ht).differentiableAt

namespace Route

def loop (j : Fin p) : Route p 2 :=
  ![Leg.out j, (Leg.out j).reverse]

def loopTimes (t : ℝ) : Fin 2 → ℝ := ![t, 1]

lemma round_loop (j : Fin p) : (loop j).Round := by
  refine ⟨?_, fun i => ?_⟩
  · rfl
  · fin_cases i <;> rfl

lemma pos_loop {t : ℝ} (ht : 0 < t) : Pos (loopTimes t) := by
  intro i
  fin_cases i
  · exact ht
  · exact zero_lt_one

lemma total_loop (j : Fin p) (m) (t) :
    (loop j).total m 1 (loopTimes t) = (Leg.out j).reverse.S m 1 * (Leg.out j).S m t := by
  have h0 : (loop j).pre m 1 (loopTimes t) (0 : Fin 2).castSucc = 1 :=
    pre_zero ..
  have h1 : (loop j).pre m 1 (loopTimes t) (0 : Fin 2).succ = (Leg.out j).S m t := by
    rw [pre_succ, h0, mul_one, Leg.step_one_eq]
    rfl
  rw [total, show Fin.last 2 = (1 : Fin 2).succ from rfl, pre_succ,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, h1, Leg.step_one_eq]
  rfl

end Route

namespace Tour

def loop (j : Fin p) {t : ℝ} (ht : 0 < t) : Tour p :=
  ⟨_, _, Route.round_loop j, _, Route.pos_loop ht⟩

lemma starts_loop (j : Fin p) {t : ℝ} (ht : 0 < t) :
    (loop j ht).r.Starts j :=
  ⟨by change 0 < 2; decide, rfl⟩

lemma space_loop (j : Fin p) (hm : m.Pos) {t : ℝ} (ht : 0 < t) :
    reach ((Leg.out j).S m) t ≤ (loop j ht).space m := by
  have hu : DifferentiableAt ℝ Route.loopTimes t := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_const (1 : ℝ)
  have h := reach_left ((Leg.out j).reverse.isInvertible_S hm zero_lt_one)
    ((Leg.out j).isInvertible_S hm ht)
    ((Leg.out j).differentiableAt_S hm ht)
    ((Route.loop j).differentiableAt_total hm Gain.pos_one (Route.pos_loop ht)) hu
    (Route.total_loop j m)
  exact h

end Tour

/-! ### Conjugation invariance and commutators -/

private lemma differential_mem {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (hd : DifferentiableAt ℝ f x)
    (S : Submodule ℝ F) (h : ∀ᶠ y in 𝓝 x, f y ∈ S) (v : E) :
    fderiv ℝ f x v ∈ S := by
  have := S.closed_of_finiteDimensional
  apply (Submodule.Quotient.mk_eq_zero S).mp
  have he : S.mkQL ∘ f =ᶠ[𝓝 x] fun _ => 0 :=
    h.mono fun y hy => (Submodule.Quotient.mk_eq_zero S).mpr hy
  have hz := (S.mkQL.hasFDerivAt.comp x hd.hasFDerivAt).unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun hz v

namespace RowEnd

/-- Invariance of reach under transport by nearby values implies Lie closure. -/
lemma reach_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → RowEnd p} {x : E}
    (hf : DifferentiableAt ℝ f x) (hi : ∀ᶠ y in 𝓝 x, (f y).IsInvertible)
    {Z : RowEnd p} (hZ : ∀ᶠ y in 𝓝 x, transport (f y) Z ∈ reach f x)
    {X Y : RowEnd p} (hY : transport (f x) Z = Y) (hX : X ∈ reach f x) :
    Y * X - X * Y ∈ reach f x := by
  obtain ⟨v, hX⟩ := hX
  let b (y) := transport (f y) Z
  have hix := hi.self_of_nhds
  have hb : DifferentiableAt ℝ b x :=
    (((hix.contDiffAt_map_inverse.differentiableAt one_ne_zero).comp x hf).mul_const Z).mul hf
  have he : (fun y => f y * b y) =ᶠ[𝓝 x] fun y => Z * f y :=
    hi.mono fun y hy => mul_transport hy _
  have hv : f x * fderiv ℝ b x v + fderiv ℝ f x v * b x = Z * fderiv ℝ f x v := by
    rw [← D_mul hf hb, he.fderiv_eq, D_mul (differentiableAt_const Z) hf,
      fderiv_const_apply, zero_apply, zero_mul, add_zero]
  have hx : f x * X = fderiv ℝ f x v := hX ▸ mul_logDiff hix _
  change b x = Y at hY
  have hc : Y * X - X * Y = fderiv ℝ b x v := by
    apply left_cancel hix
    have hy : f x * b x = Z * f x := he.self_of_nhds
    rw [mul_sub, ← hY, ← mul_assoc, hy, mul_assoc, hx, ← mul_assoc, hx]
    exact sub_eq_of_eq_add hv.symm
  rw [hc]
  exact differential_mem hb _ hZ _

end RowEnd

/-! ### Maximal reachable space -/

namespace Tour

/-- Tour of greatest rank. -/
def Best (W : Tour p) (m : Mass (SplitIx p)) : Prop :=
  ∀ V : Tour p, Module.finrank ℝ (V.space m) ≤ Module.finrank ℝ (W.space m)

lemma exists_best [NeZero p] (m : Mass (SplitIx p)) : ∃ W : Tour p, W.Best m := by
  let : Nonempty (Tour p) := ⟨loop 0 zero_lt_one⟩
  let rank (W : Tour p) := Module.finrank ℝ (W.space m)
  have hb : BddAbove (Set.range rank) := by
    refine ⟨Module.finrank ℝ (RowEnd p), ?_⟩
    rintro _ ⟨V, rfl⟩
    exact (V.space m).finrank_le
  obtain ⟨W, hW⟩ := Nat.sSup_mem (Set.range_nonempty rank) hb
  exact ⟨W, fun V => (le_csSup hb (Set.mem_range_self V)).trans_eq hW.symm⟩

variable {W : Tour p} (h : W.Best m) (hm : m.Pos)
include h hm

lemma Best.pull (V : Tour p) {X : RowEnd p} (hX : X ∈ V.space m) :
    transport (W.mat m) X ∈ W.space m := by
  have e := Submodule.eq_of_le_of_finrank_le (W.space_append_left V hm) (h _)
  rw [e]
  exact W.space_append_right V hm hX

lemma Best.pull_onto {X : RowEnd p} (hX : X ∈ W.space m) :
    ∃ Y ∈ W.space m, transport (W.mat m) Y = X := by
  let L : (W.space m) →ₗ[ℝ] (W.space m) :=
    (transport (W.mat m)).toLinearMap.restrict (fun _ => h.pull hm W)
  have hi : Function.Injective L := fun _ _ e =>
    Subtype.ext (transport_injective (W.symplectic hm).isInvertible (congrArg Subtype.val e))
  obtain ⟨Y, hY⟩ := LinearMap.surjective_of_injective hi ⟨X, hX⟩
  exact ⟨Y, Y.property, congrArg Subtype.val hY⟩

lemma Best.greatest (V : Tour p) : V.space m ≤ W.space m := by
  intro X hX
  obtain ⟨Y, hy, he⟩ := h.pull_onto hm (h.pull hm V hX)
  exact (transport_injective (W.symplectic hm).isInvertible he) ▸ hy

lemma Best.invariant (V : Tour p) {X : RowEnd p} (hX : X ∈ W.space m) :
    transport (V.mat m) X ∈ W.space m :=
  h.greatest hm (V.append W) (V.space_append_right W hm hX)

lemma Best.comm {X Y : RowEnd p} (hX : X ∈ W.space m) (hY : Y ∈ W.space m) :
    X * Y - Y * X ∈ W.space m := by
  obtain ⟨Z, hz, he⟩ := h.pull_onto hm hX
  refine reach_comm (W.r.differentiableAt_total hm Gain.pos_one W.pos) ?_ ?_ he hY
  · exact (Route.eventually_pos W.pos).mono fun _ hu => (W.r.symplectic_total hm hu).isInvertible
  · exact (Route.eventually_pos W.pos).mono fun u hu => h.invariant hm { W with t := u, pos := hu } hz

end Tour
end OAI.MathematicalPhysics.NewtonianGravity.One
