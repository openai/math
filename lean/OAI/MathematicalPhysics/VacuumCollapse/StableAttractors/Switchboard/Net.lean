module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Tests
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Grouping periods & the ideal reset

We prove algebraic facts for [V] I6.2.

* Assume covariance for the coefficients under grouping `m`
  short periods to one long (`Grouped`). Then net trajectories
  correspond exactly under a natural stretching procedure.
* Thus success is preserved under grouping.
* If instead the short net has read & write rank and its taps are
  ordered for cancellation, there is successful forward wiring for
  any grouping with sufficiently large `m` (`Kit.estimate`, `Kit.wiring_success`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Net

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open Set Filter
open scoped Accelerate FastAdditive

open scoped EvRW

variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

abbrev Bank (m : ℕ) (I : Type) := Fin m × I

/-- Restrict to short period number `i` (or return zero if out of range). -/
def piece (i : ℕ) : Wiring (Bank m I) I :=
  if h : i < m then pull (fun x => (⟨i, h⟩, x)) else 0

lemma piece_at {i : ℕ} (hi : i < m) (u : Vec (Bank m I)) (x : I) :
    piece i u x = u (⟨i, hi⟩, x) := by
  rw [piece, dite_eq_left hi]
  rfl

lemma piece_unit {i : ℕ} (hi : i < m) (j : Fin m) (x : I) :
    piece i (unit (j, x)) = if i = j.val then unit x else 0 := by
  classical
  funext y
  rw [piece_at hi, unit_apply]
  simp only [Prod.mk.injEq, Fin.ext_iff, ite_apply, unit_apply, Pi.zero_apply, ite_and]

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Assemble all columns of a linear map by shorter blocks. -/
private lemma assemble (M : Vec (Bank m I) →L[ℝ] U) (f : ℕ → Vec I →L[ℝ] U)
    (h : ∀ (j : Fin m) x, M (unit (j, x)) = f j (unit x)) (u : Vec (Bank m I)) :
    M u = ∑ j ∈ Finset.range m, f j (piece j u) := by
  rw [expand_map M, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [expand_map (f i)]
  simp only [h, piece_at i.isLt]

/-- Clock and coefficient identities under grouping. State is
identified by `e`. Transfer identities distinguish the long positive
lags from three cases at lag zero. In `past`, the extra term
corresponds to the unstable rank. -/
structure Grouped (n : Net U I J) (d : Net V (Bank m I) (Bank m J))
    (e : U ≃L[ℝ] V) : Prop where
  pos : 0 < m
  clock (x) : d.clock (e x) = e ((n.clock ^ m) x)
  send (j : Fin m) (y) :
    d.clock (d.send (unit (j, y))) =
      e ((n.clock ^ (m-j.val)) (n.send (unit y)))
  hear (i : Fin m) (x) :
    piece i (d.hear (e x)) = n.hear ((n.clock ^ i.val) x)
  late (k : ℕ) (hk : 0 < k) (i j : Fin m) (y) :
    piece i (d.transfer k (unit (j, y))) = n.transfer (m*k+i.val-j.val) (unit y)
  past (i j : Fin m) (h : j < i) (y) :
    piece i (d.transfer 0 (unit (j, y))) =
      n.transfer (i.val-j.val) (unit y) +
        n.hear ((n.clock ^ (i.val-j.val)) (n.send (unit y)))
  same (i : Fin m) (y) :
    piece i (d.transfer 0 (unit (i, y))) = n.transfer 0 (unit y)
  future (i j : Fin m) (h : i < j) (y) :
    piece i (d.transfer 0 (unit (j, y))) = 0

variable (n : Net U I J) {d : Net V (Bank m I) (Bank m J)} (e : U ≃L[ℝ] V)

/-- Within-block input contributions to state `i`. -/
def deposits (u : Vec (Bank m J)) (i : ℕ) : U :=
  ∑ j ∈ Finset.range i, (n.clock ^ (i-j)) (n.send (piece j u))

/-- Fill in the state, exactly, within a block. The end-state (`i = m`)
is exactly the one prescribed by the long update; so any mismatch in
state update will appear just between blocks. -/
def fill (p : Point V (Bank m J)) (i : ℕ) : U :=
  (n.clock ^ i) (e.symm p.1) + n.deposits p.2 i

lemma fill_zero (p : Point V (Bank m J)) :
    n.fill e p 0 = e.symm p.1 := by
  rw [fill, deposits, Finset.range_zero, Finset.sum_empty, pow_zero, add_zero]
  rfl

lemma fill_succ (p : Point V (Bank m J)) (i : ℕ) :
    n.fill e p (i+1) = n.step (n.fill e p i) (piece i p.2) := by
  rw [fill, step, fill, deposits, deposits, Finset.sum_range_succ, pow_succ',
    Nat.add_sub_cancel_left, pow_one, map_add, map_add, map_sum, ← add_assoc]
  have eq : ∑ j ∈ Finset.range i, (n.clock ^ (i+1-j)) (n.send (piece j p.2)) =
      ∑ j ∈ Finset.range i, n.clock ((n.clock ^ (i-j)) (n.send (piece j p.2))) := by
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show i+1-j = i-j+1 by omega, pow_succ']
    rfl
  rw [eq]
  rfl

def stretch (z : Path V (Bank m J)) : Path U J :=
  fun t => (n.fill e (z (t/m)) (t%m), piece (t%m) (z (t/m)).2)

lemma stretch_at (z : Path V (Bank m J)) (k : ℕ) {i : ℕ} (hi : i < m) :
    n.stretch e z (m*k+i) = (n.fill e (z k) i, piece i (z k).2) := by
  have hm := Nat.zero_lt_of_lt hi
  rw [stretch, Nat.mul_add_div hm, Nat.mul_add_mod, Nat.div_eq_of_lt hi,
    Nat.mod_eq_of_lt hi, Nat.add_zero]

lemma stretch_start (hm : 0 < m) (z : Path V (Bank m J)) (k : ℕ) :
    (n.stretch e z (m*k)).1 = e.symm (z k).1 := by
  rw [← Nat.add_zero (m*k), stretch_at _ _ _ _ hm, fill_zero]

namespace Grouped

variable {n e}
variable (h : n.Grouped d e)
include h

lemma fill_end (p : Point V (Bank m J)) : n.fill e p m = e.symm (d.step p.1 p.2) := by
  apply e.injective
  rw [fill, step, deposits, e.apply_symm_apply, map_add, map_add, map_sum, ← h.clock,
    e.apply_symm_apply]
  exact congrArg _ (assemble (d.clock.comp d.send)
    (fun j => e.toContinuousLinearMap.comp ((n.clock ^ (m-j)).comp n.send))
    h.send p.2).symm

/-- Long direct term accounts for all short within-block memory, including
the states filled in above. Assemble columns in three cases
(`j < i` / `=` / `>`). -/
lemma transfer_now {i : ℕ} (hi : i < m) (u : Vec (Bank m J)) :
    piece i (d.transfer 0 u) =
      n.hear (n.deposits u i) + n.transfer 0 (piece i u) +
      ∑ j ∈ Finset.range i, n.transfer (i-j) (piece j u) := by
  let f (j : ℕ) :=
    if j < i then n.transfer (i-j) + n.hear.comp ((n.clock ^ (i-j)).comp n.send)
    else if j = i then n.transfer 0 else 0
  have all : piece i (d.transfer 0 u) = ∑ j ∈ Finset.range m, f j (piece j u) := by
    refine assemble ((piece i).comp (d.transfer 0)) f ?_ u
    rintro ⟨j, hj⟩ y
    dsimp only [f, ContinuousLinearMap.comp_apply]
    rcases lt_trichotomy j i with hj' | rfl | hj'
    · rw [ite_eq_left hj']
      exact h.past ⟨i, hi⟩ ⟨j, hj⟩ hj' y
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      exact h.same ⟨j, hj⟩ y
    · rw [ite_eq_right hj'.not_gt, ite_eq_right hj'.ne']
      exact h.future ⟨i, hi⟩ ⟨j, hj⟩ hj' y
  have trim : ∑ j ∈ Finset.range (i+1), f j (piece j u) =
      ∑ j ∈ Finset.range m, f j (piece j u) := by
    apply Finset.sum_subset (Finset.range_mono hi)
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    have hj' : i < j := hj
    dsimp only [f]
    rw [ite_eq_right hj'.not_gt, ite_eq_right hj'.ne']
    rfl
  have now : f i = n.transfer 0 := by
    dsimp only [f]
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have prev : ∑ j ∈ Finset.range i, f j (piece j u) =
      (∑ j ∈ Finset.range i, n.transfer (i-j) (piece j u)) + n.hear (n.deposits u i) := by
    rw [deposits, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [f]
    rw [ite_eq_left (Finset.mem_range.mp hj)]
    rfl
  rw [all, ← trim, Finset.sum_range_succ, now, prev, add_assoc, add_comm]

omit h in
private lemma sum_mul_range {G : Type} [AddCommMonoid G] (f : ℕ → G) (m k : ℕ) :
    ∑ i ∈ Finset.range (m*k), f i =
      ∑ b ∈ Finset.range k, ∑ j ∈ Finset.range m, f (m*b+j) := by
  induction k with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma prior (z : Path V (Bank m J)) (k : ℕ) {i : ℕ} (hi : i < m) :
    ∑ r ∈ Finset.range (m*k), n.transfer (m*k+i-r) (n.stretch e z r).2 =
      ∑ b ∈ Finset.range k, piece i (d.transfer (k-b) (z b).2) := by
  rw [sum_mul_range]
  apply Finset.sum_congr rfl
  intro b hb
  replace hb := Finset.mem_range.mp hb
  refine Eq.trans ?_ (assemble ((piece i).comp (d.transfer (k-b)))
    (fun j => n.transfer (m*(k-b)+i-j))
    (h.late (k-b) (Nat.sub_pos_of_lt hb) ⟨i, hi⟩) (z b).2).symm
  apply Finset.sum_congr rfl
  intro j hj
  have lag : m*k+i-(m*b+j) = m*(k-b)+i-j := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left m hb.le
    omega
  rw [lag, stretch_at _ _ _ _ (Finset.mem_range.mp hj)]

theorem output_id (z : Path V (Bank m J)) (k : ℕ) {i : ℕ} (hi : i < m) :
    n.output (n.stretch e z) (m*k+i) = piece i (d.output z k) := by
  have shelf :
      ∑ j ∈ Finset.range i, n.transfer (m*k+i-(m*k+j)) (n.stretch e z (m*k+j)).2 =
      ∑ j ∈ Finset.range i, n.transfer (i-j) (piece j (z k).2) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [stretch_at _ _ _ _ ((Finset.mem_range.mp hj).trans hi), Nat.add_sub_add_left]
  have read : piece i (d.hear (z k).1) = n.hear ((n.clock ^ i) (e.symm (z k).1)) := by
    simpa only [e.apply_symm_apply] using h.hear ⟨i, hi⟩ (e.symm (z k).1)
  rw [output, Finset.sum_range_add, h.prior _ _ hi, shelf, stretch_at _ _ _ _ hi, output,
    map_add, map_add, map_sum, read, h.transfer_now hi]
  dsimp only
  rw [fill, map_add]
  rw [add_comm (∑ _ ∈ Finset.range k, _)]
  simp only [add_assoc]

end Grouped

/-! ### Window translation

For fixed block length `m`. Long test `z` (long-period states and sends)
on window `N` stretches to a short test on window `m*N`. We can transfer

* state evolution with infinitesimal mismatch, from long to short;
* quietness, back to long;
* success, from short to long (for repeat wiring).
-/

variable {N : ℋ ℕ} {z : ℋ (Path V (Bank m J))}

private lemma slot (hm : 0 < m) (t : ℋ ℕ) (ht : Ev (t < m*N)) :
    ∃ (k : ℋ ℕ) (i : ℕ), Ev (k < N) ∧ i < m ∧ Ev (t = m*k+i) := by
  obtain ⟨i, hi, he⟩ := Ev.exists_mem_const (finite_Iio m)
    (show Ev (t%m < m) from Ev.all (Nat.mod_lt t hm))
  refine ⟨t/m, i, ht.mono (fun h => (Nat.div_lt_iff_lt_mul hm).2 ?_), hi, ?_⟩
  · rwa [Nat.mul_comm]
  · evt [he]
    rw [← he, Nat.div_add_mod]

lemma unstretch (hm : 0 < m) (hq : Quiet (m*N) (n.stretch e z)) : Quiet N z := by
  intro k hk
  have hm' := hk.mono fun h => Nat.mul_lt_mul_of_pos_left h hm
  have ht := (hq (m*k) hm').fst
  simp only [stretch_start _ _ hm] at ht
  have hx : Tiny (z k).1 :=
    (ht.map e.toContinuousLinearMap).congr (Ev.all (e.apply_symm_apply _))
  refine hx.pair (Tiny.pi ?_)
  rintro ⟨i, y⟩
  have hi : Ev (m*k + i.val < m*N) := by
    evt [hk]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left m (show k+1 ≤ N from hk))
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left i.isLt _
  have hu := (hq _ hi).snd.at_ y
  simpa only [stretch_at _ _ _ _ i.isLt, piece_at i.isLt] using hu

variable {n e}

theorem Grouped.state (h : n.Grouped d e) (hz : StateOK d N z) :
    StateOK n (m*N) (n.stretch e z) := by
  apply StateOK.make
  · intro hp
    have hn := hp.mono fun h => Nat.pos_of_mul_pos_left h
    refine ((hz.zero hn).map e.symm.toContinuousLinearMap).congr ?_
    evt []
    simpa only [Nat.mul_zero] using! (n.stretch_start e h.pos z 0).symm
  · intro t ht
    obtain ⟨k, i, hk, hi, he⟩ := slot h.pos t (ht.mono fun h => Nat.lt_of_succ_lt h)
    evrw [he]
    simp only [stretch_at _ _ _ _ hi, ← fill_succ]
    rcases lt_or_eq_of_le (show i+1 ≤ m from hi) with hi' | hi'
    · simp only [Nat.add_assoc, stretch_at _ _ _ _ hi']
      exact .refl
    · have hnext : Ev (k+1 < N) := by
        evt [ht, he]
        rw [he, Nat.add_assoc, hi', ← Nat.mul_succ] at ht
        exact Nat.lt_of_mul_lt_mul_left ht
      simp only [Nat.add_assoc, hi', ← Nat.mul_succ, stretch_start _ _ h.pos, h.fill_end]
      exact (hz.step _ hnext).map e.symm.toContinuousLinearMap

theorem Grouped.repeat_wire (h : n.Grouped d e)
    {F : Wiring I J} {W : Wiring (Bank m I) (Bank m J)}
    (hs : n.Success F)
    (hw : ∀ i < m, ∀ v, piece i (W v) = F (piece i v)) :
    d.Success W := by
  apply success
  intro N z _ hz
  apply unstretch n e h.pos
  refine hs.quiet ⟨h.state hz.state, ?_⟩
  intro t ht
  obtain ⟨k, i, hk, hi, he⟩ := slot h.pos t ht
  evrw [he]
  simp only [stretch_at _ _ _ _ hi, h.output_id _ _ hi, ← hw i hi]
  exact (hz.wire k hk).map (piece i)

theorem Grouped.repeat_diagonal {n : Net U I I} {d : Net V (Bank m I) (Bank m I)}
    (h : n.Grouped d e) {g : I → ℝ} (hs : n.Success (diagonal g)) :
    d.Success (diagonal (fun a => g a.2)) := by
  apply h.repeat_wire hs
  intro i hi v
  funext x
  rw [piece_at hi, diagonal_apply, diagonal_apply, piece_at hi]

/-! ### Resetting-system estimate

For ideal wiring. We estimate short tests: `k` indexes short periods,
`start m k` the start of its block, `echo` the contribution to readings
from send history prior to that block. `aim` is the ideal prescription of
sends (we'll derive it from a wiring law). Force quietness first at
deep positions (infinite index within block), then everywhere. -/

/-- Algebraic data for cancellation. -/
structure Kit (n : Net U I J) where
  left : Vec I →L[ℝ] U
  cancel : U →L[ℝ] Vec J
  early : n.transfer 0 = 0
  left_eq (x) : left (n.hear x) = x
  cancel_eq (x) : n.send (cancel x) = -x

namespace Kit

variable (p : Kit n)

def start (m k : ℕ) := m * (k/m)

def echo (n : Net U I J) (m : ℕ) (z : Path U J) (k : ℕ) : Vec I :=
  ∑ i ∈ Finset.range (start m k), n.transfer (k-i) (z i).2

def aim (m : ℕ) (z : Path U J) (k : ℕ) : Vec J :=
  p.cancel ((z k).1 + p.left (echo n m z k))

def error (m : ℕ) (z : Path U J) : Path U J :=
  fun k => z k - (n.arrived z k, p.aim m z k)

lemma scales (m : ℕ) : Scales (p.error m) := by
  intro r z
  funext k
  have ha : p.aim m (r • z) k = r • p.aim m z k := by
    simp only [aim, Pi.smul_apply, Prod.smul_fst, echo, Prod.smul_snd, ← map_smul,
      smul_add, Finset.smul_sum]
  rw [Pi.smul_apply, error, error, Pi.smul_apply, arrived_smul, ha, smul_sub]
  rfl

lemma start_le (m k : ℕ) : start m k ≤ k :=
  Nat.mul_div_le _ _

lemma start_add (m k : ℕ) : start m k + k%m = k := Nat.div_add_mod k m

lemma start_mono (m : ℕ) : Monotone (start m) :=
  fun _ _ h => Nat.mul_le_mul_left m (Nat.div_le_div_right h)

private lemma crossed {m i k : ℕ} (h : i < start m k) :
    m ≤ i%m + (k-i) := by
  have hlt : start m i < start m k := (start_le ..).trans_lt h
  have hb : i/m < k/m := Nat.lt_of_mul_lt_mul_left hlt
  have hm : start m i + m ≤ k :=
    calc
      _ = m * (i/m+1) := (Nat.mul_succ ..).symm
      _ ≤ start m k := Nat.mul_le_mul_left m hb
      _ ≤ k := start_le ..
  have := start_add m i
  omega

private def Deep (m k : ℋ ℕ) := ∀ b : ℕ, Ev (b ≤ k%m)

private lemma deep_pred {m r : ℋ ℕ} (hd : Deep m (r+1)) : Deep m r := by
  intro b
  evt [hd (b+1)] with hr
  have := start_add m (r+1)
  have := start_add m r
  have hs : start m r ≤ start m (r+1) := start_mono m (Nat.le_succ r)
  omega

private lemma deep_cross {m i k : ℋ ℕ} (hm : Follows m atTop)
    (hi : Ev (i < start m k)) {j : ℕ} (hj : Ev (k-i = j)) : Deep m i := by
  intro b
  evt [hi, hj, hm.ev (eventually_ge_atTop (b+j))] with hi hj hb
  have := crossed hi
  omega

private lemma point {m : ℋ ℕ} {z : ℋ (Path U J)}
    (hz : Quiet N (p.error m z)) (k : ℋ ℕ) (hk : Ev (k < N))
    (he : Tiny (echo n m z k))
    (he' : ∀ i : ℋ ℕ, Ev (i < N) → Ev (k = i+1) → Tiny (echo n m z i)) :
    Tiny (z k) := by
  have hx : StateOK n N z := fun i hi => (hz i hi).fst
  have hu (i : ℋ ℕ) (hi : Ev (i < N)) : Close (z i).2 (p.aim m z i) :=
    (hz i hi).snd
  have sx : Tiny (z k).1 := by
    rcases nat_split k with e | ⟨i, e⟩
    · evrw [e] at hk
      evrw [e]
      exact hx.zero hk
    · evrw [e] at hk
      evrw [e]
      apply (hx.step i hk).tiny
      have hi : Ev (i < N) := hk.mono fun h => Nat.lt_of_succ_lt h
      -- cancellation
      unfold step
      apply Tiny.map
      apply (Close.add .refl ((hu i hi).map n.send)).tiny
      refine ((he' i hi e).map p.left).neg.congr ?_
      evt []
      rw [aim, p.cancel_eq, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  exact sx.pair ((hu k hk).tiny ((sx.add (he.map p.left)).map p.cancel))

/-- Within-group ideal feedback with echo memory reset at each group
boundary stabilizes for sufficiently long groups. -/
theorem estimate {a : ℝ} (ha : 0 < a) (hd : Decay n a) :
    ∀ᶠ m in atTop, Coercive (p.error m) := by
  apply eventually_of_follows
  intro m hm
  refine NoLoss.ev_coercive ?_ (Ev.all (p.scales m))
  intro N z hz he
  have tail (k : ℋ ℕ) (hk : Ev (k < N))
      (hp : ∀ i : ℋ ℕ, Ev (i < start m k) → Ev (i < N) →
        ∀ j : ℕ, Ev (k-i = j) → Tiny (z i)) : Tiny (echo n m z k) := by
    have cut (i : ℋ ℕ) (hi : Ev (i < start m k)) : Ev (i < k) :=
      hi.mono fun h => h.trans_le (start_le ..)
    refine Tiny.series ha (Ev.all (start_le m k))
      (fun i hi => hd.terms hz hk i (cut i hi)) ?_
    intro i hi j hj
    evrw [hj]
    have hi' := ((cut i hi).and hk).mono fun h => h.1.trans h.2
    exact (hp i hi hi' j hj).snd.map _
  have deep (k : ℋ ℕ) (hk : Ev (k < N)) (h : Deep m k) : Tiny (echo n m z k) := by
    apply tail k hk
    intro i hi _ j hj
    -- All the lags are large.
    exfalso
    apply Ev.const_iff.mp
    evt [hi, hj, h j] with hi hj hb
    have := start_add m k
    omega
  have far (k : ℋ ℕ) (hk : Ev (k < N)) (h : Deep m k) : Tiny (z k) := by
    apply p.point he k hk (deep k hk h)
    intro i hi e
    evrw [e] at h
    exact deep i hi (deep_pred h)
  have all (k : ℋ ℕ) (hk : Ev (k < N)) : Tiny (echo n m z k) := by
    apply tail k hk
    -- Now at a possible finite lag, the send comes from deep
    -- inside a group.
    exact fun i hi hi' _ hj => far i hi' (deep_cross hm hi hj)
  exact fun k hk => p.point he k hk (all k hk) (fun i hi _ => all i hi)

/-! ### Implement as wiring

Solve for sends within block by triangular recursion: undo the within-block
memory, then apply `left` and `cancel`. This gives `wiring` on a whole
block of readings, with `stage` for the sends at one slot. Thus after
stretching, mismatch for `aim` is given by the mismatch for the wiring
together with effects of earlier-in-block wiring mismatches.
Again we stretch only with *fixed* block length.
-/

def stage (m : ℕ) (i : ℕ) : Wiring (Bank m I) J :=
  (p.cancel.comp p.left).comp
    (piece i - ∑ j : Fin i, (n.transfer (i-j.val)).comp (stage m j.val))
termination_by i

lemma stage_eq (i : ℕ) (v : Vec (Bank m I)) :
    p.stage m i v = p.cancel (p.left (piece i v -
      ∑ j ∈ Finset.range i, n.transfer (i-j) (p.stage m j v))) := by
  rw [stage]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, sum_apply]
  rw [← Fin.sum_univ_eq_sum_range]

def wiring (m : ℕ) : Wiring (Bank m I) (Bank m J) :=
  ContinuousLinearMap.pi fun a => (ContinuousLinearMap.proj a.2).comp (p.stage m a.1)

lemma piece_wiring {i : ℕ} (hi : i < m) (v : Vec (Bank m I)) :
    piece i (p.wiring m v) = p.stage m i v := by
  funext y
  rw [piece_at hi]
  rfl

lemma stage_early (r : Fin m) (x : I) (i : ℕ) (hi : i < r.val) :
    p.stage m i (unit (r, x)) = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h : ∑ j ∈ Finset.range i,
        n.transfer (i-j) (p.stage m j (unit (r, x))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      replace hj := Finset.mem_range.mp hj
      rw [ih j hj (hj.trans hi), map_zero]
    rw [stage_eq, h, piece_unit (hi.trans r.isLt), ite_eq_right hi.ne, sub_self, map_zero, map_zero]

theorem forward (i r : Fin m) (hi : i < r) (x : I) (y : J) :
    p.wiring m (unit (r, x)) (i, y) = 0 :=
  congrFun (p.stage_early r x i hi) y

lemma aim_id (x : Path U J) (k : ℕ) {i : ℕ} (hi : i < m) :
    p.aim m x (m*k+i) =
      p.cancel (p.left (n.output x (m*k+i) -
        ∑ j ∈ Finset.range i, n.transfer (i-j) (x (m*k+j)).2)) := by
  have hs : start m (m*k+i) = m*k := by
    rw [start, Nat.mul_add_div (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, Nat.add_zero]
  rw [output, p.early, zero_apply, add_zero, Finset.sum_range_add]
  simp only [Nat.add_sub_add_left]
  rw [← add_assoc, add_sub_cancel_right, map_add, p.left_eq, aim, echo, hs]

theorem wiring_success (h : n.Grouped d e) (hc : Coercive (p.error m)) :
    d.Success (p.wiring m) := by
  apply success
  intro N z _ hz
  apply unstretch n e h.pos
  apply hc.quiet
  intro t ht
  suffices w : Close (n.stretch e z t).2 (p.aim m (n.stretch e z) t) from
    (h.state hz.state t ht).diff.pair w.diff
  obtain ⟨k, i, hk, hi, he⟩ := slot h.pos t ht
  evrw [he]
  have ha (j : ℕ) (hj : j < m) :
      Close (n.stretch e z (m*k+j)).2 (p.stage m j (d.output z k)) := by
    simp only [stretch_at _ _ _ _ hj, ← piece_wiring _ hj]
    exact (hz.wire k hk).map (piece j)
  apply (ha i hi).trans
  apply (Close.of_eq (Ev.all (p.stage_eq i (d.output z k)))).trans
  simp only [aim_id _ _ _ hi, h.output_id _ _ hi]
  apply Close.map
  apply Close.map
  apply Close.sub Close.refl
  apply Close.sum
  intro j hj
  exact (ha j ((Finset.mem_range.mp hj).trans hi)).symm.map _

end Kit

theorem kit_exists (rz : n.transfer 0 = 0)
    (hi : Function.Injective n.hear) (hs : Function.Surjective n.send) :
    Nonempty (Kit n) := by
  let := FiniteDimensional.of_injective n.hear.toLinearMap hi
  obtain ⟨l, hl⟩ := n.hear.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨r, hr⟩ := n.send.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨⟨l.toContinuousLinearMap, -r.toContinuousLinearMap, rz,
    fun x => DFunLike.congr_fun hl x, fun x => ?_⟩⟩
  rw [neg_apply, map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun hr x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Net
