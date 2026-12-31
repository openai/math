module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys.Recording -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil.Builder

/-!
# Resonance edits, variation superposition and the quiet-start toggle

[V] K7.1. The last result (`toggle_spec`) is a stand-alone API for resonance
adjustment if the primal waves don't start until order ≥4 (precisely, a rest
condition through order three). Other tools are internal to Shift (situation
of circular waves).

* `super_before`: to an existing coil add a test variation through order three,
  shifted up d orders, to solve before the target row (4+d variation).
* `Room`: direct pair of phase resonance edits at row 4+d, column d; matching;
  diagonal validity through each edit. Not claiming equations on intermediate
  inner columns.
* `kick`: just the column-zero resonance as a new variation over an existing
  primal. Solves through step zero; and through step three for a quiet primal!
* Hence for a quiet primal, inserting this variation with a shift fills in
  equations for a direct edit.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Test

set_option autoImplicit false

-- begin internal

section

open ER Veil Focus Focus.Rows Phys Coil Filter Topology
open scoped Accelerate
set_option synthInstance.maxSize 512

section
/-! ## The shifted terms

Raising indices by d, both faces, preserves the rectangular matching law.
If one index falls in the padding, its partner has absent term there too.
-/

variable {h : Hub}
variable {n j d : ℕ}

theorem joint_shift {u v : W} {a : ℝ} (hh : h.Good)
    (p : Joint h a (n-d) (j-d) u v) :
    Joint h a n j (if d ≤ n then u else 0) (if d ≤ j then v else 0) := by
  obtain ⟨l, e⟩ := delayed p.left hh d
  obtain ⟨r, g⟩ := delayed p.right hh d
  split <;> split
  · rename_i hn hj
    rw [← Nat.sub_add_cancel hn, ← Nat.sub_add_cancel hj]
    refine ⟨l, r, fun x => ?_⟩
    rw [e, g, delay_add, delay_add]
    simpa only [pow_add, mul_comm (a ^ d), smul_smul] using
      congrArg (a ^ d • ·) (p.cross x)
  · rename_i hn hj
    rw [← Nat.sub_add_cancel hn]
    exact .mk_zero l .zero (by rw [e, delay, ite_eq_left (not_le.mp hj)]) (by rw [term_zero]; rfl)
  · rename_i hn hj
    rw [← Nat.sub_add_cancel hj]
    exact .mk_zero .zero r (by rw [term_zero]; rfl) (by rw [g, delay, ite_eq_left (not_le.mp hn)])
  · exact .zero

end

section

/-! ## Algebra for shifted test insertion

A monomial (positive even shift, or zero) times a pure variation.
-/

/-- Shared primal of two sheets. -/
def CommonBase (u v : Sheet) :=
  ∀ i : Tone, i.δ = false → coef i u = coef i v

def var (v : Sheet) : Sheet :=
  ⟨fun i => if i.δ then coef i v else 0⟩

def stem (d : ℕ) := Tone.ofNK d 0 false

def weight (d : ℕ) : Sheet :=
  oneAt (stem d) 1

def push (d : ℕ) (v : Sheet) :=
  weight d * var v

theorem coef_var (i : Tone) (u : Sheet) :
    coef i (var u) = if i.δ then coef i u else 0 := rfl

variable {i : Tone} {d n : ℕ} {u v u' v' : Sheet}

theorem zero_admits : Tone.Admits n 0 ↔ Even n := by
  rw [Tone.Admits, Nat.even_iff]; omega

theorem stem_n (he : Even d) : (stem d).n = d := Tone.n_ofNK (zero_admits.mpr he) _

theorem stem_k (he : Even d) : (stem d).k = 0 := Tone.k_ofNK (zero_admits.mpr he) _

theorem rest_admits (he : Even d) {k : ℤ} (h : Tone.Admits (n - d) k) (hd : d ≤ n) :
    Tone.Admits n k := by
  obtain ⟨m, rfl⟩ := he
  unfold Tone.Admits at *; omega

structure Pull (d : ℕ) (i j : Tone) : Prop where
  n : i.n = j.n + d
  k : i.k = j.k
  left : i.δ = true
  right : j.δ = true

variable {j : Tone}

theorem Pull.opp (p : Pull d i j) : Pull d i.opp j.opp :=
  ⟨by simpa using p.n, by simp [p.k], p.left, p.right⟩

theorem Pull.unique (p : Pull d i j) {j' : Tone} (q : Pull d i j') : j = j' :=
  Tone.ext' (Nat.add_right_cancel (p.n.symm.trans q.n))
    (p.k.symm.trans q.k) (p.right.trans q.right.symm)

theorem pull_of_mix (he : Even d) (m : Tone.Mix (stem d) j i)
    (v : j.δ = true) : Pull d i j := by
  rw [← m.joint_eq] at *
  exact ⟨by rw [← m.n, stem_n he, Nat.add_comm],
    by rw [← m.k, stem_k he, zero_add], by simp [Tone.joint, v], v⟩

theorem Pull.mix (he : Even d) (p : Pull d i j) : Tone.Mix (stem d) j i :=
  ⟨by rw [p.n, stem_n he, Nat.add_comm], by rw [p.k, stem_k he, zero_add],
    by rw [p.left, p.right]; rfl⟩

theorem push_off (he : Even d) (v : Sheet) {t : Tone × Tone} (m : t ∈ i.splits)
    (off : t.1 = stem d → ¬Pull d i t.2) :
    coef t.1 (weight d) * coef t.2 (var v) = 0 := by
  by_cases e : t.1 = stem d
  · have mx := Tone.mem_splits.mp m
    rw [e] at mx
    rw [coef_var, ite_eq_right (mt (pull_of_mix he mx) (off e)), mul_zero]
  · simp [weight, e]

theorem push_get (he : Even d) (p : Pull d i j) (v : Sheet) :
    coef i (push d v) = coef j v := by
  rw [push, weight, coef_mul, Finset.sum_eq_single_of_mem (stem d, j)
    (Tone.mem_splits.mpr <| p.mix he)]
  · simp [coef_var, p.right]
  · exact fun _ m ne => push_off he v m (fun eq q => ne (Prod.ext eq (q.unique p)))

def Lost (d : ℕ) (i : Tone) := ¬ ∃ j, Pull d i j

theorem Lost.opp (p : Lost d i) : Lost d i.opp :=
  fun ⟨_, t⟩ => p ⟨_, t.opp⟩

theorem push_lost (he : Even d) (p : Lost d i) (v : Sheet) :
    coef i (push d v) = 0 := by
  rw [push, coef_mul]
  exact Finset.sum_eq_zero fun _ m => push_off he v m (fun _ q => p ⟨_, q⟩)

theorem pull_or (d : ℕ) (i : Tone) : (∃ j, Pull d i j) ∨ Lost d i := em _

theorem push_coef (he : Even d) (i : Tone) (v : Sheet) :
    coef i (push d v) =
      if i.δ = true ∧ d ≤ i.n then cell (i.n - d) i.k true v else 0 := by
  rcases pull_or d i with ⟨j, p⟩ | a
  · rw [push_get he p, ite_eq_left ⟨p.left, by rw [p.n]; omega⟩, p.n, p.k,
      Nat.add_sub_cancel, ← p.right, cell_self]
  · rw [push_lost he a]
    split
    next b =>
      have k : ¬Tone.Admits (i.n - d) i.k := fun e =>
        a ⟨Tone.ofNK (i.n - d) i.k true,
          by rw [Tone.n_ofNK e, Nat.sub_add_cancel b.2],
          (Tone.k_ofNK e true).symm, b.1, rfl⟩
      rw [cell_nil k]
    rfl

theorem push_cell (he : Even d) (n : ℕ) (k : ℤ) (δ : Bool) (v : Sheet) :
    cell n k δ (push d v) =
      if δ = true ∧ d ≤ n then cell (n - d) k true v else 0 := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩ | bad
  · rw [cell_self, push_coef he]
  rw [cell_nil bad]
  split
  next b => rw [cell_nil (fun e => bad (rest_admits he e b.2))]
  rfl

theorem CommonBase.add (a : CommonBase u v) (b : CommonBase u' v') :
    CommonBase (u + u') (v + v') :=
  fun _ p => congrArg₂ (· + ·) (a _ p) (b _ p)

theorem CommonBase.mul (a : CommonBase u v) (b : CommonBase u' v') :
    CommonBase (u * u') (v * v') :=
  fun i p => coef_mul_congr i (fun _ h => a _ (Phys.pure_left _ h p))
    (fun _ h => b _ (Phys.pure_left _ h p))

theorem var_mul_var (u v : Sheet) : var u * var v = 0 := by
  refine Rows.ext fun i => ?_
  rw [coef_zero, coef_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have m := Tone.mem_splits.mp hp
  rcases Phys.primal_either m with e | e <;> simp [coef_var, e]

theorem var_mul (a : CommonBase u v) (b : CommonBase u' v') :
    var (v * v') = var v * u' + u * var v' := by
  refine Rows.ext fun i => ?_
  rw [coef_var, coef_mul, Finset.ite_sum_zero, coef_add, coef_mul, coef_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have m := Tone.mem_splits.mp hp
  rw [coef_var, coef_var, ← m.joint_eq]
  rcases Phys.primal_either m with e | e
  · simp [Tone.joint, e, a _ e, mul_ite]
  · simp [Tone.joint, e, b _ e, ite_mul]

def mixin (d : ℕ) (u v : Sheet) := u + push d v

theorem mixin_mul (a : CommonBase u v) (b : CommonBase u' v') :
    mixin d u v * mixin d u' v' = mixin d (u * u') (v * v') := by
  unfold mixin push
  rw [var_mul a b, add_mul, mul_add, mul_add, mul_mul_mul_comm _ (var v),
    var_mul_var, mul_zero]
  ring

theorem mixin_add (u v u' v' : Sheet) :
    mixin d u v + mixin d u' v' = mixin d (u + u') (v + v') := by
  have : var (v + v') = var v + var v' := by
    refine Rows.ext fun _ => ?_
    simp [coef_var, ite_add_ite]
  unfold mixin push
  rw [this, mul_add]
  exact add_add_add_comm ..

abbrev topTick (d : ℕ) : Tick := ⟨3 + d, true⟩

theorem full (hn : n ≤ 3 + d) {δ : Bool} : Tick.mk n δ ≤ topTick d := ⟨hn, le_top⟩

theorem Pull.lit (p : Pull d i j) (hi : i.tick ≤ topTick d) : j.tick ≤ topTick 0 :=
  full (Nat.le_of_add_le_add_right (p.n ▸ (show i.n ≤ 3 + d from hi.1)))

/-- Readout on a superposition is itself a superposition. -/
structure SumLaw (S : Set Pt) (d : ℕ) (u v w : Sheet) : Prop where
  base : CommonBase u v
  first : Soft S (topTick d) u
  second : Soft S (topTick 0) v
  eq : Same S (topTick d) w (mixin d u v)

variable {h : Hub} {f : Face}

namespace SumLaw
variable {w w' : Sheet} {S : Set Pt}

theorem add (p : SumLaw S d u v w) (q : SumLaw S d u' v' w') :
    SumLaw S d (u + u') (v + v') (w + w') :=
  ⟨p.base.add q.base, p.first.add q.first, p.second.add q.second,
    mixin_add .. ▸ p.eq.add q.eq⟩

theorem mul (p : SumLaw S d u v w) (q : SumLaw S d u' v' w') :
    SumLaw S d (u * u') (v * v') (w * w') :=
  ⟨p.base.mul q.base, p.first.mul q.first, p.second.mul q.second,
    mixin_mul p.base q.base ▸ p.eq.mul q.eq⟩

theorem vec (he : Even d) (p : SumLaw (f.zone h) d u v w) (k : Fin 4) :
    SumLaw (f.zone h) d (f.vec k u) (f.vec k v) (f.vec k w) where
  base i δ := by rw [coef_vec, coef_vec, p.base i δ]
  first := p.first.vec k
  second := p.second.vec k
  eq i hi x hx := by
    rw [p.eq.vec Face.open_zone k i hi hx, coef_vec, mixin, coef_add, mixin, coef_add,
      coef_vec]
    rcases pull_or d i with ⟨j, b⟩ | a
    · rw [push_get he b, push_get he b, coef_vec]
      rw [Pi.add_apply]
      unfold Z
      rw [← smul_add]
      exact congrArg (_ • ·) (pd_add k ((p.first i hi x hx).diff le_top)
        ((p.second j (b.lit hi) x hx).diff le_top))
    rw [push_lost he a, push_lost he a, add_zero, add_zero]

theorem ang (he : Even d) (p : SumLaw S d u v w) :
    SumLaw S d (angDer u) (angDer v) (angDer w) where
  base i δ := by rw [coef_angDer, coef_angDer, p.base i δ]
  first := p.first.ang
  second := p.second.ang
  eq i hi x hx := by
    rw [coef_angDer, Pi.smul_apply, p.eq i hi hx, mixin, coef_add, mixin, coef_add, coef_angDer]
    rcases pull_or d i with ⟨j, b⟩ | a
    · rw [push_get he b, push_get he b, coef_angDer, b.k, ← smul_add]
      rfl
    rw [push_lost he a, push_lost he a, add_zero, add_zero]
    rfl

theorem static (he : Even d)
    (a : CommonBase u v) (b : Soft S (topTick d) u) (c : Soft S (topTick 0) v)
    (hush : Muted S (topTick 0) (fun _ δ => δ = true) v) : SumLaw S d u v u := by
  refine ⟨a, b, c, ?_⟩
  intro i hi x hx
  rw [mixin, coef_add]
  rcases pull_or d i with ⟨j, p⟩ | a
  · rw [push_get he p, Pi.add_apply, hush j (p.lit hi) p.right x hx, add_zero]
  rw [push_lost he a, add_zero]

end SumLaw

theorem sum_pass (hh : h.Good) (he : Even d) :
    Pass h (fun _ : Fin 3 => f) (fun u => SumLaw (f.zone h) d (u 0) (u 1) (u 2)) where
  atom r := .static he (fun _ _ => rfl) (.atom hh r) (.atom hh r)
    (fun i hi v => ((atom_twin hh r).calm f (topTick 0)).hush i hi (.inr v))
  add := SumLaw.add
  mul := SumLaw.mul
  vec k := fun p => SumLaw.vec he p k
  ang := SumLaw.ang he

theorem CommonBase.lift (p : CommonBase u v) (f : Face) :
    CommonBase (f.ofSmooth u) (f.ofSmooth v) := by
  cases f
  · exact p
  intro i hi
  have e (m : ℕ) : cell m i.k i.δ u = cell m i.k i.δ v := by
    unfold cell
    split
    · exact p _ hi
    · rfl
  simp [Face.ofSmooth, inset, e]

/-! ## Superposition of solutions -/

/-- A variation available to mix into c. Same entire primal, even off
the domain; no background variation. -/
structure Targets (c q : Coil) : Prop where
  base (s : Strand) : CommonBase (c s) (q s)
  bg (i : Tone) : i.δ = true → ∀ l, coef i (q (.bg l)) = 0

def super (d : ℕ) (c q : Coil) : Coil
  | .bg l => c (.bg l)
  | .front f l => mixin d (c (.front f l)) (q (.front f l))

theorem Targets.read {c q : Coil} (p : Targets c q) (hh : h.Good) (he : Even d)
    (a : Bare h f (topTick d) c) (b : Bare h f (topTick 0) q) (r : Read) :
    SumLaw (f.zone h) d (c.read h f r) (q.read h f r) ((super d c q).read h f r) := by
  refine (sum_pass (f := f) hh he).read ![c, q, super d c q] ?_ ?_ r
  · intro l
    exact .static he ((p.base (.bg l)).lift f) (a.read hh (.bg l)).soft
      (b.read hh (.bg l)).soft
      (Muted.lift (fun i _ hi x _ => congrFun (p.bg i hi l) x) f)
  · intro l
    exact ⟨p.base _, (a.front l).soft, (b.front l).soft, fun _ _ _ _ => rfl⟩

variable {K : Scale}

theorem Pull.stamp {l : Front} {w : ℋ W} (p : Pull d i j)
    (hh : h.Good) (a : Stamp h K f l j w) :
    Stamp h K f l i w := by
  by_cases e : i.n = j.n
  · rw [Tone.ext' e p.k (p.left.trans p.right.symm)]
    exact a
  have lt : j.n < i.n := by have := p.n; omega
  exact .high (Nat.zero_le _ |>.trans_lt lt)
    (a.toImprint.later hh lt.le)
    (fun u => a.pin (.mute (p.k ▸ u)))

theorem move_win {u v w : W} (hh : h.Good)
    (pu : Plain h f (n + d) u) (pv : Plain h f n v)
    (a : Win h f (n + d) u) (b : Win h f n v)
    (e : Set.EqOn w (u + v) (f.zone h)) :
    Win h f (n + d) w := by
  obtain ⟨q, r⟩ := Phys.delayed pv hh d
  have s : Win h f (n + d) v := by
    cases f
    · exact b
    · unfold Win Blank at *
      rw [r, b]
      funext j; simp [delay]
  exact (a.add s pu q).congr (pu.add q) e.symm

/-- Hypotheses for the superposition through tick 3 + d. -/
structure CanAdd (h : Hub) (K : Scale) (d : ℕ) (c q : ℋ Coil) : Prop where
  even : Even d
  good : h.Good
  target : Ev (Targets c q)
  first : Scene h K (through (topTick d)) c
  second : Scene h K (through (topTick 0)) q

variable {c q : ℋ Coil}

namespace CanAdd
variable (p : CanAdd h K d c q)
include p

theorem stamp (hi : i.tick ≤ topTick d) : Stamps h K f i (super d c q) := by
  intro l
  simp only [super, mixin, coef_add]
  have a := p.first.stamps f i hi l
  rcases pull_or d i with ⟨j, b⟩ | e
  · simp only [push_get p.even b]
    exact a.add (b.stamp p.good (p.second.stamps f j (b.lit hi) l))
      (fun r => Bool.false_ne_true ((congrArg Tone.δ r).symm.trans b.left))
  · simpa only [push_lost p.even e, add_zero]

theorem honest (hi : i.tick ≤ topTick d) : Honest h f i (super d c q) := by
  intro l
  have a := p.first.honest f i hi l
  rcases (pull_or d i).symm with e | ⟨j, b⟩
  · evt [a]
    intro x hx
    simp [super, mixin, push_lost p.even e, push_lost p.even e.opp, a x hx]
  · evt [a, p.second.honest f j (b.lit hi) l] with a r
    intro x hx
    simp [super, mixin, push_get p.even b, push_get p.even b.opp, a x hx, r x hx]

theorem patch {m : ℕ} {δ : Bool} (hn : n ≤ 3 + d) (hm : m ≤ 3 + d)
    (k : ℤ) (l : Front) :
    Ev (Joint h (stepSize K.val) n m
      (cell n k δ (push d (q (.front .outer l))))
      (cell m k δ (push d (q (.front .inner l))))) := by
  simp only [push_cell p.even]
  -- No partner? Use the joint law at convenient indices to get Plain.
  cases δ
  · simpa only [Bool.false_eq_true, false_and, ↓reduceIte] using Ev.all Joint.zero
  simp only [true_and]
  evt [p.second.seam (n-d) (m-d) true (full (by omega)) (full (by omega)) k l] with a
  exact joint_shift p.good a

theorem layout : Layout h K (through (topTick d)) (super d c q) where
  bg i hi := (p.first.bg i hi).congr
    (fun _ => Ev.all (fun _ => rfl)) (fun _ => Ev.all (fun _ => rfl))
  stamps _ _ hi := p.stamp hi
  seam n m δ hn hm k l := by
    evt [p.first.seam n m δ hn hm k l, p.patch (δ := δ) hn.1 hm.1 k l] with a b
    simp only [super, mixin, cell_add]
    exact a.add b

/-- Apply the superposition algebra on a face. -/
theorem read (hi : i.tick ≤ topTick d) (r : Read) :
    Ev (Set.EqOn (coef i ((super d c q).read h f r))
      (coef i (c.read h f r) + coef i (push d (q.read h f r))) (f.zone h)) := by
  have a : Cast h K f (topTick d) c := p.first.cast (le_refl _)
  have b : Cast h K f (topTick 0) q := p.second.cast (le_refl _)
  evt [p.target, a.fabric.bare, b.fabric.bare] with t a b
  exact (t.read p.good p.even a b r).eq i hi

theorem wave (hi : i.tick ≤ topTick d) : Wave h f i (super d c q) := by
  intro l
  have a := p.first.fullWave f hi l
  have b := p.read (f := f) hi (f.live l)
  rcases (pull_or d i).symm with e | ⟨j, r⟩
  · evt [a, b]
    intro x hx
    rw [b hx, push_lost p.even e, add_zero, a x hx]
  evt [a, b, p.second.fullWave f (r.lit hi) l] with a b t
  intro x hx
  simp [b hx, push_get p.even r, a x hx, t x hx]

theorem eik (hi : i.tick ≤ topTick d) : Eik h f i (super d c q) := by
  intro B
  have a := p.first.eik f i hi B
  have b := p.read (f := f) hi (.eik B)
  have g := ((p.first.cast (f := f) (le_refl (topTick d))).read p.good (.eik B) i hi).plain
  rcases (pull_or d i).symm with e | ⟨j, r⟩
  · evt [a, b, g]
    rw [push_lost p.even e, add_zero] at b
    exact a.congr g b.symm
  have t := p.second.cast (f := f) (le_refl (topTick 0))
  evt [a, b, g, p.second.eik f j (r.lit hi) B,
    (t.read p.good (.eik B) j (r.lit hi)).plain] with a b g v g'
  rw [push_get p.even r] at b
  rw [r.n] at g a ⊢
  exact move_win p.good g g' a v b

theorem scene : Scene h K (through (topTick d)) (super d c q) :=
  ⟨p.layout, fun _ _ => p.honest, fun _ _ => p.eik, fun _ _ hi _ => p.wave hi⟩

end CanAdd

theorem super_primal (he : Even d) (hd : i.δ = false) (c q : Coil) (s : Strand) :
    coef i (super d c q s) = coef i (c s) := by
  cases s with
  | bg => rfl
  | front => simp [super, mixin, push_coef he, hd]

theorem works_sub {z w : Tick} (p : Works h K c z) (le : w ≤ z) : Works h K c w :=
  p.mono (fun _ a => le_trans a le) (fun _ a => le_trans a le)

theorem before_next {n : ℕ} (p : Works h K c ⟨n, true⟩) (q : Works h K c ⟨n+1, false⟩) :
    Before h K c ⟨n+1, true⟩ := by
  apply spec_of_works
  rintro ⟨j, _ | _⟩ h <;> simp only [Set.mem_ofPred_eq] at h
  · exact works_sub q ⟨h.le.1, le_rfl⟩
  · have lt : j ≤ n := Nat.le_of_lt_succ (lt_of_not_ge fun a => h.not_ge ⟨a, le_rfl⟩)
    exact works_sub p ⟨lt, le_rfl⟩

theorem before_sub {z w : Tick} (hz : z < w) (p : Before h K c w) : Works h K c z :=
  p.mono (fun _ a => lt_of_le_of_lt a hz) (fun _ a => lt_of_le_of_lt a hz)

theorem topTick_lt (d : ℕ) : topTick d < ⟨4 + d, true⟩ :=
  have n : 3 + d < 4 + d := by omega
  lt_of_le_not_ge ⟨n.le, le_rfl⟩ fun e => n.not_ge e.1

/-- Insert a solution through step three as a shifted variation into a
longer solution; `super` needs just this short depth. The sole extra
tick to check beyond `topTick` is primal, hence unchanged. -/
theorem super_before (hh : h.Good) (he : Even d) (t : Ev (Targets c q))
    (p : Before h K c ⟨4 + d, true⟩) (a : Works h K q ⟨3, true⟩) :
    Before h K (super d c q) ⟨4 + d, true⟩ := by
  have add : CanAdd h K d c q :=
    ⟨he, hh, t, (before_sub (topTick_lt d) p).scene, a.scene⟩
  rw [show 4 + d = 3 + d + 1 by omega] at p ⊢
  apply before_next add.scene.spec
  have hlt : Tick.mk (3 + d + 1) false < ⟨3 + d + 1, true⟩ :=
    lt_of_le_not_ge ⟨le_rfl, bot_le⟩ (fun e => (by decide : ¬true ≤ false) e.2)
  exact (before_sub hlt p).congr hh (fun _ _ hi => Ev.all fun _ =>
    congrFun (super_primal he (le_bot_iff.mp hi.2) c q _).symm _)

end

section

/-! ## Phase resonance terms -/

/-- The test's inner phase coefficient at column zero. -/
def drop (y : Pt → ℝ) (B : Branch) : W :=
  fun x => awaken x * (rad x)⁻¹ * y (edge B x)

/-- The corresponding outer phase term. -/
def release (h : Hub) (y : Pt → ℝ) (B : Branch) : W :=
  fun x => (rad x)⁻¹ * y (h.label B x)

/-- The common homogeneous term. -/
def speck (h : Hub) (y : Pt → ℝ) (B : Branch) : W :=
  chop h fun x => (rad x)⁻¹ * y (edge B x)

variable {h : Hub} {G : Gauge} {x : Pt}

private theorem radinv (x : Pt) : rad x ^ (-1 : ℝ) = (rad x)⁻¹ := by
  unfold rad
  rw [Real.rpow_neg (len_nonneg _), Real.rpow_one]

section

variable {y : ℋ (Pt → ℝ)} (hh : h.Good) (hy : Regular G h.unit y) (B : Branch)

include hy in
theorem speck_logs : Logs G h (-1) (speck h y B) := by
  refine (Logs.mono 0 _ ((hy.sgnPull B).clm Complex.ofRealCLM)).congr ?_
  apply Ev.all
  simp [logMono, speck, edge, Complex.real_smul, radinv]

include hh hy

theorem drop_series :
    Series G h .inner 0 (drop y B) (single 4 (speck h y B)) := by
  have a : Allowed G h .inner 0 4 (speck h y B) := by
    constructor
    · rw [show Face.inner.power 0 4 = -1 by norm_num [Face.power, Face.slope]]
      exact speck_logs hy B
    · exact fun n => (n rfl).elim
  apply (a.series hh).congr
  evt []
  intro x hx
  by_cases pos : 0 < rad x
  · have c : x ∈ h.cone := ⟨hx, pos⟩
    simp [Face.showTerm, speck, chop_mem c, drop, Complex.real_smul, mul_assoc]
  · simp [Face.showTerm, drop, awaken_zero ((not_lt.mp pos).trans (by norm_num))]

theorem release_shape :
    PH G h .outer 4 (release h y B) ∧
      Ev (term h .outer 4 (release h y B) 0 = speck h y B) := by
  have reg := (hy.clm Complex.ofRealCLM).comp
    (Hub.deck_regular (fun _ hp => hh.tag_reg B hp))
    (.all fun hp => hh.tag_unit B hp)
  have a := Sky.outer reg hh
  have b := Series.radial (G := G) (n := 4) (j := 0) (f := .outer) hh (-1)
    (by norm_num [Face.power, Face.slope]) rfl
  have prod := (b.mul a hh).congr (v := release h y B) (by
    evt []
    intro x _
    simp [release, Face.radius, radinv])
  refine ⟨prod.ph, ?_⟩
  evt [prod.terms] with e
  rw [e]
  funext x
  by_cases hx : x ∈ h.cone
  · simp [convolve, single, Sky.at_zero, speck, chop_mem hx, radinv,
      hh.tag_axis B (Hub.hat_unit hx), edge]
  · simp [convolve, single, speck, chop_out hx]

end

theorem speck_hom (h : Hub) (y : Pt → ℝ) (B : Branch) {t : ℝ} (ht : 0 < t) (x : Pt) :
    t • speck h y B (dilate t x) = speck h y B x := by
  by_cases hx : x ∈ h.cone
  · simp only [speck, chop_mem hx, chop_mem ((Hub.dilate_cone ht).mpr hx),
      edge_dilate B ht, rad_dilate ht.le, Complex.real_smul, ← Complex.ofReal_mul,
      mul_inv, mul_assoc, mul_inv_cancel_left₀ ht.ne']
  · simp [speck, chop_out hx, chop_out ((Hub.dilate_cone ht).not.mpr hx)]

/-- Resonance matching. -/
theorem note_joint (hh : h.Good) {K : Scale} {y : ℋ (Pt → ℝ)} (hy : Regular K.g h.unit y)
    {n j : ℕ} (hj : j < 4) (B : Branch) :
    Ev (Joint h (stepSize K.val) n j
      (if n = 4 then release h y B else 0) (if j = 0 then drop y B else 0)) := by
  have s := drop_series hh hy B
  obtain ⟨ph, t⟩ := release_shape hh hy B
  evt [ph.plain, t, s.ph.plain, s.terms] with l o r i
  split <;> split
  · subst n j
    refine ⟨l, r, fun x => ?_⟩
    simpa [o, i, single] using speck_hom h y B (pow_pos (step_pos K) 4) x
  · subst n
    exact .mk_zero l .zero (parity l _ (by omega)) (by rw [term_zero]; rfl)
  · subst j
    exact .mk_zero .zero r (by rw [term_zero]; rfl) (by rw [i, single, ite_eq_right ‹_›])
  · exact .zero

/-! ## Phase equation -/

theorem euler_one_zero {u : W} (sm : CAt ⊤ u x)
    (hom : ∀ᶠ t : ℝ in 𝓝 1, t • u (dilate t x) = u x) :
    (Root.euler 1).act u x = 0 := by
  have q : CAt ⊤ u (dilate 1 x) := by simpa
  have a := (q.diff le_top).hasFDerivAt.comp_hasDerivAt 1 (der_dilate x 1)
  rw [fderiv_eq_sum, Fin.sum_univ_succ] at a
  have b := ((hasDerivAt_id' (1 : ℝ)).smul a).unique
    ((hasDerivAt_const _ (u x)).congr_of_eventuallyEq hom)
  simpa [Root.act, add_comm] using! b

theorem release_phase (hh : h.Good) {y : Pt → ℝ} {B : Branch}
    (sm : COn ⊤ (release h y B) h.punct) :
    Set.EqOn (Face.outer.phaseOp h B (release h y B)) 0 h.punct := by
  intro x hx
  refine hh.phase_inj B hx (hh.phaseFlow B sm x hx) ?_
  unfold PhaseFlow
  rw [Pi.zero_apply, zero_mul]
  apply (hasDerivAt_const _ (y (h.label B x) : ℂ)).congr_of_eventuallyEq
  filter_upwards [hh.walk_near B hx] with t ht
  simp [release, ht.2, Complex.real_smul, ht.1.2.ne']

theorem drop_phase (hh : h.Good) {y : Pt → ℝ} {B : Branch}
    (sm : COn ⊤ (drop y B) h.cyl) :
    Set.EqOn (Face.inner.phaseOp h B (drop y B)) 0 (Face.inner.rim h) := by
  intro x hx
  have hz : pLever h B x ≠ 0 := (hh.pValid .inner B).nz x (Face.cone hx)
  apply mul_right_cancel₀ hz
  rw [hh.far_phase B sm hx.1 hx.2, Pi.zero_apply, zero_mul]
  apply euler_one_zero (sm x hx.1)
  have p : 3 / 4 < rad x := lt_of_lt_of_le (by norm_num) hx.2
  have c := continuous_rad.continuousAt.comp (der_dilate x 1).continuousAt
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by exact zero_lt_one),
    c.eventually (lt_mem_nhds (show 3 / 4 < rad (dilate 1 x) by simpa))]
    with t ht (l : 3 / 4 < rad (dilate t x))
  have h0 := Face.cone hx
  simpa [drop, speck, chop_mem h0, chop_mem ((Hub.dilate_cone ht).mpr h0),
    awaken_one l.le, awaken_one p.le] using speck_hom h y B ht x

end

/-! ## Combined resonance edit

Here we simultaneously change both faces by the leading phase terms,
without changing amplitudes. We check admissibility, matching, and equations
through the changed tick on each face. Later we'll analyze additional inner
columns in a quiet-start case.
-/

variable {h : Hub} {f : Face} {i : Tone} {B : Branch} {d n j : ℕ}

def toneMark (d : ℕ) : Face → ℕ
  | .outer => 4 + d
  | .inner => d

abbrev accent (d : ℕ) (f : Face) : Tick := ⟨toneMark d f, true⟩

def note (h : Hub) (y : Pt → ℝ) : Face → Branch → W
  | .outer => release h y
  | .inner => drop y

def strike (h : Hub) (y : Pt → ℝ) (f : Face) : Edit
  | .chi B => fun i x => if i.k = 0 then note h y f B x else 0
  | _ => 0

def injectIn (h : Hub) (d : ℕ) (c : Coil) (y : Pt → ℝ) :=
  c.editFace (accent d .inner) .inner (strike h y .inner)

/-- Both resonance edits. -/
def inject (h : Hub) (d : ℕ) (c : Coil) (y : Pt → ℝ) :=
  (injectIn h d c y).editFace (accent d .outer) .outer (strike h y .outer)

def knot (h : Hub) (y : Pt → ℝ) (f : Face) : Front → W
  | .chi B => note h y f B
  | _ => 0

theorem note_real (y : Pt → ℝ) (x : Pt) :
    star (note h y f B x) = note h y f B x := by
  cases f <;> simp [note, release, drop]

theorem accent_ne : accent d f ≠ 0 :=
  fun e => Ne.symm Bool.false_ne_true (congrArg Tick.δ e)

theorem even_accent (f : Face) : Even (toneMark d f) ↔ Even d := by
  cases f
  · simp [toneMark, Nat.even_add, show Even 4 from ⟨2, rfl⟩]
  rfl

section
variable {c : Coil} {y : Pt → ℝ} {l : Front}

theorem strike_eq :
    strike h y f l i = if i.k = 0 then knot h y f l else 0 := by
  funext x; by_cases hk : i.k = 0 <;> cases l <;> simp [strike, knot, hk]

theorem inject_bg (l : BG) :
    inject h d c y (.bg l) = c (.bg l) :=
  Rows.ext fun _ => by simp [inject, injectIn, editFace_bg]

theorem inject_fr :
    coef i (inject h d c y (.front f l)) =
    coef i (c (.front f l)) +
      if i.tick = accent d f ∧ i.k = 0 then knot h y f l else 0 := by
  cases f <;> simp [inject, injectIn, editFace_fr, strike_eq, ← ite_and]

theorem inject_cell (he : Even d) (δ : Bool) (k : ℤ) :
    cell n k δ (inject h d c y (.front f l)) =
    cell n k δ (c (.front f l)) +
      if δ = true ∧ k = 0 ∧ n = toneMark d f then knot h y f l else 0 := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩ | bad
  · rw [cell_self, cell_self, inject_fr]
    have : (i.tick = accent d f ∧ i.k = 0) ↔
        (i.δ = true ∧ i.k = 0 ∧ i.n = toneMark d f) := by
      simp [accent, Tone.tick, and_comm, and_left_comm]
    simp only [this]
  · have e : ¬(δ = true ∧ k = 0 ∧ n = toneMark d f) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact bad (zero_admits.mpr ((even_accent f).mpr he))
    rw [cell_nil bad, cell_nil bad, ite_eq_right e, add_zero]

theorem inject_odd (he : ¬Even d) :
    inject h d c y = c := by
  funext s
  cases s with
  | bg => rw [inject_bg]
  | front f =>
    refine Rows.ext fun i => ?_
    have e : ¬(i.tick = accent d f ∧ i.k = 0) := by
      rintro ⟨t, k⟩
      have a := i.admits
      rw [k, show i.n = toneMark d f from congrArg Tick.n t, zero_admits, even_accent] at a
      exact he a
    rw [inject_fr, ite_eq_right e, add_zero]

theorem inject_alike {z : Tick} (hz : z < accent d f) :
    Alike h f z c (inject h d c y) where
  bg l := by rw [inject_bg]; exact .refl
  front _ i hi x _ := by
    rw [inject_fr, ite_eq_right fun e => (lt_of_le_of_lt hi hz).ne e.1, add_zero]

theorem inject_keep {z : Tick} :
    Keep h z c (inject h d c y) :=
  fun _ => by rw [inject_bg]; exact .refl

theorem inject_sing {S : Set Pt} (s : IdS) :
    skips S i (c.sing f s) ((inject h d c y).sing f s) 0 :=
  .zero (by intro x _; simp [Coil.sing, inject_fr, knot])

theorem inject_chi (hi : i.tick = accent d f) (k : i.k = 0) {S : Set Pt} :
    skips S i (c.chi f B) ((inject h d c y).chi f B) (note h y f B) := by
  unfold skips Coil.chi
  rw [inject_fr, ite_eq_left ⟨hi, k⟩, add_sub_cancel_left]
  exact fun _ _ => rfl

theorem inject_live
    (p : Move h f (accent d f) c (inject h d c y))
    (hi : i.tick = accent d f) (s : IdS) :
    Set.EqOn (coef i (c.read h f (f.live s)))
      (coef i ((inject h d c y).read h f (f.live s))) (f.zone h) := by
  by_cases k : i.k = 0
  · have a := p.mean_still hi k inject_keep inject_sing s
    cases f
    · exact a.1.eq
    · exact a.2.eq
  have a := p.fast_still hi k (fun _ => .zero (by intro x _; simp [Coil.amp, inject_fr, knot])) s
  cases f
  · exact a.1.eq
  · exact a.2.eq

theorem note_phase (hh : h.Good) (sm : COn ⊤ (note h y f B) (f.zone h)) :
    Set.EqOn (f.phaseOp h B (note h y f B)) 0 (f.far h) := by
  cases f
  · exact release_phase hh sm
  · exact fun _ hx => drop_phase hh sm ⟨hx.1, hx.2.le⟩

theorem inject_eik
    (p : Move h f (accent d f) c (inject h d c y))
    (hi : i.tick = accent d f)
    (sm : COn ⊤ (note h y f B) (f.zone h)) :
    Set.EqOn (coef i (c.read h f (.eik B)))
      (coef i ((inject h d c y).read h f (.eik B))) (f.far h) := by
  by_cases k : i.k = 0
  · apply skips.eq
    exact Set.EqOn.trans
      (p.phase hi k inject_keep inject_sing (inject_chi hi k))
      (note_phase p.good sm)
  · intro x hx
    have z := Face.far_sub hx
    exact (p.old.ehush p.good B i hi.le k x z).trans (p.new.ehush p.good B i hi.le k x z).symm

theorem far_win {u v : W} (pu : Plain h f n u) (pv : Plain h f n v)
    (w : Win h f n u) (e : Set.EqOn u v (f.far h)) :
    Win h f n v := by
  cases f
  · exact w.congr pu e
  · exact blank_of_cone pv fun _ hx => pv.end_reroute pu hx
      ((Face.far_ev hx).mono fun _ hz => (e hz).symm) (Blank.at w _)

end

variable {K : Scale} {y : ℋ (Pt → ℝ)}

theorem note_ph (hh : h.Good) (hy : Regular K.g h.unit y) (f : Face) (B : Branch) (d : ℕ) :
    PH K.g h f (toneMark d f) (note h y f B) := by
  cases f
  · exact ((release_shape hh hy B).1.series.delay hh d).ph
  simpa [toneMark, note] using ((drop_series hh hy B).delay hh d).ph

theorem note_stamp (hh : h.Good) (hy : Regular K.g h.unit y)
    (hi : i.tick = accent d f) (k : i.k = 0) (l : Front) :
    Stamp h K f l i (knot h y f l) := by
  have ne : i ≠ 0 := fun e => accent_ne (hi.symm.trans (by rw [e]; rfl))
  cases l with
  | amp | sing => exact .zero ne
  | chi B =>
    have n : i.n = toneMark d f := congrArg Tick.n hi
    refine ⟨.chi (n.symm ▸ note_ph hh hy f B d), ?_⟩
    intro S r p
    cases p with
    | mute a => exact (a k).elim
    | outer z => rw [toneMark] at n; omega
    | inner z => exact (ne z).elim

theorem note_cross (hh : h.Good) (hy : Regular K.g h.unit y)
    (hj : j < 4 + d) (B : Branch) :
    Ev (Joint h (stepSize K.val) n j
      (if n = 4 + d then release h y B else 0)
      (if j = d then drop y B else 0)) := by
  evt [note_joint hh hy (n := n-d) (j := j-d) (by omega) B] with p
  simpa only [← ite_and,
    show d ≤ n ∧ n-d = 4 ↔ n = 4+d by omega,
    show d ≤ j ∧ j-d = 0 ↔ j = d by omega] using
    (joint_shift (n := n) (j := j) (d := d) hh p)

/-- We work on a span within the open stage at the shifted release row. -/
structure Room (h : Hub) (K : Scale) (R : Span) (d : ℕ) (c : ℋ Coil) (y : ℋ (Pt → ℝ)) :
    Prop where
  even : Even d
  bound (g : Face) (z : Tick) : R.has g z → (middle (accent d .outer)).has g z
  good : h.Good
  regular : Regular K.g h.unit y
  old : Scene h K R c

variable {R : Span} {c : ℋ Coil}
namespace Room
variable (p : Room h K R d c y)
include p

theorem cross {δ : Bool} (hj : R.has .inner ⟨j, δ⟩)
    (k : ℤ) (l : Front) :
    Ev (Joint h (stepSize K.val) n j
      (if δ = true ∧ k = 0 ∧ n = 4 + d then knot h y .outer l else 0)
      (if δ = true ∧ k = 0 ∧ j = d then knot h y .inner l else 0)) := by
  by_cases e : δ = true ∧ k = 0
  swap
  · simp only [← and_assoc, e, false_and, ↓reduceIte]
    exact Ev.all Joint.zero
  obtain ⟨rfl, rfl⟩ := e
  simp only [true_and]
  have lt : Tick.mk j true < accent d .outer := p.bound _ _ hj
  cases l with
  | chi B =>
    exact note_cross p.good p.regular
      (lt_of_not_ge fun a => lt.not_ge ⟨a, le_rfl⟩) B
  | _ =>
    simp only [knot, ite_self]
    exact Ev.all Joint.zero

theorem layout : Layout h K R (inject h d c y) where
  bg i hi := by
    apply (p.old.bg i hi).congr <;> exact fun _ => Ev.all (by intro _ x _; simp [inject_bg])
  stamps f i hi l := by
    simp only [inject_fr]
    have a := p.old.stamps f i hi l
    by_cases e : i.tick = accent d f ∧ i.k = 0
    · simp only [ite_eq_left e]
      exact a.add (note_stamp p.good p.regular e.1 e.2 l)
        (fun r => accent_ne (e.1.symm.trans (by rw [r]; rfl)))
    · simpa only [ite_eq_right e, add_zero]
  seam n j δ hn hj k l := by
    evt [p.old.seam n j δ hn hj k l, p.cross (n := n) hj k l] with a b
    rw [inject_cell p.even, inject_cell p.even]
    exact a.add b

theorem honest (hi : R.has f i.tick) :
    Honest h f i (inject h d c y) := by
  intro l
  evt [p.old.honest f i hi l] with a
  intro x hx
  simp only [inject_fr, Tone.tick_opp, Tone.k_opp, neg_eq_zero]
  split
  · rw [Pi.add_apply, Pi.add_apply, a x hx, star_add]
    cases l with
    | chi => rw [knot, note_real]
    | _ => simp [knot]
  · simp [a x hx]

theorem move (hz : R.has f (accent d f)) :
    Ev (Move h f (accent d f) c (inject h d c y)) := by
  evt [(p.old.cast hz).sharp, (p.layout.cast hz).sharp] with a b
  exact ⟨p.good, accent_ne, a, b, fun _ => inject_alike⟩

theorem eik (hi : R.has f i.tick) (le : i.tick ≤ accent d f) :
    Eik h f i (inject h d c y) := by
  rcases le.lt_or_eq with lt | eq
  · exact (p.old.eik f i hi).congr p.good (p.old.cast hi)
      (fun _ => Ev.all fun hx => (inject_alike lt).read _ i le_rfl hx)
  intro B
  evt [p.old.eik f i hi B,
    (p.old.toLayout.read p.good hi (.eik B)).plain,
    (p.layout.read p.good hi (.eik B)).plain,
    p.move (eq ▸ hi),
    (note_ph p.good p.regular f B d).expansion.smooth] with w a b m sm
  exact far_win a b w (inject_eik m eq sm)

theorem wave (hi : R.has f i.tick) (le : i.tick ≤ accent d f)
    (need : i.k ≠ 0 ∨ R.has .inner i.tick) :
    Wave h f i (inject h d c y) := by
  apply (p.old.wave f i hi need).congr
  intro s
  rcases le.lt_or_eq with lt | eq
  · exact Ev.all fun hx => (inject_alike lt).read _ i le_rfl hx
  · exact (p.move (eq ▸ hi)).mono fun m => inject_live m eq s

theorem scene
    (hi : ∀ i : Tone, R.has .inner i.tick → d < i.n →
      Eik h .inner i (inject h d c y) ∧ Wave h .inner i (inject h d c y)) :
    Scene h K R (inject h d c y) where
  toLayout := p.layout
  honest _ _ := p.honest
  eik g i t := by
    cases g
    · exact p.eik t (p.bound _ _ t)
    · rcases le_or_gt i.n d with le | lt
      · exact p.eik t ⟨le, le_top⟩
      · exact (hi i t lt).1
  wave g i t need := by
    cases g
    · exact p.wave t (p.bound _ _ t) need
    · rcases le_or_gt i.n d with le | lt
      · exact p.wave t ⟨le, le_top⟩ need
      · exact (hi i t lt).2

end Room

/-! ## Quiet-start inner columns

If all inputs vanish at positive orders up to 3, the readouts do too.
Consequently in this case a phase resonance edit at column zero needs
no further inner changes up to column three.
-/

abbrev ceilingTick := Tick.mk 3 true

def Basal (s : Set Pt) (u : Sheet) :=
  ∀ i : Tone, i.tick ≤ ceilingTick → 0 < i.n → Vanishes s u i

theorem Basal.under {u : Sheet} (p : Basal h.dom u) :
    Basal h.cyl (Face.inner.ofSmooth u) := by
  intro i hi pos x hx
  rw [Phys.inset_low _ hi.1]
  exact p i hi pos _ (anchor_mem (f := .inner) hx)

theorem basal_const {s : Set Pt} {u : Pt → ℝ} : Basal s (Face.const u) := by
  intro i _ pos x _
  rw [Face.const, coef_C, ite_eq_right (by rintro rfl; simp at pos)]; rfl

theorem basal_pass :
    Pass h (fun _ : Unit => .inner) (fun u => Basal h.cyl (u ())) where
  atom r := by
    cases r with
    | scale =>
      intro i hi _ x _
      have ne : i ≠ fourth := by
        rintro rfl
        exact (by decide : ¬4 ≤ 3) hi.1
      simp [Face.atom, Face.scale, period_const, ne]
    | B => exact Basal.under basal_const
    | rat => rw [Face.atom, alg_rat]; exact basal_const
    | _ => exact basal_const
  add a b i hi pos x hx := by simp [a i hi pos x hx, b i hi pos x hx]
  ang a i hi pos x hx := by simp [coef_angDer, a i hi pos x hx]
  mul a b i hi pos x hx := by
    simp only [coef_mul, Finset.sum_apply, Pi.mul_apply]
    refine Finset.sum_eq_zero fun t ht => ?_
    have m := Tone.mem_splits.mp ht
    rw [← m.n] at pos
    by_cases p : 0 < t.1.n
    · rw [a _ (m.le_left.trans hi) p x hx, zero_mul]
    · rw [b _ (m.le_right.trans hi) (by omega) x hx, mul_zero]
  vec s u a i hi pos x hx := by
    have e : Set.EqOn (coef i (u ())) 0 h.cyl := fun _ => a i hi pos _
    simp only [coef_vec, Z, pd_congr s (eq_germ e h.open_cyl hx)]
    simp [pd]

theorem basal_rest (hh : h.Good) (s : Strand) :
    Basal (s.zone h) (Coil.rest h s) := by
  match s with
  | .bg _ => exact basal_const
  | .front .outer (.chi _) => exact basal_const
  | .front .inner (.chi B) =>
    intro i hi pos x _
    have t : i.n ≤ 3 := hi.1
    have e : term h .outer 0 (fun y => (h.chi B y : ℂ)) i.n = 0 :=
      parity (hh.phase_head B).plain _ (by omega)
    simp [Coil.rest, innerChi0, e]
    split <;> rfl
  | .front .outer (.amp _) | .front .outer (.sing _)
  | .front .inner (.amp _) | .front .inner (.sing _) =>
    exact fun _ _ _ _ _ => rfl

theorem basal_inject (hh : h.Good) (hp : PrimalRest h c 3) (s : Strand) :
    Ev (Basal (s.zone h) (inject h 0 c.primal y s)) := by
  refine gather fun i hi => evIf fun pos => ?_
  have a : Ev (Vanishes (s.zone h) (c.primal s) i) := by
    cases e : i.δ
    · evt [hp s i ⟨hi.1, e.le⟩] with u
      intro x hx
      rw [primal, coef_mk, ite_eq_right (by simp [e]), u hx]
      exact basal_rest hh s i hi pos x hx
    · exact Ev.all (by intro _ x _; simp [primal, e])
  evt [a]
  cases s with
  | bg => rw [inject_bg]; exact a
  | front f =>
    have ne : i.tick ≠ accent 0 f := by
      have t : i.n ≤ 3 := hi.1
      intro e
      have k : i.n = toneMark 0 f := congrArg Tick.n e
      cases f <;> rw [toneMark] at k <;> omega
    intro x hx
    rw [inject_fr, ite_eq_right (fun h => ne h.1), add_zero]
    exact a x hx

theorem basal_read (hh : h.Good) (hp : PrimalRest h c 3)
    (hi : i.tick ≤ ceilingTick) (pos : 0 < i.n) (r : Read) :
    Ev (Vanishes h.cyl ((inject h 0 c.primal y).read h .inner r) i) := by
  evt [Ev.forall_finite.mpr (basal_inject (y := y) hh hp)] with a
  exact basal_pass.read (fun _ => inject h 0 c.primal y)
    (fun l => Basal.under (a (.bg l))) (fun l => a (.front .inner l)) r i hi pos

/-! ## Kicking off a variation -/

def kick (h : Hub) (c : Coil) (y : Pt → ℝ) :=
  injectIn h 0 c.primal y

theorem kick_works (hh : h.Good) (hy : Regular K.g h.unit y)
    (hc : Works h K c ⟨n, false⟩) (hn : n ≤ 3)
    (hp : 0 < n → PrimalRest h c 3) :
    Works h K (kick h c y) ⟨n, true⟩ := by
  have lt : Tick.mk n true < accent 0 .outer :=
    lt_of_le_of_lt (full hn) (topTick_lt 0)
  have r : Room h K (through ⟨n, true⟩) 0 c.primal y := by
    refine ⟨Even.zero, ?_, hh, hy, (hc.primal_spec hh).scene⟩
    rintro (_ | _) z hz
    · exact le_trans hz lt.le
    · exact lt_of_le_of_lt hz lt
  have p : Works h K (inject h 0 c.primal y) ⟨n, true⟩ := by
    refine (r.scene ?_).spec
    intro i hi pos
    have rest := hp (pos.trans_le hi.1)
    have le : i.tick ≤ ceilingTick := ⟨hi.1.trans hn, hi.2⟩
    refine ⟨fun B => ?_, fun _ => basal_read hh rest le pos _⟩
    evt [(r.layout.read hh hi (.eik B)).plain, basal_read (y := y) hh rest le pos (.eik B)]
      with a b
    exact .vanish a fun x hx => b x hx
  apply p.congr hh
  intro l i hi
  exact Ev.all (by
    intro _ x _
    dsimp only
    rw [inject, editFace, coef_edit, ite_eq_right (hi.trans_lt lt).ne, add_zero]
    rfl)

theorem kick_targets (p : Coil) (y : Pt → ℝ) : Targets p (kick h p y) where
  base s i hd := by
    have ne : i.tick ≠ accent 0 .inner :=
      fun e => Bool.false_ne_true (hd.symm.trans (congrArg Tick.δ e))
    simp [kick, injectIn, editFace, coef_edit, ne, primal, hd]
  bg i hd l := by simp [kick, injectIn, editFace_bg, primal, hd]

/-! ## Quiet-start adjustment -/

section
variable {p : Coil} {y : Pt → ℝ}

/-- Pure variation coefficient kicked at order zero. -/
theorem kick_cell (n : ℕ) (k : ℤ) (f : Face) (l : Front) :
    cell n k true (kick h p y (.front f l)) =
      if f = .inner ∧ k = 0 ∧ n = 0 then knot h y f l else 0 := by
  rcases scheduled n k true with ⟨i, rfl, rfl, e⟩ | bad
  · rw [e, cell_self, kick, injectIn, editFace_fr, primal, coef_mk,
      ite_eq_left e.symm, zero_add]
    cases f
    · simp
    · simp [accent, toneMark, Tone.tick, e.symm, strike_eq, ← ite_and, and_comm]
  · rw [cell_nil bad, ite_eq_right]
    rintro ⟨_, rfl, rfl⟩
    exact bad (by decide)

theorem super_kick (he : Even d) :
    super d p (kick h p y) = injectIn h d p y := by
  funext s
  refine Rows.ext fun i => ?_
  cases s with
  | bg => simp [super, injectIn, editFace_bg]
  | front f l =>
    rw [super, mixin, coef_add, push_coef he, kick_cell, injectIn, editFace_fr, strike_eq]
    cases f
    · simp
    have t : (i.δ = true ∧ d ≤ i.n) ∧ i.k = 0 ∧ i.n - d = 0 ↔
        i.tick = accent d .inner ∧ i.k = 0 := by
      simp only [accent, toneMark, Tone.tick, Tick.mk.injEq]
      cases i.δ <;> simp
      omega
    simp only [true_and, and_true, ← ite_and, t]

end

theorem open_before {z : Tick} (p : Open h K c z) : Before h K c z :=
  p.mono (fun x hx => le_of_lt (show x < z from hx)) Set.Subset.rfl

theorem down_three (p : Before h K c ⟨4 + d, true⟩) : Works h K c ⟨3, false⟩ :=
  before_sub (lt_of_le_of_lt (full (by omega)) (topTick_lt d)) p

/-- The adjustment. -/
theorem inject_spec (p : Open h K c ⟨4 + d, true⟩) (hh : h.Good)
    (hp : PrimalRest h c 3) (hy : Regular K.g h.unit y) :
    Open h K (inject h d c y) ⟨4 + d, true⟩ := by
  by_cases he : Even d
  swap
  · simpa only [inject_odd he]
  have b := open_before p
  have w := kick_works hh hy (down_three b) le_rfl (fun _ => hp)
  have pre := super_before hh he (Ev.all (kick_targets _ _)) b w
  simp only [super_kick he] at pre
  have before : Scene h K (prior ⟨4 + d, true⟩) (inject h d c y) :=
    pre.scene.congr hh editFace_lower
  have r : Room h K (middle ⟨4 + d, true⟩) d c y :=
    ⟨he, fun _ _ => id, hh, hy, p.scene⟩
  exact (r.scene (fun _ hi _ => ⟨before.eik _ _ hi, before.wave _ _ hi (.inr hi)⟩)).spec

end

-- end internal

open ER Veil Focus Focus.Rows Coil

variable {h : Hub} {K : Scale} {c : ℋ Coil}

/-- Resonance adjustment in the quiet-start case. -/
@[expose] public def toggle (h : Hub) (c : Coil) (y : Pt → ℝ) (N : ℕ) : Coil :=
  let d := editFace c ⟨N-4, true⟩ .inner fun
    | .chi B => fun i x => if i.k = 0 then
        awaken x * (rad x)⁻¹ * y (X.cons (x 0) (B.sgn • dir x)) else 0
    | _ => 0
  editFace d ⟨N, true⟩ .outer fun
    | .chi B => fun i x => if i.k = 0 then (rad x)⁻¹ * y (h.label B x) else 0
    | _ => 0

public theorem toggle_spec {N : ℕ} (hc : Open h K c ⟨N, true⟩) (hh : h.Good)
    (hp : PrimalRest h c 3) (hn : 4 ≤ N) {y : ℋ (Pt → ℝ)} (hy : Regular K.g h.unit y) :
    Open h K (toggle h c y N) ⟨N, true⟩ := /-impl-/ by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [toggle, show 4 + d - 4 = d by omega]
  exact inject_spec hc hh hp hy

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Test
