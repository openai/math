module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.Amplify

/-!
# A stable trajectory of envelope operators

Through any beat, for a single requested carrier: deposit evolves via
gear `path`. High: sorting between two seats with pilots. Received
coefficient given recursively by the other seat's frozen transmission
of its initial pilot vector (no windows yet!).

`full_near`: at full-strength beats, near ideal, which alternates sign
on y (high). `tell`: data readout gear compressed to a scalar. Near id,
approximately inverted by truncated Neumann series on a scale of Gevrey norms.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric VortexLayer
open scoped FastNormed FastVector ContDiff ComplexConjugate

variable {p : TierBudgets} (a : Setting p) [Taut a]

section
/-!
## Sorter/amplifier trajectory

Main estimates at full beats by a *slow* error recurrence.
-/

/-! ### Frames and fees -/

def frame (j : ℕ) (c : Bool) : Frame := ⟨oddFlag j, c⟩

lemma frame_step (j c) : frame (j + 1) c = (frame j c).next := by
  rw [frame, odd_step]; rfl

lemma frame_last (p : TierBudgets) (c) : frame p.rounds c = frame 0 c := by
  rw [frame, odd_even Tuned.rounds_even]; rfl

lemma tiny_rounds : (p.rounds : ℝ) ≤ p.tierBudget 2 := by
  apply le_trans _ Tuned.tiny_count
  rw [Nat.cast_le, count]
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)

lemma tiny_modules : (p.modules : ℝ) ≤ p.tierBudget 2 := by
  apply le_trans _ Tuned.tiny_count
  rw [Nat.cast_le, count]
  have := Nat.le_mul_of_pos_left (p.modules + 1) (Tuned.rounds_pos (p := p))
  omega

/-! ### Iterating the amplifier -/

def chain (f : Frame) (k : ℝ) : ℕ → Gear
  | 0 => Gear.byMatrix 1
  | i + 1 => (amplify a f k (oddFlag i)).comp (chain f k i)

lemma chain_mirror (f k i) : Mirrors (chain a f k i) (chain a f (-k) i) := by
  induction i with
  | zero => exact Mirrors.byMatrix (fun _ => rfl)
  | succ i ih => exact (amplify_mirror a f k _).comp ih

/-- Leading product for the amplifier chain. -/
def column (k : ℝ) (i : ℕ) : Matrix3 :=
  if k = 0 ∨ i = 0 then 1 else elementary (rx (oddFlag i)) 1

lemma column_norm (k i) : ‖column k i‖ ≤ 1 := by
  rw [column]; split
  · exact norm_one.le
  exact norm_el ..

lemma el_mul (i j l) :
    (elementary i j : Matrix3) * elementary j l = elementary i l := by
  apply ContinuousLinearMap.ext; intro v
  rw [mul_apply_eq_comp, elementary_apply, elementary_apply, elementary_apply]
  simp

lemma column_step (k i) :
    liftMatrix k (oddFlag i) * column k i = column k (i + 1) := by
  by_cases h : k = 0
  · simp [h, liftMatrix, column]
  have hr (b) : rx (!b) = tx b := by cases b <;> rfl
  simp only [liftMatrix, column, odd_step, hr, ite_eq_right h,
    or_iff_right h, ite_eq_right (Nat.succ_ne_zero _)]
  split
  · subst i; rw [mul_one]; rfl
  exact el_mul ..

abbrev yProj : Matrix3 := elementary 1 1

lemma column_full {k} (hne : k ≠ 0) : column k p.modules = yProj := by
  rw [column, ite_eq_right (not_or.mpr ⟨hne, Tuned.modules_pos.ne'⟩),
    odd_even Tuned.modules_even]
  rfl

variable (s : Scale p)

lemma chain_near (low : Prop) (f) {k} (hk : Snapped p k) {i} (hi : i ≤ p.modules) :
    Near s low (chain a f k i) (3 * i) (column k i) (p.κ ^ (-0.0006 : ℝ)) := by
  let ε := p.κ ^ (-0.0007 : ℝ)
  have hc (l : ℕ) (hl : l ≤ p.modules) : 2 * l * ε ≤ p.κ ^ (-0.0006 : ℝ) := by
    payfund [Nat.cast_le (α := ℝ) |>.mpr hl, tiny_modules (p := p)]
  refine Near.relax ?_ (hc _ hi)
  induction i with
  | zero =>
    rw [chain, Nat.cast_zero, mul_zero, mul_zero, zero_mul, column, ite_eq_left (Or.inr rfl)]
    exact Near.byMatrix 1 (fun _ _ h => h)
  | succ i ih =>
    have hi' := (Nat.le_succ _).trans hi
    have h := (amplify_leading a f hk (oddFlag i) s low).comp (ih hi')
    rw [chain, Nat.cast_succ, mul_add (3 : ℝ), mul_one, ← column_step]
    refine h.relax ?_
    rw [add_comm, mul_add (2 : ℝ), add_mul, mul_one]
    apply add_le_add
    · payfund [lift_bound k (oddFlag i)]
    · payfund [hc i hi', column_norm k i]

/-! ### Full recursion -/

def pilotSeed (c : Bool) : C3 := (face c : ℂ) • unitVec 1

@[simp] lemma pilotSeed_bar (c) : bar (pilotSeed c) = pilotSeed c := by
  rw [pilotSeed, bar_smul, bar_unitVec, Complex.conj_ofReal]

lemma pilotSeed_norm (c) : ‖pilotSeed c‖ = 1 := by
  rw [pilotSeed, norm_smul, norm_unitVec, Complex.norm_real, Real.norm_eq_abs,
    face_abs, one_mul]

def send (p : TierBudgets) (f : Frame) (k : ℝ) (v : C3) : ℂ :=
  - ((hear p f k).matrix v) 2

def roundGear (k : ℝ) (j i : ℕ) (c : Bool) (d : ℂ) :=
  (chain a (frame (j + 1) c) (carrier p (j + 1) k) i).comp
    (sorting p (frame j c) (carrier p j k) d)

/-- From deposit through beat `(j,i)`, in seat `c`.
Starts with scrub gear at `j=0`, full strength (`i` then ignored). -/
def path (k : ℝ) : ℕ → ℕ → Bool → Gear
  | 0, _, c => wash p (frame 0 c) (carrier p 0 k)
  | j + 1, i, c =>
    let d := send p (frame j (!c)) (carrier p j k)
      ((path k j p.modules (!c)).matrix (pilotSeed (!c)))
    (roundGear a k j i c d).comp (path k j p.modules c)

/-- Frozen-action pilot on a seat. -/
def pilotVec (k : ℝ) (j i : ℕ) (c : Bool) : C3 :=
  (path a k j i c).matrix (pilotSeed c)

def sent (k : ℝ) (j : ℕ) (c : Bool) : ℂ :=
  send p (frame j c) (carrier p j k) (pilotVec a k j p.modules c)

section

omit [Taut a]

lemma path_zero (k i c) : path a k 0 i c = wash p (frame 0 c) (carrier p 0 k) := by
  rw [path]

lemma path_step (k j i c) :
    path a k (j + 1) i c =
      (roundGear a k j i c (sent a k j (!c))).comp (path a k j p.modules c) := by
  rw [path]; rfl

lemma path_sort (k j c) : path a k (j + 1) 0 c =
    (sorting p (frame j c) (carrier p j k) (sent a k j (!c))).comp
      (path a k j p.modules c) := by
  rw [path_step, roundGear, chain]; rfl

lemma path_amp (k j i c) : path a k (j + 1) (i + 1) c =
    (amplify a (frame (j + 1) c) (carrier p (j + 1) k) (oddFlag i)).comp
      (path a k (j + 1) i c) := by
  rw [path_step, path_step, roundGear, roundGear, chain]; rfl

end

lemma round_mirror (k j i c d) :
    Mirrors (roundGear a k j i c d) (roundGear a (-k) j i c (conj d)) := by
  simp only [roundGear, carrier_neg]
  exact (chain_mirror ..).comp (sorting_mirror ..)

lemma path_mirror (k j i c) : Mirrors (path a k j i c) (path a (-k) j i c) := by
  induction j generalizing i c with
  | zero =>
    rw [path_zero, path_zero, carrier_neg]
    exact mist_mirror ..
  | succ j ih =>
    have hv b : pilotVec a (-k) j p.modules b = bar (pilotVec a k j p.modules b) := by
      rw [pilotVec, pilotVec, ← (ih _ _).matrix, pilotSeed_bar]
    have hd b : sent a (-k) j b = conj (sent a k j b) := by
      rw [sent, sent, hv, carrier_neg, send, send, (hear_mirror ..).matrix, map_neg]
      rfl
    rw [path_step, path_step, hd]
    exact (round_mirror ..).comp (ih ..)

/-! ### Leading approximation -/

/-- Slots consumed to reach full beat after `j` sorts. -/
def fare (p : TierBudgets) (j : ℕ) : ℝ :=
  1 + j * (4 + 3 * p.modules)

def loss (p : TierBudgets) (j : ℕ) : ℝ :=
  65536 ^ j * p.κ ^ (-0.0005 : ℝ)

lemma loss_lo (p : TierBudgets) (j : ℕ) : p.κ ^ (-0.0005 : ℝ) ≤ loss p j := by
  rw [loss]
  payfund [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65536) (n := j)]

lemma loss_hi {j} (h : j ≤ p.rounds) : loss p j ≤ p.κ ^ (-0.00045 : ℝ) := by
  rw [loss, show (65536 : ℝ) = 2 ^ (16 : ℕ) by norm_num, pow_right_comm]
  payfund [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h, Tuned.rounds_cap (p := p),
    show (0 : ℝ) ≤ 2 ^ j by positivity]

lemma fare_le {j} (h : j ≤ p.rounds) : fare p j ≤ p.tierBudget 3 := by
  rw [fare]
  payfund [(Nat.cast_le (α := ℝ)).mpr h, tiny_rounds (p := p), tiny_modules (p := p)]

def ideal (k : ℝ) (j : ℕ) : Matrix3 :=
  if k = 0 ∨ j = 0 then 1 else (face (oddFlag j) : ℂ) • yProj

def changeSign (k : ℝ) : Matrix3 :=
  if k = 0 then 1 else -yProj

lemma ideal_zero (k) : ideal k 0 = 1 := ite_eq_left (Or.inr rfl)

lemma ideal_norm (k j) : ‖ideal k j‖ ≤ 1 := by
  rw [ideal]; split
  · exact norm_one.le
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, face_abs, one_mul]
  exact norm_el ..

lemma changeSign_norm (k) : ‖changeSign k‖ ≤ 1 := by
  rw [changeSign]; split
  · exact norm_one.le
  rw [norm_neg]; exact norm_el ..

lemma ideal_step (k j) : changeSign k * ideal k j = ideal k (j + 1) := by
  by_cases h : k = 0
  · simp [h, changeSign, ideal]
  rw [changeSign, ite_eq_right h, ideal, ideal, ite_eq_right (not_or.mpr ⟨h, Nat.succ_ne_zero _⟩),
    odd_step, face_not, Complex.ofReal_neg, neg_smul, neg_mul yProj]
  split
  · rename_i e
    rw [e.resolve_left h, odd_zero, show face false = 1 by rfl,
      Complex.ofReal_one, one_smul, mul_one]
  rw [mul_smul_comm, el_mul]

lemma ideal_pilot {k : ℝ} (hne : k ≠ 0) (j c) :
    ideal k j (pilotSeed c) = pilotSeed (frame j c).sign := by
  rw [ideal, pilotSeed, pilotSeed, Frame.sign, frame]
  split
  · rename_i e
    rw [e.resolve_left hne, odd_zero, one_apply_eq_self]
    simp
  dsimp only
  rw [face_xor, Complex.ofReal_mul, smul_apply, map_smul, elementary_apply]
  simp [mul_smul]

section
variable {k : ℝ} (hk : SnapTrack p k) {j} (hj : j ≤ p.rounds)
  (hv : ∀ c, ‖pilotVec a k j p.modules c - ideal k j (pilotSeed c)‖ ≤ loss p j)

omit [Taut a]
include hj hv

lemma fullVec_size (c) : ‖pilotVec a k j p.modules c‖ ≤ 2 := by
  rw [← sub_add_cancel (pilotVec ..) (ideal k j (pilotSeed c))]
  refine (norm_add_le ..).trans ((add_le_add (hv c) ((ideal k j).le_opNorm _)).trans ?_)
  payfund [pilotSeed_norm c, ideal_norm k j, loss_hi hj]

lemma sent_size (c) : ‖sent a k j c‖ ≤ 4 := by
  rw [sent, send, norm_neg]
  refine (PiLp.norm_apply_le _ _).trans ?_
  pay [hear_bound (p := p) (frame j c) (carrier p j k), fullVec_size a hj hv c]

include hk

lemma sent_near (hne : k ≠ 0) (c) :
    ‖sent a k j c - face (frame j c).sign‖ ≤ 2 * loss p j := by
  rw [sent, send, hear_z _ (mt hk.zero.mp hne), neg_neg]
  let v := pilotVec a k j p.modules c
  let M := (wash p (frame j c) (carrier p j k)).matrix
  rw [show (face (frame j c).sign : ℂ) = ideal k j (pilotSeed c) 1 by
    rw [ideal_pilot hne, pilotSeed]
    simp]
  refine (PiLp.norm_apply_le (M v - ideal k j (pilotSeed c)) 1).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_
  rw [two_mul]
  refine add_le_add (((M - 1).le_opNorm v).trans ?_) (hv c)
  payfund [mist_close (frame j c) (hk.snapped hj) false,
    fullVec_size a hj hv c, loss_lo p j]

lemma pressure_flip (hne : k ≠ 0) (c) :
    ‖sent a k j (!c) * face (frame j c).sign + 1‖ ≤ 2 * loss p j := by
  have hsign : (frame j (!c)).sign = !(frame j c).sign := by
    simp [frame, Frame.sign]
  have h := sent_near a hk hj hv hne (!c)
  rw [hsign] at h
  cases hs : (frame j c).sign <;> simp [face, hs] at h ⊢
  · exact h
  rw [← norm_neg, neg_add, neg_neg]; exact h

/-- After y-projection at high frequency, the frozen sorting matrix
flips y, up to the incoming pressure and small wash errors. -/
lemma column_flip (c) :
    ‖column (carrier p (j + 1) k) p.modules *
      (sorting p (frame j c) (carrier p j k) (sent a k j (!c))).matrix -
      changeSign k‖ ≤ 16 * loss p j := by
  have hl := loss_lo p j
  rw [changeSign]
  split
  · subst k
    rw [carrier_zero, column, ite_eq_left (Or.inl rfl), carrier_zero, sorting_zero,
      one_mul, sub_self, norm_zero]
    payfund [hl]
  rename_i hne
  rw [column_full (mt hk.zero.mp hne), sub_neg_eq_add]
  have hc : carrier p j k ≠ 0 := mt hk.zero.mp hne
  let M := (wash p (frame j c) (carrier p j k)).matrix
  let z : ℂ := sent a k j (!c) * face (frame j c).sign
  apply ContinuousLinearMap.opNorm_le_bound _ (by payfund [hl])
  intro v
  rw [sorting_high _ hc, add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    elementary_apply, kick_y, hear_z _ hc, neg_mul_neg, elementary_apply,
    ← add_smul, norm_smul, norm_unitVec, mul_one]
  change ‖z * M v 1 + v 1‖ ≤ _
  let e := (M - 1) v
  have he : e 1 = M v 1 - v 1 := rfl
  rw [show z * M v 1 + v 1 = (z + 1) * M v 1 - e 1 by
    rw [he, add_mul, one_mul]; abel]
  payfund [PiLp.norm_apply_le (M v) 1, PiLp.norm_apply_le e 1,
    pressure_flip a hk hj hv hne c, mist_bound (p := p) (frame j c) (carrier p j k) false,
    mist_close (frame j c) (hk.snapped hj) false, hl]

end

variable {k : ℝ} {j : ℕ}

omit [Taut a] in
lemma pilotVec_estimate (hj : j ≤ p.rounds) (c)
    (h : Near s (k = 0) (path a k j p.modules c) (fare p j) (ideal k j) (loss p j)) :
    ‖pilotVec a k j p.modules c - ideal k j (pilotSeed c)‖ ≤ loss p j := by
  set G := path a k j p.modules c
  have hmat := h.matrix (by payfund [fare_le hj])
  refine ((G.matrix - ideal k j).le_opNorm (pilotSeed c)).trans ?_
  rw [pilotSeed_norm, mul_one]
  exact hmat

variable (hk : SnapTrack p k)
include hk

lemma round_near (hj : j < p.rounds) {i} (hi : i ≤ p.modules)
    (c) {d} (hd : ‖d‖ ≤ 4) :
    Near s (k = 0) (roundGear a k j i c d) (4 + 3 * i)
      (column (carrier p (j + 1) k) i *
        (sorting p (frame j c) (carrier p j k) d).matrix)
      (p.κ ^ (-0.00055 : ℝ)) := by
  apply ((chain_near a s _ _ (hk.snapped hj) hi).comp
    (sorting_near _ s (hk.snapped hj.le) hk.zero.mpr hd)).relax
  payfund [column_norm (carrier p j.succ k) i,
    sorting_bound (p := p) (frame j c) (carrier p j k) hd]

/-- The full-strength induction. Per-round approximation by `changeSign`
via `column_flip` (itself fed by incoming approximation). -/
lemma full_near (hj : j ≤ p.rounds) (c) :
    Near s (k = 0) (path a k j p.modules c) (fare p j) (ideal k j) (loss p j) := by
  induction j generalizing c with
  | zero =>
    rw [path_zero, fare, Nat.cast_zero, zero_mul, add_zero, ideal_zero]
    apply ((mist_near (frame 0 c) s _ (carrier p 0 k) false).switch 1).relax
    payfund [mist_close (frame 0 c) (hk.snapped hj) false, loss_lo p 0]
  | succ j ih =>
    have hj' := (Nat.le_succ j).trans hj
    have hv := fun c => pilotVec_estimate a s hj' c (ih hj' c)
    have hr := (round_near a s hk hj le_rfl c (sent_size a hj' hv (!c))).switch (changeSign k)
    have hfare : fare p (j + 1) = fare p j + (4 + 3 * p.modules) := by
      rw [fare, fare, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
    have hl : loss p (j + 1) = 65536 * loss p j := by
      rw [loss, loss, pow_succ', mul_assoc]
    rw [path_step, hfare, ← ideal_step, hl]
    apply (hr.comp (ih hj' c)).relax
    payfund [ideal_norm k j, changeSign_norm k, column_flip a hk hj' hv c,
      loss_lo p j, loss_hi hj']

omit hk in
def dataScale (p : TierBudgets) : Scale p := ⟨p.κ ^ (-0.98101 : ℝ), by payfund []⟩

omit hk in
@[scoped trop_rule]
lemma data_scale (p) : (dataScale p).length = p.κ ^ (-0.98101 : ℝ) := rfl

lemma sent_bound (hj : j ≤ p.rounds) (c) : ‖sent a k j c‖ ≤ 4 :=
  sent_size a hj
    (fun c => pilotVec_estimate a _ hj c (full_near a (dataScale p) hk hj c)) c

lemma path_bound (hj : j ≤ p.rounds) {i} (hi : i ≤ p.modules) (c) :
    Near s (k = 0) (path a k j i c) (p.tierBudget 4) 0 1024 := by
  match j with
  | 0 =>
    rw [path_zero]
    apply (((mist_near _ s _ _ false).switch 0).pad (by payfund [])).relax
    payfund [mist_bound (p := p) (frame 0 c) (carrier p 0 k) false]
  | j + 1 =>
    have hj' := (Nat.le_succ j).trans hj
    have hu := sent_bound a hk hj' (!c)
    have hr := round_near a s hk hj hi c hu
    have ht : fare p j + (4 + 3 * i) ≤ p.tierBudget 4 := by
      payfund [fare_le hj', Nat.cast_le (α := ℝ) |>.mpr hi, tiny_modules (p := p)]
    rw [path_step]
    apply (((hr.comp (full_near a s hk hj' c)).switch 0).pad ht).relax
    rw [sub_zero]
    payfund [column_norm (carrier p (j + 1) k) i, ideal_norm k j, loss_hi hj',
      sorting_bound (p := p) (frame j c) (carrier p j k) hu]

lemma pilotVec_bound (hj : j ≤ p.rounds) {i} (hi : i ≤ p.modules) (c) :
    ‖pilotVec a k j i c‖ ≤ 1024 := by
  have h := (path_bound a (dataScale p) hk hj hi c).matrix (by payfund [])
  rw [sub_zero] at h
  refine ((path a k j i c).matrix.le_opNorm _).trans ?_
  rw [pilotSeed_norm, mul_one]
  exact h

lemma propagate {K n F A} (hF : Swatch s K n F A) (hn : 0 ≤ n)
    (hu : n + p.tierBudget 4 ≤ limit p)
    (hj : j ≤ p.rounds) {i} (hi : i ≤ p.modules) (c) :
    Swatch s K (n + p.tierBudget 4) ((path a k j i c).run F) (1024 * A) ∧
    (k = 0 → Transverse F → Transverse ((path a k j i c).run F)) := by
  have h := path_bound a s hk hj hi c
  have hrun := h.run hF hn hu
  rw [norm_zero, add_zero] at hrun
  exact ⟨hrun, (h.advance hF hn hu).2⟩

end

section
/-!
## Reading and inverting a data trajectory
-/

abbrev Line := R3 → ℂ

def thread : ℂ →L[ℂ] C3 := ContinuousLinearMap.toSpanSingleton ℂ (unitVec 1)

def insertY : Line →ₗ[ℝ] Field := (thread.restrictScalars ℝ).toLinearMap.compLeft R3

abbrev coord (i : Fin 3) : C3 →L[ℂ] ℂ := EuclideanSpace.proj i

lemma coord_norm (i) : ‖coord i‖ ≤ 1 := norm_euc_proj_le i

lemma thread_apply (z) : thread z = z • unitVec 1 := rfl

lemma thread_norm : ‖thread‖ ≤ 1 := by simp [thread]

lemma transverse_y (u) : Transverse (insertY u) := by
  intro x; change thread (u x) 0 = 0; simp [thread_apply]

lemma mirror_y (u) : insertY (conj ∘ u) = bar ∘ insertY u := by
  funext x
  change thread (conj (u x)) = bar (thread (u x))
  rw [thread_apply, thread_apply, bar_smul, bar_unitVec]

lemma Swatch.threaded {s : Scale p} {K n} {u : Line} {A} (h : Swatch s K n u A) :
    Swatch s K n (insertY u) A :=
  (h.post thread).relax (mul_le_of_le_one_left h.nn thread_norm)

abbrev baseFrame := frame 0 false

def finalPath (k) :=
  (finish p baseFrame (carrier p p.rounds k)).comp
    (path a k p.rounds p.modules false)

/-- The final reading, high = minus z of the vortex, low = y (transverse). -/
def tell (k : ℝ) : Line →ₗ[ℝ] Line :=
  (if k = 0 then
    ((coord 1).restrictScalars ℝ).toLinearMap.compLeft R3
  else
    (((-coord 2).restrictScalars ℝ).toLinearMap.compLeft R3).comp
      (vortex baseFrame (carrier p p.rounds k)).run) ∘ₗ
  (finalPath a k).run ∘ₗ insertY

omit [Taut a] in
lemma tell_zero (u x) : tell a 0 u x = (finalPath a 0).run (insertY u) x 1 := by
  rw [tell, ite_eq_left rfl]; rfl

omit [Taut a] in
lemma tell_high {k} (hne : k ≠ 0) (u x) :
    tell a k u x = - (vortex baseFrame (carrier p p.rounds k)).run
      ((finalPath a k).run (insertY u)) x 2 := by
  rw [tell, ite_eq_right hne]; rfl

lemma final_mirror (k) : Mirrors (finalPath a k) (finalPath a (-k)) := by
  rw [finalPath, finalPath, carrier_neg]
  exact (finish_mirror ..).comp (path_mirror ..)

lemma tell_mirror (k u) : tell a (-k) (conj ∘ u) = conj ∘ tell a k u := by
  have h := (final_mirror a k).run
  funext x
  rw [Function.comp_apply]
  by_cases hne : k = 0
  · subst k; rw [neg_zero] at h ⊢
    rw [tell_zero, tell_zero, mirror_y, h]; rfl
  rw [tell_high a (neg_ne_zero.mpr hne), tell_high a hne, mirror_y, h,
    carrier_neg, (vortex_mirror ..).run, map_neg]
  rfl

abbrev gainDebt (p : TierBudgets) := p.κ ^ (-0.0001 : ℝ)
abbrev tellCost (p : TierBudgets) := p.tierBudget 5

section
variable (s : Scale p) {k} (hk : SnapTrack p k)

lemma ideal_thread (p : TierBudgets) (k z) :
    ideal k p.rounds (thread z) = thread z := by
  rw [ideal]; split
  · rfl
  rw [odd_even Tuned.rounds_even, show face false = 1 by rfl,
    Complex.ofReal_one, one_smul, elementary_apply, thread_apply]
  simp

include hk

lemma final_near :
    Near s (k = 0) (finalPath a k) (p.tierBudget 4)
      (ideal k p.rounds) (p.κ ^ (-0.0003 : ℝ)) := by
  have h := ((finish_near baseFrame s (k = 0) (carrier p p.rounds k)).switch 1).comp
    (full_near a s hk le_rfl false)
  rw [one_mul, norm_one, finish_mat] at h
  apply (h.pad (by payfund [fare_le (p := p) le_rfl])).relax
  payfund [ideal_norm k p.rounds, loss_hi (p := p) le_rfl,
    mist_close baseFrame (hk.snapped le_rfl) false]

lemma final_high (hne : k ≠ 0) :
    Near s (k = 0)
      ((vortex baseFrame (carrier p p.rounds k)).comp (finalPath a k))
      (tellCost p) (edge (carrier p p.rounds k) * ideal k p.rounds) (gainDebt p) := by
  apply (((vortex_near baseFrame (carrier p p.rounds k) s hne).comp
    (final_near a s hk)).pad (by payfund [])).relax
  have he : ‖(vortex baseFrame (carrier p p.rounds k)).matrix‖ ≤ 1 := norm_edge _
  payfund [he, coeff_small (hk.snapped le_rfl) (mt hk.zero.mp hne), ideal_norm k p.rounds]

lemma residual {K n} {u : Line} {A} (hu : Swatch s K n u A)
    (hn : 0 ≤ n) (hl : n + tellCost p ≤ limit p) :
    Swatch s K (n + tellCost p) (u - tell a k u) (gainDebt p * A) := by
  by_cases hne : k = 0
  · subst k
    have eq : u - tell a 0 u = ⇑(-coord 1) ∘
        ((finalPath a 0).run (insertY u) - ideal 0 p.rounds ∘ insertY u) := by
      funext x
      change u x - tell a 0 u x = -(_ - ideal 0 p.rounds (thread (u x)) 1)
      rw [ideal_thread, tell_zero, thread_apply]
      simp
    rw [eq]
    have h := (final_near a s hk).pad (by payfund [] : p.tierBudget 4 ≤ tellCost p)
    apply ((h.advance hu.threaded hn hl).1.post _).relax
    rw [norm_neg]; payfund [coord_norm 1, hu.nn]
  let v := carrier p p.rounds k
  have eq : u - tell a k u = coord 2 ∘
      (((vortex baseFrame v).comp (finalPath a k)).run (insertY u) -
        ⇑(edge v * ideal k p.rounds) ∘ insertY u) := by
    funext x
    change u x - tell a k u x = _ - edge v (ideal k p.rounds (thread (u x))) 2
    rw [ideal_thread, tell_high a hne, edge, ite_eq_right (mt hk.zero.mp hne),
      thread_apply, neg_apply, curlCoeff_apply]
    simp [cross, add_comm]
    rfl
  rw [eq]
  have w := ((final_high a s hk hne).advance hu.threaded hn hl).1
  exact (w.post _).relax (mul_le_of_le_one_left w.nn (coord_norm 2))

end

/-! ### Finite Neumann series -/

def neumann (k : ℝ) : ℕ → (Line →ₗ[ℝ] Line)
  | 0 => 0
  | n + 1 => LinearMap.id + ((LinearMap.id - tell a k).comp (neumann k n))

omit [Taut a] in
lemma neumann_step (k n u) :
    neumann a k (n + 1) u = u + (neumann a k n u - tell a k (neumann a k n u)) := rfl

lemma neumann_mirror (k n u) :
    neumann a (-k) n (conj ∘ u) = conj ∘ neumann a k n u := by
  induction n with
  | zero => exact funext fun _ => (map_zero _).symm
  | succ n ih =>
    rw [neumann_step, neumann_step, ih, tell_mirror]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_add, map_sub]

lemma neumann_bound (s : Scale p) {k} (hk : SnapTrack p k)
    {K} {u : Line} {A} (hu : Swatch s K 0 u A)
    (n : ℕ) (hl : n * tellCost p ≤ limit p) :
    Swatch s K (n * tellCost p) (neumann a k n u) (2 * A) ∧
    Swatch s K (n * tellCost p) (u - tell a k (neumann a k n u)) (gainDebt p ^ n * A) := by
  induction n with
  | zero =>
    rw [neumann, LinearMap.zero_apply, map_zero, sub_zero, pow_zero, one_mul, Nat.cast_zero,
      zero_mul]
    exact ⟨Swatch.zero.relax (by pay [hu.nn]), hu⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hl ⊢
    have ht : 0 ≤ (n : ℝ) * tellCost p := by payfund []
    obtain ⟨hv, hr⟩ := ih ((le_add_of_nonneg_right (by payfund [])).trans hl)
    rw [neumann_step]
    constructor
    · apply ((hu.pad (by payfund [])).add (residual a s hk hv ht hl)).relax
      payfund [hu.nn]
    let v := neumann a k n u
    rw [show u + (v - tell a k v) = v + (u - tell a k v) by abel,
      map_add, ← sub_sub, pow_succ', mul_assoc]
    exact residual a s hk hr ht hl

def depth (p : TierBudgets) : ℕ := ⌈p.tierBudget 6⌉₊

lemma depth_bound (p : TierBudgets) : (depth p : ℝ) * tellCost p ≤ p.tierBudget 7 := by
  rw [depth]
  payfund [Nat.ceil_lt_add_one (by payfund [] : 0 ≤ p.tierBudget 6)]

lemma depth_tiny (p : TierBudgets) : gainDebt p ^ depth p ≤ (p.bond 5)⁻¹ := by
  have he : gainDebt p ≤ Real.exp (-(1 / 2)) :=
    (show gainDebt p ≤ 1 - 1 / 2 by norm_num; payfund []).trans (Real.one_sub_le_exp_neg _)
  apply (pow_le_pow_left₀ (by payfund []) he _).trans
  rw [← Real.exp_nat_mul, p.bond_eq, ← Real.exp_neg, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
  payfund [show p.tierBudget 6 ≤ (depth p : ℝ) from Nat.le_ceil _]

def prepare (k : ℝ) := neumann a k (depth p)

lemma prepare_bound (s : Scale p) {k} (hk : SnapTrack p k)
    {K} {u : Line} {A} (hu : Swatch s K 0 u A) :
    Swatch s K (p.tierBudget 7) (prepare a k u) (2 * A) ∧
    Swatch s K (p.tierBudget 7) (u - tell a k (prepare a k u)) (p.D ^ 100 * A) := by
  have hd := depth_bound p
  obtain ⟨h, r⟩ := neumann_bound a s hk hu _ (hd.trans (by payfund []))
  refine ⟨h.pad hd, (r.pad hd).relax (mul_le_mul_of_nonneg_right ?_ hu.nn)⟩
  exact (depth_tiny p).trans (by payfund [])

end

end VorticityPreparation.LayerGeneration.Purify.Weave

end

end OAI.MathematicalPhysics.NavierStokes
