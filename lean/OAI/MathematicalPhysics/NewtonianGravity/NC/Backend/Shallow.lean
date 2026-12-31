module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bounds

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Backend

open Filter

/-! ### Quick operations -/

abbrev Q1 (f : ℕ → ℕ) := Quick (fun n _ _ => f n)
abbrev Q2 (f : ℕ → ℕ → ℕ) := Quick (fun n _ j => f n j)

section

variable {f g h k : ℕ → ℕ → ℕ → ℕ}

theorem qcomp (hf : Quick f) (hg : Quick g) (hh : Quick h) (hk : Quick k) :
    Quick (fun n i j => f (g n i j) (h n i j) (k n i j)) := by
  induction hf with
  | n => exact hg
  | i => exact hh
  | j => exact hk
  | const => exact .const _
  | add _ _ a b => exact .add a b
  | sub _ _ a b => exact .sub a b
  | mul _ _ a b => exact .mul a b
  | div _ _ a b => exact .div a b
  | size _ a => exact .size a
  | cut _ _ a b => exact .cut a b

theorem qcongr (hf : Quick f) (he : ∀ n i j, f n i j = g n i j) : Quick g :=
  (show f = g by funext n i j; exact he ..) ▸ hf

theorem qmod (hf : Quick f) (hg : Quick g) :
    Quick (fun n i j => f n i j % g n i j) :=
  qcongr (hf.sub (hg.mul (hf.div hg))) (fun _ _ _ => Nat.mod_eq_sub_mul_div.symm)

theorem qzero (hf : Quick f) (hh : Quick h) (hk : Quick k) :
    Quick (fun n i j => if f n i j = 0 then h n i j else k n i j) := by
  -- 1-f is the zero indicator
  have hz := Quick.sub (.const 1) hf
  apply qcongr ((hz.mul hh).add ((Quick.sub (.const 1) hz).mul hk))
  intro n i j
  cases f n i j with
  | zero => simp
  | succ x => rw [ite_eq_right (Nat.succ_ne_zero _), show 1-x.succ = 0 by omega]; simp

theorem qlt (hf : Quick f) (hg : Quick g) (hh : Quick h) (hk : Quick k) :
    Quick (fun n i j => if f n i j < g n i j then h n i j else k n i j) := by
  apply qcongr (qzero (hg.sub hf) hk hh)
  intro n i j
  simp only [Nat.sub_eq_zero_iff_le, ← not_lt, ite_not]

theorem qpow (hf : Quick f) (a : ℕ) : Quick (fun n i j => f n i j ^ a) := by
  induction a with
  | zero => simp only [pow_zero]; exact .const _
  | succ a ih => simp only [pow_succ]; exact .mul ih hf

theorem qtwoPow (hf : Quick f) : Quick (fun n i j => 2 ^ (f n i j).size) := by
  apply qcongr (hf.size.cut (.add (.mul (.const 2) hf) (.const 1)))
  exact fun _ _ _ => ite_eq_left (Nat.lt_size.mpr (two_pow_size_le _))

theorem qbit (hf : Quick f) (hg : Quick g) :
    Quick (fun n i j => ((f n i j).testBit (g n i j)).toNat) := by
  apply qcongr (qmod (hf.div (hg.cut hf)) (.const 2))
  intro n i j
  split
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    generalize f n i j / 2 ^ g n i j = x
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e] <;> rfl
  · rw [testBit_of_size_le (Nat.le_of_not_gt ‹_›), Nat.div_zero]; rfl

theorem qbase (k : ℕ) : Q1 (fun n => (n+2)^k) :=
  qpow (.add .n (.const 2)) _

theorem Q1.poly {w : ℕ → ℕ} (hw : Q1 w) : IsPoly ⊤ id w :=
  Quick.poly hw IsPoly.self (IsPoly.const 0) (IsPoly.const 0)

theorem qbound {α : Type*} {l : Filter α} {n f : α → ℕ} (hf : IsPoly l n f) :
    ∃ w, Q1 w ∧ ∀ᶠ a in l, f a < w (n a) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨fun n => (n+2)^k+1, .add (qbase _) (.const 1), hk.mono fun _ => Nat.lt_succ_of_le⟩

end

/-! ### Low-level blocks -/

abbrev Row := ℕ → Bool

def Agree (w : ℕ) (x y : Row) := ∀ j, j < w → x j = y j

def clip (w : ℕ) (x : Row) : Row := fun j => if j < w then x j else false

theorem clip_bits {w a : ℕ} (h : a.size ≤ w) : clip w a.testBit = a.testBit := by
  funext j
  by_cases hj : j < w
  · exact ite_eq_left hj
  · exact (ite_eq_right hj).trans (testBit_of_size_le (h.trans (le_of_not_gt hj))).symm

theorem clip_congr {w : ℕ} {x y : Row} (h : Agree w x y) : clip w x = clip w y := by
  funext j
  unfold clip
  split
  · exact h j ‹_›
  · rfl

def fst (x : Row) : Row := fun j => x (2*j)
def snd (x : Row) : Row := fun j => x (2*j+1)
def zip (x y : Row) : Row := fun j => if j % 2 = 0 then x (j/2) else y (j/2)

theorem zip_even (x y : Row) (j) : zip x y (2*j) = x j := by
  rw [zip, ite_eq_left (by omega), show 2*j/2 = j by omega]

theorem zip_odd (x y : Row) (j) : zip x y (2*j+1) = y j := by
  rw [zip, ite_eq_right (by omega), show (2*j+1)/2 = j by omega]

theorem zip_bits (x y : ℕ) : zip x.testBit y.testBit = (weave x y).testBit :=
  funext fun _ => (testBit_weave ..).symm

theorem zip_self (x : Row) : zip (fst x) (snd x) = x := by
  funext j
  unfold zip fst snd
  split <;> exact congrArg x (by omega)

/-- Circuit without width bound. At any width above `cap`, gates below the width
read only below the width. -/
structure Box where
  depth : ℕ → ℕ
  src : Bool → ℕ → ℕ → ℕ → ℕ
  op : ℕ → ℕ → ℕ → ℕ
  cap : ℕ → ℕ
  qdepth : Q1 depth
  qsrc : ∀ b, Quick (src b)
  qop : Quick op
  qcap : Q1 cap
  shallow : Polylog ⊤ id depth
  bound : ∀ b n i j, src b n i j ≤ max j (cap n)

namespace Box
variable (B H : Box)

def layer (n i : ℕ) (y : Row) : Row := fun j =>
  Circuit.gate (B.op n i j) (y (B.src false n i j)) (y (B.src true n i j))

def eval (n : ℕ) (x : Row) : ℕ → Row
  | 0 => x
  | i+1 => B.layer n i (eval n x i)

def run (n : ℕ) (x : Row) : Row := B.eval n x (B.depth n)

theorem src_lt {n w j : ℕ} (hw : B.cap n < w) (hj : j < w) (b i) : B.src b n i j < w :=
  lt_of_le_of_lt (B.bound ..) (max_lt hj hw)

theorem agree {n w : ℕ} (hw : B.cap n < w) {x y : Row} (h : Agree w x y) :
    Agree w (B.run n x) (B.run n y) := by
  unfold run
  generalize B.depth n = i
  induction i with
  | zero => rw [eval, eval]; exact h
  | succ i ih =>
    intro j hj
    rw [eval, eval, layer, layer, ih _ (B.src_lt hw hj false i), ih _ (B.src_lt hw hj true i)]

theorem segment (n : ℕ) (x : Row) (s t : ℕ)
    (h : ∀ i, i < t → B.layer n (s+i) = H.layer n i) :
    B.eval n x (s+t) = H.eval n (B.eval n x s) t := by
  induction t with
  | zero => rw [eval, Nat.add_zero]
  | succ t ih =>
    rw [← Nat.add_assoc, eval, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self _)]
    exact (eval.eq_2 ..).symm

def seq : Box where
  depth n := B.depth n + H.depth n
  src b n i j := if i < B.depth n then B.src b n i j else H.src b n (i-B.depth n) j
  op n i j := if i < B.depth n then B.op n i j else H.op n (i-B.depth n) j
  cap n := B.cap n + H.cap n
  qdepth := .add B.qdepth H.qdepth
  qsrc b := qlt .i B.qdepth (B.qsrc b) (qcomp (H.qsrc b) .n (.sub .i B.qdepth) .j)
  qop := qlt .i B.qdepth B.qop (qcomp H.qop .n (.sub .i B.qdepth) .j)
  qcap := .add B.qcap H.qcap
  shallow := B.shallow.add H.shallow
  bound b n i j := by
    split
    · exact (B.bound ..).trans (max_le_max le_rfl (Nat.le_add_right ..))
    · exact (H.bound ..).trans (max_le_max le_rfl (Nat.le_add_left ..))

theorem seq_run (n) (x) : (B.seq H).run n x = H.run n (B.run n x) := by
  have fstSeg := (B.seq H).segment B n x 0 (B.depth n) (by
    intro i hi
    funext y j
    simp only [layer, seq, Nat.zero_add, ite_eq_left hi])
  rw [Nat.zero_add, eval] at fstSeg
  exact ((B.seq H).segment H n x (B.depth n) (H.depth n) (by
    intro i _
    funext y j
    simp only [layer, seq, ite_eq_right (not_lt.mpr (Nat.le_add_right (B.depth n) i)),
      Nat.add_sub_cancel_left])).trans (congrArg (H.run n) fstSeg)

variable {q : ℕ → ℕ} (hq : Q1 q) (hs : Polylog ⊤ id q)

def reps (hq : Q1 q) (hs : Polylog ⊤ id q) : Box where
  depth n := B.depth n * q n
  src b n i j := B.src b n (i % B.depth n) j
  op n i j := B.op n (i % B.depth n) j
  cap := B.cap
  qdepth := .mul B.qdepth hq
  qsrc b := qcomp (B.qsrc b) .n (qmod .i B.qdepth) .j
  qop := qcomp B.qop .n (qmod .i B.qdepth) .j
  qcap := B.qcap
  shallow := B.shallow.mul hs
  bound _ _ _ _ := B.bound ..

theorem reps_run (n) (x) : (B.reps hq hs).run n x = (B.run n)^[q n] x := by
  change (B.reps hq hs).eval n x (B.depth n * q n) = _
  generalize q n = k
  induction k with
  | zero => rw [Nat.mul_zero, eval]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, segment _ B, ih]
    · rfl
    intro i hi
    funext y j
    simp only [layer, reps, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

/-- Reserve every other wire, copying through the block. -/
def frame : Box where
  depth := B.depth
  src b n i j := if j % 2 = 0 then 2 * B.src b n i (j/2) else j
  op n i j := if j % 2 = 0 then B.op n i (j/2) else 1
  cap n := 2 * B.cap n
  qdepth := B.qdepth
  qsrc b := qzero (qmod .j (.const 2))
    (.mul (.const 2) (qcomp (B.qsrc b) .n .i (.div .j (.const 2)))) .j
  qop := qzero (qmod .j (.const 2)) (qcomp B.qop .n .i (.div .j (.const 2))) (.const 1)
  qcap := .mul (.const 2) B.qcap
  shallow := B.shallow
  bound b n i j := by
    split
    · have := B.bound b n i (j/2)
      omega
    · exact le_max_left ..

theorem frame_layer (n i x y) :
    B.frame.layer n i (zip x y) = zip (B.layer n i x) y := by
  funext j
  change _ = if j % 2 = 0 then _ else _
  by_cases hj : j % 2 = 0
  · simp only [layer, frame, ite_eq_left hj, zip_even]
  · simp only [layer, frame, ite_eq_right hj, zip]
    rfl

theorem frame_run (n x) : B.frame.run n x = zip (B.run n (fst x)) (snd x) := by
  change B.frame.eval n x (B.depth n) = zip (B.eval n (fst x) (B.depth n)) _
  generalize B.depth n = i
  induction i with
  | zero => rw [eval, eval, zip_self]
  | succ i ih => rw [eval, ih, frame_layer, ← eval]

def mask {w : ℕ → ℕ} (hw : Q1 w) : Box where
  depth _ := 1
  src _ _ _ j := j
  op n _ j := if j < w n then 1 else 0
  cap _ := 0
  qdepth := .const _
  qsrc _ := .j
  qop := qlt .j hw (.const 1) (.const 0)
  qcap := .const _
  shallow := IsPoly.const 1
  bound _ _ _ _ := le_max_left ..

theorem mask_run {w} (hw : Q1 w) (n x) : (mask hw).run n x = clip (w n) x := by
  funext j
  change (mask hw).eval n x (0+1) j = _
  rw [eval, eval]
  simp only [layer, mask, clip]
  split <;> rfl

def circuit (n w : ℕ) : Circuit where
  width := w
  depth := B.depth n
  left := B.src false n
  right := B.src true n
  op := B.op n

theorem uniform {w} (hw : Q1 w) : Uniform (fun n => B.circuit n (w n)) :=
  ⟨hw, B.qdepth, B.qsrc false, B.qsrc true, B.qop, B.shallow⟩

theorem circuit_run {n w} (hw : B.cap n < w) (x) :
    (B.circuit n w).run x = clip w (B.run n x) := by
  change (B.circuit n w).eval x (B.depth n) = clip w (B.eval n x (B.depth n))
  generalize B.depth n = i
  induction i with
  | zero => funext j; rw [Circuit.eval, eval]; rfl
  | succ i ih =>
    funext j
    rw [Circuit.eval, ih, eval]
    simp only [layer, circuit, clip]
    by_cases hj : j < w
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left (B.src_lt hw hj ..),
      ite_eq_left (B.src_lt hw hj ..)]
    · rw [ite_eq_right hj, ite_eq_right hj]

end Box

/-! ### Row transformers, implementable on any polynomial number of wires -/

def Gen (F : ℕ → Row → Row) : Prop :=
  ∀ ⦃w⦄, Q1 w → ∃ B : Box, ∀ n x, Agree (w n) (B.run n x) (F n x)

namespace Gen
variable {F G H : ℕ → Row → Row}

theorem uniform (h : Gen F) {w} (hw : Q1 w) :
    ∃ C, Uniform C ∧ ∀ n x, (C n).run x = clip (w n) (F n x) := by
  obtain ⟨B, hB⟩ := h hw
  -- add one final layer to zero any high outputs
  let T := B.seq (Box.mask hw)
  let u n := T.cap n + 1 + w n
  have qu : Q1 u := .add (.add T.qcap (.const 1)) hw
  refine ⟨_, T.uniform qu, fun n x => ?_⟩
  have hu : T.cap n < u n := Nat.le_add_right ..
  rw [T.circuit_run hu]
  unfold T
  rw [Box.seq_run, Box.mask_run, clip_congr (hB n x)]
  funext j
  by_cases hj : j < u n
  · exact ite_eq_left hj
  · exact (ite_eq_right hj).trans (ite_eq_right (show ¬ j < w n from fun h =>
      hj (lt_of_lt_of_le h (Nat.le_add_left ..)))).symm

theorem of_prefix (h : ∀ {w}, Q1 w →
    ∃ G, Gen G ∧ ∀ n x, Agree (w n) (G n x) (F n x)) : Gen F := by
  intro w hw
  obtain ⟨G, hG, ha⟩ := h hw
  obtain ⟨B, hB⟩ := hG hw
  exact ⟨B, fun n x j hj => (hB n x j hj).trans (ha n x j hj)⟩

theorem congr (h : Gen F) (he : ∀ n x j, F n x j = G n x j) : Gen G :=
  (show F = G by funext n x j; exact he ..) ▸ h

theorem comp (hF : Gen F) (hG : Gen G) : Gen (fun n x => F n (G n x)) := by
  intro w hw
  obtain ⟨A, hA⟩ := hF hw
  have qu : Q1 (fun n => A.cap n + 1 + w n) := .add (.add A.qcap (.const 1)) hw
  obtain ⟨B, hB⟩ := hG qu
  refine ⟨B.seq A, fun n x j hj => ?_⟩
  rw [Box.seq_run]
  exact (A.agree (Nat.le_add_right ..) (hB n x) j
    (lt_of_lt_of_le hj (Nat.le_add_left ..))).trans (hA _ _ j hj)

theorem frame (h : Gen F) : Gen (fun n x => zip (F n (fst x)) (snd x)) := by
  intro w hw
  obtain ⟨B, hB⟩ := h hw
  refine ⟨B.frame, fun n x j hj => ?_⟩
  dsimp only
  rw [Box.frame_run, zip, zip, hB n (fst x) (j/2) (by omega)]

theorem mask {w} (hw : Q1 w) : Gen (fun n => clip (w n)) :=
  fun _ _ => ⟨Box.mask hw, fun n x j _ => congrFun (Box.mask_run hw n x) j⟩

/-- Repeat a transformation for a Quick shallow count. The iterates must have
a polynomial modulus of continuity, uniformly up to this count. -/
theorem iterate (h : Gen F) {q} (hq : Q1 q) (hs : Polylog ⊤ id q)
    (hmod : ∀ {w}, Q1 w → ∃ u, Q1 u ∧ ∀ n i, i < q n → ∀ x y, Agree (u n) x y →
      Agree (w n) ((F n)^[i] x) ((F n)^[i] y)) :
    Gen (fun n => (F n)^[q n]) := by
  intro w hw
  obtain ⟨u, qu, hu⟩ := hmod hw
  obtain ⟨B, hB⟩ := h qu
  refine ⟨B.reps hq hs, fun n x => ?_⟩
  rw [Box.reps_run]
  suffices ∀ i ≤ q n, ∀ y, Agree (w n) ((B.run n)^[i] y) ((F n)^[i] y) from this _ le_rfl x
  intro i hi
  induction i with
  | zero => exact fun _ _ _ => rfl
  | succ i ih =>
    intro y j hj
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (ih (Nat.le_of_succ_le hi) _ j hj).trans (hu n i hi _ _ (hB n y) j hj)

/-- Wire finite-width feedback into a repeated block. -/
theorem feedback (h : Gen F) {q} (hq : Q1 q) (hs : Polylog ⊤ id q) {v} (hv : Q1 v) :
    Gen (fun n => (fun x => F n (clip (v n) x))^[q n]) := by
  apply (h.comp (mask hv)).iterate hq hs
  intro w hw
  refine ⟨fun n => v n + w n, .add hv hw, ?_⟩
  rintro n (_ | i) _ x y ha j hj
  · exact ha j (lt_of_lt_of_le hj (Nat.le_add_left ..))
  · have hc : Agree (v n) x y := fun k hk =>
      ha k (lt_of_lt_of_le hk (Nat.le_add_right ..))
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, clip_congr hc]

end Gen

/-! ### Single-layer gates, routing and Boolean logic -/

/-- Domain of gate slots for uniform polynomial bounds. -/
abbrev Slot (w : ℕ → ℕ) := (n : ℕ) × Fin (w n)

theorem Q2.slot {r} (hr : Q2 r) {w} (hw : Q1 w) :
    IsPoly ⊤ Sigma.fst (fun a : Slot w => r a.1 a.2) := by
  have hw' := hw.poly.pull (show Tendsto (fun a : Slot w => a.1) ⊤ ⊤ from tendsto_top)
  exact hr.poly IsPoly.self (IsPoly.const 0)
    (hw'.mono (Eventually.of_forall fun a => a.2.isLt.le))

namespace Gen

variable {F G H : ℕ → Row → Row}

theorem layer {l r op} (hl : Q2 l) (hr : Q2 r) (hop : Q2 op) :
    Gen (fun n x j => Circuit.gate (op n j) (x (l n j)) (x (r n j))) := by
  intro w hw
  -- restrict addressing to the requested prefix
  obtain ⟨v, qv, hv⟩ := qbound ((hl.slot hw).max (hr.slot hw))
  rw [eventually_top] at hv
  let src (b : Bool) := if b then r else l
  have hsrc (b) : Q2 (src b) := by cases b; exact hl; exact hr
  let B : Box := {
    depth _ := 1
    src b n _ j := if j < w n then src b n j else 0
    op n _ j := op n j
    cap := v
    qdepth := .const _
    qsrc := fun b => qlt .j hw (hsrc b) (.const 0)
    qop := hop
    qcap := qv
    shallow := IsPoly.const 1
    bound := by
      intro b n i j
      split
      · have h : max (l n j) (r n j) ≤ max j (v n) :=
          (hv ⟨n, j, ‹_›⟩).le.trans (le_max_right ..)
        cases b
        · exact (le_max_left ..).trans h
        · exact (le_max_right ..).trans h
      · exact Nat.zero_le _
  }
  refine ⟨B, fun n x j hj => ?_⟩
  change B.eval n x (0+1) j = _
  rw [Box.eval, Box.eval]
  simp only [B, Box.layer, ite_eq_left hj]
  rfl

theorem read {r} (hr : Q2 r) : Gen (fun n x j => x (r n j)) :=
  layer hr hr (op := fun _ _ => 1) (.const 1)

theorem reindex (h : Gen F) {r} (hr : Q2 r) : Gen (fun n x j => F n x (r n j)) :=
  (read hr).comp h

theorem identity : Gen (fun _ x => x) := read .j

theorem duplicate : Gen (fun _ x => zip x x) := by
  have q : Q2 (fun _ j => j / 2) := .div .j (.const 2)
  exact (read q).congr fun _ _ _ => (ite_self ..).symm

theorem swap : Gen (fun _ x => zip (snd x) (fst x)) := by
  have q : Q2 (fun _ j => 2 * (j/2)) := .mul (.const 2) (.div .j (.const 2))
  have q' : Q2 (fun _ j => if j%2 = 0 then 2 * (j/2) + 1 else 2 * (j/2)) :=
    qzero (qmod .j (.const 2)) (.add q (.const 1)) q
  apply (read q').congr
  intro n x j
  unfold zip
  split <;> rfl

theorem pair (hF : Gen F) (hG : Gen G) : Gen (fun n x => zip (F n x) (G n x)) := by
  apply (hF.frame.comp (swap.comp (hG.frame.comp duplicate))).congr
  have h1 x y : fst (zip x y) = x := funext (zip_even x y)
  have h2 x y : snd (zip x y) = y := funext (zip_odd x y)
  intro n x j
  simp only [h1, h2]

theorem gate (hF : Gen F) (hG : Gen G) {op} (hop : Q2 op) :
    Gen (fun n x j => Circuit.gate (op n j) (F n x j) (G n x j)) := by
  have l : Q2 (fun _ j => 2*j) := .mul (.const 2) .j
  have r : Q2 (fun _ j => 2*j+1) := .add l (.const 1)
  exact ((layer l r hop).comp (hF.pair hG)).congr fun _ _ _ => by rw [zip_even, zip_odd]

theorem off : Gen (fun _ _ _ => false) :=
  identity.gate identity (op := fun _ _ => 0) (.const 0)

theorem nand (hF : Gen F) (hG : Gen G) : Gen (fun n x j => !(F n x j && G n x j)) :=
  hF.gate hG (op := fun _ _ => 2) (.const 2)

theorem not (h : Gen F) : Gen (fun n x j => !F n x j) :=
  (h.nand h).congr fun _ _ _ => by rw [Bool.and_self]

theorem and (hF : Gen F) (hG : Gen G) : Gen (fun n x j => F n x j && G n x j) :=
  (hF.nand hG).not.congr fun _ _ _ => Bool.not_not _

theorem or (hF : Gen F) (hG : Gen G) : Gen (fun n x j => F n x j || G n x j) :=
  (hF.not.nand hG.not).congr fun _ _ _ => by rw [Bool.not_and, Bool.not_not, Bool.not_not]

theorem mux (h : Gen H) (hF : Gen F) (hG : Gen G) :
    Gen (fun n x j => if H n x j then F n x j else G n x j) :=
  ((h.and hF).or (h.not.and hG)).congr fun n x j => by cases H n x j <;> simp

theorem quick {b : ℕ → ℕ → Bool} (hb : Q2 (fun n j => (b n j).toNat)) :
    Gen (fun n _ j => b n j) :=
  (off.not.gate off hb).congr fun n _ j => by cases b n j <;> rfl

theorem bit {s r} (hs : Q2 s) (hr : Q2 r) :
    Gen (fun n _ j => (s n j).testBit (r n j)) :=
  quick (qbit hs hr)

theorem ifLt {s r} (hs : Q2 s) (hr : Q2 r) (hF : Gen F) (hG : Gen G) :
    Gen (fun n x j => if s n j < r n j then F n x j else G n x j) := by
  have h : Gen (fun n _ j => decide (s n j < r n j)) :=
    quick (qcongr (qlt hs hr (.const 1) (.const 0)) fun n _ j => by
      by_cases e : s n j < r n j <;> simp [e])
  exact (h.mux hF hG).congr fun _ _ _ => by simp only [decide_eq_true_eq]

theorem ifZero {s} (hs : Q2 s) (hF : Gen F) (hG : Gen G) :
    Gen (fun n x j => if s n j = 0 then F n x j else G n x j) := by
  simp only [← Nat.lt_one_iff]
  exact ifLt hs (.const 1) hF hG

end Gen

/-!
## Batch operations in generated circuits

* OR tree, bounded existential, and multiplexing
* Batched execution of an arbitrary given uniform family. Each lane may use
  its own size and input. Implemented by *relaxation*: use a table for the
  layers and iterate a local update propagating the correct values down.
-/

/-- Two-index batch. -/
def Gen₂ (y : ℕ → Row → ℕ → ℕ → Bool) :=
  ∀ ⦃l r⦄, Q2 l → Q2 r → Gen (fun n x j => y n x (l n j) (r n j))

theorem Q2.comp {l r} (hl : Q2 l) (hr : Q2 r) :
    Q2 (fun n j => l n (r n j)) :=
  qcomp hl .n .i hr

theorem offset_lt {s j k w : ℕ} (hj : j < w) (hk : k < s) : s*j+k < s*w :=
  lt_of_lt_of_le (Nat.add_lt_add_left hk _) (by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj)

theorem offset_div {s j k : ℕ} (hk : k < s) : (s*j+k)/s = j := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]

theorem offset_mod {s j k : ℕ} (hk : k < s) : (s*j+k)%s = k := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

/-! ### Quantifier -/

def either (x : Row) : Row := fun j => x (2*j) || x (2*j+1)

theorem either_iterate (i x j) :
    either^[i] x j = true ↔ ∃ k < 2^i, x (2^i*j+k) = true := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', either, Bool.or_eq_true, ih, ih, pow_succ,
      mul_add, mul_one, ← mul_assoc]
    generalize 2^i = s
    constructor
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · exact ⟨k, by omega, e⟩
      · exact ⟨s+k, by omega, (add_assoc _ s k) ▸ e⟩
    · rintro ⟨k, hk, e⟩
      by_cases h : k < s
      · exact .inl ⟨k, h, e⟩
      refine .inr ⟨k-s, by omega, ?_⟩
      rw [add_assoc, Nat.add_sub_of_le (le_of_not_gt h)]
      exact e

theorem either_agree {x y : Row} {i w : ℕ} (h : Agree (2^i*w) x y) :
    Agree w (either^[i] x) (either^[i] y) := by
  intro j hj
  rw [Bool.eq_iff_iff, either_iterate, either_iterate]
  exact exists_congr fun k => and_congr_right fun hk => by rw [h _ (offset_lt hj hk)]

theorem tree {s} (hs : Q1 s) : Gen (fun n => either^[(s n).size]) := by
  have hg : Gen (fun _ => either) :=
    .or (.read (.mul (.const 2) .j)) (.read (.add (.mul (.const 2) .j) (.const 1)))
  apply hg.iterate hs.size hs.poly.size_polylog
  intro w hw
  refine ⟨fun n => 2^(s n).size * w n, .mul (qtwoPow hs) hw, ?_⟩
  intro n i hi x y h
  exact either_agree (fun j hj => h j (lt_of_lt_of_le hj
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi.le))))

def anyOf (s : ℕ) (f : ℕ → Bool) : Bool := decide (∃ k < s, f k = true)

theorem Gen.any {s} (hs : Q1 s) {y} (hy : Gen₂ y) :
    Gen (fun n x j => anyOf (s n) (y n x j)) := by
  let b n := 2^(s n).size
  have qb : Q1 b := qtwoPow hs
  have qd : Q2 (fun n j => j / b n) := .div .j qb
  have qr : Q2 (fun n j => j % b n) := qmod .j qb
  have qs : Q2 (fun n _ => s n) := hs
  -- pack a block of b(n) leaves for each j
  apply ((tree hs).comp (Gen.ifLt qr qs (hy qd qr) off)).congr
  intro n x j
  rw [Bool.eq_iff_iff, either_iterate, anyOf, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, e⟩
    rw [offset_div hk, offset_mod hk] at e
    split at e
    · exact ⟨k, ‹_›, e⟩
    · contradiction
  · rintro ⟨k, hk, e⟩
    have hb := hk.trans (Nat.lt_size_self _)
    refine ⟨k, hb, ?_⟩
    rw [offset_div hb, offset_mod hb, ite_eq_left hk]
    exact e

def matchesLow (w : ℕ) (x y : Row) : Bool :=
  !(anyOf w fun i => x i != y i)

theorem matchesLow_bits {w a b : ℕ} (ha : a.size ≤ w) (hb : b.size ≤ w) :
    matchesLow w a.testBit b.testBit = true ↔ a = b := by
  simp only [matchesLow, anyOf, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne,
    not_exists, not_and, not_not]
  refine ⟨fun h => Nat.eq_of_testBit_eq (fun i => ?_), fun e => by subst b; exact fun _ _ => rfl⟩
  by_cases hi : i < w
  · exact h _ hi
  · rw [testBit_of_size_le (ha.trans (le_of_not_gt hi)),
      testBit_of_size_le (hb.trans (le_of_not_gt hi))]

theorem Gen.bne {F G} (hF : Gen F) (hG : Gen G) : Gen (fun n x j => F n x j != G n x j) :=
  (hF.mux hG.not hG).congr fun n x j => by cases F n x j <;> cases G n x j <;> rfl

theorem Gen.matchesLow {w} (hw : Q1 w) {y z} (hy : Gen₂ y) (hz : Gen₂ z) :
    Gen (fun n x j => Backend.matchesLow (w n) (y n x j) (z n x j)) := by
  unfold Backend.matchesLow
  apply Gen.not
  apply any hw
  intro l r hl hr
  exact (hy hl hr).bne (hz hl hr)

/-- Lookup in a generated table. Require the index below `w` and rely on low
`w` bits of its encoding. -/
def lookup (w : ℕ) (idx : Row) (table : ℕ → Bool) : Bool :=
  anyOf w (fun k => matchesLow w idx k.testBit && table k)

theorem lookup_bits {w i : ℕ} (hi : i.size ≤ w) (table) :
    lookup w i.testBit table = if i < w then table i else false := by
  rw [Bool.eq_iff_iff, lookup, anyOf, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [Bool.and_eq_true, matchesLow_bits hi ((size_le_self k).trans hk.le)] at h
    rw [h.1, ite_eq_left hk, h.2]
  · split
    · exact fun h => ⟨i, ‹_›, Bool.and_eq_true_iff.mpr ⟨(matchesLow_bits hi hi).mpr rfl, h⟩⟩
    · intro h; contradiction

theorem lookup_lt {w i : ℕ} (hi : i < w) (table) :
    lookup w i.testBit table = table i := by
  rw [lookup_bits ((size_le_self i).trans hi.le), ite_eq_left hi]

theorem Gen.lookup {w} (hw : Q1 w) {F} (h : Gen F) {y} (hy : Gen₂ y) :
    Gen (fun n x j => Backend.lookup (w n) (F n x) (y n x j)) := by
  unfold Backend.lookup
  apply any hw
  intro l r hl hr
  apply Gen.and _ (hy hl hr)
  apply Gen.matchesLow hw
  · intro s t _ ht
    exact h.reindex ht
  · intro s t hs ht
    exact Gen.bit (hr.comp hs) ht

/-! ### Batched circuits -/

structure Grid where
  p : ℕ  -- number of lanes
  d : ℕ  -- depth bound
  w : ℕ  -- width bound
  c : ℕ → Circuit

namespace Grid

variable (g : Grid)

def vol := g.w * ((g.d+1) * g.p)

def ix (l i j : ℕ) := g.w * ((g.d+1) * l + i) + j

def spread (f : ℕ → ℕ → ℕ → Bool) : Row :=
  fun t => f (t/g.w / (g.d+1)) (t/g.w % (g.d+1)) (t%g.w)

def get (x : Row) (l i j : ℕ) : Bool :=
  if j < (g.c l).width then x (g.ix l i j) else false

def seed (y : ℕ → Row) := g.spread (fun l _ j => y l j)

def step (x : Row) := g.spread (fun l i j =>
  if i = 0 then g.get x l i j else
    Circuit.gate ((g.c l).op (i-1) j)
      (g.get x l (i-1) ((g.c l).left (i-1) j))
      (g.get x l (i-1) ((g.c l).right (i-1) j)))

def state (y : ℕ → Row) (t : ℕ) :=
  (fun x => g.step (clip g.vol x))^[t] (g.seed y)

variable {l i j : ℕ}

theorem spread_val (hi : i ≤ g.d) (hj : j < g.w) (f) :
    g.spread f (g.ix l i j) = f l i j := by
  rw [spread, ix, offset_mod hj, offset_div hj, offset_div (Nat.lt_succ_of_le hi),
    offset_mod (Nat.lt_succ_of_le hi)]

theorem get_clip (hl : l < g.p) (hw : (g.c l).width ≤ g.w) (hi : i ≤ g.d) (x) :
    g.get (clip g.vol x) l i j = g.get x l i j := by
  unfold get
  split
  · rename_i h
    exact ite_eq_left (offset_lt (offset_lt hl (Nat.lt_succ_of_le hi)) (lt_of_lt_of_le h hw))
  · rfl

theorem get_correct (hl : l < g.p) (hw : (g.c l).width ≤ g.w) (y) (t) (ht : t ≤ g.d)
    (hi : i ≤ t) : g.get (g.state y t) l i j = (g.c l).eval (y l) i j := by
  induction t generalizing i j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [get, Circuit.eval]
    split
    · exact g.spread_val ht (lt_of_lt_of_le ‹_› hw) (fun l _ j => y l j)
    · rfl
  | succ t ih =>
    rw [get]
    split
    · rename_i hj
      have recStep : g.state y (t+1) = g.step (clip g.vol (g.state y t)) :=
        Function.iterate_succ_apply' ..
      have recGet (k) (hk : k ≤ t) (a) :
          g.get (clip g.vol (g.state y t)) l k a = (g.c l).eval (y l) k a :=
        (g.get_clip hl hw (hk.trans (Nat.le_of_succ_le ht)) _).trans (ih (Nat.le_of_succ_le ht) hk)
      rw [recStep, step, g.spread_val (hi.trans ht) (lt_of_lt_of_le hj hw)]
      cases i with
      | zero => exact recGet _ (Nat.zero_le _) _
      | succ i =>
        have hit : i ≤ t := Nat.le_of_succ_le_succ hi
        rw [Circuit.eval, ite_eq_left hj, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
          recGet i hit, recGet i hit]
    · exact ((g.c l).eval_high (le_of_not_gt ‹_›) _ _).symm

end Grid

/-- Circuit families can be applied at varying sizes in a batch. -/
theorem Gen.circuit {C : ℕ → Circuit} (hc : Uniform C)
    {s a} (hs : Q2 s) (ha : Q2 a) {y} (hy : Gen₂ y) :
    Gen (fun n x j => (C (s n j)).run (y n x j) (a n j)) := by
  apply of_prefix
  intro p qp
  -- uniform grid across lanes in the requested prefix
  let sizeAt (i : Slot p) := s i.1 i.2
  have ht : Tendsto sizeAt ⊤ ⊤ := tendsto_top
  have bs := hs.slot qp
  obtain ⟨w, qw, hw⟩ := qbound (bs.trans (hc.poly.pull ht))
  obtain ⟨k, hd⟩ := bs.polylog_trans (hc.shallow.pull ht)
  rw [eventually_top] at hw hd
  let d n := (Nat.size n + 2)^k
  have qd : Q1 d := qpow (.add (.size .n) (.const 2)) _
  have qd' := Quick.add qd (.const 1)
  let g (n) : Grid := ⟨p n, d n, w n, fun l => C (s n l)⟩
  have vol : Q1 (fun n => (g n).vol) := .mul qw (.mul qd' qp)
  -- reads including circuit-width guard
  have read : ∀ {l i t}, Q2 l → Q2 i → Q2 t →
      Gen (fun n x j => (g n).get x (l n j) (i n j) (t n j)) := by
    intro l i t hl hi ht
    have width : Q2 (fun n j => ((g n).c (l n j)).width) :=
      qcomp hc.width (hs.comp hl) .i .j
    unfold Grid.get
    apply Gen.ifLt ht width _ off
    apply Gen.read
    exact .add (.mul qw (.add (.mul qd' hl) hi)) ht
  have lane : Q2 (fun n j => j/w n / (d n+1)) := .div (.div .j qw) qd'
  have lev : Q2 (fun n j => j/w n % (d n+1)) := qmod (.div .j qw) qd'
  have cell : Q2 (fun n j => j % w n) := qmod .j qw
  have seed : Gen (fun n x => (g n).seed (y n x)) := hy lane cell
  have step : Gen (fun n => (g n).step) := by
    have prev : Q2 (fun n j => j/w n % (d n+1) - 1) := .sub lev (.const 1)
    have sz := hs.comp lane
    unfold Grid.step Grid.spread
    apply ifZero lev (read lane lev cell)
    apply Gen.gate
    · apply read lane prev
      exact qcomp hc.left sz prev cell
    · apply read lane prev
      exact qcomp hc.right sz prev cell
    · exact qcomp hc.op sz prev cell
  have state : Gen (fun n x => (g n).state (y n x) (d n)) :=
    (step.feedback qd (IsPoly.base _) vol).comp seed
  have depth : Q2 (fun n j => (C (s n j)).depth) :=
    qcomp hc.depth hs .i .j
  refine ⟨_, (read .j depth ha).comp state, fun n x j hj => ?_⟩
  exact (g n).get_correct hj (hw ⟨n, j, hj⟩).le _ _ le_rfl (hd ⟨n, j, hj⟩)

/-!
## Circuit computations

Once we have conversion to/from `Gen`, we can construct computations using
the operations above, paying attention to eventual correctness.
-/

namespace Shallow

universe u
variable {α : Type u} {β γ δ : Type*} {C : Ctx α} {D : Ctx δ}
variable [Encode β] {x : α → β}

theorem toGen (hx : Runs .nc C x) : ∃ F, Gen F ∧
    ∀ᶠ a in C.l, F (C.n a) (C.inp a).testBit = (code (x a)).testBit := by
  rw [Runs, Computes] at hx
  obtain ⟨f, hf, h⟩ := hx
  have hy : Gen₂ (fun _ x _ j => x j) := fun _ _ _ q => Gen.read q
  exact ⟨fun n => (f n).run, Gen.circuit hf .n .j hy, h⟩

theorem ofGen (bx : C.Small x) {F} (hF : Gen F)
    (h : ∀ᶠ a in C.l, F (C.n a) (C.inp a).testBit = (code (x a)).testBit) :
    Runs .nc C x := by
  obtain ⟨k, hk⟩ := bx
  obtain ⟨f, hf, he⟩ := hF.uniform (qbase k)
  rw [Runs, Computes]
  refine ⟨f, hf, (h.and hk).mono fun a ha => ?_⟩
  rw [he, ha.1, clip_bits ha.2]

theorem const (z : β) : Runs .nc C (fun _ => z) :=
  ofGen (IsPoly.const _) (F := fun _ _ => (code z).testBit)
    (.bit (.const _) .j) (Eventually.of_forall fun _ => rfl)

theorem size : Runs .nc C C.n :=
  ofGen IsPoly.self.size (F := fun n _ => n.testBit)
    (.bit .n .j) (Eventually.of_forall fun _ => rfl)

theorem inp : Runs .nc C C.inp :=
  ofGen C.small Gen.identity (Eventually.of_forall fun _ => rfl)

theorem pair [Encode γ] {y : α → γ} (hx : Runs .nc C x) (hy : Runs .nc C y) :
    Runs .nc C (fun a => (x a, y a)) := by
  obtain ⟨_, hF, eF⟩ := toGen hx
  obtain ⟨_, hG, eG⟩ := toGen hy
  refine ofGen (hx.small.weave hy.small) (hF.pair hG) ?_
  exact (eF.and eG).mono fun _ e => by rw [e.1, e.2, zip_bits, code_pair]

theorem unpair [Encode γ] {z : α → β × γ} (h : Runs .nc C z) :
    Runs .nc C (fun a => (z a).1) ∧ Runs .nc C (fun a => (z a).2) := by
  obtain ⟨_, hF, eF⟩ := toGen h
  have q : Q2 (fun _ j => 2*j) := .mul (.const 2) .j
  constructor
  · refine ofGen (h.small.mono (Eventually.of_forall fun _ =>
      (le_max_left ..).trans (both_size_le_weave ..))) (hF.reindex q)
      (eF.mono fun _ e => funext fun j => by rw [e]; exact testBit_weave_left ..)
  · have q' : Q2 (fun _ j => 2*j+1) := .add q (.const 1)
    refine ofGen (h.small.mono (Eventually.of_forall fun _ =>
      (le_max_right ..).trans (both_size_le_weave ..))) (hF.reindex q')
      (eF.mono fun _ e => funext fun j => by rw [e]; exact testBit_weave_right ..)

theorem boolBit (b : Bool) (j) : (code b).testBit j = if j = 0 then b else false := by
  cases b <;> simp [code_bool]
  rw [← pow_zero (2:ℕ), Nat.testBit_two_pow]; simp only [eq_comm]

theorem propBit (p : Prop) : (code p).testBit 0 = true ↔ p := by
  classical
  rw [code_prop, boolBit, ite_eq_left rfl, decide_eq_true_eq]

-- Also useful for machine branches.
theorem branch_bound {f : α → ℕ} {p : α → Prop}
    (ht : (C.on {a | p a}).Poly f) (hf : (C.on {a | ¬ p a}).Poly f) :
    C.Poly f := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ := hf
  apply ((IsPoly.base i).max (IsPoly.base j)).mono
  filter_upwards [C.eventually_on.mp hi, C.eventually_on.mp hj] with a hi' hj'
  by_cases ha : p a
  · exact (hi' ha).trans (le_max_left ..)
  · exact (hj' ha).trans (le_max_right ..)

theorem cases {p : α → Prop} (hp : Runs .nc C p)
    (ht : Runs .nc (C.on {a | p a}) x)
    (hf : Runs .nc (C.on {a | ¬ p a}) x) :
    Runs .nc C x := by
  obtain ⟨_, hF, eF⟩ := toGen hp
  obtain ⟨_, hG, eG⟩ := toGen ht
  obtain ⟨_, hH, eH⟩ := toGen hf
  have q : Q2 (fun _ _ => 0) := .const _
  apply ofGen (branch_bound ht.small hf.small) ((hF.reindex q).mux hG hH)
  filter_upwards [eF, C.eventually_on.mp eG, C.eventually_on.mp eH] with a e g h
  funext j
  rw [e]
  split
  · exact congrFun (g ((propBit _).mp ‹_›)) j
  · rename_i hn
    exact congrFun (h (mt (propBit _).mpr hn)) j

theorem ofBool {b : α → Bool} {F} (hF : Gen F)
    (h : ∀ᶠ a in C.l, ∀ j, F (C.n a) (C.inp a).testBit j = b a) :
    Runs .nc C b := by
  have hb (z : Bool) : (code z).size ≤ 1 := by cases z <;> decide
  have q : Q2 (fun _ j => j) := .j
  apply ofGen ((IsPoly.const 1).mono (Eventually.of_forall fun _ => hb _))
    (Gen.ifZero q hF Gen.off)
  exact h.mono fun _ e => funext fun j => by rw [e, boolBit]

theorem eq {y : α → β} (hx : Runs .nc C x) (hy : Runs .nc C y) :
    Runs .nc C (fun a => x a = y a) := by
  classical
  obtain ⟨F, hF, eF⟩ := toGen hx
  obtain ⟨G, hG, eG⟩ := toGen hy
  obtain ⟨w, qw, bw⟩ := qbound (hx.small.max hy.small)
  have h : Gen (fun n z _ => matchesLow (w n) (F n z) (G n z)) :=
    Gen.matchesLow qw (fun _ _ _ q => hF.reindex q) (fun _ _ _ q => hG.reindex q)
  apply Runs.of_encode
  simp only [code_prop]
  apply Runs.encode
  apply ofBool h
  filter_upwards [eF, eG, bw] with a e g b j
  rw [e, g, Bool.eq_iff_iff, matchesLow_bits ((le_max_left ..).trans b.le)
    ((le_max_right ..).trans b.le), decide_eq_true_eq]
  exact Encode.inj.eq_iff

theorem testBit {v i : α → ℕ} (hv : Runs .nc C v) (hi : Runs .nc C i) :
    Runs .nc C (fun a => (v a).testBit (i a)) := by
  obtain ⟨F, hF, eF⟩ := toGen hv
  obtain ⟨G, hG, eG⟩ := toGen hi
  obtain ⟨w, qw, bw⟩ := qbound (hv.small.max hi.small)
  have h : Gen (fun n z _ => lookup (w n) (G n z) (F n z)) :=
    Gen.lookup qw hG (fun _ _ _ q => hF.reindex q)
  apply ofBool h
  filter_upwards [eF, eG, bw] with a e g b j
  rw [e, g, lookup_bits ((le_max_right ..).trans b.le), code_nat, code_nat]
  split
  · rfl
  · exact (testBit_of_size_le ((le_max_left ..).trans
      (b.le.trans (le_of_not_gt ‹_›)))).symm

theorem feed (h : Runs .nc C x) {p : δ → α}
    (hp : Tendsto p D.l C.l) (hb : D.Poly (fun a => C.n (p a)))
    (hn : Runs .nc D (fun a => C.n (p a))) (hi : Runs .nc D (fun a => C.inp (p a))) :
    Runs .nc D (fun a => x (p a)) := by
  have bx := hb.trans (h.small.pull hp)
  rw [Runs, Computes] at h
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨F, hF, eF⟩ := toGen hn
  obtain ⟨G, hG, eG⟩ := toGen hi
  obtain ⟨w, qw, bw⟩ := qbound hb
  -- guess the circuit size
  have hg : Gen₂ (fun n z j k => (f k).run (G n z) j) := by
    intro l r ql qr
    exact Gen.circuit hf qr ql (fun _ _ _ q => hG.reindex q)
  apply ofGen bx (Gen.lookup qw hF hg)
  filter_upwards [hp.eventually ef, eF, eG, bw] with a e e₁ e₂ b
  funext j
  rw [e₁, e₂, code_nat, code_nat, lookup_lt b, e]

theorem quick {q : ℕ → ℕ → ℕ → ℕ} (h : Quick q) {f g k : α → ℕ}
    (hf : Runs .nc C f) (hg : Runs .nc C g) (hk : Runs .nc C k)
    (bf : C.Poly f) (bg : C.Poly g) (bk : C.Poly k) :
    Runs .nc C (fun a => q (f a) (g a) (k a)) := by
  obtain ⟨F, hF, eF⟩ := toGen hf
  obtain ⟨G, hG, eG⟩ := toGen hg
  obtain ⟨H, hH, eH⟩ := toGen hk
  obtain ⟨w, qw, bw⟩ := qbound (bf.max (bg.max bk))
  have tab : Gen (fun n z j =>
      lookup (w n) (F n z) fun a =>
      lookup (w n) (G n z) fun b =>
      lookup (w n) (H n z) fun c => (q a b c).testBit j) := by
    apply Gen.lookup qw hF
    intro l a ql qa
    apply Gen.lookup qw hG
    intro s b qs qb
    apply Gen.lookup qw hH
    intro t c qt qc
    exact Gen.bit (s := fun n j => q (a n (s n (t n j))) (b n (t n j)) (c n j))
      (qcomp h (qa.comp (qs.comp qt)) (qb.comp qt) qc)
      (ql.comp (qs.comp qt))
  refine ofGen (h.poly bf bg bk).size tab ?_
  filter_upwards [eF, eG, eH, bw] with a e₁ e₂ e₃ b
  simp only [max_lt_iff] at b
  funext j
  simp only [e₁, e₂, e₃, code_nat, lookup_lt b.1, lookup_lt b.2.1, lookup_lt b.2.2]

theorem tabulate {k : ℕ} (hb : ∀ᶠ a in C.l, (code (x a)).size ≤ (C.n a+2)^k)
    (h : Runs .nc (C.over _ (IsPoly.base k).size)
      (fun a => (code (x a.1)).testBit a.2)) :
    Runs .nc C x := by
  rw [Runs, Computes] at h
  obtain ⟨f, hf, ef⟩ := h
  -- each lane sees its own index as extra operand
  have hy : Gen₂ (fun _ z j => zip z j.testBit) := by
    intro l r ql qr
    have q : Q2 (fun n j => r n j / 2) := .div qr (.const 2)
    have q' : Q2 (fun n j => r n j % 2) := qmod qr (.const 2)
    exact Gen.ifZero q' (Gen.read q) (Gen.bit ql q)
  have hg : Gen (fun n z j => (f n).run (zip z j.testBit) 0) :=
    Gen.circuit hf .n (.const 0) hy
  apply ofGen ⟨k, hb⟩ ((Gen.mask (qbase k)).comp hg)
  filter_upwards [hb, C.eventually_over.mp ef] with a ba e
  rw [← clip_bits ba]
  apply clip_congr
  intro j hj
  dsimp only
  rw [zip_bits]
  exact (congrFun (e j hj) 0).trans (boolBit _ 0)

/-- Iteration with a Quick count depending only on size.
Assume a uniformly bounded state and a uniform NC update given the current state. -/
theorem feedback (s : α → ℕ → β)
    (bs : (C.pull Prod.fst).Small (fun p => s p.1 p.2))
    (h0 : Runs .nc C (fun a => s a 0))
    (h : Runs .nc ((C.pull Prod.fst).more _ bs) (fun p => s p.1 (p.2+1)))
    {q} (hq : Q1 q) (bq : Polylog ⊤ id q) :
    Runs .nc C (fun a => s a (q (C.n a))) := by
  -- include original input in the feedback
  let E := (C.pull Prod.fst).more _ bs
  let wire a i := (C.inp a, s a i)
  have hw : Runs .nc E (fun p => wire p.1 p.2) := inp (C := E)
  obtain ⟨G, hG, eG⟩ := toGen (pair (unpair hw).1 h)
  obtain ⟨F, hF, eF⟩ := toGen (pair inp h0)
  obtain ⟨k, bk⟩ := hw.small
  have bk' : ∀ᶠ a in C.l, ∀ i, (code (wire a i)).size ≤ (C.n a + 2)^k :=
    (eventually_comap.mp bk).mono fun a ha i => ha (a, i) rfl
  suffices hfinal : Runs .nc C (fun a => wire a (q (C.n a))) from (unpair hfinal).2
  apply ofGen ⟨k, bk'.mono fun _ ha => ha _⟩ ((hG.feedback hq bq (qbase k)).comp hF)
  filter_upwards [bk', eventually_comap.mp eG, eF] with a ba step ini
  generalize q (C.n a) = i
  induction i with
  | zero => exact ini
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, clip_bits (ba i)]
    exact step (a, i) rfl

theorem iter (x : α → ℕ → β) {len : α → ℕ}
    (hl : Runs .nc C len) (bl : Polylog C.l C.n len)
    (bx : ∃ k : ℕ, ∀ᶠ a in C.l, ∀ i ≤ len a, (code (x a i)).size ≤ (C.n a + 2)^k)
    (hs : Runs .nc C (fun a => x a 0))
    (hstep : ∀ {γ : Type u} {D : Ctx γ} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ a in D.l, i a < len (p a)) →
      Runs .nc D (fun a => x (p a) (i a)) →
      Runs .nc D (fun a => x (p a) (i a+1))) :
    Runs .nc C (fun a => x a (len a)) := by
  -- clamp at the requested length
  let idx (p : α × ℕ) := min p.2 (len p.1)
  let s a i := (idx (a, i), x a (idx (a, i)))
  let B : Ctx (α × ℕ) := C.pull Prod.fst
  have t : Tendsto Prod.fst B.l C.l := tendsto_comap
  have bi : B.Poly idx :=
    (bl.poly.pull t).mono (Eventually.of_forall fun _ => min_le_right ..)
  have by' : B.Small (fun p => x p.1 (idx p)) := by
    obtain ⟨k, bk⟩ := bx
    exact ⟨k, (t.eventually bk).mono fun _ ha => ha _ (min_le_right ..)⟩
  have bs : B.Small (fun p => s p.1 p.2) := bi.size.weave by'
  have h0 : Runs .nc C (fun a => s a 0) := by
    simp only [s, idx, Nat.zero_min]
    exact pair (const 0) hs
  let E := B.more _ bs
  suffices h : Runs .nc E (fun p => s p.1 (p.2+1)) by
    obtain ⟨k, bk⟩ := bl
    have q : Q1 (fun n => (n.size+2)^k) := qpow (.add (.size .n) (.const 2)) k
    apply (unpair (feedback s bs h0 h q (IsPoly.base k))).2.congr
    exact bk.mono fun a ha => congrArg (x a) (min_eq_right ha)
  have hw : Runs .nc E (fun p => (C.inp p.1, s p.1 p.2)) := inp (C := E)
  obtain ⟨hin, hcur⟩ := unpair hw
  have hi : Runs .nc E idx := (unpair hcur).1
  have hlen : Runs .nc E (fun p => len p.1) :=
    feed hl t IsPoly.self size hin
  apply cases (eq hi hlen)
  · apply (hcur.on _).congr
    refine E.mem_on.mono fun p hp => ?_
    change min p.2 (len p.1) = len p.1 at hp
    dsimp only [s, idx]
    rw [hp, show min (p.2+1) (len p.1) = len p.1 by omega]
  let S := {p | idx p ≠ len p.1}
  have e : Ext C (E.on S) Prod.fst :=
    ⟨fun _ => rfl, t.mono_left inf_le_left, hin.on S⟩
  have hinc : Runs .nc E (fun p => idx p + 1) :=
    quick (.add .n (.const 1)) hi hi hi bi bi bi
  have hnext := hstep e (hi.on S)
    (E.mem_on.mono fun _ hp => lt_of_le_of_ne (min_le_right ..) hp)
    ((unpair hcur).2.on S)
  apply (pair (hinc.on S) hnext).congr
  refine E.mem_on.mono fun p hp => ?_
  change min p.2 (len p.1) ≠ len p.1 at hp
  dsimp only [s, idx]
  rw [show min (p.2+1) (len p.1) = min p.2 (len p.1) + 1 by omega]

end Shallow
end OAI.MathematicalPhysics.NewtonianGravity.NC.Backend
