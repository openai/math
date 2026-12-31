module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize.Testing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Decoding ribbon forms

ADS jbelt leveraged inverse and discrepancy, realified at low rows.
Suppose we have

* columns testing linearly against free ribbons (in one of the
  testing spaces);
* upper bound when testing with a suitably normalized ribbon;
* for each such test, a family of lower bounds (one witness in each
  of a large number of bins);
* tone block structure and joint liftability.

We can pay for any given linear target on tests by using coefficients
cheap on the replication scale. And, for a moderate target and
moderately many columns, we can approximate it using only signs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft Det Function
open ZoomCalc.TabOp
open scoped ZoomCalc.Tablet FastAdd Classical

variable [Zoom] [Request] [Design] [Forecast]
variable {D R B S : Type} [Reps D R] [Reps B S]

abbrev Form := Beat → Ribbon → K

structure Forms (s : Stage) (g : Game) (c : B → Form) : Prop where
  add (b) {i v w} : Valid s g i v → Valid s g i w → c b i (v+w) = c b i v + c b i w
  smul (b) {i v} : Valid s g i v → ∀ t : K, c b i (t • v) = t * c b i v
  lifts {D R : Type} [Reps D R] {U : Set D} {b : D → B} {i : D → Beat} {v : D → Ribbon} :
    LiftsOn b U → LiftsOn i U → Rows v U → (∀ d ∈ U, Valid s g (i d) (v d)) →
    LiftsOn (fun d => c (b d) (i d) (v d)) U

abbrev Target (s : Stage) (g : Game) (y : Form) :=
  Forms s g (fun _ : Unit => y)

variable {s : Stage} {G : Rest} {g : Game} {c : B → Form} {y : Form}
variable {i : Beat} {v : Ribbon} {u : Row s g → K} {p : ℝ}

/-! ## Representation from coefficients -/

def basis (r : Row s g) : Ribbon := pack r.tone (eye _ r)

def vector (s : Stage) (g : Game) (y : Form) : Row s g → K :=
  fun r => y r.tone (basis r)

def matrix (s : Stage) (g : Game) (c : B → Form) : Row s g → B → K :=
  fun r b => vector s g (c b) r

theorem lifts_eye_row (r : Row s g) : Lifts (eye _ r) :=
  ((LiftsOn.const r).pair .id).post lifts_eye

theorem valid_basis (r : Row s g) : Valid s g r.tone (basis r) :=
  valid_pack r.play (lifts_eye_row r)

theorem rows_basis {U : Set D} {r : D → Row s g}
    (h : LiftsOn r U) : Rows (fun d => basis (r d)) U :=
  rows_pack (((Rows.ofLiftsOn h).pair LiftsOn.id.snd).post lifts_eye) h.val.fst

theorem Forms.lifts_matrix (hc : Forms s g c) :
    Lifts (uncurry (matrix s g c)) :=
  hc.lifts LiftsOn.id.snd LiftsOn.id.fst.val.fst (rows_basis LiftsOn.id.fst)
    (fun _ _ => valid_basis _)

theorem Target.lifts_vector (hy : Target s g y) :
    Lifts (vector s g y) :=
  hy.lifts (.const ()) LiftsOn.id.val.fst (rows_basis .id) (fun _ _ => valid_basis _)

theorem Forms.lifts_test (hc : Forms s g c) (hv : Valid s g i v) :
    Lifts (fun b => c b i v) :=
  hc.lifts .id (.const i) (Rows.rconst hv.lifts) (fun _ _ => hv)

theorem Forms.zero (hc : Forms s g c) (b : B) (hi : Play s g i) : c b i 0 = 0 := by
  have h := hc.smul b (.zero hi) 0
  rwa [smul_zero, zero_mul] at h

variable [GenericTheory] [IntegrationTheory]

/-- Read a column from its coefficients: add one row at a time
(`tabInt_steps`). -/
theorem Forms.dot_vector (hc : Forms s g c) (b : B) (hu : Lifts u)
    (hi : Play s g i) (hb : OnBlock i u) :
    TabOp.dot u (vector s g (c b)) = c b i (pack i u) := by
  let f (p : Row s g → Prop) := fun j => if p j then u j else 0
  unfold TabOp.dot
  refine (tabInt_steps (fun p => c b i (pack i (f p))) ?_ ?_).trans ?_
  · intro p hp
    have hr : Rows (fun r => f (p r)) Set.univ :=
      (hp.if_then_else (LiftsOn.id.snd.post hu) (.const _)).mono fun _ _ => trivial
    exact hc.lifts (.const b) (.const i) (rows_pack hr (.const i))
      (fun _ hx => valid_pack hi (hr.slice hx))
  · intro p hp r hpr
    have e : f (fun j => j = r ∨ p j) = f p + u r • eye _ r := by
      funext j
      by_cases he : j = r
      · subst j
        simp [f, hpr, eye_eq]
      · simp [f, he, eye_ne (Ne.symm he)]
    have hv := valid_pack hi (lifts_eye_row r)
    have hw : Valid s g i (pack i (f p)) := valid_pack hi (hp.if_then_else hu (.const _))
    rw [e, pack_add, pack_smul, hc.add b hw (hv.smul _), hc.smul b hv]
    by_cases h : r.tone = i
    · subst i; rfl
    · rw [hb r h, zero_mul, zero_mul]
  · have h : f (fun _ => True) = u := funext fun _ => ite_eq_left trivial
    have k : f (fun _ => False) = 0 := funext fun _ => ite_eq_right not_false
    rw [h, k, pack_zero, hc.zero b hi, sub_zero]

theorem Forms.transpose (hc : Forms s g c) (hu : Lifts u)
    (hi : Play s g i) (hb : OnBlock i u) :
    mv (tm (matrix s g c)) u = fun b => c b i (pack i u) :=
  funext fun b => (TabOp.dot_comm ..).trans (hc.dot_vector b hu hi hb)

theorem Target.dot_vector (hy : Target s g y) (hu : Lifts u)
    (hi : Play s g i) (hb : OnBlock i u) :
    TabOp.dot u (vector s g y) = y i (pack i u) :=
  Forms.dot_vector hy () hu hi hb

theorem Target.coords_vector (hy : Target s g y) (hv : Valid s g i v) :
    TabOp.dot (coords s g i v) (vector s g y) = y i v := by
  rw [hy.dot_vector (lifts_coords hv.lifts) hv.play block_coords, hv.pack_coords]

variable [Tabular B]

def payment (c : B → Form) (x : B → K) : Form :=
  fun i v => ∫ᶻ b, x b * c b i v ∂tabZ B

theorem Forms.coords_mv (hc : Forms s g c) {x : B → K} (hx : Lifts x)
    (hv : Valid s g i v) :
    TabOp.dot (coords s g i v) (mv (matrix s g c) x) = payment c x i v := by
  have hu := lifts_coords (s := s) (g := g) (i := i) hv.lifts
  rw [dot_mv hc.lifts_matrix hu hx, hc.transpose hu hv.play block_coords, hv.pack_coords]
  exact TabOp.dot_comm ..

/-! ## Detection -/

variable [Temper]

def UnitRow (s : Stage) (G : Rest) (g : Game) (u : Row s g → K) : Prop :=
  ∃ i, Play s g i ∧ OnBlock i u ∧ Sized s G (ear i) (pack i u)

omit [GenericTheory] [IntegrationTheory] in
theorem unit_coords (hv : Valid s g i v) (hz : Sized s G (ear i) v) :
    UnitRow s G g (coords s g i v) :=
  ⟨i, hv.play, block_coords, by rw [hv.pack_coords]; exact hz⟩

def AtMost (s : Stage) (G : Rest) (g : Game) (p : ℝ) (y : Form) : Prop :=
  ∀ i v, Valid s g i v → Sized s G (ear i) v → Price p (y i v)

def RowBound (s : Stage) (G : Rest) (g : Game) (p : ℝ) (y : Row s g → K) : Prop :=
  ∀ u, Lifts u → UnitRow s G g u → Price p (TabOp.dot u y)

theorem AtMost.bound (h : AtMost s G g p y) (hy : Target s g y) :
    RowBound s G g p (vector s g y) := by
  rintro u hu ⟨i, hi, hb, hz⟩
  rw [hy.dot_vector hu hi hb]
  exact h _ _ (valid_pack hi hu) hz

/-- Conditions for the decoding and discrepancy results. -/
structure Rich (s : Stage) (G : Rest) (g : Game) (c : B → Form) : Prop where
  stage : s.Valid
  calm : Calm s G
  forms : Forms s g c
  blocks : ∃ t : B → Beat, ∀ b i v, Valid s g i v → i ≠ t b → c b i v = 0
  count : Price (-1.09 * repFee s) (tabCard B)
  upper (b) : AtMost s G g (-0.001 * repFee s) (c b)
  lower : ∃ r : Roster B, r.Valid s ∧
    ∀ i v, Valid s g i v → Sized s G (ear i) v → ∀ a : r.Bin,
      ∃ b, r.assign b = a ∧ Low (0.001 * repFee s) (c b i v)

namespace Rich

variable [Fourier] [TemperLaw] [TableTheory]

theorem detects (h : Rich s G g c) :
    ∃ t, Detects Row.tone t (eye _) (matrix s g c) (UnitRow s G g) (repFee s) := by
  obtain ⟨t, ht⟩ := h.blocks
  refine ⟨t, {
    cuts := fun i => LiftsOn.id.val.fst.eq (.const i)
    lifts_G := lifts_eye
    symm := tm_eye
    idem := eye_mm _
    blocks_G := TabOp.Blocks.eye_blocks
    lifts_V := h.forms.lifts_matrix
    range_V := eye_mm _
    blocks_V := fun r b => ht b _ _ (valid_basis r)
    pos := by eprice [s.weight_pos]
    scale := ?_
    upper := ?_
    lower := ?_
  }⟩

  · intro i u hu _ hb hne
    change OnBlock i u at hb
    have hi := hb.play hne
    obtain ⟨a, ha, hz⟩ := TemperLaw.resize h.stage h.calm
      ((valid_pack hi hu).eligible h.stage) (hb.pack_ne hne)
    exact ⟨a, ha.ne', i, hi, hb.smul a, by rw [pack_smul]; exact hz⟩
  · rintro u hu - ⟨i, hi, hb, hz⟩ b
    rw [h.forms.transpose hu hi hb]
    exact h.upper b i _ (valid_pack hi hu) hz
  · rintro u hu - ⟨i, hi, hb, hz⟩
    rw [h.forms.transpose hu hi hb]
    obtain ⟨r, hr, k⟩ := h.lower
    have hv := valid_pack hi hu
    exact (TableTheory.replica (h.forms.lifts_test hv) hr.lifts hr.many.low
      (k i _ hv hz)).mono (by eprice [s.weight_pos])

/-! ## Paying the target -/

variable {z : Row s g → K}

theorem decode_vector (h : Rich s G g c) (hz : Lifts z) (hp : RowBound s G g p z) :
    ∃ x, Lifts x ∧ Price (p + 0.98 * repFee s) x ∧ mv (matrix s g c) x = z := by
  obtain ⟨_, hd⟩ := h.detects
  obtain ⟨W, hW, -, hw, -, -, k⟩ := TableTheory.decoder hd
  exact ⟨mv W z, hW.tabMV hz, k p z hz (fun u hu _ => hp u hu),
    by rw [mv_mv hd.lifts_V hW hz, hw, eye_mv]⟩

theorem round_vector (h : Rich s G g c) (hz : Lifts z)
    (hp : RowBound s G g (-0.9 * repFee s) z) :
    ∃ a, Lifts a ∧ RowBound s G g (-0.55 * repFee s) (z - mv (matrix s g c) (signVec a)) := by
  obtain ⟨_, hd⟩ := h.detects
  obtain ⟨a, ha, k⟩ := TableTheory.sign_round hd (row_count h.stage g) h.count hz
    (fun u hu _ => hp u hu)
  exact ⟨a, ha, fun u hu => k u hu (eye_mv _)⟩

/-- Given a target, pay it exactly using coefficients with a price gain. -/
theorem decode (h : Rich s G g c) (hy : Target s g y) (hp : AtMost s G g p y) :
    ∃ x, Lifts x ∧ Price (p + 0.98 * repFee s) x ∧
      ∀ i v, Valid s g i v → payment c x i v = y i v := by
  obtain ⟨x, hx, hp, k⟩ := h.decode_vector hy.lifts_vector (hp.bound hy)
  exact ⟨x, hx, hp, fun _ _ hv => by rw [← h.forms.coords_mv hx hv, k, hy.coords_vector hv]⟩

/-- Given a moderate target, pay it approximately using signs. -/
theorem sign_round (h : Rich s G g c) (hy : Target s g y)
    (hp : AtMost s G g (-0.9 * repFee s) y) :
    ∃ a, Lifts a ∧ ∀ i v, Valid s g i v → Sized s G (ear i) v →
      Price (-0.55 * repFee s) (payment c (signVec a) i v - y i v) := by
  obtain ⟨a, ha, k⟩ := h.round_vector hy.lifts_vector (hp.bound hy)
  refine ⟨a, ha, fun _ _ hv hz => ?_⟩
  have hh := (k _ (lifts_coords hv.lifts) (unit_coords hv hz)).neg
  rwa [dot_sub, neg_sub, hy.coords_vector hv, h.forms.coords_mv ha.tabSignVec hv] at hh

/-- A kernel element close to signs. -/
theorem jitter (h : Rich s G g c) :
    ∃ x, Lifts x ∧ (∀ b, Price (0.43 * repFee s) (|x b| - 1)) ∧
      ∀ i v, Valid s g i v → payment c x i v = 0 := by
  have lz : Lifts (0 : Row s g → K) := .const _
  obtain ⟨a, ha, k⟩ := h.round_vector lz (fun _ _ _ => by rw [TabOp.dot_zero]; exact .zero)
  obtain ⟨w, hw, hp, e⟩ := h.decode_vector (lz.sub (h.forms.lifts_matrix.tabMV ha.tabSignVec)) k
  change _ = 0 - mv (matrix s g c) (signVec a) at e
  have lx : Lifts (w + signVec a) := hw.add ha.tabSignVec
  refine ⟨_, lx, fun b => ?_, fun _ _ hv => ?_⟩
  · have f := abs_abs_sub_abs_le_abs_sub (w b + signVec a b) (signVec a b)
    have one : |signVec a b| = 1 := by cases hb : a b <;> simp [signVec, hb]
    rw [add_sub_cancel_right, one] at f
    exact ((hp.apply b).of_abs_le f).mono (by eprice [s.weight_pos])
  · rw [← h.forms.coords_mv lx hv, mv_add, e, sub_add_cancel, TabOp.dot_zero]

end Rich

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize
