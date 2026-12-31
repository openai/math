module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Counterterms for emissions

Testing jumps against Darboux data, it's convenient to add an explicit
multiple of the real-slot row at zero fast beat (`Book.tested`). This
makes stationary responses use the isolated-root amplitude convention,
frozen at the book reed. See `Det.Hessian` for the multiplier and
ADS (jbelt; test insertion, analytic single pair) for the method.

Here we collect basic rules. In particular we include liftability
over joint families of varying tests; this matters when applying
discrepancy to probe columns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove

open ZoomCalc Soft
open scoped ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

namespace Book

variable [Request] [Design] [Forecast] (b : Book) (s : Stage) (G : Rest)

/-- The leg amplitude response to a stationary test. -/
def raise (v : Ribbon) (i : b.Wave) :=
  (s.keys G).a (test s G 0 v) (b.reed s i)

def counter (pay : b.Letter → KC) (v : Ribbon) :=
  ∫ᶻ i, b.raise s G v i * (pay (1, i) + pay (-1, i)) ∂tabZ _

def tested (i : Beat) (jump : Ribbon) (pay : b.Letter → KC) (v : Ribbon) :=
  omega jump v + if i.1 = 0 then b.counter s G pay v else 0

end Book

namespace Prim

/-! ## Stationary input -/

section

variable {D S : Type} [Reps D S] {U : Set D}

theorem liftsOn_pave [IntegrationTheory] [GenericTheory] {f : D → K4 → KC}
    (hf : Rows f U)
    {p : ℝ} (hs : ∀ d ∈ U, ∀ X, f d X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun d => pave (f d)) U := by
  unfold pave
  refine LiftsOn.integralZ_finite ?_
  change LiftsOn (fun _ => ∫ᶻ _, _) _
  refine LiftsOn.integralZ ?_ ?_
  · zmove [hf, @liftsOn_section]
    exact fun _ h => ⟨h.1.1, Set.mem_univ _⟩
  · obtain ⟨q, hq⟩ := exists_lt p
    refine ⟨_, (boxZ (-(mon q)) (mon q)).compact_set, Set.subset_univ _, fun d hd x _ hx => ?_⟩
    have pos := (mon_pos q).le
    rw [boxZ_set_k, Set.uIcc_of_le ((neg_nonpos.mpr pos).trans pos)]
    exact abs_le.mp (price_mon_all_iff.mp (hs _ hd.1 _ hx) q hq).le

theorem liftsOn_couple [IntegrationTheory] [GenericTheory] {f g : D → MF}
    (hf : Rows f U) (hg : Rows g U)
    {p : ℝ} (hs : ∀ d ∈ U, ∀ X, g d X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun d => couple (f d) (g d)) U :=
  liftsOn_pave (by unfold EE.pair; zmove [hf, hg]) fun d hd X h =>
    hs d hd X fun z => h (by simp only [z, EE.pair, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero])

theorem lifts_frame_lab (f : Frame) : Lifts f.lab := by
  unfold Frame.lab
  zmove

theorem lifts_frame_reed (f : Frame) : Lifts f.reed := by
  unfold Frame.reed Note.b Note.key Note.q Note.spin Note.level Voice.key Voice.spin Voice.level
  zmove

end

variable [Request] [Design] [Forecast] {b : Book} {s : Stage}

theorem lifts_reed (hb : b.Valid s) : Lifts (b.reed s) :=
  (((hb.lifts_freq.post (lifts_frame_lab _)).fst).pair hb.lifts_voice).post (lifts_frame_reed _)

theorem lab_zero (s : Stage) : lab s 0 = 0 := by
  simp [lab, Frame.lab, Stage.sound, Beat.pair, Clk.tone]

end Prim

/-! ## Rules for raising -/

section
variable [Request] [Design] [Forecast]

namespace Book

/-- Context for testing. -/
structure Rules (b : Book) (s : Stage) : Prop where
  stage : s.Valid
  book : b.Valid s
  ensemble : Mode.Ensemble s
  testRules {G} : Calm s G → TestRules s G
  tools : Tools s (test s) (TestIn s) conjR revR (fee s)

variable {b : Book} {s : Stage} {G G' : Rest} {v v' : Ribbon} {p q δ : ℝ}

theorem rules [ModeTheory] [Test] (hs : s.Valid) (hb : b.Valid s) : b.Rules s :=
  ⟨hs, hb, ModeTheory.ensemble hs, Test.rules hs, Test.tools hs⟩

namespace Rules

variable (h : b.Rules s) (c : Calm s G)
include h c

theorem board : Mode.Board s (s.keys G) :=
  h.ensemble.keys c.timber

theorem reed (i : b.Wave) : s.TestReed (b.reed s i) :=
  ((h.board c).playing (h.book.tuned i)).reed

theorem stationary (hv : TestIn s 0 v) : Profile 0 (test s G 0 v) :=
  Prim.lab_zero s ▸ ((h.testRules c).band hv).toProfile

theorem at_reed (hv : TestIn s 0 v) (i : b.Wave) :
    Mode.AtReed s (s.keys G) (test s G 0 v) (b.reed s i) :=
  (h.board c).insertions.reed (h.stationary c hv).reg
    (h.stationary c hv).flo.still (h.reed c i)

theorem raise_eq (hv : TestIn s 0 v) (i : b.Wave) :
    b.raise s G v i = couple (test s G 0 v) ((s.keys G).counter (b.reed s i)) :=
  (h.at_reed c hv i).via_counter

theorem raise_add (hv : TestIn s 0 v) (hv' : TestIn s 0 v') (i : b.Wave) :
    b.raise s G (v+v') i = b.raise s G v i + b.raise s G v' i := by
  rw [h.raise_eq c (hv.add hv'), (h.tools.linear c).add hv hv', couple_add_left,
    h.raise_eq c hv, h.raise_eq c hv']

theorem raise_smul (hv : TestIn s 0 v) (k : KC) (i : b.Wave) :
    b.raise s G (k • v) i = k * b.raise s G v i := by
  rw [h.raise_eq c (hv.smul k), (h.tools.linear c).smul k hv,
    couple_smul_left, h.raise_eq c hv]

theorem raise_rev (hv : TestIn s 0 v) (i : b.Wave) :
    b.raise s G (revR v) i = b.raise s G v i := by
  have a := (h.tools.linear c).rev hv
  rw [neg_zero] at a
  unfold raise
  rw [a, (h.at_reed c hv i).reversal (c.reversible.pen _)]

theorem raise_conj (hv : TestIn s 0 v) (i : b.Wave) :
    b.raise s G (conjR v) i = conj (b.raise s G v i) := by
  have a := (h.tools.linear c).conjugate hv
  rw [neg_zero] at a
  unfold raise
  rw [a, (h.at_reed c hv i).star]

theorem raise_price (hv : TestIn s 0 v) (pv : Price p v) (i : b.Wave) :
    Price (p - fee s - s.pinLoss) (b.raise s G v i) :=
  (h.at_reed c hv i).price fun X _ => (h.tools.linear c).price hv pv X

theorem raise_lifts (hv : TestIn s 0 v) :
    Lifts (b.raise s G v) := by
  have a := h.stationary c hv
  exact ((h.board c).liftable.a a.reg a.flo.still).comp (Prim.lifts_reed h.book)
    (fun i _ => h.reed c i)

theorem raise_lip (hv : TestIn s 0 v) (pv : Price p v) (c' : Calm s G')
    (cl : ClosePilot G G' δ) (i : b.Wave) :
    Price (p+δ - s.fy (s.v 180)) (b.raise s G v i - b.raise s G' v i) := by
  have prof := h.stationary c hv
  have q := prof.sub (h.stationary c' hv)
  have lip := h.ensemble.lipschitz c.timber c'.timber cl.2 (fun X _ => cl.1 X)
  have d₁ := (lip.reed (h.reed c i) prof.reg prof.flo.still
    (fun X _ => (h.tools.linear c).price hv pv X)).2
  have R := (h.board c').insertions.reed q.reg q.flo.still (h.reed c i)
  have d₂ := R.price (fun X _ => h.tools.lip c c' hv cl pv X)
  rw [R.via_counter, couple_sub_left, ← h.raise_eq c' hv,
    ← ((h.board c').insertions.reed prof.reg prof.flo.still (h.reed c i)).via_counter] at d₂
  unfold raise at *
  exact Price.sub_trans (d₁.mono (by eprice [s.weight_pos])) (d₂.mono (by eprice [s.weight_pos]))

theorem raises [IntegrationTheory] [GenericTheory]
    {D S : Type} [Reps D S] {U : Set D} {v : D → Ribbon}
    (lv : Rows v U) (hv : ∀ d ∈ U, TestIn s 0 (v d)) :
    Rows (fun d => b.raise s G (v d)) U := by
  have t := (h.tools.linear c).rows (.const 0) lv (fun d hd => .inl (hv d hd))
  have a := (h.board c).liftable.counter
  have l := Prim.lifts_reed h.book
  refine (Prim.liftsOn_couple
    (U := U ×ˢ Set.univ (α := b.Wave))
    (f := fun d => test s G 0 (v d.1))
    (g := fun d => (s.keys G).counter (b.reed s d.2))
    ?_ ?_ (fun d _ => ((h.board c).insertions.counter (h.reed c d.2)).support)).congr
      (fun d hd => (h.raise_eq c (hv _ hd.1) d.2).symm)
  · zmove [t]
    exact fun _ h => ⟨h.1.1, h.2⟩
  · zmove [a, l]
    · exact fun _ _ => Set.mem_univ _
    · exact fun _ _ => h.reed c _

end Rules

/-! ## Counterterm rules -/

section

variable (b s G) (f g : b.Letter → KC) (v : Ribbon)

theorem counter_zero : b.counter s G 0 v = 0 := by
  simp only [counter, Pi.zero_apply, add_zero, mul_zero, integralZ_zero]

theorem counter_add :
    b.counter s G (f+g) v = b.counter s G f v + b.counter s G g v := by
  simp only [counter, ← integralZ_add]
  refine integralZ_congr fun i _ => ?_
  simp only [Pi.add_apply]
  rw [add_add_add_comm, mul_add]

theorem counter_smul (k : KC) :
    b.counter s G (k • f) v = k * b.counter s G f v := by
  simp only [counter, ← integralZ_const_mul_c]
  refine integralZ_congr fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
  rw [mul_left_comm]

theorem counter_sub :
    b.counter s G (f-g) v = b.counter s G f v - b.counter s G g v := by
  rw [eq_sub_iff_add_eq, ← counter_add, sub_add_cancel]

theorem counter_neg : b.counter s G (-f) v = -b.counter s G f v := by
  rw [← zero_sub f, counter_sub, counter_zero, zero_sub]

theorem counter_turn :
    b.counter s G (fun a => f (-a.1, a.2)) v = b.counter s G f v := by
  unfold counter
  simp only [neg_neg]
  exact integralZ_congr fun i _ => by rw [add_comm]

end

namespace Rules

variable (h : b.Rules s) (c : Calm s G) (f : b.Letter → KC)
include h c

theorem counter_rev (hv : TestIn s 0 v) :
    b.counter s G f (revR v) = b.counter s G f v := by
  simp only [counter, h.raise_rev c hv]

theorem counter_conj (hv : TestIn s 0 v) :
    b.counter s G (fun a => conj (f a)) (conjR v) = conj (b.counter s G f v) := by
  simp only [counter, conj_integralZ, h.raise_conj c hv, map_mul, map_add]

theorem counter_add_right (hv : TestIn s 0 v) (hv' : TestIn s 0 v') :
    b.counter s G f (v+v') = b.counter s G f v + b.counter s G f v' := by
  simp only [counter, h.raise_add c hv hv', add_mul, integralZ_add]

theorem counter_smul_right (hv : TestIn s 0 v) (k : KC) :
    b.counter s G f (k • v) = k * b.counter s G f v := by
  simp only [counter, h.raise_smul c hv, mul_assoc, integralZ_const_mul_c]

variable [GenericTheory] {f}

theorem counter_price_even (hv : TestIn s 0 v) (pv : Price p v)
    (lf : Lifts f) (pf : ∀ i, Price q (f (1, i) + f (-1, i))) :
    Price (p+q - s.ny (s.v 230.451)) (b.counter s G f v) :=
  (price_tabInt h.book.wave_card
    ((h.raise_lifts c hv).mul (((LiftsOn.const _).pair .id).post lf |>.add
      (((LiftsOn.const _).pair .id).post lf)))
    (fun i => (h.raise_price c hv pv i).mul (pf i))).mono (by eprice [s.weight_pos])

theorem counter_price (hv : TestIn s 0 v) (pv : Price p v)
    (lf : Lifts f) (pf : Price q f) :
    Price (p+q - s.ny (s.v 230.451)) (b.counter s G f v) :=
  h.counter_price_even c hv pv lf fun _ => (pf _).add (pf _)

theorem counter_lip_even (hv : TestIn s 0 v) (pv : Price p v)
    (lf : Lifts f) (pf : ∀ i, Price q (f (1, i) + f (-1, i)))
    (c' : Calm s G') (cl : ClosePilot G G' δ) :
    Price (p+q+δ - s.fy (s.v 190)) (b.counter s G f v - b.counter s G' f v) := by
  simp only [counter, ← integralZ_sub, ← sub_mul]
  refine (price_tabInt h.book.wave_card ?_
    (fun i => (h.raise_lip c hv pv c' cl i).mul (pf i))).mono (by eprice [s.weight_pos])
  exact ((h.raise_lifts c hv).sub (h.raise_lifts c' hv)).mul
    ((((LiftsOn.const _).pair .id).post lf).add (((LiftsOn.const _).pair .id).post lf))

variable {D S : Type} [Reps D S]

theorem counters [IntegrationTheory]
    {U : Set D} {v : D → Ribbon} {f : D → b.Letter → KC}
    (lv : Rows v U) (hv : ∀ d ∈ U, TestIn s 0 (v d))
    (lf : Rows f U) :
    LiftsOn (fun d => b.counter s G (f d) (v d)) U := by
  apply LiftsOn.integralZ_finite
  refine (h.raises c lv hv).mul ?_
  zmove [lf] <;> exact fun _ h => ⟨h.1, Set.mem_univ _⟩

theorem counter_integral {μ : MeasureZ D} [μ.Finite] {f : D → b.Letter → KC}
    (lf : Rows f μ.set) (hv : TestIn s 0 v) :
    b.counter s G (fun i => ∫ᶻ d, f d i ∂μ) v =
      ∫ᶻ d, b.counter s G (f d) v ∂μ := by
  simp only [counter, ← integralZ_add, ← integralZ_const_mul_c]
  apply integralZ_swap_finite
  zmove [lf, h.raise_lifts c hv]
  · exact fun _ _ => Set.mem_univ _
  all_goals exact fun _ h => ⟨h.2, Set.mem_univ _⟩

end Rules
end Book

end

/-! ## Darboux pairing

Here are convenience lemmas for linearity, reversal, reality, and
interchange with family integrals. See `Field.Soft.Key` for the
underlying dot product.
-/

namespace Soft

variable {u u' v v' : Ribbon} {w p q : ℝ}
variable [RoundKit] [GenericTheory]

theorem omega_zero_left (hv : Padded v) : omega 0 v = 0 := by
  simpa [omega] using (add_dot .zero .zero hv.spin).symm

theorem omega_zero_right (hu : Padded u) : omega u 0 = 0 := by
  rw [omega_skew hu .zero, omega_zero_left hu, neg_zero]

theorem omega_add_left (hu : Padded u) (hu' : Padded u') (hv : Padded v) :
    omega (u+u') v = omega u v + omega u' v :=
  add_dot hu hu' hv.spin

theorem omega_add_right (hu : Padded u) (hv : Padded v) (hv' : Padded v') :
    omega u (v+v') = omega u v + omega u v' := by
  rw [omega_skew hu (hv.add hv'), omega_add_left hv hv' hu,
    neg_add, ← omega_skew hu hv, ← omega_skew hu hv']

theorem omega_sub_left (hu : Padded u) (hu' : Padded u') (hv : Padded v) :
    omega (u-u') v = omega u v - omega u' v := by
  rw [eq_sub_iff_add_eq, ← omega_add_left (hu.sub hu') hu' hv, sub_add_cancel]

theorem omega_sub_right (hu : Padded u) (hv : Padded v) (hv' : Padded v') :
    omega u (v-v') = omega u v - omega u v' := by
  rw [eq_sub_iff_add_eq, ← omega_add_right hu (hv.sub hv') hv', sub_add_cancel]

theorem omega_neg_left (hu : Padded u) (hv : Padded v) :
    omega (-u) v = -omega u v := by
  rw [← zero_sub u, omega_sub_left .zero hu hv, omega_zero_left hv, zero_sub]

theorem omega_neg_right (hu : Padded u) (hv : Padded v) :
    omega u (-v) = -omega u v := by
  rw [← zero_sub v, omega_sub_right hu .zero hv, omega_zero_right hu, zero_sub]

theorem omega_smul_left (hu : Padded u) (hv : Padded v) (k : KC) :
    omega (k • u) v = k * omega u v :=
  smul_dot hu hv.spin k

theorem omega_smul_right (hu : Padded u) (hv : Padded v) (k : KC) :
    omega u (k • v) = k * omega u v := by
  rw [omega_skew hu (hv.smul k), omega_smul_left hv hu, ← mul_neg, ← omega_skew hu hv]

theorem omega_smulK_left (hu : Padded u) (hv : Padded v) (k : K) :
    omega (k • u) v = k • omega u v := by
  rw [← algebraMap_smul KC k u, omega_smul_left hu hv, Algebra.smul_def]

theorem omega_smulK_right (hu : Padded u) (hv : Padded v) (k : K) :
    omega u (k • v) = k • omega u v := by
  rw [← algebraMap_smul KC k v, omega_smul_right hu hv, Algebra.smul_def]

theorem omega_conjR (hu : Padded u) (hv : Padded v) :
    omega (conjR u) (conjR v) = conj (omega u v) := by
  obtain ⟨w, h⟩ := hu
  obtain ⟨z, hz⟩ := exists_cover w
  unfold omega
  rw [spin_conjR, h.conjR.dot_eq hv.spin.conjR hz, h.dot_eq hv.spin hz]
  simp only [conjR, conj_integralZ, map_mul]

theorem omega_revR (hu : Padded u) (hv : Padded v) :
    omega (revR u) (revR v) = omega u v := by
  obtain ⟨w, h⟩ := hu
  obtain ⟨z, hz⟩ := exists_cover w
  unfold omega
  rw [spin_revR, h.revR.dot_eq hv.spin.revR hz, h.dot_eq hv.spin hz]
  refine integralZ_congr fun a _ => ?_
  unfold revR
  split
  · rw [neg_mul_neg]
  · rfl

theorem omega_price (hu : Pad w u) (hv : Padded v) (hw : 0 ≤ w)
    (pu : Price p u) (pv : Price q v) :
    Price (p+q-w) (omega u v) :=
  hu.dot_price hv.spin hw pu (price_spin pv)

theorem omega_price_right (hu : Padded u) (hv : Pad w v) (hw : 0 ≤ w)
    (pu : Price p u) (pv : Price q v) :
    Price (p+q-w) (omega u v) := by
  rw [add_comm, omega_skew hu hv.padded]
  exact (omega_price hv hu hw pv pu).neg

variable {D S : Type} [Reps D S]

theorem liftsOn_omega {U : Set D} {u v : D → Ribbon}
    (lu : Rows u U) (lv : Rows v U)
    (hu : ∀ d ∈ U, Pad w (u d)) (hv : ∀ d ∈ U, Padded (v d)) :
    LiftsOn (fun d => omega (u d) (v d)) U :=
  lu.dot lv.spin hu fun d h => (hv d h).spin

variable {μ : MeasureZ D} [μ.Finite]

omit [RoundKit] in
theorem pad_integral {u : D → Ribbon} (lu : Rows u μ.set)
    (hu : ∀ d ∈ μ.set, Pad w (u d)) :
    Pad w (fun a => ∫ᶻ d, u d a ∂μ) where
  lifts := lu.lifts_integral
  freq a ha := by
    by_contra h
    exact ha ((integralZ_congr (g := fun _ => 0) (fun d hd => (hu d hd).van h)).trans
      (integralZ_zero _))

theorem omega_integral_left {u : D → Ribbon} (lu : Rows u μ.set)
    (hu : ∀ d ∈ μ.set, Pad w (u d)) (hv : Padded v) :
    omega (fun a => ∫ᶻ d, u d a ∂μ) v = ∫ᶻ d, omega (u d) v ∂μ := by
  obtain ⟨z, hz⟩ := exists_cover w
  unfold omega
  rw [(pad_integral lu hu).dot_eq hv.spin hz]
  simp only [← integralZ_mul_const_c]
  rw [integralZ_swap_finite]
  · exact integralZ_congr fun d hd => ((hu d hd).dot_eq hv.spin hz).symm
  · exact (lu.comp (LiftsOn.id.snd.pair LiftsOn.id.fst.val)
      (fun _ h => ⟨h.2, Set.mem_univ _⟩)).mul (LiftsOn.id.fst.val.post hv.spin.lifts)

theorem omega_integral_right {v : D → Ribbon} (hu : Padded u)
    (lv : Rows v μ.set) (hv : ∀ d ∈ μ.set, Pad w (v d)) :
    omega u (fun a => ∫ᶻ d, v d a ∂μ) = ∫ᶻ d, omega u (v d) ∂μ := by
  rw [omega_skew hu (pad_integral lv hv).padded, omega_integral_left lv hv hu, ← integralZ_neg]
  exact integralZ_congr fun d hd => (omega_skew hu (hv d hd).padded).symm

end Soft

/-! ## Tested coefficients -/

namespace Book

variable [Request] [Design] [Forecast] [RoundKit] [GenericTheory]
variable (b : Book) (s : Stage) (G : Rest) (i : Beat)
variable {u u' v v' : Ribbon}

section

variable (f g : b.Letter → KC)

theorem tested_zero (hv : Padded v) : b.tested s G i 0 0 v = 0 := by
  simp only [tested, counter_zero, ite_self, add_zero, omega_zero_left hv]

theorem tested_add (hu : Padded u) (hu' : Padded u') (hv : Padded v) :
    b.tested s G i (u+u') (f+g) v =
      b.tested s G i u f v + b.tested s G i u' g v := by
  unfold tested
  rw [omega_add_left hu hu' hv, counter_add]
  split
  · rw [add_add_add_comm]
  · rw [add_zero, add_zero, add_zero]

theorem tested_smul (hu : Padded u) (hv : Padded v) (k : KC) :
    b.tested s G i (k • u) (k • f) v = k * b.tested s G i u f v := by
  unfold tested
  rw [omega_smul_left hu hv, counter_smul, mul_add]
  split
  · rfl
  · rw [mul_zero]

theorem tested_sub (hu : Padded u) (hu' : Padded u') (hv : Padded v) :
    b.tested s G i (u-u') (f-g) v =
      b.tested s G i u f v - b.tested s G i u' g v := by
  rw [eq_sub_iff_add_eq, ← b.tested_add s G i _ _ (hu.sub hu') hu' hv,
    sub_add_cancel, sub_add_cancel]

theorem tested_neg (hu : Padded u) (hv : Padded v) :
    b.tested s G i (-u) (-f) v = -b.tested s G i u f v := by
  rw [← zero_sub u, ← zero_sub f, b.tested_sub s G i _ _ .zero hu hv,
    b.tested_zero s G i hv, zero_sub]

omit [RoundKit] [GenericTheory] in
theorem tested_turn :
    b.tested s G i u (fun a => f (-a.1, a.2)) v = b.tested s G i u f v := by
  rw [tested, counter_turn]; rfl

end

namespace Rules

variable {b s G i} (h : b.Rules s) (c : Calm s G) (f : b.Letter → KC)
include h c

theorem tested_add_right (hu : Padded u) (hv : Padded v) (hv' : Padded v')
    (tv : i.1 = 0 → TestIn s 0 v) (tv' : i.1 = 0 → TestIn s 0 v') :
    b.tested s G i u f (v+v') = b.tested s G i u f v + b.tested s G i u f v' := by
  unfold tested
  rw [omega_add_right hu hv hv']
  split
  case isTrue hi => rw [h.counter_add_right c f (tv hi) (tv' hi), add_add_add_comm]
  · rw [add_zero, add_zero, add_zero]

theorem tested_smul_right (hu : Padded u) (hv : Padded v)
    (tv : i.1 = 0 → TestIn s 0 v) (k : KC) :
    b.tested s G i u f (k • v) = k * b.tested s G i u f v := by
  unfold tested
  rw [omega_smul_right hu hv, mul_add]
  split
  case isTrue hi => rw [h.counter_smul_right c f (tv hi)]
  · rw [mul_zero]

theorem tested_rev (hu : Padded u) (hv : Padded v) (tv : i.1 = 0 → TestIn s 0 v) :
    b.tested s G (-i) (revR u) f (revR v) = b.tested s G i u f v := by
  simp only [tested, omega_revR hu hv, Prod.fst_neg, neg_eq_zero]
  split
  case isTrue hi => rw [h.counter_rev c f (tv hi)]
  · rfl

theorem tested_conj (hu : Padded u) (hv : Padded v) (tv : i.1 = 0 → TestIn s 0 v) :
    b.tested s G (-i) (conjR u) (fun a => conj (f a)) (conjR v) =
      conj (b.tested s G i u f v) := by
  simp only [tested, omega_conjR hu hv, map_add, Prod.fst_neg, neg_eq_zero]
  split
  case isTrue hi => rw [h.counter_conj c f (tv hi)]
  · rw [map_zero]

variable {p q : ℝ} {f}

theorem tested_price_even (hu : Padded u) (lf : Lifts f)
    (hv : Pad s.bandN v) (tv : i.1 = 0 → TestIn s 0 v)
    (pu : Price q u) (pf : ∀ i, Price q (f (1, i) + f (-1, i))) (pv : Price p v) :
    Price (p+q - s.ny (s.v 230.451)) (b.tested s G i u f v) := by
  refine Price.add ((omega_price_right hu hv (by eprice [s.weight_pos]) pu pv).mono
    (by eprice [s.weight_pos])) ?_
  split
  case isTrue hi => exact h.counter_price_even c (tv hi) pv lf pf
  · exact .zero

theorem tested_price (hu : Padded u) (lf : Lifts f)
    (hv : Pad s.bandN v) (tv : i.1 = 0 → TestIn s 0 v)
    (pu : Price q u) (pf : Price q f) (pv : Price p v) :
    Price (p+q - s.ny (s.v 230.451)) (b.tested s G i u f v) :=
  h.tested_price_even c hu lf hv tv pu (fun _ => (pf _).add (pf _)) pv

omit [RoundKit] in
theorem tested_lip_even (lf : Lifts f)
    (tv : i.1 = 0 → TestIn s 0 v)
    (pf : ∀ i, Price q (f (1, i) + f (-1, i))) (pv : Price p v)
    {G' δ} (c' : Calm s G') (cl : ClosePilot G G' δ) :
    Price (p+q+δ - s.fy (s.v 190)) (b.tested s G i u f v - b.tested s G' i u f v) := by
  simp only [tested, add_sub_add_left_eq_sub]
  split
  case isTrue hi => exact h.counter_lip_even c (tv hi) pv lf pf c' cl
  · rw [sub_self]
    exact .zero

variable {D S : Type} [Reps D S] {w : ℝ}

theorem liftsOn_tested [IntegrationTheory]
    {U : Set D} {i : D → Beat} {u v : D → Ribbon} {f : D → b.Letter → KC}
    (li : LiftsOn i U) (lu : Rows u U) (lf : Rows f U) (lv : Rows v U)
    (hu : ∀ d ∈ U, Pad w (u d)) (hv : ∀ d ∈ U, Padded (v d))
    (tv : ∀ d ∈ U, (i d).1 = 0 → TestIn s 0 (v d)) :
    LiftsOn (fun d => b.tested s G (i d) (u d) (f d) (v d)) U := by
  unfold tested
  refine (liftsOn_omega lu lv hu hv).add ?_
  refine (li.fst.eq (.const 0)).split ?_ ?_
  · refine (h.counters c (lv.mono ?_) ?_ (lf.mono ?_)).congr ?_
    · exact fun _ h => ⟨h.1.1, h.2⟩
    · exact fun d h => tv d h.1 h.2
    · exact fun _ h => ⟨h.1.1, h.2⟩
    · exact fun d h => (ite_eq_left h.2).symm
  · exact (LiftsOn.const 0).congr fun d h => (ite_eq_right h.2).symm

theorem tested_integral {μ : MeasureZ D} [μ.Finite]
    {u : D → Ribbon} {f : D → b.Letter → KC}
    (lu : Rows u μ.set) (lf : Rows f μ.set)
    (hu : ∀ d ∈ μ.set, Pad w (u d)) (hv : Padded v)
    (tv : i.1 = 0 → TestIn s 0 v) :
    b.tested s G i (fun a => ∫ᶻ d, u d a ∂μ) (fun a => ∫ᶻ d, f d a ∂μ) v =
      ∫ᶻ d, b.tested s G i (u d) (f d) v ∂μ := by
  unfold tested
  rw [integralZ_add, omega_integral_left lu hu hv]
  congr 1
  by_cases hi : i.1 = 0
  · simp only [ite_eq_left hi]
    exact h.counter_integral c lf (tv hi)
  · simp only [ite_eq_right hi, integralZ_zero]

end Rules
end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
