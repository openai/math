module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.SysPassbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPrimMaster

/-!
# Reading tallies

ADS jbelt.
Test jumps (or use corrected readings) under the settlement operation.
And, exploit scaling, to read pure wave coefficients from the sandbox.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Soft
open scoped ZoomCalc.Tablet

variable [Zoom] {σ : Type} [Finite σ] {b : Book} {cap : ℕ} {v : Ribbon}

/-! ## Moving tests under settlement -/

theorem omega_tally_aux [RoundKit] [GenericTheory] {w}
    {j : Degree σ → Ink b.Wave → Ribbon}
    (pad : ∀ d, d.size ≤ cap → ∀ m, m.card ≤ cap → Pad w (j d m))
    (rows : ∀ d, d.size ≤ cap → Rows (j d) {m | m.card ≤ cap})
    (hj : Pad w (fun a => settle b cap fun d m => j d m a))
    (pv : Padded v) :
    omega (fun a => settle b cap fun d m => j d m a) v =
      settle b cap (fun d m => omega (j d m) v) := by
  obtain ⟨z, hz⟩ := exists_cover w
  rw [omega, hj.dot_eq pv.spin hz]
  have sm (f : Degree σ → Ink b.Wave → KC) (x : KC) :
      settle b cap f * x = settle b cap (fun d m => f d m * x) := by
    simp_rw [mul_comm _ x]
    exact (settle_mul ..).symm
  simp_rw [sm]
  rw [integralZ_settle]
  · exact settle_congr fun d hd m hm => ((pad d hd m hm).dot_eq pv.spin hz).symm

  · exact fun d hd => ((rows d hd).comp (LiftsOn.id.snd.pair LiftsOn.id.fst.val)
      (fun _ h => ⟨h.2, Set.mem_univ _⟩)).mul
        (LiftsOn.id.fst.val.post pv.spin.lifts)

variable [Request] [Design] [Forecast] {s : Stage} {G : Rest} {r : Row b} {w : ℝ}

namespace Tree.Ticket

variable {T : Tree σ b} (h : T.Ticket s r w cap)
variable {f : Degree σ → Ink b.Wave → KC} (hf : Cellwise b cap f)
include h

theorem rows_jump (i : Beat) (d : Degree σ) (hd : d.size ≤ cap)
    (U : Set (Ink b.Wave)) :
    Rows (fun m => T.jump d m (i - b.cue m)) U :=
  (LiftsOn.id.fst.pair
    (((LiftsOn.const i).sub (LiftsOn.id.fst.post (h.book.lifts_cue h.stage))).pair
      LiftsOn.id.snd)).post (h.harvest d hd).lifts_jump

theorem rows_pay (i : Beat) (d : Degree σ) (hd : d.size ≤ cap)
    (U : Set (Ink b.Wave)) :
    Rows (fun m => T.pay d m (i - b.cue m)) U :=
  (LiftsOn.id.fst.pair
    (((LiftsOn.const i).sub (LiftsOn.id.fst.post (h.book.lifts_cue h.stage))).pair
      LiftsOn.id.snd)).post (h.harvest d hd).lifts_pay

include hf
variable [RoundKit] [GenericTheory]

theorem cellwise_omega (i : Beat) (pv : Padded v) :
    Cellwise b cap
      (fun d m => f d m * omega (T.jump d m (i - b.cue m)) v) :=
  fun d hd => (hf d hd).mul (liftsOn_omega (h.rows_jump i d hd _) (LiftsOn.id.snd.post pv.lifts)
    (fun m _ => (h.harvest d hd).jump m _) (fun _ _ => pv))

theorem omega_tally (i : Beat) (pv : Padded v) :
    omega ((T.tally cap f).jump i) v =
      settle b cap (fun d m => f d m * omega (T.jump d m (i - b.cue m)) v) := by
  refine (omega_tally_aux (j := fun d m => f d m • T.jump d m (i - b.cue m))
    (fun d hd m _ => ((h.harvest d hd).jump m _).smul _) ?_ ((h.smooth hf).jump i) pv).trans ?_
  · exact fun d hd => ((hf d hd).comp LiftsOn.id.fst (fun _ h => h.1)).mul (h.rows_jump i d hd _)
  · exact settle_congr fun d hd m _ => omega_smul_left ((h.harvest d hd).jump m _).padded pv _

omit h hf [Request] [Design] [Forecast] [RoundKit] [GenericTheory] in
private theorem retone (i : Beat) (m : Ink b.Wave) : tone b m (i - b.cue m) = i := by
  simp [tone, add_comm]

variable [ModeTheory] [Test]

omit [RoundKit] in
theorem counter_tally (c : Calm s G) (i : Beat) (tv : TestIn s 0 v) :
    b.counter s G ((T.tally cap f).pay i) v =
      settle b cap (fun d m => f d m * b.counter s G (T.pay d m (i - b.cue m)) v) := by
  unfold Book.counter Bill.pay tally
  simp only [← settle_add, ← settle_mul]
  rw [integralZ_settle]
  · refine settle_congr fun d _ m _ => ?_
    rw [← integralZ_const_mul_c]
    refine integralZ_congr fun a _ => ?_
    rw [← mul_add, mul_left_comm]
  · intro d hd
    simp only [← mul_add]
    refine (LiftsOn.id.fst.post ((Book.rules h.stage h.book).raise_lifts c tv)).mul
      (((hf d hd).comp LiftsOn.id.snd (fun _ h => h.2)).mul (.add ?_ ?_))
    all_goals
      exact (h.rows_pay i d hd Set.univ).comp
        (LiftsOn.id.snd.pair ((LiftsOn.const _).pair LiftsOn.id.fst))
        (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)

theorem tested_tally (c : Calm s G) (i : Beat)
    (pv : Padded v) (tv : i.1 = 0 → TestIn s 0 v) :
    b.tested s G i ((T.tally cap f).jump i) ((T.tally cap f).pay i) v =
      settle b cap (fun d m => f d m * T.tested s G d m (i - b.cue m) v) := by
  simp only [tested, retone, Book.tested, h.omega_tally hf i pv]
  by_cases g : i.1 = 0
  · simp only [ite_eq_left g, h.counter_tally hf c i (tv g), mul_add, settle_add]
  · simp only [ite_eq_right g, add_zero]

theorem cellwise_tested [IntegrationTheory] (c : Calm s G) (i : Beat)
    (pv : Padded v) (tv : i.1 = 0 → TestIn s 0 v) :
    Cellwise b cap (fun d m => f d m * T.tested s G d m (i - b.cue m) v) := by
  simp only [tested, retone]
  exact fun d hd => (hf d hd).mul ((Book.rules h.stage h.book).liftsOn_tested c
    (.const _) (h.rows_jump i d hd _) (h.rows_pay i d hd _) (LiftsOn.id.snd.post pv.lifts)
    (fun m _ => (h.harvest d hd).jump m _) (fun _ _ => pv) (fun _ _ => tv))

end Tree.Ticket

/-! ## Pure readings from sandbox -/

variable {m : Ink b.Wave} {i : Beat}

omit [Finite σ] in
theorem Proportional.tested [RoundKit] [GenericTheory]
    {T T' : Tree σ b} {d z}
    (h : Proportional s T T' d m i z) (G : Rest)
    (pj : Padded (T.jump d m i)) (pv : Padded v) :
    T'.tested s G d m i v = z * T.tested s G d m i v := by
  have ep : T'.pay d m i = z • T.pay d m i := funext h.pay
  rw [Tree.tested, Tree.tested, h.jump, ep, b.tested_smul s G _ _ pj pv]

omit [Finite σ] in
theorem Proportional.of_join {T T' T'' : Tree σ b} {d z}
    (h : Proportional s T T'' d m i z) (h' : Proportional s T' T'' d m i 1) :
    Proportional s T T' d m i z where
  read x hx := by rw [← h.read x hx, h'.read x hx, one_mul]
  g e := by rw [← h.g, h'.g, one_smul]
  sec := by rw [← h.sec, h'.sec, one_mul]

omit [Request] [Design] [Forecast] [Finite σ] in
theorem Scale.waves_prod (k : Scale b) :
    k.prod (waves (σ := σ) b m) m = (m.map k.strike).prod := by
  unfold prod
  rw [Finset.prod_eq_one, mul_one]
  intro a _
  by_cases g : ∀ w, a ≠ .wave w
  · rw [show Degree.grade (waves (σ := σ) b m) a = 0 from
      waves_support b m (fun _ h => g _ (Sum.inl.inj h)), pow_zero]
  push Not at g
  obtain ⟨_, rfl⟩ := g
  simp [token]

namespace Prism.Valid
variable {π : Prism s b} [ColdTheory]

theorem pure_strikes (h : π.Valid) (hr : r.Valid s w)
    (dc : ∀ a i, r.strike a i ≠ 0 → i = 0)
    (hm : m.card ≤ s.shelves) (i : Beat) :
    Proportional s (π.brew (sandbox b)) (π.brew r) (waves b m) m i
      (m.map (fun a => r.strike a 0)).prod := by
  let d : Degree Empty := waves b m
  have hd : d.size ≤ s.shelves := by simpa [d]
  let k : Scale b := ⟨fun a => r.strike a 0, 0, 0, 0, 0⟩
  let l : Scale b := ⟨fun _ => 1, 0, 0, 0, 0⟩
  have hk := (h.standard.natural d m i hd).scale k
    ((LiftsOn.id.pair (LiftsOn.const 0)).post hr.lifts_strike)
  have hl := ((h.sound hr).natural d m i hd).scale l (.const 1)
  have e : k.act (sandbox b) = l.act r := by
    apply Row.ext
    · funext a j
      simp only [k, l, Scale.act, sandbox, Pi.smul_apply, smul_eq_mul, one_mul]
      split
      · subst j; rw [mul_one]
      · rw [mul_zero]; exact (not_not.mp (mt (dc a j) ‹_›)).symm
    all_goals simp [k, l, Scale.act]
  rw [e, Scale.waves_prod] at hk
  rw [Scale.waves_prod, show (m.map l.strike).prod = 1 by simp [l]] at hl
  exact hk.of_join hl

end Prism.Valid

/-! ## Sandbox symmetries -/

open scoped ComplexConjugate

omit [Request] [Design] [Forecast] in
theorem standard_bar (b : Book) : (sandbox b).conjugate = sandbox b := by
  simp [Row.conjugate, sandbox, apply_ite (starRingEnd KC), bar_zero]
  exact ⟨rfl,rfl⟩

omit [Request] [Design] [Forecast] in
theorem standard_rev (b : Book) : (sandbox b).rev = sandbox b := by
  simp [Row.rev, sandbox, revF_zero]
  exact ⟨rfl,rfl⟩

omit [Request] [Design] [Forecast] [Finite σ] in
theorem waves_flip_eq (m : Ink b.Wave) :
    waves (σ := σ) b m.flip = waves b m := by
  simp [waves, Ink.flip]

abbrev Prism.splash (π : Prism s b) (m : Ink b.Wave) :=
  (π.brew (sandbox b)).jump (waves b m) m 0

namespace Prism.Valid
variable {π : Prism s b} [ColdTheory] (h : π.Valid) (hm : m.card ≤ s.shelves)
include h hm

private theorem reflected :
    Mirror s (π.brew (sandbox b)) (π.brew (sandbox b)) (waves b m) (waves b m) m 0 := by
  simpa only [standard_bar] using
    (h.standard.natural (waves b m) m 0 (by rwa [waves_size])).conjugate

private theorem reversed :
    Cold.Reversal s (π.brew (sandbox b)) (π.brew (sandbox b)) (waves b m) m 0 := by
  simpa only [standard_rev] using
    (h.standard.natural (waves b m) m 0 (by rwa [waves_size])).reverse

theorem splash_flip : π.splash m.flip = conjR (π.splash m) := by
  rw [splash, waves_flip_eq]
  simpa only [neg_zero] using (h.reflected hm).jump

theorem splash_rev : π.splash m.flip = revR (π.splash m) := by
  rw [splash, waves_flip_eq]
  simpa only [neg_zero] using (h.reversed hm).jump

theorem payment_flip (a) : π.payment m.flip a = conj (π.payment m (-a.1,a.2)) := by
  rw [payment, payment, waves_flip_eq]
  simpa only [neg_zero, neg_neg] using (h.reflected hm).pay (-a.1,a.2)

theorem payment_rev (a) : π.payment m.flip a = π.payment m (-a.1,a.2) := by
  rw [payment, payment, waves_flip_eq]
  simpa only [neg_zero, neg_neg] using (h.reversed hm).pay (-a.1,a.2)

theorem payment_conj (a) : conj (π.payment m a) = π.payment m a := by
  simpa only [neg_neg] using (h.payment_flip hm (-a.1,a.2)).symm.trans (h.payment_rev hm _)

theorem action_conj : conj (π.action m) = π.action m := by
  rw [action, map_div₀, map_natCast, map_multiset_sum, Multiset.map_map,
    show (conj : KC →+* KC) ∘ π.payment m = π.payment m from funext (h.payment_conj hm)]

theorem splash_pad : Pad s.bandN (π.splash m) :=
  (h.standard_harvest hm).jump m 0

omit h hm [ColdTheory] in
theorem tested_eq (v) :
    π.tested m v = b.tested s π.G (b.cue m) (π.splash m) (π.payment m) v := by
  rw [tested, Tree.tested, tone, zero_add]; rfl

variable [ModeTheory] [Test] [GenericTheory] [RoundKit]

theorem tested_flip (pv : Padded v) (tv : (b.cue m).1 = 0 → TestIn s 0 v) :
    π.tested m.flip (conjR v) = conj (π.tested m v) := by
  rw [tested_eq, tested_eq, h.splash_flip hm, h.book.cue_flip h.stage,
    show π.payment m.flip = (fun a => (fun a => conj (π.payment m a)) (-a.1,a.2)) from
      funext (h.payment_flip hm)]
  rw [b.tested_turn _ _ _ (fun a => conj (π.payment m a))]
  exact (Book.rules h.stage h.book).tested_conj h.pilot _ (h.splash_pad hm).padded pv tv

theorem tested_rev (pv : Padded v) (tv : (b.cue m).1 = 0 → TestIn s 0 v) :
    π.tested m.flip (revR v) = π.tested m v := by
  rw [tested_eq, tested_eq, h.splash_rev hm, h.book.cue_flip h.stage,
    show π.payment m.flip = (fun a => π.payment m (-a.1,a.2)) from
      funext (h.payment_rev hm)]
  rw [b.tested_turn _ _ _ (π.payment m)]
  exact (Book.rules h.stage h.book).tested_rev h.pilot _ (h.splash_pad hm).padded pv tv

end Prism.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
