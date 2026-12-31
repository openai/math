module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.StudioCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Helpers

/-!
# Wave price premium for studios

All seeds require a wave stamp, hence so do all the WKB solves and
all terms of the correction to bare Einstein density.

Further: if at wave stamps there's an extra price margin `v`, all
seeds are better by `v`. Comparison with the empty WKB calculation
then yields improvement by `v` on solutions and corrections.

To get strict gain also on increments, we use width in an auxiliary
variable. Interpolate preserving domain prices on the entire
auxiliary family and joint width on both input and output. Thus
price gains for values go over to price gains for differences (at
cost a width).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
noncomputable section

open ZoomCalc
open scoped Classical

variable [Zoom] {s : Studio} {σ : Type} [Finite σ] {t : s.Take σ}
variable {p : MI (s.Tag σ) → ℝ} {v : ℝ}

theorem noWave [RawTheory] (ws : s.Works) (ht : t.Fine)
    {d} (hd : d.size ≤ s.cap) (hz : s.count s.wave d = 0) :
    (∀ a, t.y a d = 0) ∧ t.corr d = 0 := by
  obtain ⟨F,sess⟩ := ws.solo σ t.sky
  have rd := sess.ready_solo ht
  let b : Seat Unit Empty := ((),0)
  have hs m (hm : m ≤ d) : ∀ a, t.seed a m = 0 :=
    ws.seed_no_wave ht (s.down_domain.mem hd hm)
      (Nat.eq_zero_of_le_zero ((s.count_mono _ hm).trans_eq hz))
  have hD := sess.mem_iff.mpr hd
  refine ⟨rd.solve_eq_zero hD (b := b) hs, ?_⟩
  exact congrArg (freeze · 0) (rd.corr_eq_zero hD (b := b) (fun m hm => hs m hm.le))

/-- Boost the seed estimate. Input metric may be discarded for this
argument: even if it itself contains wave stamps, the seed doesn't
depend on it. -/
theorem seed_bonus [RawTheory] (ws : s.Works) (ht : t.Fine)
    (pay : t.Paid p) (hv : s.Premium p v) (a) :
    s.Pays p (v + s.w) (t.seed a) := by
  rcases le_total v 0 with hv0 | hv0
  · exact fun _ hd hn => (ws.seed_pays ht pay a hd hn).mono (by linarith only [hv0])
  let n := s.count (σ := σ) s.wave
  let q d := p d + n d * v
  let u : s.Take σ := { t with g := Series.single 0 (t.g 0) }
  have g0 : u.g 0 = t.g 0 := Series.single_same ..
  have g {d} (hn : d ≠ 0) : u.g d = 0 := Series.single_ne hn _
  have hu : u.Fine := {
    head := g0.trans ht.head
    g_uniform := by
      intro d hd
      by_cases h : d = 0
      · subst d; rw [g0]; exact ht.g_uniform hd
      rw [g h]; exact RawTheory.of_const 0
    g_bounded := by
      intro d hd
      by_cases h : d = 0
      · subst d; rw [g0]; exact ht.g_bounded hd
      rw [g h]; exact ⟨0, Price.zero⟩
    f_uniform := ht.f_uniform
    f_bounded := ht.f_bounded }
  have paid : u.Paid q := {
    budget := {
      add := by
        intro d e hd hn hn'
        simp only [q, n, count_add, Nat.cast_add, add_mul]
        rw [add_add_add_comm (p d)]
        exact add_le_add_left (pay.budget.add hd hn hn') _
      wave := by
        intro i hi
        simp only [q, n, count_basis_inr, ite_eq_left hi, Nat.cast_one, one_mul]
        linarith only [hv hi] }
    g := by
      intro d _ hn
      rw [g hn]; exact Price.zero
    f := by
      intro i
      simp only [q, n, count_basis_inr, ite_eq_right (ws.not_wave i), Nat.cast_zero, zero_mul, add_zero]
      exact pay.f i }
  intro d hd hn
  rcases (n d).eq_zero_or_pos with hz|hz
  · rw [ws.seed_no_wave ht hd hz a]
    exact Price.zero
  · apply (ws.seed_pays hu paid a hd hn).mono
    have hz' : 1 ≤ (n d : ℝ) := by exact_mod_cast hz
    dsimp only [q]
    linarith only [le_mul_of_one_le_left hv0 hz']

theorem bonusProof [RawTheory] [Logic.Theory]
    (ws : s.Works) (ht : t.Fine)
    (pay : t.Paid p) (hv : s.Premium p v) :
    (∀ a, s.Pays p v (t.y a)) ∧
    s.Pays p (s.fee - 500*s.w + v) t.corr := by
  obtain ⟨F,sess⟩ := ws.solo σ t.sky
  have rd := sess.ready_solo ht
  let b : Seat Unit Empty := ((),0)
  have rd' : Logic.Ready F (fun _ => t.loom) (fun _ => t.meter) (fun _ => 0) :=
    ⟨rd.works, rd.ground, rd.works.thread_zero⟩
  have funds := ws.funds ht pay sess.degrees sess.w rd.works b
  have hseed : Logic.Weighed F b (s.tariff p) v (t.seed - 0) := by
    rw [sub_zero]
    intro d hd hn a
    apply (rd.works.contracts b a).of_pay
    rw [sess.w, add_assoc]
    exact seed_bonus ws ht pay hv a hd hn
  have res := rd.correct.lip rd' funds {funds with weighed := rd.works.weighed_zero}
    (by rw [sub_self]; exact Price.zero)
    (by rw [sub_self]; exact fun _ _ _ => Price.zero) hseed
  constructor
  · intro a d hd hn
    have h := res.solve a hd hn
    rw [Series.sub_apply, rd'.solve_eq_zero (b := b) (sess.mem_iff.mpr hd)
      (fun _ _ _ => rfl), sub_zero] at h
    exact h
  · intro d hd hn
    have h := res.corr hd hn
    rw [sess.w, Series.sub_apply, rd'.corr_eq_zero (b := b) (sess.mem_iff.mpr hd)
      (fun _ _ _ => rfl), sub_zero] at h
    exact fun x => h.apply (0,x)

/-! ## A bounded parameter

Use `z/(I+z)` to get a globally bounded analytic parameter for
interpolation, on the real spectator. Width zero is enough.
-/

abbrev Pnt := Perch Unit

def kappa (z : K) : KC := z * (KC.I + z)⁻¹

theorem denom_low (z : K) : Low 0 (KC.I + z) := fun h =>
  ExactPrice.one.low (show High 0 (1 : K) by simpa using h.im)

theorem kappa_uniform [ArcTheory] {w : ℝ} (hw : 0 ≤ w) :
    UniformZ w (fun x : Pnt => kappa (x.1 ())) where
  lifts := by
    use fun p => ↑(p.1 ()) * (rep KC.I + ↑(p.1 ()))⁻¹
    intro _ _ _ h
    have hy := (h.fst.apply ()).ofK
    exact hy.mul (((Reads.rep _).add hy).inv (denom_low _).ne_zero)
  hol x := by
    intro g hg hm
    have hy := (hg.fst.apply ()).ofK
    apply hy.mul (((Arc.const KC.I).add hy).inv_of_price_sub _ (denom_low _))
    intro t ht
    have hd : High w (g t - g 0) := by
      simpa only [sub_sub_sub_cancel_right]
        using (mem_disc.mp (hm ht)).sub (mem_disc.mp (hm zero_mem_delta))
    rw [add_sub_add_left_eq_sub, ← KC.ofK_sub]
    exact ((hd.fst.apply ()).price.mono hw).ofK

theorem kappa_price (z : K) : Price 0 (kappa z) := by
  rw [kappa]
  conv => rhs; lhs; rw [← add_sub_cancel_left KC.I (z : KC)]
  rw [sub_mul, mul_inv_cancel₀ (denom_low z).ne_zero]
  exact Price.one.sub (by simpa using ExactPrice.I.price.mul (denom_low z).inv)

theorem kappa_paid {e : ℝ} (he : 0 ≤ e) : ExactPrice e (kappa (mon e)) := by
  have h := (ExactPrice.mon e).ofK
  have hd : ExactPrice 0 (KC.I + mon e) :=
    ⟨ExactPrice.I.price.add (h.price.mono he), denom_low _⟩
  simpa [kappa] using h.mul hd.inv

variable {e : ℝ}

def mix (e : ℝ) (z : K) : KC :=
  kappa z * (kappa (mon e))⁻¹

theorem mix_zero (e) : mix e 0 = 0 := by simp [mix, kappa]

theorem mix_mon (he : 0 ≤ e) : mix e (mon e) = 1 :=
  mul_inv_cancel₀ (kappa_paid he).ne_zero

theorem mix_price (he : 0 ≤ e) (z) : Price (-e) (mix e z) := by
  simpa [mix] using (kappa_price z).mul (kappa_paid he).low.inv

theorem mix_uniform [ArcTheory] [RawTheory] {w : ℝ} (hw : 0 ≤ w) (e) :
    UniformZ w (fun x : Pnt => mix e (x.1 ())) :=
  RawTheory.mul (kappa_uniform hw) (RawTheory.of_const _)

/-! ## Interpolation -/

def interp (t t' : s.Take σ) (e : ℝ) : s.Scene σ Unit Unit :=
  ⟨fun i => {
    sky := t.sky
    g := ⟨fun d => t'.g d + mix e (i.2 ()) • (t.g d - t'.g d)⟩
    f j := t'.f j + mix e (i.2 ()) • (t.f j - t'.f j) }⟩

variable {t' : s.Take σ}

section
omit [Finite σ]

theorem same {r r' : s.Take σ} (hs : r.sky = r'.sky) (hg : ∀ d, r.g d = r'.g d)
    (hf : ∀ i, r.f i = r'.f i) : r = r' := by
  cases r; cases r'
  exact congr (congrArg₂ _ hs (Series.ext hg)) (funext hf)

theorem interp_zero (hs : t.sky = t'.sky) :
    interp t t' e ((),0) = t' := by
  apply same
  · exact hs
  · intro d
    change _ + mix e 0 • _ = _
    rw [mix_zero, zero_smul, add_zero]
  · intro j
    change _ + mix e 0 • _ = _
    rw [mix_zero, zero_smul, add_zero]

theorem interp_mon (he : 0 ≤ e) :
    interp t t' e ((), fun _ => mon e) = t := by
  apply same
  · rfl
  · intro d
    change _ + mix e (mon e) • _ = _
    rw [mix_mon he, one_smul, add_sub_cancel]
  · intro j
    change _ + mix e (mon e) • _ = _
    rw [mix_mon he, one_smul, add_sub_cancel]

end

theorem interp_paid (pay' : t'.Paid p) (shift : t.Shift t' p e) (he : 0 ≤ e)
    (i) : (interp t t' e i).Paid p where
  budget := pay'.budget
  g hd hn := (pay'.g hd hn).add <|
    ((mix_price he (i.2 ())).smul (shift.g hd hn)).mono (by linarith only)
  f j := (pay'.f j).add <|
    ((mix_price he (i.2 ())).smul (shift.f j)).mono (by linarith only)

theorem interp_fine [ArcTheory] [RawTheory] (ws : s.Specs)
    (ht : t.Fine) (ht' : t'.Fine) (pay' : t'.Paid p)
    (shift : t.Shift t' p e) (he : 0 ≤ e) :
    (interp t t' e).Fine := by
  have head i : (interp t t' e i).g 0 = s.venue t.sky := by
    change t'.g 0 + _ • (t.g 0 - t'.g 0) = _
    rw [ht'.head, ht.head, shift.sky, sub_self, smul_zero, add_zero]
  have paid := interp_paid pay' shift he
  have mixU := mix_uniform ws.room_nonneg e
  exact {
    head := head
    g_uniform := by
      intro d hd _
      refine (uniform_inert (ht'.g_uniform hd)).add ?_
      have h := ht.g_uniform hd |>.sub (ht'.g_uniform hd)
      exact RawTheory.uniform_matrix.mpr fun i j =>
        mixU.mul (uniform_inert (RawTheory.uniform_matrix.mp h i j))
    f_uniform := fun j _ =>
      (uniform_inert (ht'.f_uniform j)).add
        (mixU.mul (uniform_inert ((ht.f_uniform j).sub (ht'.f_uniform j))))
    g_bounded := by
      intro d hd
      by_cases hn : d = 0
      · subst d
        simp only [head]
        exact ⟨_, fun _ => ws.venue_price _⟩
      exact ⟨_, fun i => (paid i).g hd hn⟩
    f_bounded := fun j => ⟨_, fun i => (paid i).f j⟩ }

variable [ArcTheory]

theorem schwarz {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] {q w : ℝ} {f : X → KM} {x x' : X}
    (he : w < e) (uf : UniformZ w f) (hq : Price q f) (hx : Price e (x-x')) :
    Price (q + e - w) (f x - f x') :=
  (uf.hol x').price_sub_disc (fun y _ => hq.apply y) (hx.high he) mem_disc_self hx

variable [RawTheory] [Logic.Theory]

theorem lipProof (ws : s.Works) (ht : t.Fine) (ht' : t'.Fine)
    (pay : t.Paid p) (pay' : t'.Paid p)
    (shift : t.Shift t' p e) (hv : s.Premium p v) :
    (∀ a, s.Pays p (v + e - s.w) (t.y a - t'.y a)) ∧
    s.Pays p (s.fee - 500*s.w + v + e - s.w) (t.corr - t'.corr) := by
  rcases le_or_gt e s.w with he | he
  · have h := bonusProof ws ht pay hv
    have h' := bonusProof ws ht' pay' hv
    exact ⟨fun a _ hd hn =>
        ((h.1 a hd hn).sub (h'.1 a hd hn)).mono (by linarith only [he]),
      fun _ hd hn => ((h.2 hd hn).sub (h'.2 hd hn)).mono (by linarith only [he])⟩
  have he0 := (ws.w_pos.trans he).le
  have fine := interp_fine ws.toSpecs ht ht' pay' shift he0
  have value i :=
    bonusProof ws (fine.at_seat i) (interp_paid pay' shift he0 i) hv
  have jt := ws.joint fine (by
    change Mild (fun _ => t.sky)
    exact fun _ j => ⟨t.sky j,0,Price.zero, fun _ => by simp⟩)
  have ep (x : K4) : Price e (((fun _ : Unit => mon e), x) - ((0 : Unit → K), x)) :=
    Price.pair (by rw [sub_zero]; exact fun _ => Price.mon _) (by rw [sub_self]; exact Price.zero)
  constructor
  · intro a d hd hn z
    have h := schwarz he (jt.y hd a ())
      (fun z => ((value _).1 a hd hn).apply (z.1,z.2.2))
      (x := (z.1,(fun _ : Unit => mon e),z.2)) (x' := (z.1,0,z.2))
      (Price.pair (show Price e (z.1 - z.1) by rw [sub_self]; exact Price.zero) (ep z.2))
    simp only [interp_mon he0, interp_zero shift.sky] at h
    exact h.mono (by linarith only)
  · intro d hd hn x
    have h := schwarz he (jt.corr hd ())
      (fun z => ((value _).2 hd hn).apply z.2) (ep x)
    simp only [interp_mon he0, interp_zero shift.sky] at h
    exact h.mono (by linarith only)

omit [Zoom] in
public theorem provideBonus : BonusTheory where
  no_wave := fun ws => fun ht => fun hd hz => noWave ws ht hd hz
  bonus := fun ws => fun ht => fun pay hv => bonusProof ws ht pay hv
  bonus_lip := fun ws => fun ht ht' => fun pay pay' hs hv => lipProof ws ht ht' pay pay' hs hv

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Studio.provideBonus

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
