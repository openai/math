module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pantry
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra


open OAI.Analysis.AsymptoticField GaugeSpace
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.NonlinearStack.Pantry.OK

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

open MovingDomain
open scoped FastCol
open Real (exp)

variable {w : World I} {l : Pantry w} (h : l.OK)
variable {a b : ℤ} {P : ℝ} {f g : w.Sym}
include h

section

theorem place {p} : p ∈ l.ledger.dom ↔ p ∈ w.S := by rw [h.dom]

theorem slice_place {t} (ht : t ∈ w.U) :
    (l.ledger.slice t).dom = w.W ×ˢ univ :=
  Set.ext fun z => (h.place (p := (t, z))).trans (and_iff_right ht)

theorem sky_place {s} (hs : s ∈ l.stars) :
    s.dom = w.W ×ˢ univ :=
  (h.epoch.dom hs).trans (h.slice_place h.world.start)

theorem time_place {t} : t ∈ l.ledger.clock.dom ↔ t ∈ w.U := by
  obtain ⟨x, hx⟩ := h.world.ne
  have e := (h.place (p := (t, x, 0)))
  rw [h.epoch.mk_mem, h.slice_place h.world.start] at e
  simpa [hx] using e

theorem weight_order (c d : ℤ) (hd : d ≤ b) (hc : c + d ≤ a + b) {t} (ht : t ∈ w.U) :
    l.weight c d t ≤ l.weight a b t := by
  simp only [weight, q, mul_add, ← add_assoc, ← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (h.nonneg t ht))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) h.q0)

theorem weight_bound (a b : ℤ) : ∃ C, ∀ t ∈ w.U, |l.weight a b t| ≤ C := by
  refine ⟨|(a : ℝ)| * l.r w.start + |(b : ℝ)| * l.q w.start, fun t ht => ?_⟩
  have hi := h.retarded t ht _ left_mem_uIcc
  have hn := h.nonneg t ht
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hn]
    gcongr
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ l.q t from add_nonneg hn h.q0)]
    unfold q
    gcongr

/-- Day prices already imply global Filing, since symbols give NI and
retardation bounds the prices. -/
theorem ball (hm : l.tame f)
    (hl : ∀ s ∈ l.stars, Lit s (fun x => f (w.here x)))
    (hd : ∀ t ∈ w.U, MovingDomain.LineExtensionBound (l.ledger.day t)
      (fun x => f (w.here x)) (l.price a b P t)) :
    l.Ball a b f P := by
  obtain ⟨C, hC⟩ := h.weight_bound a b
  refine ⟨⟨hm, hl, (LineExtensionBound.of_days h.epoch.ok
    (Real.exp_pos (P - -C)).le ?_ ?_).filed⟩, hd⟩
  · rw [h.dom]
    exact (h.world.reg f).ni
  · intro t ht
    have htu := h.time_place.mp ht
    exact (hd t htu).mono (Real.exp_le_exp.mpr
      (sub_le_sub le_rfl (abs_le.mp (hC t htu)).1))

theorem ball_rep (hm : l.tame f) {u : Pt I → 𝓡}
    (e : EqOn (fun x => f (w.here x)) u w.S)
    (hl : ∀ s ∈ l.stars, Lit s u)
    (hd : ∀ t ∈ w.U, MovingDomain.LineExtensionBound (l.ledger.day t) u (l.price a b P t)) :
    l.Ball a b f P :=
  h.ball hm
    (fun s hs => (hl s hs).congr (h.epoch.stable hs)
      (fun _ hx => e (h.place.mp ((h.epoch.fit hs).sub hx))))
    (fun t ht => (hd t ht).congr (fun _ hx => e (h.place.mp hx.1)))

theorem add (hf : l.Ball a b f P) (hg : l.Ball a b g P) : l.Ball a b (f + g) P :=
  h.ball (h.tame.add hf.tame hg.tame)
    (fun s hs => (hf.lit s hs).add (hg.lit s hs))
    (fun t ht => (hf.day t ht).add_same (hg.day t ht))

theorem mul {c d Q} (hf : l.Ball a b f P) (hg : l.Ball c d g Q) :
    l.Ball (a + c) (b + d) (f * g) (P + Q) := by
  refine h.ball (h.tame.mul hf.tame hg.tame)
    (fun s hs => (hf.lit s hs).mul (hg.lit s hs)) ?_
  intro t ht
  refine ((hf.day t ht).mul (hg.day t ht)).mono (le_of_eq ?_)
  simp only [price, weight, Int.cast_add, ← Real.exp_add]
  congr 1
  ring

theorem const {c} (hc : ∀ t ∈ w.U, ‖c‖ ≤ l.price a b P t) :
    l.Ball a b (A.const c) P :=
  h.ball (h.tame.const c) (fun _ _ => .const c)
    (fun t ht => (LineExtensionBound.const _ c).mono (hc t ht))

theorem const_unweighted {c} (hc : ‖c‖ ≤ exp P) : l.Ball 0 0 (A.const c) P :=
  h.const (fun _ _ => by simpa [price, weight])

theorem smul {c : 𝓡} {Q} (hc : ‖c‖ ≤ exp Q) (hf : l.Ball a b f P) :
    l.Ball a b (c • f) (Q + P) := by
  change l.Ball a b (A.const c * f) _
  simpa using h.mul (h.const_unweighted hc) hf

omit h in
theorem adjust {c d Q} (hf : l.Ball a b f P)
    (he : ∀ t ∈ w.U, P - l.weight a b t ≤ Q - l.weight c d t) :
    l.Ball c d f Q :=
  ⟨hf.toReady, fun t ht => (hf.day t ht).mono (Real.exp_le_exp.mpr (he t ht))⟩

/-- Validating the choice of stock — ball algebra proved above
lets us package the desired gauge here. -/
theorem test : (l.stock.test a b).B f P ↔ l.Ball a b f P := by
  let g : Gauge w.Sym := {
    B := l.Ball a b
    zero := by
      rw [← map_zero A.const]
      exact h.const (fun _ _ => by rw [norm_zero]; exact (Real.exp_pos _).le)
    add := h.add
    neg hf := by
      simpa using h.smul (show ‖(-1 : 𝓡)‖ ≤ exp 0 by simp) hf
    mono hf hp := adjust hf (fun _ _ => sub_le_sub hp le_rfl)
  }
  have e : (l.stock.test a b).B = l.Ball a b := by
    rw [stock]
    exact Classical.epsilon_spec (p := fun g : Gauge w.Sym => g.B = l.Ball a b) ⟨g, rfl⟩
  rw [e]

theorem finite (a b) : l.Ready f ↔ ∃ P, (l.stock.test a b).B f P := by
  refine ⟨fun hf => ?_, fun ⟨_, hf⟩ => (h.test.mp hf).toReady⟩
  obtain ⟨C, hC⟩ := h.weight_bound a b
  obtain ⟨A, hA⟩ := hf.filed
  refine ⟨A + C, h.test.mpr ⟨hf, fun t ht => (hA.day t).mono ?_⟩⟩
  exact (Real.add_one_le_exp A |>.trans' (le_add_of_nonneg_right zero_le_one)).trans
    (Real.exp_le_exp.mpr (le_sub_iff_add_le.mpr
      (add_le_add le_rfl (abs_le.mp (hC t ht)).2)))

open Filter Topology

theorem close {u : ℕ → w.Sym} {v : ℕ → ℝ}
    (hb : ∀ n, (l.stock.test a b).B (u n) (v n))
    (hu : Tendsto u atTop (𝓝 f)) (hv : Tendsto v atTop (𝓝 P)) :
    (l.stock.test a b).B f P := by
  have hb' n := h.test.mp (hb n)
  have ht (S : Set (Pt I)) : TendstoUniformlyOn
      (fun n x => u n (w.here x)) (fun x => f (w.here x)) atTop S := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn x _
    rw [dist_comm, dist_eq_norm]
    exact ((u n - f).norm_apply_le _).trans_lt (by rwa [← dist_eq_norm])
  refine h.test.mpr (h.ball
    (h.tame.closed.mem_of_tendsto hu (.of_forall (fun n => (hb' n).tame)))
    (fun s hs => Lit.closed (h.epoch.stable hs) (fun n => (hb' n).lit s hs) (ht _))
    ?_)
  intro t hm
  exact LineExtensionBound.close (b := fun n => l.price a b (v n) t)
    (.of_forall (fun n => (hb' n).day t hm)) (ht _) (hv.sub_const _).rexp

theorem stockOK : (Stock.OK l.stock) where
  radial {a b x r} hx := by
    obtain ⟨v, _, hv, ht⟩ := exists_seq_strictAnti_tendsto r
    exact h.close (fun n => hx _ (hv n)) tendsto_const_nhds ht
  closed _ _ _ := IsSeqClosed.isClosed (fun _ _ hu ht => h.close hu ht tendsto_const_nhds)
  smul _ _ _ _ _ _ hc hf := h.test.mpr (h.smul hc (h.test.mp hf))
  one := by
    rw [← map_one A.const]
    exact h.test.mpr (h.const_unweighted (by simp))
  mul _ _ _ _ _ _ _ _ hf hg := h.test.mpr (h.mul (h.test.mp hf) (h.test.mp hg))
  weaken _ _ _ _ _ _ hf hd hc := h.test.mpr (adjust (h.test.mp hf)
    (fun _ ht => sub_le_sub le_rfl (h.weight_order _ _ hd hc ht)))
  compare a b c d := by
    obtain ⟨C, hC⟩ := h.weight_bound a b
    obtain ⟨D, hD⟩ := h.weight_bound c d
    refine ⟨C + D, fun _ P hf => h.test.mpr (adjust (h.test.mp hf) (fun t ht => ?_))⟩
    linarith only [(abs_le.mp (hC t ht)).1, (abs_le.mp (hD t ht)).2]
  bound _ _ hf := by
    refine h.world.norm_le.mpr fun x hx => ?_
    simpa [price, weight] using ((h.test.mp hf).day _ hx.1).bound
      (h.epoch.ok.day_mem (h.place.mpr hx))

theorem nice {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    {u : Pt I → E} (hf : MovingDomain.HasLineExtensionBound l.ledger u)
      (hl : w.Loops u) : w.Nice u := by
  obtain ⟨C, hf⟩ := hf
  refine ⟨by rw [← h.dom]; exact hf.reg h.epoch.ok.sheet, hl, C, fun x hx => ?_⟩
  exact (hf.cjet_ledger h.epoch.ok (h.place.mpr hx)).mono_set
    (fun v hv => ⟨hv.1.trans (h.span x.1 hx.1), h.cap x.1 hx.1 _ hv.2⟩)

/-! ## Temporal estimates -/

theorem cap_time {t} (ht : t ∈ w.U) : l.ledger.clock.span t ≤ 1 :=
  h.epoch.ok.clock.span_le_of_diam (h.time_place.mpr ht)
    (fun _ hs => um_trans' (h.world.span _ (h.time_place.mp hs)) (h.world.span _ ht))

theorem of_dt {t} (ht : t ∈ w.U) {R : ℝ}
    (hf : MovingDomain.HasLineExtensionBound l.ledger (fun x => f (w.here x)))
    (hd : MovingDomain.LineExtensionBound (l.ledger.day t) (fun x => A.dt f (w.here x)) R)
    (hv : ∀ x ∈ (l.ledger.day t).dom, ‖f (w.here x)‖ ≤ R) :
    MovingDomain.LineExtensionBound (l.ledger.day t) (fun x => f (w.here x)) R :=
  (hf.day t).day_of_dot h.epoch.ok (h.time_place.mpr ht)
    (hd.congr (fun _ hx => (h.world.dt f (h.place.mp hx.1)).symm)) hv
    (mul_le_of_le_one_left hd.nonneg (h.cap_time ht))

/-- For already admissible, static data: supremum test suffices.
Replace the day test by values and temporal derivative. -/
theorem static (hf : l.Ready f) (hst : A.start f = f) (hp : ‖f‖ ≤ exp P) :
    (l.stock.test 0 0).B f P := by
  have he : A.dt f = 0 := by rw [← hst, A.dt_start]
  refine h.test.mpr ⟨hf, fun t ht => ?_⟩
  simp only [price, weight, Int.cast_zero, zero_mul, add_zero, sub_zero]
  refine h.of_dt ht hf.filed ?_ (fun x _ => (f.norm_apply_le _).trans hp)
  rw [he]
  exact (LineExtensionBound.const _ 0).mono
    (by rw [norm_zero]; exact (Real.exp_pos _).le)

theorem price_retarded (hab : 0 ≤ a + b) {t s} (ht : t ∈ w.U) (hs : s ∈ uIcc w.start t) :
    l.price a b P s ≤ l.price a b P t := by
  refine Real.exp_le_exp.mpr (sub_le_sub le_rfl ?_)
  simp only [weight, q, mul_add, ← add_assoc, ← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.retarded t ht s hs) (by exact_mod_cast hab)) le_rfl

theorem ready_rep (ht : l.tame f) {u : Pt I → 𝓡}
    (e : EqOn (fun x => f (w.here x)) u w.S)
    (hu : MovingDomain.HasLineExtensionBound l.ledger u ∧ ∀ s ∈ l.stars, Lit s u) :
    l.Ready f where
  tame := ht
  lit s hs := (hu.2 s hs).congr (h.epoch.stable hs)
    (fun _ hx => e (h.place.mp ((h.epoch.fit hs).sub hx)))
  filed := hu.1.congr (fun _ hx => e (h.place.mp hx))

theorem prim [EpochAPI] (a b) (hab : 0 ≤ a + b) :
    (l.stock.test a b).Cost (l.stock.test a b) A.prim 0 := by
  intro f P hf
  replace hf := h.test.mp hf
  have hr := h.ready_rep (h.tame.prim hf.tame) (fun _ hx => h.world.prim f hx)
    (h.epoch.prim_start hf.filed hf.lit)
  rw [add_zero, h.test]
  refine ⟨hr, fun t ht => h.of_dt ht hr.filed (by rw [A.dt_prim]; exact hf.day _ ht) ?_⟩
  -- The integral for a day-neighbor of t only uses earlier or same-day values.
  intro x hx
  have hw := h.place.mp hx.1
  have hi := h.world.ord.uIcc_subset h.world.start hw.1
  have hz {s} (hs : s ∈ uIcc w.start x.1) : (s, x.2) ∈ w.S :=
    ⟨hi hs, hw.2⟩
  have hv : ∀ s ∈ uIcc w.start x.1, ‖f (w.here (s, x.2))‖ ≤ l.price a b P t := by
    intro s hs
    have hm := h.place.mpr (hz hs)
    rcases uIcc_subset_uIcc_union_uIcc (b := t) hs with hi' | hi'
    · exact ((hf.day s (hi hs)).bound (h.epoch.ok.day_mem hm)).trans
        (h.price_retarded hab ht hi')
    · exact (hf.day t ht).bound ⟨hm,
        (norm_le_norm_of_abs_le_abs (abs_sub_left_of_mem_uIcc hi')).trans hx.2⟩
  rw [h.world.prim f hw]
  exact norm_intervalIntegral_le_short
    ((h.world.reg f).ni.comp (NearlyInternalOn.id.prod (.const x.2))
    (fun _ hs => hz hs)) (h.world.span _ hw.1) hv

/-! ## Moving static data to and from the ledger -/

omit h
variable {J : ℕ} {m : Banner I J}

theorem banner_ready [EpochAPI] (hh : m.Heading l)
    {u} (hu : m.Nice u) (ht : l.tame (w.printZ u)) :
    l.Ready (w.printZ u) := by
  have h := hh.pantry
  refine h.ready_rep ht (fun _ => hh.fits.printZ hu) (h.epoch.static ?_)
  have hs := h.time_place.mp h.epoch.stop
  have e : (l.ledger.slice l.stop).dom = m.S := by
    rw [h.slice_place hs, hh.W]
    rfl
  obtain ⟨C, hC⟩ := hu.jet
  refine (LineExtensionBound.slice_of_cjet h.epoch.ok h.epoch.stop (le_max_left 0 C)
    (by rw [e]; exact hu.reg) ?_).filed
  rw [e]
  exact fun z hz => ((hC z hz).mono_set (hh.cap _ hs)).mono (le_max_right ..)

theorem banner_slice (hh : m.Heading l) {t} (ht : t ∈ w.U) (hwide : m.Wide l t)
    (hf : MovingDomain.HasLineExtensionBound l.ledger (fun x => f (w.here x))) :
    m.Nice (fun z => f (w.here (t, z))) := by
  have h := hh.pantry
  have mem {z} (hz : z ∈ m.S) : (t, z) ∈ w.S := ⟨ht, (hh.fits.start_mem hz).2⟩
  have hm := h.time_place.mpr ht
  obtain ⟨C, hC⟩ := hf.slice h.epoch.ok hm
  refine ⟨(h.world.reg f).comp ((RegularOn.const t).prod .id) (fun _ => mem), ?_, C, ?_⟩
  · intro k z hz
    simpa [ea, Banner.e] using h.world.loops f k _ (mem hz)
  · exact fun z hz => (hC.cjet_slice h.epoch.ok hm (h.place.mpr (mem hz))).mono_set hwide

end

/-! ## Translate the angular origin -/

theorem shift_day (t) {v : Pt I} (hv : v.1 = 0) (hx : v.2.1 = 0) :
    (l.ledger.day t).sheet.Maps (l.ledger.day t).sheet (fun x => x + v) where
  ni := NearlyInternalOn.id.add (.const _)
  maps := by
    rintro y ⟨hy, ht⟩
    have hm := h.place.mp hy
    refine ⟨h.place.mpr ?_, ?_⟩
    · simpa [hv, hx] using hm
    · simpa [hv]
  dir := by
    intro y d hr
    have e : (l.ledger.day t).sheet.dir (y + v) = (l.ledger.day t).sheet.dir y := by
      simp only [Ledger.sheet, Prod.fst_add, hv, add_zero]
    exact ⟨d, e.symm ▸ hr.dir, fun _ _ => add_right_comm ..⟩

theorem shift_lit {s} (hs : s ∈ l.stars) {v : Pt I} (hv : v.1 = 0) (hx : v.2.1 = 0)
    {u : Pt I → 𝓡} (hu : Lit s u) : Lit s (fun x => u (x + v)) := by
  intro y hy d hd
  have hm : y + v.2 ∈ s.dom := by
    rw [h.sky_place hs] at hy ⊢
    simpa [hx] using hy
  refine (hu hm hd).congr (fun p _ => congrArg u ?_)
  exact Prod.ext (by simp [Sky.line, hv]) (add_right_comm ..)

theorem shift (a b c) : (l.stock.test a b).Cost (l.stock.test a b) (w.shift c) 0 := by
  intro f P hf
  rw [h.test] at hf
  rw [add_zero, h.test]
  have e : EqOn (fun x => w.shift c f (w.here x)) (fun x => f (w.here (x + (0, 0, c)))) w.S :=
    fun x hx => (h.world.shift_apply c f hx).trans (by rcases x with ⟨_, _, _⟩; simp)
  exact h.ball_rep (h.tame.shift c hf.tame) e
    (fun s hs => h.shift_lit hs rfl rfl (hf.lit s hs))
    (fun t ht => (hf.day t ht).comp (h.shift_day t rfl rfl))

/-- Convolution along one angle with a bounded kernel. We can
translate, multiply by a scalar and average; all loan tests
are preserved, since angles are free coordinates in the
domain and the widths depend only on time. -/
theorem angle_charge (k : I) (hf : l.Ball a b f P) (hg : l.tame g)
    (r : 𝓡 → 𝓡) (hr : NearlyInternalOn r (uIcc 0 1)) (hrb : ∀ z ∈ uIcc 0 1, ‖r z‖ ≤ 1)
    (e : ∀ x ∈ w.S, g (w.here x) =
      intervalIntegral 0 1 (fun z => r z * f (w.here (x + z • ea k)))) :
    l.Ball a b g P := by
  let u := fun x z => r z * f (w.here (x + z • ea k))
  have hu : NearlyInternalOn (Function.uncurry u) (w.S ×ˢ uIcc 0 1) := by
    refine (hr.comp NearlyInternalOn.id.snd (fun _ hx => hx.2)).mul
      ((h.world.reg f).ni.comp
        (NearlyInternalOn.id.fst.add (NearlyInternalOn.id.snd.smul (.const _))) ?_)
    intro p hp
    simpa [ea] using hp.1
  have h₁ (z : 𝓡) : (z • ea k).1 = 0 := by simp [ea]
  have h₂ (z : 𝓡) : (z • ea k).2.1 = 0 := by simp [ea]
  refine h.ball_rep hg (u := fun x => intervalIntegral 0 1 (u x)) (fun _ => e _) ?_ ?_
  · intro s hs
    refine Lit.paramCI (h.epoch.stable hs) (f := fun z x => u x z) (A := ‖f‖)
      (fun z _ => (Lit.const _).mul
        (h.shift_lit hs (h₁ z) (h₂ z) (hf.lit s hs))) ?_ ?_
    · exact hu.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
        (fun _ hp => ⟨h.place.mp ((h.epoch.fit hs).sub hp.2), hp.1⟩)
    · intro z hz x _
      dsimp only [u]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hrb _ hz)).trans (f.norm_apply_le _)
  · intro t ht
    refine LineExtensionBound.avg
      (hu.mono (prod_mono (fun _ hx => h.place.mp hx.1) Subset.rfl)) ?_
    intro z hz
    exact ((LineExtensionBound.const _ (r z)).mul ((hf.day t ht).comp
      (h.shift_day t (h₁ z) (h₂ z)))).mono
        (mul_le_of_le_one_left (Real.exp_pos _).le (hrb _ hz))

theorem avg (a b k) : (l.stock.test a b).Cost (l.stock.test a b) (A.avg k) 0 := by
  intro f P hf
  rw [h.test] at hf
  rw [add_zero, h.test]
  exact h.angle_charge k hf (h.tame.avg k hf.tame) _ (.const 1) (by simp)
    (fun _ hx => by simpa using h.world.avg k f hx)

theorem anti (a b k) : (l.stock.test a b).Cost (l.stock.test a b) (w.anti k) 0 := by
  intro f P hf
  rw [h.test] at hf
  rw [add_zero, h.test]
  refine h.angle_charge k hf (h.tame.anti k hf.tame) _ (NearlyInternalOn.id.sub (.const _)) ?_
    (fun _ => h.world.anti k f)
  exact fun _ => A.norm_sawtooth_le

/-! ## Spatial derivatives

The normalized derivatives take unit cost on each sheet:
normalization back to natural coordinates places the direction
in every day's cap.
-/

variable [EpochAPI]

theorem derive {z : AsymptoticVector3 × (I → 𝓡)} (hz : ‖z‖ ≤ 1)
    {c : 𝓡} (hc : c ≠ 0)
    (ht : l.tame f → l.tame (c • A.deriv (0, z) f))
    (hf : (l.stock.test a b).B f P) :
    (l.stock.test a b).B (A.deriv (0, z) f) P := by
  rw [h.test] at hf ⊢
  let v := (w.back (0, z)).2
  have e : w.aim (0, v) = (0, z) := h.world.aim_back (0, z)
  have ec : w.cap v = z := congrArg Prod.snd e
  refine h.ball_rep ?_ (u := dirDerivWithin univ (0, v) (fun x => f (w.here x)))
    (fun _ hx => by rw [← h.world.deriv _ _ hx, e]) ?_ ?_
  · rw [← inv_smul_smul₀ hc (A.deriv (0, z) f)]
    exact h.tame.mul (h.tame.const _) (ht hf.tame)
  · exact fun s hs => (hf.lit s hs).dirDerivWithin_space (h.epoch.fit hs) hf.filed v
  · intro t ht
    exact (hf.day t ht).dirDerivWithin_day_mem h.epoch.ok (h.time_place.mpr ht)
      ⟨by simpa using ((Real.exp_pos _).le.trans (h.span _ ht)),
        h.cap _ ht _ (by rwa [ec])⟩

theorem dx_unit (j) (hf : (l.stock.test a b).B f P) :
    (l.stock.test a b).B (A.dx j f) P :=
  h.derive (z := (asymptoticUnitVec j, 0))
    (by simp [asymptoticUnitVec, Pi.norm_single]) (h.world.dx j).ne' (h.tame.dx j) hf

theorem da_unit (k) (hf : (l.stock.test a b).B f P) :
    (l.stock.test a b).B (A.da k f) P :=
  h.derive (z := (0, Pi.single k 1)) (by simp [Pi.norm_single]) (h.world.da k).ne' (h.tame.da k) hf

omit [EpochAPI] in
theorem scale {c : 𝓡} {p} (hc : ‖c‖ ≤ exp p) :
    (l.stock.test a b).Cost (l.stock.test a b) (c • ·) p :=
  fun _ _ hf => by rw [add_comm]; exact h.stockOK.smul hc hf

omit [EpochAPI] in
theorem ready_smul (c : 𝓡) (hf : l.Ready f) : l.Ready (c • f) := by
  rw [h.finite 0 0] at hf ⊢
  obtain ⟨_, hf⟩ := hf
  exact ⟨_, h.scale ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hf⟩

/-! ## All cell operations -/

variable {J : ℕ} {s : Score w J}

theorem desk (hs : s.OK) (hr : ∀ k j, l.Ready (s.phase.grad k j)) (a b) :
    s.Desk (l.stock.test a b) where
  dx i := h.dx_unit i
  da i := h.da_unit i
  avg k {_ _} hf := by simpa using h.avg a b k hf
  smul hc := h.scale hc
  grad k j {c p} hb := by
    have lab := (Label.constant c).mul (hs.phase.label h.world k j)
    have hc := h.static (h.ready_smul c (hr k j)) lab.static hb
    intro _ _ hf
    rw [add_comm]
    simpa using h.stockOK.mul hc hf

theorem make_kit : l.Kit where
  stockOK := h.stockOK
  test := h.test
  cell {J s i p gap} hs hc hr := by
    refine hs.cellLaw hc (fun a b => (h.desk hs hr a b).cost_avg hc)
      (fun a b => (h.desk hs hr a b).cost_d hc)
      (fun a b => (h.desk hs hr a b).cost_gap hc) ?_
    exact fun a b hab _ _ hf => (h.prim a b hab hf).mono (add_le_add le_rfl hc.nn)
  shift := h.shift
  avg := h.avg
  anti := h.anti
  dx _ _ i {_} hdx _ _ hf := h.scale hdx (h.dx_unit i hf)
  da _ _ k {_} hda _ _ hf := h.scale hda (h.da_unit k hf)
  prim := h.prim
  static := h.static
  nice := h.nice
  finite := h.finite

end PressureFeedback.NonlinearStack.Pantry.OK

namespace PressureFeedback.NonlinearStack
open MovingDomain

public theorem pantryAPI [EpochAPI] : PantryAPI where
  kit := fun h => Pantry.OK.make_kit h
  ready := Pantry.OK.banner_ready
  slice := fun h _ ht hw _ => Pantry.OK.banner_slice h ht hw

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
