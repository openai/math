module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Register
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIPost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Transition waves: smooth circle gates and mask slot addresses

How `Post.badge` (for one pool) detects slot presence:

* On a narrow pulse slot, the normalized pin is order 1, whereas changing
  the slot label (integer) would move it by a large amount.
* `loose`: if a slot is present even through the order-one margins
  specified there, `Post.note` determines the slot, and badge is the
  desired cutoff weight. Conversely `badge_on`.
* `arc_badge`: one may work at the pulse width cost.
* `model_badge`, `lifts_badge`: compatibility with representatives.

Also: elementary facts for `Post.gate`, `Post.wrap`. See
`Cut.API.Post` for their use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Post

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

open scoped ZoomCalc.KGrow ZoomCalc.ZRead

variable [Zoom]

variable {x z : K}

theorem price_paint (x : K) : Price 0 (paint x) := by
  unfold paint
  simpa only [add_zero] using (Price.smoothTransition _).mul (Price.smoothTransition _)

theorem paint_one (h : |x| ≤ 1) : paint x = 1 := by
  obtain ⟨a, b⟩ := abs_le.mp h
  rw [paint, K.smoothTransition.one_of_one_le (by linarith), one_mul,
    K.smoothTransition.one_of_one_le (by linarith)]

private theorem paint_off {d} (hd : High 0 d) (h : 2 ≤ |x| + d) : paint x = 0 := by
  have e : ∀ y ≤ d, K.smoothTransition y = 0 := by
    intro y hy
    exact le_antisymm ((K.smoothTransition.monotone hy).trans
      (K.smoothTransition.zero_of_small hd).le) (K.smoothTransition.nonneg _)
  unfold paint
  rcases abs_choice x with h'|h' <;> rw [h'] at h
  · rw [e _ (by linarith), zero_mul]
  · rw [e (2 + x) (by linarith), mul_zero]

theorem paint_on (h : paint x ≠ 0) : |x| < 2 :=
  lt_of_not_ge fun g => h (paint_off .zero (by rwa [add_zero]))

private theorem saw_spec (x : K) :
    ∃ n, IntK n ∧ |x - n| ≤ 1 / 2 ∧ saw x = x - n :=
  let g := (IntK.exists_nearest x).choose_spec
  ⟨_, g.1, g.2, rfl⟩

private theorem off {d} (hd : High 0 d) (h : 1 / 2 ≤ |x| + d) :
    paint (16 * x) = 0 ∧ paint (4 * x) = 0 := by
  have e : High 0 (4 * d) := by zprice [hd]
  constructor <;>
    apply paint_off e <;>
    rw [abs_mul, abs_of_pos (by norm_num)] <;>
    linarith [abs_nonneg x]

/-- Use a common branch in either function throughout a valuation disc. -/
theorem branch (hz : IntK z) (h : |x - z| ≤ 1 / 2) {y} (hy : High 0 (y - x)) :
    gate y = paint (16 * (y - z)) ∧
    wrap y = paint (4 * (y - z)) * (y - z) := by
  obtain ⟨u, hu, a, b⟩ := saw_spec y
  rw [gate, wrap, b]
  by_cases j : u = z
  · simp only [j, and_self]
  have g : 1 ≤ |u - z| := by
    rcases lt_or_gt_of_ne j with lt|gt
    · linarith [neg_le_abs (u - z), hu.add_one_le hz lt]
    · linarith [le_abs_self (u - z), hz.add_one_le hu gt]
  have d := g.trans (abs_sub_le u y z)
  rw [abs_sub_comm u y] at d
  obtain ⟨p, q⟩ := off (x := y - z) .zero (by linarith)
  obtain ⟨r, s⟩ := off (x := y - u) hy.abs (by linarith [abs_sub_le y x z])
  simp [p, q, r, s]

theorem at_nearest (hz : IntK z) (h : |x - z| ≤ 1 / 2) :
    gate x = paint (16 * (x - z)) ∧
    wrap x = paint (4 * (x - z)) * (x - z) :=
  branch hz h (by rw [sub_self]; exact .zero)

theorem periodic (x : K) (hz : IntK z) :
    gate (x + z) = gate x ∧ wrap (x + z) = wrap x := by
  obtain ⟨u, hu, hw⟩ := IntK.exists_nearest x
  obtain ⟨g, w⟩ := at_nearest hu hw
  rw [g, w]
  simpa only [add_sub_add_right_eq_sub] using
    at_nearest (x := x + z) (hu.add hz) (by rwa [add_sub_add_right_eq_sub])

theorem wrap_eq (hz : IntK z) (h : |x - z| ≤ 1 / 4) : wrap x = x - z := by
  rw [(at_nearest hz (by linarith)).2, paint_one _, one_mul]
  rw [abs_mul, abs_of_pos (by norm_num)]
  linarith

theorem gate_one (hz : IntK z) (h : |x - z| ≤ 1 / 16) :
    gate x = 1 ∧ wrap x = x - z := by
  refine ⟨?_, wrap_eq hz (by linarith)⟩
  rw [(at_nearest hz (by linarith)).1, paint_one _]
  rw [abs_mul, abs_of_pos (by norm_num)]
  linarith

theorem gate_on (h : gate x ≠ 0) :
    ∃ z, IntK z ∧ |x - z| < 1 / 8 ∧ wrap x = x - z := by
  obtain ⟨u, hu, hw⟩ := IntK.exists_nearest x
  rw [(at_nearest hu hw).1] at h
  have g := paint_on h
  rw [abs_mul, abs_of_pos (by norm_num)] at g
  exact ⟨u, hu, by linarith, wrap_eq hu (by linarith)⟩

theorem price_gate (x : K) : Price 0 (gate x) := price_paint _

theorem price_wrap (x : K) : Price 0 (wrap x) := by
  obtain ⟨u, hu, hw⟩ := IntK.exists_nearest x
  rw [(at_nearest hu hw).2]
  have b : Price 0 (x - u) := by zprice +sign [hw]
  zprice [b, price_paint (4 * (x - u))]

namespace Raw

def paint (x : ℝ) := Real.smoothTransition (2 - x) * Real.smoothTransition (2 + x)

def gate (x : ℝ) := paint (16 * (x - round x))

def wrap (x : ℝ) := paint (4 * (x - round x)) * (x - round x)

end Raw

theorem model_paint : Models paint Raw.paint := by
  unfold paint Raw.paint
  zread

private theorem rounded {t : Hy ℝ} (hr : Reads x t) :
    ∃ z, IntK z ∧ |x - z| ≤ 1 / 2 ∧ Reads z (↑(round t)) := by
  have e : Moderate (t-↑(round t)) :=
    (Moderate.const (1 / 2)).of_bound
      (.of_abs_le (.of_forall ((abs_sub_round _).trans (le_abs_self _))))
  have m : Moderate (↑(round t)) := by
    simpa only [sub_sub_cancel] using hr.moderate.sub e
  obtain ⟨z, hz⟩ := m.exists_value
  refine ⟨z, ⟨_, hz⟩, ?_, hz⟩
  have d : Reads (1 / 2 : K) (1 / 2) := by zread; norm_num
  exact (hr.sub hz).abs.le d (.of_forall (abs_sub_round _))

theorem model_gate : Models gate Raw.gate := by
  intro x _ t hr
  obtain ⟨z, hz, h, hz'⟩ := rounded hr
  rw [(at_nearest hz h).1]
  unfold Raw.gate
  zread [model_paint, hr, hz']

theorem model_wrap : Models wrap Raw.wrap := by
  intro x _ t hr
  obtain ⟨z, hz, h, hz'⟩ := rounded hr
  rw [(at_nearest hz h).2]
  unfold Raw.wrap
  zread [model_paint, hr, hz']

section
variable [ElemTheory] {f : K → K}

theorem arc_paint (hf : Arc f) (h : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => paint (f t)) := by
  refine (((Arc.const 2).sub hf).smoothTransition ?_).mul
    (((Arc.const _).add hf).smoothTransition ?_)
  · intro t ht
    rw [sub_sub_sub_cancel_left]
    zprice [h t ht]
  · intro t ht
    rw [add_sub_add_left_eq_sub]
    exact h t ht

private theorem arc_paint_shift (hf : Arc f) (h : ∀ t ∈ delta, High 0 (f t - f 0))
    (z : K) {c : K} (pc : Price 0 c) : Arc (fun t => paint (c * (f t - z))) := by
  refine arc_paint ((Arc.const c).mul (hf.sub (.const z))) ?_
  intro t ht
  rw [← mul_sub, sub_sub_sub_cancel_right]
  zprice [pc, h t ht]

theorem arc_gate (hf : Arc f) (h : ∀ t ∈ delta, High 0 (f t - f 0)) :
    Arc (fun t => gate (f t)) := by
  obtain ⟨u, hu, hw⟩ := IntK.exists_nearest (f 0)
  exact (arc_paint_shift hf h u (c := 16) (by zprice [])).congr
    fun t ht => (branch hu hw (h t ht)).1.symm

theorem arc_wrap (hf : Arc f) (h : ∀ t ∈ delta, High 0 (f t - f 0)) :
    Arc (fun t => wrap (f t)) := by
  obtain ⟨u, hu, hw⟩ := IntK.exists_nearest (f 0)
  exact ((arc_paint_shift hf h u (c := 4) (by zprice [])).mul (hf.sub (.const u))).congr
    fun t ht => (branch hu hw (h t ht)).2.symm

end

/-! ## Slots -/

variable [Request] [Design] [Forecast] {m : Menu}
variable {P : Post m K} {b : Roll m K} {h : Hue m} {p : Pool m} {ψ n : K} {f : ℝ}

def Length (P : Post m K) (f : ℝ) : Prop :=
  ∀ h, ExactPrice (-(f * h.band.gap)) (P.cotton h)

/-- Present slot, through the fuzzy limit in pin. -/
def Active (P : Post m K) (b : Roll m K) (h : Hue m) (p : Pool m) (ψ n : K) : Prop :=
  IntK n ∧ |b.plot h n| ≤ 2 ∧
    ∃ z, IntK z ∧ ∀ r : ℝ, 2 < r → |P.pin b h p ψ n z| ≤ K.real r

theorem price_badge (P : Post m K) (b : Roll m K) (h : Hue m) (p : Pool m) (ψ : K) :
    Price 0 (P.badge b h p ψ) := by
  simpa only [badge, add_zero] using
    (((price_gate _).mul (price_gate _)).mul (price_paint _)).mul (price_paint _)

theorem period (P : Post m K) (b : Roll m K) (h : Hue m) (p : Pool m) (ψ : K) (hz : IntK z) :
    note b h p (ψ + z) = note b h p ψ ∧
      P.badge b h p (ψ + z) = P.badge b h p ψ := by
  unfold badge note beat
  rw [add_sub_right_comm, (periodic _ hz).1, (periodic _ hz).2]
  exact ⟨rfl, rfl⟩

theorem badge_on (g : P.badge b h p ψ ≠ 0) :
    let n := note b h p ψ
    IntK n ∧ |b.plot h n| < 2 ∧ ∃ z, IntK z ∧ |P.pin b h p ψ n z| < 2 := by
  simp only [badge, ne_eq, mul_eq_zero, not_or] at g
  obtain ⟨⟨⟨g, j⟩, q⟩, r⟩ := g
  obtain ⟨z, hz, _, w⟩ := gate_on g
  obtain ⟨n, hn, _, v⟩ := gate_on j
  have e : note b h p ψ = n := by rw [note, v, sub_sub_cancel]
  refine ⟨by rwa [e], paint_on r, z, hz, paint_on ?_⟩
  rwa [pin, e, ← w, ← beat, ← v]

theorem badge_active (g : P.badge b h p ψ ≠ 0) :
    P.Active b h p ψ (note b h p ψ) := by
  obtain ⟨i, v, z, hz, t⟩ := badge_on g
  exact ⟨i, v.le, z, hz, fun r hr => t.le.trans (by kgrow [hr])⟩

theorem Active.period (a : P.Active b h p ψ n) (hz : IntK z) :
    P.Active b h p (ψ + z) n := by
  obtain ⟨i, v, u, hu, g⟩ := a
  exact ⟨i, v, u + z, hu.add hz, fun r hr => by
    rw [pin, add_sub_right_comm, add_sub_add_right_eq_sub]
    exact g r hr⟩

theorem Active.pin_le (a : P.Active b h p ψ n) :
    ∃ z, IntK z ∧ |P.pin b h p ψ n z| ≤ 3 := by
  obtain ⟨z, hz, g⟩ := a.2.2
  exact ⟨z, hz, (g 3 (by norm_num)).trans (by rw [map_ofNat])⟩

section
variable (reg : b.Register f) (len : P.Length f)
include reg

/-- Through a loose slot, the note is exact, and badge the product of paint
in normalized pin and paint at the slot plot. -/
theorem loose_of_huge (gc : 1 ≺ₖ P.cotton h) (hz : IntK z) (hn : IntK n)
    (hp : P.pin b h p ψ n z ≲ₖ 1) (hv : b.plot h n ≲ₖ 1) :
    note b h p ψ = n ∧
    P.badge b h p ψ = paint (P.pin b h p ψ n z) * paint (b.plot h n) := by
  unfold pin at hp
  unfold Roll.plot at hv
  have s : b.mesh h * (ψ - b.pool p - z) - n ≺ₖ 1 := by kgrow [hp, gc]
  have c : n ≺ₖ b.mesh h := by kgrow [reg.tau_pos, reg.tau_small, hv, reg.mesh_pos h]
  have t : |ψ - b.pool p - z| ≤ 1 / 16 := by
    kgrow [s, c, reg.mesh_price h, reg.grid_pos h]
  obtain ⟨g, w⟩ := gate_one hz t
  have q : |beat b h p ψ - n| ≤ 1 / 16 := by
    rw [beat, w]
    kgrow [s]
  obtain ⟨j, v⟩ := gate_one hn q
  have e : note b h p ψ = n := by rw [note, v, sub_sub_cancel]
  exact ⟨e, by rw [badge, g, j, one_mul, one_mul, v, e, beat, w, pin]⟩

include len

theorem huge (h : Hue m) : 1 ≺ₖ P.cotton h := by
  kgrow [len h, reg.pos, Band.gap_pos h.band]

theorem loose (hz : IntK z) (hn : IntK n)
    (hp : |P.pin b h p ψ n z| ≤ 3) (hv : |b.plot h n| ≤ 3) :
    note b h p ψ = n ∧
    P.badge b h p ψ = paint (P.pin b h p ψ n z) * paint (b.plot h n) :=
  loose_of_huge reg (huge reg len h) hz hn (by kgrow [hp]) (by kgrow [hv])

theorem badge_full (hz : IntK z) (hn : IntK n)
    (hp : |P.pin b h p ψ n z| ≤ 1) (hv : |b.plot h n| ≤ 1) :
    note b h p ψ = n ∧ P.badge b h p ψ = 1 := by
  obtain ⟨a, c⟩ := loose reg len hz hn (hp.trans (by norm_num)) (hv.trans (by norm_num))
  exact ⟨a, by rw [c, paint_one hp, paint_one hv, one_mul]⟩

theorem Active.note_eq (a : P.Active b h p ψ n) : note b h p ψ = n := by
  obtain ⟨z, hz, g⟩ := a.pin_le
  exact (loose reg len hz a.1 g (a.2.1.trans (by norm_num))).1

theorem high_pin {ψ'} (g : High (f * h.band.pulse) (ψ' - ψ)) (n z : K) :
    High 0 (P.pin b h p ψ' n z - P.pin b h p ψ n z) := by
  unfold pin
  rw [← mul_sub, sub_sub_sub_cancel_right, ← mul_sub, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right]
  zprice [g, len h, reg.mesh_price h]

theorem Active.stable (a : P.Active b h p ψ n) {ψ'} (g : High (f * h.band.pulse) (ψ' - ψ)) :
    P.Active b h p ψ' n := by
  obtain ⟨i, v, z, hz, s⟩ := a
  refine ⟨i, v, z, hz, fun r hr => ?_⟩
  obtain ⟨u, hu, ur⟩ := exists_between hr
  kgrow [s u hu, ur, high_pin (p := p) reg len g n z]

theorem Active.address (a : P.Active b h p ψ n) :
    ∃ z, IntK z ∧ Price (f * h.band.pulse) (ψ - b.address h p n - z) := by
  obtain ⟨z, hz, g⟩ := a.pin_le
  have e : P.pin b h p ψ n z =
      P.cotton h * (b.mesh h * (ψ - b.address h p n - z)) := by
    unfold pin Roll.address
    field_simp [(reg.mesh_pos h).ne']
    ring
  rw [e] at g
  exact ⟨z, hz, by zprice +sign [g, len h, reg.mesh_price h]⟩

/-- If a slot pulses at all, the address follows it through this width. -/
theorem badge_stable (a : P.badge b h p ψ ≠ 0) {ψ'} (g : High (f * h.band.pulse) (ψ' - ψ)) :
    note b h p ψ' = note b h p ψ :=
  ((badge_active a).stable reg len g).note_eq reg len

/-- Pulse width. -/
theorem arc_badge [ElemTheory] (p : Pool m) {g : K → K} (ag : Arc g)
    (s : ∀ t ∈ delta, High (f * h.band.pulse) (g t - g 0)) :
    Arc (fun t => P.badge b h p (g t)) := by
  by_cases u : ∀ t ∈ delta, P.badge b h p (g t) = 0
  · exact (Arc.const 0).congr fun t ht => (u t ht).symm
  push Not at u
  obtain ⟨r, hr, u⟩ := u
  let n := note b h p (g r)
  obtain ⟨i, v, z, hz, q⟩ := badge_on u
  have e : Arc (fun t => paint (P.pin b h p (g t) n z)) := arc_paint
    (.mul (.const _) (.sub (.mul (.const _) ((ag.sub (.const _)).sub (.const _))) (.const _)))
    (fun t ht => (high_pin reg len (s t ht) n z).price)
  refine (e.mul (.const (paint (b.plot h n)))).congr ?_
  intro t ht
  have j : High (f * h.band.pulse) (g t - g r) := by
    rw [← sub_sub_sub_cancel_right (g t) (g r) (g 0)]
    exact (s t ht).sub (s r hr)
  change |P.pin b h p (g r) n z| < 2 at q
  have k : |P.pin b h p (g t) n z| ≤ 3 := by
    kgrow [high_pin (p := p) reg len j n z, q]
  exact (loose reg len hz i k (v.le.trans (by norm_num))).2.symm

end

namespace Raw

def beat (b : Roll m ℝ) (h : Hue m) (p : Pool m) (ψ : ℝ) :=
  b.mesh h * wrap (ψ - b.pool p)

def note (b : Roll m ℝ) (h : Hue m) (p : Pool m) (ψ : ℝ) :=
  beat b h p ψ - wrap (beat b h p ψ)

def badge (P : Post m ℝ) (b : Roll m ℝ) (h : Hue m) (p : Pool m) (ψ : ℝ) :=
  gate (ψ - b.pool p) * gate (beat b h p ψ) *
    paint (P.cotton h * wrap (beat b h p ψ)) *
    paint (b.plot h (note b h p ψ))

end Raw

structure Renders (P : Post m K) (p : Hy (Post m ℝ)) : Prop where
  cotton : Reads P.cotton p.cotton

variable {pb : Hy (Post m ℝ)} {r : Hy (Roll m ℝ)}

theorem model_beat (rr : b.Renders r) (h : Hue m) (p : Pool m) :
    Models (beat b h p) (Raw.beat r h p) := by
  unfold beat Raw.beat
  zread [rr.mesh, model_wrap, rr.pool]

theorem model_note (rr : b.Renders r) (h : Hue m) (p : Pool m) :
    Models (note b h p) (Raw.note r h p) := by
  unfold note Raw.note
  zread [model_beat rr h p, model_wrap]

theorem model_badge (reg : b.Register f) (rr : b.Renders r) (pr : P.Renders pb)
    (h : Hue m) (p : Pool m) :
    Models (P.badge b h p) (Raw.badge pb r h p) := by
  unfold badge Raw.badge Roll.plot
  zread [model_gate, model_beat rr h p, model_paint, model_note rr h p,
    model_wrap, rr.pool, rr.tau, rr.mesh, pr.cotton]
  exact (mul_pos reg.tau_pos (reg.mesh_pos h)).ne'

theorem lifts_note (b : Roll m K) (h : Hue m) (p : Pool m) :
    Lifts (note b h p) := by
  unfold note beat
  zread [model_wrap]

theorem lifts_badge (reg : b.Register f) (P : Post m K) (h : Hue m) (p : Pool m) :
    Lifts (P.badge b h p) := by
  unfold badge beat Roll.plot
  zread [model_gate, model_wrap, model_paint, lifts_note b h p]
  exact (mul_pos reg.tau_pos (reg.mesh_pos h)).ne'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Post
