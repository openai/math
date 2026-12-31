module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.LABand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Elliptic gain and the excited-space inverse (hyperfinite)

cf. hstable of the AdS reference. The signed fast norm construction will
need *exact* support information at high levels, not just that the
metric coefficients tend to the standard ones.

We work with the actual Hermitian form and with a modification that
commutes with the signature matrix at high levels. Both are elliptic.
A vector solving an inhomogeneous eigen-equation for a "bad"
eigenvalue vanishes above level d if the inhomogeneity vanishes
above level c < d. This is a consequence of the high-level gap and
the commutator/cutoff hypothesis. We bootstrap directly with a
two-level price estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Pins
open scoped ComplexConjugate Matrix

variable [Zoom] {p : Pins} {v : p.V} {a : ℝ}

/-- Negative by a definite gap. -/
def Deep (x : K) := x < 0 ∧ Low 0 x

theorem Deep.mono {x y : K} (h : Deep x) (he : y ≤ x) : Deep y :=
  ⟨he.trans_lt h.1, h.2.of_abs_le (by rw [abs_of_neg h.1]; exact (neg_le_neg he).trans (neg_le_abs y))⟩

theorem Deep.add {x y : K} (h : Deep x) (hy : High 0 y) : Deep (x + y) := by
  refine ⟨?_, h.2.add hy⟩
  have hlt := (le_abs_self y).trans_lt (hy.abs_lt h.2)
  rw [abs_of_neg h.1] at hlt
  simpa using add_lt_add_right hlt x

variable [GenericTheory]

/-- Residual estimate. -/
theorem CoOp.deep_of_unit {A : p.V → p.V} {l : K} (hx : v.size = 1)
    (hg : Deep (quad A v)) (he : High 0 (l • v - A v)) : Deep l := by
  have hc : High 0 (v.ip (l • v - A v)).re := by zprice [he, V.price_of_unit hx]
  have hr : (v.ip (l • v - A v)).re = l - quad A v := by
    rw [V.ip_sub, V.ip_ksmul, V.ip_self, hx]
    simp [quad]
  rw [hr] at hc
  simpa using hg.add hc

omit [GenericTheory] in
theorem Pins.V.exact_unit (hx : v.size = 1) : ExactPrice 0 v := by
  have : ExactPrice 0 v.size := hx.symm ▸ .one
  zprice [this]

namespace TrackBand
variable {b : TrackBand p} {A P : p.V → p.V}

theorem Modified.residual (h : b.Modified A) {l : K}
    (hl : ¬ Deep l) {d : ℝ} (hd : 0 < d)
    (hv : b.Far d v) (he : Price a (l • v - A v)) : Price a v := by
  by_contra hn
  have hn' : ¬Price a v.size := by simpa using hn
  have h0 : v.size ≠ 0 := by intro hv; exact hn' (hv.symm ▸ .zero)
  let w := v.size⁻¹ • v
  have hw : w.size = 1 := by
    simp only [w, V.size_ksmul, abs_inv, abs_of_nonneg v.size_nonneg]
    exact inv_mul_cancel₀ h0
  have hwe : l • w - A w = v.size⁻¹ • (l • v - A v) := by
    unfold w
    rw [h.herm.map_ksmul, smul_comm l, smul_sub]
  apply hl
  apply CoOp.deep_of_unit hw (h.gap _ hd _ (hv.ksmul _) (V.exact_unit hw))
  rw [hwe]
  zprice [hn', he]

theorem Modified.bootstrap (h : b.Modified A) (hP : Herm P)
    {r η : ℝ} (hη : 0 < η) (hp : OpBound η (fun v => P v - A v))
    (hr : ∀ v, b.Far r (P v - A v)) {l : K}
    (hl : ¬ Deep l) (ha : 0 < a) (har : a < r)
    (he : b.OffFar a (l • v - P v)) :
    ∀ c : ℝ, a < c → b.OffFar c v := by
  obtain ⟨β, hβ, hχ⟩ := h.cutoff _ ha
  obtain ⟨p₀, hp₀⟩ := PriceFinite.exists_price v
  have step (n : ℕ) (c) (hc : a < c) (hcr : c ≤ r) :
      ∃ w : p.V, Price (p₀ + n * min β η) w ∧ b.OffFar c (v - w) := by
    induction n generalizing c with
    | zero =>
      refine ⟨v, by simpa using hp₀, ?_⟩
      intros i _; simp
    | succ n ih =>
      obtain ⟨d, had, hdc⟩ := exists_between hc
      obtain ⟨w, pw, hw⟩ := ih d had (hdc.le.trans hcr)
      obtain ⟨χ, g⟩ := hχ d c had hdc
      refine ⟨p.diag χ v, h.residual hl (ha.trans had) (g.low.mask _) ?_, ?_⟩
      swap
      · intro i hi
        simp only [V.sub_apply, Pins.diag_apply, g.high i hi, one_mul, sub_self]
      have hg := CoOp.diag χ
      have hs := hP.sub h.herm
      have he' : p.diag χ (l • v - P v) = 0 := by
        ext i : 1
        by_cases hi : χ i = 0
        · simp [hi]
        rw [diag_apply, (he.mono had.le) i (g.low i hi), mul_zero, V.zero_apply]
      rw [hg.map_sub, hg.map_ksmul, sub_eq_zero] at he'
      have hk : p.diag χ (P v - A v) = P w - A w := by
        have hid : p.diag χ (P v - A v) = P v - A v := by
          ext i : 1
          rw [diag_apply]
          by_cases hi : (P v - A v) i = 0
          · rw [hi, mul_zero]
          rw [g.high i (((hr v).mono hcr) i hi), one_mul]
        rw [hid]
        apply sub_eq_zero.mp
        rw [← hs.map_sub]
        apply V.ext_ip; intro z
        rw [← hs.ip, ((hr z).mono (hdc.le.trans hcr)).ip hw, V.ip_zero]
      rw [hg.map_sub] at hk
      have hu := g.kills _ hw
      rw [h.herm.map_sub, hg.map_sub (A v) (A w), hg.map_sub, h.herm.map_sub] at hu
      rw [he', show p.diag χ (P v) - A (p.diag χ v) =
        (p.diag χ (A w) - A (p.diag χ w)) + (P w - A w) from by
          rw [← hk, sub_eq_iff_eq_add.mp hu]; abel]
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_comm _ (min β η)]
      refine .add ?_ ?_
      · exact (g.bound.mono (min_le_left _ _)).price
          ((hg.comp h.herm).sub (h.herm.comp hg)) pw
      · exact (hp.mono (min_le_right _ _)).price hs pw
  intro c hc
  apply OffFar.mono (a := min c r) _ (min_le_left _ _)
  intro i hi
  apply zero_of_price
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - p₀) / min β η)
  have hn' := (div_lt_iff₀ (lt_min hβ hη)).mp hn
  obtain ⟨w, pw, hw⟩ := step n (min c r) (lt_min hc har) (min_le_right _ _)
  rw [sub_eq_zero.mp (show v i - w i = 0 by simpa using hw i hi)]
  exact (pw.pin_apply i).mono (by linarith only [hn'])

theorem Modified.gain (h : b.Modified A) {l : K}
    (hl : ¬ Deep l) (ha : 0 < a) (he : b.OffFar a (l • v - A v)) :
    ∀ c : ℝ, a < c → b.OffFar c v :=
  h.bootstrap h.herm (r := a + 1) one_pos
    (fun _ _ => by dsimp only; rw [sub_self]; exact .zero)
    (fun v => by rw [sub_self]; exact Supported.zero)
    hl ha (lt_add_one _) he

theorem Modified.same (h : b.Modified A) (g : b.Good)
    (hv : b.Narrow v) : A v = b.g v := by
  obtain ⟨a, ha, he⟩ := h.change_far
  symm; apply sub_eq_zero.mp
  apply V.ext_ip; intro w
  rw [← (g.herm.sub h.herm).ip, (he w).ip (hv.offFar ha), V.ip_zero]

theorem Good.keep (g : b.Good) (hv : b.Narrow v) : b.Narrow (b.g v) := by
  obtain ⟨A, h⟩ := g.modification
  rw [← h.same g hv, g.narrow_iff]
  intro a ha
  obtain ⟨d, hd, hda⟩ := exists_between ha
  obtain ⟨e, he, hed⟩ := exists_between hd
  obtain ⟨β, _, hg⟩ := h.cutoff e he
  obtain ⟨χ, gχ⟩ := hg d a hed hda
  have hz : p.diag χ v = 0 := by
    ext i : 1
    rw [diag_apply, V.zero_apply]
    apply mul_eq_zero.mpr; exact or_iff_not_imp_left.mpr fun nh => (hv.offFar hd) i (gχ.low i nh)
  have hr := gχ.kills v (hv.offFar hd)
  rw [hz, h.herm.map_zero] at hr
  intro i hi
  simpa [gχ.high i hi] using congrArg (fun v : p.V => v i) hr

structure Elliptic (b : TrackBand p) (A : p.V → p.V) : Prop where
  herm : Herm A
  same {v : p.V} : b.Narrow v → A v = b.g v
  gain {l : K} {v : p.V} : ¬ Deep l → b.Narrow (l • v - A v) → b.Narrow v

theorem Modified.elliptic (h : b.Modified A) (g : b.Good) : Elliptic b A where
  herm := h.herm
  same := h.same g
  gain hl he := g.narrow_iff.mpr fun c hc => by
    obtain ⟨a, ha, hac⟩ := exists_between hc
    exact h.gain hl ha (he.offFar ha) c hac

theorem Good.elliptic (g : b.Good) : Elliptic b b.g where
  herm := g.herm
  same _ := rfl
  gain hl he := g.narrow_iff.mpr fun c hc => by
    obtain ⟨A, h⟩ := g.modification
    obtain ⟨r, hr, hf⟩ := h.change_far
    obtain ⟨η, hη, hp, _⟩ := h.small
    obtain ⟨a, ha, har⟩ := exists_between (lt_min hc hr)
    exact h.bootstrap g.herm hη hp hf hl ha (lt_min_iff.mp har).2
      (he.offFar ha) _ (lt_min_iff.mp har).1

theorem Good.quiet (g : b.Good) :
    ∃ β, 0 < β ∧ ∀ v, b.AtTail v → Price 0 v →
      Price β (b.u • (b.g (b.J v) - b.J (b.g v))) := by
  obtain ⟨A, h⟩ := g.modification
  obtain ⟨β, hβ, _, hp⟩ := h.small
  obtain ⟨a, d, _, had, hc, ht⟩ := h.commutes
  refine ⟨β, hβ, fun v hv pv => ?_⟩
  have hi : A (b.J v) = b.J (A v) := by
    apply sub_eq_zero.mp
    apply V.ext_ip'; intro w
    rw [V.sub_ip, h.herm.ip, g.J.ip, g.J.ip, h.herm.ip,
      ← V.ip_sub, ((hv.far ht).mono had.le).ip (hc w), V.zero_ip]
  have he := (hp (b.J v) (g.J_price pv)).sub (g.J_price (hp v pv))
  dsimp only at he
  rw [g.J.map_ksmul, g.J.map_sub, hi, ← smul_sub, sub_sub_sub_cancel_right] at he
  exact he

end TrackBand

/-! ## Spectral calculus -/

structure Axes (p : Pins) where
  U : p.V → p.V
  r : p.V → p.V
  op : CoOp U r
  Ur (v : p.V) : U (r v) = v
  rU (v : p.V) : r (U v) = v

namespace Axes
open scoped ZoomCalc.ZRead
variable (d : Axes p) {m : p.Pin → K} {A : p.V → p.V}

def act (f : p.Pin → K) (v : p.V) : p.V :=
  d.U (p.diag (p.vec fun i => f i) (d.r v))

def ReadsOp (A : p.V → p.V) (f : p.Pin → K) : Prop :=
  ∀ (v) (i), d.r (A v) i = f i * d.r v i

section
omit [GenericTheory]

theorem reads (h : Lifts m) : d.ReadsOp (d.act m) m := by
  intro v i
  rw [act, d.rU, diag_apply, vec_apply h.ofK]

theorem ext {x y : p.V} (h : ∀ i, d.r x i = d.r y i) : x = y := by
  rw [← d.Ur x, ← d.Ur y, V.ext h]

theorem herm (h : Lifts m) : Herm (d.act m) :=
  d.op.comp ((CoOp.diag_herm (by intro; rw [vec_apply h.ofK, KC.conj_ofK])).comp d.op.symm)

@[simp] theorem size (v : p.V) : (d.U v).size = v.size := by
  simp only [V.size_def, d.op.ip, d.rU]

@[simp] theorem size_r (v : p.V) : (d.r v).size = v.size := by rw [← d.size, d.Ur]

end

theorem bound (h : Lifts m) (hp : ∀ i, Price 0 (m i)) : OpBound 0 (d.act m) := by
  intro v hv
  rw [← V.price_size_iff, act, d.size, V.price_size_iff]
  have hr : Price 0 (d.r v) := by rw [← V.price_size_iff, d.size_r]; exact hv.size
  refine OpBound.diag ?_ _ hr
  intro i
  rw [vec_apply h.ofK]
  zprice [hp i]

theorem eigen (hm : d.ReadsOp A m) (i) :
    A (d.U (p.e i)) = m i • d.U (p.e i) := by
  apply d.ext
  intro j
  rw [hm, d.op.symm.map_ksmul, d.rU, V.ksmul_apply, e_apply]
  split
  · subst j; rfl
  · simp

omit [GenericTheory] in
theorem spectral [ExpansionTheory] (h : Herm A) :
    ∃ (d : Axes p) (m : p.Pin → K), Lifts m ∧ d.ReadsOp A m := by
  obtain ⟨U, r, w, hop, hrU, hUr, hw, h⟩ := ExpansionTheory.spectral h
  refine ⟨⟨U, r, hop, hUr, hrU⟩, fun i => (w i).re, w.lifts.re, fun v i => ?_⟩
  have he : ((w i).re : KC) = w i := by
    apply KC.ext
    · simp
    · have hh := congrArg KC.im (hw i)
      simp at hh ⊢
      linarith
  change r (A v) i = _ * r v i
  rw [he, ← hUr v, h, hrU, hrU, diag_apply]

omit [GenericTheory] in
theorem quad_eq (hm : d.ReadsOp A m) (v : p.V) :
    quad A v = ∫ᶻ i, m i * (d.r v i).abs ^ 2 ∂p.pinZ := by
  have he : (d.r v).ip (d.r (A v)) = v.ip (A v) := by rw [← d.op.ip, d.Ur]
  rw [quad, ← he, V.ip_def, ← KC.reₗ_apply, map_integralZ]
  apply integralZ_congr
  intro i _
  dsimp only
  rw [hm, mul_comm, mul_assoc, KC.mul_conj, ← KC.ofK_mul, KC.reₗ_apply,
    KC.ofK_re, KC.sq_abs]

theorem lower (hm : d.ReadsOp A m) (hl : Lifts m) {s : K} (hs : ∀ i, s ≤ m i) (v : p.V) :
    s * v.size ^ 2 ≤ quad A v := by
  rw [d.quad_eq hm, ← d.size_r v, V.size_sq, ← integralZ_const_mul]
  apply integralZ_mono_finite p.mass_nonneg (by zread)
    (by apply LiftsOn.mul (hl.mono (Set.subset_univ _)); zread)
  intro i _
  exact mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)

theorem upper (hm : d.ReadsOp A m) (hl : Lifts m) {s : K} (hs : ∀ i, m i ≤ s) (v : p.V) :
    quad A v ≤ s * v.size ^ 2 := by
  rw [d.quad_eq hm, ← d.size_r v, V.size_sq, ← integralZ_const_mul]
  apply integralZ_mono_finite p.mass_nonneg
    (by apply LiftsOn.mul (hl.mono (Set.subset_univ _)); zread) (by zread)
  intro i _
  exact mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)

theorem gap (hm : d.ReadsOp A m) (hl : Lifts m) (hg : ∀ i, Deep (m i)) (hp : ExactPrice 0 v) :
    Deep (quad A v) := by
  cases isEmpty_or_nonempty p.Pin
  · exact (hp.ne_zero (V.ext isEmptyElim)).elim
  obtain ⟨i, _, hi⟩ := p.compact.exists_isMaxOn Set.univ_nonempty hl
  apply Deep.mono _ (d.upper hm hl (s := m i) (fun _ => hi trivial) v)
  constructor
  · exact mul_neg_of_neg_of_pos (hg i).1 (sq_pos_of_pos (v.size_pos.mpr hp.ne_zero))
  · zprice [hp, (hg i).2]

theorem invert (hm : d.ReadsOp A m) (hl : Lifts m) (hn : ∀ i, m i ≠ 0) :
    ∃ Y, Herm Y ∧ d.ReadsOp Y (fun i => (m i)⁻¹) ∧
      (∀ v, Y (A v) = v) ∧ (∀ v, A (Y v) = v) ∧
      ((∀ i, Low 0 (m i)) → OpBound 0 Y) := by
  have hl' := hl.inv fun i _ => hn i
  have hr := d.reads hl'
  refine ⟨_, d.herm hl', hr, fun v => d.ext fun i => ?_, fun v => d.ext fun i => ?_, fun h =>
    d.bound hl' (fun i => by zprice [h i])⟩
  · rw [hr, hm, KC.ofK_inv, inv_mul_cancel_left₀]
    simpa using hn i
  · rw [hm, hr, KC.ofK_inv, mul_inv_cancel_left₀]
    simpa using hn i

end Axes

/-! ## Compressed spectrum -/
namespace TrackBand
variable {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
  {c : TrackChart p ι} {A : p.V → p.V}

def slab (c : TrackChart p ι) (A : p.V → p.V) (v : p.V) :=
  c.x (A (c.x v)) - (v - c.x v)

omit [GenericTheory] in
theorem slab_herm (hc : b.Fits c) (h : Elliptic b A) : Herm (slab c A) :=
  (hc.herm.comp (h.herm.comp hc.herm)).sub ((CoOp.id p).sub hc.herm)

theorem slab_left (hc : b.Fits c) (A : p.V → p.V) (v : p.V) :
    c.x (slab c A v) = c.x (A (c.x v)) := by
  rw [slab, hc.herm.map_sub, hc.herm.map_sub, hc.idem, hc.idem, sub_self, sub_zero]

omit [GenericTheory] [Fintype ι] [DecidableEq ι] in
theorem slab_on (hv : c.Excited v) :
    slab c A v = c.x (A v) := by rw [slab, hv, sub_self, sub_zero]

theorem slab_eigen (hc : b.Fits c) (h : Elliptic b A)
    {l : K} (hv : slab c A v = l • v) (hx : v.size = 1) : Deep l := by
  by_contra hn
  have he : c.Excited v := by
    have hu := slab_left hc A v
    rw [hv, hc.herm.map_ksmul] at hu
    rw [slab, ← hu] at hv
    have hl : l + 1 ≠ 0 := by
      intro hl
      apply hn
      rw [eq_neg_of_add_eq_zero_left hl]
      exact ⟨by norm_num, by zprice []⟩
    apply smul_right_injective _ hl
    simp only [add_smul, one_smul]
    rw [← hv]
    abel
  rw [slab_on he] at hv
  have hw : b.Narrow v := by
    apply h.gain hn
    rw [← hv, ← neg_sub]
    exact (hc.narrow _).neg
  have hd : Deep (quad b.g v) := hc.gap _ he hw (V.exact_unit hx)
  rw [quad, ← h.same hw, ← hc.ip he, hv, V.ip_ksmul, V.ip_self, hx] at hd
  exact hn (by simpa using hd)

variable [ExpansionTheory]

theorem Elliptic.deep (h : Elliptic b A) (hc : b.Fits c)
    (hv : c.Excited v) (hp : ExactPrice 0 v) : Deep (quad A v) := by
  obtain ⟨d, m, hl, hm⟩ := Axes.spectral (slab_herm hc h)
  have hg i := slab_eigen hc h (d.eigen hm i) (by simp)
  simpa only [quad, slab_on hv, hc.ip hv] using d.gap hm hl hg hp

structure Resolves (b : TrackBand p) (c : TrackChart p ι) (Y : p.V → p.V) : Prop where
  herm : Herm Y
  bound : OpBound 0 Y
  narrow {v : p.V} : b.Narrow v → b.Narrow (Y v)
  excited (v : p.V) : c.Excited (Y v)
  left (v : p.V) : c.x (b.g (Y v)) = c.x v
  right (v : p.V) : Y (b.g (c.x v)) = c.x v
  on (v : p.V) : Y (c.x v) = Y v

theorem resolver (hb : b.Good) (hc : b.Fits c) : ∃ Y, Resolves b c Y := by
  have h := hb.elliptic
  obtain ⟨d, m, hl, hm⟩ := Axes.spectral (slab_herm hc h)
  have hg i := slab_eigen hc h (d.eigen hm i) (by simp)
  obtain ⟨Z, hZ, _, hz₁, hz₂, hz₃⟩ := d.invert hm hl (fun i => (hg i).1.ne)
  have hbZ := hz₃ (fun i => (hg i).2)
  let Y v := c.x (Z (c.x v))
  have le (v) : c.x (b.g (Y v)) = c.x v := by
    unfold Y
    rw [← slab_left hc, hz₂, hc.idem]
  refine ⟨Y, hc.herm.comp (hZ.comp hc.herm), fun v hv => hc.bound _ (hbZ _ (hc.bound _ hv)),
    ?_, fun v => hc.excited _, le, ?_, fun v => by simp only [Y, hc.idem]⟩
  · intro v hv
    apply h.gain (l := 0) (fun n => lt_irrefl _ n.1)
    rw [zero_smul, zero_sub]
    have wn := hc.narrow (b.g (Y v))
    rw [le] at wn
    exact Supported.neg (by simpa using wn.add (hc.x_narrow hv))
  · intro v
    unfold Y
    rw [← slab_on (hc.excited v), hz₁, hc.idem]

end TrackBand

/-! ## Charts -/
variable {ι : Type} [Fintype ι]

theorem CoOp.crossbar (u v : ι → p.V) (M : Matrix ι ι KC) :
    CoOp (fun x => p.frame u (M *ᵥ p.row v x)) (fun x => p.frame v (Mᴴ *ᵥ p.row u x)) := by
  simpa only [frame_mix, row_mix] using CoOp.frame_row (p.mix u M) v

private theorem size_witness (v : p.V) (hv : v ≠ 0) :
    ∃ z : KC, ExactPrice 0 (z • v) ∧ (z • v).ip v = v.size := by
  have hp := v.size_pos.mpr hv
  refine ⟨↑(v.size⁻¹), ?_⟩
  rw [← V.ksmul, V.ksmul_ip, V.ip_self, sq, ← mul_assoc,
    ← KC.ofK_mul, inv_mul_cancel₀ hp.ne', KC.ofK_one, one_mul]
  exact ⟨V.exact_unit (by rw [V.size_ksmul, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']), rfl⟩

namespace TrackBand
variable [DecidableEq ι] {b : TrackBand p} {c u : ι → p.V}

private theorem no_test (h : b.Tests c u) (hb : b.Good)
    (y : ι → KC) (hy : p.row u (p.frame c y) = 0)
    (hp : ExactPrice 0 (p.frame c y)) : False := by
  obtain ⟨hn, hj, hg⟩ := h.test _ hy (Supported.frame h.center.narrow _) hp
  have hj' : Price 0 (p.row c (b.J (p.frame c y))) := by
    apply price_pi_iff.mpr
    intro i
    rw [Pins.row, ← hb.J.ip, ← V.conj_ip]
    zprice [hj i]
  have hy' : Price 0 y := by
    rw [← h.center.coords hb y]
    zprice [h.center.inverse, hj']
  apply hn.2
  rw [frame_ip, ← hb.herm.pairing_mulVec]
  have hs : Price 0 (star y) := price_pi_iff.mpr fun i => show Price 0 (star (y i)) by zprice [hy']
  zprice [hs, hy', h.center.high]

private theorem Tests.unit (h : b.Tests c u) (hb : b.Good) : IsUnit (p.gram u c) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro y y' he
  by_contra hn
  let v := p.frame c (y - y')
  have hv : v ≠ 0 := fun e => sub_ne_zero.mpr hn <| h.center.injective hb (e.trans (frame_zero c).symm)
  obtain ⟨z, hp, _⟩ := size_witness v hv
  apply no_test h hb (z • (y - y')) _ (by rw [frame_smul]; exact hp)
  rw [row_frame, Matrix.mulVec_smul, Matrix.mulVec_sub, he, sub_self, smul_zero]

private theorem Tests.gram_unit (h : b.Tests c u) (hb : b.Good) : IsUnit (p.gram u u).det := by
  have hi : Function.Injective (p.gram c u).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, ← gram_conjTranspose]
    exact (h.unit hb).star
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro y y' he
  have he' : p.frame u (y - y') = 0 := by
    apply (V.ip_self_eq_zero _).mp
    rw [frame_ip, row_frame, Matrix.mulVec_sub, he, sub_self, dotProduct_zero]
  rw [frame_sub, sub_eq_zero] at he'
  apply hi
  rw [← row_frame, ← row_frame, he']

theorem Tests.chart (h : b.Tests c u) (hb : b.Good) :
    ∃ x, b.Fits ⟨c, x⟩ ∧ ∀ v, x v = v ↔ p.row u v = 0 := by
  let x v := v - p.frame u ((p.gram u u)⁻¹ *ᵥ p.row u v)
  have hx : Herm x := by
    have hz := (CoOp.id p).sub (CoOp.crossbar u u ((p.gram u u)⁻¹))
    rw [Matrix.conjTranspose_nonsing_inv, gram_conjTranspose] at hz
    exact hz
  have hw v : p.row u (x v) = 0 := by
    unfold x
    rw [row_sub, row_frame, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (h.gram_unit hb),
      Matrix.one_mulVec, sub_self]
  have he v : x v = v ↔ p.row u v = 0 :=
    ⟨fun e => e ▸ hw v, fun e => by simp [x, e]⟩
  have hi v : x (x v) = x v := (he _).mpr (hw _)
  have hn v : b.Narrow (v - x v) := by
    unfold x; rw [sub_sub_cancel]; exact Supported.frame h.narrow _
  have wit v' (hv' : b.Narrow v') (ne : x v' ≠ 0) :
      ∃ w : p.V, w.ip v' = (x v').size ∧ p.row u w = 0 ∧ b.Narrow w ∧ ExactPrice 0 w := by
    obtain ⟨z, hp, he'⟩ := size_witness _ ne
    refine ⟨_, ?_, ?_, ?_, hp⟩
    · rw [← he', ← hx.ip, hx.map_smul, hi]
    · rw [row_smul, hw, smul_zero]
    · exact Supported.smul (by simpa using hv'.sub (hn v')) z
  refine ⟨x, ⟨h.center, hx, hi, hn, ?_, ?_, ?_, ?_⟩, he⟩
  · intro v
    obtain ⟨t, ht⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (h.unit hb) (p.row u v)
    refine ⟨t, v - p.frame c t, (he _).mpr ?_, add_sub_cancel ..⟩
    rw [row_sub, row_frame, ht, sub_self]
  · intro i
    change Price 0 (x (b.J (c i)))
    by_cases hz : x (b.J (c i)) = 0
    · exact hz.symm ▸ Price.zero
    obtain ⟨w, he, h₁, h₂, h₃⟩ := wit _ ((h.center.narrow i).J b) hz
    have ht := (h.test _ h₁ h₂ h₃).2.1 i
    rw [he] at ht
    zprice [ht]
  · intro i
    change High 0 (x (b.g (c i)))
    by_cases hz : x (b.g (c i)) = 0
    · exact hz.symm ▸ High.zero
    obtain ⟨w, he, h₁, h₂, h₃⟩ := wit _ (hb.keep (h.center.narrow i)) hz
    have ht := (h.test _ h₁ h₂ h₃).2.2 i
    rw [he] at ht
    zprice [ht]
  · intro v hv vn vp
    exact (h.test _ ((he _).mp hv) vn vp).1

variable {chart : TrackChart p ι}

theorem Fits.estimate (hc : b.Fits chart) (hb : b.Good) (i : ι)
    (test : ∀ v, chart.Excited v → b.Narrow v → ExactPrice 0 v →
        Price a (v.ip (b.g (chart.c i)))) :
    Price a (chart.x (b.g (chart.c i))) := by
  by_cases hz : chart.x (b.g (chart.c i)) = 0
  · exact hz.symm ▸ Price.zero
  obtain ⟨z, hp, he⟩ := size_witness _ hz
  have hx := hc.smul (hc.excited (b.g (chart.c i))) z
  have ht := test _ hx ((hc.x_narrow (hb.keep (hc.center.narrow _))).smul z) hp
  rw [← hc.ip hx, he] at ht
  zprice [ht]

theorem Fits.sharp_x (hc : b.Fits chart) {sharp} (hr : b.Respects sharp)
    (h : ∀ v, chart.Excited v → chart.Excited (sharp v)) (v : p.V) :
    sharp (chart.x v) = chart.x (sharp v) := by
  have hx := h _ (hc.excited v)
  apply V.ext_ip'
  intro w
  rw [← hc.ip hx, hc.herm.ip, hr.transpose, hc.ip (h _ (hc.excited w)), hr.transpose]

end TrackBand

/-! ## The center graph -/

namespace TrackBand
variable [DecidableEq ι]

omit [GenericTheory] in
theorem inverse_price_stable {G H : Matrix ι ι KC}
    (hg : G.det ≠ 0) (hp : Price 0 G⁻¹) (hd : High 0 (H - G)) :
    H.det ≠ 0 ∧ Price 0 H⁻¹ := by
  have hback (v) {t} (h : Price t (H *ᵥ v)) : Price t v := by
    have he : v = G⁻¹ *ᵥ (H *ᵥ v - (H - G) *ᵥ v) := by
      rw [Matrix.sub_mulVec, sub_sub_cancel, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hg.isUnit, Matrix.one_mulVec]
    rw [he]
    zprice [he, hp, h, hd]
  have hi : IsUnit H.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    exact eq_of_price fun _ => hback _ (by rw [Matrix.mulVec_sub, huv, sub_self]; exact .zero)
  refine ⟨hi.ne_zero, ?_⟩
  have he : H⁻¹ = G⁻¹ * (1 - (H - G) * H⁻¹) := by
    rw [sub_mul, Matrix.mul_nonsing_inv _ hi, sub_sub_cancel, ← mul_assoc,
      Matrix.nonsing_inv_mul _ hg.isUnit, one_mul]
  zprice [he, hp, hd]

namespace Pic

/- Simultaneously solve for the correction of the center columns (in the
excited space) and for the matrix D. Two equations by compression:
the first tested on the center, the second on the excited space. The
correction feeds back into the second equation via D, but the mixed
column bounds ensure price gain for that path. -/

abbrev Pair (p : Pins) (ι : Type) := (ι → p.V) × Matrix ι ι KC

def cross (s : Pair p ι) := p.mix s.1 s.2

variable (b : TrackBand p) (c : TrackChart p ι) (Y : p.V → p.V)

def hcol (i : ι) := c.x (b.g (c.c i))

def jcol (i : ι) := c.x (b.J (c.c i))

def m (s : Pair p ι) :=
  (b.gram c.c)⁻¹ * (pairing b.g c.c + p.gram (hcol b c) s.1 - p.gram (jcol b c) (cross s))

def step (s : Pair p ι) : Pair p ι :=
  (fun i => Y (p.mix (jcol b c) (m b c s) i + b.J (cross s i) - hcol b c i), m b c s)

variable {b c Y}
variable (g : b.Good) (e : b.Fits c) (r : Resolves b c Y)

omit [GenericTheory] [DecidableEq ι] in
theorem mix_sub (z : ι → p.V) (d f : Matrix ι ι KC) :
    p.mix z d - p.mix z f = p.mix z (d - f) := funext fun _ => (frame_sub ..).symm

omit [DecidableEq ι] in
theorem cross_sub {s t : Pair p ι} (hs : Price a s) (ht : Price a t)
    {d} (hst : Price d (s - t)) : Price (d + a) (cross s - cross t) := by
  have he : p.mix s.1 t.2 - p.mix t.1 t.2 = p.mix (s.1 - t.1) t.2 := by
    funext i
    unfold Pins.mix
    simp only [Pi.sub_apply, frame_def, smul_sub, Finset.sum_sub_distrib]
  unfold cross
  rw [← sub_add_sub_cancel (p.mix s.1 s.2) (p.mix s.1 t.2) (p.mix t.1 t.2), mix_sub, he]
  have h₁ : Price d (s.1 - t.1) := hst.fst
  have h₂ : Price d (s.2 - t.2) := hst.snd
  zprice [hs, ht, h₁, h₂]

include e

omit [GenericTheory] in
theorem priceJ : Price 0 (jcol b c) := price_pi_iff.mpr e.mixed_J

theorem m_sub (hp : Price a (hcol b c))
    {s t : Pair p ι} (hs : Price a s) (ht : Price a t)
    {d} (hst : Price d (s - t)) : Price (d + a) (m b c s - m b c t) := by
  have lin (x y z : ι → p.V) :
      p.gram x y - p.gram x z = p.gram x (y - z) :=
    Matrix.ext fun _ _ => (V.ip_sub ..).symm
  unfold m
  rw [← mul_sub, sub_sub_sub_comm, add_sub_add_left_eq_sub, lin, lin]
  have h₁ : Price d (s.1 - t.1) := hst.fst
  zprice [e.center.inverse, priceJ e, hp, h₁, cross_sub hs ht hst]

theorem price_m {s : Pair p ι} {k t}
    (hs : Price a s) (hc : Price k (pairing b.g c.c)) (hp : Price t (hcol b c)) :
    Price (min k (min (a + t) (a + a))) (m b c s) := by
  unfold m cross
  zprice [hs, hc, hp, e.center.inverse, priceJ e]

include g r

theorem basin (ha : 0 < a)
    (hc : Price a (pairing b.g c.c)) (hp : Price a (hcol b c)) :
    BasinZ (step b c Y) {s | Price a s} := by
  have hset : {s : Pair p ι | Price a s} = {s | Price a (s - 0)} := by simp
  rw [hset]
  apply BasinZ.of_price_sub _ ha
  · have hs : Price a (0 : Pair p ι) := .zero
    have hm : Price a (m b c 0) :=
      (price_m e hs hc hp).mono (by simp [ha.le])
    rw [sub_zero]
    refine price_prod_iff.mpr ⟨price_pi_iff.mpr fun i => ?_, hm⟩
    unfold step
    apply r.bound.keep r.herm
    have hu : Price a (cross (0 : Pair p ι) i) := by unfold cross; zprice [hs, ha]
    zprice [priceJ e, hm, g.J_price hu, hp]
  · rw [← hset]
    intro s hs t ht d hst
    have hm := m_sub e hp hs ht hst
    refine price_prod_iff.mpr ⟨price_pi_iff.mpr fun i => ?_, hm⟩
    simp only [step, Prod.fst_sub, Pi.sub_apply]
    rw [← r.herm.map_sub, sub_sub_sub_cancel_right, add_sub_add_comm, ← g.J.map_sub,
      ← Pi.sub_apply, mix_sub, ← Pi.sub_apply]
    apply r.bound.keep r.herm
    exact Price.add (by zprice [priceJ e, hm])
      (g.J_price (price_pi_iff.mp (cross_sub hs ht hst) i))

theorem unique {s t : Pair p ι}
    (hs : High 0 s) (ht : High 0 t) (h₁ : step b c Y s = s) (h₂ : step b c Y t = t) :
    s = t := by
  have hm : High 0 ((pairing b.g c.c, hcol b c), s, t) :=
    high_prod_iff.mpr ⟨high_prod_iff.mpr ⟨e.center.high, high_pi_iff.mpr e.mixed⟩,
      high_prod_iff.mpr ⟨hs, ht⟩⟩
  obtain ⟨a, ha, h⟩ := hm
  exact (basin g e r ha h.fst.fst h.fst.snd).uniq h.snd.fst h.snd.snd h₁ h₂

theorem solves : ∃ s : Pair p ι, High 0 s ∧ step b c Y s = s ∧ ∀ i, b.Narrow (s.1 i) := by
  have hm : High 0 (pairing b.g c.c, hcol b c) :=
    high_prod_iff.mpr ⟨e.center.high, high_pi_iff.mpr e.mixed⟩
  obtain ⟨a, ha, h⟩ := hm
  obtain ⟨s, hs, hf, hlim⟩ :=
    (basin g e r ha h.fst h.snd).convs_exists (x := 0) (show Price a (0 : Pair p ι) from .zero)
  let z (n : ℕ) := (step b c Y)^[n] 0
  have hw (n : ℕ) : ∀ i, b.Narrow ((z n).1 i) := by
    induction n with
    | zero => exact fun _ => Supported.zero
    | succ n ih =>
      intro i
      rw [show z (n + 1) = step b c Y (z n) from Function.iterate_succ_apply' ..]
      refine r.narrow (Supported.sub (Supported.add (Supported.frame (fun j => ?_) _)
        ((Supported.frame ih _).J _)) ?_)
      · exact e.x_narrow ((e.center.narrow j).J _)
      · exact e.x_narrow (g.keep (e.center.narrow _))
  refine ⟨s, ⟨a, ha, hs⟩, hf, fun i => Supported.of_vanish fun j hj =>
    zero_of_price fun t => ?_⟩
  obtain ⟨n, hn⟩ := (hlim t).exists
  have hd : Price t ((z n).1 i - s.1 i) := price_pi_iff.mp hn.fst i
  have hc := hd.pin_apply j
  rw [V.sub_apply, (hw n i).vanish hj, zero_sub, price_neg_iff] at hc
  exact hc

theorem fixed_iff (s : Pair p ι) (hs : ∀ i, c.Excited (s.1 i)) :
    step b c Y s = s ↔ ∀ i,
      b.g ((c.c + s.1) i) = b.J (p.frame (c.c + s.1) (s.2.col i)) := by
  let z i := b.g ((c.c + s.1) i) - b.J (p.frame (c.c + s.1) (s.2.col i))
  have gu := e.center.det.isUnit
  have ce i : c.Excited (cross s i) := e.frame hs _
  have gc : p.gram c.c z = b.gram c.c * (m b c s - s.2) := by
    rw [m, mul_sub, ← mul_assoc, Matrix.mul_nonsing_inv _ gu, one_mul]
    ext i j : 1
    change (c.c i).ip (z j) =
      (c.c i).ip (b.g (c.c j)) + (c.x (b.g (c.c i))).ip (s.1 j) -
      (c.x (b.J (c.c i))).ip (cross s j) -
      (b.gram c.c *ᵥ (s.2.col j)) i
    unfold z
    rw [add_frame, Pi.add_apply, g.herm.map_add, g.J.map_add, V.ip_sub, V.ip_add, V.ip_add,
      e.ip' (hs j), e.ip' (ce j), g.gram_mulVec, Pins.row, g.J.ip, g.herm.ip]
    change _ - (_ + (c.c i).ip (b.J (cross s j))) = _
    abel
  have gy (he : m b c s = s.2) (i) : Y (z i) = s.1 i - (step b c Y s).1 i := by
    have hu : Y (b.g (s.1 i)) = s.1 i := by rw [← hs i, r.right]
    have hm : p.mix (jcol b c) s.2 i = c.x (b.J (p.frame c.c (s.2.col i))) := by
      rw [g.J.map_frame, e.herm.map_frame]; rfl
    dsimp only [step, hcol, z]
    rw [he, hm, Pi.add_apply, add_frame, g.herm.map_add, g.J.map_add,
      r.herm.map_sub, r.herm.map_sub, r.herm.map_add, r.herm.map_add,
      r.herm.map_add, r.on, r.on, hu]
    change (_ + _) - (_ + Y (b.J (cross s i))) = _
    abel
  constructor
  · intro h i
    have hm : m b c s = s.2 := congrArg Prod.snd h
    rw [hm, sub_self, mul_zero] at gc
    apply sub_eq_zero.mp
    apply V.ext_ip
    intro v
    change v.ip (z i) = _
    obtain ⟨t, w, hw, rfl⟩ := e.span v
    have hr : p.row c.c (z i) = 0 :=
      funext fun j => congrArg (fun x => x j i) gc
    rw [V.add_ip, frame_ip, hr, dotProduct_zero, ← e.ip hw,
      ← r.left (z i), gy hm, h, sub_self, g.herm.map_zero, e.herm.map_zero]
    simp
  · intro h
    have hz i : z i = 0 := sub_eq_zero.mpr (h i)
    have hm : m b c s = s.2 := by
      have hr : p.gram c.c z = 0 := Matrix.ext fun i j => by
        change (c.c i).ip (z j) = 0
        rw [hz, V.ip_zero]
      rw [gc] at hr
      apply sub_eq_zero.mp
      rw [← one_mul (m b c s - s.2), ← Matrix.nonsing_inv_mul _ gu,
        mul_assoc, hr, mul_zero]
    refine Prod.ext (funext fun i => ?_) hm
    symm
    apply sub_eq_zero.mp
    rw [← gy hm, hz, r.herm.map_zero]

theorem fixed {z : ι → p.V} {D : Matrix ι ι KC}
    (hx : ∀ i, c.Excited (z i - c.c i))
    (eqn : ∀ i, b.g (z i) = b.J (p.frame z (D.col i))) :
    step b c Y (z - c.c, D) = (z - c.c, D) := by
  rw [fixed_iff g e r _ hx]
  simpa using eqn

end Pic

/-! ## Graph properties -/
variable {b : TrackBand p} {c : TrackChart p ι} {f : TrackGraph p ι}
variable (g : b.Good) (e : b.Fits c)

include g e
theorem close_center {w : ι → p.V} (hn : ∀ i, b.Narrow (w i)) (hh : High 0 w)
    (hx : ∀ i, c.Excited (w i)) : b.Center (c.c + w) := by
  have per (A : p.V → p.V) (ha : Herm A) (hp : OpBound 0 A)
      (h : ∀ i, Price 0 (c.x (A (c.c i)))) :
      High 0 (pairing A (c.c + w) - pairing A c.c) := by
    refine high_matrix_iff.mpr (fun i j => ?_)
    change High 0 (((c.c + w) i).ip (A ((c.c + w) j)) - (c.c i).ip (A (c.c j)))
    rw [Pi.add_apply, Pi.add_apply, V.add_ip, ha.map_add, V.ip_add,
      add_assoc, add_sub_cancel_left, V.ip_add,
      ← ha.ip (c.c i), ← e.ip' (hx j), ← e.ip (hx i) (A (c.c j))]
    zprice [h i, h j, hh, hp.val ha (w j)]
  have hj : High 0 (b.gram (c.c + w) - b.gram c.c) :=
    per _ g.J g.J_bound e.mixed_J
  obtain ⟨hd, hi⟩ := inverse_price_stable e.center.det e.center.inverse hj
  refine ⟨fun i => (e.center.narrow i).add (hn i), fun i => ?_, hd, ?_, hi, ?_⟩
  · rw [Pi.add_apply]; zprice [e.center.price i, hh]
  · simpa using hj.price.add e.center.gram_price
  · simpa using (per _ g.herm g.bound (fun i => (e.mixed i).price)).add e.center.high

variable [ExpansionTheory]

omit g e [GenericTheory] [ExpansionTheory] in
theorem Graph.high_pair (hf : b.Graph c f) : High 0 (f.z - c.c, f.d) :=
  high_prod_iff.mpr ⟨high_pi_iff.mpr hf.small, hf.high⟩

theorem unique_graph (hf : b.Graph c f) {z : ι → p.V} {D : Matrix ι ι KC}
    (hx : ∀ i, c.Excited (z i - c.c i))
    (eqn : ∀ i, b.g (z i) = b.J (p.frame z (D.col i)))
    (hh : High 0 (z - c.c, D)) :
    z = f.z ∧ D = f.d := by
  obtain ⟨Y, r⟩ := resolver g e
  have h := Pic.unique g e r hh (Graph.high_pair hf) (Pic.fixed g e r hx eqn)
    (Pic.fixed g e r hf.excited hf.invariant)
  exact ⟨sub_left_inj.mp (congrArg Prod.fst h), congrArg Prod.snd h⟩

theorem graph : ∃! f, b.Graph c f := by
  obtain ⟨Y, r⟩ := resolver g e
  obtain ⟨s, hs, hfix, hn⟩ := Pic.solves g e r
  have hx i : c.Excited (s.1 i) := by rw [← hfix]; exact r.excited _
  have hinv := (Pic.fixed_iff g e r s hx).mp hfix
  have hf : b.Graph c ⟨c.c + s.1, s.2⟩ := {
    center := close_center g e hn hs.fst hx
    small i := by simpa using high_pi_iff.mp hs.fst i
    excited i := by simpa using hx i
    high := hs.snd
    invariant := hinv
  }
  refine ⟨_, hf, ?_⟩
  rintro ⟨z, d⟩ (hf' : b.Graph _ _)
  obtain ⟨hz, hd⟩ := unique_graph g e hf hf'.excited hf'.invariant hf'.high_pair
  exact congrArg₂ TrackGraph.mk hz hd

theorem refine_graph (hf : b.Graph c f)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (center : Price a (pairing b.g c.c)) (mixed : ∀ i, Price t (c.x (b.g (c.c i)))) :
    (∀ i, Price (min a t) (f.z i - c.c i)) ∧ Price (min a (2 * t)) f.d := by
  obtain ⟨Y, r⟩ := resolver g e
  have hfix := Pic.fixed g e r hf.excited hf.invariant
  have hcol : Price t (Pic.hcol b c) := price_pi_iff.mpr mixed
  have bs := Pic.basin g e r (lt_min ha ht) (center.mono (min_le_left _ _))
    (hcol.mono (min_le_right _ _))
  have hpair : Price (min a t) (f.z - c.c, f.d) := by
    rw [Pic.unique g e r hf.high_pair ⟨_, lt_min ha ht, bs.mem⟩ hfix bs.fixed]
    exact bs.mem
  refine ⟨price_pi_iff.mp hpair.fst, ?_⟩
  have hd : Pic.m b c (f.z - c.c, f.d) = f.d := congrArg Prod.snd hfix
  rw [← hd]
  refine (Pic.price_m e hpair center hcol).mono (le_min (min_le_left _ _) (le_min ?_ ?_))
  · rw [← min_add_add_right]; gcongr <;> linarith only [ht]
  · rw [← two_mul, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr; linarith only [ha]

theorem graph_real (hf : b.Graph c f)
    {sharp} (hr : b.Respects sharp) (hcr : c.Real sharp) :
    (∀ i, sharp (f.z i) = f.z i) ∧ (∀ i j, conj (b.gen f i j) = b.gen f i j) := by
  let z i := sharp (f.z i)
  let D := Matrix.of fun i j => -conj (f.d i j)
  have hw i : z i - c.c i = sharp (f.z i - c.c i) := by rw [hr.map_sub, hcr.c_real]
  have hx i : c.Excited (z i - c.c i) := by
    unfold TrackChart.Excited
    rw [hw, ← hcr.x_real, hf.excited]
  have hh : High 0 (z - c.c, D) := by
    refine high_prod_iff.mpr ⟨high_pi_iff.mpr fun i => ?_,
      high_matrix_iff.mpr fun i j => ?_⟩
    · simp only [Pi.sub_apply, hw]; zprice [hr.val (f.z i - c.c i), hf.small i]
    · change High 0 (-conj (f.d i j)); zprice [hf.high]
  have hinv i : b.g (z i) = b.J (p.frame z (D.col i)) := by
    have hd : D.col i = (-1 : KC) • star (f.d.col i) := by rw [neg_smul, one_smul]; rfl
    unfold z
    rw [← hr.g, hf.invariant, hr.J, hr.frame, hd,
      frame_smul, neg_smul, one_smul, g.J.map_neg]
  obtain ⟨hz, hD⟩ := unique_graph g e hf hx hinv hh
  refine ⟨fun i => congrFun hz i, ?_⟩
  intro i j
  have hd : -conj (f.d i j) = f.d i j := congrArg (fun M => M i j) hD
  rw [gen, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, KC.conj_I, KC.conj_ofK,
    neg_mul, neg_mul, ← mul_neg, hd]

end TrackBand

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
