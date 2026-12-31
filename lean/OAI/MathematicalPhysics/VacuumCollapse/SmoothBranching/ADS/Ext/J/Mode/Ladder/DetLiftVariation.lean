module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.DetLiftCounter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.DetLiftTT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.LiftRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI

/-!
# The marked wave, slope normalization and ray primitive

We use the packet solve and TT algebra for the forced Jacobi equation
of the ideal leg. The result includes a polynomial secular coefficient.
Rescale and identify the actual ideal marked wave by clean uniqueness;
the slope counterterm also has a polynomial representation.

In phase space we have a transport equation with the contraction against
the test as source, up to a mean related to the secular coefficient.
When the test is silenced, we bound that mean by sampling quantum numbers.
Thus (with this small error) we have a ray primitive — and not just for
one leg. The packet solve gives this very primitive in the symbol of
the marked wave for every choice of spin, sign, pitch and oscillator
parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] {g : Setup} {ℓ : K} {L : MF}

namespace Row
variable (r : Row g)

abbrev a : KC := (r.amp : KC)
abbrev X : MF := wave0 g.s r.r
def post (ℓ : K) : MF := r.a⁻¹ • r.slot ℓ
def meter (ℓ : K) (L : MF) : KC := if ℓ = 0 then g.s.ideal.a L r.r else 0
def mark (ℓ : K) (L : MF) : MF :=
  (g.p.rest.answer (r.post ℓ) (g.p.rest.D2 L r.X) (r.meter ℓ L)).1

theorem tag_zero (g : Setup) (k : K) : (tag g.s k).ell = 0 ↔ k = 0 := by
  simp [tag_twist, (tau_pos g).ne', g.valid.clk.fast_pos.ne']

theorem reed : g.s.ideal.reed r.note = r.r := by
  unfold Frame.reed
  have : g.s.ideal.α = 0 := rfl
  simp [this]
  rfl

variable [ModeTheory]

theorem a_ne : r.a ≠ 0 := by simpa [a] using r.amp_ne

theorem scaled : r.X = r.a • r.wave :=
  r.ideal.X.trans (IsScalarTower.algebraMap_smul KC r.amp r.wave).symm

theorem marked (k : K) : var0 g.s k L r.r = r.mark (tag g.s k).ell L := by
  unfold var0 waveVar mark post meter slot
  change (if k = 0 then g.s.ideal.XVar L r.note else _) = _
  simp only [tag_zero]
  split
  · rw [Keyboard.XVar, r.reed]
    have e : g.s.ideal.pin r.note = r.a⁻¹ • g.p.dual r.note := by
      rw [a, ← KC.ofK_inv]
      exact r.ideal.pin.trans (IsScalarTower.algebraMap_smul KC _ _).symm
    rw [e]; rfl
  · rw [smul_zero]; rfl

variable (h : g.p.rest.FieldLaws)
include h

theorem rescale {f u : MF} {b c}
    (hu : g.p.rest.Clean (r.label ℓ) (r.slot ℓ) f b u c) :
    g.p.rest.Clean (r.label ℓ) (r.post ℓ) (r.a • f) b (r.a • u) (r.a ^ 2 * c) := by
  have hu := h.clean_pin_smul (h.clean_smul hu r.a) (inv_ne_zero r.a_ne)
  have e : conj r.a = r.a := KC.conj_ofK _
  rw [map_inv₀, e, inv_mul_cancel_left₀ r.a_ne, div_inv_eq_mul, mul_comm (_ * c), ← mul_assoc, ← sq] at hu
  exact hu

variable [LightTheory]

variable [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory]
variable [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem X_clean : g.p.rest.Clean (r.label 0) (r.post 0) 0 1 r.X 0 := by
  have e := r.waveClean h
  rw [← r.label_zero, ← r.slot_zero] at e
  rw [r.scaled]
  simpa [wave] using r.rescale h e

def isClean (ℓ : K) (L : MF) (c : KC) : Prop :=
  g.p.rest.Clean (r.label ℓ) (r.post ℓ) (g.p.rest.D2 L r.X)
    (r.meter ℓ L) (r.mark ℓ L) c

theorem transfer {u : MF} {c : KC}
    (hu : g.p.rest.Clean (r.label ℓ) (r.slot ℓ) (g.p.rest.D2 L r.wave) 0 u c) :
    r.mark ℓ L = r.a • (u + r.meter ℓ L • r.wave) ∧
    r.isClean ℓ L (r.a ^ 2 * c) := by
  have v := r.rescale h (r.pin h hu (r.meter ℓ L) fun e => ite_eq_right e)
  rw [h.D2_comm L, ← h.D2_smul (Counter.regW r), h.D2_comm, ← r.scaled] at v
  rw [mark, isClean, mark, h.answer_of_clean v]
  exact ⟨rfl, v⟩

end Row

def source0 (p : Plane) (ℓ : K) (L : MF) : Response :=
  response p ℓ 0 618 (resonant p L)

/-- Phase primitive on ray space. -/
def ray (p : Plane) (ℓ : K) (L : MF) : Response :=
  fun z => -KC.I * source0 p ℓ L z

def Row.slim (r : Row g) (ℓ : K) (L : MF) :=
  (r.a * r.q)⁻¹ • r.mark ℓ L

omit [Request] [Design] [Forecast] in
theorem turn_source (p : Plane) (ℓ : K) (L : MF) (z : PathPoint) :
    KC.I * ray p ℓ L z = source0 p ℓ L z := by
  rw [ray, ← mul_assoc, mul_neg, KC.I_mul_I, neg_neg, one_mul]

theorem Row.fatten [ModeTheory] (r : Row g) :
    r.mark ℓ L = (r.a * r.q) • r.slim ℓ L :=
  (smul_inv_smul₀ (mul_ne_zero r.a_ne r.cne) _).symm

/-- Output for the variation. -/
structure Turn (g : Setup) (ℓ : K) (L : MF) : Prop where
  tensor : Tensor g ℓ 643 (fun r => r.slim ℓ L)
    (fun z => source0 g.p ℓ L z • principalWave g.p g.σ z)
  symbol : Symbol g ℓ 619 (source0 g.p ℓ L)
  polynomial :
    ∃ b, Coin g 1236 b ∧ (ℓ ≠ 0 → b = fun _ => 0) ∧
      (∀ r : Row g, r.isClean ℓ L (r.a ^ 2 * r.secular b)) ∧
      ∀ z, transport g.p 0 (source0 g.p ℓ L) z + g.p.clockRate z.t * resonant g.p L z =
        g.p.clockRate z.t * b (face g.p z)

theorem Turn.clean (t : Turn g ℓ L) (r : Row g) :
    ∃ c, g.p.rest.Clean (r.label ℓ) (r.post ℓ) (g.p.rest.D2 L r.X)
      (r.meter ℓ L) (r.mark ℓ L) c :=
  let ⟨_, _, _, h, _⟩ := t.polynomial; ⟨_, h r⟩

theorem Setup.laws [ProfileTheory] [PlaneTheory] (g : Setup) :
    g.p.rest.FieldLaws := g.geometry.valid.field

section
variable [ModeTheory] [LightTheory]
variable [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory]
variable [FilterTheory] [IntegrationTheory] [GenericTheory]

private theorem metered (h : Bud g.s ℓ L) :
    Tensor g ℓ 643
      (fun r => (r.q : KC)⁻¹ • r.meter ℓ L • r.wave)
      (fun _ => 0) := by
  by_cases e : ℓ = 0
  · subst ℓ
    obtain ⟨c, hc, eq⟩ := Counter.cash h
    refine Tensor.inv (F := fun z => c (face g.p z) • principalWave g.p g.σ z) ?_
    refine ⟨fun i j => ( (Counter.atom i j).mul_coin hc ).cong (fun r X => ?_) (fun _ => rfl)⟩
    rw [eq, Row.meter, ite_eq_left rfl]; rfl
  · simp only [Row.meter, ite_eq_right e, zero_smul, smul_zero]
    exact .zero

theorem variation [ProfileTheory] (a : Admissible g ℓ) (h : Bud g.s ℓ L) : Turn g ℓ L := by
  have packet : Tensor g ℓ 196 (small (fun r => g.p.rest.D2 L r.wave))
      (mixedSource g.p g.σ L) := Tensor.wave.vary h
  have s := h.gaussian.sym
  obtain ⟨u, b, t, clean⟩ := packet.solve g.laws a fun r =>
    g.laws.sym_D2 (.of_uniform h.twig.uniform) (Counter.regW r) s r.analysis.wave_light.sym
  obtain ⟨A, hA, T⟩ := t.field
  have e : -g.σ ≠ g.σ := by rcases g.spin with e|e <;> rw [e] <;> norm_num
  rw [effective_mixed g s hA g.spin, effective_mixed g s hA g.spin.neg,
    ite_eq_left rfl, ite_eq_right e, show (0 : Response) = (fun _ => 0) from rfl, response_zero, sub_self] at T
  have C := fun r => Row.transfer r g.laws (clean r)
  refine ⟨?_, T.2.1, b, t.sec, t.off, fun r => (C r).2, T.2.2⟩
  refine ((T.1.mono (by decide)).add (metered h)).cong (fun r => ?_) (fun z => ?_)
  · rw [Row.slim, (C r).1, mul_inv_rev, mul_smul,
      inv_smul_smul₀ r.a_ne, smul_add]; rfl
  · rw [leading, zero_smul, add_zero, add_zero]; rfl

theorem Row.listened [ProfileTheory] [CombatTheory] (r : Row g)
    (h : Bud g.s 0 L) {c} (hc : r.isClean 0 L c) :
    c = (chalk g.s).P L r.r := by
  have W := r.X_clean g.laws
  unfold Row.isClean at hc
  rw [g.laws.sec_solution hc.toSolution W.toSolution, zero_mul, add_zero]
  change g.p.rest.trio L r.X (bar r.X) = g.s.ideal.P L r.r
  rw [Keyboard.P, r.ideal.center]
  have p := W.profile
  have w : Wear 0 L := ⟨.of_uniform h.twig.uniform, h.twig.flo, h.gaussian.sym⟩
  have x : Wear (r.label 0) r.X := ⟨p.reg, p.flo, W.light.sym⟩
  have y : Wear (-(r.label 0)) (bar r.X) := ⟨p.bar.reg, p.bar.flo, x.sym.bar⟩
  exact CombatTheory.trio g.geometry.valid w x y
    (by rw [zero_add, add_neg_cancel]; exact ⟨rfl, .zero⟩) (.inr (.inl p.short))

end

theorem price_n (s : Stage) : ExactPrice (-s.bandN) s.n := by
  simpa [Params.n, Params.fy] using ExactPrice.mon (-s.bandN)

/-- Quantum numbers close to the classical data. -/
structure Sample (r : Row g) (z : PathPoint) : Prop where
  charge : ExactPrice (-g.s.bandN) r.q
  fits : z.Fits
  pitch : z.y = r.y
  energy : Price g.s.bandN (radius2 g.p z - r.energy)

namespace Sample

variable {r : Row g} {z : PathPoint}

theorem diff (h : Sample r z) (i : Fin 4) (hi : i ≠ 3) :
    Price g.s.bandN (face g.p z i - r.desk i) := by
  fin_cases i
  · change Price _ (z.y - r.y)
    simp [h.pitch]
  · exact h.energy
  · change Price _ (0 - r.q⁻¹)
    simpa using h.charge.low.inv.neg
  · contradiction

variable [PlaneTheory]

theorem classical (h : Sample r z) (i : Fin 4) (_ : i ≠ 3) :
    Price 0 (face g.p z i) := (g.price_face h.fits).apply i

theorem quantum (h : Sample r z) (i : Fin 4) (hi : i ≠ 3) : Price 0 (r.desk i) := by
  simpa using (h.classical i hi).sub ((h.diff i hi).mono (by eprice [g.s.weight_pos]))

theorem lip (h : Sample r z) (tight : g.tight) {d b} (c : Coin g d b) :
    Price (g.s.bandN + g.fee d) (b (face g.p z) - b r.desk) :=
  c.lip tight h.classical h.quantum h.diff

end Sample

theorem Setup.sample [PlaneTheory] (g : Setup) (e : g.ε = 1) {z : PathPoint} (hz : z.Fits) :
    ∃ r : Row g, Sample r z := by
  let J := radius2 g.p z
  have j : 0 ≤ J := add_nonneg (sq_nonneg _) (sq_nonneg _)
  let q := g.s.n
  let m := q * J / 2
  have pos : 0 < q := mon_pos _
  have mp : 0 ≤ m := by unfold m; positivity
  obtain ⟨l, hi, h₁, h₂⟩ := IntK.exists_floor m
  have lp : 0 ≤ l := by
    by_contra! h
    exact (hi.add_one_le .zero h).not_gt (mp.trans_lt h₂)
  have small : Price 0 (m - l) := Price.one.of_le (sub_nonneg.mpr h₁)
    (sub_le_iff_le_add'.mpr h₂.le)
  have pc : ExactPrice (-g.s.bandN) q := price_n _
  have pj : Price 0 J := g.price_radius2 hz
  have pitch : z.y * q / q = z.y := mul_div_cancel_right₀ _ pos.ne'
  let r : Row g := {
    r := ((z.y * q, q), g.σ, l)
    spin := rfl
    sign := (abs_of_pos pos).trans (by rw [e, one_mul])
    test := {
      valid := ⟨g.spin, hi, lp⟩
      audible := {
        top := pc.price
        low := pc.low.mono (by eprice [g.s.weight_pos])
        pitch := by
          change Price _ (z.y * q / q)
          rw [pitch]; exact hz.2.1.mono (by eprice [g.s.weight_pos]) }
      level := Price.of_le (a := l) (by unfold m; dprice g.s.weight_pos [pc, pj]) lp h₁
      near := by
        unfold Plane.Λ
        have aux (x : K) : Price g.s.pinR (x - x) := by simp
        exact aux _ } }
  refine ⟨r, pc, hz, pitch.symm, ?_⟩
  change Price _ (J - (2 * l + 1) / |q|)
  rw [abs_of_pos pos, show J - (2 * l + 1) / q = (2 * (m - l) - 1) / q by unfold m; field_simp; ring]
  dprice g.s.weight_pos [small, pc]

/-- Secular coefficient on silenced tests. -/
theorem Row.silence [ModeTheory] (r : Row g)
    (pq : ExactPrice (-g.s.bandN) r.q) {b}
    (h : Price (g.s.fy 0.05) (r.a ^ 2 * r.secular b)) :
    Price g.s.bandN (b r.desk) := by
  rw [Row.secular, ← mul_assoc] at h
  let d := r.a ^ 2 * (r.q : KC) ^ 2
  have nd : d ≠ 0 := mul_ne_zero (pow_ne_zero _ r.a_ne) (pow_ne_zero _ r.cne)
  have hh : Price (g.s.fy 0.05) (d * b r.desk) := h
  have low : Low 0 d := by
    rw [show d = (((2 * |r.q| * g.s.τ)⁻¹ * r.q ^ 2 : K) : KC) by rw [← r.amp_sq]; simp [d, a]]
    have t : Price (-g.narrow) g.s.τ := g.valid.frame.drift.τ_price
    have n := r.ne
    dprice g.s.weight_pos [pq, t, show 2 * |r.q| * g.s.τ ≠ 0 by
      have := tau_pos g; positivity]
  rw [← inv_mul_cancel_left₀ nd (b r.desk)]
  dprice g.s.weight_pos [low, hh]

theorem Setup.rate (g : Setup) : g.w ≤ g.s.ny 0.0001 := by eprice [g.s.weight_pos]

theorem Setup.pay (g : Setup) {d} (hd : d ≤ 2000) :
    g.s.ny (-0.000001) ≤ g.fee d := by
  refine le_trans ?_ (g.fee_anti hd)
  unfold Setup.fee
  norm_num
  eprice [g.s.weight_pos]

variable [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory]
variable [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [ModeTheory] [LightTheory] [ProfileTheory] [CombatTheory]

/-- The complete ray law follows by testing the mean just with
positive-sign, positive-spin legs. -/
theorem Turn.rayLaw (t : Turn g ℓ L) (e : g.ε = 1) (tight : g.tight)
    (h : Bud g.s ℓ L)
    (silent : ℓ = 0 → ∀ r : Row g, Price (g.s.fy 0.05) ((chalk g.s).P L r.r)) :
    Ray g.s ℓ L (ray g.p ℓ L) := by
  have u : UniformZ g.w (ray g.p ℓ L) := .mul' (.const _) (t.symbol.unif tight)
  have p (z : PathPoint) (hz : z.Fits) : Price (g.s.ny (-0.00001)) (ray g.p ℓ L z) := by
    have cheap := (t.symbol.price tight z hz).mono (g.pay (by decide))
    rw [ray]
    dprice g.s.weight_pos [cheap]
  refine ⟨⟨fun z _ => (u.hol z).mono fun _ hx => High.mono hx g.rate,
    fun z hz => ?_⟩, u, ?_, ?_, p, ?_⟩
  · have v := hz.price
    exact (p z ⟨v.fst.fst, v.snd.fst, v.snd.snd⟩).mono (by eprice [g.s.weight_pos])
  · have d := t.symbol.perch
    exact ⟨_, fun _ _ _ => (d.x ..).const_mul _,
      fun _ _ _ => (d.pitch ..).const_mul _, fun _ _ _ => (d.velocity ..).const_mul _⟩
  · intro X a y V k hk
    change ray _ _ _ (angleShift ((X, a), y, V) k) = _
    rw [ray, t.symbol.twist _ _ hk, ray, mul_left_comm, ph,
      mul_zero, mul_zero, add_zero, zero_add]
    rfl
  · intro z hz
    obtain ⟨b, c, off, clean, eq⟩ := t.polynomial
    have small : Price (g.s.ny 0.02) (b (face g.p z)) := by
      by_cases E : ℓ = 0
      · subst ℓ
        obtain ⟨r, s⟩ := g.sample e hz
        have tiny := r.silence s.charge (b := b) (by rw [r.listened h (clean r)]; exact silent rfl r)
        have lip := (s.lip tight c).mono (add_le_add le_rfl (g.pay (by decide)))
        rw [← sub_add_cancel (b _) (b r.desk)]
        dprice g.s.weight_pos [tiny, lip]
      · rw [off E]; exact .zero
    have j : (g.p.clockRate z.t : KC) ≠ 0 := by simpa using (g.exactClock _).ne_zero
    specialize eq z
    rw [resonant, mul_div_cancel₀ _ j, transport, spinShift,
      zero_mul, KC.ofK_zero, mul_zero, zero_mul, sub_zero] at eq
    have E : ride g.p (ray g.p ℓ L) z - castOn g.p L z / 2 =
        (g.p.clockRate z.t * b (face g.p z)) / 2 := by
      unfold ray
      rw [← eq, ride, (HolAt.const _).difZ_mul (t.symbol.reg.holAt z), difZ_const, ride]
      ring
    rw [E]
    dprice g.s.weight_pos [g.exactClock z.t, small]

theorem law {s : Stage} (hs : s.Valid) {k} (hk : OkTag s k)
    (h : Bud s (tag s k).ell L) (silent : Silenced s k L) :
    Ray s (tag s k).ell L (ray s.toPlane (tag s k).ell L) := by
  let g : Setup := ⟨s, hs, 1, 1, .one, .one, True⟩
  exact (variation (g := g) (.tag hk) h).rayLaw rfl trivial h
    (fun e r => silent ((Row.tag_zero g k).mp e) _ r.test)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
