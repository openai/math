module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolySolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Pattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI

/-!
# Polynomial structure of the recurrence

Given sound recurrences for the isolated frequency quantities, we
verify polynomial approximation. At *every* step the raw column
is a packet on an entire set of rows. Offset and mass are
polynomial, like the pairings. The degree accounting here is
crude; all the growth is swallowed in the menu choice.

This completes `PolyTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Det
open scoped Matrix ComplexConjugate
open Pattern

variable [Zoom] [Request] [Design] [Forecast] {g : Setup} {d e : ℕ}

private theorem multiplier (free : ¬g.tight) {w : ℝ} {f : K4 → KC}
    (h : Pattern.Multiplier w d f) : Material g 0 d f := by
  obtain ⟨a, ta, r⟩ := h
  have t (i : ℕ) : Thread g 0 0 (a i) := by
    refine ⟨.of_uniform (ta i).regular, fun s k hk => ?_,
      fun h => (free h).elim, fun h => (free h).elim⟩
    rw [mul_comm _ k, (ta i).periodic _ _ hk]
    simp
  rw [funext r]
  simp only [KC.smul_def, KC.ofK_pow]
  refine Material.sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  exact ((Material.radius.pow i).mul0 (.angle (t i))).mono (by omega)

namespace Piece

variable {f f' : Family g}

theorem sum {ι : Type*} {s : Finset ι} {f : Row g → K4 → ι → KC}
    (h : ∀ i ∈ s, Piece g 0 d (fun r X => f r X i)) :
    Piece g 0 d (fun r X => ∑ i ∈ s, f r X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem scale (h : Piece g 0 d f) {b} (hb : Cash g e b) :
    Piece g 0 (d + e) (fun r X => b r * f r X) := by
  obtain ⟨_, hb, m⟩ := hb
  exact (h.mul hb.op).cong fun _ _ => by rw [m]

end Piece

def Bill (g : Setup) (d : ℕ) (f : Row g → K) : Prop :=
  Cash g d (fun r => f r)

namespace Bill

variable {f f' : Row g → K}

theorem cash (h : Bill g d f) : Cash g d (fun r => f r) := h

theorem mono (h : Bill g d f) (le : d ≤ e) : Bill g e f := h.cash.mono le

theorem cong (h : Bill g d f) (e : ∀ r, f r = f' r) : Bill g d f' :=
  funext e ▸ h

theorem add (h : Bill g d f) (h' : Bill g d f') :
    Bill g d (fun r => f r + f' r) := (h.cash.add h'.cash).cong fun _ => (KC.ofK_add ..).symm

theorem sub (h : Bill g d f) (h' : Bill g d f') :
    Bill g d (fun r => f r - f' r) := (h.cash.sub h'.cash).cong fun _ => (KC.ofK_sub ..).symm

theorem mul (h : Bill g d f) (h' : Bill g e f') :
    Bill g (d + e) (fun r => f r * f' r) :=
  (h.cash.mul h'.cash).cong fun _ => (KC.ofK_mul ..).symm

theorem ofRe {b} (h : Cash g d b) : Bill g d (fun r => (b r).re) := h.re

variable (free : ¬g.tight)
include free

theorem const (b : K) : Bill g d (fun _ => b) := Cash.const' free _

theorem times (h : Bill g d f) (b : K) : Bill g d (fun r => f r * b) :=
  h.mul (e := 0) (.const free b)

theorem left (h : Bill g d f) (b : K) : Bill g d (fun r => b * f r) :=
  (h.times free b).cong fun _ => mul_comm ..

theorem meter : Bill g 1 (fun r => (2 * r.q * g.s.τ)⁻¹) := by
  have i : Bill g 1 (fun r => r.q⁻¹) := Cash.inv
  refine (i.times free (2 * g.s.τ)⁻¹).cong fun _ => ?_
  simp only [mul_inv]
  ring

theorem ratio (h : Bill g d f) :
    Bill g (d + 1) (fun r => f r / (2 * r.q * g.s.τ)) :=
  (h.mul (meter free)).cong fun _ => (div_eq_mul_inv ..).symm

theorem base : Bill g 3 (fun r => g.s.baseKey r.r) := by
  have y : Bill g 1 (fun r => r.y) := Cash.pitch
  have j : Bill g 1 (fun r => r.energy) := Cash.energy
  have q : Bill g 1 (fun r => r.q) := Cash.charge free
  have u := (((y.mul y).mul q).times free (-g.s.c)).sub (.const free (g.σ * g.s.Ω))
  refine (u.sub (((j.mul q).times free (g.s.Φ / 2)).mono (by decide))).cong fun r => ?_
  rw [Plane.baseKey, r.spin, r.energy_eq, r.sign]
  have h := r.ne
  unfold Row.y
  field_simp
  ring

theorem carrier (D : Data) (h : Bill g d f) (hd : 3 ≤ d) (i : Fin 4) :
    Bill g d (fun r => D.carrier g.s r.r (f r) i) := by
  have u := h.left free g.s.τ
  fin_cases i
  · exact (((base free).mono hd).add u).left free _
  · exact .const free 0
  · exact .const free 0
  · exact u

end Bill

theorem Piece.unscale (free : ¬g.tight) {f : Family g}
    (h : Piece g 0 d (fun r X => r.scaleDown * f r X)) :
    Piece g 0 (d + 2) f := by
  have q := Cash.charge free
  refine (h.scale (q.mul q)).cong fun r _ => ?_
  rw [← sq, Row.scaleDown, mul_inv_cancel_left₀ (pow_ne_zero _ r.cne)]

namespace Bundle

variable {f f' : Row g → MF}

theorem sub (h : Bundle g 0 d f) (h' : Bundle g 0 d f') :
    Bundle g 0 d (fun r => f r - f' r) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  simp only [sub_eq_add_neg]
  exact ⟨_, h.add h'.neg⟩

variable [PlaneTheory] [LightTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem wave : Bundle g 0 2 (fun r => g.p.wave r.note) := ⟨_, Tensor.wave⟩

variable (free : ¬g.tight)
include free

theorem jet (h : Bundle g 0 d f) (a : Invoice.Spot) :
    Piece g 0 (d + 6) (fun r X => jet4 (f r) X a) :=
  let ⟨_, h⟩ := h; Piece.unscale free ⟨_, h.jet a⟩

theorem density (h : Bundle g 0 d f) :
    Bundle g 0 (d + 142) (fun r => g.p.rest.L (f r)) := by
  obtain ⟨_, h⟩ := h
  exact Bundle.intro fun i j => Piece.unscale free ⟨_, h.density.part i j⟩

theorem boost (h : Bundle g 0 d f) (D : Data) {δ} (hb : Bill g d δ) (hd : 6 ≤ d) (a) :
    Piece g 0 (4 * d) (fun r X => boosted (D.carrier g.s r.r (δ r)) (jet4 (f r) X) a) := by
  have c := fun i => (hb.carrier free D (by omega) i).cash
  have j := h.jet free
  have j₀ := fun a => (j a).mono (by omega : d + 6 ≤ 4 * d)
  have j₁ := fun i a => ((j a).scale ((Cash.const' (d := 0) free KC.I).mul (c i))).mono
    (by omega : _ ≤ 4 * d)
  cases a with
  | v i j => exact j₀ (.v i j)
  | d _ _ _ => exact (j₀ _).add (j₁ ..)
  | dd k l i s =>
    simp only [boosted, sub_eq_add_neg]
    exact (((j₀ _).add (j₁ ..)).add (j₁ ..)).add
      ((((j _).scale ((c k).mul (c l))).mono (by omega)).neg)

theorem drive (h : Bundle g 0 d f) {D : Data} (ord : Pattern.Order g.s D)
    {δ} (hb : Bill g d δ) (hd : g.s.m.v 230.073 + 600 ≤ d) :
    Bundle g 0 (5 * d) (fun r => D.drive g.s r.r (δ r) (f r)) := by
  refine Bundle.sub ?_ ((h.density free).mono (by omega))
  refine intro fun i j => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Piece.sum fun a _ => ?_
  exact (((h.boost free D hb (by omega) a).mul (multiplier free (ord.load a i j)).op).mono
    (by omega)).cong fun _ _ => mul_comm ..

variable [IntegrationTheory] [GenericTheory] [ProfileTheory]

theorem answer (h : Bundle g 0 d f) (hs : ∀ r, SymF (f r)) :
    Bundle g 0 (d + 428) (fun r => (g.p.rest.answer (g.p.dual r.note) (f r) 1).1) ∧
    Cash g (2 * (d + 425)) (fun r => (g.p.rest.answer (g.p.dual r.note) (f r) 1).2) := by
  obtain ⟨_, t⟩ := h
  have s : Tensor g 0 (d + 2) (small f) (fun _ => 0) := by
    refine t.inv.inv.cong (fun _ => ?_) (fun _ => rfl)
    rw [smul_smul, ← sq, inv_pow]; rfl
  have law := g.geometry.valid.field
  obtain ⟨u, b, o, C⟩ := s.solve law .zero hs
  have ans (r : Row g) := law.answer_of_clean (r.pin law (C r) 1 (by simp))
  simp only [Row.slot_zero, one_smul] at ans
  simp only [ans]
  have q := Cash.charge free
  constructor
  · refine Bundle.add (Bundle.intro fun i j => ?_) (wave.mono (by omega))
    obtain ⟨_, _, T, -⟩ := o.field
    refine ((Piece.scale ⟨_, T.part i j⟩ q)).cong fun r X => ?_
    simp only [lightScale, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ r.cne]
  · simp only [Row.secular, sq]
    exact ((q.mul q).mul o.sec.cash).mono (by omega)

end Bundle

variable [PlaneTheory] [LightTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem Piece.pair {f f'} (h : Piece g 0 d f) (h' : Piece g 0 e f') :
    Cash g (3 * (d + e)) (fun r => pave (fun X => conj (f r X) * f' r X)) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; h.pair h'

theorem Bundle.listen {f f'} (h : Bundle g 0 d f) (h' : Bundle g 0 e f') :
    Cash g (3 * (d + e)) (fun r => listen (f r) (f' r)) := by
  simp only [J.listen, couple, EE.pair, pave_sum]
  exact Cash.sum fun i _ => Cash.sum fun j _ => (h.part i j).pair (h'.part i j)

/-! ## Polynomial trials -/

structure Listed (g : Setup) (d : ℕ) (t : Row g → Trial) : Prop where
  depth : g.s.m.v 230.073 + 600 ≤ d
  offset : Bill g d (fun r => (t r).offset)
  field : Bundle g 0 d (fun r => (t r).field)
  mass : Bill g d (fun r => (t r).mass)

namespace Listed

variable {t : Row g → Trial} (free : ¬g.tight)
include free

omit [PlaneTheory] [LightTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem key (h : Listed g d t) : Bill g d (fun r => key g.s r.r (t r)) :=
  ((Bill.base free).mono (by have := h.depth; omega)).add (h.offset.left free _)

variable [ElemTheory] [TransferTheory] [FilterTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem start : Listed g (g.s.m.v 230.073 + 600) (fun r => start g.s r.r) :=
  ⟨le_rfl, .const free 0, Bundle.wave.mono (by omega), (Bill.meter free).mono (by omega)⟩

variable {D : Data} (ord : Pattern.Order g.s D)
include ord

theorem response (h : Listed g d t) :
    Cash g (32 * d) (fun r => D.response g.s r.r (t r)) := by
  have := h.depth
  have j := h.field.boost free D h.offset (by omega)
  simp only [Data.response, KC.smul_def, pave_sum]
  refine (h.mass.cash.mul (e := 27 * d) (Cash.sum fun a _ => Cash.sum fun b _ => ?_)).mono
    (by omega)
  obtain ⟨_, p⟩ := ord.probe a b
  refine (((j b).pair ((j a).mul (multiplier free p).op)).mono (by omega)).cong
    fun r => congrArg pave (funext fun _ => mul_comm ..)

theorem speed (h : Listed g d t) :
    Bill g (18 * d) (fun r => D.speed g.s r.r (t r)) := by
  have a := h.field.drive free ord (h.offset.add (.const free 1)) h.depth
  have b := h.field.drive free ord (h.offset.sub (.const free 1)) h.depth
  have c := Bill.ofRe (h.field.listen (a.sub b))
  simp only [Data.speed, div_eq_mul_inv]
  exact (c.times free _).mono (by omega)

set_option maxRecDepth 2000 in
theorem step [ProfileTheory] (h : Listed g d t)
    (sym : ∀ r, SymF (D.drive g.s r.r (t r).offset (t r).field)) :
    Listed g (32 * d) (fun r => D.step g.s r.r (t r)) := by
  obtain ⟨u, c⟩ := (h.field.drive free ord h.offset h.depth).answer free sym
  have := h.depth
  have fix := ((Bill.const free 1).sub (h.mass.mul (h.speed free ord))).ratio free
  exact {
    depth := by omega
    offset := (h.offset.mono (by omega)).sub (((Bill.ofRe c).ratio free).mono (by omega))
    field := u.mono (by omega)
    mass := (h.mass.mono (by omega)).add (fix.mono (by omega))
  }

end Listed

end

section
namespace Iteration

open ZoomCalc Pattern

variable [Zoom] [Request] [Design] [Forecast] {g : Setup}

private abbrev count (s : Stage) := 20 * s.m.v 230.071
private abbrev target (s : Stage) := s.fy (s.v 230.071)
private abbrev degree (s : Stage) (n : ℕ) := 32 ^ n * (s.m.v 230.073 + 600)

private theorem bound (s : Stage) :
    2 * (32 * degree s (count s)) ≤ s.m.v 230.08 := by
  have pow : 32 ^ count s ≤ s.m.v 230.073 := by
    have le : 5 * count s ≤ s.m.v 230.072 := by eprice []
    rw [show 32 = 2 ^ 5 by decide, ← pow_mul]
    refine (Nat.pow_le_pow_right (by decide) le).trans ?_
    refine ((Slot.step_spec _).tower 1 (by decide)).le.trans (s.m.step ?_ ?_ (by norm_num))
    all_goals norm_num [Menu.Valid, Slot.Valid]; decide
  unfold degree
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ pow)))
  eprice []

private theorem accuracy (s : Stage) :
    count s * s.fy 0.05 = target s := by
  simp only [count, target, Params.v, Params.fy, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem accuracy_le (s : Stage) {n} (hn : n ≤ count s) :
    n * s.fy 0.05 ≤ s.fy (s.v 230.072) := by
  calc
    _ ≤ count s * s.fy 0.05 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by eprice [s.weight_pos])
    _ ≤ _ := by rw [accuracy]; eprice [s.weight_pos]

variable [PlaneTheory] [LightTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [GenericTheory] [ProfileTheory]
variable {b : Keyboard} {H : MF} {p : ℝ} {D : Data}

private theorem rounds (free : ¬g.tight) (ord : Pattern.Order g.s D)
    {ready : Row g → ℝ → Trial → Prop}
    (h : ∀ r, Sound g.s b H p D r.r (ready r))
    {n} (hn : n ≤ count g.s) :
    ∃ t, Listed g (degree g.s n) t ∧ ∀ r, ready r (n * g.s.fy 0.05) (t r) := by
  induction n with
  | zero =>
    simp only [degree, pow_zero, one_mul, Nat.cast_zero, zero_mul]
    exact ⟨_, Listed.start free, fun r => (h r).start⟩
  | succ n ih =>
    have hn' := (Nat.le_succ n).trans hn
    obtain ⟨t, l, R⟩ := ih hn'
    rw [degree, pow_succ', mul_assoc, Nat.cast_succ, add_one_mul]
    exact ⟨_, l.step free ord (fun r => ((h r).source (R r) _).2),
      fun r => (h r).step (R r) (accuracy_le _ hn')⟩

private theorem both {s : Stage} (hs : s.Valid) (h : Recurrences s b) (reg : Reg H)
    (still : Still H) (rad : RadialData s p H) (σ : K) :
    (∃ P : MvPolynomial (Fin 4) K, P.totalDegree ≤ s.m.v 230.08 ∧
      ∀ r : Reed, s.TestReed r → r.spin = σ → 0 < r.q →
        Price (target s) (b.root r - P.eval r.args)) ∧
    (∃ P : MvPolynomial (Fin 4) KC, P.totalDegree ≤ s.m.v 230.08 ∧
      ∀ r : Reed, s.TestReed r → r.spin = σ → 0 < r.q →
        Price (p + target s) (b.P H r - P.eval (fun i => (r.args i : KC)))) := by
  by_cases sp : UnitSign σ
  swap
  · constructor <;> refine ⟨0, by simp, fun r hr er _ => (sp (er ▸ ?_)).elim⟩
    all_goals exact (Stage.Tuned.valid hr).spin
  let g : Setup := ⟨s, hs, 1, σ, .one, sp, False⟩
  have free : ¬g.tight := id
  have pos (r : Row g) : 0 < r.q :=
    calc 0 < |r.q| := abs_pos.mpr r.ne
         _ = r.q := r.sign.trans (one_mul _)
  let row (r : Reed) (hr : s.TestReed r) (er : r.spin = σ) (pr : 0 < r.q) : Row g :=
    ⟨r, hr, er, (abs_of_pos pr).trans (one_mul _).symm⟩
  obtain ⟨D, ord, sound⟩ := h.test reg still rad
  choose ready S using fun r : Row g => sound _ r.test (pos r)
  obtain ⟨t, l, R⟩ := rounds free ord S le_rfl
  rw [accuracy] at R
  constructor
  · obtain ⟨_, c, val⟩ := l.key free
    obtain ⟨P, d, eval⟩ := c.polynomial_re
    refine ⟨P, d.trans (le_trans ?_ (bound g.s)), fun r hr er pr => ?_⟩
    · omega
    let rr := row r hr er pr
    change Price (target s) (b.root rr.r - P.eval rr.r.args)
    rw [eval, val, KC.ofK_re]
    exact (S rr).key (R rr)
  · obtain ⟨_, c, val⟩ := l.response free ord
    obtain ⟨P, d, eval⟩ := c.polynomial
    refine ⟨P, d.trans (bound _), fun r hr er pr => ?_⟩
    let rr := row r hr er pr
    change Price (p + target s) (b.P H rr.r - P.eval (fun i => (rr.r.args i : KC)))
    rw [eval, val]
    exact (S rr).response (R rr)

theorem polynomial {s : Stage} (hs : s.Valid) (h : Recurrences s b) :
    Polynomial s b := by
  have z : RadialData s 0 0 := ⟨fun _ => 0, .const 0, fun _ _ _ => rfl,
    fun _ => .const 0, fun _ _ _ => .zero⟩
  exact {
    root σ := (both hs h .zero (fun _ _ _ _ _ => rfl) z σ).1
    response reg still _ rad σ := (both hs h reg still rad σ).2
  }

end Iteration
end

section

open ZoomCalc

theorem poly [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory]
    [FilterTheory] [IntegrationTheory] [GenericTheory] [LightTheory] [ProfileTheory] :
    PolyTheory :=
  ⟨fun hs => Iteration.polynomial hs⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Mode.Ladder.poly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
