module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Harp.Synth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Radial game

Radial oscillator energy support and modulation estimates, in
particular the high-solo bandwidth issue when multiplying by a
low packet (ADS janchor).

* General invariant-set iteration truncates levels by testing
  against Hermite functions.
* Ordinary boxes: straightforward oscillator caps using the game,
  giving with synthesis and angular width tests an exact
  equivalence (`Bank.box`). Finishes `LegTheory`.
* High narrow packets: the oscillator-spinor game for a small
  change in charge and radial position. The radial multiplier has
  width zero. Levels remain within cost zero of the initial ones
  (`Offset.level`).
* `Bank.transmit` propagates this through grid synthesis. Not a
  claim about any two high packets being related by multiplication;
  it requires an actual modulation law and envelope controls. The
  game supplies the missing *level* control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

noncomputable section
@[expose] public section
open scoped ZoomCalc.ZRead KArith

open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]

namespace Harp

def Dx (u : K → KC) (x : K) := difZ u x 1

def energyK (q h : K) := |q| *(2 * h + 1)

/-- Radial oscillator game: apply the centered observable, normalized
by a scale m giving the desired energy resolution. -/
def play (q E m : K) (u : K → KC) (x : K) : KC :=
  (↑m : KC) * (↑(q ^ 2 * x ^ 2 - E) * u x - Dx (Dx u) x)

def pair (q h : K) (u : K → KC) := ∫ᶻ x, Hermite.scaled q h x • u x

variable {q h E m : K} {u v : K → KC} {X r s p C L : ℝ}

def Tight (X : ℝ) (u : K → KC) : Prop := ∀ x, u x ≠ 0 → Price (-X) x

/-- Width throughout the line; price on the span. -/
structure Band (X r p : ℝ) (u : K → KC) : Prop where
  unif : UniformZ r u
  price (x) (hx : Price (-X) x) : Price p (u x)

/-- Same, including support. -/
structure Cap (X r p : ℝ) (u : K → KC) : Prop extends Band X r p u where
  tight : Tight X u

/-- Iterate test; support not required. -/
structure Game (q E m : K) (P : (K → KC) → Prop) : Prop where
  regular {u : K → KC} : P u → Reg u
  price : ∃ p, ∀ u, P u → ∀ x, Price p (u x)
  step {u : K → KC} : P u → P (play q E m u)

theorem mul_uniform (a : UniformZ r u) (b : UniformZ r v) :
    UniformZ r (fun x => u x * v x) :=
  ⟨a.lifts.mul b.lifts, fun x => (a.hol x).mul (b.hol x)⟩

theorem const_uniform (a : KC) : UniformZ r (fun _ : K => a) :=
  ⟨.const _, fun _ => .const _⟩

theorem Tight.dx (a : Tight X u) : Tight X (Dx u) := by
  intro x ne
  by_contra d
  apply ne
  refine ((HasDifZ.const (0:KC)).congr (g := u) ?_).difZ
  filter_upwards [disc_mem_nhdsZ (-X)] with y hy
  symm
  by_contra n
  exact d (by simpa using (a y n).sub (mem_disc.mp hy).price)

namespace Band

theorem find [GenericTheory] [IntegrationTheory] (X) (a : UniformZ r u) :
    ∃ p, Band X r p u := by
  obtain ⟨_, c, h⟩ := Chart.price_hull (-X)
  obtain ⟨p, d⟩ := c.exists_price_image (a.lifts.mono (subset_univ _))
  exact ⟨p, a, fun x hx => d _ (h x hx)⟩

theorem mono (a : Band X r p u) (e : s ≤ p) : Band X r s u :=
  ⟨a.unif, fun x hx => (a.price x hx).mono e⟩

theorem wider (a : Band X r p u) (e : r ≤ s) : Band X s p u :=
  ⟨⟨a.unif.lifts, fun x => (a.unif.hol x).mono (disc_anti e)⟩, a.price⟩

theorem const {c : KC} (hc : Price p c) : Band X r p (fun _ => c) :=
  ⟨const_uniform _, fun _ _ => hc⟩

theorem sub (a : Band X r p u) (b : Band X r p v) :
    Band X r p (fun x => u x - v x) :=
  ⟨⟨a.unif.lifts.sub b.unif.lifts, fun x => (a.unif.hol x).sub (b.unif.hol x)⟩,
    fun x hx => (a.price x hx).sub (b.price x hx)⟩

theorem add (a : Band X r p u) (b : Band X r p v) :
    Band X r p (fun x => u x + v x) :=
  ⟨⟨a.unif.lifts.add b.unif.lifts, fun x => (a.unif.hol x).add (b.unif.hol x)⟩,
    fun x hx => (a.price x hx).add (b.price x hx)⟩

theorem mul (a : Band X r p u) (b : Band X r s v) :
    Band X r (p + s) (fun x => u x * v x) :=
  ⟨mul_uniform a.unif b.unif, fun x hx => (a.price x hx).mul (b.price x hx)⟩

theorem times (a : Band X r 0 u) (b : Band X r p v) :
    Band X r p (fun x => u x * v x) := (a.mul b).mono (zero_add _).ge

theorem two : Band X r 0 (fun _ => 2) := .const (by zprice [])

theorem dx [ArcTheory] [TransferTheory] [FilterTheory] (a : Band X r p u) (e : -X ≤ r) :
    Band X r (p - r) (Dx u) := by
  refine ⟨uniform_derivative a.unif 1, fun x hx => ?_⟩
  refine ((a.unif.hol x).price_difZ_disc (p := p) ?_ mem_disc_self .one).mono (by karith)
  intro y hy
  exact a.price _ (by simpa using (((mem_disc.mp hy).price.mono e).add hx))

theorem dz [ArcTheory] [TransferTheory] [FilterTheory] (a : Band 0 0 p u) :
    Band 0 0 p (Dx u) := (a.dx (by karith)).mono (by karith)

end Band

namespace Cap

theorem reg (a : Cap X r p u) : Reg u := ⟨_, a.unif⟩

theorem global (a : Cap X r p u) (x) : Price p (u x) := by
  by_cases ne : u x = 0
  · rw [ne]; exact .zero
  · exact a.price _ (a.tight x ne)

theorem add (a : Cap X r p u) (b : Cap X r p v) :
    Cap X r p (fun x => u x + v x) := by
  refine ⟨a.toBand.add b.toBand, fun x ne => ?_⟩
  by_cases h : u x = 0
  · exact b.tight x (by simpa [h] using ne)
  · exact a.tight x h

theorem pre (a : Band X r p u) (b : Cap X r s v) :
    Cap X r (p + s) (fun x => u x * v x) :=
  ⟨a.mul b.toBand, fun x ne => b.tight x (right_ne_zero_of_mul ne)⟩

end Cap

/-! ## Oscillator IBP -/

section

variable [ArcTheory]

theorem jet (h : Reg u) (x) : HasDifZ u x 1 (Dx u x) := (h.holAt x).hasDifZ _

variable [TransferTheory] [FilterTheory]

theorem reg_dx (a : Reg u) : Reg (Dx u) := by
  obtain ⟨_, a⟩ := a
  exact ⟨_, uniform_derivative a _⟩

variable [IntegrationTheory]

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem right_integrable (a : Reg u) (b : Reg v) (sh : Tight X u) :
    IntegrableZ (fun x => u x * v x) volumeZ :=
  (a.lifts.mul b.lifts).integrable_volumeZ
    ⟨-X, fun x ne => sh x (left_ne_zero_of_mul ne)⟩

variable [GenericTheory]

theorem ibp (a : Reg u) (b : Reg v) (sh : Tight X u) :
    (∫ᶻ x, u x * Dx v x) = -(∫ᶻ x, Dx u x * v x) := by
  have e := volumeZ_dif (right_integrable a b sh)
    ((right_integrable (reg_dx a) b sh.dx).add (right_integrable a (reg_dx b) sh))
    (fun x => (jet a x).mul (jet b x))
  rw [integralZ_add] at e
  exact eq_neg_of_add_eq_zero_right e

theorem ibp2 (a : Reg u) (b : Reg v) (sh : Tight X u) :
    (∫ᶻ x, u x * Dx (Dx v) x) = ∫ᶻ x, Dx (Dx u) x * v x := by
  rw [ibp a (reg_dx b) sh, ibp (reg_dx a) b sh.dx, neg_neg]

end

def basis (q h x : K) : KC := Hermite.scaled q h x

namespace Node

variable (a : Node q h C L) [ModeTheory]
include a

theorem cap : Cap ((L - C) / 2) ((L + C) / 2) (-L / 2 - C / 4) (basis q h) := by
  refine ⟨⟨⟨a.uniform.lifts.ofK, fun x _ g d => (a.uniform.hol x g d).ofK⟩, ?_⟩, ?_⟩
  · exact fun x _ => (a.price x).ofK
  · exact fun x ne => a.short (fun n => ne (by simp [basis, n]))

variable [ArcTheory]

omit [ArcTheory] in
theorem pair_price [IntegrationTheory] (p : ℝ) :
    ∃ b, ∀ v : K → KC, Reg v → (∀ x, Price p (v x)) → Price b (pair q h v) := by
  refine ⟨(-L / 2 - C / 4 + p) + Nat.card (Cart.Index K) * (-((L - C) / 2)), fun v hv vp => ?_⟩
  simp only [pair, KC.smul_def]
  change Price _ (∫ᶻ x, basis q h x * v x)
  refine price_volumeZ (a.cap.reg.lifts.mul hv.lifts) ?_ ?_
  · exact fun x => (a.cap.global x).mul (vp x)
  · exact fun x ne => a.cap.tight x (left_ne_zero_of_mul ne)

theorem second (x) :
    Dx (Dx (basis q h)) x = (↑(q ^ 2 * x ^ 2 - energyK q h):KC) * basis q h x := by
  have sol := Radial.solution q a.int a.pos
  have d : Dx (basis q h) = fun y => (Radial.slope q h y:KC) :=
    funext fun y => ((sol.d y trivial).linear (Algebra.linearMap K KC)).difZ
  rw [d]
  unfold basis
  rw [← KC.ofK_mul]
  exact ((sol.ode x trivial).linear (Algebra.linearMap K KC)).difZ

variable [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory]

theorem pair_play (hv : Reg v) (E m : K) :
    pair q h (play q E m v) = (m * (energyK q h - E)) • pair q h v := by
  let V (x : K) : KC := ↑(q ^ 2 * x ^ 2 - E)
  have m0 := ibp2 a.cap.reg hv a.cap.tight
  calc
    _ = (m : KC) * ((∫ᶻ x, basis q h x * V x * v x) -
        (∫ᶻ x, basis q h x * Dx (Dx v) x)) := by
      rw [← integralZ_sub, mul_int, pair]
      refine integralZ_congr' fun x _ => ?_
      rw [KC.smul_def, play, basis]
      unfold V
      karith
    _ = _ := by
      rw [m0, ← integralZ_sub, mul_int, KC.smul_def, pair, mul_int]
      refine integralZ_congr' fun x _ => ?_
      rw [a.second, KC.smul_def, basis]
      unfold V
      push_cast
      karith

/-- Energy resolution test by playing to arbitrarily high order. -/
theorem resolve {P} (g : Game q E m P) (s : P u) (ne : pair q h u ≠ 0) :
    Price 0 (m * (energyK q h - E)) := by
  by_contra n
  obtain ⟨r, hr, lo⟩ := not_price_iff.mp n
  obtain ⟨p, pg⟩ := g.price
  obtain ⟨b, k⟩ := a.pair_price p
  have iter (n : ℕ) : ∀ v, P v → Price (b - n * r) (pair q h v) := by
    induction n with
    | zero =>
      intro v hv
      simpa using k _ (g.regular hv) (pg v hv)
    | succ n ih =>
      intro v hv
      have t := ih _ (g.step hv)
      rw [a.pair_play (g.regular hv)] at t
      have i := lo.inv.smul t
      rw [inv_smul_smul₀ lo.ne_zero] at i
      exact i.mono (by push_cast; karith)
  apply ne
  refine zero_of_price (fun p => ?_)
  obtain ⟨n, h⟩ := exists_nat_gt ((p - b) / (-r))
  exact (iter n u s).mono (by karith [(div_lt_iff₀ (neg_pos.mpr hr)).mp h])
end Node

/-! ## Ordinary radial cap -/

namespace Cap

theorem pot_uniform (q E : K) :
    UniformZ r (fun x : K => (↑(q ^ 2 * x ^ 2 - E) : KC)) := by
  refine ⟨?_, glide_iff.mpr fun _ g => ?_⟩
  · zread []
  · exact ((Arc.const _ |>.mul (g.arc.pow 2)).sub (.const _)).ofK

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem game (qx : Price (-C) q) (e : -X ≤ r) (cover : C + X ≤ r) (p : ℝ) :
    Game q 0 (mon (2 * r)) (Cap X r p) where
  regular a := a.reg
  price := ⟨p, fun _ a => a.global⟩
  step {u} a := by
    have v : Band X r (-2 * r) (fun x => (↑(q ^ 2 * x ^ 2 - 0 : K) : KC)) := by
      refine ⟨pot_uniform .., fun x hx => ?_⟩
      zprice [qx, hx, cover]
    have d := (a.toBand.dx e).dx e
    refine ⟨?_, ?_⟩
    · exact ((Band.const ((ExactPrice.mon (2 * r)).price.ofK)).mul
        ((v.mul a.toBand).sub (d.mono (by karith)))).mono (by karith)
    · intro x ne
      by_contra bad
      have u0 : u x = 0 := by_contra fun n => bad (a.tight x n)
      have d0 : Dx (Dx u) x = 0 := by_contra fun n => bad (a.tight.dx.dx x n)
      exact ne (by rw [play, u0, d0, mul_zero, sub_zero, mul_zero])

end Cap

section Level

variable [ArcTheory] [ModeTheory] [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory]

omit [ArcTheory] [ModeTheory] [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory] in
theorem node_exists (qc : ExactPrice (-C) q) (hi : IntK h) (hp : 0 ≤ h) :
    ∃ L, Node q h C L :=
  let ⟨_, k⟩ := exists_price h
  ⟨_, hi, hp, qc, le_max_left .., k.mono (neg_le.mp (le_max_right ..))⟩

theorem level_cap (qc : ExactPrice (-C) q) (hi : IntK h) (hp : 0 ≤ h)
    (cost : 0 ≤ L) (sh : Tight ((L - C) / 2) u) (w : UniformZ ((L + C) / 2) u)
    (ne : pair q h u ≠ 0) : Price (-L) h := by
  obtain ⟨p, a⟩ := Band.find ((L - C) / 2) w
  obtain ⟨_, n⟩ := node_exists qc hi hp
  have d := n.resolve (Cap.game (X := (L - C) / 2) (r := (L + C) / 2) qc.price (by karith [cost])
    (by karith) p) ⟨a, sh⟩ ne
  simp only [energyK, sub_zero] at d
  zprice [qc, d, cost]

end Level

section Boxes
variable [ArcTheory] [ModeTheory] [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory]
variable [ElemTheory] [PlaneTheory] [FourierTheory]
variable {pl : Plane} {l : Label} {w : ℝ} {b σ : K} {f : K4 → KC}

/-- Exact box characterization for a pitch-frame packet. -/
theorem Bank.box (B : Bank pl w l σ f) (qc : ExactPrice (-C) l.q)
    (cost : 0 ≤ L) (e : w ≤ r) :
    B.Program b r (fun h => Price (-L) h) ↔
      Packed pl l ((L - C) / 2) ((L + C) / 2) r b l.pitch f := by
  refine ⟨fun u => u.cap qc cost e, fun g => ?_⟩
  have k : B.Keys b r := B.to_keys e (fun _ => glide_iff.mpr fun _ gs => g.2.arc (.const _) gs)
  intro h j hi hj ne
  refine ⟨?_, k hj (Bank.fwd hi hj ne)⟩
  rw [B.coeff_ray hi hj] at ne
  refine level_cap qc hi (B.c_level hi hj ?_) cost ?_ ?_ ne
  · rwa [B.coeff_ray hi hj]
  · intro x xn
    by_contra d
    apply xn
    refine (B.dark b x).mp (fun s => ?_) j hj
    by_contra hn
    exact d (g.1 (x, s) hn)
  · exact ⟨(B.analysis_jump hj).radial_reg.lifts,
      glide_iff.mpr fun _ gx => B.tap_arc (fun _ => g.2.arc gx (.const _)) hj⟩

theorem low (hp : pl.Valid w) (qc : ExactPrice 0 l.q) {y} (hy : Price 0 (l.pitch - y))
    (hf : Profile l f) (lo : 0 ≤ r) (hi : r ≤ w) :
    pl.Sector l 0 (keyCenter pl l 0) (2 * r) w f ↔
      SpanX r (pl.strip l y f) ∧ Width2 r w (pl.strip l y f) := by
  have B : Bank pl w l 0 f := ⟨hp, qc.ne_zero, .zero, hf⟩
  have range : Shoulder l r r w 0 :=
    ⟨lo, hi, lo, by simpa, le_rfl, by simpa⟩
  have ha : Bank.Aligned pl l 0 (keyCenter pl l 0) w :=
    Bank.aligned_center hp (by rw [mul_zero, sub_zero]; exact .zero)
  rw [← packed_zero, ←range.pitch hp hf.flo hy, ←Bank.program_iff (B := B) ha]
  simpa using B.box (L := 2 * r) (b := 0) range.charge (by karith [lo]) le_rfl

end Boxes

end Harp

omit [Zoom] in
theorem legTheory [ArcTheory] [ModeTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory] [FourierTheory]
    [HermiteTheory] : LegTheory where
  low hp _ qc _ hy _ hf _ lo hi := Harp.low hp qc hy hf lo hi
  momentum hi hw _ := momentum hi hw.le
  leg hp _ hi hw _ _ _ hy ht := Legs.laws hp hi (momentum hi hw.le) hy ht
  solo hp _ hi hw hn _ hs _ hq hy _ hf sec :=
    Harp.Solo.play ⟨⟨hp, ⟨hi.large, hw.le, hn⟩, hi, hs, hq, hy⟩, hf, sec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.legTheory
namespace Harp
open scoped TensorRing.Gen

/-! ## Spinor game

To compare shifted nearby oscillators on high notes, use as invariant
space the old oscillator and its normalised derivative, with slow
coefficients. First the abstract step; then verification.
-/

variable {m : K} {X r p s : ℝ}
variable {u v : K → KC}

def Dm (m : K) (u : K → KC) (x : K) : KC := m * Dx u x

/-- Two-component wave. -/
structure StringPair (m : K) (W H J : K → KC) : Prop where
  hreg : Reg H
  jreg : Reg J
  h (x) : Dm m H x = J x
  j (x) : Dm m J x = W x * H x

def song (H J a b : K → KC) (x : K) : KC := a x * H x + b x * J x

/-- New gap operator has the indicated small mismatch U. -/
def Differs (m q E : K) (W U : K → KC) : Prop :=
  ∀ x, (↑m : KC) ^ 2 * ↑(q ^ 2 * x ^ 2 - E) = W x + m * U x

section Reg

theorem plus_reg (h : Reg u) (k : Reg v) : Reg (fun x => u x + v x) := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, k⟩ := k
  exact ⟨max r s, h.lifts.add k.lifts, fun x =>
    ((h.hol x).mono (disc_anti (le_max_left ..))).add
      ((k.hol x).mono (disc_anti (le_max_right ..)))⟩

theorem const_reg (c : KC) : Reg (fun _ : K => c) := ⟨0, const_uniform _⟩

theorem mul_reg (h : Reg u) (k : Reg v) : Reg (fun x => u x * v x) := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, k⟩ := k
  exact ⟨max r s, h.lifts.mul k.lifts, fun x =>
    ((h.hol x).mono (disc_anti (le_max_left ..))).mul
      ((k.hol x).mono (disc_anti (le_max_right ..)))⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem scaled_step (h : Reg u) (q E m : K) (x) :
    m * play q E m u x =
      ((↑m : KC) ^ 2 * ↑(q ^ 2 * x ^ 2 - E)) * u x - Dm m (Dm m u) x := by
  have d : Dx (Dm m u) x = 0 * Dx u x + (m : KC) * Dx (Dx u) x :=
    ((HasDifZ.const (m : KC)).mul (jet (reg_dx h) x)).difZ
  rw [play, Dm, d]
  tensor_ring

end Reg

namespace StringPair

variable {W H J U a b : K → KC}
variable (g : StringPair m W H J)
include g

theorem reg (ha : Reg a) (hb : Reg b) :
    Reg (song H J a b) :=
  plus_reg (mul_reg ha g.hreg) (mul_reg hb g.jreg)

variable [ArcTheory]

theorem first (ha : Reg a) (hb : Reg b) :
    Dm m (song H J a b) =
    song H J (fun x => Dm m a x + W x * b x) (fun x => Dm m b x + a x) := by
  funext x
  have d := (((jet ha x).mul (jet g.hreg x)).add ((jet hb x).mul (jet g.jreg x))).difZ
  change Dx (song H J a b) x = _ at d
  rw [Dm, d, song]
  have h := g.h x
  have j := g.j x
  unfold Dm at *
  linear_combination a x * h + b x * j

variable [TransferTheory] [FilterTheory]

omit g in
theorem dm_reg (h : Reg a) : Reg (Dm m a) := mul_reg (const_reg _) (reg_dx h)

variable {q E : K}

theorem step (mn : m ≠ 0) (diff : Differs m q E W U) (hw : Reg W)
    (ha : Reg a) (hb : Reg b) :
    play q E m (song H J a b) = song H J
      (fun x => U x * a x - (Dx (Dm m a) x + Dx W x * b x + 2 * W x * Dx b x))
      (fun x => U x * b x - (Dx (Dm m b) x + 2 * Dx a x)) := by
  funext x
  apply mul_left_cancel₀ (show (↑m : KC) ≠ 0 by exact_mod_cast mn)
  rw [scaled_step (g.reg ha hb), diff x, g.first ha hb,
    g.first (plus_reg (dm_reg ha) (mul_reg hw hb)) (plus_reg (dm_reg hb) ha)]
  have d₁ := ((jet (dm_reg (m := m) ha) x).add ((jet hw x).mul (jet hb x))).difZ
  have d₂ := ((jet (dm_reg (m := m) hb) x).add (jet ha x)).difZ
  change Dx _ x = _ at d₁ d₂
  simp only [song]
  unfold Dm at d₁ d₂ ⊢
  rw [d₁, d₂]
  tensor_ring

theorem game (mn : m ≠ 0) (cheap : Price 0 m)
    (diff : Differs m q E W U)
    (hw : Band 0 0 0 W) (hu : Band 0 0 0 U)
    {N : ℝ} (n : 0 ≤ N) (ch : Cap 0 N s H) (cj : Cap 0 N s J)
    (p : ℝ) :
    Game q E m (fun v => ∃ a b, Band 0 0 p a ∧ Band 0 0 p b ∧ song H J a b = v) where
  regular := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact g.reg ⟨_, ha.unif⟩ ⟨_, hb.unif⟩
  price := by
    refine ⟨p + s, ?_⟩
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ((Cap.pre (ha.wider n) ch).add (Cap.pre (hb.wider n) cj)).global
  step := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    have cm : Band 0 0 0 (fun _ => (m : KC)) := .const cheap.ofK
    have da : Band 0 0 p (Dm m a) := cm.times ha.dz
    have db : Band 0 0 p (Dm m b) := cm.times hb.dz
    refine ⟨_, _, ?_, ?_, (g.step mn diff ⟨_, hw.unif⟩ ⟨_, ha.unif⟩ ⟨_, hb.unif⟩).symm⟩
    · exact (hu.times ha).sub ((da.dz.add (hw.dz.times hb)).add ((Band.two.times hw).times hb.dz))
    · exact (hu.times hb).sub (db.dz.add (Band.two.times ha.dz))

end StringPair

/-- High energy comparison with nearby oscillator. -/
structure Offset (N : ℝ) (q q' δ : K) : Prop where
  pos : 0 < N
  charge : ExactPrice (-N) q
  fee : Price 0 (q' - q)
  step : Price N δ

variable {N : ℝ} {q q' δ h : K}

namespace Offset

def old (q h δ x : K) := basis q h (x - δ)

def wgt (N : ℝ) (q h δ x : K) : KC :=
  (↑(mon N) : KC) ^ 2 * ↑(q ^ 2 * (x - δ) ^ 2 - energyK q h)

def defect (N : ℝ) (q q' δ x : K) : KC :=
  (↑(mon N) : KC) * ↑(q' ^ 2 * x ^ 2 - q ^ 2 * (x - δ) ^ 2)

theorem diff : Differs (mon N) q' (energyK q h) (wgt N q h δ) (defect N q q' δ) := by
  intro x
  unfold wgt defect
  push_cast
  tensor_ring

variable (g : Offset N q q' δ)
include g

theorem exact' : ExactPrice (-N) q' := by zprice [g.charge, g.fee, g.pos]

theorem wgt_band (a : Node q h N N) : Band 0 0 0 (wgt N q h δ) := by
  have e : Price (-2 * N) (energyK q h) := by
    unfold energyK
    zprice [a.charge, a.level, a.cost]
  unfold wgt
  refine ⟨⟨?_, glide_iff.mpr fun _ d => ?_⟩, fun x hx => ?_⟩
  · zread []
  · exact .mul (.const _) (Arc.ofK (((Arc.const _).mul ((d.arc.sub (.const _)).pow _)).sub (.const _)))
  · zprice [e, hx, g.step, g.pos, g.charge]

theorem defect_band : Band 0 0 0 (defect N q q' δ) := by
  unfold defect
  refine ⟨⟨?_, glide_iff.mpr fun _ d => ?_⟩, fun x hx => ?_⟩
  · zread []
  · exact .mul (.const _) (Arc.ofK (((Arc.const _).mul (d.arc.pow _)).sub
      ((Arc.const _).mul ((d.arc.sub (.const _)).pow _))))
  · rw [show q' ^ 2 * x ^ 2 - q ^ 2 * (x - δ) ^ 2 =
        (q' - q) * (q' + q) * x ^ 2 + q ^ 2 * δ * (2 * x - δ) by karith]
    zprice [hx, g.fee, g.exact', g.step, g.pos, g.charge]

variable (a : Node q h N N) [ModeTheory]
include a

theorem old_cap : Cap 0 N (-N / 2 - N / 4) (old q h δ) := by
  have c : Cap 0 N (-N / 2 - N / 4) (basis q h) := by simpa using a.cap
  refine ⟨⟨⟨?_, glide_iff.mpr fun _ d => ?_⟩, fun _ _ => c.global _⟩, ?_⟩
  · unfold old
    zread [c.unif.lifts]
  · exact glide_iff.mp c.unif.hol (d.sub (.const δ))
  · intro x ne
    have k := c.tight (x - δ) ne
    zprice [g.step, g.pos, k]

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem new_cap : Cap 0 N (-N / 2 - N / 4) (Dm (mon N) (old q h δ)) := by
  have ch := g.old_cap a
  have b := ch.toBand.dx (by karith [g.pos])
  exact ⟨((Band.const ((ExactPrice.mon N).price.ofK)).mul b).mono (by karith),
    fun x ne => ch.tight.dx x (right_ne_zero_of_mul ne)⟩

theorem string :
    StringPair (mon N) (wgt N q h δ) (old q h δ) (Dm (mon N) (old q h δ)) := by
  refine ⟨(g.old_cap a).reg, (g.new_cap a).reg, fun _ => rfl, fun x => ?_⟩
  have t (y : K) : HasDifZ (fun z => z - δ) y 1 1 :=
    (HasDifZ.id.sub (.const _)).congr_value (sub_zero _)
  have d : Dx (old q h δ) = fun y => Dx (basis q h) (y - δ) :=
    funext fun y => ((t y).comp (a.cap.reg.holAt _)).difZ
  have k := ((HasDifZ.const (↑(mon N):KC)).mul
    ((t x).comp ((reg_dx a.cap.reg).holAt _))).difZ
  change Dx (fun x => _ * Dx (basis q h) (x - δ)) x =
    _ + _ * Dx (Dx (basis q h)) (x - δ) at k
  unfold Dm
  rw [d, k, a.second, wgt, old]
  karith

variable [IntegrationTheory] [GenericTheory]

/-- The high-solo radial bandwidth estimate. -/
theorem level {h'} (hi : IntK h') (hp : 0 ≤ h') {u : K → KC} (hu : UniformZ 0 u)
    (ne : pair q' h' (fun x => u x * basis q h (x - δ)) ≠ 0) :
    Price 0 (h' - h) := by
  obtain ⟨p, b⟩ := Band.find 0 hu
  obtain ⟨_, z⟩ := node_exists g.exact' hi hp
  have game := (g.string a).game (mon_pos _).ne' ((ExactPrice.mon _).price.mono g.pos.le)
    diff (g.wgt_band a) g.defect_band g.pos.le (g.old_cap a) (g.new_cap a) p
  have k := z.resolve game ⟨u, fun _ => 0, b, Band.const .zero, by funext x; simp [song, old]⟩ ne
  have e : Price 0 (|q'| - |q|) := g.fee.of_abs_le (abs_abs_sub_abs_le_abs_sub ..)
  rw [show energyK q' h' - energyK q h =
      2* |q'| * (h' - h) + (|q'| - |q|) * (2 * h + 1) by unfold energyK; karith] at k
  zprice [k, g.exact', e, a.level, a.cost]

end Offset

/-! ## Applying the game to high packets -/

theorem pair_scale (q h : K) (c : KC) (f : K → KC) :
    pair q h (fun x => c * f x) = c * pair q h f := by
  unfold pair
  rw [mul_int]
  refine integralZ_congr' fun x _ => ?_
  rw [mul_smul_comm]

variable [ModeTheory] [IntegrationTheory] [GenericTheory]

/-- Extract a witness through synthesis (or through the angular
coefficient transform). -/
theorem Node.hear {C L : ℝ} (a : Node q h C L)
    {Ω R : Type} [Reps Ω R] {μ : MeasureZ Ω} [μ.Local] {g : K → Ω → KC}
    (lift : LiftsOn (Function.uncurry g) (univ ×ˢ μ.set))
    (supp : SupportFamilyZ g univ μ.set)
    (ne : pair q h (fun x => integralZ μ (g x)) ≠ 0) :
    ∃ t ∈ μ.set, pair q h (fun x => g x t) ≠ 0 := by
  simp only [pair, KC.smul_def, mul_int] at ne
  change (∫ᶻ x, ∫ᶻ t, basis q h x * g x t ∂μ) ≠ 0 at ne
  rw [integralZ_swap] at ne
  · obtain ⟨t, ht, k⟩ := Bank.nonzero_integrand ne
    exact ⟨t, ht, by simpa only [pair, KC.smul_def, basis] using k⟩
  · rw [volumeZ_set]
    exact (a.cap.unif.lifts.comp (f := Prod.fst) LiftsOn.id.fst (fun _ _ => trivial)).mul lift
  · rw [volumeZ_set]
    obtain ⟨s, c, d, e⟩ := supp
    obtain ⟨t, k, f⟩ := Chart.price_hull (-((L - C) / 2))
    refine ⟨_, k.prod c, prod_mono (subset_univ _) d, fun z hz h => ?_⟩
    exact ⟨f _ (a.cap.tight _ (left_ne_zero_of_mul h)), e _ hz.1 _ hz.2 (right_ne_zero_of_mul h)⟩

namespace Bank

variable {pl : Plane} {w : ℝ} {l : Label} {σ : K} {f : K4 → KC}
variable (B : Bank pl w l σ f) [PlaneTheory]

include B in
theorem tilt_lifts (b) : Lifts (tilted pl l b l.pitch f) := by
  rw [funext (B.synth b)]
  exact B.lifts_music B.joint_basis b

omit [ModeTheory] [IntegrationTheory] [GenericTheory] in
theorem dual_lifts (b j) : Lifts (B.dual b j) := by
  have r : Lifts pl.clockRate := by
    unfold Plane.clockRate
    simp only [one_div]
    exact ((LiftsOn.const _).mul (B.plane.ρ_reg.lifts.pow 2)).inv fun s _ =>
      mul_ne_zero B.plane.bounds.Φ.ne (pow_ne_zero _ (B.plane.ρ_pos s).ne')
  unfold dual pitch
  zread [r, weight_lifts B.plane, B.plane.calculus.S_uniform.lifts, B.plane.calculus.θ_uniform.lifts]

theorem witness {C : ℝ} (qc : ExactPrice (-C) l.q) (b : K) {h j} (hi : IntK h) (hj : IntK j)
    (ne : B.c h j ≠ 0) :
    ∃ s, pair l.q h (fun x => tilted pl l b l.pitch f (x, s)) ≠ 0 := by
  obtain ⟨_, a⟩ := node_exists qc hi (B.c_level hi hj ne)
  rw [B.coeff_ray hi hj] at ne
  change pair l.q h (B.ray j) ≠ 0 at ne
  rw [funext (B.ray_eq b j)] at ne
  obtain ⟨t, _, ht⟩ := a.hear (μ := unitZ) (g := fun x t =>
    B.dual b j (2 * K.pi * t) * tilted pl l b l.pitch f (x, 2 * K.pi * t)) (by
      unfold Function.uncurry
      zread [B.dual_lifts b j, B.tilt_lifts b])
    (.of_compact unitZ.compact_set ..) ne
  · rw [pair_scale] at ht
    exact ⟨_, right_ne_zero_of_mul ht⟩

/-- Test a shifted, modulated strip slice against one level at
another charge. -/
theorem witness_shift {q' h'} {C L : ℝ} (a : Node q' h' C L)
    {b s δ} {u : K → KC} (hu : Lifts u)
    (ne : pair q' h' (fun x => u x * tilted pl l b l.pitch f (x - δ, s)) ≠ 0) :
    ∃ h j, IntK h ∧ IntK j ∧ B.c h j ≠ 0 ∧
      pair q' h' (fun x => u x * basis l h (x - δ)) ≠ 0 := by
  simp only [B.synth, music, mul_int] at ne
  obtain ⟨⟨h, j⟩, hz, d⟩ := a.hear (μ := gridZ) (g := fun x z =>
    u x * B.note b (basis l) (x - δ, s) z) (by
      unfold Function.uncurry
      refine LiftsOn.mul (hu.comp (f := Prod.fst) LiftsOn.id.fst (fun _ _ => trivial))
        ((B.joint_basis b).comp (f := fun z : K×K×K => ((z.1 - δ, s), z.2)) ?_ (fun _ h => ⟨trivial, h.2⟩))
      zread []) (by
      obtain ⟨t, c, d, e⟩ := B.support_notes b (basis l)
      exact ⟨t, c, d, fun x _ z hz ne => e (x - δ, s) trivial z hz (right_ne_zero_of_mul ne)⟩) ne
  · obtain ⟨hi, hj⟩ := (grid_pair _).mp hz
    have e (x) :
        u x * B.note b (basis l) (x - δ, s) (h, j) =
          (B.c h j * B.key b j s) * (u x * basis l h (x - δ)) := by
      simp only [note]
      karith
    rw [funext e, pair_scale] at d
    exact ⟨_, _, hi, hj, left_ne_zero_of_mul (left_ne_zero_of_mul d), right_ne_zero_of_mul d⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

/-- High-level transmission. Given the angular-frequency condition
on the output (obtained separately from envelope tests), the level
condition follows provided each angular slice is obtained from a
slice of the input by a small shift and slow radial modulation. -/
theorem transmit
    {l' : Label} {σ' : K} {f' : K4 → KC} (B' : Bank pl w l' σ' f')
    {b b' h₀ : K} {r : ℝ}
    (n : 0 < N) (charge : ExactPrice (-N) l.q) (fee : Price 0 (l'.q - l.q)) (lev : Price (-N) h₀)
    (prog : B.Program b r (fun h => Price 0 (h - h₀)))
    (keys : B'.Keys b' r)
    (slice : ∀ s, ∃ δ s' u, Price N δ ∧ UniformZ 0 u ∧
      ∀ x, tilted pl l' b' l'.pitch f' (x, s) =
        u x * tilted pl l b l.pitch f (x - δ, s')) :
    B'.Program b' r (fun h => Price 0 (h - h₀)) := by
  intro h j hi hj ne
  refine ⟨?_, keys hj (Bank.fwd hi hj ne)⟩
  have c : ExactPrice (-N) l'.q := by zprice [charge, n, fee]
  obtain ⟨s, d⟩ := B'.witness c b' hi hj ne
  obtain ⟨_, a⟩ := node_exists c hi (B'.c_level hi hj ne)
  obtain ⟨δ, t, u, p, hu, e⟩ := slice s
  rw [funext e] at d
  obtain ⟨g, k, gi, ki, nz, e⟩ := B.witness_shift a hu.lifts d
  have y : Price 0 (g - h₀) := (prog gi ki nz).1
  have from_node : Node l.q g N N :=
    ⟨gi, B.c_level gi ki nz, charge, n.le, by zprice [y, n, lev]⟩
  have off : Offset N l.q l'.q δ := ⟨n, charge, fee, p⟩
  simpa only [sub_add_sub_cancel] using (off.level from_node hi a.pos hu e).add y

end Bank

end Harp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
