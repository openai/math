module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart

/-!
# Comparing nearby frequencies in the statistical arguments

For moving from one large frequency to another in V.D, in particular
for parameter paths in the corollary on independence. Changing `Freq`
by bounded factors each way doesn't change the subpower and polynomial
budgets. We give helpers to pass between the corresponding calculus
predicates. This concerns the implicit dependence via the frequency
parameter; not e.g. moving the *inputs* of an estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

open Ultra

/-- Two nominal frequencies are comparable up to standard constants. -/
def Peers (f g : Freq) : Prop := f.N ≐ g.N

namespace Peers

/-- `atFreq[f] A` elaborates `A` with frequency parameter set to `f`.
As when supplying class arguments explicitly, pretty-printing typically
won't show which frequency argument is used! Use it also for projections
(e.g. `atFreq[f] hx.spot j`) when working with more than one frequency in
context; or `letI : Freq := f` in tactic mode to set a default. -/
scoped macro:45 "atFreq[" f:term "] " a:term:45 : term => `(letI : Freq := $f; $a)

variable {f g e : Freq}

theorem refl (f : Freq) : Peers f f := SameOrder.refl _

theorem freq (h : Peers f g) : f.N ≐ g.N := h

theorem symm (h : Peers f g) : Peers g f := h.freq.symm

theorem trans (h : Peers f g) (h' : Peers g e) : Peers f e :=
  h.freq.trans h'.freq

theorem of_two (h : Ev (f.N ≤ 2 * g.N ∧ g.N ≤ 2 * f.N)) : Peers f g := by
  have he : Ev (|f.N| ≤ 2 * |g.N| ∧ |g.N| ≤ 2 * |f.N|) := by
    filter_upwards [h, f.huge.pos, g.huge.pos] with _ h hf hg
    rwa [abs_of_pos hf, abs_of_pos hg]
  exact ⟨.of_at 2 (he.mono And.left), .of_at 2 (he.mono And.right)⟩

theorem two_of_tiny (h : atFreq[f] Tiny (g.N - f.N)) :
    Ev (f.N ≤ 2 * g.N ∧ g.N ≤ 2 * f.N) := by
  let : Freq := f
  filter_upwards [tiny_iff.mp h 0, f.huge.one_lt, g.huge.one_lt] with _ h hf hg
  rw [pow_zero, one_mul, abs_lt] at h
  constructor <;> linarith only [h.1, h.2, hf, hg]

theorem of_tiny (h : atFreq[f] Tiny (g.N - f.N)) : Peers f g :=
  of_two (two_of_tiny h)

variable (h : Peers f g)
include h

theorem rpow (a : ℝ) : f.N ^ a ≐ g.N ^ a := by
  have h' : f.N ≐[Budget.base] g.N := ⟨Budget.base.of_bound h.1, Budget.base.of_bound h.2⟩
  have powers : Budget.base.StdPowers 0 := by
    rw [← Budget.level_zero]
    exact fun _ => Budget.level_pow
  have ha := h'.rpow powers (.const a) f.huge.pos g.huge.pos
  exact ⟨Budget.bound_base.mp ha.1, Budget.bound_base.mp ha.2⟩

theorem later (hf : @Later f) : @Later g := by
  have hi := sharp_huge (@Later.huge f hf)
  exact ⟨(sharp_huge_iff (g.huge.pos.mono le_of_lt)).mp
    (fun h' => hi ((sharp.of_bound h.1).trans h'))⟩

private theorem poly_le : @poly f ≤ @poly g :=
  (f.huge.poly_le_iff_lt g.huge).mpr fun h' =>
    f.huge.one_strict (((@subpow f).of_bound h.1).trans h')

private theorem subpow_le : @subpow f ≤ @subpow g :=
  (f.huge.subpow_le_iff_poly_le g.huge).mpr h.poly_le

theorem poly_eq : @poly f = @poly g := le_antisymm h.poly_le h.symm.poly_le

theorem subpow_eq : @subpow f = @subpow g := le_antisymm h.subpow_le h.symm.subpow_le

variable {p : Hy ℝ}

theorem scale (hp : atFreq[f] Scale p) : atFreq[g] Scale p :=
  atFreq[g] ⟨atFreq[f] hp.pos, h.subpow_eq ▸ (atFreq[f] hp.lower),
    h.subpow_eq ▸ (atFreq[f] hp.upper.trans ((@subpow f).of_bound (h.1.pow _)))⟩

theorem high (hp : atFreq[f] High p) : atFreq[g] High p :=
  atFreq[g] ⟨atFreq[f] hp.pos, h.subpow_eq ▸ (atFreq[f] hp.large),
    (h.scale (atFreq[f] hp.scale)).upper⟩

theorem tame : (atFreq[f] Tame p) → atFreq[g] Tame p := by
  unfold Tame
  rw [h.poly_eq]
  exact id

theorem tiny : (atFreq[f] Tiny p) → atFreq[g] Tiny p := by
  unfold Tiny
  rw [h.poly_eq]
  exact id

theorem fuzz {X E : Type*} [PseudoMetricSpace E] {x y : Hy (X → E)}
    (hx : atFreq[f] x ≋ y) : atFreq[g] x ≋ y :=
  fun z => h.tiny (hx z)

/-! ## Fourier and packet calculus -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : Hy (X → E)}

theorem moderate : (atFreq[f] Moderate x) → atFreq[g] Moderate x := by
  unfold Moderate
  rw [h.poly_eq]
  exact id

theorem speed : (atFreq[f] Speed p x) → atFreq[g] Speed p x := by
  unfold Speed Tame
  rw [h.poly_eq, h.subpow_eq]
  exact id

end

section

open Micro
variable {n : ℕ} {x : Hy (V n → E)}

theorem treg (hx : atFreq[f] TReg x) : atFreq[g] TReg x :=
  atFreq[g] ⟨atFreq[f] hx.per, atFreq[f] h.moderate hx.mod⟩

theorem spect {k : Hy (Λ n)} : (atFreq[f] Spect x k) → atFreq[g] Spect x k := by
  unfold Spect Tiny
  rw [h.poly_eq]
  exact id

theorem low (hx : atFreq[f] Low p x) : atFreq[g] Low p x :=
  atFreq[g] ⟨atFreq[f] h.treg hx.reg, fun {_} hk =>
    atFreq[f] h.subpow_eq ▸ hx.spect (h.symm.spect hk)⟩

theorem packed {b : Budget} (hx : atFreq[f] Packed b p x) : atFreq[g] Packed b p x :=
  atFreq[g] ⟨atFreq[f] h.treg hx.reg, fun {_} hk => atFreq[f] hx.spect (h.symm.spect hk)⟩

theorem packet (hx : atFreq[f] Packet p x) : atFreq[g] Packet p x := by
  unfold Packet
  rw [← h.subpow_eq]
  exact h.packed hx

end

variable {x : Hy (V 4 → E)}

theorem creg : (atFreq[f] CReg x) → atFreq[g] CReg x := by
  unfold CReg
  rw [h.poly_eq]
  exact id

theorem clow (hx : atFreq[f] CLow p x) : atFreq[g] CLow p x :=
  atFreq[g] ⟨atFreq[f] hx.zero, fun j => atFreq[f] h.low (hx.spot j)⟩

theorem cpacket (hx : atFreq[f] CPacket p x) : atFreq[g] CPacket p x :=
  atFreq[g] ⟨atFreq[f] hx.zero, fun j => atFreq[f] h.packet (hx.spot j)⟩

theorem cbundle {r : Prop} (hx : atFreq[f] CBundle r p x) : atFreq[g] CBundle r p x :=
  atFreq[g] ⟨atFreq[f] h.clow hx.low, fun hr hp =>
    atFreq[f] h.cpacket (hx.packet hr (h.symm.high hp))⟩

end Peers

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
