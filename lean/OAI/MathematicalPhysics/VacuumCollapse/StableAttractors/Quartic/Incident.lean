module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Kernel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI

/-!
# Incident waves and the physical quartic identity (V K5–6)

Connects the algebraic (Frame) and spectral (Kernel) parts of the
scattering calculation. Scatter supplies the estimates and finishes
the proof.

* `Trial.V`: first-column chord from plane waves and the probe.
  Wave and Lorenz equations.
* `Trial.packet_spec`: synthesis law for pair fields (squares).
* `Trial.budget` and `Trial.Ready.scatter`: physical quartic identity,
  conditional settlement by spectral pairing.
* `Trial.balanced`: second-harmonic pairing.
* `Trial.Decays`: propagation of decay bounds in a given regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section

open Chord Finset ER Trial Channel
open scoped Accelerate Real ComplexConjugate

/-! ## Harmonic selectors

We need to read out products in the chord ring, at various keys in degree
two (both channels), and at the quartic target (mean, both variations).
Here all keys are without insertion; see Action and Frame for conventions.
In this file `v e : Bool` usually index variation and probe respectively.
-/

/-- Counts of positive and negative letters. Degree is total, harmonic is
excess of positive over negative. -/
abbrev PM := Fin 3 × Fin 3

def pos1 : PM := (1, 0)
def pos3 : PM := (2, 1)
def Channel.index : Channel → PM
  | plus => (2, 0)
  | minus => (1, 1)

def bit (v : Bool) : Fin 2 := if v then 1 else 0

def key (p : PM) (v e : Bool) : Key := ⟨p.1, p.2, bit v, bit e, 0⟩

def Key.pm (t : Key) : PM := (t.p, t.m)
def Key.ε (t : Key) : Bool := decide (t.e = 1)

section
variable (p : PM) (v e : Bool)

@[simp] lemma pm_key : (key p v e).pm = p := rfl
@[simp] lemma δ_key : (key p v e).δ = v := by cases v <;> rfl
@[simp] lemma ε_key : (key p v e).ε = e := by cases e <;> rfl
@[simp] lemma h_key : (key p v e).h = 0 := rfl

@[simp] lemma k_pos1 : (key pos1 v e).k = 1 := rfl
@[simp] lemma k_pos3 : (key pos3 v e).k = 1 := rfl
@[simp] lemma k_index (s : Channel) : (key s.index v e).k = s.k := by cases s <;> rfl
@[simp] lemma n_index (s : Channel) : (key s.index v e).n = 2 := by cases s <;> rfl

end

private lemma bit_decide : ∀ v : Fin 2, bit (decide (v = 1)) = v := by decide

@[simp] lemma bit_δ (t : Key) : bit t.δ = t.v := bit_decide _
@[simp] lemma bit_ε (t : Key) : bit t.ε = t.e := bit_decide _

lemma Key.key {t : Key} (h : t.h = 0) : Quartic.key t.pm t.δ t.ε = t :=
  Key.ext rfl rfl (bit_δ _) (bit_ε _) h.symm

private lemma cases1 :
    ∀ p : PM, p.1.val + p.2.val = 1 → p = pos1 ∨ p = pos1.swap := by decide

private lemma cases2 :
    ∀ p : PM, p.1.val + p.2.val = 2 →
    p = plus.index ∨ p = plus.index.swap ∨ p = minus.index := by decide

/-- The line at counts p, probe bit e. Thus
`line p e f v x` and `f.sel x p v e` both read the same coefficient.
We favor `sel` in pointwise product calculations extracting variation/probe
effects (especially `f.sel x p`, a two-bit array). We use `line` to work
with fields, especially for radiation estimates in Scatter. -/
def line (p : PM) (e : Bool) (f : Poly) : Line :=
  fun v => (f.cf (key p v e)).val

lemma line_reg (p e f v x) : CAt ⊤ (line p e f v) x := (f.cf _).cAt x

namespace Chord

def atKey (x : X 3) (t : Key) : Poly →+ ℂ :=
  AddMonoidHom.mk' (fun f => (f.cf t).val x) (fun _ _ => by simp)

lemma atKey_apply (x t f) : atKey x t f = (f.cf t).val x := rfl

@[simp] lemma at_real (x t c f) :
    atKey x t (real c * f) = (c : ℂ) * atKey x t f := by
  rw [atKey_apply, cf_real_mul]
  rfl

/-- Harmonic selector in a physical polynomial. -/
def sel (f : Poly) (x : X 3) (p : PM) (v e : Bool) : ℂ :=
  atKey x (key p v e) f

lemma sel_helm (f : Poly) (x p v e) :
    (helmOp f).sel x p v e = hel (key p v e).k (fun y => f.sel y p v e) x := by
  rw [sel, atKey_apply, cf_helmOp, Smooth.box_val]
  rfl

variable {f g : Poly} (x : X 3)

lemma Echo.swap (hf : Echo f) (p : PM) (v e) :
    f.sel x p.swap v e = conj (f.sel x p v e) :=
  hf (key p v e) x

lemma Clear.noSel (hf : Clear .probe f) (p v) : f.sel x p v true = 0 := by
  rw [sel, atKey_apply, hf.cf rfl]
  rfl

lemma sel_mark (p v e) :
    (mark .probe f).sel x p v e = if e then f.sel x p v e else 0 := by
  cases e <;> simp [sel, atKey_apply, Flag.get, key, bit]

def splits : Bool → Finset (Bool × Bool)
  | false => {(false, false)}
  | true => {(false, true), (true, false)}

private lemma mem_splits (a b c : Bool) :
    (a, b) ∈ splits c ↔ (bit a).val + (bit b).val = (bit c).val := by
  cases a <;> cases b <;> cases c <;> decide

def share (v : Bool) (F : Bool → Bool → ℂ) :=
  ∑ ab ∈ splits v, F ab.1 ab.2

@[simp] lemma share₀ (F) : share false F = F false false := sum_singleton ..
@[simp] lemma share₁ (F) : share true F = F false true + F true false := by
  simp [share, splits]

/-- Convolution in the two bits: Leibniz rule with two variations. -/
def lace (v e : Bool) (F G : Bool → Bool → ℂ) : ℂ :=
  share e fun a b => share v fun c d => F c a * G d b

lemma lace_comm (v e F G) : lace v e F G = lace v e G F := by
  cases v <;> cases e <;> simp only [lace, share₀, share₁] <;> ring

private def cuts (d : ℕ) (p : PM) : Finset (PM × PM) :=
  univ.filter fun (a, b) =>
    a.1.val + b.1.val = p.1.val ∧ a.2.val + b.2.val = p.2.val ∧ a.1.val + a.2.val = d

private lemma sel_mul {d} (hf : PureDegree d f) (p : PM) (v e) :
    (f*g).sel x p v e =
      ∑ q ∈ cuts d p, lace v e (f.sel x q.1) (g.sel x q.2) := by
  rw [sel, atKey_apply, cf_mul, Smooth.val_sum, Finset.sum_apply]
  rewrite [← sum_filter_of_ne (p := fun q => q.1.n = d)]
  swap
  · intro q _ ne
    exact hf _ (fun h => ne (by rw [h, zero_mul]; rfl))
  unfold lace share
  rw [← sum_product', ← sum_product']
  symm
  refine sum_bij'
    (fun ⟨⟨(p, q), a, b⟩, c, d⟩ _ => (key p c a, key q d b))
    (fun ⟨a, b⟩ _ => (((a.pm, b.pm), a.ε, b.ε), a.δ, b.δ))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [cuts, mem_product, mem_filter, mem_univ, true_and, Key.mem_splits]
  · rintro ⟨⟨⟨_, _⟩, _, _⟩, _, _⟩ ⟨⟨⟨hap, ham, han⟩, he⟩, hv⟩
    exact ⟨⟨hap, ham, (mem_splits ..).mp hv, (mem_splits ..).mp he, rfl⟩, han⟩
  · rintro ⟨a, b⟩ ⟨⟨hp, hm, hv, he, -⟩, hn⟩
    simp only [mem_splits, bit_δ, bit_ε]
    exact ⟨⟨⟨hp, hm, hn⟩, he⟩, hv⟩
  · simp
  · rintro ⟨a, b⟩ ⟨hm, -⟩
    have h : a.h.val + b.h.val = 0 := hm.h
    exact Prod.ext (a.key (by omega)) (b.key (by omega))

lemma sel_mul_plus (hf : PureDegree 1 f) (v e) :
    (f*g).sel x plus.index v e = lace v e (f.sel x pos1) (g.sel x pos1) := by
  rw [sel_mul x hf, show cuts 1 plus.index = {(pos1, pos1)} from by decide, sum_singleton]

lemma sel_mul_minus (hf : PureDegree 1 f) (v e) :
    (f*g).sel x minus.index v e =
      lace v e (f.sel x pos1) (g.sel x pos1.swap) +
      lace v e (g.sel x pos1) (f.sel x pos1.swap) := by
  have h : cuts 1 minus.index = {(pos1, pos1.swap), (pos1.swap, pos1)} := by decide
  rw [sel_mul x hf, h, sum_insert (by decide), sum_singleton]
  exact congrArg (_ + ·) (lace_comm ..)

/-! ### Reading the target -/

lemma twine_comm (u g) : twine u g = twine g u := by
  simp only [twine, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private def two (F G : Bool → Bool → ℂ) :=
  twine (F · false) (G · true) + twine (G · false) (F · true)

private lemma two_comm (F G) : two F G = two G F := add_comm ..

private lemma lace_twines (hf : Echo f) (p : PM) (G) :
    (lace true true (f.sel x p.swap) G).re = two (f.sel x p) G := by
  simp only [lace, share₁, hf.swap, two, Complex.add_re]
  rw [twine_comm (G · false)]
  rfl

private lemma target_two (hf : PureDegree 2 f) (ef : Echo f) (eg : Echo g) :
    (atKey x .target (f*g)).re =
      ∑ s : Channel, s.mult * two (f.sel x s.index) (g.sel x s.index) := by
  change ((f*g).sel x (2, 2) true true).re = _
  have h : cuts 2 (2, 2) =
      {(plus.index.swap, plus.index), (plus.index, plus.index.swap),
        (minus.index.swap, minus.index)} := by decide
  rw [sel_mul x hf, h, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [show univ = ({plus, minus} : Finset Channel) from by decide,
    sum_insert (by decide), sum_singleton]
  rw [Complex.add_re, Complex.add_re, lace_twines x ef, lace_comm _ _ (f.sel x plus.index),
    lace_twines x eg, lace_twines x ef]
  rw [two_comm (g.sel x plus.index), ← add_assoc]
  simp [mult, two_mul]

lemma target_pow (hf : PureDegree 2 f) (ef : Echo f) :
    (atKey x .target (f^2)).re =
      2 * coupling (fun s v => f.sel x s.index v false) (fun s v => f.sel x s.index v true) := by
  rw [sq, target_two x hf ef ef, coupling, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [two, ← two_mul, mul_left_comm]

lemma target_exchange (hf : PureDegree 2 f) (cf : Clear .probe f) (ef : Echo f) (eg : Echo g) :
    (atKey x .target (f*g)).re =
      coupling (fun s v => f.sel x s.index v false) (fun s v => g.sel x s.index v true) := by
  rw [target_two x hf ef eg, coupling]
  exact sum_congr rfl fun _ _ => by
    simp only [two, twine, cf.noSel, mul_zero, add_zero, Complex.zero_re]

lemma Supp.mark {p} (hf : Supp p f) (w : Flag) : Supp p (mark w f) := by
  intro t ne
  exact hf _ (fun h => ne (by rw [cf_mark, h, ite_self]))

lemma Echo.mark (hf : Echo f) : Echo (mark .probe f) := by
  intro t x
  rw [cf_mark, cf_mark, show Flag.probe.get t.opp = Flag.probe.get t from rfl]
  split
  · exact hf ..
  · simp

lemma target_green (hf : PureDegree 1 f) (ef : Echo f) (eg : Echo g) :
    (atKey x .target (mark .probe f * g)).re =
      2 * twine (fun v => f.sel x pos1 v true) (fun v => g.sel x pos3 v false) := by
  have hp : PureDegree 1 (mark .probe f) := Supp.mark hf _
  have h : cuts 1 (2, 2) = {(pos1.swap, pos3), (pos1, pos3.swap)} := by decide
  change ((mark .probe f*g).sel x (2, 2) true true).re = _
  rw [sel_mul x hp, h, sum_insert (by decide), sum_singleton, Complex.add_re,
    lace_twines x ef.mark, lace_comm, lace_twines x eg, two_comm, ← two_mul,
    twine_comm (fun v => f.sel x pos1 v true), two]
  simp [twine, sel_mark]

/-! ## Closure of pitched chords -/

namespace Echo

lemma zero : Echo 0 := fun _ _ => by simp

lemma add (hf : Echo f) (hg : Echo g) : Echo (f+g) := fun t x => by
  rw [cf_add, cf_add]
  simp only [Smooth.val_add, Pi.add_apply, hf t x, hg t x, star_add]

lemma sub (hf : Echo f) (hg : Echo g) : Echo (f-g) := fun t x => by
  rw [cf_sub, cf_sub]
  simp only [Smooth.val_sub, Pi.sub_apply, hf t x, hg t x, star_sub]

lemma real (c : ℝ) : Echo (real c) := fun t x => by
  rw [Chord.real, RingHom.comp_apply, cf_C, cf_C]
  have he : t.opp = 0 ↔ t = 0 := ⟨fun h => congrArg Key.opp h, by rintro rfl; rfl⟩
  simp only [he]; split
  · exact (Complex.conj_ofReal c).symm
  · simp

private lemma revMix {a b t : Key} (h : a.Mix b t) :
    a.opp.Mix b.opp t.opp := ⟨h.m, h.p, h.v, h.e, h.h⟩

lemma mul (hf : Echo f) (hg : Echo g) : Echo (f*g) := fun t x => by
  rw [cf_mul, cf_mul, Smooth.val_sum, Smooth.val_sum, Finset.sum_apply, Finset.sum_apply, star_sum]
  symm
  apply sum_bij' (fun z _ => (z.1.opp, z.2.opp)) (fun z _ => (z.1.opp, z.2.opp))
    (fun _ h => Key.mem_splits.mpr (revMix (Key.mem_splits.mp h)))
    (fun _ h => Key.mem_splits.mpr (revMix (Key.mem_splits.mp h)))
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro z _
  simp only [Smooth.val_mul, Pi.mul_apply, hf _, hg _, star_mul']

private lemma spatial {a b : Smooth} (h : ∀ y, b.val y = star (a.val y)) (i : Fin 3) (y) :
    (Smooth.D i b).val y = star ((Smooth.D i a).val y) := by
  rw [Smooth.val_D, funext h]
  exact pd_clm i (Complex.conjCLE : ℂ →L[ℝ] ℂ) (a.diff _)

lemma D (hf : Echo f) (b : Frame) (i) : Echo (b.D i f) := fun t x => by
  rw [Frame.cf_D, Frame.cf_D, Smooth.lab_eq, Smooth.lab_eq]
  have h (j) :
      (Smooth.partialAt t.opp j (f.cf t.opp)).val x =
        star ((Smooth.partialAt t j (f.cf t)).val x) := by
    cases j using Fin.cases
    · simp only [Smooth.partialAt_zero, Key.k_opp, Smooth.val_mul, Pi.mul_apply,
        Smooth.K_val, hf t x]
      simp
    · rw [Smooth.partialAt_succ, Smooth.partialAt_succ]
      exact spatial (hf t) _ _
  simp only [Smooth.val_sum, Smooth.val_mul, Smooth.K_val, Finset.sum_apply,
    Pi.mul_apply, h, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]

lemma helm (hf : Echo f) : Echo (helmOp f) := fun t x => by
  have h (i) := spatial (spatial (hf t) i) i x
  simp only [cf_helmOp, Smooth.box, Smooth.val_add, Smooth.val_sum, Smooth.val_mul,
    Smooth.K_val, Finset.sum_apply, Pi.add_apply, Pi.mul_apply, hf t x, h]
  simp

end Echo

variable {w : Flag}

lemma Clear.sub (hf : Clear w f) (hg : Clear w g) : Clear w (f-g) :=
  .of_cf fun _ h => by rw [cf_sub, hf.cf h, hg.cf h, sub_zero]

lemma Clear.read {ι : Type} {H : ι → Poly} (h : ∀ i, Clear w (H i)) (r : Rank ι) :
    Clear w (read r H) := by
  unfold Quartic.read
  split
  · exact .add (h _) (h _)
  · exact .sub (h _) (h _)

/-- The natural class for incident waves and their products:
homogeneous, no insertion and real (conjugation symmetry). -/
structure Pitch (d : ℕ) (f : Poly) : Prop where
  pure : PureDegree d f
  clear : Clear .insert f
  echo : Echo f

namespace Pitch

variable {d e : ℕ} {ι : Type}

lemma zero : Pitch d 0 := ⟨Supp.zero, .zero, .zero⟩

lemma real (c) : Pitch 0 (real c) := ⟨.real _, .C _, .real _⟩

lemma add (hf : Pitch d f) (hg : Pitch d g) : Pitch d (f+g) :=
  ⟨hf.pure.add hg.pure, hf.clear.add hg.clear, hf.echo.add hg.echo⟩

lemma sub (hf : Pitch d f) (hg : Pitch d g) : Pitch d (f-g) :=
  ⟨Supp.sub hf.pure hg.pure, hf.clear.sub hg.clear, hf.echo.sub hg.echo⟩

lemma mul (hf : Pitch d f) (hg : Pitch e g) : Pitch (d+e) (f*g) :=
  ⟨hf.pure.mul hg.pure, hf.clear.mul hg.clear, hf.echo.mul hg.echo⟩

lemma scale (c) (hf : Pitch d f) : Pitch d (Chord.real c * f) :=
  Nat.zero_add d ▸ (real c).mul hf

lemma sum [Fintype ι] {H : ι → Poly} (h : ∀ i, Pitch d (H i)) :
    Pitch d (∑ i, H i) :=
  sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

lemma read {H : ι → Poly} (h : ∀ i, Pitch d (H i)) (r : Rank ι) :
    Pitch d (read r H) := by
  unfold Quartic.read
  split
  · exact .add (h _) (h _)
  · exact .sub (h _) (h _)

lemma D (hf : Pitch d f) (b : Frame) (i) : Pitch d (b.D i f) :=
  ⟨b.D_supp hf.pure i, b.D_clear hf.clear i, hf.echo.D b i⟩

lemma helm (hf : Pitch d f) : Pitch d (helmOp f) := by
  have h (t) (hz : f.cf t = 0) : (helmOp f).cf t = 0 := by simp [hz, Smooth.box]
  exact ⟨fun t ne => hf.pure t (mt (h t) ne),
    .of_cf fun _ ht => h _ (hf.clear.cf ht), hf.echo.helm⟩

/-- At pitch 1 it's enough to test positive harmonics. -/
lemma zero₁ (hf : Pitch 1 f) (h : ∀ x v e, f.sel x pos1 v e = 0) : f = 0 := by
  have hs (x v e) : f.sel x pos1.swap v e = 0 := by rw [hf.echo.swap, h, map_zero]
  apply Chord.ext
  intro t
  rw [cf_zero]
  by_contra ne
  have ht : t.h = 0 := by
    have : t.h ≠ 1 := fun he => ne (hf.clear.cf he)
    omega
  apply ne
  rw [← t.key ht]
  rcases cases1 t.pm (hf.pure t ne) with he | he <;> rw [he]
  · exact Smooth.ext fun _ => h ..
  · exact Smooth.ext fun _ => hs ..

end Pitch

lemma Pitch.mark {d} (hf : Pitch d f) : Pitch d (mark .probe f) :=
  ⟨Supp.mark hf.pure _, .of_cf fun _ h => by rw [cf_mark, hf.clear.cf h, ite_self], hf.echo.mark⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma twice_mark (f g : Poly) : mark .probe f * mark .probe g = 0 := by
  apply Chord.ext
  intro t
  rw [cf_mul, cf_zero]
  apply sum_eq_zero
  rintro ⟨a, b⟩ h
  have he := (Key.mem_splits.mp h).e
  simp only [cf_mark, Flag.get] at *
  split
  · rw [ite_eq_right (by omega), mul_zero]
  · rw [zero_mul]

/-- Remove probe. -/
def mute : Poly →+* Poly where
  toFun p := p - mark .probe p
  map_zero' := by rw [show mark .probe (0 : Poly) = 0 from Clear.zero, sub_self]
  map_one' := by rw [show mark .probe (1 : Poly) = 0 from Clear.C 1, sub_zero]
  map_add' _ _ := by rw [mark_add]; abel
  map_mul' _ _ := by
    rw [mark_mul, mul_sub, sub_mul, sub_mul, twice_mark, sub_zero, ← sub_add_eq_sub_sub]

lemma Pitch.mute {d} (hf : Pitch d f) : Pitch d (mute f) :=
  hf.sub hf.mark

@[simp] lemma mute_real (c) : mute (real c) = real c :=
  sub_eq_self.mpr (Clear.C _)

lemma mute_D (b : Frame) (i) :
    mute (b.D i f) = b.D i (mute f) := by
  rw [Frame.D]; change _ - _ = derivatives _ _ (_ - _)
  rw [mark_derivatives, sub_eq_iff_eq_add, ← Diff.add, sub_add_cancel]

@[simp] lemma mute_sel (p v e) :
    (mute f).sel x p v e = if e then 0 else f.sel x p v e := by
  change atKey _ _ (f - _) = _
  rw [map_sub]
  change f.sel x p v e - (mark .probe f).sel x p v e = _
  rw [sel_mark]; split <;> simp

end Chord

lemma Run.pitch (r : Run) (d i) : Pitch d (r.col d i) :=
  ⟨r.pure d i, r.no_insert .., r.echo d i⟩

namespace Frame

variable (b : Frame) {V : Ten Poly} (hv : ∀ i, Pitch 1 (V i))

include hv in
lemma slots_pitch (s) : Pitch 1 (b.slots V s) := by
  cases s
  · exact hv _
  · exact (hv _).D ..
  · exact ((hv _).D _ _).D ..

include hv in
lemma play_pitch (q) : Pitch 2 (b.play q V) :=
  Pitch.sum (fun _ => Pitch.scale _ ((b.slots_pitch hv _).mul (b.slots_pitch hv _)))

lemma slots_mute (s) : mute (b.slots V s) = b.slots (mute ∘ V) s := by
  cases s <;> simp only [slots, grad, hess, d4, dd4, Function.comp_apply, mute_D]

lemma play_mute (q) : mute (b.play q V) = b.play q (mute ∘ V) := by
  simp only [play, Form2.act, cross, map_sum, map_mul, mute_real, slots_mute]

include hv in
lemma C₁_pitch (i) : Pitch 1 (b.C₁ V i) := by
  rw [C₁, Raw.lorenz, half, ← real.map_rat_algebraMap]
  exact Pitch.sum (fun _ => Pitch.sum fun _ =>
    Pitch.scale _ (((hv _).D _ _).sub (Pitch.scale _ ((hv _).D _ _))))

lemma C₁_mute (i) : mute (b.C₁ V i) = b.C₁ (mute ∘ V) i := by
  simp only [C₁, Raw.lorenz, unpack, half, up, grad, d4, Function.comp_apply,
    map_sum, map_mul, map_sub, mute_real, mute_D, RingHom.map_rat_algebraMap]

lemma at_C₁ (x t i) :
    atKey x t (b.C₁ V i) =
      Raw.lorenz (cup b.g) (fun j => atKey x t ∘ b.grad V j) i := by
  rw [C₁, Raw.lorenz, half, ← real.map_rat_algebraMap]
  have he : Complex.ofReal half = half := Complex.ofRealHom.map_rat_algebraMap _
  change Complex.ofReal (algebraMap ℚ ℝ _) = _ at he
  simp only [up, unpack, Function.comp_apply, map_sum, map_sub, at_real, he]
  rfl

end Frame

/-! ## Beam synthesis

With the area measure on directions. On the first harmonic, lab
differentiation of a beam amounts to multiplying its sky amplitude
by i times the corresponding component of the sky covector.
-/

open Torus MeasureTheory

section
variable {a : Dir → ℂ}

namespace Plays

lemma read {ι : Type} {a : ι → Dir → ℂ} {u : ι → X 3 → ℂ}
    (h : ∀ i, Plays (a i) (u i)) (r : Rank ι) :
    Plays (fun d => read r (fun i => a i d)) (fun x => read r (fun i => u i x)) := by
  by_cases e : r.2 = true
  · simp only [Quartic.read, ite_eq_left e]
    exact (h _).add (h _)
  · simp only [Quartic.read, ite_eq_right e]
    exact (h _).sub (h _)

lemma lorenz {a : Dir → Four (Ten ℂ)} {u : X 3 → Four (Ten ℂ)}
    (h : ∀ i j, Plays (fun d => a d i j) (fun x => u x i j)) (v i) :
    Plays (fun d => Raw.lorenz v (a d) i) (fun x => Raw.lorenz v (u x) i) :=
  sum fun _ => sum fun _ => ((h _ _).sub ((h _ _).mul _)).mul _

end Plays

lemma cq_eq {g} (h : Temporal (unpack g)) (d i) :
    cq g d i = ↑(Low.J g 0 i) + ∑ j : Fin 3, ↑(Low.J g j.succ i) * -(d j : ℂ) := by
  rw [cq, skyQ_eq h, Mat.mv, Fin.sum_univ_succ]
  simp [Mat.tp]

/-- Lab frame derivative at key. -/
def lab (g : Ten ℝ) (i : Fin 4) (k : ℤ) (u : X 3 → ℂ) (x : X 3) :=
  ↑(Low.J g 0 i) * (Complex.I * k * u x) +
  ∑ j : Fin 3, ↑(Low.J g j.succ i) * pd j u x

lemma Run.lab_D (r : Run) (i) (f : Poly) (t : Key) :
    ((r.frame.D i f).cf t).val = lab r.g i t.k (f.cf t).val := by
  funext x
  rw [Frame.cf_D, Smooth.lab_eq, Smooth.val_sum, Finset.sum_apply, Fin.sum_univ_succ]
  simp only [Smooth.partialAt_succ]; rfl

lemma Plays.lab {u} (h : Plays a u) {g} (hg : Temporal (unpack g)) (i) :
    Plays (fun d => Complex.I * cq g d i * a d) (lab g i 1 u) := by
  unfold Quartic.lab
  push_cast
  refine (((h.mul _).mul _).add (sum fun j => (h.pd j).mul _)).congr ?_ (fun _ => rfl)
  intro d
  rw [cq_eq hg, mul_add, add_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact congrArg₂ (·+·) (by ring) (sum_congr rfl fun _ _ => by ring)

end

/-! ## Chord for the first column and probe

`Trial.V` is at pitch 1; each of its positive-harmonic coefficients
has the beam spectrum given by `solo`, including phase multipliers from
both y (variation) and z (probe). Thus V satisfies the linear field and
gauge equations. The proposition `Trial.Agrees` expresses that after
removing the probe we recover column one from the Run. That will follow
in Scatter from radiation match.
-/

namespace Chord

def Smooth.flip (s : Smooth) : Smooth :=
  ⟨fun x => star (s.val x), fun x => Complex.conjCLE.contDiff.contDiffAt.comp x (s.cAt x)⟩

variable (a : Bool → Bool → Smooth)

/-- Pitch-one extension from positive-frequency values. -/
def sing : Poly :=
  .mk fun t =>
    if t.n = 1 ∧ t.h = 0 then
      if t.p = 1 then a t.δ t.ε else (a t.δ t.ε).flip
    else 0

lemma sing_pos (v e) : (sing a).cf (key pos1 v e) = a v e := by
  rw [sing, cf_mk, ite_eq_left ⟨rfl, rfl⟩, δ_key, ε_key]
  rfl

lemma sing_pitch : Pitch 1 (sing a) := by
  refine ⟨?_, Clear.of_cf fun t ht => ?_, fun t x => ?_⟩
  · exact fun t ne => by
      rw [sing, cf_mk] at ne
      split at ne
      · exact ‹_ ∧ _›.1
      · exact (ne rfl).elim
  · change t.h = 1 at ht
    rw [sing, cf_mk, ite_eq_right (by omega)]
  · rw [sing, cf_mk, cf_mk, Key.n_opp, show t.opp.h = t.h from rfl]
    split
    · rename_i h
      unfold Key.n at h
      rw [show t.opp.p = t.m from rfl]
      split
      · rw [ite_eq_right (by omega)]
        exact (star_star _).symm
      · rw [ite_eq_left (by omega)]
        rfl
    · simp

end Chord

namespace Trial

variable (t : Trial)

def vol (d : X 3) (v e : Bool) :=
  trem v (t.y d) * trem e (t.z d)

def solo (s : Slot) (v e : Bool) (d : Dir) :=
  t.vol d v e * t.sky d s

lemma solo_cont (s v e) : Continuous (t.solo s v e) := by
  have hc (f) (h : COn ⊤ f (shell 3)) (w) :
      Continuous (fun d : Dir => trem w (f d)) := by
    cases w
    · exact continuous_const
    · exact continuous_const.mul (Complex.continuous_ofReal.comp h.continuousOn.domRestrict)
  exact ((hc _ t.y_smooth v).mul (hc _ t.z_smooth e)).mul
    ((continuous_apply s).comp t.continuous_sky)

/-- First column with the z-probe variation added. -/
def V : Ten Poly :=
  fun i => sing fun v e => ⟨_, beam_reg (t.solo_cont (.val i) v e)⟩

lemma V_pitch (i) : Pitch 1 (t.V i) := sing_pitch _

set_option backward.isDefEq.respectTransparency.types false in
lemma V_pos (v e i) :
    Plays (t.solo (.val i) v e) (fun x => (t.V i).sel x pos1 v e) := by
  refine ⟨t.solo_cont _ _ _, ?_⟩
  simp only [V, sel, atKey_apply, sing_pos]
  rfl

variable (v e : Bool)

private lemma play_D {f : Poly} {s : Slot}
    (h : Plays (t.solo s v e) (fun x => f.sel x pos1 v e))
    (i) (s') (hs : ∀ d : Dir, Complex.I * cq t.g d i * t.solo s v e d = t.solo s' v e d) :
    Plays (t.solo s' v e) (fun x => (t.frame.D i f).sel x pos1 v e) := by
  simp only [sel, atKey_apply, t.lab_D, k_pos1]
  exact (h.lab t.solved.temporal i).congr hs (fun _ => rfl)

lemma grad_pos (i s) :
    Plays (t.solo (.fst i s) v e) (fun x => (t.frame.grad t.V i s).sel x pos1 v e) :=
  t.play_D v e (t.V_pos v e s) i _ (fun _ => by
    simp only [solo, sky, dawn, light, planeJet]
    ring)

lemma slot_pos (s) :
    Plays (t.solo s v e) (fun x => (t.frame.slots t.V s).sel x pos1 v e) := by
  cases s with
  | val i => exact t.V_pos v e i
  | fst i s => exact t.grad_pos v e i s
  | snd i j s =>
    exact t.play_D v e (t.grad_pos v e j s) i _ (fun _ => by
      simp only [solo, sky, dawn, light, planeJet]
      ring)

lemma V_linear : t.frame.P t.V = 0 := by
  refine t.P_of_helm fun i => (t.V_pitch i).helm.zero₁ fun x v e => ?_
  rw [sel_helm, k_pos1, Int.cast_one]
  exact (t.V_pos v e i).hel x

open ER.Raw

lemma solo_lorenz (d : Dir) :
    lorenz (cup t.g) (fun j s => t.solo (.fst j s) v e d) = 0 := by
  let h := (Complex.I * t.vol d v e) • lamp (t.H d)
  have hc : Circular t.g d h := ((t.leading.circular d d.property).smul _).smul _
  have he : (fun j s => t.solo (.fst j s) v e d) = fun j => cq t.g d j • h := by
    funext j s
    simp only [solo, sky, dawn, light, planeJet, h, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, lorenz_symbol]
  exact hc.1

lemma V_gauge : t.frame.C₁ t.V = 0 := by
  funext i
  refine (t.frame.C₁_pitch t.V_pitch i).zero₁ fun x v e => ?_
  rw [sel, Frame.at_C₁]
  exact (Plays.lorenz (a := fun d j s => t.solo (.fst j s) v e d) (t.grad_pos v e)
    (cup t.g) i).vanishes (fun d => congrFun (t.solo_lorenz v e d) i) x

/-- Removing probe recovers the actual column. -/
def Agrees : Prop := mute ∘ t.V = t.U

lemma agrees_of_pos (h : ∀ i x v,
    (t.U i).sel x pos1 v false = (t.V i).sel x pos1 v false) : t.Agrees := by
  funext i
  refine sub_eq_zero.mp (((t.V_pitch i).mute.sub (t.pitch 1 i)).zero₁ fun x v e => ?_)
  rw [sel, map_sub, sub_eq_zero]
  change (mute _).sel _ _ _ _ = (t.U i).sel _ _ _ _
  rw [mute_sel]
  cases e
  · exact (h ..).symm
  · exact ((t.no_probe 1 i).noSel ..).symm

lemma U_gauge (h : t.Agrees) : t.frame.C₁ t.U = 0 := by
  funext i
  rw [← h, ← Frame.C₁_mute, V_gauge, Pi.zero_apply, map_zero]

/-- Pair field. -/
def duet (q : Square) := t.frame.play q t.V

lemma duet_pitch (q) : Pitch 2 (t.duet q) :=
  t.frame.play_pitch t.V_pitch _

lemma duet_mute (h : t.Agrees) (q) : mute (t.duet q) = t.frame.play q t.U := by
  rw [duet, Frame.play_mute, h]

end Trial

/-! ## Pair spectra

The quadratic packet from V has the predicted spectrum `Trial.signal`.
For the variations, the usual addition of phases here just amounts
to distributing bits. No symmetrization of the quartet measure is
needed; the symmetric polarization arises directly by taking half
of each ordering of the product.
-/

lemma Channel.Emit.share {s : Channel} {x : X 3}
    {a : Pair → Bool → Bool → ℂ} {z : Bool → Bool → ℂ}
    (h : ∀ i j, s.Emit x (fun p => a p i j) (z i j)) (v) :
    s.Emit x (fun p => share v (a p)) (share v z) := by
  cases v
  · simp only [share₀]; exact h ..
  · simp only [share₁]; exact (h _ _).add (h _ _)

namespace Trial

variable (t : Trial) (s : Channel) (v e : Bool)

def trill (p : Pair) :=
  trem v (s.phase t.y p) * trem e (s.phase t.z p)

private def string (i j : Slot) (p : Pair) :=
  t.trill s v e p * (t.sky p.1 i * s.bar (t.sky p.2 j))

lemma stamp_eq (b p) :
    t.stamp b s v e p = t.trill s v e p * s.note t.sky b p := by
  cases v <;> cases e <;> simp [stamp, tap, trill, trem, mul_assoc]

private lemma string_lace (i j p) :
    t.string s v e i j p =
      lace v e (fun c a => t.solo i c a p.1) (fun d b => s.bar (t.solo j d b p.2)) := by
  cases v <;> cases e
  all_goals
    simp only [string, lace, trill, share₀, share₁, solo, vol, trem, Bool.false_eq_true,
      ↓reduceIte, one_mul, mul_one, map_one, map_mul, bar_I, bar_real, phase,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  all_goals ring

private lemma string_emit (i j x) :
    s.Emit x (t.string s v e i j)
      (lace v e ((t.frame.slots t.V i).sel x pos1)
        (fun d b => s.bar ((t.frame.slots t.V j).sel x pos1 d b))) := by
  rw [funext (t.string_lace s v e i j), lace]
  refine Emit.share (fun a b => Emit.share (fun c d => ?_) _) _
  rw [congrFun (t.slot_pos c a i).eq x, congrFun (t.slot_pos d b j).eq x]
  exact s.emit_beam (t.solo_cont ..) (t.solo_cont ..) x

private lemma pair_emit (i j x) :
    s.Emit x (fun p => (↑s.weight / 2) * (t.string s v e i j p + t.string s v e j i p))
      ((t.frame.slots t.V i * t.frame.slots t.V j).sel x s.index v e) := by
  refine (((t.string_emit s v e i j x).add
    (t.string_emit s v e j i x)).mul _).congr (fun _ => rfl) ?_
  have h := t.frame.slots_pitch t.V_pitch
  cases s
  · rw [sel_mul_plus _ (h i).pure]
    simp only [weight, Complex.ofReal_one, bar, RingHom.id_apply]
    rw [lace_comm _ _ ((t.frame.slots t.V j).sel x pos1)]
    ring
  · have he (k) : (t.frame.slots t.V k).sel x pos1.swap =
        fun c d => minus.bar ((t.frame.slots t.V k).sel x pos1 c d) :=
      funext fun _ => funext fun _ => (h k).echo.swap ..
    rw [sel_mul_minus _ (h i).pure, he j, he i]
    norm_num [weight]

end Trial

/-! ### Read-outs -/

lemma read_smul {ι R S : Type} [AddCommGroup R] [DistribSMul S R]
    (r : Rank ι) (c : S) (x : ι → R) :
    read r (c • x) = c • read r x :=
  (map_read (DistribSMul.toAddMonoidHom _ c) r x).symm

lemma line_read (p e) (s : Exc) (F : Ten Poly) (v x) :
    line p e (read s F) v x = read s (fun i => line p e (F i) v x) :=
  map_read (atKey x (key p v e)) s F

lemma Chord.at_real_re (x t c f) :
    (atKey x t (real c * f)).re = c * (atKey x t f).re := by simp

namespace Trial

variable (t : Trial)

-- Read columns against exchange rank-one slots.

def lead (r : Exc) (e : Bool) : Line := line pos1 e (read r t.V)
def second (r : Exc) (s : Channel) : Line := line s.index false (read r t.Y)
def third (r : Exc) : Line := line pos3 false (read r t.W)

/-- Field from the quadratic form b applied to slots of V. -/
def packet (b : Square) (s : Channel) (e : Bool) : Line :=
  line s.index e (t.duet b)

lemma packet_spec (b s e v) : Spec (t.packet b s e v) (t.signal b s v e) := by
  apply s.spec (t.stamp_cont b s v e)
  intro x
  change s.Emit x _ ((t.duet b).sel x s.index v e)
  rw [duet, Frame.play, Form2.act, sel, map_sum]
  have h := Emit.sum fun i => ((t.pair_emit s v e i.1 i.2 x).mul (b i) :)
  apply h.congr
  · intro p
    rw [stamp_eq, note, sound, Form2.pol_eq, Complex.real_smul, mul_sum, mul_sum]
    simp only [string, Function.comp_apply]
    exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => (at_real ..).symm

def source (r : Exc) (s : Channel) (v : Bool) : Profile3 :=
  (-2*lapse2 t.g) • t.signal (exchange t.g r) s v false

/-- Second-column Helmholtz source spectrum by the column equation. -/
lemma second_spec (h : t.Agrees) (r) (s : Channel) (v) :
    Spec (-hel s.k (t.second r s v)) (t.source r s v) := by
  have he :
      -hel s.k (t.second r s v) =
        (-2*lapse2 t.g) • t.packet (exchange t.g r) s false v := by
    funext x
    change -hel s.k (fun y => (read r t.Y).sel y s.index v false) x = _
    rw [← k_index v false s, ← sel_helm, t.helm_Y_read,
      ← t.duet_mute h, sel, at_real]
    rw [Pi.smul_apply, Complex.real_smul, neg_mul, Complex.ofReal_neg, neg_mul]
    rw [← sel, mute_sel]
    rfl
  rw [he]
  exact (t.packet_spec _ _ _ _).smul _

lemma source_div (r v) :
    MemLp (fun w => t.source r plus v w / plus.denom w) 2 := by
  simpa only [source, Pi.smul_def, Complex.real_smul, mul_div_assoc] using
    (t.plus_div r v false).const_smul (-2*lapse2 t.g)

/-! ## Budget: pointwise quartic identity

At each x, a sum `cost` of pairings to be integrated via the quartet
measure, plus a divergence term (`waste`), equals a sum of Green terms.
-/

def contactCost (r : Contact) (x : X 3) :=
  coupling (fun s v => t.packet (contact r) s false v x)
    (fun s v => t.packet (contact r) s true v x)

def exchangeCost (r : Exc) (x : X 3) :=
  coupling (fun s v => t.second r s v x)
    (fun s v => t.packet (exchange t.g r) s true v x)

def green (r : Exc) (x : X 3) :=
  twine (fun v => t.lead r true v x) (fun v => hel 1 (t.third r v) x)

def cost (x : X 3) := combine t.g (fun r => t.contactCost r x) (fun r => t.exchangeCost r x)

def probeFlux (i) := t.frame.flux (t.V + t.Y) (mark .probe ∘ t.V) i

def insertFlux (i) :=
  t.frame.flux (t.V + (η : Poly) • t.Y) ((η : Poly) • t.Y) i

def waste (x : X 3) :=
  (atKey x .target (∑ i, t.frame.D i (t.probeFlux i))).re -
  (atKey x .both (∑ i, t.frame.D i (t.insertFlux i))).re

variable (x : X 3)

private lemma contact_read :
    (atKey x .target (t.frame.action t.V)).re =
      ∑ r, contactCoef t.g r * (2*t.contactCost r x) := by
  rw [atKey_apply, Frame.action_contact _ (fun i => (t.V_pitch i).pure),
    ← atKey_apply, map_sum, Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  have h := t.duet_pitch (contact r)
  rw [at_real_re]
  exact congrArg (_ * ·) (target_pow x h.pure h.echo)

private lemma exchange_read :
    (atKey x .target (t.frame.pair t.Y (t.frame.Q t.V))).re =
      ∑ r, fac t.g r * t.exchangeCost r x := by
  rw [Frame.pair_split, map_sum, Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [at_real_re, ← Frame.play_exchange]
  have p := Pitch.read (t.pitch 2) r
  exact congrArg (_ * ·) (target_exchange x p.pure (Clear.read (t.no_probe 2) _)
    p.echo (t.duet_pitch (exchange t.g r)).echo)

private lemma P_read (r : Exc) :
    real (2*lapse2 t.g) * read r (t.frame.P t.W) = -helmOp (read r t.W) := by
  rw [← smul_eq_mul, ← read_smul, map_read]
  simp only [read, Function.comp_apply, Pi.smul_apply, smul_eq_mul, t.P_helm]
  split <;> abel

private lemma green_read :
    (2*lapse2 t.g) *
      (atKey x .target (t.frame.pair (mark .probe ∘ t.V) (t.frame.P t.W))).re =
    -2 * ∑ r, fac t.g r * t.green r x := by
  rw [Frame.pair_split, map_sum, Complex.re_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [at_real_re, mul_left_comm, ← at_real_re, mul_left_comm _ (read ..), P_read, mul_neg,
    map_neg, Complex.neg_re]
  have he : read r (mark .probe ∘ t.V) = mark .probe (read r t.V) :=
    (map_read (marker .probe) _ _).symm
  have p := Pitch.read t.V_pitch r
  rw [he, target_green x p.pure p.echo (Pitch.read (t.pitch 3) r).helm.echo]
  simp only [sel_helm, k_pos3, Int.cast_one]
  change fac t.g r * -(2 * t.green r x) = _
  ring

/-- Pointwise quartic identity in physical variables. -/
lemma budget (h : t.Agrees) (hn : 3 ≤ t.n)
    (hg : ∀ i, Van .plain 3 (t.frame.C t.pert i)) :
    t.cost x + (lapse2 t.g / 2) * t.waste x =
      (-1/2) * ∑ r, fac t.g r * t.green r x := by
  have I := t.interaction hn (fun i => (t.V_pitch i).pure) (fun i => (t.V_pitch i).clear)
    (congrFun h) t.V_linear t.V_gauge hg
  have e := congrArg (fun f : Smooth => (f.val x).re) I.identity
  simp only [Smooth.val_sub, Smooth.val_add, Smooth.val_neg, Pi.add_apply, Pi.neg_apply,
    Pi.sub_apply, ← atKey_apply, Complex.add_re, Complex.sub_re, Complex.neg_re] at e
  rw [contact_read, exchange_read] at e
  rw [cost, combine, waste]
  unfold probeFlux insertFlux
  linear_combination green_read t x / 4 - (lapse2 t.g / 2) * e

end Trial

/-! ## Settlement by the scalar pairing law -/
open Filter

namespace Trial

variable (t : Trial)

/-- Signal of an outgoing amplitude for the probe, one rank at a time. -/
def echoTest (A : Low.Amp) (r : Exc) (d : X 3) :=
  t.z d * (conj (read r (t.H d)) * read r (A d)).re

/-- Far-field information required to conclude. Both sides of the budget
will be integrated with a cutoff χ, then we take a limit. -/
structure Ready (χ : ℝ → X 3 → ℝ) (A : Low.Amp) : Prop where
  cubic : 3 ≤ t.n
  agrees : t.Agrees
  gauge : ∀ i, Van .plain 3 (t.frame.C t.pert i)
  packet (b s v) :
    Resolvent (shade χ (t.packet b s false v)) 1 (t.signal b s v false)
  source (r s v) :
    Resolvent (shade χ (t.second r s v)) s.denom (t.source r s v)
  grad (r) : GradBound (shade χ (t.second r minus true))
  green (r) : Integrable (t.echoTest A r) (area 3) ∧
    Closing volume (shade χ (t.green r)) (2 * ∫ d, t.echoTest A r d ∂area 3)
  clean : Closing volume (shade χ t.waste) 0

lemma coupling_smul (c : ℝ) (u g) :
    coupling (fun s v => c • u s v) g = c * coupling u g := by
  rw [coupling, coupling, mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  simp only [twine, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma echoTest_eq (A d) :
    ∑ r, fac t.g r * t.echoTest A r d =
      -(t.z d * intensity t.g (-t.H d) (A d)) := by
  rw [intensity, dw_split_complex, Complex.re_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hn : read r (star (-t.H d)) = -conj (read r (t.H d)) := by
    let f := -(starRingEnd ℂ).toAddMonoidHom
    rw [star_neg]
    exact (map_read f r _).symm
  rw [echoTest, hn, neg_mul, mul_neg, Complex.neg_re, Complex.mul_re (fac t.g r : ℂ),
    Complex.ofReal_re, Complex.ofReal_im]
  ring

namespace Ready
open HasIntegral.Extensions

variable {t} {χ : ℝ → X 3 → ℝ} {A : Low.Amp}

private lemma value (h : t.Ready χ A) :
    Closing volume (shade χ t.cost) (law t.g t.H t.y t.z) := by
  have hc (r) : Matched (shade χ (t.contactCost r)) (t.contactFee r) := by
    refine (t.matched_contact r (h.packet _) (fun s v => t.packet_spec _ s true v)).congr
      ?_ (fun _ _ => rfl)
    intro R x
    exact coupling_smul (χ R x) (fun s v => t.packet (contact r) s false v x) _
  have he (r) : Matched (shade χ (t.exchangeCost r)) (t.exchangeFee r) := by
    refine (t.matched_exchange r (h.source r) (h.grad r)
      (fun s v => t.packet_spec _ s true v)).congr ?_ (fun _ _ => rfl)
    intro R x
    exact coupling_smul (χ R x) (fun s v => t.second r s v x) _
  refine (t.settle hc he).same (fun R x => ?_) rfl
  simp only [shade, cost, combine, smul_eq_mul]
  rw [mul_left_comm (χ R x), mul_add (χ R x), mul_sum, mul_sum (a := χ R x)]
  refine congrArg ((_) * ·) (congrArg₂ (·+·) ?_ ?_) <;> exact sum_congr rfl fun _ _ => by ring

lemma scatter (h : t.Ready χ A) :
    law t.g t.H t.y t.z = ∫ d, t.z d * intensity t.g (-t.H d) (A d) ∂area 3 := by
  have hl := h.value.add (h.clean.smul (lapse2 t.g / 2))
  have hr := (Closing.sum fun r => (h.green r).2.smul (fac t.g r)).smul (-1/2)
  rw [smul_zero, add_zero] at hl
  apply hl.unique
  refine hr.same (fun R x => ?_) ?_
  · simp only [smul_eq_mul, shade]
    rw [mul_left_comm _ (χ R x), ← mul_add (χ R x),
      t.budget x h.agrees h.cubic h.gauge, mul_left_comm (χ R x), mul_sum (a := χ R x)]
    simp only [mul_left_comm (χ R x) (fac _ _)]
  · have i := (HasIntegral.sum (s := univ) fun r _ =>
      ((h.green r).1.hasIntegral.smul 2).smul (fac t.g r)).smul (-1/2)
    refine i.eq.symm.trans ?_
    refine integral_congr_ae (.of_forall fun d => ?_)
    simp only [smul_eq_mul, mul_left_comm (fac _ _) (2:ℝ), ← mul_sum, echoTest_eq]
    ring

end Ready

/-- The second harmonic carries no net flux at infinity (cutoff pairing). -/
lemma balanced (h : t.Agrees) (χ : ℝ → X 3 → ℝ) (r v)
    (hu : Resolvent (shade χ (t.second r plus v)) plus.denom (t.source r plus v)) :
    Closing volume (shade χ (fun x =>
      (conj (t.second r plus v x) * hel 2 (t.second r plus v) x).im)) 0 := by
  have hl := (hu.pairing_self (t.second_spec h r plus v) (t.source_div r v)).smul (-1)
  refine hl.same (fun R x => ?_) (smul_zero _)
  simp only [shade, k, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Pi.neg_apply, Int.cast_ofNat, mul_neg, mul_assoc, Complex.neg_im,
    smul_eq_mul, neg_one_mul, neg_neg]
  simp

end Trial

/-!
## Far-field estimates in the chord ring

Far-field bookkeeping. We use the same finite poly algebra to propagate
decays of different harmonics through perturbative expressions.
-/

/-! ### Gauge split at the third column -/

namespace Run

/-- Gauge remainder formed from columns 1 and 2 alone. -/
def remainder (r : Run) := r.frame.C (r.U+r.Y)

variable (r : Run)

/-- Through degree two the gauge of the run is the remainder. -/
lemma C_through (i) {t : Key} (ht : t.n ≤ 2) :
    (r.frame.C r.pert i).cf t = (r.remainder i).cf t :=
  (r.frame.C_lead r.lead_Y (by decide) i).coeff (by rw [Flag.deg_plain]; omega)

open ER.Raw

/-- Through degree three, add the linear gauge of W. -/
lemma C_third (i) {t : Key} (ht : t.n ≤ 3) :
    (r.frame.C r.pert i).cf t = (r.remainder i).cf t + (r.frame.C₁ r.W i).cf t := by
  let b := r.frame
  let S := r.U+r.Y
  have hn : Flag.plain.deg t < 4 := by rw [Flag.deg_plain]; omega
  have full := b.C_lead (fun i => Lead.of_delta (r.lead_W i)) (by decide) i
  rw [← full.coeff hn]
  change (b.C (S+r.W) i).cf t = (b.C S i).cf t + (b.C₁ r.W i).cf t
  have hs (i) : Van .plain 1 (S i) := (r.lead_Y i).right
  have hw (i) : Van .plain 3 (r.W i) := (r.pitch 3 i).pure.van
  have plus (i) : Lead .plain 3 0 ((S+r.W) i) (S i) :=
    Lead.of_delta (by rw [Pi.add_apply, add_sub_cancel_left]; exact hw i)
  have small (i) : Van .plain 1 ((S+r.W) i) := (hs i).add ((hw i).mono (by decide))
  have hadd : b.grad (S+r.W) = b.grad S + b.grad r.W :=
    funext fun _ => funext fun _ => b.D.add ..
  rw [Frame.C, hadd, lorenz_add, Pi.add_apply, cf_add]
  refine congrArg₂ (·+·) ?_ ?_
  · have hu := b.inv_lead plus
    have hp := b.grad_lead (fun j => (hs j).lead (m := 3))
    apply Lead.coeff (d := 1) (m := 3) _ hn
    unfold Frame.C
    vpoly
  · have hu := b.inv_flat small
    have hp := b.grad_lead (fun j => (hw j).lead (m := 1))
    apply Lead.coeff (d := 3) (m := 1) _ hn
    unfold Frame.C₁
    vpoly

end Run

/-! ### Dephasing

Far from the axis, leading non-decaying terms can vary trivially by
transport of a single phase direction. Strip the expected phase shift
before estimating. At frequency zero (e.g., target of the action) no change.
-/

namespace Chord

/-- Remove from the variation the change induced by varying the
phase by y. Concretely, this amounts to a first-order time shift by
`-ε y`, with ε the nilpotent variation parameter. Compare
`Chord.mute` (also built from a derivation). -/
def dephase (y : X 3 → ℝ) (t : Key) (f : Poly) (x : X 3) : ℂ :=
  atKey x t f - if t.v = 1 then
    (Complex.I * t.k * y x) * atKey x {t with v := 0} f else 0

private def time := derivatives (fun i _ => if i = 0 then 1 else 0)

private def dot : Key := ⟨0, 0, 1, 0, 0⟩

private lemma mono_dot_sq (z : Smooth) : mono dot z * mono dot z = 0 :=
  Supp.eq (p := fun _ => False)
    (Supp.mul (p := fun i => i = dot) (q := fun i => i = dot)
      (Supp.monomial _ rfl) (Supp.monomial _ rfl)
      (by
        rintro i j t h rfl rfl
        have hv : 1+1 = t.v.val := h.v
        omega))
    (fun _ h => h)

private def twist (y : ℝ) : Poly →+* Poly where
  toFun f := f - mono dot (Smooth.K y) * time 0 f
  map_add' f g := by rw [time.add, mul_add]; abel
  map_zero' := by rw [← map_zero real]; simp only [time, derivatives_real, mul_zero, sub_zero]
  map_one' := by rw [← map_one real]; simp only [time, derivatives_real, mul_zero, sub_zero]
  map_mul' f g := by
    rw [time.mul]
    linear_combination -(time 0 f * time 0 g) * mono_dot_sq (Smooth.K y)

private lemma cf_dot (z : Smooth) (f : Poly) (t) :
    (mono dot z * f).cf t =
      if t.v = 1 then z * f.cf {t with v := 0} else 0 := by
  split
  · rename_i h
    apply cf_mono_mul
    constructor <;> simp [dot, h]
  · rw [cf_mul]
    refine sum_eq_zero ?_
    rintro ⟨i, j⟩ h
    have hi : i ≠ dot := by
      rintro rfl
      have : 1+j.v.val = t.v.val := (Key.mem_splits.mp h).v
      omega
    simp [hi]

private lemma twist_eq (y : X 3 → ℝ) (t f x) :
    atKey x t (twist (y x) f) = dephase y t f x := by
  rw [atKey_apply, dephase]
  change ((f - mono _ _ * time 0 f).cf t).val x = _
  rw [cf_sub, Smooth.val_sub, Pi.sub_apply, cf_dot, time, cf_derivatives, Smooth.lab_eq,
    sum_eq_single_of_mem 0 (mem_univ _) (fun j _ hj => by simp [hj])]
  simp only [Smooth.partialAt_zero, ↓reduceIte, Complex.ofReal_one, map_one, one_mul]
  split
  · simp only [atKey_apply, Smooth.val_mul, Smooth.K_val, Pi.mul_apply,
      show Key.k {t with v := 0} = t.k from rfl]
    ring
  · rfl

variable (y : X 3 → ℝ) (t : Key) (f g : Poly)

lemma dephase_zero : dephase y t 0 = 0 := by
  funext x; rw [← twist_eq, map_zero, map_zero]; rfl

lemma dephase_add : dephase y t (f+g) = dephase y t f + dephase y t g := by
  funext x; simp only [Pi.add_apply, ← twist_eq, map_add]

lemma dephase_mul :
    dephase y t (f*g) =
    ∑ ij ∈ t.splits, dephase y ij.1 f * dephase y ij.2 g := by
  funext x
  rw [← twist_eq, map_mul, atKey_apply, cf_mul, Smooth.val_sum, Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun _ _ => by rw [Pi.mul_apply, ← twist_eq, ← twist_eq]; rfl

lemma dephase_freq_zero (h : t.k = 0) :
    dephase y t f = (f.cf t).val := by funext x; simp [dephase, h, atKey_apply]

lemma dephase_mono {i : Key} (hi : i.k = 0) (z : Smooth) :
    dephase y t (mono i z) = if t = i then z.val else 0 := by
  by_cases h : t.k = 0
  · rw [dephase_freq_zero _ _ _ h, cf_mono]; split <;> rfl
  · have ht : t ≠ i := by rintro rfl; contradiction
    have hu : ({t with v := 0} : Key) ≠ i := by rintro rfl; contradiction
    funext x
    simp [dephase, atKey_apply, ht, hu]

lemma Echo.dephase {f} (hf : Echo f) :
    dephase y t.opp f = fun x => conj (dephase y t f x) := by
  funext x
  rw [Chord.dephase, Chord.dephase, Key.k_opp, show t.opp.v = t.v from rfl,
    show ({t.opp with v := 0} : Key) = Key.opp {t with v := 0} from rfl]
  split <;> simp [atKey_apply, hf _]

lemma dephase_mark :
    dephase y t (mark .probe f) = if t.e = 1 then dephase y t f else 0 := by
  funext x
  split <;> rename_i he <;> simp [dephase, atKey_apply, Flag.get, he]

lemma Pitch.off {f d} (hf : Pitch d f) (h : ¬ (t.n = d ∧ t.h = 0)) :
    dephase y t f = 0 := by
  have hz {t : Key} (ht : ¬ (t.n = d ∧ t.h = 0)) : f.cf t = 0 := by
    by_cases he : t.n = d
    · have : t.h = 1 := by omega
      exact hf.clear.cf this
    · exact hf.pure.coeff he
  funext x
  simp [dephase, atKey_apply, hz h, hz (t := {t with v := 0}) h]

end Chord

/-! ### Harmonic prices

For far-zone power counting (powers of distance). Allow 1/16 per
column as slack. Then:

* Nonzero harmonics must gain decay (1 for the first harmonic, 3/2
  for the second).
* The mean needs decay if carrying a derivative (positive d) or
  the probe. Giving that probe decay 2 works because creating such
  a mean requires at least two factors with nonzero harmonics (or a
  factor already at that status).
* After dephasing we demand half a power extra decay on the
  variation at every harmonic, including zero.

These charges are designed to control the gauge remainder (derivative
decay matters there) and leave strict decay beyond power -2 at the
target flux keys, both of which have the probe switched on.
-/

def feeIndex (d : ℤ) (t : Key) : ℤ :=
  if t.k = 0 then (if t.e = 1 then 4 else if 0 < d then 2 else 0)
  else if |t.k| = 1 then 2 else 3

def price (d : ℤ) (t : Key) : ℝ :=
  t.n / 16 - feeIndex d t / 2 - t.v.val / 2

lemma fee_nonneg (d t) : 0 ≤ feeIndex d t := by
  unfold feeIndex; split_ifs <;> decide

private lemma fee_high {t : Key} (h : t.k ≠ 0) (d) : 2 ≤ feeIndex d t := by
  rw [feeIndex, ite_eq_right h]
  split <;> decide

lemma fee_mix (d e) {i j t} (h : Key.Mix i j t) :
    feeIndex (d+e) t ≤ feeIndex d i + feeIndex e j := by
  have hk := h.k
  by_cases hi : i.k = 0
  · have ht : t.k = j.k := by omega
    by_cases hj : j.k = 0
    · have := h.e
      simp only [feeIndex, ht, hi, hj, ↓reduceIte]
      omega
    · have hi' := fee_nonneg d i
      refine (zero_add _).symm.trans_le (add_le_add hi' ?_)
      simp [feeIndex, ht, hj]
  by_cases hj : j.k = 0
  · have ht : t.k = i.k := by omega
    refine (add_zero _).symm.trans_le (add_le_add ?_ (fee_nonneg e j))
    simp [feeIndex, ht, hi]
  refine le_trans ?_ (add_le_add (fee_high hi d) (fee_high hj e))
  unfold feeIndex; split_ifs <;> decide

lemma price_mix (d e) {i j t} (h : Key.Mix i j t) :
    price d i + price e j ≤ price (d+e) t := by
  simp only [price, ← h.n, ← h.v, Nat.cast_add]
  have : (feeIndex (d+e) t : ℝ) ≤ feeIndex d i + (feeIndex e j : ℝ) := by
    exact_mod_cast fee_mix d e h
  linarith only [this]

lemma price_opp (d t) : price d (Key.opp t) = price d t := by
  simp [price, feeIndex, show t.opp.e = t.e from rfl, show t.opp.v = t.v from rfl]

/-- Rules for bounds in a given regime, with chosen dephasing y. -/
structure Meter where
  y : X 3 → ℝ
  B : ℝ → Profile3 → Prop
  mono {r s f} : r ≤ s → B r f → B s f
  zero (r) : B r 0
  const (z) : B 0 (fun _ => z)
  add {r f g} : B r f → B r g → B r (f+g)
  mul {r s f g} : B r f → B s g → B (r+s) (f*g)
  star {r f} : B r f → B r (fun x => conj (f x))

namespace Meter

variable (m : Meter)

/-- Decay class at one key. -/
def Pays (d : ℤ) (t : Key) (f : Poly) : Prop :=
  m.B (price d t) (dephase m.y t f)

/-- Simultaneous decay classes. -/
def Paid (d : ℤ) (f : Poly) : Prop := ∀ t, m.Pays d t f

lemma paid_zero (d) : m.Paid d 0 := fun _ => by
  rw [Pays, dephase_zero]; exact m.zero _

private lemma paid_constant (i : Key) (hi : i.k = 0) (hp : price 0 i = 0) (z) :
    m.Paid 0 (Chord.mono i (Smooth.K z)) := by
  intro t
  rw [Pays, dephase_mono _ _ hi]
  split
  · rename_i h; rw [h, hp]; exact m.const z
  · exact m.zero _

lemma paid_real (c) : m.Paid 0 (real c) :=
  m.paid_constant 0 rfl (by norm_num [price, feeIndex]) _

lemma paid_η : m.Paid 0 η :=
  m.paid_constant .ins rfl (by norm_num [price, feeIndex, Key.ins, Key.k, Key.n]) 1

variable {m} {d e : ℤ} {f g : Poly}

lemma Paid.add (hf : m.Paid d f) (hg : m.Paid d g) : m.Paid d (f+g) := fun _ => by
  rw [Pays, dephase_add]
  exact m.add (hf _) (hg _)

lemma Paid.mul (hf : m.Paid d f) (hg : m.Paid e g) : m.Paid (d+e) (f*g) := by
  intro t
  rw [Pays, dephase_mul]
  refine sum_induction _ _ (fun _ _ => m.add) (m.zero _) (fun _ h => ?_)
  exact m.mono (price_mix d e (Key.mem_splits.mp h)) (m.mul (hf _) (hg _))

lemma Paid.neg (hf : m.Paid d f) : m.Paid d (-f) := by
  simpa using (m.paid_real (-1)).mul hf

lemma Paid.mark (hf : m.Paid d f) : m.Paid d (mark .probe f) := fun _ => by
  rw [Pays, dephase_mark]
  split
  · exact hf _
  · exact m.zero _

lemma Paid.mute (hf : m.Paid d f) : m.Paid d (mute f) := by
  change m.Paid d (f-Chord.mark .probe f)
  rw [sub_eq_add_neg]
  exact hf.add hf.mark.neg

def checks (m : Meter) : PolyRel Unit Poly Poly where
  rel d f _ := m.Paid d (f ())
  zero := m.paid_zero
  rat q := by
    change m.Paid 0 (algebraMap _ _ q)
    rw [← real.map_rat_algebraMap]
    exact m.paid_real _
  add := Paid.add
  mul := Paid.mul

lemma Pays.opp {t} (h : m.Pays d t f) (hf : Echo f) : m.Pays d t.opp f := by
  rw [Pays, price_opp, hf.dephase]
  exact m.star h

private lemma by_pm {n} (hf : Pitch n f)
    (h : ∀ p : PM, p.1.val + p.2.val = n → ∀ v e, m.Pays d (key p v e) f) :
    m.Paid d f := by
  intro t
  by_cases ht : t.n = n ∧ t.h = 0
  · rw [← t.key ht.2]
    exact h t.pm ht.1 _ _
  · rw [Pays, hf.off _ _ ht]
    exact m.zero _

lemma first (hf : Pitch 1 f)
    (h : ∀ v e, m.Pays d (key pos1 v e) f) : m.Paid d f := by
  apply by_pm hf
  intro p hp v e
  rcases cases1 p hp with rfl | rfl
  · exact h v e
  · exact (h v e).opp hf.echo

lemma second (hf : Pitch 2 f) (hc : Clear .probe f)
    (h : ∀ (s : Channel) v, m.Pays d (key s.index v false) f) : m.Paid d f := by
  apply by_pm hf
  rintro p hp v (_ | _)
  · rcases cases2 p hp with rfl | rfl | rfl
    · exact h _ _
    · exact (h plus v).opp hf.echo
    · exact h _ _
  · have he := dephase_mark m.y (key p v true) f
    rw [hc, dephase_zero, ite_eq_left (by rfl)] at he
    rw [Pays, ← he]; exact m.zero _

lemma Paid.lower (h : m.Paid 1 f) : m.Paid 0 f := by
  intro t
  refine m.mono ?_ (h t)
  have he : feeIndex 0 t ≤ feeIndex 1 t := by
    unfold feeIndex; omega
  unfold price; gcongr

structure Decay (m : Meter) (b : Frame) (H : Ten Poly) : Prop where
  value (i) : m.Paid 0 (H i)
  gradient (s i) : m.Paid 1 (b.D s (H i))

namespace Decay

variable {b : Frame} {H K : Ten Poly}

lemma add (h : m.Decay b H) (j : m.Decay b K) :
    m.Decay b (H+K) :=
  ⟨fun i => (h.value i).add (j.value i), fun s i => by
    rw [Pi.add_apply, b.D.add]; exact (h.gradient s i).add (j.gradient s i)⟩

lemma mute (h : m.Decay b H) : m.Decay b (mute ∘ H) :=
  ⟨fun i => (h.value i).mute, fun s i => by
    rw [Function.comp_apply, ← mute_D]; exact (h.gradient s i).mute⟩

lemma mark (h : m.Decay b H) : m.Decay b (mark .probe ∘ H) :=
  ⟨fun i => (h.value i).mark, fun s i => by
    rw [Function.comp_apply, Frame.D, ← mark_derivatives]; exact (h.gradient s i).mark⟩

lemma insert (h : m.Decay b H) : m.Decay b ((η : Poly) • H) := by
  constructor
  · intro i
    rw [Pi.smul_apply, smul_eq_mul]
    exact (m.paid_η.mul (h.value i) :)
  · intro s i
    rw [Pi.smul_apply, smul_eq_mul, b.D.mul, Frame.D_η, zero_mul, zero_add]
    exact (m.paid_η.mul (h.gradient s i) :)

lemma flux (h : m.Decay b H) (j : m.Decay b K) (i) :
    m.Paid 0 (b.flux H K i) :=
  Form.flux.polyrel m.checks
    (fun _ => b.flat) (b.flat) (fun _ => m.paid_real _)
    (fun _ => b.up) (b.up) (fun _ => m.paid_real _)
    (fun _ => H) (H) h.value
    (fun _ => b.grad H) (b.grad H) (fun s j => (h.gradient s j).lower)
    (fun _ => K) (K) j.value
    (fun _ => b.grad K) (b.grad K) (fun s i => (j.gradient s i).lower)
    i

lemma gauge (h : m.Decay b H) (i) : m.Paid 1 (b.C H i) := by
  have hu := Form.inverse.polyrel m.checks
    (fun _ => b.up) b.up (fun _ => m.paid_real _)
    (fun _ => b.M H) (b.M H) (fun i => (m.paid_real _).add (h.value i))
  exact Raw.lorenz.polyrel m.checks 0 1 (fun _ => b.inv H) (b.inv H) hu
    (fun _ => b.grad H) (b.grad H) h.gradient i

end Decay

end Meter

namespace Trial
open Meter

variable {t : Trial} {m : Meter}

/-- Decay verification only on the first two columns. -/
structure Decays (t : Trial) (m : Meter) : Prop where
  V : m.Decay t.frame t.V
  Y : m.Decay t.frame t.Y

lemma Decays.remainder (h : t.Decays m) (ha : t.Agrees) (i) :
    m.Paid 1 (t.remainder i) := by
  rw [Run.remainder, ← ha]
  exact (h.V.mute.add h.Y).gauge _

lemma Decays.probe (h : t.Decays m) (i) :
    m.B (-(9/4)) ((t.probeFlux i).cf .target).val := by
  have b := (h.V.add h.Y).flux h.V.mark i .target
  rw [Pays, dephase_freq_zero _ _ _ (by rfl),
    show price 0 Key.target = -(9/4) by norm_num [price, feeIndex, Key.k, Key.n, Key.target]] at b
  exact b

lemma Decays.insert (h : t.Decays m) (i) :
    m.B (-(9/4)) ((t.insertFlux i).cf .both).val := by
  have b := (h.V.add h.Y.insert).flux h.Y.insert i .both
  rw [Pays, dephase_freq_zero _ _ _ (by rfl),
    show price 0 Key.both = -(9/4) by norm_num [price, feeIndex, Key.k, Key.n, Key.both]] at b
  exact b

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
