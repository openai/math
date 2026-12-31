module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scatter.Delivery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scatter.Symbol
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Extracting the hub recipes

Here we read the symbol by applying the Laplacian to certain stress
payloads. The `Test` predicate says that we can do this — crucially,
it holds for the Newton potential, thanks to our deliveries of both
potential and gradient. When the scalar payload vanishes to second
order, the reading only involves its Hessian (`Symbol.symbol`); we
recover the tangential rows. Then by *raising* vanishing order we
get access to the lower jet too.

See end for the resulting recipes, which come with explicit price
exponents. The bookkeeping is deliberately loose; the final conversion
to recipe prices only needs these to be reasonably small numbers.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick
set_option autoImplicit false

variable [Scale]
namespace Scatter.Console

section
variable {E : Type} {E₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

abbrev dd (u v : AsymptoticVector3) (A : AsymptoticVector3 → E) :=
  dirDerivWithin univ u (dirDerivWithin univ v A)

theorem dd_smul {h : AsymptoticVector3 → 𝓡} {A : AsymptoticVector3 → E}
    (r : RegularOn h univ) (s : RegularOn A univ) (u v z) :
    dd u v (fun y => h y • A y) z =
      (dd u v h z • A z + dirDerivWithin univ v h z • dirDerivWithin univ u A z) +
      (dirDerivWithin univ u h z • dirDerivWithin univ v A z + h z • dd u v A z) := by
  have a := r.regAt (x := z) Filter.univ_mem
  have b := s.regAt (x := z) Filter.univ_mem
  refine (a.cds_smul_append b [u] v).trans ?_
  exact congrArg₂ (· + ·) ((a.cd v).cdr.dirDerivWithin_smul b.cdr u)
    (a.cdr.dirDerivWithin_smul (b.cd v).cdr u)

end

section
variable {h : AsymptoticVector3 → 𝓡} (r : RegularOn h univ)
include r

theorem dirDerivWithin_slide (x e v z) :
    dirDerivWithin univ v (fun y => chord x e y * h y) z =
      -(e ⬝ᵥ v) * h z + chord x e z * dirDerivWithin univ v h z := by
  rw [((reg_chord x e).regAt Filter.univ_mem).cdr.dirDerivWithin_mul
    (r.regAt Filter.univ_mem).cdr, dirDerivWithin_chord]

theorem dd_slide (x e u v z) :
    dd u v (fun y => chord x e y * h y) z =
      -(e ⬝ᵥ v) * dirDerivWithin univ u h z +
      (-(e ⬝ᵥ u) * dirDerivWithin univ v h z + chord x e z * dd u v h z) := by
  simpa only [dd, dirDerivWithin_chord, dirDerivWithin_const,
    zero_smul, zero_add, smul_eq_mul, zero_mul] using
    dd_smul (reg_chord x e) r u v z

private theorem dirDerivWithin_double (x e v z) :
    dirDerivWithin univ v (fun y => chord x e y ^ 2 * h y) z =
      (-2 * (e ⬝ᵥ v)) * (chord x e z * h z) +
      chord x e z * (chord x e z * dirDerivWithin univ v h z) := by
  simp only [sq, mul_assoc]
  rw [dirDerivWithin_slide ((reg_chord _ _).mul r), dirDerivWithin_slide r]
  ring

private theorem dd_double (x e v z) :
    dd v v (fun y => chord x e y ^ 2 * h y) z =
      chord x e z ^ 2 * dd v v h z +
        (2 * (e ⬝ᵥ v) ^ 2 * h z +
         (-4 * (e ⬝ᵥ v)) * (chord x e z * dirDerivWithin univ v h z)) := by
  simp only [sq, mul_assoc]
  rw [dd_slide ((reg_chord _ _).mul r), dirDerivWithin_slide r, dd_slide r]
  ring

end

variable [Params] [Console] {a d k : ℕ}
variable {H K : Song} {c : Family Slot} {e : AsymptoticVector3}

/-- Physical source before applying the Laplacian. -/
def piece (H : Song) (e : AsymptoticVector3) (c : Family Slot) : Bundle :=
  fun p z => (p.line e z ^ 2 * H p z) • carry (send c) p z

/-- A test multiplier: multiply any emitter by this song and a
squared chord, apply Laplacian, and we can read it. -/
structure Test (d : ℕ) (H : Song) : Prop where
  reg : ∀ p, RegularOn (H p) univ
  lap : ∀ {e}, ‖e‖ ≤ 1 → ∀ {a c}, Emits a c →
    Pays (d + a) (fun p => clap univ (piece H e c p))

namespace Test

/-! ## Product criterion -/

variable [HarmonicTransfer.FarApart] [Projection]

/-- The differentiated packet, less the part with two derivatives
on H (summed separately via the Laplacian). -/
private def rest (H : Song) (e : AsymptoticVector3) (c : Family Slot)
    (v : AsymptoticVector3) (p : Probe) (z : AsymptoticVector3) :=
  dd v v (piece H e c p) z - (p.line e z ^ 2 * dd v v (H p) z) • carry (send c) p z

private theorem rest_paid
    (r : ∀ p, RegularOn (H p) univ)
    (he : ‖e‖ ≤ 1) (hc : Emits a c) (j : Fin 3)
    (h : Delivers d H)
    (g : Delivers d (fun p z => p.line e z * dirDerivWithin univ (asymptoticUnitVec j) (H p) z)) :
    Pays (d + 18 + a) (rest H e c (asymptoticUnitVec j)) := by
  have b := (norm_dotProduct_le e (asymptoticUnitVec j)).trans
    (ProductBound.le_one he (norm_nonneg _) (norm_asymptoticUnitVec j).le)
  have b₁ : ‖2 * (e ⬝ᵥ asymptoticUnitVec j) ^ 2‖ ≤ 1 := by trop [b]
  have b₂ : ‖-4 * (e ⬝ᵥ asymptoticUnitVec j)‖ ≤ 1 := by trop [b]
  have b₃ : ‖-2 * (e ⬝ᵥ asymptoticUnitVec j)‖ ≤ 1 := by trop [b]
  have s := hc.stress
  have t := s.derivative j
  -- Laplacian product rule costs. Group by how many derivatives
  -- (0, 1 or 2) land on the emitter.
  have first := (((h s).times b₁).add ((g s).times b₂)).up
    (by omega : _ ≤ d + 18 + a)
  have cross := (((h.margin he t).times b₃).add (g.margin he t)).up
    (by omega : _ ≤ d + 18 + a)
  have last := ((h.margin he).margin he (t.derivative j)).up
    (by omega : _ ≤ d + 18 + a)
  refine ((first.add cross).add (cross.add last)).congr fun p z => ?_
  have R : RegularOn (fun z => chord p.pt e z ^ 2 * H p z) univ :=
    ((reg_chord _ _).pow _).mul (r p)
  unfold rest piece Probe.line
  rw [dd_smul R (s.reg _), dd_double (r p), dirDerivWithin_double (r p)]
  unfold dd
  rw [s.dirDerivWithin_carry, t.dirDerivWithin_carry]
  simp only [add_smul, sq, mul_assoc, mul_smul]
  exact (show ∀ a b c d : AsymptoticMatrix3, (b + c) + (c + d) = ((a + b) + c + (c + d)) - a from
    fun a b c d => by abel) _ _ _ _

/-- Criterion matching the three required delivery types. -/
theorem criterion
    (r : ∀ p, RegularOn (H p) univ)
    (h : Delivers d H)
    (g : ∀ e, ‖e‖ ≤ 1 → ∀ j, Delivers d
      (fun p z => p.line e z * dirDerivWithin univ (asymptoticUnitVec j) (H p) z))
    (l : ∀ e, ‖e‖ ≤ 1 → ∀ {a c}, Emits a c →
      Pays (d + a) (fun p z => (p.line e z ^ 2 * clap univ (H p) z) • carry (send c) p z)) :
    Test (d + 18) H where
  reg := r
  lap := by
    intro e he a c hc
    have b := Pays.sum fun j => rest_paid r he hc j h (g e he j)
    refine (b.add ((l e he hc).up (by omega))).congr fun p z => ?_
    simp only [rest, dd, clap, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_smul,
      sub_add_cancel]

theorem reached {f : Probe → 𝓡} (h : Reach d f) :
    Test (d + 70) (fun p _ => f p) := by
  refine criterion (fun _ => .const _) (Delivers.reached h) (fun _ _ _ => ?_)
    (fun _ _ {_ _} _ => ?_)
  · simpa only [dirDerivWithin_const, mul_zero] using (Delivers.zero (d := d + 52))
  · exact Pays.zero.congr fun _ _ => by rw [clap_const, mul_zero, zero_smul]

end Test

namespace Probe

variable (p : Probe)

theorem regular_input : Regular p.input := p.ok.regular_push op p.src
theorem supp : BoundedSupport p.input := p.ok.bounded_push op p.src

variable [NearlyInternal.ColKernelTheory]

theorem smooth : Regular p.pot := NearlyInternal.cNewton_op.reg p.regular_input p.supp

theorem grad (j) : dirDerivWithin univ (asymptoticUnitVec j) p.pot =
    NearlyInternal.cPDNewton j p.input :=
  NearlyInternal.dirDerivWithin_cNewton p.regular_input p.supp _

theorem lap : clap univ p.pot = -p.input := NearlyInternal.clap_cNewton p.regular_input p.supp

end Probe

namespace Test

theorem pot [HarmonicTransfer.FarApart] [Projection] [NearlyInternal.ColKernelTheory]
    [Broadcasts] : Test 50 Probe.pot := by
  refine criterion (fun p => Probe.smooth p) delivers_pot (fun e he j => ?_) ?_
  · simp only [Probe.grad]
    exact delivers_grad j he
  · intro e he a c hc
    exact (hc.feed he).neg.congr fun p z => by rw [Probe.lap, Pi.neg_apply, mul_neg, neg_smul]

/-! ## Building more tests -/

theorem up (h : Test d H) (le : d ≤ k) : Test k H :=
  ⟨h.reg, fun he _ _ hc => (h.lap he hc).up (Nat.add_le_add_right le _)⟩

theorem congr (h : Test d H) (eq : ∀ p z, H p z = K p z) : Test d K :=
  (funext fun p => funext (eq p)) ▸ h

/-- Multiply by a regular physical multiplier, affordable after pullback. -/
theorem times (h : Test d H) {r : AsymptoticVector3 → 𝓡} (hr : Regular r)
    (hb : Buy k (fun i x => r (Y i x))) :
    Test (d + k) (fun p z => r z * H p z) where
  reg p := hr.mul (h.reg p)
  lap := by
    intro e he a c hc
    refine ((h.lap he (hc.wrapped hb)).up (by omega)).congr fun p z => ?_
    apply congrArg (fun f => clap univ f z)
    funext y
    simp only [piece, send_wrap, carry_wrap, smul_smul, mul_assoc]
    rw [mul_comm (H p y)]

variable [HarmonicTransfer.FarApart]

private theorem reg_piece (h : Test d H) (hc : Emits a c) (e p z) :
    RegularAt (piece H e c p) z :=
  ((((reg_chord p.pt e).pow 2).mul (h.reg p)).smul (hc.stress.reg p)).regAt Filter.univ_mem

variable [Projection]

theorem sub (h : Test d H) (g : Test d K) :
    Test d (fun p z => H p z - K p z) where
  reg p := (h.reg p).sub (g.reg p)
  lap := by
    intro e he a c hc
    refine ((h.lap he hc).sub (g.lap he hc)).congr fun p z => ?_
    rw [← (h.reg_piece hc e p z).clap_sub (g.reg_piece hc e p z)]
    unfold piece
    simp only [mul_sub, sub_smul]

theorem add (h : Test d H) (g : Test d K) :
    Test d (fun p z => H p z + K p z) :=
  (h.sub ((g.sub g).sub g)).congr fun _ _ => by rw [sub_self, zero_sub, sub_neg_eq_add]

theorem sum {F : Fin 3 → Song} (h : ∀ j, Test d (F j)) :
    Test d (fun p z => ∑ j, F j p z) := by
  simp only [Fin.sum_univ_three]
  exact ((h _).add (h _)).add (h _)

theorem scale (h : Test d H) {r : Panel 𝓡} (b : Buy k r) :
    Test (k + d) (fun p z => r p.i p.x * H p z) where
  reg p := (RegularOn.const _).mul (h.reg p)
  lap := by
    intro e he a c hc
    refine (((h.lap he hc).scale b).up (by omega)).congr fun p z => ?_
    have eq : piece (fun p z => r p.i p.x * H p z) e c p =
        fun z => r p.i p.x • piece H e c p z := by
      funext y
      rw [piece, piece, smul_smul, mul_left_comm]
    rw [eq]
    simp only [clap_eq_sum_cds, (h.reg_piece hc e p z).cdr.cds_const_smul, Finset.smul_sum]

/-- Append a chord, allowing even a read-location-dependent axis. -/
theorem slide (h : Test d H) {w : Panel AsymptoticVector3} (b : Buy k w) :
    Test (k + (1 + d)) (fun p z => p.line (w p.i p.x) z * H p z) := by
  have t j : Test (1 + d) (fun p z => (p.pt j - z j) * H p z) := by
    have y := buy_Y.apply j
    have g := h.times (r := fun z => z j) (RegularOn.id.apply j) y
    exact ((h.scale y).sub (g.up (by omega))).congr fun _ _ => (sub_mul ..).symm
  refine (sum (fun j => (t j).scale (b.apply j))).congr fun p z => ?_
  simp only [Probe.line, chord, dotProduct, Finset.sum_mul, mul_assoc, Pi.sub_apply]

end Test
end Scatter.Console

/-! ## Reading the principal symbol -/

namespace Scatter.Console
open Matrix

theorem dd_eq {h : AsymptoticVector3 → 𝓡} {z} (r : RegularAt h z) (u v) :
    dd u v h z = u ⬝ᵥ (hess h z *ᵥ v) := by
  rw [hess, jacobianWithin_mulVec]
  unfold dd
  rw [r.dirDerivWithin_comm]
  have e : dirDerivWithin univ u h = fun y => u ⬝ᵥ cgrad univ h y :=
    funext fun _ => (dotProduct_cgrad ..).symm
  rw [e, (RegularAt.const u).cdr.dirDerivWithin_dot r.cgrad.cdr,
    dirDerivWithin_const, zero_dotProduct, zero_add]

private def both (M : AsymptoticMatrix3)
    (i j) := Symbol.score M (asymptoticUnitVec i + asymptoticUnitVec j) -
  Symbol.score M (asymptoticUnitVec i) - Symbol.score M (asymptoticUnitVec j)

private theorem both_eq (M : AsymptoticMatrix3) (i j) : both M i j = M i j + M j i := by
  have t u v : asymptoticUnitVec u ⬝ᵥ (M *ᵥ asymptoticUnitVec v) = M u v := by
    rw [asymptoticUnitVec_dotProduct]
    exact dotProduct_asymptoticUnitVec ..
  unfold both Symbol.score
  rw [mulVec_add]
  simp only [dotProduct_add, add_dotProduct, t]
  abel

private theorem polar (M : AsymptoticMatrix3) (w : AsymptoticVector3) :
    (2 : 𝓡)⁻¹ * ∑ i, w i * ∑ j, w j * both M i j = Symbol.score M w := by
  have e : (∑ i, w i * ∑ j, w j * both M i j) = w ⬝ᵥ ((M + Mᵀ) *ᵥ w) := by
    refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    change _ = ∑ j, (M i j + M j i) * w j
    exact Finset.sum_congr rfl fun j _ => by rw [both_eq, mul_comm]
  have b : w ⬝ᵥ (Mᵀ *ᵥ w) = w ⬝ᵥ (M *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [e, add_mulVec, dotProduct_add, b, ← two_mul, inv_mul_cancel_left₀ (by norm_num)]
  rfl

variable [Params] [Console] {d : ℕ}

abbrev plane : Fin 2 → Panel AsymptoticVector3 :=
  ![fun i x => (L i x).p, fun i x => (L i x).q]

abbrev normal : Panel AsymptoticVector3 := fun i x => (L i x).n

private theorem polarize {M : Probe → AsymptoticMatrix3}
    (h : ∀ e, ‖e‖ ≤ 1 → Reach d (fun p => Symbol.score (M p) e))
    {w} (b : Buy 1 w) :
    Reach (d + 2) (fun p => Symbol.score (M p) (w p.i p.x)) := by
  have single j := h (asymptoticUnitVec j) (norm_asymptoticUnitVec j).le
  have pair i j : Reach d (fun p => both (M p) i j) :=
    ((h _ (le_trans (IsUltrametricDist.norm_add_le_max ..)
      (max_le (norm_asymptoticUnitVec i).le (norm_asymptoticUnitVec j).le))).sub
        (single i)).sub (single j)
  have r := Reach.sum fun i => (Reach.sum fun j => (pair i j).scale (b.apply j)).scale (b.apply i)
  exact ((r.up (by omega : _ ≤ d + 2)).times (c := (2 : 𝓡)⁻¹) (by simp)).congr fun _ => polar ..

/-- Either normalized hub mode, with a cutoff equal to one on the pad. -/
def dial (m : Fin 2) : Family Slot :=
  fun i y => soft.val y • Symbol.duo (L i y) m

private theorem dial_here (p : Probe) (m) :
    send (dial m) p.i p.x = Symbol.birth p.lamp m := by
  rw [send, Shot.paint, dial, soft.one _ p.mem, one_smul]
  rfl

variable [HarmonicTransfer.FarApart]

theorem buy_p : Buy 1 (plane 0) := cheap_p.mono (by tfast)
theorem buy_q : Buy 1 (plane 1) := cheap_q.mono (by tfast)
theorem buy_n : Buy 1 normal := cheap_n.mono (by tfast)

private theorem dial_ok (m) : Emits 2 (dial m) := by
  refine ⟨(buy_cushion soft).scale (m := 1) (f := fun i y => Symbol.duo (L i y) m) ?_,
    fun i => .of_zero fun y hy hn => by rw [dial, soft.inside.zero_at hy hn, zero_smul]⟩
  fin_cases m
  · simp only [Symbol.duo, sq]
    exact ((cheap_recip.mul cheap_recip).prod Bill.zero).mono (by tfast)
  · exact (Bill.zero.prod cheap_recip).mono (by tfast)

variable [Projection] [NearlyInternal.ColKernelTheory]
namespace Test
variable {H : Song}

variable (h : Test d H) (f : ∀ p, FlatAt 2 (H p) p.pt)
include h f

private theorem measured (m : Fin 2) (e) (he : ‖e‖ ≤ 1) :
    Reach (d + 2) (fun p => Symbol.score (Symbol.form p.lamp m (hess (H p) p.pt)) e) := by
  obtain ⟨C, r, push, reach⟩ := (h.lap he (dial_ok m)).neg
  refine (reach (dial 0) (rate_up (dial_ok 0).rate (by decide))).congr fun p => ?_
  have read : reader (dial 0) p.i p.x = p.lamp.lead (Symbol.birth p.lamp 0) :=
    congrArg p.lamp.lead (dial_here p 0)
  exact Symbol.symbol p.ok op p.hx ((dial_ok m).stress.src p.i) (r p) m read
    (dial_here p m) e (h.reg p) (f p) (push p)

private theorem entry (i : Fin 2) (j : Fin 3) :
    Reach (d + 4) (fun p => Symbol.entry p.lamp (hess (H p) p.pt) i j) := by
  obtain ⟨m, a, b, c, eq⟩ := Symbol.invert i j
  have t := h.measured f m
  have n (z : ℤ) : ‖(z : 𝓡)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one ..
  have u := (((polarize t buy_p).times (n a)).add ((polarize t buy_q).times (n b))).add
    ((polarize t (buy_p.plus buy_q)).times (n c))
  refine (u.times (c := (128 : 𝓡)⁻¹) (by simp)).congr fun p => ?_
  exact (inv_mul_eq_iff_eq_mul₀ (by norm_num)).mpr (eq p.light (hess_symm (f p).reg)).symm

variable {u v : Panel AsymptoticVector3}

private theorem pair (i : Fin 2) (b : Buy 1 v) :
    Reach (d + 6) (fun p => (![p.lamp.p, p.lamp.q] i) ⬝ᵥ (hess (H p) p.pt *ᵥ v p.i p.x)) := by
  have t := h.entry f i
  have r := (((t 0).scale (buy_p.inner b)).add ((t 1).scale (buy_q.inner b))).add
    ((t 2).scale (buy_n.inner b))
  refine (r.up (by omega)).congr fun p => ?_
  conv_rhs => rw [← triple_expansion p.light.basis_p (v p.i p.x)]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul]
  rfl

/-- Mixed Hessian with tangent first argument, on a test whose
lower jet has been subtracted. -/
theorem mixed (a : Buy 1 u) (b : Buy 1 v) (tan : ∀ p : Probe, p.lamp.n ⬝ᵥ u p.i p.x = 0) :
    Reach (d + 8) (fun p => dd (u p.i p.x) (v p.i p.x) (H p) p.pt) := by
  have r := ((h.pair f 0 b).scale (buy_p.inner a)).add ((h.pair f 1 b).scale (buy_q.inner a))
  refine (r.up (by omega)).congr fun p => ?_
  rw [dd_eq (f p).reg]
  conv_rhs => rw [← triple_expansion p.light.basis_p (u p.i p.x)]
  rw [tan, zero_smul, add_zero, add_dotProduct, smul_dotProduct, smul_dotProduct]
  rfl

end Test
end Scatter.Console

/-! ## Bootstrapping lower jets -/

namespace Scatter.Console

variable [Params] [Console]

private theorem line_here (p : Probe) (u) : p.line u p.pt = 0 := by
  simp [Probe.line, chord]

private theorem axis (j : Fin 3) : Buy 1 (fun _ _ => asymptoticUnitVec j) :=
  (Buy.unit (norm_asymptoticUnitVec j).le).up (by decide)

private theorem unit (p : Probe) :
    (plane 0 p.i p.x) ⬝ᵥ (plane 0 p.i p.x) = 1 :=
  p.light.p_dot

variable [HarmonicTransfer.FarApart] [Projection] [NearlyInternal.ColKernelTheory]
variable {d : ℕ} {H : Song} {v : Panel AsymptoticVector3}

namespace Test

/-- First jet when value vanishes. Apply symbol recovery after
multiplication by the first tangent chord. -/
private theorem oneMore (h : Test d H) (zero : ∀ p, H p p.pt = 0) (b : Buy 1 v) :
    Reach (d + 12) (fun p => dirDerivWithin univ (v p.i p.x) (H p) p.pt) := by
  let J (p : Probe) (z) := p.line (plane 0 p.i p.x) z * H p z
  have t : Test (d + 2) J := (h.slide buy_p).up (by omega)
  have f p : FlatAt 2 (J p) p.pt :=
    (flat_chord _ _).mul (.one ((h.reg p).regAt Filter.univ_mem) (zero p))
  have tan (p : Probe) : p.lamp.n ⬝ᵥ plane 0 p.i p.x = 0 :=
    (dotProduct_comm ..).trans (Lamp.p_dot_n _)
  have a := t.mixed f buy_p b tan
  have m := (t.mixed f buy_p buy_p tan).times (c := (2 : 𝓡)⁻¹) (by simp)
  have e := (m.scale (buy_p.inner b)).up (by omega : _ ≤ d + 12)
  refine (e.sub (a.up (by omega))).congr fun p => ?_
  have D w : dd (plane 0 p.i p.x) w (J p) p.pt =
      -((plane 0 p.i p.x) ⬝ᵥ w) * dirDerivWithin univ (plane 0 p.i p.x) (H p) p.pt -
      dirDerivWithin univ w (H p) p.pt := by
    unfold J Probe.line
    rw [dd_slide (h.reg p), unit, show chord _ _ _ = 0 from line_here .., zero_mul, add_zero,
      neg_one_mul, sub_eq_add_neg]
  rw [D, D, unit]
  ring

theorem value (h : Test d H) :
    Reach (d + 14) (fun p => H p p.pt) := by
  have a := (h.slide buy_p).oneMore (fun _ => by rw [line_here, zero_mul]) buy_p
  refine (a.neg.up (by omega)).congr fun p => ?_
  unfold Probe.line
  rw [dirDerivWithin_slide (h.reg p), unit, show chord _ _ _ =
    0 from line_here .., zero_mul, add_zero,
    neg_one_mul, neg_neg]

/-- Remove the value term. -/
private def trim (H : Song) : Song :=
  fun p z => H p z - H p p.pt

private theorem trimmed (h : Test d H) : Test (d + 84) (trim H) :=
  (h.up (by omega)).sub (reached h.value)

omit [HarmonicTransfer.FarApart] [Projection] [NearlyInternal.ColKernelTheory] in
private theorem trim_dirDerivWithin (h : Test d H) (p w z) :
    dirDerivWithin univ w (trim H p) z = dirDerivWithin univ w (H p) z := by
  unfold trim
  rw [((h.reg p).regAt Filter.univ_mem).cdr.dirDerivWithin_sub
    (RegularAt.const _).cdr, dirDerivWithin_const, sub_zero]

theorem slope (h : Test d H) (j) :
    Reach (d + 96) (fun p => dirDerivWithin univ (asymptoticUnitVec j) (H p) p.pt) :=
  (h.trimmed.oneMore (fun _ => sub_self _) (axis j)).congr fun _ => h.trim_dirDerivWithin ..

/-- Remove through first order. -/
private def shave (H : Song) : Song :=
  fun p z => trim H p z + p.line (cgrad univ (H p) p.pt) z

private theorem shaved (h : Test d H) : Test (d + 168) (shave H) := by
  have a := sum fun j => (reached (h.slope j)).slide (axis j)
  refine (h.trimmed.up (by omega)).add ((a.up (by omega)).congr fun p z => ?_)
  unfold Probe.line chord
  simp only [asymptoticUnitVec_dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private theorem shave_dirDerivWithin (h : Test d H) (p w z) :
    dirDerivWithin univ w (shave H p) z = dirDerivWithin univ w
      (H p) z - dirDerivWithin univ w (H p) p.pt := by
  have a := (h.trimmed.reg p).regAt (x := z) Filter.univ_mem
  unfold shave Probe.line
  rw [a.cdr.dirDerivWithin_add ((reg_chord _ _).regAt Filter.univ_mem).cdr,
    h.trim_dirDerivWithin, dirDerivWithin_chord,
    cgrad_dotProduct, sub_eq_add_neg]

private theorem shave_flat (h : Test d H) (p) : FlatAt 2 (shave H p) p.pt := by
  refine ⟨(h.shaved.reg p).regAt Filter.univ_mem, fun ds hd => ?_⟩
  match ds with
  | [] =>
    change shave H p p.pt = 0
    rw [shave, line_here, trim, sub_self, add_zero]
  | [v] => exact (h.shave_dirDerivWithin ..).trans (sub_self _)
  | _ :: _ :: _ => simp at hd

theorem bend (h : Test d H) (a : Buy 1 v) (tan : ∀ p : Probe, p.lamp.n ⬝ᵥ v p.i p.x = 0)
    (j) :
    Reach (d + 176) (fun p => dd (v p.i p.x) (asymptoticUnitVec j) (H p) p.pt) := by
  refine (h.shaved.mixed h.shave_flat a (axis j) tan).congr fun p => ?_
  have r := ((h.reg p).regAt (x := p.pt) Filter.univ_mem).cd (asymptoticUnitVec j)
  unfold dd
  rw [funext (h.shave_dirDerivWithin p _), r.cdr.dirDerivWithin_sub
    (RegularAt.const _).cdr, dirDerivWithin_const, sub_zero]

end Test

variable [Broadcasts]

theorem pot_recipe : Reach 64 (fun p => p.pot p.pt) :=
  Test.pot.value

theorem newt_recipe (j) : Reach 146 (fun p => p.s.newt Ω j p.f p.x) :=
  (Test.pot.slope j).congr fun p => congrFun (p.grad j) p.pt

/-- Derivative at the observation point in horizontal label direction.
The actual deformation may be used here because it agrees with the
vacuum frame on horizontals. -/
theorem diff_recipe (j k : Fin 3) (hk : k ≠ 2) :
    Reach 226 (fun p => dirDerivWithin univ (asymptoticUnitVec k) (p.s.newt Ω j p.f) p.x) := by
  let u : Panel AsymptoticVector3 := fun i x => (frame i x).F *ᵥ asymptoticUnitVec k
  have b : Buy 1 u :=
    (buy_F.mulVec (Buy.unit (norm_asymptoticUnitVec k).le)).mono (by rw [pow_zero, mul_one])
  have t (p : Probe) : p.lamp.n ⬝ᵥ u p.i p.x = 0 := by
    have a : Horizontal (asymptoticUnitVec k) := by simp [Horizontal, asymptoticUnitVec, hk.symm]
    unfold u
    rw [← (p.ok.spot _ p.hx).horiz _ a]
    exact p.light.n_dot_V a
  refine (Test.pot.bend b t j).congr fun p => ?_
  have z : p.s.newt Ω j p.f = fun y => dirDerivWithin univ (asymptoticUnitVec j) p.pot (p.s.Y y) :=
    funext fun _ => congrFun (p.grad j).symm _
  have r : RegularAt p.pot (p.s.Y p.x) := RegularOn.regAt p.smooth Filter.univ_mem
  rw [z, (r.cd _).cdr.dirDerivWithin_after (p.ok.regY.regAt (op.isOpen.mem_nhds p.hx)).cdr,
    ← jacobianWithin_mulVec, p.ok.jac _ p.hx]

end Scatter.Console
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
