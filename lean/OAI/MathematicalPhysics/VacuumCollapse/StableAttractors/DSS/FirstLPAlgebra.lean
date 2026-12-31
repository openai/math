module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Regime symbol algebra

Pointwise symbol operations; two parts:
* manipulating the estimates (`S`): algebra at given order and cost, lifting
  from one variable, the basic weights, differentiated symbols;
* preserving exact reality and periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

set_option autoImplicit false

public section
noncomputable section

open Torus (br)
open PDO (Symb)

namespace Regime
open scoped Dominance

variable {r : Regime} {d : ℕ}

theorem br_facts (z : ℋ (X d × X d)) : Ev (1 ≤ br z.2) ∧ Ev (0 < br z.2) :=
  ⟨Ev.all (Torus.one_le_br _), Ev.all (Torus.br_pos _)⟩

theorem len_fact {z : ℋ (X d × X d)} (hz : Ev (z.1 ≠ 0)) : Ev (0 < len z.1) :=
  hz.mono fun h => len_pos.mpr h

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace S

variable {m n : ℝ} {s t : ℋ ℝ} {a b : ℋ (Symb d E)}

theorem mono (ha : r.S m s a) (hm : m ≤ n) (hs : r.g.Dom s t) :
    r.S n t a :=
  fun z hz => (ha z hz).mono (by dominance only [hm, hs, br_facts z])

/-- Embed the standard regime. -/
theorem of_standard (ha : (standard r.g).S m s a) :
    r.S m s a := by
  intro z hz
  apply (ha z hz).cost
  intro i
  cases i <;> dsimp [cap, standard] <;> dominance only [br_facts z, r.ρ_le, r.δ_nonneg]

theorem const {v : ℋ E} (h : r.g.Dom v s) :
    r.S 0 s (fun _ : X d × X d => v) :=
  fun z _ => Gauge.Sym.const (by dominance only [h, br_facts z])

theorem fixed (v : E) : r.S 0 1 (fun _ : X d × X d => v) := const (.const _)

theorem zero : r.S m s (0 : ℋ (Symb d E)) :=
  fun _ _ => Gauge.Sym.const .zero

theorem add (ha : r.S m s a) (hb : r.S m s b) :
    r.S m s (a+b) :=
  fun z hz => (ha z hz).add (hb z hz)

theorem sub (ha : r.S m s a) (hb : r.S m s b) :
    r.S m s (a-b) :=
  fun z hz => (ha z hz).sub (hb z hz)

theorem neg (ha : r.S m s a) : r.S m s (-a) :=
  fun z hz => (ha z hz).neg

theorem clm (ha : r.S m s a) (L : E →L[ℝ] F) :
    r.S m s (fun z => L (a z)) :=
  fun z hz => (ha z hz).clm L

theorem bilinear (ha : r.S m s a) {c : ℋ (Symb d F)} (hc : r.S n t c)
    (B : E →L[ℝ] F →L[ℝ] G) :
    r.S (m+n) (s*t) (fun z => B (a z) (c z)) :=
  fun z hz => ((ha z hz).bilinear (hc z hz) B).mono (by dominance only [br_facts z])

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {p q : ℋ (Symb d A)}

theorem smul [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]
    (hp : r.S m s p) (ha : r.S n t a) :
    r.S (m+n) (s*t) (fun z => p z • a z) :=
  fun z hz => ((hp z hz).smul (ha z hz)).mono (by dominance only [br_facts z])

theorem mul (hp : r.S m s p) (hq : r.S n t q) :
    r.S (m+n) (s*t) (p*q) := hp.smul hq

variable {ι : Type}

theorem sum (I : Finset ι) {f : ℋ (ι → Symb d E)}
    (hf : ∀ i ∈ I, r.S m s (f i)) :
    r.S m s (fun z => ∑ i ∈ I, f i z) :=
  fun z hz => Gauge.Sym.sum I (fun i h => hf i h z hz)

variable [Fintype ι] {g : ℋ (Symb d (ι → E))}

theorem pi (hg : ∀ i, r.S m s (fun z => g z i)) :
    r.S m s g :=
  fun z hz => Gauge.Sym.pi fun i => hg i z hz

theorem apply (hg : r.S m s g) (i : ι) :
    r.S m s (fun z => g z i) :=
  fun z hz => (hg z hz).apply i

theorem congr (ha : r.S m s a) (h : Ev (∀ z, z.1 ≠ 0 → a z = b z)) :
    r.S m s b := by
  intro z hz
  apply (ha z hz).congr
  evt [hz, h]
  exact (isOpen_ne_fun continuous_fst continuous_const |>.eventually_mem hz).mono
    fun y hy => (h y hy).symm

end S

/-! Basic coordinates and weights. -/

variable (r) {k : ℕ∞} {z : ℋ (X d × X d)}
  {a : ℋ (X d → E)} {s : ℋ ℝ}

/-- Lift estimates on the left variable to joint estimates at regime costs. -/
theorem lift_x
    (ha : r.g.Sym k a z.1 (fun _ => br z.2 ^ r.δ / len z.1) s) :
    r.g.Sym k (fun w => a w.1) z (r.cap z) s :=
  ha.liftLeft

/-- Likewise the right variable. -/
theorem lift_k
    (ha : r.g.Sym k a z.2 (fun _ => br z.2 ^ (-r.ρ)) s) :
    r.g.Sym k (fun w => a w.2) z (r.cap z) s :=
  ha.liftRight

theorem lift_x_slow
    (ha : r.g.Sym k a z.1 (fun _ => (len z.1)⁻¹) s) :
    r.g.Sym k (fun w => a w.1) z (r.cap z) s :=
  r.lift_x (ha.cost fun _ => by dominance only [br_facts z, r.δ_nonneg])

theorem lift_k_slow
    (ha : r.g.Sym k a z.2 (fun _ => (br z.2)⁻¹) s) :
    r.g.Sym k (fun w => a w.2) z (r.cap z) s :=
  r.lift_k (ha.cost fun _ => by dominance only [br_facts z, r.ρ_le])

theorem sym_len (hz : Ev (z.1 ≠ 0)) :
    r.g.Sym ⊤ (fun w => len w.1) z (r.cap z) (len z.1) :=
  r.lift_x_slow (r.g.sym_lenX hz)

theorem sym_br (z : ℋ (X d × X d)) :
    r.g.Sym ⊤ (fun w => br w.2) z (r.cap z) (br z.2) :=
  r.lift_k_slow (r.g.sym_br _)

theorem sym_x (hz : Ev (z.1 ≠ 0)) :
    r.g.Sym ⊤ (fun w => w.1) z (r.cap z) (len z.1) :=
  r.lift_x_slow (r.g.sym_id_len hz)

theorem sym_k (z : ℋ (X d × X d)) :
    r.g.Sym ⊤ (fun w => w.2) z (r.cap z) (br z.2) :=
  r.lift_k_slow (r.g.sym_id_br _)

theorem xi : r.S 1 1 (fun z : X d × X d => z.2) :=
  fun z _ => (r.sym_k z).mono (by dominance only [br_facts z])

theorem s_pds (w : List (Fin d)) :
    r.S w.length 1 (fun z => Torus.pdsSymbol w z.2) := by
  induction w with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, Torus.pdsSymbol_nil]
    exact S.fixed _
  | cons i w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Torus.pdsSymbol_cons]
    rw [add_comm]
    have h := ((S.fixed Complex.I).mul ((r.xi.apply i).clm Complex.ofRealCLM)).mul ih
    simp only [zero_add, one_mul] at h
    exact h

theorem radial (i : Fin d) :
    r.S 0 1 (fun z : X d × X d => z.1 i / len z.1) := by
  intro z hz
  refine (((r.sym_x hz).apply i).div (r.sym_len hz) ?_ ?_).mono ?_
  all_goals dominance only [len_fact hz, br_facts z]

theorem br_rpow (t : ℝ) :
    r.S t 1 (fun z : X d × X d => br z.2 ^ t) := by
  intro z _
  exact ((r.sym_br z).drift.rpow .refl (br_facts z).2 t).mono (by dominance only)

variable {r} {m : ℝ} {p : ℋ (Symb d E)}

theorem S.pdx (hp : r.S m s p) (i : Fin d) :
    r.S (m+r.δ) s (fun z => len z.1 • pd (.inl i) p z) := by
  intro z hz
  apply ((r.sym_len hz).smul ((hp z hz).pd _ le_top)).mono
  dsimp [cap]
  dominance only [len_fact hz, br_facts z]

theorem S.pdk (hp : r.S m s p) (i : Fin d) :
    r.S (m-r.ρ) s (pd (.inr i) p) := by
  intro z hz
  apply ((hp z hz).pd _ le_top).mono
  dsimp [cap]
  dominance only [br_facts z]

end Regime

variable {d k : ℕ} {a b : Symb d}

theorem realSym.add (ha : realSym a) (hb : realSym b) : realSym (a+b) := by
  intro x hx ξ
  rw [Pi.add_apply, Pi.add_apply, ha x hx, hb x hx, map_add]

theorem realSym.sub (ha : realSym a) (hb : realSym b) : realSym (a-b) := by
  intro x hx ξ
  rw [Pi.sub_apply, Pi.sub_apply, ha x hx, hb x hx, map_sub]

theorem realSym.mul (ha : realSym a) (hb : realSym b) : realSym (a*b) := by
  intro x hx ξ
  rw [Pi.mul_apply, Pi.mul_apply, ha x hx, hb x hx, map_mul]

theorem realSym.smul (ha : realSym a) (c : ℝ) : realSym (c • a) := by
  intro x hx ξ
  rw [Pi.smul_apply, Pi.smul_apply, ha x hx, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

theorem echoSym.add (ha : echoSym k a) (hb : echoSym k b) : echoSym k (a+b) :=
  fun ξ x => congrArg₂ (· + ·) (ha ξ x) (hb ξ x)

theorem echoSym.sub (ha : echoSym k a) (hb : echoSym k b) : echoSym k (a-b) :=
  fun ξ x => congrArg₂ (· - ·) (ha ξ x) (hb ξ x)

theorem echoSym.mul (ha : echoSym k a) (hb : echoSym k b) : echoSym k (a*b) :=
  fun ξ x => congrArg₂ (· * ·) (ha ξ x) (hb ξ x)

theorem echoSym.smul (ha : echoSym k a) (c : ℝ) : echoSym k (c • a) :=
  fun ξ x => congrArg (c • ·) (ha ξ x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
