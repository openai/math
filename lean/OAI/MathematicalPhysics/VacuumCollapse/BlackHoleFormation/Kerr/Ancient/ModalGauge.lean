module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Mode gauge invariance

We can modify a solution by subtracting a gauge term.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient

open scoped SmoothBranching.VRing

set_option autoImplicit false

/-!
A `vring_mod` shorthand for calculations on the ancient strip.
-/

section

public theorem eig_zero : eig 0 = 0 := by simp [eig]
public theorem eig_one : eig 1 = 1 := by norm_num [eig]

public syntax StripHint.function := "?" term
public syntax StripHint.scalar := "!" term

/-- A function equality, a function marked with `?`, or a scalar hint marked with `!`. -/
public syntax strip_hint :=
  atomic(StripHint.function) <|> atomic(StripHint.scalar) <|> term

/-- Like `vring_mod`, but the goal and hints are equalities of functions
`Base → ℝ`. Also accepts hints
* `?f` a function expression (to order variables),
* `!u` a scalar or scalar equality.

For modal curls and gauge identities:
* Write `ℓ` as `0`, `1`, or `j + 2` for definitional reduction of angular
  raising coefficients.
* Use `attribute [local irreducible] D N eig`; give hints like `!eig_zero`.
-/
scoped syntax "strip_ring" (" [" strip_hint,* "]")? : tactic

macro_rules
| `(tactic| strip_ring $[[$hs,*]]?) => do
  let ts ← hs.map (·.getElems) |>.getD #[] |>.mapM fun
    | `(strip_hint| ? $f) => `(($f:term) y)
    | `(strip_hint| ! $u) => pure u
    | `(strip_hint| $e:term) => `(congrFun $e y)
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (funext y; vring_mod [$ts,*]))

end

noncomputable section

open Dir Bi Slot

/-!
Single-mode support and parity lemmas.
-/

public section
variable {E : Type} [AddCommGroup E]

theorem A.mirror_sub (a b : A E) :
    (a - b).mirror = a.mirror - b.mirror := by
  funext i k
  simp only [A.mirror, Z.mirror, Pi.sub_apply]
  cases k with
  | vec _ => rfl
  | rot l =>
    cases l <;> simp [Slot.sign, Bi.sign, sub_eq_add_neg, add_comm]

theorem A.Moded.sub {ℓ} {a b : A E} (ha : A.Moded ℓ a) (hb : A.Moded ℓ b) :
    A.Moded ℓ (a - b) := by
  intro i k h
  simp only [Pi.sub_apply, ha i k h, hb i k h, sub_self]

theorem Z.Moded.add {ℓ} {a b : Z E} (ha : Z.Moded ℓ a) (hb : Z.Moded ℓ b) :
    Z.Moded ℓ (a + b) := by
  intro k h
  simp only [Pi.add_apply, ha k h, hb k h, add_zero]

namespace Modal
variable [Strip] {K : Type} [RCLike K]
variable (ℓ : ℕ)

theorem gauge_mirror (z : Z (Base → K)) :
    (scalarOps ℓ).gauge z.mirror = ((scalarOps ℓ).gauge z).mirror := by
  refine Ops.gauge_mirror _ (fun i s => ?_) _
  cases i <;> simp [scalarOps, Dir.mirror]

theorem gauge_even {z : Z (Base → K)} (h : z.mirror = z) :
    ((scalarOps ℓ).gauge z).mirror = (scalarOps ℓ).gauge z := by
  rw [← gauge_mirror, h]

theorem gauge_odd {z : Z (Base → K)} (h : z.mirror = -z) :
    ((scalarOps ℓ).gauge z).mirror = -(scalarOps ℓ).gauge z := by
  rw [← gauge_mirror, h, ← zero_sub z, Ops.gauge_sub, Ops.gauge_zero, zero_sub]

private def supp (ℓ : ℕ) (s : ℤ) : Submodule ℝ (Base → K) where
  carrier := {u | ℓ < s.natAbs → u = 0}
  add_mem' hu hv h := by rw [hu h, hv h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c u hu h := by rw [hu h, smul_zero]

private theorem supp_x {s : ℤ} {u : Base → K} (hu : u ∈ supp ℓ s) :
    (scalarOps (K := K) ℓ).x u ∈ supp ℓ s := by
  intro h
  rw [hu h, map_zero]

private theorem supp_diff {s : ℤ} {u : Base → K} (hu : u ∈ supp ℓ s) (i : Dir) :
    (scalarOps (K := K) ℓ).diff i s u ∈ supp ℓ (i.spin + s) := by
  intro h
  by_cases h' : ℓ < s.natAbs
  · rw [hu h', map_zero]
  have hz : raiseCoeff ℓ ℓ = 0 := by simp [raiseCoeff]
  cases i <;> simp only [Dir.spin] at h
  · omega
  · omega
  · have : s = ℓ := by omega
    simp [scalarOps, this, hz]
  · have : -s = ℓ := by omega
    simp [scalarOps, this, hz]

theorem gauge_mode {z : Z (Base → K)} (h : Z.Moded ℓ z) :
    A.Moded ℓ ((scalarOps ℓ).gauge z) :=
  Ops.gauge_mem (scalarOps (K := K) ℓ) (supp ℓ) z h (fun k => supp_x _ (h k))
    (fun i k => supp_diff _ (h k) i)

theorem curl_mode {a : A (Base → K)} (h : A.Moded ℓ a) :
    W.Moded ℓ ((scalarOps ℓ).curl a) :=
  Ops.curl_mem (scalarOps (K := K) ℓ) (supp ℓ) a h (fun i k => supp_x _ (h i k))
    (fun i j k => supp_diff _ (h j k) i)

/-! Interface for the reduced angular gauge. -/

/-- After an algebraic angular gauge, we can have lower regularity
on the D and N components. -/
structure RegSolution (a : A Scalar) : Prop where
  mode : A.Moded ℓ a
  reg : ∀ i k, Regular 2 (a i k)
  preg : ∀ k, Regular 3 (a p k)
  qreg : ∀ k, Regular 3 (a q k)
  eqn : IsWeyl ((scalarOps ℓ).curl a)

end Modal

end

/-!
# Modal gauge invariance

Applying curl after gauge gives the curvature of a bundle connection.
We derive this directly for scalar-projected fields; all derivatives drop
out, leaving a Weyl field with vanishing extreme component.

In the calculation, write δ for `Ops.diff`, with spin shifts understood,
C for `Ops.conn`, and aᵢ = δᵢ z + Cᵢ z for the gauge. Then

  δᵢ aⱼ − Cⱼ aᵢ = δᵢ δⱼ z + (δᵢ Cⱼ) z − Cⱼ Cᵢ z.

Antisymmetrizing and adding the frame bracket gives the curvature formula.
We evaluate the last two terms together as a derivative of Cⱼ z, taking
the derivative of z formally equal to −Cᵢ z. The modal angular derivatives
have a vertical commutator (spin weight term).
-/

namespace Modal
variable [Strip] (ℓ : ℕ)

private abbrev op : Ops Scalar := scalarOps ℓ

private def delta (z : Z Scalar) : A Scalar :=
  fun i k => (op ℓ).diff i k.spin (z k)

private def delta2 (z : Z Scalar) (i j : Dir) (k : Slot) : Scalar :=
  (op ℓ).diff i (j.spin + k.spin) (delta ℓ z j k)

private def C (z : Z Scalar) : A Scalar := fun i => (op ℓ).conn i z

private def minusSpin (s : ℤ) : ℝ :=
  if s = 1 then -1 else if s = -1 then 1 else 0

private def vertical (z : Z Scalar) : W Scalar
  | pq => fun k => minusSpin k.spin • z k
  | _ => fun _ => 0

private def δx : Dir → Scalar
  | d => -(F*x)
  | n => -x
  | p | q => 0

/-- Evaluate C on first-order jets. -/
private def jet (i : Dir) : Ops (Scalar × Scalar) where
  diff := fun _ _ => 0
  x :=
    let fst := LinearMap.fst ℝ Scalar Scalar
    let snd := LinearMap.snd ℝ Scalar Scalar
    (x • fst).prod (δx i • fst + x • snd)

private def square (z : Z Scalar) (i j : Dir) (k : Slot) : Scalar :=
  ((jet i).conn j (fun s => (z s, -C ℓ z i s)) k).2

/-- Algebraic curvature. -/
private def alg (z : Z Scalar) : W Scalar :=
  fun b k => vertical z b k +
    (square ℓ z b.left b.right k - square ℓ z b.right b.left k) +
    (op ℓ).bracket (C ℓ z) b k

private theorem alg_weyl (z : Z Scalar) : IsWeyl (alg ℓ z) ∧ alg ℓ z dp dp = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro b i
    cases b <;> cases i <;> funext <;> vring
  · intro b c
    cases b <;> cases c <;> funext <;> vring
  all_goals funext; vring

omit [Strip] in
private lemma vertical_coeff (k : Slot) :
    raiseCoeff ℓ (-1+k.spin) * raiseCoeff ℓ (-k.spin)
      - raiseCoeff ℓ (-(1+k.spin)) * raiseCoeff ℓ k.spin = minusSpin k.spin := by
  have : k.spin = 0 ∨ k.spin = 1 ∨ k.spin = -1 := by
    cases k with | vec i | rot i => cases i <;> decide
  rcases this with h | h | h <;> rw [h]
  · exact sub_self _
  all_goals
    match ℓ with
    | 0 | 1 => norm_num [raiseCoeff, minusSpin, eig]
    | _ + 2 => change _ = _; vring

private lemma delta_comm (z : Z Scalar) (hz : ∀ k, Regular 2 (z k)) (b : Bi) (k : Slot) :
    delta2 ℓ z b.left b.right k - delta2 ℓ z b.right b.left k
      + (op ℓ).bracket (delta ℓ z) b k = vertical z b k := by
  cases b
  case dn =>
    change D (N (z k)) - N (D (z k)) + _ = _
    rw [N_D (hz k)]
    funext; vring
  case pq =>
    change raiseCoeff ℓ (-1+k.spin) • (raiseCoeff ℓ (-k.spin) • z k)
      - raiseCoeff ℓ (-(1+k.spin)) • (raiseCoeff ℓ k.spin • z k) + 0
      = minusSpin k.spin • z k
    rw [add_zero, smul_smul, smul_smul, ← sub_smul, vertical_coeff]
  all_goals
    simp only [delta2, delta, op, scalarOps, Bi.left, Bi.right, Dir.spin, zero_add,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, Ops.bracket, add_zero,
      vertical, sub_self]

private lemma diff_x (i : Dir) (s : ℤ) (f : Scalar) (hf : Regular 1 f) :
    (op ℓ).diff i s (x * f) = δx i * f + x * (op ℓ).diff i s f := by
  cases i
  · exact (D_mul x_regular hf).trans (by rw [D_x]; rfl)
  · exact (N_mul x_regular hf).trans (by rw [N_x]; rfl)
  · funext; vring
  · funext; vring

private lemma diff_conn (z : Z Scalar) (hz : ∀ k, Regular 2 (z k)) (i j : Dir) (k : Slot) :
    (op ℓ).diff i (j.spin + k.spin) ((op ℓ).conn j z k) =
      ((jet i).conn j (fun s => (z s, delta ℓ z i s)) k).2 := by
  let L := LinearMap.id.prod ((op ℓ).diff i (j.spin + k.spin))
  refine congrArg Prod.snd ((op ℓ).conn_map (jet i) L j z
    (fun s => (z s, delta ℓ z i s)) k ?_ ?_)
  · intro s hs
    dsimp only [L]
    rw [← hs]
    rfl
  · intro s hs
    dsimp only [L]
    rw [← hs]
    exact Prod.ext rfl (diff_x _ _ _ _ ((hz s).of_le (by decide)))

private lemma jet_vertical (i j : Dir) (z : Z Scalar) (k : Slot) :
    (op ℓ).conn j z k = ((jet i).conn j (fun s => (0, z s)) k).2 := by
  let L := LinearMap.inr ℝ Scalar Scalar
  refine congrArg Prod.snd ((op ℓ).conn_map (jet i) L j z
    (fun s => (0, z s)) k (fun _ _ => rfl) ?_)
  intro s _
  change (0, x * z s) = (x * 0, δx i * 0 + x * z s)
  simp

private lemma unmix (z : Z Scalar) (hz : ∀ k, Regular 2 (z k)) (i j : Dir) (k : Slot) :
    (op ℓ).diff i (j.spin + k.spin) ((op ℓ).gauge z j k)
      - (op ℓ).conn j ((op ℓ).gauge z i) k =
    delta2 ℓ z i j k + square ℓ z i j k := by
  have e : (fun s => (z s, -C ℓ z i s)) =
      (fun s => (z s, delta ℓ z i s)) - (fun s => (0, (op ℓ).gauge z i s)) := by
    funext s
    refine Prod.ext (sub_zero _).symm ?_
    change -C ℓ z i s = delta ℓ z i s - (delta ℓ z i s + C ℓ z i s)
    abel
  rw [square, e, Ops.conn_sub, Prod.snd_sub, ← jet_vertical ℓ i,
    Ops.gauge, map_add, diff_conn ℓ z hz, ← add_sub_assoc]
  rfl

private lemma curl_eq_alg (z : Z Scalar) (hz : ∀ k, Regular 2 (z k)) :
    (op ℓ).curl ((op ℓ).gauge z) = alg ℓ z := by
  funext b k
  have br : (op ℓ).bracket ((op ℓ).gauge z) b k =
      (op ℓ).bracket (delta ℓ z) b k + (op ℓ).bracket (C ℓ z) b k := by
    cases b <;> funext <;> vring
  have eq (i j : Dir) := sub_eq_iff_eq_add.mp (unmix ℓ z hz i j k)
  unfold Ops.curl Ops.mixed alg
  rw [br, eq, eq b.right b.left, ← delta_comm ℓ z hz]
  abel

/-- Gauge invariance. Does not require harmonic support of z. -/
public theorem curl_gauge_full (z : Z Scalar) (hz : ∀ k, Regular 2 (z k)) :
    IsWeyl ((scalarOps ℓ).curl ((scalarOps ℓ).gauge z)) ∧
    (scalarOps ℓ).curl ((scalarOps ℓ).gauge z) dp dp = 0 := by
  rw [curl_eq_alg ℓ z hz]
  exact alg_weyl ℓ z

end Modal

/-!
Subtracting an algebraic angular gauge.
-/

public section
namespace Modal
variable [Strip]

private theorem angular_mem (P : Submodule ℝ Scalar) (hx : ∀ u ∈ P, x * u ∈ P)
    (ℓ : ℕ) (z : Z Scalar) (hz : ∀ k, z k ∈ P)
    (i : Dir) (hi : i = p ∨ i = q) (k : Slot) :
    (scalarOps ℓ).gauge z i k ∈ P := by
  refine P.add_mem ?_ (Ops.conn_mem _ P i z k (fun k' _ => hz k')
    (fun k' _ => hx _ (hz k')))
  rcases hi with rfl|rfl
  · exact P.smul_mem _ (hz k)
  · exact P.smul_mem _ (hz k)

variable {ℓ : ℕ} {a : A Scalar} {z : Z Scalar}

theorem Solution.sub_gauge (ha : Solution ℓ a)
    (hz : Z.Moded ℓ z) (hz' : ∀ k, Regular 3 (z k)) :
    RegSolution ℓ (a - (scalarOps ℓ).gauge z) := by
  have hang (i : Dir) (hi : i = p ∨ i = q) (k : Slot) :
      Regular 3 ((scalarOps ℓ).gauge z i k) :=
    angular_mem (regularSubmodule ℝ 3) (fun _ h => x_regular.mul h) ℓ z hz' i hi k
  have hz2 (k : Slot) : Regular 2 (z k) := (hz' k).of_le (by decide)
  refine ⟨ha.mode.sub (gauge_mode ℓ hz), ?_,
    fun k => (ha.reg p k).sub (hang _ (.inl rfl) k),
    fun k => (ha.reg q k).sub (hang _ (.inr rfl) k), ?_⟩
  · intro i k
    refine Regular.sub ((ha.reg i k).of_le (by decide)) ?_
    refine Ops.gauge_mem (scalarOps ℓ) (fun _ => regularSubmodule ℝ 2) z hz2
      (fun k => x_regular.mul (hz2 k)) ?_ i k
    intro j s
    change Regular 2 _
    cases j
    · exact (hz' s).D
    · exact (hz' s).N
    · exact (hz2 s).const_smul _
    · exact (hz2 s).const_smul _
  · rw [Ops.curl_sub]
    exact ha.eqn.sub (curl_gauge_full ℓ z hz2).1

theorem Estimates.sub_gauge (ha : Estimates ℓ a)
    (hz' : ∀ k, Regular 3 (z k)) (hb : ∀ k, Bdd (z k)) :
    Estimates ℓ (a - (scalarOps ℓ).gauge z) := by
  have hang (i : Dir) (hi : i = p ∨ i = q) (k : Slot) :
      Bdd ((scalarOps ℓ).gauge z i k) :=
    angular_mem (bddSpace ℝ) (fun _ h => bdd_x.mul h) ℓ z hb i hi k
  refine ⟨fun k => (ha.pb k).sub (hang _ (.inl rfl) k),
    fun k => (ha.qb k).sub (hang _ (.inr rfl) k), ?_⟩
  have hz2 (k : Slot) : Regular 2 (z k) := (hz' k).of_le (by decide)
  rw [Ops.curl_sub, Pi.sub_apply, Pi.sub_apply, (curl_gauge_full ℓ z hz2).2, sub_zero]
  exact ha.far

theorem primitive_of_sub_zero
    (hz : Z.Moded ℓ z) (hz' : ∀ k, Regular 3 (z k))
    (h : a - (scalarOps ℓ).gauge z = 0) :
    Primitive ℓ a z :=
  ⟨hz, fun k => (hz' k).of_le (by decide), (sub_eq_zero.mp h).symm⟩

end Modal
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient
