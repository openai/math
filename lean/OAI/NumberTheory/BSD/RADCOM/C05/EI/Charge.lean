module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cache

/-!
# Algebra of the Euler form under charges

This file treats the update to the Euler form specified by
`Deg.chargeEuler` or `Deg.chargesEuler`, in particular:

* prepending a flag (`chargesEuler_prepend`);
* charging twice with the same flag (`chargeEuler_add`);
* flattening a mixed probe payment after arbitrary matrix charge into
  such a payment with one extra scalar charge (`charge_adjust`);
* the invariant `SafeCharge` used to handle signed coefficients on
  central flags by reducing to two positive charges.

The result that these updates conserve EI is treated separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy
open scoped Energy.Euler.Cache

variable {B : Blocks} {v : Dims B} {ι : Type*}

theorem Energy.prepend_eta {τ : Type*} (F : Option ι → τ) :
    prepend (F none) (F ∘ some) = F := by
  ext (_|_) <;> rfl

namespace Energy.Side

/-- Flatten a side through one matrix charge. -/
def flatten (M : Form v) : Side v ι →ₗ[ℝ] Side v (Option ι) where
  toFun a := a.cons (a.1.dot M)
  map_add' _ _ := by simp [cons_add]
  map_smul' _ _ := by simp [cons_smul]

@[simp] theorem flatten_fst (M : Form v) (a : Side v ι) :
    (flatten M a).1 = a.1 := rfl
@[simp] theorem flatten_snd (M : Form v) (a : Side v ι) :
    (flatten M a).2 = prepend (a.1.dot M) a.2 := rfl

theorem flatten_nonneg {M : Form v} (hM : 0 ≤ M) {a : Side v ι} (ha : 0 ≤ a) :
    0 ≤ flatten M a :=
  cons_nonneg (Form.dot_nonneg ha.1 hM) ha

end Energy.Side

theorem Energy.Compatible.flatten {M : Form v} {a b z : Side v ι} {k : ℝ}
    (h : Compatible a b z k) (hM : 0 ≤ M) :
    Compatible (Side.flatten M a) (Side.flatten M b) (Side.flatten M z) k := by
  cases h with
  | pure ha hb =>
    rw [map_zero]
    exact .pure (Side.flatten_nonneg hM ha) (Side.flatten_nonneg hM hb)
  | mixed p q hc =>
    have h' := hc.cons (Form.dot_nonneg p.sq_nonneg hM) (Form.dot_nonneg q.sq_nonneg hM)
      (p.cs q hM)
    exact .mixed p q h'

namespace Deg

variable {L : Type*} [RankLat L] [Fintype ι]
variable (d : Deg L (Form v)) (e : Euler v)

theorem chargeEuler_symm (he : e.IsSymm) (x : F L) (M : Form v) :
    (d.chargeEuler e x M).IsSymm :=
  (he.add (.smul _ (M.Q_symm _))).add (.smul _ (M.Q_symm _))

theorem chargesEuler_symm (he : e.IsSymm) (f : ι → F L) (m : ι → Form v) :
    (d.chargesEuler e f m).IsSymm :=
  by
    refine Euler.IsSymm.add (.add he ?_) ?_
    · exact .sum fun _ _ => .smul _ (Form.Q_symm _ _)
    · exact .sum fun _ _ => .sum fun _ _ => .smul _ (Form.Q_symm _ _)

theorem charge_side (x : F L) (M : Form v) (f : ι → F L) (a : Side v ι) :
    (d.charge x M).side f a = d.side (prepend x f) (Side.flatten M a) := by
  refine Deg.ext (fun _ => Iff.rfl) fun _ => ?_
  simp [deg_side, deg_charge, Fintype.sum_option, add_assoc]

/-- The pure (ordinary-cross-term) payment on flattened sides,
comparing without updating Euler yet. -/
theorem cross_flatten {x : F L} (hx : d.Adm x) {f : ι → F L} (hf : ∀ i, d.Adm (f i))
    (M : Form v) (a b : Side v ι) :
    d.cross e (prepend x f) (Side.flatten M a) (Side.flatten M b) =
      (d.charge x M).cross e f a b +
        a.1.dot M * b.1.dot (d.fd x) + b.1.dot M * a.1.dot (d.fd x) +
        a.1.dot M * b.1.dot M * size x ^ 2 := by
  have aux (r : ι → ℝ) (X : Form v) :
      ∑ i, r i * X.dot ((d.charge x M).fd (f i)) =
        (∑ i, r i * X.dot (d.fd (f i))) + X.dot M * ∑ i, pair (f i) x * r i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).fd_charge, map_add, map_smul, smul_eq_mul, pair_comm x]
    ring
  change d.cross e _ (a.cons _) (b.cons _) = _
  rw [cross_cons (hx := hx), cross_apply, cross_apply, hx.fd_side, hx.fd_side, aux, aux]
  ring

theorem charge_adjust {x : F L} (hx : d.Adm x) {f : ι → F L} (hf : ∀ i, d.Adm (f i))
    (M : Form v) (p q : Probe v) (a b z : ι → ℝ) :
    (d.charge x M).adjust (d.chargeEuler e x M) f
        (p.sq, a) (q.sq, b) (p.xy q, z) (p.k q) =
      d.adjust e (prepend x f) (Side.flatten M (p.sq, a))
        (Side.flatten M (q.sq, b)) (Side.flatten M (p.xy q, z)) (p.k q) := by
  rw [adjust, adjust, cross_flatten d e hx hf, cross_flatten d 0 hx hf,
    cross_euler, cross_euler (e := e)]
  simp only [chargeEuler, add_apply, smul_apply,
    Form.Q_probe, smul_eq_mul]
  ring

section AlongList

@[simp] theorem chargesEuler_empty [IsEmpty ι] (f : ι → F L) (m : ι → Form v) :
    d.chargesEuler e f m = e := by simp [chargesEuler]

theorem chargesEuler_reindex {τ : Type*} [Fintype τ]
    (f : ι → F L) (m : ι → Form v) (r : τ ≃ ι) :
    d.chargesEuler e (f ∘ r) (m ∘ r) = d.chargesEuler e f m := by
  simp only [chargesEuler, ← r.sum_comp, Function.comp_apply]

theorem charges_prepend {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (d : Deg L V) (f : ι → F L) (m : ι → V) (x : F L) (M : V) :
    d.charges (prepend x f) (prepend M m) = (d.charges f m).charge x M := by
  refine Deg.ext (fun _ => Iff.rfl) fun _ => ?_
  simp only [deg_charges, deg_charge, Fintype.sum_option, prepend_none, prepend_some]
  ac_rfl

theorem chargesEuler_prepend (f : ι → F L) (m : ι → Form v)
    {x : F L} (hx : d.Adm x) (M : Form v) :
    d.chargesEuler e (prepend x f) (prepend M m) =
      (d.charges f m).chargeEuler (d.chargesEuler e f m) x M := by
  simp only [chargesEuler, chargeEuler, Fintype.sum_option, prepend_none, prepend_some,
    Finset.sum_add_distrib, pair_self, hx.fd_charges, map_add, map_sum, map_smul]
  simp only [pair_comm x, Form.Q_comm M, smul_add, two_smul]
  abel

theorem chargesEuler_orthogonal {f : ι → F L} (m : ι → Form v)
    (h : Pairwise fun i j => pair (f i) (f j) = 0) :
    d.chargesEuler e f m = e + ∑ i, d.chargeEuler 0 (f i) (m i) := by
  rw [chargesEuler, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chargeEuler, zero_add, Fintype.sum_eq_single i, pair_self]
  intro j hj
  rw [h (Ne.symm hj), zero_smul]

theorem chargeEuler_of_mass {x : F L} {s : ℝ} (hs : size x ^ 2 = s)
    {A : Form v} (h : d.fd x = s • A) (M : Form v) :
    d.chargeEuler e x M =
      e + s • ((A + M).Q (A + M) - A.Q A) := by
  rw [chargeEuler, hs, h]
  simp only [map_smul, map_add, add_apply, smul_sub, smul_add, two_smul]
  rw [M.Q_comm A]
  abel

end AlongList

section ChargeAdd

theorem charge_add {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (d : Deg L V) (x : F L) (M N : V) :
    d.charge x (M+N) = (d.charge x M).charge x N :=
  Deg.ext (fun _ => Iff.rfl) fun _ => by simp [deg_charge, smul_add, add_assoc]

theorem chargeEuler_add {x : F L} (hx : d.Adm x) (M N : Form v) :
    d.chargeEuler e x (M+N) = (d.charge x M).chargeEuler (d.chargeEuler e x M) x N := by
  simp only [chargeEuler, hx.fd_charge, pair_self, map_add, add_apply, map_smul,
    smul_add, two_smul]
  rw [M.Q_comm N]
  abel

end ChargeAdd

/-- A legitimate charge, including the signed case when we can use an
opposite flag. -/
structure SafeCharge (x : F L) (M : Form v) : Prop where
  adm : d.Adm x
  legal : 0 ≤ M ∨ ∃ y : F L,
    d.Adm y ∧ d.fd y = -d.fd x ∧ (∀ z : F L, pair y z = -pair x z)

variable {d} {x : F L} {M : Form v}

theorem SafeCharge.nonneg (hx : d.Adm x) (hM : 0 ≤ M) : d.SafeCharge x M :=
  ⟨hx, .inl hM⟩

theorem SafeCharge.charges (h : d.SafeCharge x M) (f : ι → F L) (m : ι → Form v) :
    (d.charges f m).SafeCharge x M := by
  refine ⟨h.adm.charges f m, ?_⟩
  rcases h.legal with hm | ⟨y, hy, hy', hy''⟩
  · exact .inl hm
  right
  refine ⟨y, hy.charges f m, ?_, hy''⟩
  rw [hy.fd_charges, h.adm.fd_charges, hy', neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [pair_comm _ y, hy'', neg_smul, pair_comm x]

/-- Closure under nonnegative charges implies closure under safe ones. -/
theorem SafeCharge.extend (P : Deg L (Form v) → Euler v → Prop)
    (step : ∀ ⦃d e⦄, P d e → ∀ ⦃x M⦄, d.Adm x → 0 ≤ M →
      P (d.charge x M) (d.chargeEuler e x M))
    (hd : P d e) (h : d.SafeCharge x M) :
    P (d.charge x M) (d.chargeEuler e x M) := by
  rcases h.legal with hm | ⟨y, hy, hfd, hp⟩
  · exact step hd h.adm hm
  let N := ‖M‖ • (1 : Form v)
  let A := N-M
  have hN : 0 ≤ N := smul_nonneg (norm_nonneg _) zero_le_one
  have hA : 0 ≤ A := sub_nonneg.mpr M.le_norm_one
  -- M = -A + N; first charge by -A on x via A on y
  have hd' : d.charge x (-A) = d.charge y A :=
    Deg.ext (fun _ => Iff.rfl) fun _ => by simp [deg_charge, hp]
  have he' : d.chargeEuler e x (-A) = d.chargeEuler e y A := by
    have hs : size y ^ 2 = size x ^ 2 := by
      rw [← pair_self, ← pair_self, hp, pair_comm x y, hp, neg_neg]
    simp [chargeEuler, hfd, hs]
  have hd₁ : P (d.charge x (-A)) (d.chargeEuler e x (-A)) := by
    rw [hd', he']
    exact step hd hy hA
  rw [show M = -A + N by dsimp [A]; abel, charge_add, chargeEuler_add d e h.adm]
  exact step hd₁ (h.adm.charge _ _) hN

theorem SafeCharge.extend_list (P : Deg L (Form v) → Euler v → Prop)
    (step : ∀ ⦃d e⦄, P d e → ∀ ⦃x M⦄, d.Adm x → 0 ≤ M →
      P (d.charge x M) (d.chargeEuler e x M))
    (hd : P d e) (f : ι → F L) (m : ι → Form v) (h : ∀ i, d.SafeCharge (f i) (m i)) :
    P (d.charges f m) (d.chargesEuler e f m) := by
  revert ι
  apply Fintype.induction_empty_option
  · intro α β _ r ih f m h
    let : Fintype α := Fintype.ofEquiv _ r.symm
    rw [← chargesEuler_reindex d e f m r, ← charges_reindex d f m r]
    exact ih (f ∘ r) (m ∘ r) (fun i => h (r i))
  · intro f m h
    rwa [charges_empty, chargesEuler_empty]
  · intro α _ ih f m h
    rw [← prepend_eta f, ← prepend_eta m, charges_prepend,
      chargesEuler_prepend d e _ _ (h none).adm]
    exact (h none |>.charges _ _).extend _ P step
      (ih (f ∘ some) (m ∘ some) (fun i => h (some i)))

end Deg
end OAI.NumberTheory.BSD.RADCOM
