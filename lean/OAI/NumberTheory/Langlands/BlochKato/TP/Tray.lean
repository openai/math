module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Steam
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sum

/-!
# Finite batches in ice

`Scale.tray` is convenient notation for the cloud family of batches.
Fee bounds combine across a batch at the cost of a factor the
batch cardinality.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ACloud

variable {E : Point} {I : Type} [Finite I]
  {X Y : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
  (A : ∀ i, ACloud E (X i)) (B : ∀ i, ACloud E (Y i)) {K c : ℝ}

def piTame (f : ∀ i, (A i).tame →ₗ[E.R] (B i).tame) :
    (pi A).tame →ₗ[E.R] (pi B).tame :=
  (piFinite B).symm.toLinearMap ∘ₗ LinearMap.piMap f ∘ₗ (piFinite A).toLinearMap

theorem piTame_eval (f : ∀ i, (A i).tame →ₗ[E.R] (B i).tame) (i x) :
    eval B i (piTame A B f x) = f i (eval A i x) :=
  rfl

private theorem pi_fee_le {x : ∀ i, X i} {r}
    (h : ∀ i, (A i).fee (x i) r ≤ ENNReal.ofReal c) :
    (pi A).fee x r ≤ ENNReal.ofReal (Nat.card I * c) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  calc
    _ ≤ ∑' i, (A i).fee (x i) r := pi_fee A x r
    _ ≤ ∑' _i : I, ENNReal.ofReal c := ENNReal.tsum_le_tsum h
    _ = _ := by cases nonempty_fintype I; simp [tsum_fintype, Nat.card_eq_fintype_card]

theorem bound_pi {f : ∀ i, X i →ₗ[E.R] Y i} (h : ∀ i, (A i).Bound (B i) (f i) K c) :
    (pi A).Bound (pi B) (LinearMap.piMap f) K (Nat.card I * c) :=
  (bound_iff ..).mpr fun r hr _ hx => pi_fee_le B fun i =>
    (bound_iff ..).mp (h i) r hr _ (hx i)

theorem tBound_pi {f : ∀ i, (A i).tame →ₗ[E.R] (B i).tame} (h : ∀ i, (A i).TBound (B i) (f i) K c) :
    (pi A).TBound (pi B) (piTame A B f) K (Nat.card I * c) :=
  fun r hr x hx => pi_fee_le B fun i => h i r hr (eval A i x) (hx i)

end OAI.NumberTheory.Langlands.BlochKato.TP.ACloud

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

variable {E : Point} (T : Zoom E) (I : ℕ → Type) [∀ n, Finite (I n)]
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  (A : ∀ n, ACloud E (X n))

/-- Batch of identical clouds. -/
abbrev tray (n : ℕ) : ACloud E (I n → X n) :=
  ACloud.pi (fun _ => A n)

theorem mem_tray_ball {n x r} :
    x ∈ (tray I A n).ball r ↔ ∀ i, x i ∈ (A n).ball r :=
  Iff.rfl

theorem mem_tray_tame {n x} :
    x ∈ (tray I A n).tame ↔ ∀ i, x i ∈ (A n).tame :=
  ⟨ACloud.pi_eval _, fun h =>
    ((ACloud.piFinite (fun _ : I n => A n)).symm (fun i => ⟨x i, h i⟩)).property⟩

namespace Zoom

variable {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
  (B : ∀ n, ACloud E (Y n)) {K : ℕ → ℝ} (c : ℕ → ℝ)
  {r : HR} {x : T.Obj (fun n => I n → X n)}

theorem lin_tray_ice (f : ∀ n, I n → X n →ₗ[E.R] Y n)
    (hk : QP' K)
    (h : ∀ᶠ n in uf.f, Nat.card (I n) * c n ≤ 1 ∧
      ∀ i, (A n).Bound (B n) (f n i) (K n) (c n))
    (hx : x ∈ T.ice (tray I A) r) :
    T.lin (fun n => LinearMap.piMap (f n)) x ∈ T.ice (tray I B) r :=
  T.lin_ice_qp _ _ _ hk
    (h.mono fun _ hn => (ACloud.bound_pi _ _ hn.2).cost hn.1) hx

theorem brew_tray_ice (f : ∀ n, I n → (A n).tame →ₗ[E.R] (B n).tame)
    (hk : QP' K)
    (h : ∀ᶠ n in uf.f, Nat.card (I n) * c n ≤ 1 ∧
      ∀ i, (A n).TBound (B n) (f n i) (K n) (c n))
    (hx : x ∈ T.ice (tray I A) r) :
    T.brew (tray I A) (tray I B) (fun n => ACloud.piTame _ _ (f n)) x ∈
      T.ice (tray I B) r :=
  T.brew_ice_qp _ _ _ hk
    (h.mono fun _ hn => (ACloud.tBound_pi _ _ hn.2).cost hn.1) hx

end Zoom

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
