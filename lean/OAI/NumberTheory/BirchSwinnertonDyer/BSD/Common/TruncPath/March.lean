module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.NilOrder

/-!
# Linearized transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

variable {X : Type} [TopologicalSpace X] {x y z : X}
variable {R : Type*} [CommRing R]
variable {M N O : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup O] [Module R O]

/-- Formal linearization of transport at a given length.
Only prescribed when the transport has low enough order. -/
def march (d : ℕ) (T : Arc x y → M →ₗ[R] N) :
    M →ₗ[R] P R d x y →ₗ[R] N :=
  Classical.epsilon fun f => ∀ u p, f u (cls R d p) = T p u

lemma march_cls_of_order (d : ℕ) (T : Arc x y → M →ₗ[R] N)
    (ht : ∀ u, Order (d+1) (fun p => T p u)) (u : M) (p : Arc x y) :
    march d T u (cls R d p) = T p u := by
  let f : M →ₗ[R] P R d x y →ₗ[R] N :=
    { toFun := fun u => lift R d _ (ht u)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  exact Classical.epsilon_spec (p := fun f : M →ₗ[R] P R d x y →ₗ[R] N =>
    ∀ u p, f u (cls R d p) = T p u) ⟨f, fun u p => lift_cls (h := ht u) ..⟩ u p

lemma march_cls (d : ℕ) (T : Arc x y → M →ₗ[R] N)
    {ρ : Arc x x → M →+ M} (hn : NilIndex ρ (d+1))
    (hc : ∀ g p u, T (g.trans p) u = T p (ρ g u))
    (u) (p) :
    march d T u (cls R d p) = T p u :=
  march_cls_of_order d T (fun u => order_transport (fun p => (T p).toAddMonoidHom) hc (hn u)) u p

lemma march_one (d : ℕ) (T : Arc x x → M →ₗ[R] M)
    (hn : NilIndex (fun p => (T p).toAddMonoidHom) (d+1))
    (hc : ∀ g p u, T (g.trans p) u = T p (T g u)) (hr : ∀ u, T (.refl x) u = u) (u) :
    march d T u 1 = u := by rw [← cls_refl, march_cls _ _ hn hc, hr]

lemma march_mul (d : ℕ) (T : Arc x x → M →ₗ[R] M)
    (hn : NilIndex (fun p => (T p).toAddMonoidHom) (d+1))
    (hc : ∀ g p u, T (g.trans p) u = T p (T g u)) (u) (p q) :
    march d T u (p * q) = march d T (march d T u p) q := by
  change march d T u (comp p q) = _
  induction p <;> simp_all [march_cls _ _ hn hc]
  induction q <;> simp_all [march_cls _ _ hn hc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
