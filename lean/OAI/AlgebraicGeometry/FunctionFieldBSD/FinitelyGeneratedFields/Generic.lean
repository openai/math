module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Tate

/-!
# Injectivity of generic restriction on Brauer
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function Deep Mu

/-- For smooth integral separated finite type over alg closed, restriction to generic point
is injective on prime-to-characteristic Brauer torsion. -/
class Generic : Prop where
  br {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) [Smooth X.π]
    [IrreducibleSpace X.X] {K : Type} [Field K]
    (η : Sp K ⟶ X.X) [Flat η] [Mono η] {n : ℕ} (hn : (n : k) ≠ 0)
    (x : Mu.br X.X) (killed : n • x = 0) (e : brPull η x = 0) : x = 0

lemma Generic.brZ [Generic] {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k)
    [Smooth X.π] [IrreducibleSpace X.X] {K : Type} [Field K]
    (η : Sp K ⟶ X.X) [Flat η] [Mono η] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    Injective (brPullZ ℓ η) := by
  refine (injective_iff_map_eq_zero _).mpr fun x e => ?_
  refine ATower.Lim.ext fun n => Subtype.ext (Generic.br X η (n := ℓ ^ n)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ) _ (x n).2 ?_)
  rw [← brPullZ_val, e]
  rfl

lemma toBr_injective {K : Type} [Field K] {n : ℕ} (h : Good n (Sp K)) :
    Injective (toBr n (Sp K)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x e => ?_
  obtain ⟨c, rfl⟩ := (toBr_zero_iff h x).mp e
  rw [(Sp K).pic_subsingleton.elim c 0, map_zero]

lemma toBrZ_injective {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (h : Good ℓ (Sp K)) :
    Injective (toBrZ ℓ (Sp K)) :=
  fun _ _ e => ATower.Lim.ext fun n => toBr_injective (h.pow n)
    (by rw [← toBrZ_val, ← toBrZ_val, e])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
