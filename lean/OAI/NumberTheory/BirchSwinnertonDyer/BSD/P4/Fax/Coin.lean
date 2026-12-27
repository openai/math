module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.DAG

/-!
# Scalar denominators at tame pace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Log

variable {R : Realization} {X Y : Raw R.A}

abbrev pace := Budget.basic (fun n : ℕ => (n : ℝ))

section
variable {T : Type*} [Ring T] (L : Plot T) {U V : Raw T}

abbrev Prom (f : ℕ → (U ⟶ V)) :=
  L.Good pace (fun k => (f k).matrix)

lemma prom_const [L.HasPoints] (f : U ⟶ V) :
    Prom L (fun _ => f) := by
  have h : L.Good (Budget.basic (fun _ : Unit => (0:ℝ))) (fun _ => f.matrix) := .finite _
  refine h.reindex (fun _ => ()) ?_
  exact (Budget.light_basic _).le_iff.mpr (.const _ (Bound.scale 0 * (1 + |(0:ℝ)|)))

end

structure Mint (R : Realization) (s : ℕ → ℕ) : Prop where
  ne : ∀ k, s k ≠ 0
  direct : ∀ X, Prom R.plot (fun k => s k • 𝟙 X)
  inv : ∀ X, Prom R.W.plot (fun k => (s k : ℚ)⁻¹ • 𝟙 X)


section
variable {T : Type*} [Ring T] {L : Plot T} {U V B : Raw T}
variable {f : ℕ → (U ⟶ V)}

lemma Prom.comp (hf : Prom L f) {g : ℕ → (V ⟶ B)} (hg : Prom L g) :
    Prom L (fun k => f k ≫ g k) :=
  hg.mul hf

lemma Prom.eq (hf : Prom L f) {g} (e : ∀ k, f k = g k) : Prom L g :=
  funext e ▸ hf

lemma prom_iter [L.HasPoints] (a : U ⟶ U) (p : ℕ → (U ⟶ U))
    (step : ∀ k, a ≫ p k = p (k+1))
    {n : ℕ → ℕ} (h : Bound.Poly pace.v (fun k => n k)) :
    Prom L (p ∘ n) := by
  have e k : (p 0).matrix * a.matrix ^ k = (p k).matrix := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,← mul_assoc,ih, ← step]; rfl
  exact ((prom_const L (p 0)).mul ((prom_const L a).pow h)).congr fun k => e _

end

namespace Mint
variable {s : ℕ → ℕ}

lemma pow (c : ℕ) (hc : c ≠ 0) {n : ℕ → ℕ} (h : Bound.Poly pace.v (fun k => n k)) :
    Mint R (fun k => c ^ n k) where
  ne _ := pow_ne_zero _ hc
  direct X := prom_iter (c • 𝟙 X) (fun k => c ^ k • 𝟙 X) (fun _ => by
    rw [Preadditive.nsmul_comp,Category.id_comp,pow_succ',mul_smul]) h
  inv X := prom_iter ((c : ℚ)⁻¹ • 𝟙 X) (fun k => ((c ^ k : ℕ) : ℚ)⁻¹ • 𝟙 X) (fun _ => by
    rw [Linear.smul_comp,Category.id_comp,pow_succ,Nat.cast_mul,mul_inv_rev,mul_smul]) h

lemma scale (h : Mint R s) {f : ℕ → (X ⟶ Y)} (hf : Prom R.plot f) :
    Prom R.plot (fun k => s k • f k) :=
  ((h.direct X).comp hf).eq fun _ => by rw [Preadditive.nsmul_comp,Category.id_comp]

end Mint

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
