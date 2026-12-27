module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilDeg

/-!
# Unipotence and factorization through truncated paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath


variable {X : Type} [TopologicalSpace X] {x y : X} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {n : ℕ} {ρ : Arc x x → M →+ M}

/-- Transport is of low order on a vector of low nilpotence degree. -/
lemma order_transport (T : Arc x y → M →+ N)
    (h : ∀ g p u, T (g.trans p) u = T p (ρ g u)) {u : M} (hu : NilDeg ρ n u) :
    Order n (fun p => T p u) := by
  induction n generalizing u with
  | zero => simp [nilDeg_zero.mp hu]
  | succ n ih =>
    rw [order_succ]
    intro g
    simpa only [map_sub, h] using ih (hu.step g)

/-- Contravariant transport on vectors returning in low nilpotence degree. -/
lemma order_back (f : Arc x y → M)
    (h : ∀ g p, f (g.trans p) = ρ g (f p))
    (hf : ∀ p, NilDeg ρ n (f p)) :
    Order n f := by
  have aux (k l : ℕ) (e : k + l = n) (b : M →+ M)
      (hb : ∀ u, NilDeg ρ l u → b u = 0) :
      Order k (fun p => b (f p)) := by
    induction k generalizing l b with
    | zero =>
      rw [zero_add] at e
      subst l
      exact order_zero.mpr (fun p => hb _ (hf p))
    | succ k ih =>
      rw [order_succ]
      intro g
      simpa only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.id_apply, map_sub, h] using
        ih (l+1) (by omega) (b.comp (ρ g - .id _)) (fun u hu => hb _ (hu.step g))
  exact aux n 0 rfl (.id _) (fun _ => nilDeg_zero.mp)

open Path.Homotopic.Quotient

lemma symm_comp {z : X} (p : Arc x y) (q : Arc y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  have : (p.trans q).trans (q.symm.trans p.symm) = .refl x := by simp [trans_assoc]
  simpa only [symm_trans_assoc, trans_refl] using (congrArg ((p.trans q).symm.trans ·) this).symm

lemma symm_symm (p : Arc x y) : p.symm.symm = p := by
  simpa only [symm_trans_assoc, trans_refl] using (congrArg (p.symm.symm.trans ·) (symm_trans p)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
