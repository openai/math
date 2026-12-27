module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.FrRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull

/-!
# Frobenius on derived objects
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

variable {X Y : Land} {k : Type} [Field k] [Finite k]

/-- From absolute Frobenius pullback. -/
def frDer (f : X ⟶ spec k) (A : Box X) : pull (Frob f) A ⟶ A :=
  dcl (frRaw f A)

/-- Geometric Frobenius. -/
def frEnd (A : Box (spec k)) : A ⟶ A :=
  dcl A.frEndRaw

variable {A B : Box X} (f : X ⟶ spec k)

theorem deg_frDer (A : Box X) : Deg 0 (frDer f A) :=
  (closed_frRaw f A).deg_dcl

instance (A : Box X) : IsIso (frDer f A) :=
  ((closed_frRaw f A).qi_of_bij (bij_frRaw f A)).iso

private theorem frDer_nat_dcl {u : A.raw B} (h : (A.raw B).Cycle u) :
    frDer f A ≫ dcl u = pb (Frob f) (dcl u) ≫ frDer f B := by
  unfold frDer
  rw [pb_dcl _ h, ← dcl_comp h (closed_frRaw ..).cyc,
    ← dcl_comp (closed_frRaw ..).cyc ((rp _).cycle h), frRaw_nat]

@[reassoc]
theorem frDer_nat (s : A ⟶ B) :
    frDer f A ≫ s = pb (Frob f) s ≫ frDer f B := by
  obtain ⟨u, h, e⟩ := exists_rep s
  rw [← cancel_mono (dcl B.embed), Category.assoc, Category.assoc,
    frDer_nat_dcl _ B.closed_embed.cyc,
    ← Category.assoc (pb (Frob f) s), ← pb_comp, ← e, frDer_nat_dcl _ h]

@[reassoc]
theorem frDer_base (A : Box (spec k)) :
    frDer f (pull f A) = reindex (Frob_over f) A ≫ pb f (frEnd A) := by
  have re {g h : X ⟶ spec k} (e : g = h) :
      dcl (rebase e A) = reindex e A := by cases e; exact dcl_rid _
  rw [frDer, frRaw_base, ((closed_frEndRaw A).rp f).dcl_comp (closed_reqTo _),
    frEnd, pb_dcl _ (closed_frEndRaw A).cyc, ← re]

section

theorem deg_frEnd (A : Box (spec k)) : Deg 0 (frEnd A) :=
  (closed_frEndRaw A).deg_dcl

instance (A : Box (spec k)) : IsIso (frEnd A) :=
  ((closed_frEndRaw A).qi_of_bij (bij_frEndRaw A)).iso

variable {U V : Box (spec k)}

private theorem frEnd_nat_dcl {u : U.raw V} (h : (U.raw V).Cycle u) :
    frEnd U ≫ dcl u = dcl u ≫ frEnd V := by
  unfold frEnd
  rw [← dcl_comp h (closed_frEndRaw _).cyc,
    ← dcl_comp (closed_frEndRaw _).cyc h, frEndRaw_nat]

@[reassoc]
theorem frEnd_nat (s : U ⟶ V) :
    frEnd U ≫ s = s ≫ frEnd V := by
  obtain ⟨u, h, e⟩ := exists_rep s
  rw [← cancel_mono (dcl V.embed), Category.assoc, Category.assoc,
    frEnd_nat_dcl V.closed_embed.cyc,
    ← Category.assoc s, ← e, frEnd_nat_dcl h]

end

variable {L : Type} [Field L] [Finite L]

private theorem rawPow (A : Box (spec k)) (n : ℕ) :
    ∃ u : A.raw A, u.Closed 0 ∧ dcl u = (show End A from A.frEnd) ^ n ∧
      ∀ (p : Pin k) α, u p.pt α = A.gal p (fr k ^ n) α := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨rid A, closed_rid _, dcl_rid _, fun p α => by rw [pow_zero, gal_one]; rfl⟩
  | succ n ih =>
    obtain ⟨u, c, d, e⟩ := ih
    refine ⟨u.comp A.frEndRaw, c.comp (closed_frEndRaw A), ?_, fun p α => ?_⟩
    · rw [c.dcl_comp (closed_frEndRaw A), d, pow_succ]; rfl
    · change u p.pt (A.frEndRaw p.pt α) = _
      rw [e, frEndRaw_apply, pow_succ, gal_mul_apply]

theorem frEnd_pull (g : spec L ⟶ spec k) (A : Box (spec k))
    (n : ℕ) (h : Nat.card L = Nat.card k ^ n) :
    frEnd (pull g A) = pb g ((show End A from A.frEnd) ^ n) := by
  obtain ⟨u, c, d, e⟩ := rawPow A n
  obtain ⟨j, hj⟩ := Pin.extends_ac ((algebraMap L (AlgebraicClosure L)).comp g.ring)
  rw [← d, pb_dcl _ c.cyc, frEnd]
  congr 1
  ext x α
  obtain ⟨p, rfl⟩ := Pin.pt_surj x
  rw [frEndRaw_apply, gal_pull A g j hj p _ _ (fr_map k L n h j)]
  exact (e (p.map g j hj) α).symm

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
