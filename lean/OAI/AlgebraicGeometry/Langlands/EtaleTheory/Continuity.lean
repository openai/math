module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Spreading
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxColim
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffineSections
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.BPush

/-! # Continuity of cohomology on inverse systems with affine transitions -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG

variable {X : Spc}

/-- Commutation with limits of qcqs schemes and affine transition maps. -/
def Psh.Continuous (P : Psh X) : Prop :=
  ∀ {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {s : InvSystem ℤ ι}
    {L : Spc} {π : ∀ i, L ⟶ s.obj i}, s.IsAffineLimit π →
    ∀ (b : ∀ i, s.obj i ⟶ X) (l : L ⟶ X)
    (w : ∀ {i j} (a : i ≤ j), s.map a ≫ b i = b j) (e : ∀ i, π i ≫ b i = l),
    Colim (fun a => P.res _ (w (leOfHom a))) (fun i => P.res _ (e i))

namespace Sh

variable {S : Site} (A : Sh S X)

theorem continuous_H [S.Spreading] [AffineSpreadLaw] (n : ℕ) :
    (A.resolved.H n).Continuous := by
  intro ι _ _ _ s L π h b l w e
  have ha := A.resolved.affine_sections h b l w e A.descent_resolved
    (fun i n p => (A.pull (b i)).bijective_stalk_derived_step _ _ _) (fun i =>
    ⟨_, ((A.pull l).descent_resolved).push _, _, Coeff.evalPush_cartesian ..⟩) n
  simp only [Coeff.H_res]
  exact ha

variable {U V : Spc} {u : U ⟶ X} {v : V ⟶ X}

/-- Restrict over a triangle. -/
def resH (f : V ⟶ U) (e : f ≫ u = v) (n : ℕ) :
    (A.pull u).H n →+ (A.pull v).H n :=
  (A.resolved.H n).res f e

lemma resH_eq (f : V ⟶ U) (n : ℕ) :
    A.resH f (u := u) rfl n = (A.pull u).pullH f n := rfl

lemma resH_pullH (f : V ⟶ U) (e : f ≫ u = v) (n : ℕ) (x) :
    A.resH f e n (A.pullH u n x) = A.pullH v n x := by
  subst v; exact A.pullH_pullH _ _ _ _

lemma resH_eq_zero (f : V ⟶ U) (e : f ≫ u = v) (n : ℕ) (x) :
    A.resH f e n x = 0 ↔ (A.pull u).pullH f n x = 0 := by subst v; rfl

theorem colim_resH [S.Spreading] [AffineSpreadLaw]
    {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {s : InvSystem ℤ ι}
    {L} {π : ∀ i, L ⟶ s.obj i} (h : s.IsAffineLimit π)
    (b : ∀ i, s.obj i ⟶ X) (l : L ⟶ X)
    (w : ∀ {i j} (a : i ≤ j), s.map a ≫ b i = b j) (e : ∀ i, π i ≫ b i = l)
    (n : ℕ) :
    Colim (fun a => A.resH _ (w (leOfHom a)) n) (fun i => A.resH _ (e i) n) :=
  A.continuous_H n h b l w e

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
