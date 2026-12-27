module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aims
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EW

/-! # From Shore estimates to drift estimates -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4
open Rec Shore _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Paired

/-- A polynomial budget can be absorbed in the rank decay exponent cost. -/
private lemma charge_budget {C : Type*} [Category C] [Preadditive C] [RankCat C]
    {I : Type} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    {u x y : I → ℝ} {l : I → Label} {a b : ℝ}
    (ha : ∀ i, (l i).a = a) (hb : ∀ i, (l i).b = b)
    (k : Poly u (fun i => (l i).K))
    (h : Charged u (fun i => (l i).phi (x i) (y i)) f) (d : a ≤ b) :
    Charged u (fun i => (⟨a,b,1,d,one_pos⟩ : Label).phi (x i) (y i)) f := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p*q,fun i t ht hr => ?_⟩
  have hk := h i t ht hr
  simp only [Label.phi,Label.s,ha,hb,div_one,neg_neg] at hk ⊢
  exact ((div_le_iff₀ (l i).pos).mp hk).trans
    (mul_le_mul_of_nonneg_left
      ((le_of_abs_le (hq i)).trans (q.mono (by linarith))) (p.nonneg _))


variable {R : P2.Realization} {I : Type} {u : I → ℝ} {X Y : I → Shore R} {a b : ℝ}
    {f : ∀ i, X i ⟶ Y i}

lemma Rec.charge_of_surf
    (h : ARuns u (ell ∘ u) (fun _ => a) (fun _ => b) (fun i => (f i).betti))
    (k : a ≤ b) :
    ChargeAt u a (fun i => (fog R).map (f i).betti) := by
  obtain ⟨l,m,w⟩ := h.cruise
  refine ⟨⟨a,b,1,k,one_pos⟩,le_rfl,
    (R.W.extend_rembed.rwt ((show Weight u _ (fun i => (f i).betti) from
      { w with charge := ?_ }).relax (Regime.L_le _))).strong⟩
  exact charge_budget (fun i => m.a _) (fun i => m.b _)
    ((m.budget.poly_ell.comp Depth.Entry.i).mono (Depth.Entry.poly _))
    w.charge k

lemma Rec.steady
    {S : Finset Nat.Primes} (m : ∀ i, (f i).In S)
    (h : ∀ q (w : Place ℚ),
     EW u (ell ∘ u) (fun _ => w) (fun _ => q) (fun _ => q) 0 0 f) :
    Drift u f := by
  refine ⟨fun q => ⟨q,(h q arch).reaches⟩, TidyLift.of_in S.finite_toSet m ?_,_,
    charge_of_surf (a:=0) (h 0 arch).betti le_rfl⟩
  intro J v s n p x mx
  obtain ⟨_,me,k⟩ := (h 0 (.finite p)).zone
  exact ⟨_, (((Poly.const _ (Real.exp 0)).mul mx).min ((Poly.const _ (Real.exp 0)).mul mx)).sub
    ((me.poly_ell.comp s).mono n), fun _ => k _ p rfl _⟩

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
