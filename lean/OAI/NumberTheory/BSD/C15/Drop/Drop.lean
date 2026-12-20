module

public import OAI.NumberTheory.BSD.C15.Drop.Sale
public import OAI.NumberTheory.BSD.C15.Drop.Trade
public import OAI.NumberTheory.BSD.C15.Pencil.AlignDefs

public section
noncomputable section
namespace OAI.NumberTheory.BSD.Mixed

@[expose] def dropCost (X : Case) : ℝ := (Horiz.logSlack X.E).degree

class Drop : Prop where
  drop {X : Case} {S : ArithSys} (F : Bank X S) (T : Trade X)
      {p : Nat.Primes} {R s t d : ℝ}
      {U : (F.obj (T.x.line T.c T.w₁)).DCut}
      {V : (F.obj (T.y.line T.c T.w₂)).DCut}
      (hR : 0 < R) (hx : U ≤ F.H p R T.x T.c T.w₁ s)
      (hy : V ≤ F.H p R T.y T.c T.w₂ t)
      (hd : (F.sale p R T.y T.c T.v₂).SlopesGE (R*d))
      (h : ¬ F.Aligned (T.x.line T.c T.w₁) (T.y.line T.c T.w₂) T.x.z T.y.z U V T.e) :
    ∃ Z : (F.obj (T.x.line T.c T.v₁)).DCut,
      Z ≠ ⊥ ∧ Z ≤ F.H p R T.x T.c T.v₁ (s+t-d-(1-dropCost X/R)*T.e) ∧
      ∀ {a f r}, (F.gen (T.x.line T.c T.w₁) U).Kill a f r →
        (F.gen (T.x.line T.c T.v₁) Z).Kill a f r

namespace Bank
export Drop (drop)
end Bank

end OAI.NumberTheory.BSD.Mixed
