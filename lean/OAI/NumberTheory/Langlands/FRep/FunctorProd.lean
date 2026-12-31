module

public import OAI.NumberTheory.Langlands.FRep.Functor
public import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Additivity on products
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Group G] [TopologicalSpace G]
    (X Y : FRep k G)
    {m : (X : FRep k G) → Submodule k X.H1}

lemma push_fst_pair (x : X.H1) (y : Y.H1) :
    (X.fst Y).pushH1 ((X.inl Y).pushH1 x + (X.inr Y).pushH1 y) = x := by
  induction x using H1.inductionOn
  induction y using H1.inductionOn
  rw [Hom.pushH1_mkH1, Hom.pushH1_mkH1, ← map_add, Hom.pushH1_mkH1]
  exact congrArg _ (Z1.ext _ _ (fun _ => add_zero _))

lemma push_snd_pair (x : X.H1) (y : Y.H1) :
    (X.snd Y).pushH1 ((X.inl Y).pushH1 x + (X.inr Y).pushH1 y) = y := by
  induction x using H1.inductionOn
  induction y using H1.inductionOn
  rw [Hom.pushH1_mkH1, Hom.pushH1_mkH1, ← map_add, Hom.pushH1_mkH1]
  exact congrArg _ (Z1.ext _ _ (fun _ => zero_add _))

lemma push_inl_fst_add (z : (X.prod Y).H1) :
    (X.inl Y).pushH1 ((X.fst Y).pushH1 z) +
      (X.inr Y).pushH1 ((X.snd Y).pushH1 z) = z := by
  induction z using H1.inductionOn
  simp only [Hom.pushH1_mkH1]
  rw [← map_add]
  exact congrArg _ (Z1.ext _ _ (fun _ => Prod.ext (add_zero _) (zero_add _)))

def H1Functorial.prodEquiv (hm : H1Functorial m) :
    m (X.prod Y) ≃ₗ[k] m X × m Y where
  __ := (hm.map (X.fst Y)).prod (hm.map (X.snd Y))
  invFun z := hm.map (X.inl Y) z.1 + hm.map (X.inr Y) z.2
  left_inv z := Subtype.ext (X.push_inl_fst_add Y z)
  right_inv z := Prod.ext
    (Subtype.ext (X.push_fst_pair Y z.1 z.2))
    (Subtype.ext (X.push_snd_pair Y z.1 z.2))

lemma H1Functorial.finrank_prod (hm : H1Functorial m)
    [FiniteDimensional k (m X)] [FiniteDimensional k (m Y)] :
    Module.finrank k (m (X.prod Y)) = Module.finrank k (m X) + Module.finrank k (m Y) := by
  rw [(hm.prodEquiv X Y).finrank_eq, Module.finrank_prod]

end OAI.NumberTheory.Langlands.FRep
