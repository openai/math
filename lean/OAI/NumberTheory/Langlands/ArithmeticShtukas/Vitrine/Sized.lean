module

public import OAI.NumberTheory.Langlands.VitrineSpin

/-!
# Exact slot support predicate on a pair of viewers
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac

variable {N C D : Ac.{0}} [Tensor N] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF N C} {G : AF N D} {p : Porthole F} {q : Porthole G}
    {S : Store.{0}} {B : ChartBook S} {K : PackOn B N}

def Sized (A : p.sys.Amplifier K q.sys) (t : q.ten.Controller S) : Prop :=
  ∀ i {X} (x : Sb (G X)), t.Supports (B.loc i) x ↔ ∃ y, A.close i y = x

variable {A : p.sys.Amplifier K q.sys} {t : q.ten.Controller S}

theorem Sized.arrows (s : Sized A t) (i) {X Y} (f : Mor (G X) (G Y)) :
    t.stored.Supports (B.loc i) f ↔ ∃ g, A.spin i g = f := by
  rw [← t.supports_graph_iff, s i]
  constructor
  · rintro ⟨x,e⟩; exact Porthole.Emb.of_graph (A.socket i) f e
  · rintro ⟨g,rfl⟩; exact ⟨_,(A.graph_spin i g).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
