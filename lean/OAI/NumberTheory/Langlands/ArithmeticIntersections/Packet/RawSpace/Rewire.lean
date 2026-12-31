module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding.WireAct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobileSupports

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace

variable {R : Type} [CommRing R] [LinearOrder R] (S : RawSpace R)
  (e : WireEmbedding) {a : Mat}

/-- Rewire predicates according to an injection. -/
def rewire : S.Hom S where
  app := e.act
  app_top := by
    intro a
    obtain ⟨g,h⟩ := e.exists_act_eq (S.supported (⊤ : S.pred a))
    rw [h, S.smul_top]
  app_bot := by
    intro a
    obtain ⟨g,h⟩ := e.exists_act_eq (S.supported (⊥ : S.pred a))
    rw [h, S.smul_bot]
  app_sup p q := by
    have h := e.act_map ((S.supported p).prod (S.supported q))
      (fun x => x.1 ⊔ x.2) (fun g => (S.smul_sup g p q).symm)
    rw [e.act_prod (S.supported p) (S.supported q)] at h
    exact h
  app_inf p q := by
    have h := e.act_map ((S.supported p).prod (S.supported q))
      (fun x => x.1 ⊓ x.2) (fun g => (S.smul_inf g p q).symm)
    rw [e.act_prod (S.supported p) (S.supported q)] at h
    exact h
  app_map f p := by exact e.act_map (S.supported p) _ (fun g => (S.smul_map g f p).symm)
  app_pre f q := by exact e.act_map (S.supported q) _ (fun g => (S.smul_pre g f q).symm)

theorem rewire_app (p : S.pred a) : S.rewire e p = e.act p := rfl

@[simp] theorem len_rewire (p : S.pred a) : S.len (S.rewire e p) = S.len p := by
  obtain ⟨g,h⟩ := e.exists_act_eq (S.supported p)
  rw [rewire_app, h, S.len_smul]

@[simp] theorem rewire_one (p : S.pred a) : S.rewire 1 p = p :=
  WireEmbedding.one_act (S.supported p)

theorem rewire_mul (f : WireEmbedding) (p : S.pred a) :
    S.rewire (e * f) p = S.rewire e (S.rewire f p) :=
  e.mul_act f (S.supported p)

theorem rewire_smul (g : Sym) (p : S.pred a) :
    S.rewire e (g • p) = e.mapSym g • S.rewire e p :=
  e.act_smul g (S.supported p)

@[simp] theorem rewire_ofSym (g : Sym) (p : S.pred a) :
    S.rewire (WireEmbedding.ofSym g) p = g • p :=
  WireEmbedding.ofSym_act g (S.supported p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
