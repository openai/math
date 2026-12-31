module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP

variable {R : Type} [CommRing R] [LinearOrder R]

/-- Length-preserving equivariant homomorphism. -/
structure NomEmb (S T : MobilePP R) extends RawPP.Hom S.toRawPP T where
  len_app {a} (p : S.pred a) : T.len (app p) = S.len p
  app_smul (g : Sym) {a} (p : S.pred a) : app (g • p) = g • app p

namespace NomEmb

variable {S T U : MobilePP R} {a : Mat}

instance : CoeOut (S.NomEmb T) (S.Hom T) := ⟨toHom⟩

instance : CoeFun (S.NomEmb T) (fun _ => {a : Mat} → S.pred a → T.pred a) :=
  ⟨fun f => @f.app⟩

attribute [simp] len_app app_smul

@[ext] theorem ext {f g : S.NomEmb T} (h : ∀ {a} (p : S.pred a), f p = g p) : f = g := by
  have : f.toHom = g.toHom := RawPP.Hom.ext h
  cases f; cases g; cases this; rfl

protected def id (S : MobilePP R) : S.NomEmb S where
  toHom := .id _
  len_app _ := rfl
  app_smul _ _ _ := rfl

def comp (g : T.NomEmb U) (f : S.NomEmb T) : S.NomEmb U where
  toHom := g.toHom.comp f.toHom
  len_app := by simp
  app_smul := by simp

@[simp] theorem id_app (p : S.pred a) : NomEmb.id S p = p := rfl

@[simp] theorem comp_app (g : T.NomEmb U) (f : S.NomEmb T) (p : S.pred a) :
    g.comp f p = g (f p) := rfl

variable (f : S.NomEmb T) {p q : S.pred a}

@[simp] theorem app_le_app : f p ≤ f q ↔ p ≤ q := by
  refine ⟨fun h => ?_, fun h => f.mono h⟩
  by_contra hn
  have l := S.strict (lt_of_le_of_ne inf_le_left (fun he => hn (inf_eq_left.mp he)))
  rw [← f.len_app, ← f.len_app p, f.app_inf, inf_of_le_left h] at l
  exact lt_irrefl _ l

@[simp] theorem app_inj : f p = f q ↔ p = q := by
  rw [le_antisymm_iff, app_le_app, app_le_app, le_antisymm_iff]

theorem injective : Function.Injective (f.app (X := a)) :=
  fun _ _ => f.app_inj.mp

@[simp] theorem supports_app {s} : Supports s (f p) ↔ Supports s p := by
  unfold Supports
  simp only [← f.app_smul, app_inj]

@[simp] theorem apart_app {X : Type*} [SMul Sym X] {x : X} :
    Apart x (f p) ↔ Apart x p := by
  simp [Apart]

@[simp] theorem app_apart {X : Type*} [SMul Sym X] {x : X} :
    Apart (f p) x ↔ Apart p x := by
  simp [Apart]

end NomEmb
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP
