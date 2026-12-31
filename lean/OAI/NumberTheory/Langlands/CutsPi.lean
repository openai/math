module

public import OAI.NumberTheory.Langlands.PPHom
public import Mathlib.Algebra.Group.Pi.Basic
import OAI.NumberTheory.Langlands.CutsModel

/-!
# Products of PP systems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} {I : Type}

namespace RawPP

/-- Product of systems. -/
@[instance_reducible] def pi (S : I → RawPP C) : RawPP C where
  pred X := ∀ i, (S i).pred X
  latt := inferInstance
  bound := inferInstance
  map f p i := (S i).map f (p i)
  pre f p i := (S i).pre f (p i)

variable (S : I → RawPP C) {X : C}

/-- Projection. -/
def proj (i : I) : (pi S).Hom (S i) where
  app p := p i
  app_top := rfl
  app_bot := rfl
  app_sup _ _ := rfl
  app_inf _ _ := rfl
  app_map _ _ := rfl
  app_pre _ _ := rfl

@[simp] theorem proj_app (i : I) (p : (pi S).pred X) : proj S i p = p i := rfl

@[simp] theorem pi_top_apply (i : I) : (⊤ : (pi S).pred X) i = ⊤ := rfl
@[simp] theorem pi_bot_apply (i : I) : (⊥ : (pi S).pred X) i = ⊥ := rfl

variable {S}

@[simp] theorem pi_sup_apply (p q : (pi S).pred X) (i : I) : (p ⊔ q) i = p i ⊔ q i := rfl
@[simp] theorem pi_inf_apply (p q : (pi S).pred X) (i : I) : (p ⊓ q) i = p i ⊓ q i := rfl

@[simp] theorem pi_map_apply {Y} (f : Mor X Y) (p : (pi S).pred X) (i : I) :
    (pi S).map f p i = (S i).map f (p i) := rfl
@[simp] theorem pi_pre_apply {Y} (f : Mor X Y) (p : (pi S).pred Y) (i : I) :
    (pi S).pre f p i = (S i).pre f (p i) := rfl

variable {T : RawPP C}

/-- Universal map. -/
def Hom.pi (h : ∀ i, T.Hom (S i)) : T.Hom (RawPP.pi S) where
  app p i := h i p
  app_top := funext fun _ => app_top _
  app_bot := funext fun _ => app_bot _
  app_sup _ _ := funext fun _ => app_sup ..
  app_inf _ _ := funext fun _ => app_inf ..
  app_map _ _ := funext fun _ => app_map ..
  app_pre _ _ := funext fun _ => app_pre ..

@[simp] theorem Hom.pi_app (h : ∀ i, T.Hom (S i)) (p : T.pred X) (i : I) :
    Hom.pi h p i = h i p := rfl

theorem Sound.pi (h : ∀ i, (S i).Sound) : (RawPP.pi S).Sound := by
  classical
  let m i := Classical.choice (h i)
  let M : ModelA C :=
    { El := fun X => ∀ i, (m i).El X
      act := fun f =>
        { toFun := fun x i => (m i).act f (x i)
          map_zero' := funext fun _ => map_zero _
          map_add' := fun _ _ => funext fun _ => map_add .. }
      act_aid := fun _ => funext fun _ => ModelA.act_aid ..
      act_seq := fun _ _ _ => funext fun _ => ModelA.act_seq ..
      act_add := fun _ _ _ => funext fun _ => ModelA.act_add .. }
  exact ⟨{ M with
    mem := fun p x => ∀ i, (m i).mem (p i) (x i)
    le_iff := by
      intro X p q
      refine ⟨fun hpq x hx i => (m i).mono (hpq i) (hx i), fun hpq i => ?_⟩
      apply ((m i).le_iff ..).mpr
      intro x hx
      let y := Function.update (fun i => (0 : (m i).El X)) i x
      have hy : ∀ j, (m j).mem (p j) (y j) := by
        intro j
        by_cases e : j = i
        · subst j; simpa [y] using hx
        · simp [y, e, Model.zero_mem]
      simpa [y] using hpq y hy i
    mem_top := fun _ _ => Model.mem_top ..
    mem_bot := by
      intro _ x
      simp only [pi_bot_apply, Model.mem_bot]
      exact ⟨fun hx => funext hx, fun hx => hx.symm ▸ fun _ => rfl⟩
    mem_inf := by simp [Model.mem_inf, forall_and]
    mem_sup := by
      intro _ p q x
      simp only [pi_sup_apply, Model.mem_sup]
      constructor
      · intro hx
        choose y z hy hz eq using hx
        exact ⟨y, z, hy, hz, funext eq⟩
      · rintro ⟨y,z,hy,hz,rfl⟩ i; exact ⟨_, _, hy i, hz i, rfl⟩
    mem_map := by
      intro _ _ f p y
      simp only [pi_map_apply, Model.mem_map]
      constructor
      · intro hy
        choose x hx eq using hy
        exact ⟨x, hx, funext eq⟩
      · rintro ⟨x,hx,rfl⟩ i; exact ⟨_,hx i,rfl⟩
    mem_pre := fun _ _ _ => forall_congr' fun _ => Model.mem_pre ..
    mem_neg := fun _ _ => forall_congr' fun _ => Model.mem_neg .. }⟩

end RawPP

/-- Product of PP systems. -/
@[instance_reducible] def PP.pi (S : I → PP C) : PP C where
  toRawPP := RawPP.pi fun i => S i
  sound := .pi fun i => (S i).sound

theorem PP.pi_toRawPP (S : I → PP C) :
    (PP.pi S).toRawPP = RawPP.pi fun i => S i := rfl

namespace PP

variable (S : I → PP C) {X : C}

@[simp] theorem pi_top_apply (i : I) : (⊤ : (pi S).pred X) i = ⊤ := rfl
@[simp] theorem pi_bot_apply (i : I) : (⊥ : (pi S).pred X) i = ⊥ := rfl

variable {S}

@[simp] theorem pi_sup_apply (p q : (pi S).pred X) (i : I) : (p ⊔ q) i = p i ⊔ q i := rfl
@[simp] theorem pi_inf_apply (p q : (pi S).pred X) (i : I) : (p ⊓ q) i = p i ⊓ q i := rfl

@[simp] theorem pi_map_apply {Y} (f : Mor X Y) (p : (pi S).pred X) (i : I) :
    (pi S).map f p i = (S i).map f (p i) := rfl
@[simp] theorem pi_pre_apply {Y} (f : Mor X Y) (p : (pi S).pred Y) (i : I) :
    (pi S).pre f p i = (S i).pre f (p i) := rfl

end PP

example (S : I → PP C) {X Y} (f : Mor X Y) (p q : (PP.pi S).pred X) (i : I) :
    (PP.pi S).map f (p ⊓ q) i = (S i).map f (p i ⊓ q i) := by simp

end OAI.NumberTheory.Langlands
