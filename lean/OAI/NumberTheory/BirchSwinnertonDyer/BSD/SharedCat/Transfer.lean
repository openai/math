module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MotionDefs
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Transporting motion rings

Use `Motion.liftRing` to define actions by representatives.
For the case of transporting saturated operations to saturated
operations, with a prescribed map on fees, see `Transfer`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.SharedCat
noncomputable section

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Preadditive C]
variable {F : T ⥤ C} {d e : T}

section Lift
namespace Motion

variable [IsDirectedOrder T]
variable {R : Type*} [Ring R]

def liftRing (f : (d : T) → Sat F F d → R)
    (h_relax : ∀ ⦃d e⦄ (h : d ≤ e) (x), f e (x.relax h) = f d x)
    (h_add : ∀ d x y, f d (x + y) = f d x + f d y)
    (h_id : f 0 (Sat.id F) = 1)
    (h_comp : ∀ d e x y, f (d+e) (x.comp y) = f e y * f d x) :
    Motion F F →+* R where
  toFun := lift f h_relax
  map_one' := h_id
  map_zero' := by
    change f 0 0 = 0
    simpa using (h_add 0 0 0).symm
  map_add' x y := inductionOn₂ x y fun _ _ _ => by rw [← motion_add]; exact h_add _ _ _
  map_mul' x y := inductionOn₂ x y fun _ _ _ => h_comp _ _ _ _

@[simp] lemma liftRing_motion (f h₁ h₂ h₃ h₄) (x : Sat F F d) :
    liftRing f h₁ h₂ h₃ h₄ x.motion = (f d x : R) := rfl

end Motion
end Lift

variable {U D : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [Category* D] [Preadditive D]

/-- Saturated-operator transfer along fee map `τ`.
Functoriality fields include required inequalities on `τ`. -/
structure Sat.Transfer (τ : T → U) (F : T ⥤ C) (G : U ⥤ D) where
  app : ∀ {d : T}, Sat F F d → Sat G G (τ d)
  mono : Monotone τ
  zero_le : 0 ≤ τ 0
  add_le : ∀ d e, τ d + τ e ≤ τ (d + e)
  app_relax {d e : T} (h : d ≤ e) (x) : app (x.relax h) = (app x).relax (mono h)
  app_add {d : T} (x y : Sat F F d) : app (x + y) = app x + app y
  app_id : app (Sat.id F) = (Sat.id G).relax zero_le
  app_comp {d e : T} (x : Sat F F d) (y : Sat F F e) :
    app (x.comp y) = ((app x).comp (app y)).relax (add_le ..)

namespace Sat.Transfer

variable {τ : T → U} {G : U ⥤ D} (Φ : Transfer τ F G)

attribute [simp] app_add app_relax app_id app_comp

@[simp] lemma app_zero : Φ.app (0 : Sat F F d) = 0 := by
  simpa using (Φ.app_add (d := d) 0 0).symm

def appHom (d) : Sat F F d →+ Sat G G (τ d) where
  toFun := Φ.app
  map_zero' := Φ.app_zero
  map_add' := Φ.app_add

@[simp] lemma app_neg (x : Sat F F d) : Φ.app (-x) = -Φ.app x :=
  map_neg (Φ.appHom d) x

@[simp] lemma app_sub (x y : Sat F F d) : Φ.app (x - y) = Φ.app x - Φ.app y :=
  map_sub (Φ.appHom d) x y

@[simp] lemma app_nsmul (n : ℕ) (x : Sat F F d) : Φ.app (n • x) = n • Φ.app x :=
  map_nsmul (Φ.appHom d) n x

@[simp] lemma app_zsmul (n : ℤ) (x : Sat F F d) : Φ.app (n • x) = n • Φ.app x :=
  map_zsmul (Φ.appHom d) n x

@[simp] lemma app_sum {ι : Type*} (s : Finset ι) (x : ι → Sat F F d) :
    Φ.app (∑ i ∈ s, x i) = ∑ i ∈ s, Φ.app (x i) :=
  map_sum (Φ.appHom d) x s

section
variable [IsDirectedOrder T] [IsDirectedOrder U]

/-- The induced ring homomorphism on motions. -/
def action : Motion F F →+* Motion G G :=
  Motion.liftRing (fun _ x => (Φ.app x).motion)
    (fun _ _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (by simp)
    (fun _ _ _ _ => by simp)

@[simp] lemma motion_app (x : Sat F F d) :
    (Φ.app x).motion = Φ.action x.motion := rfl

lemma admits {x : Motion F F} (h : x.Admits d) :
    (Φ.action x).Admits (τ d) :=
  ⟨Φ.app (x.repr h), by simp⟩

lemma repr [Monic G] (x : Motion F F) (h : x.Admits d) :
    (Φ.action x).repr (Φ.admits h) = Φ.app (x.repr h) :=
  motion_injective (by simp)
end

@[simps]
def trans {V E : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    [Category* E] [Preadditive E]
    {υ : U → V} {H : V ⥤ E} (Ψ : Transfer υ G H) :
    Transfer (fun d => υ (τ d)) F H where
  app x := Ψ.app (Φ.app x)
  mono := Ψ.mono.comp Φ.mono
  zero_le := Ψ.zero_le.trans (Ψ.mono Φ.zero_le)
  add_le _ _ := (Ψ.add_le ..).trans (Ψ.mono (Φ.add_le ..))
  app_relax _ _ := by simp
  app_add _ _ := by simp
  app_id := by simp; rfl
  app_comp _ _ := by simp; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transfer along a coefficient change. -/
@[simps] def map (F : T ⥤ C) (B : C ⥤ D) [B.Additive] :
    Transfer (fun x => x) F (F ⋙ B) where
  app x := x.map B
  mono := monotone_id
  zero_le := le_rfl
  add_le _ _ := le_rfl
  app_relax _ _ := rfl
  app_add _ _ := by ext; simp
  app_id := rfl
  app_comp _ _ := by ext; simp

section map

variable (B : C ⥤ D) [B.Additive]

lemma map_sat_injective [B.Faithful] : Function.Injective ((map F B).app (d := d)) := by
  intro x y h
  ext a b p
  exact B.map_injective (congrArg (fun z => z.app a b p) h)

variable [IsDirectedOrder T]

lemma map_injective [B.Faithful] : Function.Injective (map F B).action := by
  intro x y
  induction x with | motion d x =>
  induction y with | motion e y =>
  rw [← motion_app, ← motion_app, motion_eq, motion_eq]
  rintro ⟨t,p,q,h⟩
  exact ⟨t,p,q, map_sat_injective B h⟩
end map

@[simps]
def iso {F' : T ⥤ C} (e : F ≅ F') :
    Transfer (fun x => x) F F' where
  app x := (x.append e.hom).prepend e.inv
  mono := monotone_id
  zero_le := le_rfl
  add_le _ _ := le_rfl
  app_relax _ _ := rfl
  app_add _ _ := by ext; simp [Preadditive.add_comp, Preadditive.comp_add]
  app_id := by ext; simp
  app_comp _ _ := by ext; simp

/-- Unbundled assertion version. -/
structure Laws (app : ∀ {d}, Sat F F d → Sat G G (τ d)) : Prop where
  mono : Monotone τ
  zero_le : 0 ≤ τ 0
  add_le : ∀ d e, τ d + τ e ≤ τ (d + e)
  relax {d e : T} (h : d ≤ e) (x) : app (x.relax h) = (app x).relax (mono h)
  add {d : T} (x y : Sat F F d) : app (x + y) = app x + app y
  id : app (Sat.id F) = (Sat.id G).relax zero_le
  comp {d e : T} (x : Sat F F d) (y : Sat F F e) :
    app (x.comp y) = ((app x).comp (app y)).relax (add_le ..)

@[simps]
def Laws.transfer {app : ∀ {d}, Sat F F d → Sat G G (τ d)}
    (h : Laws (τ := τ) app) : Transfer τ F G :=
  ⟨app,h.mono,h.zero_le,h.add_le,h.relax,h.add,h.id,h.comp⟩

lemma laws : Laws (τ := τ) Φ.app :=
  ⟨Φ.mono,Φ.zero_le,Φ.add_le,Φ.app_relax,Φ.app_add,Φ.app_id,Φ.app_comp⟩

end Sat.Transfer
end
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
