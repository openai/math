module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Fiber

/-! # Vector bundles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology Function
namespace BSD.P6.PathMark


namespace VB

/-- Fact from Fabric.Fiber. -/
theorem reflection {X : QP ℚ} {F G : Fabric X} (hF : F.Ribbon) (hG : G.Ribbon) (f : F ⟶ G)
    (hf : ∀ x, Bijective (f.atPt x)) : IsIso f := by
  exact hF.iso_of_bijective hG hf

/-- A fabric on a given family of fibers. -/
structure Rule (X : QP ℚ) (fiber : X.space.All → Type) [∀ x, AddCommGroup (fiber x)]
    [∀ x, Module ℂ (fiber x)] where
  Valid : (∀ x, fiber x) → X.space.All → Prop
  event {v x} : Valid v x → ∀ᶠ y in 𝓝 x, Valid v y
  cong {v w x} : Valid v x → (∀ᶠ y in 𝓝 x, v y = w y) → Valid w x
  zero (x) : Valid 0 x
  add {v w x} : Valid v x → Valid w x → Valid (v + w) x
  smul {r v x} : AlgAt r x → Valid v x → Valid (r • v) x

variable {X : QP ℚ} {fiber : X.space.All → Type} [∀ x, AddCommGroup (fiber x)]
  [∀ x, Module ℂ (fiber x)]

@[instance_reducible]
def Rule.fabric (r : Rule X fiber) : Fabric X :=
  { r with fiber := fiber }

@[instance_reducible]
def Rule.of (F : Fabric X) : Rule X F.fiber :=
  { F with }

end VB

/-- Vector bundle on X. We include pullback validity along arbitrary
arrows as data. This is determined by validity on X itself
(`VB.valid_pull`), and makes all operations strict under pullback. -/
structure VB (X : QP ℚ) where
  fiber : X.space.All → Type
  [addFiber : ∀ x, AddCommGroup (fiber x)]
  [modFiber : ∀ x, Module ℂ (fiber x)]
  rule : {Y : QP ℚ} → (u : Y ⟶ X) → VB.Rule Y (fun y => fiber (u.hom.allApp y))
  ribbon_rule {Y} (u : Y ⟶ X) : (rule u).fabric.Ribbon
  change_rule {Y Z} (u : Y ⟶ X) (v : Z ⟶ Y) {s z} :
    (rule u).Valid s (v.hom.allApp z) → (rule (v ≫ u)).Valid (fun t => s (v.hom.allApp t)) z

namespace VB

attribute [instance] VB.addFiber VB.modFiber

variable {X Y Z : QP ℚ} (E : VB X)

abbrev Raw := ∀ x, E.fiber x

@[instance_reducible]
def fabric : Fabric X := (E.rule (𝟙 X)).fabric

theorem ribbon : E.fabric.Ribbon := E.ribbon_rule _

abbrev Valid (v : E.Raw) (x : X.space.All) : Prop := E.fabric.Valid v x

instance (x : X.space.All) : Module.Finite ℂ (E.fiber x) := by
  obtain ⟨_,_,_,h⟩ := E.ribbon x
  exact Module.Finite.of_basis h.self_of_nhds.basis

def rank (x : X.space.All) : ℕ := Module.finrank ℂ (E.fiber x)

def Rank (n : ℕ) : Prop := ∀ x, E.rank x = n

@[instance_reducible]
def pull (u : Y ⟶ X) : VB Y where
  fiber y := E.fiber (u.hom.allApp y)
  rule v := E.rule (v ≫ u)
  ribbon_rule _ := E.ribbon_rule _
  change_rule v w := E.change_rule (v ≫ u) w

theorem pull_id : E.pull (𝟙 X) = E := rfl

theorem pull_comp (u : Y ⟶ X) (v : Z ⟶ Y) :
    E.pull (v ≫ u) = (E.pull u).pull v := rfl

@[simp] theorem rank_pull (u : Y ⟶ X) (y) : (E.pull u).rank y = E.rank (u.hom.allApp y) := rfl

def rebase (u : Y ⟶ X) (s : E.Raw) : (E.pull u).Raw :=
  fun y => s (u.hom.allApp y)

theorem valid_rebase (u : Y ⟶ X) {s y} (h : E.Valid s (u.hom.allApp y)) :
    (E.pull u).Valid (E.rebase u s) y :=
  E.change_rule (𝟙 _) u h

theorem valid_pull (u : Y ⟶ X) {s y} :
    (E.pull u).Valid s y ↔ (E.fabric.pull u).Valid s y := by
  let f : (E.fabric.pull u) ⟶ (E.pull u).fabric :=
    Fabric.pullOut u (fun _ => .id) (fun _ _ => E.valid_rebase u)
  have hf := reflection (E.ribbon.pull u) (E.pull u).ribbon f (fun _ => bijective_id)
  refine ⟨fun h => ?_, fun h => f.valid h⟩
  have s' : (inv f).act s = s :=
    show (f ≫ inv f).act s = s by rw [IsIso.hom_inv_id]; rfl
  exact s' ▸ (inv f).valid h

theorem fabric_pull (u : Y ⟶ X) : (E.pull u).fabric = E.fabric.pull u :=
  Fabric.ext rfl .rfl .rfl (heq_of_eq (funext fun _ => funext fun _ => propext (E.valid_pull u)))

variable {E}

theorem Rank.pull {r} (h : E.Rank r) (u : Y ⟶ X) : (E.pull u).Rank r :=
  fun _ => h _

@[instance_reducible]
def ofRibbon {F : Fabric X} (h : F.Ribbon) : VB X where
  fiber := F.fiber
  rule u := Rule.of (F.pull u)
  ribbon_rule u := h.pull u
  change_rule u v := fun hv =>
    (Fabric.nested_valid v u).mp ((F.pull u).valid_rebase v hv)

theorem fabric_ofRibbon {F : Fabric X} (h : F.Ribbon) : (ofRibbon h).fabric = F :=
  F.pull_id

theorem valid_ofRibbon {F : Fabric X} (h : F.Ribbon) {v x} :
    (ofRibbon h).Valid v x ↔ F.Valid v x :=
  Fabric.valid_rebase_iff (𝟙 X)

@[ext] structure Hom (E F : VB X) where
  atPt : ∀ x, E.fiber x →ₗ[ℂ] F.fiber x
  valid' {v x} : E.Valid v x → F.Valid (fun y => atPt y (v y)) x

instance : Category (VB X) where
  Hom := Hom
  id _ := ⟨fun _ => .id, fun h => h⟩
  comp f g := ⟨fun x => (g.atPt x).comp (f.atPt x), fun h => g.valid' (f.valid' h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {F G : VB X}

@[simp] theorem id_atPt (x) : (𝟙 E : E ⟶ E).atPt x = LinearMap.id := rfl

@[simp] theorem comp_atPt (f : E ⟶ F) (g : F ⟶ G) (x) :
    (f ≫ g).atPt x = g.atPt x ∘ₗ f.atPt x := rfl

theorem hom_ext {f g : E ⟶ F} (h : ∀ x v, f.atPt x v = g.atPt x v) : f = g :=
  Hom.ext (funext fun x ↦ LinearMap.ext (h x))

def Hom.fabric (f : E ⟶ F) : E.fabric ⟶ F.fabric :=
  ⟨f.atPt, f.valid'⟩

def Hom.ofFabric (f : E.fabric ⟶ F.fabric) : E ⟶ F :=
  ⟨f.atPt, f.valid'⟩

@[simp] theorem fabric_atPt (f : E ⟶ F) (x) : f.fabric.atPt x = f.atPt x := rfl

@[instance_reducible]
def toFabric (X : QP ℚ) : VB X ⥤ Fabric X where
  obj := fabric
  map := Hom.fabric

instance : (toFabric X).Full := ⟨fun f => ⟨Hom.ofFabric f, rfl⟩⟩
instance : (toFabric X).Faithful := ⟨fun e => congrArg Hom.ofFabric e⟩

def Hom.act (f : E ⟶ F) : E.Raw →ₗ[X.space.All → ℂ] F.Raw :=
  f.fabric.act

theorem Hom.valid (f : E ⟶ F) {v x} (h : E.Valid v x) : F.Valid (f.act v) x :=
  f.valid' h

theorem act_apply (f : E ⟶ F) (v) (x) : f.act v x = f.atPt x (v x) := rfl

def Hom.pull (f : E ⟶ F) (u : Y ⟶ X) : E.pull u ⟶ F.pull u :=
  ⟨fun _ => f.atPt _, fun h =>
    (F.valid_pull u).mpr ((f.fabric.pull u).valid' ((E.valid_pull u).mp h))⟩

theorem pull_atPt (f : E ⟶ F) (u : Y ⟶ X) (y) :
    (f.pull u).atPt y = f.atPt (u.hom.allApp y) := rfl

@[instance_reducible]
def pulling (u : Y ⟶ X) : VB X ⥤ VB Y where
  obj E := E.pull u
  map f := f.pull u
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def pullIso (e : E ≅ F) (u : Y ⟶ X) : E.pull u ≅ F.pull u :=
  (pulling u).mapIso e

theorem pulling_comp (u : Y ⟶ X) (v : Z ⟶ Y) :
    pulling (v ≫ u) = pulling u ⋙ pulling v := rfl

@[instance_reducible]
def eval (x : X.space.All) : VB X ⥤ ModuleCat ℂ where
  obj E := .of ℂ (E.fiber x)
  map f := ModuleCat.ofHom (f.atPt x)

def evalIso (e : E ≅ F) (x) : E.fiber x ≃ₗ[ℂ] F.fiber x :=
  ((eval x).mapIso e).toLinearEquiv

def Inj (f : E ⟶ F) : Prop := ∀ x, Injective (f.atPt x)
def Surj (f : E ⟶ F) : Prop := ∀ x, Surjective (f.atPt x)

structure Short (i : E ⟶ F) (p : F ⟶ G) : Prop where
  inj : Inj i
  surj : Surj p
  exact : ∀ x, Function.Exact (i.atPt x) (p.atPt x)

theorem rank_eq (e : E ≅ F) (x) : E.rank x = F.rank x :=
  (evalIso e x).finrank_eq

theorem Rank.iso {r} (h : E.Rank r) (e : E ≅ F) : F.Rank r :=
  fun x => (rank_eq e.symm x).trans (h x)

theorem isIso_of_bijective {f : E ⟶ F} (h : ∀ x, Bijective (f.atPt x)) : IsIso f := by
  have : IsIso ((toFabric X).map f) := reflection E.ribbon F.ribbon f.fabric h
  exact isIso_of_reflects_iso f (toFabric X)

theorem bijective (f : E ⟶ F) [IsIso f] (x) : Bijective (f.atPt x) :=
  (evalIso (asIso f) x).bijective

theorem inj (f : E ⟶ F) [IsIso f] : Inj f := fun _ => (bijective f _).1

theorem surj (f : E ⟶ F) [IsIso f] : Surj f := fun _ => (bijective f _).2

variable {f : E ⟶ F} {g : F ⟶ G}

theorem Inj.comp (h : Inj f) (k : Inj g) : Inj (f ≫ g) :=
  fun _ => (k _).comp (h _)

theorem Surj.comp (h : Surj f) (k : Surj g) : Surj (f ≫ g) :=
  fun _ => (k _).comp (h _)

theorem Inj.pull (h : Inj f) (u : Y ⟶ X) : Inj (f.pull u) :=
  fun _ => h _

theorem Surj.pull (h : Surj f) (u : Y ⟶ X) : Surj (f.pull u) :=
  fun _ => h _

theorem Short.pull (h : Short f g) (u : Y ⟶ X) : Short (f.pull u) (g.pull u) :=
  ⟨h.inj.pull u, h.surj.pull u, fun _ => h.exact _⟩

theorem Inj.mono (h : Inj f) : Mono f :=
  ⟨fun _ _ e => hom_ext fun x v => h x (congrArg (fun p => Hom.atPt p x v) e)⟩

theorem Surj.epi (h : Surj f) : Epi f := by
  refine ⟨fun _ _ e => hom_ext fun x v => ?_⟩
  obtain ⟨w,rfl⟩ := h x v
  exact congrArg (fun p => Hom.atPt p x w) e

/-! ### Compatibility with Fabric -/

def fabricPull (E : VB X) (u : Y ⟶ X) : (E.pull u).fabric ≅ E.fabric.pull u where
  hom := ⟨fun _ => .id, (E.valid_pull u).mp⟩
  inv := ⟨fun _ => .id, (E.valid_pull u).mpr⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def fabricPullNat (u : Y ⟶ X) :
    pulling u ⋙ toFabric Y ≅ toFabric X ⋙ Fabric.pulling u :=
  NatIso.ofComponents (fun E => E.fabricPull u) (fun _ => rfl)

variable {F G : Fabric X}

def fabricRibbon (h : F.Ribbon) : (ofRibbon h).fabric ≅ F where
  hom := ⟨fun _ => .id, (valid_ofRibbon h).mp⟩
  inv := ⟨fun _ => .id, (valid_ofRibbon h).mpr⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def mapRibbon (h : F.Ribbon) (k : G.Ribbon) (f : F ⟶ G) : ofRibbon h ⟶ ofRibbon k :=
  Hom.ofFabric ((fabricRibbon h).hom ≫ f ≫ (fabricRibbon k).inv)

universe v u
variable {C : Type u} [Category.{v} C]

@[instance_reducible]
def ofRibbons (D : C ⥤ Fabric X) (h : ∀ i, (D.obj i).Ribbon) :
    C ⥤ VB X where
  obj i := ofRibbon (h i)
  map f := mapRibbon (h _) (h _) (D.map f)
  map_id i := by rw [D.map_id]; rfl
  map_comp f g := by rw [D.map_comp]; rfl

def fabricRibbons (D : C ⥤ Fabric X) (h : ∀ i, (D.obj i).Ribbon) :
    ofRibbons D h ⋙ toFabric X ≅ D :=
  NatIso.ofComponents (fun i => fabricRibbon (h i)) (fun _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
