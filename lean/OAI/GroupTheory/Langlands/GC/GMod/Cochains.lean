module

public import OAI.GroupTheory.Langlands.GC.Cx.Complex
public import OAI.GroupTheory.Langlands.GC.Row
public import OAI.GroupTheory.Langlands.GC.GMod

/-!
# Homogeneous continuous group cochains

For G a topological group acting continuously on a topological abelian group A, the
degree-n cochains are equivariant continuous maps from rows of n+1 elements of G into A.
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands.GC.GMod

variable {G J K : Type} [Group G] [Group J] [Group K]
  [TopologicalSpace G] [TopologicalSpace J] [TopologicalSpace K]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homogeneous cochains on a vertex space X (action identities not required here). -/
def homSub (A : GMod G) (s : G → X → X) (i : ℕ) :
    AddSubgroup (Row X (i+1) → A) where
  carrier := {f | Continuous f ∧ ∀ g t, f (Row.map (s g) t) = A.ρ g (f t)}
  zero_mem' := ⟨continuous_const, fun g _ ↦ (map_zero (A.ρ g)).symm⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun a t ↦ by
    rw [Pi.add_apply, hf.2, hg.2, Pi.add_apply, map_add]⟩
  neg_mem' {f} hf := ⟨hf.1.neg, fun a t ↦ by
    rw [Pi.neg_apply, hf.2, Pi.neg_apply, map_neg]⟩

theorem cob_mem (A : GMod G) (s : G → X → X) (i) (f : A.homSub s i) :
    Row.cob f.1 ∈ A.homSub s (i+1) :=
  ⟨Row.continuous_cob f.2.1, fun g ↦ Row.cob_nat _ _ _ _ (f.2.2 g)⟩

def homD (A : GMod G) (s : G → X → X) (i) :
    A.homSub s i →+ A.homSub s (i+1) :=
  AddMonoidHom.mk'
    (fun f ↦ ⟨Row.cob f.1, cob_mem A s i f⟩)
    fun f g ↦ Subtype.ext (Row.cob_add f.1 g.1)

@[instance_reducible]
def homog (A : GMod G) (s : G → X → X) : Cx where
  X i := A.homSub s i
  d := A.homD s
  d_d _ x := Subtype.ext (Row.cob_cob x.1)

/-- Homogeneous continuous group cochains with equivariance imposed. -/
abbrev cx (A : GMod G) : Cx := A.homog (fun a x : G ↦ a*x)

/-- Continuous group cohomology. -/
abbrev H (A : GMod G) (i : ℕ) : Type := A.cx.H i

/-- Degree `i` continuous cochains. -/
abbrev C (A : GMod G) (i : ℕ) : Type := A.cx.X i

variable {i : ℕ}

theorem d_val (A : GMod G) (i) (x : A.C i) :
    (A.cx.d i x).1 = Row.cob x.1 := rfl

theorem c_cont {A : GMod G} (x : A.C i) : Continuous x.1 := x.2.1

theorem c_act {A : GMod G} (x : A.C i) (g t) :
    x.1 (Row.map (fun a ↦ g*a) t) = A.ρ g (x.1 t) := x.2.2 _ _

section Change

variable {A : GMod G} {B : GMod J}
  {s : G → X → X} {s' : J → Y → Y}

/-- Change of vertices and coefficients. -/
def change (u : Y → X) (v : A →+ B)
    (hu : Continuous u) (hv : Continuous v)
    (h : ∀ g : J, ∃ a : G,
      (∀ y, u (s' g y) = s a (u y)) ∧
      (∀ x, v (A.ρ a x) = B.ρ g (v x))) :
    Cx.Hom (A.homog s) (B.homog s') where
  f i := AddMonoidHom.mk'
    (fun x ↦ ⟨fun t ↦ v (x.1 (Row.map u t)),
      hv.comp (x.2.1.comp (Row.continuous_map hu)),
      fun g t ↦ by
        obtain ⟨a,hu,hv⟩ := h g
        dsimp only
        rw [Row.map_map, Row.map_congr hu, ← Row.map_map, x.2.2 a, hv]⟩)
    fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add v _ _
  comm i x := by
    apply Subtype.ext
    funext t
    change Row.cob (fun z ↦ v (x.1 (Row.map u z))) t = v (Row.cob x.1 (Row.map u t))
    rw [Row.cob_val v (fun z ↦ x.1 (Row.map u z)), Row.cob_map]

end Change

variable {A B : GMod G}

/-- Cochain map induced by a map of coefficients. -/
def Hom.map (f : Hom A B) : Cx.Hom A.cx B.cx where
  f i := AddMonoidHom.mk'
    (fun x ↦ ⟨fun t ↦ f.f (x.1 t), f.cont.comp x.2.1, fun g t ↦ by
      dsimp only
      rw [x.2.2 g, f.comm]⟩)
    fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add f.f _ _
  comm _ x := Subtype.ext (funext (Row.cob_val f.f x.1))

theorem Hom.map_val (f : Hom A B) (x : A.C i) (t) :
    (f.map.f i x).1 t = f.f (x.1 t) := rfl

noncomputable abbrev Hom.H (f : Hom A B) (i) : A.H i →+ B.H i := f.map.h i

@[simp] theorem Hom.id_H (x : A.H i) : (id A).H i x = x :=
  Cx.Hom.h_id _ (fun _ ↦ rfl) _

@[simp] theorem Hom.comp_H {C : GMod G} (g : Hom B C) (f : Hom A B) (x : A.H i) :
    (g.comp f).H i x = g.H i (f.H i x) :=
  (Cx.Hom.h_comp f.map g.map (g.comp f).map (fun _ ↦ rfl) _).symm

/-- Restriction/inflation map. -/
def restrict (A : GMod G) (r : J →ₜ* G) :
    Cx.Hom A.cx (A.res r).cx :=
  change r (AddMonoidHom.id _) (map_continuous r) continuous_id
    fun g ↦ ⟨r g, map_mul r g, fun _ ↦ rfl⟩

theorem restrict_val (r : J →ₜ* G) (x : A.C i) (t) :
    ((A.restrict r).f i x).1 t = x.1 (Row.map r t) := rfl

noncomputable abbrev resH (A : GMod G) (r : J →ₜ* G) (i) :
    A.H i →+ (A.res r).H i :=
  (A.restrict r).h i

theorem resH_map (f : Hom A B) (r : J →ₜ* G) (x : A.H i) :
    B.resH r i (f.H i x) = (f.res r).H i (A.resH r i x) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  unfold Hom.H resH
  rw [f.map.h_cls hx, (B.restrict r).h_cls (f.map.cycle hx), (A.restrict r).h_cls hx,
    (f.res r).map.h_cls ((A.restrict r).cycle hx)]
  rfl

theorem resH_id (x : A.H i) :
    A.resH (ContinuousMonoidHom.id G) i x = x := by
  refine Cx.Hom.h_id (C := A.cx) (A.restrict (ContinuousMonoidHom.id G)) ?_ x
  intro y
  apply Subtype.ext
  funext t
  exact congrArg y.1 (Row.map_id t)

theorem resH_comp (r : J →ₜ* G) (s : K →ₜ* J) (x : A.H i) :
    (A.res r).resH s i (A.resH r i x) = A.resH (r.comp s) i x := by
  refine Cx.Hom.h_comp (A.restrict r) ((A.res r).restrict s) (A.restrict (r.comp s)) ?_ x
  intro y
  apply Subtype.ext
  funext t
  exact congrArg y.1 (Row.map_map s r t)

end OAI.GroupTheory.Langlands.GC.GMod
