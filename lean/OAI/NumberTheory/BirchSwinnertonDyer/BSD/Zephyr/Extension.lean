module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Ballot

/-!
# Inverse on reduced sheaves: right Kan extension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

variable {P Q : Probe.{0}}

@[ext]
structure Family (F : P.C ⥤ Q.C) (X : P.Pre) (T : Q.C) where
  atMap {U} (a : F.obj U ⟶ T) : X U
  stable {U V} (f : V ⟶ U) (a : F.obj U ⟶ T) :
    X.res f (atMap a) = atMap (F.map f ≫ a)

/-- Coherent families. -/
abbrev extend (F : P.C ⥤ Q.C) (X : P.Pre) : Q.Pre where
  val := Family F X
  res d x := {
    atMap a := x.atMap (a ≫ d)
    stable f a := by rw [x.stable, Category.assoc] }
  res_id _ := Family.ext (by simp)
  res_comp _ _ _ := Family.ext (by simp)

def counit (F : P.C ⥤ Q.C) (X : P.Pre) : (down F (extend F X)).Hom X where
  app x := x.atMap (𝟙 _)
  natural f x := by
    change X.res f (x.atMap _) = x.atMap (𝟙 _ ≫ _)
    rw [x.stable, Category.comp_id, Category.id_comp]

variable {F : P.C ⥤ Q.C} {X : P.Pre} {U V : P.C} {R S T : Q.C}

lemma family (hx : X.IsSheaf)
    (p : ∀ U, (F.obj U ⟶ T) → X U → Prop)
    (stable : ∀ U a x, p U a x → ∀ V (f : V ⟶ U), p V (F.map f ≫ a) (X.res f x))
    (single : ∀ U a x y, p U a x → p U a y → x = y)
    (parts : ∀ U (a : F.obj U ⟶ T), Loc (U := U) (fun f => ∃ x, p _ (F.map f ≫ a) x)) :
    ∃ y : Family F X T, ∀ U a x, p U a x → y.atMap a = x := by
  have at_a U (a : F.obj U ⟶ T) :=
    hx.glue (U := U) (fun f => p _ (F.map f ≫ a))
      (fun f x h _ g => by rw [Functor.map_comp, Category.assoc]; exact stable _ _ _ h _ g)
      (fun _ => single _ _) (parts U a)
  choose y hy using at_a
  refine ⟨⟨y _, ?_⟩, ?_⟩
  · intro U V f a
    refine hx.sep ((parts V (F.map f ≫ a)).mono ?_)
    rintro W g ⟨x, h⟩
    rw [hy _ _ _ _ h, ← X.res_comp, hy U a _ x]
    simpa using h
  · intro U a x h
    have := hy U a (𝟙 _) x (by simpa using h)
    simpa using this

namespace Way
variable (b : Way F)
include b

lemma extend_sheaf (hx : X.IsSheaf) : (extend F X).IsSheaf where
  sep {T} {x y} h := by
    apply Family.ext
    funext U a
    refine hx.sep ((b.loc_down (h.res a)).mono ?_)
    intro V f e
    rw [x.stable, y.stable]
    have z := congrArg (·.atMap (𝟙 _)) e
    change x.atMap (𝟙 _ ≫ _) = y.atMap (𝟙 _ ≫ _) at z
    simpa using z
  glue {T} p stable single parts := by
    let q U a x := ∃ z : Family F X (F.obj U), p a z ∧ z.atMap (𝟙 _) = x
    obtain ⟨y, hy⟩ := family hx q
      (by
        rintro U a x ⟨z, h, rfl⟩ V f
        refine ⟨_, stable _ _ h (F.map f), ?_⟩
        change z.atMap (𝟙 _ ≫ _) = _
        rw [z.stable, Category.comp_id, Category.id_comp])
      (by
        rintro U a _ _ ⟨x, j, rfl⟩ ⟨y, k, rfl⟩
        rw [single _ _ _ j k])
      (fun _ a => (b.loc_down (parts.res a)).mono
        (by rintro _ _ ⟨x, h⟩; exact ⟨_, x, h, rfl⟩))
    refine ⟨y, fun d z h => Family.ext ?_⟩
    funext U a
    exact hy _ _ _ ⟨_, stable _ _ h a, by
      change z.atMap (𝟙 _ ≫ _) = _
      rw [Category.id_comp]⟩

variable (G : Glow P)

lemma counit_bijective (U : P.C) :
    Function.Bijective ((counit F G.toPre).app (U := U)) := by
  constructor
  · intro x y e
    apply Family.ext
    funext V a
    refine G.sheaf.sep ((b.loc_lift a).mono ?_)
    rintro W f ⟨g, h⟩
    change x.atMap (𝟙 _) = y.atMap (𝟙 _) at e
    rw [x.stable, y.stable, h, ← Category.comp_id (F.map g), ← x.stable, ← y.stable, e]
  · intro x
    obtain ⟨y, hy⟩ := family (F := F) G.sheaf
      (fun _ a z => ∃ f, F.map f = a ∧ G.res f x = z)
      (by
        rintro V a z ⟨f, rfl, rfl⟩ W g
        exact ⟨g ≫ f, F.map_comp .., G.res_comp ..⟩)
      (by
        rintro V a _ _ ⟨f, rfl, rfl⟩ ⟨g, e, rfl⟩
        refine G.sheaf.sep ((b.loc_detect e).mono ?_)
        intro W k h
        rw [← G.res_comp, ← G.res_comp]
        rcases h with d|⟨i, j⟩
        · rw [d]
        · rw [G.res_silent i, G.res_silent j])
      (fun _ a => (b.loc_lift a).mono (by
        rintro W f ⟨g, e⟩
        exact ⟨_, g, e.symm, rfl⟩))
    exact ⟨y, hy _ _ _ ⟨𝟙 _, F.map_id _, G.res_id x⟩⟩

lemma unique_family (h : Q.k.quiet T) : Nonempty (Unique (Family F G.toPre T)) := by
  refine ⟨⟨⟨⟨fun _ => G.base _, fun _ _ => G.res_base _⟩⟩, fun x => Family.ext ?_⟩⟩
  funext U a
  have e : F.map (hush U U) ≫ a = a :=
    b.unique _ _ (Q.k.silent_tgt _ h) (Q.k.silent_tgt _ h)
  change x.atMap a = G.base U
  rw [← e, ← x.stable, G.res_silent (silent_hush ..)]

def extended (b : Way F) (G : Glow P) : Glow Q :=
  ⟨extend F G.toPre, b.extend_sheaf G.sheaf, fun _ => b.unique_family G⟩

def restrict (b : Way F) (H : Glow Q) : Glow P :=
  ⟨down F H.toPre, b.sheaf H.sheaf, fun _ h => H.red _ (b.quiet_obj h)⟩

end Way

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
