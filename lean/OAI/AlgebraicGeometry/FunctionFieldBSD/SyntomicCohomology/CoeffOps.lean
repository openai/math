module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Coeff

/-! # Operations on coefficient systems -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}


namespace Coeff
variable {F G H : Coeff p π}

abbrev prod (F G : Coeff p π) : Coeff p π where
  obj X := .of (F.obj X × G.obj X)
  map f := (F.map f).prodMap (G.map f)
  id _ _ := Prod.ext (F.id ..) (G.id ..)
  comp _ _ _ := Prod.ext (F.comp ..) (G.comp ..)

namespace Hom

@[ext] lemma ext {f g : F.Hom G} (h : f.app = g.app) : f = g := by
  cases f; cases g; cases h; rfl

abbrev id (F : Coeff p π) : F.Hom F where
  app _ := .id _
  natural _ _ := rfl

abbrev comp (g : G.Hom H) (f : F.Hom G) : F.Hom H where
  app X := (g.app X).comp (f.app X)
  natural _ _ := by rw [AddMonoidHom.comp_apply, g.natural, f.natural]; rfl

abbrev pair (f : F.Hom G) (g : F.Hom H) : F.Hom (G.prod H) where
  app X := (f.app X).prod (g.app X)
  natural _ _ := Prod.ext (f.natural ..) (g.natural ..)

abbrev fst (F G : Coeff p π) : (F.prod G).Hom F where
  app _ := .fst ..
  natural _ _ := rfl

abbrev snd (F G : Coeff p π) : (F.prod G).Hom G where
  app _ := .snd ..
  natural _ _ := rfl

instance : Zero (F.Hom G) := ⟨⟨fun _ => 0, fun _ _ => map_zero _⟩⟩

instance : Add (F.Hom G) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ => by simp [f.natural, g.natural]⟩⟩
instance : Neg (F.Hom G) :=
  ⟨fun f => ⟨-f.app, fun _ _ => by simp [f.natural]⟩⟩
instance : Sub (F.Hom G) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ => by simp [f.natural, g.natural]⟩⟩
instance : SMul ℕ (F.Hom G) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by simp [f.natural]⟩⟩
instance : SMul ℤ (F.Hom G) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by simp [f.natural]⟩⟩

instance : AddCommGroup (F.Hom G) :=
  Function.Injective.addCommGroup app (fun _ _ => ext) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable (f : F.Hom G)

/-- The map on kernels induced by a morphism of probes. -/
abbrev mapKer {X Y : Probe p π} (u : X.Map Y) :
    (f.app X).ker →+ (f.app Y).ker where
  toFun x := ⟨F.map u x.val, by
    rw [AddMonoidHom.mem_ker, ← f.natural, AddMonoidHom.mem_ker.mp x.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (F.map u))
  map_add' x y := Subtype.ext (map_add (F.map u) x.val y.val)

abbrev ker : Coeff p π where
  obj X := .of (f.app X).ker
  map u := f.mapKer u
  id X x := Subtype.ext (F.id X x.val)
  comp u v x := Subtype.ext (F.comp u v x.val)

abbrev into : f.ker.Hom F where
  app X := (f.app X).ker.subtype
  natural _ _ := rfl

abbrev toKer (u : H.Hom F) (z : ∀ X x, f.app X (u.app X x) = 0) : H.Hom f.ker where
  app X := (u.app X).codRestrict _ (z X)
  natural _ _ := Subtype.ext (u.natural ..)

end Hom

open Function

abbrev Triple {A B C : Type*} [Zero C] (f : A → B) (g : B → C) : Prop :=
  Injective f ∧ Exact f g ∧ Surjective g

variable [Fact p.Prime] [EtIntegralBC.{0}] {L : CoordBase p π}

lemma Valid.ext (i : F.Valid L) (j : H.Valid L) (u : F.Hom G) (v : G.Hom H)
    (h : ∀ Y, Triple (u.app Y) (v.app Y)) :
    G.Valid L :=
  fun {_ _ _} X => EtPre.valid_ext (i X) (j X) (G.restricts X)
    (fun _ => u.app _) (fun _ => v.app _) (fun _ => u.app _) (fun _ => v.app _)
    (fun _ _ _ _ => u.natural ..) (fun _ _ _ _ => v.natural ..)
    (fun _ => (h _).2.1) (fun _ => (h _).2.1) (fun _ => (h _).1) (fun _ => (h _).2.2)

lemma Valid.prod (i : F.Valid L) (j : G.Valid L) : (F.prod G).Valid L := by
  apply i.ext j (.pair (.id _) 0) (.snd ..)
  intro Y
  refine ⟨fun _ _ => congrArg Prod.fst, fun x => ⟨fun e => ⟨x.1,Prod.ext rfl e.symm⟩, ?_⟩,
    fun y => ⟨(0,y),rfl⟩⟩
  rintro ⟨_,rfl⟩; rfl

lemma Valid.ker (i : F.Valid L) (j : G.Valid L) (f : F.Hom G) : f.ker.Valid L := by
  intro S _ r X
  let D := (f.ab X i j).kernel
  let lift (U) : (f.ker.pre X).obj U →+ D.Sec U.chart :=
    { toFun := fun a => D.sheets.mkSec (fun _ t => f.ker.map (X.germ U t) a)
        (((F.pre X).sec (i X) U a.val).good)
      map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add ..)
      map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _) }
  have bij (U) : Bijective (lift U) := by
    refine ⟨fun a b e => Subtype.ext ((i X).ext fun x t => congrArg (fun s => (s.app x t).val) e),
      fun s => ?_⟩
    obtain ⟨a,ha⟩ := ((i X).good_iff (fun x t => (s.app x t).val)).mp s.good
    refine ⟨⟨a,(j X).ext fun x t => ?_⟩,Sheets.Hom.ext (funext fun _ => funext fun _ =>
      Subtype.ext (ha ..))⟩
    rw [map_zero]
    dsimp only [pre] at ha ⊢
    rw [f.natural, ha]
    exact (s.app x t).property
  exact (EtPre.valid_of_equiv D (fun _ => .refl _) (fun U => .ofBijective _ (bij U))
    (fun _ _ _ _ => rfl)).choose

end Coeff
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
