module
public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Aug

/-!
Span and loop shapes (joists).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open BSD.Plate.Dia

/-- A joist has source and some targets, arrows plus and minus.
Span (targets indexed by Bool) and loop (Unit). -/
structure Joist where
  I : Type
  [finite : Finite I]
  p : I
  n : I

attribute [instance] Joist.finite

namespace Joist

variable (J : Joist)

inductive Obj
| src
| tgt (i : J.I)

instance : Finite J.Obj := Finite.of_surjective
  (fun x : Unit ⊕ J.I => Sum.elim (fun _ => Obj.src) Obj.tgt x) (by
    rintro (_ | i); exact ⟨.inl (),rfl⟩; exact ⟨.inr i,rfl⟩)

inductive Arrow : J.Obj → J.Obj → Type
| id (x) : Arrow x x
| plus : Arrow .src (.tgt J.p)
| minus : Arrow .src (.tgt J.n)

variable {J}

def Arrow.comp {x y z} : J.Arrow x y → J.Arrow y z → J.Arrow x z
  | .id _, f => f
  | .plus, .id _ => .plus
  | .minus, .id _ => .minus

instance : Category J.Obj where
  Hom := J.Arrow
  id := Arrow.id
  comp := Arrow.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

variable (J)

abbrev src := Obj.src (J := J)
abbrev tgt := Obj.tgt (J := J)
abbrev pos := J.tgt J.p
abbrev neg := J.tgt J.n
abbrev plus : J.src ⟶ J.pos := Arrow.plus
abbrev minus : J.src ⟶ J.neg := Arrow.minus


@[instance_reducible]
def dia : Dia J.Obj where
  shape := .many J.Obj fun | .src => 1 | .tgt _ => 0
  X := id
  δ
    | .src => Word.single ⟨_,J.plus⟩ - Word.single ⟨_,J.minus⟩
    | .tgt _ => 0
  δ_deg
    | .src => .sub (.single rfl) (.single rfl)
    | .tgt _ => .zero
  δδ := by
    funext i
    cases i
    · change (0 : Word _) - 0 = 0
      rw [sub_self]
    · rfl

def coda : J.dia.Coda 0 :=
  .quick
    (fun | .src => 0 | .tgt _ => Word.single ⟨(),𝟙 _⟩)
    (fun | .src => .zero | .tgt _ => .single rfl)
    (by
      rw [show click.δ = 0 from rfl, DMat.seq_zero, smul_zero]
      funext i
      cases i
      · exact sub_self (Word.single (⟨(),𝟙 _⟩ : Σ i, Discrete.mk () ⟶ click.X i))
      · rfl)

def ping : J.dia.Hom (of J.src) 1 :=
  .quick
    (fun | .src => Word.single ⟨(),𝟙 _⟩ | .tgt _ => 0)
    (fun | .src => .single rfl | .tgt _ => .zero)
    (by
      rw [show (of J.src).δ = 0 from rfl, DMat.seq_zero, smul_zero]
      funext i
      cases i
      · exact sub_self (0 : Word _)
      · rfl)


variable {C : Type*} [Category* C]

@[instance_reducible]
def arr (W : C) (U : J.I → C) (p : W ⟶ U J.p) (n : W ⟶ U J.n) : J.Obj ⥤ C where
  obj
    | .src => W
    | .tgt i => U i
  map
    | Arrow.id _ => 𝟙 _
    | Arrow.plus => p
    | Arrow.minus => n
  map_id _ := rfl
  map_comp f g := by
    cases f
    · exact (Category.id_comp _).symm
    · cases g; exact (Category.comp_id _).symm
    · cases g; exact (Category.comp_id _).symm

variable {J}

abbrev cst (J : Joist) (X : C) := (Functor.const J.Obj).obj X

@[instance_reducible]
def legs {F G : J.Obj ⥤ C} (w : F.obj J.src ⟶ G.obj J.src)
    (u : ∀ i, F.obj (J.tgt i) ⟶ G.obj (J.tgt i))
    (p : F.map J.plus ≫ u J.p = w ≫ G.map J.plus)
    (n : F.map J.minus ≫ u J.n = w ≫ G.map J.minus) : F ⟶ G where
  app
    | .src => w
    | .tgt i => u i
  naturality x y f := by
    cases f
    · change F.map (𝟙 _) ≫ _ = _ ≫ G.map (𝟙 _)
      simp
    · exact p
    · exact n

abbrev run (F : J.Obj ⥤ C) := J.dia.map F

variable {F G : J.Obj ⥤ C}

theorem δ_src (F : J.Obj ⥤ C) : (run F).δ J.src =
    Word.single ⟨J.pos,F.map J.plus⟩ - Word.single ⟨J.neg,F.map J.minus⟩ := rfl


theorem δ_tgt (F : J.Obj ⥤ C) (i) : (run F).δ (J.tgt i) = 0 := rfl

abbrev send {X : C} (u : F ⟶ J.cst X) : run F ⟶ᵈ of X :=
  J.coda.send u

theorem send_src {X : C} (u : F ⟶ J.cst X) : (send u).mat J.src = 0 := rfl

theorem send_tgt {X : C} (u : F ⟶ J.cst X) (i) : (send u).mat (J.tgt i) =
    Word.single ⟨(),u.app (J.tgt i)⟩ := by
  rw [send,Coda.send_mat, show J.coda.val (J.tgt i) = 1 from rfl, one_smul]
  rfl

abbrev peek (F : J.Obj ⥤ C) : (run F).Hom (of (F.obj J.src)) 1 :=
  J.ping.map F

theorem peek_src (F : J.Obj ⥤ C) : (peek F).mat J.src =
    Word.single ⟨(),𝟙 _⟩ := by
  change Word.single (⟨(),F.map (𝟙 J.src)⟩ : Σ i, _ ⟶ (of (F.obj J.src)).X i) = _
  rw [F.map_id]
  rfl

theorem peek_tgt (F : J.Obj ⥤ C) (i) : (peek F).mat (J.tgt i) = 0 := rfl

theorem peek_natural (η : F ⟶ G) :
    peek F ≫ᵈ ofHom (η.app J.src) = (peek G).pre (J.dia.nat η) :=
  naturality J.ping η

/-! ### Spring -/

abbrev spring : Joist := { I := Unit, p := (), n := () }

abbrev loop {X Y : C} (p n : X ⟶ Y) :=
  spring.arr X (fun _ => Y) p n


def swing : spring.dia.Intro (-1) :=
  .ofWord (Word.single spring.src) (.single rfl) (sub_self (Word.single spring.pos))

def land (F : J.Obj ⥤ C) (i) : of (F.obj (J.tgt i)) ⟶ᵈ run F :=
  .quick
    (fun _ => Word.single ⟨J.tgt i, 𝟙 _⟩)
    (fun _ => .single rfl)
    (by rw [sg_zero,one_smul]; rfl)

@[instance_reducible]
def toss {X Y : C} (f : X ⟶ Y) : spring.cst X ⟶ loop f f :=
  legs (𝟙 X) (fun _ => f) rfl rfl

@[instance_reducible]
def settle {X Y : C} (f : X ⟶ Y) : loop f f ⟶ spring.cst Y :=
  legs f (fun _ => 𝟙 Y) rfl rfl

abbrev tossIn {X Y : C} (f : X ⟶ Y) : (of X).Hom (run (loop f f)) (-1) :=
  swing.atObj X ≫ᵈ spring.dia.nat (toss f)

theorem spring_id {X Y : C} (f : X ⟶ Y) :
    ((peek (loop f f)).seq (tossIn f)).rez 0 (by decide) +
      send (settle f) ≫ᵈ land (loop f f) () = (run (loop f f)).id := by
  apply Hom.ext; funext i
  cases i with
  | src =>
      let e : Σ j, X ⟶ (run (loop f f)).X j := ⟨spring.src, 𝟙 X ≫ 𝟙 X ≫ 𝟙 X⟩
      change Word.single e + 0 = Word.single ⟨spring.src, 𝟙 X⟩
      simp [e]
  | tgt i =>
      let e : Σ j, Y ⟶ (run (loop f f)).X j := ⟨spring.pos, (𝟙 Y ≫ 𝟙 Y) ≫ 𝟙 Y⟩
      change 0 + Word.single e = Word.single ⟨spring.pos, 𝟙 Y⟩
      simp [e]


@[instance_reducible]
def fold (J : Joist) : J.Obj ⥤ spring.Obj :=
  J.arr spring.src (fun _ => spring.pos) spring.plus spring.minus

@[instance_reducible]
def close (J : Joist) : run J.fold ⟶ᵈ spring.dia :=
  .quick
    (fun i => Word.single ⟨J.fold.obj i, 𝟙 _⟩)
    (fun | .src => .single rfl | .tgt _ => .single rfl)
    (by
      rw [sg_zero, one_smul]
      funext i; cases i <;> rfl)

theorem fetch_close (J : Joist) :
    spring.coda.fetch J.close = J.coda.tag J.fold :=
  Coda.ext _ _ (fun | .src => rfl | .tgt _ => rfl)

/-! ### Span -/

abbrev fork : Joist := { I := Bool, p := true, n := false }

abbrev span {X Y Z : C} (p : X ⟶ Y) (n : X ⟶ Z) :=
  fork.arr X (fun | true => Y | false => Z) p n

@[instance_reducible]
def triple {F G : fork.Obj ⥤ C} (w : F.obj fork.src ⟶ G.obj fork.src)
    (u : F.obj fork.pos ⟶ G.obj fork.pos) (v : F.obj fork.neg ⟶ G.obj fork.neg)
    (p : F.map fork.plus ≫ u = w ≫ G.map fork.plus)
    (n : F.map fork.minus ≫ v = w ≫ G.map fork.minus) : F ⟶ G :=
  legs w (fun | true => u | false => v) p n


@[instance_reducible]
def whole {F : fork.Obj ⥤ C} {X : C}
    (u : F.obj fork.pos ⟶ X) (v : F.obj fork.neg ⟶ X)
    (sq : F.map fork.plus ≫ u = F.map fork.minus ≫ v) : F ⟶ fork.cst X :=
  triple (F.map fork.plus ≫ u) u v
    (Category.comp_id _).symm (sq.symm.trans (Category.comp_id _).symm)

theorem sq {F : fork.Obj ⥤ C} {X : C} (η : F ⟶ fork.cst X) :
    F.map fork.plus ≫ η.app fork.pos = F.map fork.minus ≫ η.app fork.neg :=
  (η.naturality _).trans (η.naturality fork.minus).symm

theorem both {F : fork.Obj ⥤ C} {X : C} {η η' : F ⟶ fork.cst X}
    (p : η.app fork.pos = η'.app fork.pos)
    (n : η.app fork.neg = η'.app fork.neg) : η = η' := by
  have h (g : F ⟶ fork.cst X) : g.app fork.src = F.map fork.plus ≫ g.app fork.pos :=
    (Category.comp_id _).symm.trans (g.naturality fork.plus).symm
  ext x; cases x with
  | src => exact (h _).trans ((congrArg _ p).trans (h _).symm)
  | tgt i => cases i; exact n; exact p

end Joist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
