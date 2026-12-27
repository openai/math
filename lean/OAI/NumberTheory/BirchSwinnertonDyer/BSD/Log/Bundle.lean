module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Scope

/-!
# Bundles of projectives with supports

A VPBundle assembles VP objects on all families in a scope, with strict
compatibility on reindexing or enlarging supports. It is given by the
pointwise idempotents and a predicate for permitted presentations in
families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory

variable {R A X : Type*} [Ring R]

structure VPBundle (G : Scope X) (live : X → Set A) (L : Plot R) (M : Support A R) where
  raw : ∀ {x}, G.Good x → Raw R
  over : ∀ {x} (hx : G.Good x), (raw hx).over (M (live x))
  Rep : ∀ {ι : Type} {b : Budget ι} {x} (hx : G.Fam b x),
    (∀ i, Presentation (raw (G.good hx i))) → Prop
  has : ∀ {ι : Type} {b : Budget ι} {x} (hx : G.Fam b x), ∃ p, Rep hx p
  supported : ∀ {ι : Type} {b : Budget ι} {x} {hx : G.Fam b x} {p}, Rep hx p →
    ∀ i, (p i).over (M (live (x i)))
  compare : ∀ {ι : Type} {b : Budget ι} {x} {hx : G.Fam b x} {p q},
    Rep hx p → Rep hx q → L.Good b (present p q (fun _ => 𝟙 _))
  rep_pull : ∀ {ι κ : Type} {b : Budget ι} {x} {hx : G.Fam b x} {p}, Rep hx p →
    ∀ (f : κ → ι) {c} (hf : (b.comp f).Le c),
    Rep (G.reindex hx f hf) (fun j => p (f j))

namespace VPBundle

variable {G : Scope X} {live : X → Set A} {L : Plot R} {M : Support A R}
variable (B : VPBundle G live L M)
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A} {x : ι → X}

/-- Evaluate the bundle with specified ambient supports. -/
@[instance_reducible]
def obj (hx : G.Fits live b Ω x) : VP L b (fun i => M (Ω i)) where
  raw i := B.raw (hx.good i)
  over i a j := M.mono (hx.span i) (B.over (hx.good i) a j)
  license f _ hf := B.Rep (G.reindex hx.fam f hf)
  has := B.has hx.fam
  supported hp j :=
    ⟨Proj.Hom.overMono (M.mono (hx.span _)) (B.supported hp j).1,
     Proj.Hom.overMono (M.mono (hx.span _)) (B.supported hp j).2⟩
  compare hp hq := B.compare hp hq
  license_pull hp f _ hf := B.rep_pull hp f hf

lemma obj_raw (hx : G.Fits live b Ω x) (i) :
    (B.obj hx).raw i = B.raw (hx.good i) := rfl

lemma obj_licensed (hx : G.Fits live b Ω x) :
    (B.obj hx).Licensed = B.Rep hx.fam := rfl

lemma obj_reparam (hx : G.Fits live b Ω x) {κ} (f : κ → ι) {c} (hf : (b.comp f).Le c) :
    (VP.reparam f hf).obj (B.obj hx) = B.obj (hx.reindex f hf) := rfl

lemma obj_enlarge (hx : G.Fits live b Ω x) {Ω'} (h : Ω ≤ Ω') :
    (VP.enlarge (fun i => M.mono (h i))).obj (B.obj hx) = B.obj (hx.enlarge h) := rfl

/-- Pull back a bundle. The support ring assigned to each point
can become larger in the new bundle. -/
@[instance_reducible]
def pull {Y A' : Type*} {G' : Scope Y} {live' : Y → Set A'} {M' : Support A' R}
    (f : Y → X) (hf : G'.Sub (G.comap f))
    (h : ∀ y, G'.Good y → M (live (f y)) ≤ M' (live' y)) :
    VPBundle G' live' L M' where
  raw hy := B.raw (hf.good hy)
  over hy i j := h _ hy (B.over (hf.good hy) i j)
  Rep hy := B.Rep (hf.fam hy)
  has hy := B.has (hf.fam hy)
  supported {_ _ _ hy} _ hp i :=
    ⟨Proj.Hom.overMono (h _ (G'.good hy i)) (B.supported hp i).1,
     Proj.Hom.overMono (h _ (G'.good hy i)) (B.supported hp i).2⟩
  compare hp hq := B.compare hp hq
  rep_pull hp g _ hg := B.rep_pull hp g hg

/-- Restrict to a sub-scope. -/
@[instance_reducible]
def restrict {H : Scope X} (h : H.Sub G) : VPBundle H live L M :=
  B.pull (fun x => x) h (fun _ _ => le_rfl)

/-- Concrete bundle (the tautological presentation works on all families). -/
@[instance_reducible]
def concrete (raw : ∀ {x}, G.Good x → Raw R)
    (over : ∀ {x} (hx : G.Good x), (raw hx).over (M (live x)))
    (good : ∀ {ι : Type} {b : Budget ι} {x} (hx : G.Fam b x),
      L.Good b (VP.pmatrix fun i => raw (G.good hx i))) : VPBundle G live L M where
  raw := raw
  over := over
  Rep _ p := p = fun _ => Presentation.taut _
  has _ := ⟨_, rfl⟩
  supported := by
    rintro ι b x hx _ rfl i
    exact (Presentation.taut_over ..).mpr (over _)
  compare := by
    rintro ι b x hx _ _ rfl rfl
    rw [present_taut]
    exact good hx
  rep_pull := by
    rintro _ _ _ _ _ _ rfl _ _ _
    rfl

end VPBundle

/-! ## Morphisms -/

namespace VP

variable {ι : Type} {L : Plot R} {b : Budget ι} {S : ι → Subring R}
variable (X Y : VP L b S)

/-- Pointwise raw morphisms give a morphism of objects of VP. -/
def Lifts (f : ∀ i, X.raw i ⟶ Y.raw i) : Prop :=
  ∃ F : X ⟶ Y, ∀ i, F.raw i = f i

variable {X Y} {f : ∀ i, X.raw i ⟶ Y.raw i}

lemma Hom.lifts (F : X ⟶ Y) : Lifts X Y F.raw := ⟨F, fun _ => rfl⟩

lemma lifts_iff :
    Lifts X Y f ↔ (∀ i, (f i).over (S i)) ∧ Good X Y f := by
  constructor
  · rintro ⟨F, hf⟩
    rw [← funext hf]
    exact ⟨F.over, F.good⟩
  · exact fun h => Hom.lifts ⟨f, h.1, h.2⟩

/-- The lifted morphism. -/
def Lifts.hom (h : Lifts X Y f) : X ⟶ Y :=
  ⟨f, (lifts_iff.mp h).1, (lifts_iff.mp h).2⟩

@[simp] lemma Lifts.raw_hom (h : Lifts X Y f) : h.hom.raw = f := rfl

/-- Lift with specified property. -/
def LiftWith (X Y : VP L b S) (f : ∀ i, X.raw i ⟶ Y.raw i)
    (P : (X ⟶ Y) → Prop) : Prop :=
  ∃ F : X ⟶ Y, (∀ i, F.raw i = f i) ∧ P F

variable {P : (X ⟶ Y) → Prop}

lemma Hom.liftWith (F : X ⟶ Y) (h : P F) : LiftWith X Y F.raw P :=
  ⟨F, fun _ => rfl, h⟩

lemma LiftWith.lifts (h : LiftWith X Y f P) : Lifts X Y f :=
  Exists.imp (fun _ h' => h'.1) h

def LiftWith.hom (h : LiftWith X Y f P) : X ⟶ Y := h.lifts.hom

@[simp] lemma LiftWith.raw_hom (h : LiftWith X Y f P) : h.hom.raw = f := rfl

lemma LiftWith.prop (h : LiftWith X Y f P) : P h.hom := by
  suffices ∀ F : X ⟶ Y, (∀ i, F.raw i = f i) → P F → P h.hom by
    exact Exists.elim h (fun F hF => this F hF.1 hF.2)
  intro F hf hF
  rwa [← show F = h.hom from Hom.ext hf]

lemma liftWith_iff (h : Lifts X Y f) : LiftWith X Y f P ↔ P h.hom :=
  ⟨fun h => h.prop, fun h' => ⟨_, fun _ => rfl, h'⟩⟩

end VP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
