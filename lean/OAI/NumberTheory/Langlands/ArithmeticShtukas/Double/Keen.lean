module

public import OAI.NumberTheory.Langlands.LatticeModifications.DoublePoint
public import OAI.NumberTheory.Langlands.AF.Pairs
public import OAI.NumberTheory.Langlands.AcToCategory

/-!
# Pairing the coefficient arrows of a positive roll

Constructs the common lift of two readings which pair under a yoke.
The live scope on the lifted roll is trimmed to where the yoke gives
the joint reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
open CategoryTheory DG LatticeModifications Emission Signal
open scoped Ac

variable {A B : Ac}

/-- Viewer for coefficient functors (also the `showAF` formula in Beacon). -/
@[instance_reducible]
def view (F : AF A B) : A ⥤ B where
  obj := F.obj
  map := F.map
  map_id := F.map_aid
  map_comp := F.map_seq

def viewIso {F G : AF A B} (e : AI F G) : view F ≅ view G :=
  NatIso.ofComponents
    (fun X => ⟨(e.app X).hom,(e.app X).inv,(e.app X).hom_inv,(e.app X).inv_hom⟩)
    (fun f => e.natural f)

namespace Keen
variable {G H : Graph} {T : Type} [SmallCategory T] {S : Signal G H}
  {C D : Ac.{0}} {E : AF C D} {X : Roll G T C} {Y : Roll H T D}
  (y : S.Yoke (X.post (view E)) Y)

def blade {a b} (e : H.edge (S.v a) (S.v b)) (t) (p : X.live a t) (q : Y.live (S.v a) t)
    (r : X.live b t) (s : Y.live (S.v b) t) :
    Mor (E (X.obj a t)) (E (X.obj b t)) :=
  (y.iso a t p q).hom ≫ Y.stroke e t ≫ (y.iso b t r s).inv

/-- New roll, within a candidate witness coefficient category. -/
def keen {W : Ac.{0}} (F : AF C W) (a b)
    (f : ∀ t, Mor (F (X.obj a t)) (F (X.obj b t))) :
    Roll (Plus a b) T W :=
  plusRoll ((X.post (view F)).trim (fun i => Y.live (S.v i))) a b f

/- Transfer the yoke given a lift of the candidate blade arrow. -/
set_option backward.isDefEq.respectTransparency false in
theorem transfer {W : Ac.{0}} (F : AF C W) (a b)
    (f : ∀ t, Mor (F (X.obj a t)) (F (X.obj b t)))
    (e : H.edge (S.v a) (S.v b))
    (L : AF W D) (i : AI (F.seq L) E)
    (h : ∀ t p q r s, L.map (f t) ≫ₐ (i.app (X.obj b t)).hom =
      (i.app (X.obj a t)).hom ≫ₐ blade y e t p q r s) :
    Nonempty ((S.plus a b e).Yoke
      ((keen (X := X) (Y := Y) (S := S) F a b f).post (view L)) Y) := by
  let m := X.matchPost (viewIso i).symm
  refine ⟨Yoke.plus (y.restrictLeft
    { live := fun h => h.1
      iso := fun a t h => m.iso a t h.1
      test := fun a _ _ f h k => m.test a f h.1 k.1
      edge := fun d t h k => m.edge d t h.1 k.1 }) ?_⟩
  intro t p q r s
  rw [← cancel_mono (y.iso b t r.1 s).inv]
  simp only [Yoke.restrictLeft, Iso.trans_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  exact h t p.1 q r.1 s

variable [Abel D] [Measured D] (P : AF.Pairs E E)

theorem joined {a b} (F : P.Factor)
    (e e' : H.edge (S.v a) (S.v b))
    (h : ∀ t p q r s, P.rel (blade y e t p q r s) (blade y e' t p q r s)) :
    ∃ f : ∀ t, Mor (F.base (X.obj a t)) (F.base (X.obj b t)),
    let Z := keen (X := X) (Y := Y) (S := S) F.base a b f
    Nonempty ((S.plus a b e).Yoke (Z.post (view F.left)) Y) ∧
    Nonempty ((S.plus a b e').Yoke (Z.post (view F.right)) Y) := by
  have k := fun t p q r s => F.lift (h t p q r s)
  choose! f hl hr using k
  exact ⟨f, transfer y _ _ _ _ _ _ F.cmpL hl, transfer y _ _ _ _ _ _ F.cmpR hr⟩

end Keen
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
