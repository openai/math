module

public import OAI.NumberTheory.BSD.C04.RF.Strong
public import OAI.NumberTheory.BSD.C03.Strong.Equivalence
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Lifting restriction families, e.g. when trimming

Suppose the functor on coherent objects is an equivalence.
Then can lift diagrams and their morphisms, and (assuming
`RFProps`) the restriction stage functor is an equivalence too.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Map

variable {A B : AC} {F : Map A B}

section Diagrams

variable {I : Type} {E : I → I → Type}
variable {X Y : BDiag A E} {x y : BDiag B E}

namespace DLink

variable [F.C.Faithful]

theorem relHom.eq_iff {l : F.DLink X x} {m : F.DLink Y y}
    {f g : X ⟶ᴰ Y} {f' g' : x ⟶ᴰ y} (h : l.relHom m f f') (k : l.relHom m g g') :
    f' = g' ↔ f = g := by
  refine ⟨?_, h.congr_eq k⟩
  rintro rfl
  exact BDiag.Hom.ext fun i => Bundle.Hom.ext (((h i).obj.eq_iff (k i).obj).mp rfl)

theorem injective_map (l : F.DLink X x) (m : F.DLink Y y) :
    Injective (l.map m) :=
  fun _ _ => ((l.rel_map m _).eq_iff (l.rel_map m _)).mp

theorem reflect_natural {l : F.DLink X x} {m : F.DLink Y y} (g : x ⟶ᴰ y)
    {f : ∀ i, X.obj i ⟶ᵦ Y.obj i}
    (h : ∀ i, (l.app i).relHom (m.app i) (f i) (g.app i))
    {i j} (e : E i j) :
    f j ∘ᵦ X.map e = Y.map e ∘ᵦ f i :=
  Bundle.Hom.ext ((((h j).obj.comp (l.arrow e).obj).eq_iff
    ((m.arrow e).obj.comp (h i).obj)).mp (g.obj_natural e))

variable [F.C.Full]
variable (l : F.DLink X x) (m : F.DLink Y y)

theorem exists_relHom (g : x ⟶ᴰ y) : ∃ f, l.relHom m f g := by
  choose f h using fun i => (l.app i).exists_relHom (m.app i) (g.app i)
  exact ⟨⟨f, reflect_natural g h⟩, h⟩

theorem exists_relIso (d : x ≅ᴰ y) : ∃ e, l.relIso m e d := by
  choose f h using fun i => (l.app i).exists_relIso (m.app i) (d.app i)
  exact ⟨⟨f, reflect_natural d.hom (fun i => (h i).hom)⟩, h⟩

theorem surjective_map : Surjective (l.map m) :=
  fun g => (l.exists_relHom m g).imp fun _ h => h.eq

end DLink

variable [F.C.Full]

/-- Lift a diagram given lifts at vertices. -/
@[implicit_reducible]
def liftDiag (x : BDiag B E) (obj : I → A.Bundle)
    (l : ∀ i, F.Link (obj i) (x.obj i)) : BDiag A E where
  obj
  map {i j} e := ((l i).exists_relHom (l j) (x.map e)).choose

@[implicit_reducible]
def liftDLink (x : BDiag B E) (obj : I → A.Bundle)
    (l : ∀ i, F.Link (obj i) (x.obj i)) :
    F.DLink (liftDiag x obj l) x where
  app := l
  arrow {i j} e := ((l i).exists_relHom (l j) (x.map e)).choose_spec

variable (F)

theorem exists_diag [F.C.Faithful] [F.C.EssSurj] (x : BDiag B E) :
    ∃ X, Nonempty (F.DLink X x) := by
  choose obj l using fun i => F.exists_bundle (x.obj i)
  exact ⟨_, ⟨liftDLink x obj (fun i => (l i).some)⟩⟩

end Diagrams

namespace RFAction

variable [A.Tensor] [B.Tensor] [A.RFExact] [B.RFExact] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {V' : PlaceEnv B pr} (s : F.RFAction V V')

instance [F.C.Faithful] : s.rf.Faithful where
  injective_map {_ _ f g} h :=
    Hom.rf_injective (((s.rel_map f).eq_iff (s.rel_map g)).mp (congrArg Hom.rf h))

instance [F.C.Faithful] [F.C.Full] : s.rf.Full where
  surjective_map {X Y} g := by
    obtain ⟨f, hf⟩ := (s.droot X).surjective_map (s.droot Y) g.rf
    exact ⟨ofRFHom X Y f, Hom.rf_injective (by rwa [s.rf_map, rf_ofRFHom])⟩

theorem essSurj [F.C.Full] [F.C.EssSurj]
    {k : ℝ} (hp : F.RFProps V V' k) (hk : k ≠ 0) :
    s.rf.EssSurj where
  essSurj x := by
    have := hp.faithfulC hk
    obtain ⟨X, ⟨l⟩⟩ := F.exists_diag x.rf
    have hx : X.Full V := (l.full_iff hp hk).mp x.rfFull
    refine ⟨X.rfObj hx, ⟨(s.link ?_).iso⟩⟩
    exact l

end RFAction
end OAI.NumberTheory.BSD.AC.Map
