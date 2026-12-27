module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Based

/-!
# External tensor and coefficient change

Natural comparison isomorphisms, in supported matrix categories and in
VP. The change on vectors is strictly entrywise in the given matrices,
a feature simplifying many coherences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Log

variable {R R' : Type*} [Ring R] [Ring R']
variable {φ : R →+* R'}

theorem Raw.Sent.push (φ : R →+* R') {X : Raw R} (x : Vec X) :
    Sent φ x.hom (Vec.push (baseChange φ) x).hom :=
  Entrywise.graph _ _

namespace RawOver
variable {S T U : Subring R} {S' T' U' : Subring R'}
variable {X : RawOver S} {X' : RawOver S'}

namespace Sent

theorem push (φ : R →+* R') (hs : ∀ x ∈ S, φ x ∈ S') (x : Vec X) :
    Sent φ x.hom (Vec.push (baseChange φ hs) x).hom :=
  Entrywise.graph _ _

theorem prod (K : Kronecker (ctrl S) (ctrl T) (ctrl U))
    (L : Kronecker (ctrl S') (ctrl T') (ctrl U'))
    {Y : RawOver T} {Y' : RawOver T'} {x : Vec X} {x' : Vec X'} {y : Vec Y} {y' : Vec Y'}
    (hx : Sent φ x.hom x'.hom) (hy : Sent φ y.hom y'.hom) :
    Sent φ (Vec.prod K.biAdd x y).hom (Vec.prod L.biAdd x' y').hom := by
  rw [K.prod_hom, L.prod_hom]
  apply comp _ (hx.kron K L hy)
  exact relabel (one ..) ((one ..).kron_obj K L (one ..)) _ _ HEq.rfl

variable {Y : RawOver S} {Y' : RawOver S'}
variable (hx : Sent φ (𝟙 X) (𝟙 X')) (hy : Sent φ (𝟙 Y) (𝟙 Y'))
variable (hs : ∀ x ∈ S, φ x ∈ S')

def castMap (f : X ⟶ Y) : X' ⟶ Y' :=
  liftHom _ ((hx.raw.ofCastMap hy.raw f.raw).over hs f.raw_over)

theorem ofCastMap (f : X ⟶ Y) : Sent φ f (hx.castMap hy hs f) :=
  hx.raw.ofCastMap hy.raw f.raw

/-- Comparison with base change, the identity on entries between matching objects. -/
def comparison : X' ≅ (baseChange φ hs).obj X where
  hom := hx.castMap (obj φ hs X) hs (𝟙 X)
  inv := (obj φ hs X).castMap hx hs (𝟙 X)
  hom_inv_id := ((ofCastMap _ _ _ _).comp (ofCastMap _ _ _ _)).unique hx (Category.id_comp _)
  inv_hom_id :=
    ((ofCastMap _ _ _ _).comp (ofCastMap _ _ _ _)).unique (obj φ hs X) (Category.id_comp _)

theorem comparison_sent : Sent φ (𝟙 X) (hx.comparison hs).hom :=
  hx.ofCastMap (obj φ hs X) hs _

theorem naturality {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : Sent φ f f') :
    f' ≫ (hy.comparison hs).hom = (hx.comparison hs).hom ≫ (baseChange φ hs).map f :=
  (hf.comp (hy.comparison_sent _)).unique
    ((hx.comparison_sent _).comp (graph _ _ _)) (by simp)
end Sent

variable (K : Kronecker (ctrl S) (ctrl T) (ctrl U))
    (L : Kronecker (ctrl S') (ctrl T') (ctrl U'))
variable (φ) (hs : ∀ x ∈ S, φ x ∈ S') (ht : ∀ x ∈ T, φ x ∈ T') (hu : ∀ x ∈ U, φ x ∈ U')

def compareKron :
    K.biAdd.Compare L.biAdd (baseChange φ hs) (baseChange φ ht) (baseChange φ hu) where
  app X Y := ((Sent.obj φ hs X).kron_obj K L (Sent.obj φ ht Y)).comparison hu
  naturality f g := Sent.naturality _ _ _ ((Sent.graph φ hs f).kron K L (Sent.graph φ ht g))

theorem compareKron_sent (X : RawOver S) (Y : RawOver T) :
    Sent φ (𝟙 (K.obj X Y)) ((compareKron φ K L hs ht hu).app X Y).hom :=
  ((Sent.obj φ hs X).kron_obj K L (Sent.obj φ ht Y)).comparison_sent hu

theorem compareKron_vec {Y : RawOver T} (x : Vec X) (y : Vec Y) :
    (Vec.prod L.biAdd (Vec.push (baseChange φ hs) x)
      (Vec.push (baseChange φ ht) y)).ap ((compareKron φ K L hs ht hu).app X Y).hom =
    Vec.push (baseChange φ hu) (Vec.prod K.biAdd x y) := by
  apply Vec.ext
  exact (((Sent.push φ hs x).prod K L (Sent.push φ ht y)).comp
    (compareKron_sent ..)).unique (Sent.push φ hu _) (Category.comp_id _)
end RawOver

variable {I : Type} {b : Budget I} {L : Plot R} {L' : Plot R'}
variable (F : PlotHom L L')
variable {S T U : I → Subring R} {S' T' U' : I → Subring R'}
variable (h : ∀ i, Cross (S i) (T i) (U i)) (k : ∀ i, Cross (S' i) (T' i) (U' i))
variable (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i)
variable (ht : ∀ i x, x ∈ T i → F.f x ∈ T' i)
variable (hu : ∀ i x, x ∈ U i → F.f x ∈ U' i)

namespace VP
variable {X : VP L b S} {Y : VP L b T}

theorem Sent.push (x : Vec X) :
    Sent F.f x.hom (Vec.push (F.vp hs) x).hom :=
  fun _ => Entrywise.graph _ _

theorem Sent.prod {X' : VP L' b S'} {Y' : VP L' b T'}
    {x : Vec X} {x' : Vec X'} {y : Vec Y} {y' : Vec Y'}
    (hx : Sent φ x.hom x'.hom) (hy : Sent φ y.hom y'.hom) :
    Sent φ (Vec.prod (tensor h) x y).hom (Vec.prod (tensor k) x' y').hom := by
  intro i
  have t := RawOver.Sent.prod (φ := φ) (h i).kron (k i).kron
    (x := Vec.push (evalOver i) x) (x' := Vec.push (evalOver i) x')
    (y := Vec.push (evalOver i) y) (y' := Vec.push (evalOver i) y')
    (hx i) (hy i)
  exact t

variable (X Y) in
theorem Based.tensor_graph :
    Based F ((tensor h).obj X Y)
      ((tensor k).obj ((F.vp hs).obj X) ((F.vp ht).obj Y)) := by
  obtain ⟨_, a, _, a', x⟩ := graph F hs X
  obtain ⟨_, b, _, b', y⟩ := graph F ht Y
  exact ⟨_, tensor_licensed h a b, _, tensor_licensed k a' b',
    fun i => ⟨(x i).i.matrix.kron (y i).i.matrix, (x i).p.matrix.kron (y i).p.matrix⟩⟩

end VP

namespace PlotHom
open VP

def compareTensor :
    (tensor h).Compare (tensor k) (F.vp (b := b) hs) (F.vp ht) (F.vp hu) where
  app X Y := (Based.tensor_graph F h k hs ht X Y).comparison hu
  naturality f g := Based.naturality _ _ _ <| fun i =>
    (Sent.graph F hs f i).matrix.kron (Sent.graph F ht g i).matrix

variable {X : VP L b S} {Y : VP L b T}

variable (X Y) in
theorem compareTensor_sent :
    Sent F.f (𝟙 ((tensor h).obj X Y)) ((F.compareTensor h k hs ht hu).app X Y).hom :=
  (Based.tensor_graph F h k hs ht X Y).comparison_sent hu

theorem compareTensor_vec (x : Vec X) (y : Vec Y) :
    (Vec.prod (tensor k) (Vec.push (F.vp hs) x)
      (Vec.push (F.vp ht) y)).ap ((F.compareTensor h k hs ht hu).app X Y).hom =
    Vec.push (F.vp hu) (Vec.prod (tensor h) x y) := by
  apply Vec.ext
  exact (((Sent.push F hs x).prod h k (Sent.push F ht y)).comp
    (F.compareTensor_sent h k hs ht hu X Y)).unique (Sent.push F hu _) (Category.comp_id _)

variable (X Y) in
theorem compareTensor_eval (i : I) :
    (evalOver i).mapIso ((F.compareTensor h k hs ht hu).app X Y) =
    (RawOver.compareKron F.f (h i).kron (k i).kron (hs i) (ht i) (hu i)).app
      ((evalOver i).obj X) ((evalOver i).obj Y) := by
  rfl

end PlotHom
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
