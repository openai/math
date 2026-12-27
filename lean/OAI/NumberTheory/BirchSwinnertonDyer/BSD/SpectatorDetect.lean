module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorMove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach

/-!
# Detecting estimates for peel isomorphisms

One band read suffices to recover the section peel from a band peel,
at the cost of using splittings for detection.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log.Knot

variable {R : Type*} [Ring R]
  {S T U : Subring R}
  {X X' Y Z Z' : Raw R} {K : Knot X Y Z} {K' : Knot X' Y Z'}

theorem Tight.hom_detect (h : K.Tight)
    (hc : Cross S T U) (hx : X.over S) (hy : Y.over T)
    {f : X ⟶ X'} {g : Z ⟶ Z'} (e : K.map K' f (𝟙 _) = g)
    (s : Z' ⟶ Z) (gs : g ≫ s = 𝟙 _) :
    K.hom = grid f (𝟙 Y) ≫ K'.hom ≫ s := by
  rw [← h.hom_map_assoc K' hc hx f hy.id,e,gs,Category.comp_id]

theorem Tight.inv_detect (h : K.Tight) (h' : K'.Tight)
    (hc : Cross S T U) (hy : Y.over T)
    {f : X ⟶ X'} {g : Z ⟶ Z'} (e : K.map K' f (𝟙 _) = g) (hf : f.over S)
    (s : X' ⟶ X) (fs : f ≫ s = 𝟙 _) :
    K.inv = g ≫ K'.inv ≫ grid s (𝟙 Y) := by
  rw [← e,h'.map_inv_assoc K hc hy hf,grid_comp _ _ hc hf hy.id,fs,Category.id_comp,h.inv_grid]

end BSD.Log.Knot

namespace BSD.Log.Knot
variable {R : Type*} [Ring R] {L : Plot R}
  {I : Type} {u : I → ℝ}
  {X Y Z X' Y' Z' : I → Raw R}
  {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Y i ⟶ Y' i}

@[simp] theorem grid_zero₁ {X X' Y Y' : Raw R} (g : Y ⟶ Y') :
    grid (0 : X ⟶ X') g = 0 := by
  refine Proj.Hom.ext_matrix (Matrix.ext fun _ _ => ?_)
  exact zero_mul _

@[simp] theorem grid_zero₂ {X X' Y Y' : Raw R} (f : X ⟶ X') :
    grid f (0 : Y ⟶ Y') = 0 := by
  refine Proj.Hom.ext_matrix (Matrix.ext fun _ _ => ?_)
  exact mul_zero _

theorem grid_goodMap (hf : (Raw.tameSys L).GoodMap u f) (hg : (Raw.tameSys L).GoodMap u g) :
    (Raw.tameSys L).GoodMap u (fun i => grid (f i) (g i)) :=
  ⟨fun r e =>
    ((Raw.onSupport hf).good r (fun j h => e j (by rw [h,grid_zero₁]))).kron
      ((Raw.onSupport hg).good r (fun j h => e j (by rw [h,grid_zero₂])))⟩

theorem Tame.goodMap {K : ∀ i, Knot (X i) (Y i) (Z i)} {K' : ∀ i, Knot (X' i) (Y' i) (Z' i)}
    (h : Tame L (.basic u) K) (h' : Tame L (.basic u) K')
    (hf : (Raw.tameSys L).GoodMap u f) (hg : (Raw.tameSys L).GoodMap u g) :
    (Raw.tameSys L).GoodMap u (fun i => (K i).map (K' i) (f i) (g i)) :=
  (Raw.goodMap h.inv).comp ((grid_goodMap hf hg).comp (Raw.goodMap h'.hom))

end BSD.Log.Knot

namespace BSD.P4.Ribbon.More
open Log Wide

variable {C : Context} {I : Type} {u : I → ℝ} {X Y : I → Ribbon} {D : I → C.R.Rect}
  {a : I → Pole (Place ℚ)}

theorem detect (h : ∀ i, More C (X i) (D i) (Y i))
    (label : ∀ i v k l, ((X i).peelB C (D i) (Y i) v k l).Label)
    {F : ∀ i, ((X i).wide C).Frame} {G : ∀ i, ((Y i).wide C).Frame}
    (xf : Frame.Test C.tame Place.sizeR u F)
    (yg : Frame.Test C.tame Place.sizeR u G)
    (d : C.tame.GoodObj u (fun i => C.specs.obj (D i)))
    (ma : SmallPole Place.sizeR u a) (ha : ∀ i, ((X i).wide C).High (a i)) :
    Knot.Tame C.R.plot (.basic u) (fun i => (X i).peelE C (D i) (Y i) (a i)) := by
  let v : I → Place ℚ := fun _ => .two
  have mv : Bound.Moderate u (fun i => (v i).sizeR) := .const u (Place.sizeR .two)
  let b i := lowerTo ((X i).wide C).floor (a i) (v i)
  have mb := ma.lowerTo xf.obj.floor mv
  have hb : ∀ i, ((X i).wide C).Low (b i) := fun _ => lowerTo_deg ..
  have hb' := fun i => (h i).low_iff.mpr (hb i)
  have ha' := fun i => (h i).high (ha i)
  have ab : ∀ i, Bump (v i) (b i) (a i) := fun _ => lowerTo_bump ..
  have mk := (ma.eval v).neg
  have ml := (mb.eval v).neg
  have ex := xf.obj.E ma ha
  have ey := yg.obj.E ma ha'
  have bx := (xf.obj.band mv).B mk ml
  have by' := (yg.obj.band mv).B mk ml
  have kb := Knot.Tame.of_label (fun i => label i _ _ _) by'

  have rx := (Raw.goodMap_iff ex bx).mp (xf.obj.read mv ma mk ml ha (fun _ => le_rfl))
  have ry := (Raw.goodMap_iff ey by').mp (yg.obj.read mv ma mk ml ha' (fun _ => le_rfl))
  have sx := (Raw.goodMap_iff bx ex).mp (xf.detect mv mb ma hb ha ab)
  have sy := (Raw.goodMap_iff by' ey).mp (yg.detect mv mb ma hb' ha' ab)
  have rd := Raw.goodObj_iff.mp d
  have e := fun i => (h i).laws.read (v i) (-b i (v i)) (ha i) le_rfl
  constructor
  · refine ((sy.mul kb.hom).mul (rx.kron rd)).congr (fun i => ?_)
    exact congrArg Proj.Hom.matrix
      (((h i).tightE (ha i)).hom_detect (h i).cross ((h i).src.over_E (ha i))
        (h i).over_specs (e i) _ ((G i).detect (hb' i) (ha' i) (ab i)).id).symm
  · refine (((sx.kron rd).mul kb.inv).mul ry).congr (fun i => ?_)
    exact congrArg Proj.Hom.matrix
      (((h i).tightE (ha i)).inv_detect ((h i).tightB ..) (h i).cross (h i).over_specs
        (e i) ((h i).src.wide_over.read _ _ (ha i) le_rfl) _ ((F i).detect (hb i) (ha i) (ab i)).id).symm

end BSD.P4.Ribbon.More

end OAI.NumberTheory.BirchSwinnertonDyer
