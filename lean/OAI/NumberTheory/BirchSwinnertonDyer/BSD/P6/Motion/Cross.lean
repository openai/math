module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Coil

/-!
# External product via generators

For well-definedness it is enough to multiply by bare masks
(on either side). Additivity will be automatic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol FMat

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I D : Type} {A : Base W I} {X Y Z : A.FCat D}

variable {B E : Base W I} (t : A.External B E)
variable {P Q R : B.FCat D}

namespace Rod

def cross (a : Rod X Y) (b : Rod P Q) :
    Rod ((t.kron D).fobj X P) ((t.kron D).fobj Y Q) :=
  ⟨_,t.static a.hs b.hs,(t.kron D).fmap a.f b.f,(t.kron D).fmap a.g b.g⟩

lemma cross_pre (f : X ⟶ Y) (g : P ⟶ Q) (a : Rod Y Z) (b : Rod Q R) :
    cross t (.pre f a) (.pre g b) = .pre ((t.kron D).fmap f g) (cross t a b) := by
  simp only [cross, pre, Kronecker.fmap_comp]

lemma cross_post (a : Rod X Y) (b : Rod P Q) (f : Y ⟶ Z) (g : Q ⟶ R) :
    cross t (.post a f) (.post b g) = .post (cross t a b) ((t.kron D).fmap f g) := by
  simp only [cross, post, Kronecker.fmap_comp]

lemma via_mask (a : Rod X Y) :
    post (pre a.f (.mask a.hs)) a.g = a := by simp [post,pre,mask]

@[simp] lemma pre_id (a : Rod X Y) : pre (𝟙 X) a = a := by simp [pre]

@[simp] lemma post_id (a : Rod X Y) : post a (𝟙 Y) = a := by simp [post]

lemma cross_mask {s z} (hs : A.Static s) (hz : B.Static z) :
    cross t (.mask hs) (.mask hz) = (Rod.mask (D := D) (t.static hs hz)) := by
  simp [mask, cross]
  rfl

end Rod

namespace Coil

variable (c : Coil D A) (d : Coil D B) (e : Coil D E)
variable (left : ∀ {X Y s} (a a' : Rod X Y) (hs : B.Static s), c.run a = c.run a' →
  e.run (.cross t a (.mask hs)) = e.run (.cross t a' (.mask hs)))
variable (right : ∀ {s P Q} (hs : A.Static s) (b b' : Rod P Q), d.run b = d.run b' →
  e.run (.cross t (.mask hs) b) = e.run (.cross t (.mask hs) b'))

include left right

lemma cross_congr {a a' : Rod X Y} {b b' : Rod P Q} (ha : c.run a = c.run a')
    (hb : d.run b = d.run b') :
    e.run (.cross t a b) = e.run (.cross t a' b') := by
  trans e.run (.cross t a' b)
  · rw [← b.via_mask, ← a.pre_id, ← a'.pre_id,
      ← (a.pre (𝟙 _)).post_id, ← (a'.pre (𝟙 _)).post_id]
    simp only [Rod.cross_post, Rod.cross_pre,run_post,run_pre,left _ _ _ ha]
  · rw [← a'.via_mask, ← b.pre_id, ← b'.pre_id,
      ← (b.pre (𝟙 _)).post_id, ← (b'.pre (𝟙 _)).post_id]
    simp only [Rod.cross_post, Rod.cross_pre,run_post,run_pre,right _ _ _ hb]

lemma tensor_exists (gc : c.Generates) (gd : d.Generates) :
    ∃ m : Bimod.Map₂ c.bm d.bm e.bm (t.kron D).fobj (t.kron D).fmap,
      ∀ {X Y P Q} (a : Rod X Y) (b : Rod P Q),
        m.edge (c.run a) (d.run b) = e.run (.cross t a b) := by
  let m {X Y P Q} (a : c.bm.Hom X Y) (b : d.bm.Hom P Q) :=
    e.run (.cross t (gc a).choose (gd b).choose)
  have run {X Y P Q} (a : Rod X Y) (b : Rod P Q) :
      m (c.run a) (d.run b) = e.run (.cross t a b) :=
    cross_congr t c d e left right (gc _).choose_spec (gd _).choose_spec
  have pre {X Y Z P Q R} (f : X ⟶ Y) (a : c.bm.Hom Y Z) (g : P ⟶ Q) (b : d.bm.Hom Q R) :
      m (c.bm.pre f a) (d.bm.pre g b) =
        e.bm.pre ((t.kron D).fmap f g) (m a b) := by
    obtain ⟨_,rfl⟩ := gc a
    obtain ⟨_,rfl⟩ := gd b
    rw [←run_pre,←run_pre,run,run,Rod.cross_pre,run_pre]
  refine ⟨⟨m,?_,?_,pre,?_⟩,run⟩
  · intro X Y P Q a a' b
    exact add_of_pre ((t.kron D).fmatLeft P) (fun x => m x b)
      (fun f h => by simpa using! pre f h (𝟙 P) b) a a'
  · intro X Y P Q a b b'
    exact add_of_pre ((t.kron D).fmatRight X) (fun x => m a x)
      (fun f h => by simpa using! pre (𝟙 X) a f h) b b'
  · intro X Y Z P Q R a f b g
    obtain ⟨_,rfl⟩ := gc a
    obtain ⟨_,rfl⟩ := gd b
    rw [←run_post,←run_post,run,run,Rod.cross_post,run_post]

end Coil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
