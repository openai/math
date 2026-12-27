module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Relocate

/-!
# Forward complexes and their maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open CochainComplex HomComplex
open BSD.SharedCat BSD.P3.Vol

namespace BSD.P6

variable {C D : Type*} [Category* C] [Preadditive C]
  [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
  {W : C} {I : Type*} {b : PBase W I}

def Going (X : CochainComplex (PCat b) ℤ) : Prop :=
  ∀ i j, Forward (X.d i j)

variable {X Y Z : CochainComplex (PCat b) ℤ} {k : ℤ}

/-- The map is going forward. -/
def GoingMap (f : PMor k X Y) : Prop := ∀ n, Forward (f.f n)

lemma GoingMap.comp {f : PMor k X Y} {g : PMor k Y Z}
    (hf : GoingMap f) (hg : GoingMap g) : GoingMap (f.comp g) := by
  intro n; rw [PMor.comp_f]; exact (hf n).comp (hg n)

lemma GoingMap.delayed {f : PMor k X Y} (hf : GoingMap f) :
    f.Delayed 0 := fun n => (hf n).del

lemma GoingMap.of_delayed {f : PMor k X Y} {a} (ha : 0 < a)
    (hf : f.Delayed a) : GoingMap f := fun n => .of_del ha (hf n)

lemma GoingMap.ten {f : PMor k X Y} (hf : f.Delayed 10) : GoingMap f :=
  .of_delayed (by norm_num) hf


namespace Going

variable (x : Going X) (y : Going Y) (z : Going Z)

/-- Lift a complex. -/
@[instance_reducible] def lift : CochainComplex (FCat b) ℤ where
  X n := .of (X.X n)
  d i j := ⟨X.d i j, x i j⟩
  shape i j h := FCat.Hom.ext (X.shape i j h)
  d_comp_d' _ _ _ _ _ := FCat.Hom.ext (X.d_comp_d ..)

lemma forget_lift : CImage (FCat.forget b) x.lift = X := rfl

def coe' (f : PMor k X Y) (hf : GoingMap f) : Cochain x.lift y.lift 0 :=
  .mk (fun i j h => ⟨f.coe.v i j h, by
    obtain rfl : i = j := by omega
    exact hf _⟩)

lemma closed' (f : PMor k X Y) (hf : GoingMap f) :
    EqLE k (δ 0 1 (coe' x y f hf)) 0 := by
  apply EqLE.of_map (FCat.forget b)
  rw [← δ_map, Cochain.map_zero]
  exact f.closed

/-- Lift a partial map. -/
def uplift (f : PMor k X Y) (hf : GoingMap f) : PMor k x.lift y.lift :=
  .mk (coe' x y f hf) (closed' x y f hf)


lemma forget_uplift (f : PMor k X Y) (hf : GoingMap f) :
    (x.uplift y f hf).map (FCat.forget b) = f := rfl

lemma uplift_f (f : PMor k X Y) (hf : GoingMap f) (n) :
    (x.uplift y f hf).f n = ⟨f.f n,hf n⟩ := rfl

lemma uplift_comp {f : PMor k X Y} {g : PMor k Y Z}
    (hf : GoingMap f) (hg : GoingMap g) :
    x.uplift z (f.comp g) (hf.comp hg) =
      (x.uplift y f hf).comp (y.uplift z g hg) := by
  apply PMor.map_injective (FCat.forget b)
  rw [PMor.map_comp,forget_uplift,forget_uplift,forget_uplift]

lemma class_uplift {a : ℝ} (ha : 0 < a) {f g : PMor k X Y}
    (hf : GoingMap f) (hg : GoingMap g) (e : PMor.DelEq a f g) :
    (x.uplift y f hf).classOf = (x.uplift y g hg).classOf := by
  obtain ⟨e,he⟩ := e
  refine PMor.class_eq ⟨.mk (fun i j h => ⟨_, .of_del ha (he i j h)⟩), ?_⟩
  apply EqLE.of_map (FCat.forget b)
  rw [← δ_map, Cochain.map_sub]
  exact e.eqn


section

variable [Category* D] [Preadditive D] (F : FCat b ⥤ D) [F.Additive]

/-- Image of the lifted complex. -/
abbrev cut : CochainComplex D ℤ := CImage F x.lift

def feed (f : PMor k X Y) (hf : GoingMap f) : PMor k (x.cut F) (y.cut F) :=
  (x.uplift y f hf).map F

lemma feed_f (f : PMor k X Y) (hf : GoingMap f) (n) :
    (x.feed y F f hf).f n = F.map (⟨f.f n, hf n⟩ : x.lift.X n ⟶ y.lift.X n) := rfl

abbrev transmit (f : PMor k X Y) (hf : f.Delayed 10) :
    PMor k (x.cut F) (y.cut F) :=
  x.feed y F f (.ten hf)

lemma feed_comp {f : PMor k X Y} {g : PMor k Y Z}
    (hf : GoingMap f) (hg : GoingMap g) :
    x.feed z F (f.comp g) (hf.comp hg) =
      (x.feed y F f hf).comp (y.feed z F g hg) := by
  unfold feed; rw [uplift_comp x y z hf hg, PMor.map_comp]

lemma class_feed {a : ℝ} (ha : 0 < a) {f g : PMor k X Y}
    (hf : GoingMap f) (hg : GoingMap g) (e : PMor.DelEq a f g) :
    (x.feed y F f hf).classOf = (x.feed y F g hg).classOf :=
  PMor.class_map_eq F (class_uplift x y ha hf hg e)


lemma class_feed_comp {a : ℝ} (ha : 0 < a)
    {f : PMor k X Y} {g : PMor k Y Z} {p : PMor k X Z}
    (hf : GoingMap f) (hg : GoingMap g) (hp : GoingMap p)
    (e : PMor.DelEq a (f.comp g) p) :
    (x.feed y F f hf).classOf ≫ (y.feed z F g hg).classOf =
      (x.feed z F p hp).classOf := by
  rw [← PMor.classOf_comp, ← feed_comp]
  exact class_feed _ _ _ ha _ _ e

end

/-- Lift a (full) map. -/
def liftHom (f : X ⟶ Y) (hf : ∀ n, Forward (f.f n)) :
    x.lift ⟶ y.lift where
  f n := ⟨_, hf n⟩
  comm' i j _ := FCat.Hom.ext (f.comm i j)

def cutHom [Category* D] [Preadditive D] (F : FCat b ⥤ D) [F.Additive]
    (f : X ⟶ Y) (hf : ∀ n, Forward (f.f n)) :
    x.cut F ⟶ y.cut F :=
  (F.mapHomologicalComplex _).map (x.liftHom y f hf)

lemma goingMap_ofHom (k) (f : X ⟶ Y) (hf : ∀ n, Forward (f.f n)) :
    GoingMap (PMor.ofHom k f) := by intro n; simpa using hf n


lemma uplift_ofHom (k) (f : X ⟶ Y) (hf : ∀ n, Forward (f.f n)) :
    x.uplift y (PMor.ofHom k f) (goingMap_ofHom k f hf) =
      PMor.ofHom k (x.liftHom y f hf) := by
  apply PMor.f_ext
  intro n
  rw [PMor.ofHom_f]
  apply FCat.Hom.ext
  exact PMor.ofHom_f (k:=k) ..

lemma feed_ofHom [Category* D] [Preadditive D] (F : FCat b ⥤ D) [F.Additive]
    (k) (f : X ⟶ Y) (hf : ∀ n, Forward (f.f n)) :
    x.feed y F (PMor.ofHom k f) (goingMap_ofHom k f hf) =
      PMor.ofHom k (x.cutHom y F f hf) := by
  rw [feed, uplift_ofHom, PMor.map_ofHom]; rfl

end Going

variable {J : Type*} {c : PBase W J}
  (F : PCat b ⥤ PCat c) [F.Additive] [PreservesForward F]

lemma Going.map (x : Going X) : Going (CImage F X) :=
  fun i j => (x i j).map F

lemma GoingMap.map {f : PMor k X Y} (hf : GoingMap f) : GoingMap (f.map F) :=
  fun i => (hf i).map F

lemma Going.lift_map (x : Going X) :
    (x.map F).lift = CImage (FCat.map F) x.lift := rfl

lemma Going.uplift_map (x : Going X) (y : Going Y)
    {f : PMor k X Y} (hf : GoingMap f) :
    (x.map F).uplift (y.map F) (f.map F) (hf.map F) =
      (x.uplift y f hf).map (FCat.map F) := rfl

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
