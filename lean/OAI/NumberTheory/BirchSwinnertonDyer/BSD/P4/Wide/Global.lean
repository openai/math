module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category

/-!
# Global sections

Generalized global sections of a wide system, i.e. the
elementwise directed colimit over high poles. Represented
as tuples of local sections satisfying global realizability.
-/

@[expose] public noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z : Wide V C} {U U' U'' : C}
variable {a b : Pole V}

/-- Local view of a section. -/
def atBand (ha : X.High a) (f : U ⟶ X.E a) (v : V) : (X.band v).Local U :=
  Band.Local.of (fun l => f ≫ X.read v l ha le_rfl) (by intro l l' h; simp)

lemma atBand_depth (ha : X.High a) (f : U ⟶ X.E a) (v : V) :
    (atBand ha f v).Depth (-a v) :=
  Band.Local.of_depth ..

@[reassoc]
lemma atBand_app (ha : X.High a) (f : U ⟶ X.E a) (v : V) (l : ℝ) :
    (atBand ha f v).app (atBand_depth ha f v) l = f ≫ X.read v l ha le_rfl :=
  Band.Local.of_app ..

@[reassoc]
lemma atBand_app' (ha : X.High a) (f : U ⟶ X.E a) (v : V) {k} (hk : k ≤ -a v) (l : ℝ) :
    (atBand ha f v).app ((atBand_depth ha f v).mono hk) l = f ≫ X.read v l ha hk := by
  rw [← Band.Local.app_tr _ (atBand_depth ha f v) hk le_rfl, atBand_app]
  simp


@[simp]
lemma atBand_inc (ha : X.High a) (h : a ≤ b) (f : U ⟶ X.E a) (v : V) :
    atBand (ha.mono h) (f ≫ X.inc ha h) v = atBand ha f v := by
  refine Band.Local.ext_at (atBand_depth ..)
    ((atBand_depth ..).mono (neg_le_neg (h v))) (fun l => ?_)
  rw [atBand_app, atBand_app' _ _ _ (neg_le_neg (h v))]
  simp

lemma atBand_injective (ha : X.High a) (v : V) {f g : U ⟶ X.E a}
    (e : atBand ha f v = atBand ha g v) : f = g :=
  X.read_ext ha v _ _ fun l => by
    rw [← atBand_app, Band.Local.congr_app e, atBand_app]

structure Global (X : Wide V C) (U : C) where
  view (v : V) : (X.band v).Local U
  exists_rep : ∃ (a : Pole V) (ha : X.High a) (f : U ⟶ X.E a), view = atBand ha f

namespace Global
variable {x y : X.Global U}

def Bound (x : X.Global U) (a : Pole V) := ∀ v, (x.view v).Depth (-a v)

lemma Bound.mono (hx : x.Bound a) (ab : a ≤ b) : x.Bound b :=
  fun v => (hx v).mono (neg_le_neg (ab v))

@[ext] lemma ext (h : ∀ v, x.view v = y.view v) : x = y := by
  cases x; cases y; cases funext h; rfl

def of (ha : X.High a) (f : U ⟶ X.E a) : X.Global U :=
  ⟨atBand ha f, a, ha, f, rfl⟩

@[simp] lemma of_view (ha : X.High a) (f : U ⟶ X.E a) (v : V) :
    (of ha f).view v = atBand ha f v := rfl

lemma of_bound (ha : X.High a) (f : U ⟶ X.E a) : (of ha f).Bound a :=
  atBand_depth ha f

@[simp] lemma of_inc (ha : X.High a) (h : a ≤ b) (f : U ⟶ X.E a) :
    of (ha.mono h) (f ≫ X.inc ha h) = of ha f :=
  ext (atBand_inc ha h f)

lemma of_injective [Nonempty V] (ha : X.High a) :
    Function.Injective (of ha (U := U)) :=
  fun _ _ e => atBand_injective ha (Classical.arbitrary V)
    (congrArg (fun x => x.view (Classical.arbitrary V)) e)

lemma exists_of (x : X.Global U) : ∃ (a : Pole V) (ha : X.High a) (f : U ⟶ X.E a), x = of ha f :=
  let ⟨_,ha,f,e⟩ := x.exists_rep
  ⟨_,ha,f,ext (congrFun e)⟩

lemma exists_bound (x : X.Global U) : ∃ a, X.High a ∧ x.Bound a := by
  obtain ⟨a,ha,f,rfl⟩ := x.exists_of
  exact ⟨_,ha,of_bound ha f⟩

lemma Bound.exists_of (hx : x.Bound a) (ha : X.High a) :
    ∃ f : U ⟶ X.E a, x = of ha f := by
  obtain ⟨c,hc,g₀,e₀⟩ := x.exists_of
  let b := a ⊔ c
  have h : a ≤ b := le_sup_left
  let g := g₀ ≫ X.inc hc (show c ≤ b from le_sup_right)
  have e : x = of (ha.mono h) g := e₀.trans (of_inc ..).symm
  have hz : ∀ v, g ≫ X.read v (-a v) (ha.mono h) le_rfl = 0 := by
    rw [e] at hx
    intro v
    rw [← atBand_app, Band.Local.app_eq_zero]
    exact hx v
  obtain ⟨f,hf⟩ := X.inc_kernel ha h g hz
  exact ⟨f,by rw [e,← hf,of_inc]⟩

def app (x : X.Global U) (ha : X.High a) (hx : x.Bound a) : U ⟶ X.E a :=
  (hx.exists_of ha).choose

@[simp] lemma app_of (ha : X.High a) (hx : x.Bound a) :
    of ha (x.app ha hx) = x := (hx.exists_of ha).choose_spec.symm

@[reassoc]
lemma congr_app (e : x = y) (ha : X.High a) (hx : x.Bound a) :
    x.app ha hx = y.app ha (e ▸ hx) := by cases e; rfl

lemma app_atBand (ha : X.High a) (hx : x.Bound a) (v : V) :
    atBand ha (x.app ha hx) v = x.view v :=
  congrArg (fun x => x.view v) (app_of ha hx)

@[reassoc]
lemma app_read (ha : X.High a) (hx : x.Bound a) (v : V) (l : ℝ) :
    x.app ha hx ≫ X.read v l ha le_rfl = (x.view v).app (hx v) l := by
  rw [← atBand_app, Band.Local.congr_app (app_atBand ha hx v)]

@[reassoc (attr := simp)]
lemma app_read' (ha : X.High a) (hx : x.Bound a) (v : V) {k} (hk : k ≤ -a v) (l : ℝ) :
    x.app ha hx ≫ X.read v l ha hk = (x.view v).app ((hx v).mono hk) l := by
  rw [← atBand_app' _ _ _ hk, Band.Local.congr_app (app_atBand ha hx v)]

lemma both (x y : X.Global U) : ∃ a, X.High a ∧ x.Bound a ∧ y.Bound a :=
  let ⟨_,ha,hx⟩ := x.exists_bound; let ⟨_,_,hy⟩ := y.exists_bound
  ⟨_,ha.mono le_sup_left,hx.mono le_sup_left,hy.mono le_sup_right⟩

lemma ext_app (ha : X.High a) (hx : x.Bound a) (hy : y.Bound a)
    (e : x.app ha hx = y.app ha hy) : x = y := by
  rw [← app_of ha hx, e, app_of]

lemma view_injective (v : V) : Function.Injective (fun x : X.Global U => x.view v) := by
  intro x y e
  obtain ⟨a,ha,hx,hy⟩ := x.both y
  apply ext_app ha hx hy
  apply atBand_injective ha v
  rw [app_atBand, app_atBand]
  exact e


end Global

@[simp]
lemma atBand_pre (ha : X.High a) (f : U ⟶ X.E a) (g : U' ⟶ U) (v : V) :
    (atBand ha f v).pre g = atBand ha (g ≫ f) v :=
  Band.Local.ext_at ((atBand_depth ..).pre g) (atBand_depth ..) fun _ => by
    rw [Band.Local.pre_app (atBand_depth ..), atBand_app, atBand_app, Category.assoc]

@[simp]
lemma atBand_zero (ha : X.High a) (v : V) :
    atBand ha (0 : U ⟶ X.E a) v = 0 :=
  Band.Local.ext_at (atBand_depth ..) Band.Local.Depth.zero fun _ => by rw [atBand_app]; simp

@[simp]
lemma atBand_neg (ha : X.High a) (f : U ⟶ X.E a) (v : V) :
    atBand ha (-f) v = -atBand ha f v :=
  Band.Local.ext_at (atBand_depth ..) (atBand_depth ..).neg fun _ => by
    rw [Band.Local.neg_app (atBand_depth ..), atBand_app, atBand_app, Preadditive.neg_comp]

@[simp]
lemma atBand_add (ha : X.High a) (f g : U ⟶ X.E a) (v : V) :
    atBand ha (f+g) v = atBand ha f v + atBand ha g v :=
  Band.Local.ext_at (atBand_depth ..)
    ((atBand_depth ..).add (atBand_depth ..)) fun _ => by
      rw [Band.Local.add_app (atBand_depth ..) (atBand_depth ..),
        atBand_app, atBand_app, atBand_app, Preadditive.add_comp]


namespace Global

variable {x y : X.Global U}

/-! ### Algebra -/

instance [Nonempty V] : Zero (X.Global U) where
  zero := {
    view := fun _ => 0
    exists_rep :=
      let ⟨_,ha,_⟩ := X.exists_high_ge 0
      ⟨_,ha,0,funext (fun v => (atBand_zero ha v).symm)⟩
  }

instance : Neg (X.Global U) where
  neg x := {
    view := fun v => -x.view v
    exists_rep := by
      obtain ⟨a,ha,f,rfl⟩ := x.exists_of
      exact ⟨a,ha,-f,funext (fun v => (atBand_neg ..).symm)⟩
  }

instance : Add (X.Global U) where
  add x y := {
    view := fun v => x.view v + y.view v
    exists_rep := by
      obtain ⟨a,ha,hx,hy⟩ := x.both y
      exact ⟨a,ha,x.app ha hx + y.app ha hy,funext (fun v => by
        rw [atBand_add,app_atBand,app_atBand])⟩
  }

@[simp] lemma zero_view [Nonempty V] (v : V) :
    (0 : X.Global U).view v = 0 := rfl
@[simp] lemma neg_view (x : X.Global U) (v : V) : (-x).view v = -x.view v := rfl
@[simp] lemma add_view (x y : X.Global U) (v : V) : (x+y).view v = x.view v + y.view v := rfl


@[simp] lemma Bound.zero [Nonempty V] : (0 : X.Global U).Bound a := fun _ => Band.Local.Depth.zero
lemma Bound.neg (h : x.Bound a) : (-x).Bound a := fun v => (h v).neg
@[simp] lemma neg_bound : (-x).Bound a ↔ x.Bound a := Iff.rfl
lemma Bound.add (h : x.Bound a) (h' : y.Bound a) : (x+y).Bound a := fun v => (h v).add (h' v)

@[simp] lemma of_neg (ha : X.High a) (f : U ⟶ X.E a) : of ha (-f) = -of ha f :=
  ext fun _ => atBand_neg ..
@[simp] lemma of_add (ha : X.High a) (f g : U ⟶ X.E a) : of ha (f+g) = of ha f + of ha g :=
  ext fun _ => atBand_add ..

section
variable [Nonempty V]

instance : AddCommGroup (X.Global U) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := ext fun _ => by simp [add_assoc]
  add_comm x y := ext fun _ => by simp [add_comm]
  zero_add x := ext fun _ => by simp
  add_zero x := ext fun _ => by simp
  neg_add_cancel x := ext fun _ => by simp

@[simp] lemma of_zero (ha : X.High a) : of ha (0 : U ⟶ X.E a) = 0 :=
  ext fun _ => atBand_zero ..

@[reassoc (attr := simp)]
lemma of_app (ha : X.High a) (f : U ⟶ X.E a) :
    (of ha f).app ha (of_bound ha f) = f :=
  of_injective ha (app_of ha _)


@[reassoc (attr := simp)]
lemma app_inc (ha : X.High a) (hx : x.Bound a) (ab : a ≤ b) :
    x.app ha hx ≫ X.inc ha ab = x.app (ha.mono ab) (hx.mono ab) := by
  apply of_injective (ha.mono ab)
  simp

@[simp] lemma zero_app (ha : X.High a) :
    (0 : X.Global U).app ha Bound.zero = 0 :=
  of_injective ha (by simp)

@[reassoc]
lemma neg_app (ha : X.High a) (hx : x.Bound a) :
    (-x).app ha hx.neg = -x.app ha hx :=
  of_injective ha (by simp)

@[reassoc]
lemma add_app (ha : X.High a) (hx : x.Bound a) (hy : y.Bound a) :
    (x+y).app ha (hx.add hy) = x.app ha hx + y.app ha hy :=
  of_injective ha (by simp)

@[simp] lemma sub_view (x y : X.Global U) (v : V) : (x-y).view v = x.view v - y.view v := rfl
lemma Bound.sub (hx : x.Bound a) (hy : y.Bound a) : (x-y).Bound a := hx.add hy.neg
@[simp] lemma of_sub (ha : X.High a) (f g : U ⟶ X.E a) : of ha (f-g) = of ha f - of ha g := by
  simp [sub_eq_add_neg]
@[reassoc]
lemma sub_app (ha : X.High a) (hx : x.Bound a) (hy : y.Bound a) :
    (x-y).app ha (hx.sub hy) = x.app ha hx - y.app ha hy :=
  of_injective ha (by simp)


variable {I : Type*} (s : Finset I)

@[simp] lemma sum_view (z : I → X.Global U) (v : V) :
    (∑ i ∈ s, z i).view v = ∑ i ∈ s, (z i).view v := by
  classical
  induction s using Finset.induction_on <;> simp_all

lemma Bound.sum {z : I → X.Global U} (h : ∀ i, (z i).Bound a) :
    (∑ i ∈ s, z i).Bound a := by
  intro v
  rw [sum_view]
  exact Band.Local.Depth.sum s fun i => h i v

@[simp] lemma of_sum (ha : X.High a) (f : I → (U ⟶ X.E a)) :
    of ha (∑ i ∈ s, f i) = ∑ i ∈ s, of ha (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[reassoc]
lemma sum_app (ha : X.High a) {z : I → X.Global U} (h : ∀ i, (z i).Bound a) :
    (∑ i ∈ s, z i).app ha (Bound.sum s h) = ∑ i ∈ s, (z i).app ha (h i) :=
  of_injective ha (by simp)

end

/-! ### Precomposition -/

def pre (x : X.Global U) (g : U' ⟶ U) : X.Global U' where
  view v := (x.view v).pre g
  exists_rep := by
    obtain ⟨a,ha,f,rfl⟩ := x.exists_of
    exact ⟨a,ha,g ≫ f,funext (fun _ => atBand_pre ..)⟩

@[simp] lemma pre_view (x : X.Global U) (g : U' ⟶ U) (v : V) :
    (x.pre g).view v = (x.view v).pre g := rfl


lemma Bound.pre (hx : x.Bound a) (g : U' ⟶ U) : (x.pre g).Bound a :=
  fun v => (hx v).pre g

@[simp] lemma of_pre (ha : X.High a) (f : U ⟶ X.E a) (g : U' ⟶ U) :
    (of ha f).pre g = of ha (g ≫ f) :=
  ext fun _ => atBand_pre ..

@[reassoc]
lemma pre_app [Nonempty V] (ha : X.High a) (hx : x.Bound a) (g : U' ⟶ U) :
    (x.pre g).app ha (hx.pre g) = g ≫ x.app ha hx :=
  of_injective ha (by rw [app_of,← of_pre,app_of])

variable (x y)
@[simp] lemma pre_id : x.pre (𝟙 U) = x := ext fun _ => by simp
lemma pre_pre (f : U' ⟶ U) (g : U'' ⟶ U') : (x.pre f).pre g = x.pre (g ≫ f) :=
  ext fun _ => by simp [Band.Local.pre_pre]
@[simp] lemma pre_add (f g : U' ⟶ U) : x.pre (f+g) = x.pre f + x.pre g :=
  ext fun _ => by simp
@[simp] lemma add_pre (g : U' ⟶ U) : (x+y).pre g = x.pre g + y.pre g :=
  ext fun _ => by simp
@[simp] lemma pre_zero [Nonempty V] : x.pre (0 : U' ⟶ U) = 0 := ext fun _ => by simp
@[simp] lemma zero_pre [Nonempty V] (g : U' ⟶ U) : (0 : X.Global U).pre g = 0 :=
  ext fun _ => by simp
end Global

/-! ### Wide maps -/

lemma atBand_map (m : X ⟶ Y) (ha : X.High a) (hb : Y.High b) (h : m.Allows a b)
    (f : U ⟶ X.E a) (v : V) :
    (atBand ha f v).map (m.localMap v) = atBand hb (f ≫ m.onE ha hb h) v := by
  refine Band.Local.ext_at ((atBand_depth ..).map (h v)) (atBand_depth ..) fun l => ?_
  obtain ⟨_,hl⟩ := (m.localMap v).high l
  rw [Band.Local.map_app (atBand_depth ..) (h v) hl, atBand_app, atBand_app,
    Category.assoc, m.read_app ha hb h, Category.assoc]

namespace Global

def map (x : X.Global U) (m : X ⟶ Y) : Y.Global U where
  view v := (x.view v).map (m.localMap v)
  exists_rep := by
    obtain ⟨a,ha,f,rfl⟩ := x.exists_of
    obtain ⟨b,hb,_,he⟩ := m.preserves ha
    exact ⟨_,hb,f ≫ m.onE ha hb he.allows,funext (fun _ => atBand_map ..)⟩

variable {m : X ⟶ Y} {x : X.Global U}

lemma Bound.map (hx : x.Bound a) (h : m.Allows a b) : (x.map m).Bound b :=
  fun v => (hx v).map (h v)

lemma of_map (ha : X.High a) (hb : Y.High b) (h : m.Allows a b)
    (f : U ⟶ X.E a) :
    (of ha f).map m = of hb (f ≫ m.onE ha hb h) :=
  ext fun _ => atBand_map ..


@[reassoc]
lemma map_app [Nonempty V] (ha : X.High a) (hb : Y.High b) (hx : x.Bound a) (h : m.Allows a b) :
    (x.map m).app hb (hx.map h) = x.app ha hx ≫ m.onE ha hb h :=
  of_injective hb (by rw [app_of, ← of_map, app_of])

variable (x) (m : X ⟶ Y)

@[simp] lemma map_view (v : V) : (x.map m).view v = (x.view v).map (m.localMap v) := rfl

@[simp] lemma map_id : x.map (𝟙 _) = x := ext fun _ => by simp

lemma map_map (n : Y ⟶ Z) : (x.map m).map n = x.map (m ≫ n) :=
  ext fun _ => by simp [Band.Local.map_map]
lemma pre_map (g : U' ⟶ U) : (x.pre g).map m = (x.map m).pre g :=
  ext fun _ => by simp [Band.Local.pre_map]
@[simp] lemma add_map (y : X.Global U) : (x+y).map m = x.map m + y.map m :=
  ext fun _ => by simp

variable [Nonempty V]
@[simp] lemma map_add (n : X ⟶ Y) : x.map (m+n) = x.map m + x.map n := ext fun _ => by simp
@[simp] lemma map_zero : x.map (0 : X ⟶ Y) = 0 := ext fun _ => by simp
@[simp] lemma zero_map : (0 : X.Global U).map m = 0 := ext fun _ => by simp

end Global
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
