module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.PushNat

/-!
# Push of elements

Along additive functors (with exactness preserved), for both Laurent and global elements.
-/

@[expose] public noncomputable section
universe v v' u u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Wide

variable {V : Type}
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]
variable {G : C ⥤ D} [G.Additive]
variable {U U' : C}

namespace Band.Local

variable {X Y : Band C} (hX : X.CanPush F) (hY : Y.CanPush F)
variable {k : ℝ} {x : X.Local U}

def pushAux (x : X.Local U) :=
  glue (X := X.push F hX) x.Depth x.exists_depth (fun h l => F.map (x.app h l))
    (by intros; simp [← F.map_comp])

def push (x : X.Local U) : (X.push F hX).Local (F.obj U) :=
  (pushAux F hX x).val

lemma Depth.push (h : x.Depth k) : (x.push F hX).Depth k :=
  ((pushAux F hX x).property h).choose

@[reassoc] lemma push_app (h : x.Depth k) (l : ℝ) :
    (x.push F hX).app (h.push F hX) l = F.map (x.app h l) :=
  ((pushAux F hX x).property h).choose_spec l

@[simp] lemma zero_push : (0 : X.Local U).push F hX = 0 :=
  ext_at (k := 0) (Depth.zero.push F hX) Depth.zero
    (fun _ => by rw [push_app _ _ Depth.zero]; simp)


variable (x)

@[simp] lemma add_push (y : X.Local U) :
    (x+y).push F hX = x.push F hX + y.push F hX := by
  obtain ⟨_,h,g⟩ := x.both y
  refine ext_at ((h.add g).push F hX) ((h.push F hX).add (g.push F hX)) fun l => ?_
  rw [push_app _ _ (h.add g), add_app (h.push F hX) (g.push F hX), add_app h g,
      push_app _ _ h, push_app _ _ g,F.map_add]

lemma pre_push (f : U' ⟶ U) :
    (x.pre f).push F hX = (x.push F hX).pre (F.map f) := by
  obtain ⟨_,h⟩ := x.exists_depth
  refine ext_at ((h.pre f).push F hX) ((h.push F hX).pre _) fun l => ?_
  rw [push_app _ _ (h.pre f), pre_app (h.push F hX), pre_app h,push_app _ _ h,F.map_comp]

lemma map_push (m : X ⟶ Y) :
    (x.map m).push F hY = (x.push F hX).map (m.push F hX hY) := by
  obtain ⟨i,h⟩ := x.exists_depth
  obtain ⟨_,a⟩ := m.low i
  refine ext_at ((h.map a).push F hY) ((h.push F hX).map (a.push F hX hY)) fun s => ?_
  obtain ⟨_,b⟩ := m.high s
  rw [push_app _ _ (h.map a), map_app h a b,
    map_app (h.push F hX) (a.push F hX hY) (b.push F hX hY),
    push_app _ _ h,m.push_app _ _ _ a b,F.map_comp]

variable {F} in
lemma map_pushNat (hG : X.CanPush G) (α : F ⟶ G) :
    (x.push F hX).map (Band.pushNat α hX hG) = (x.push G hG).pre (α.app U) := by
  obtain ⟨k,h⟩ := x.exists_depth
  have a := Band.pushNat_fits α hX hG
  refine ext_at ((h.push F hX).map (a.refl k)) ((h.push G hG).pre _) fun l => ?_
  rw [map_app (h.push F hX) (a.refl k) (a.refl l),
    pre_app (h.push G hG), push_app _ _ h, push_app _ _ h, Band.pushNat_app]
  exact α.naturality _

end Band.Local

variable {X Y : Wide V C} (hX : X.CanPush F) (hY : Y.CanPush F)
variable {a : Pole V}

lemma atBand_push (ha : X.High a) (f : U ⟶ X.E a) (v : V) :
    (atBand ha f v).push F (hX.band v) =
      atBand (X := X.push F hX) ha (F.map f) v := by
  refine Band.Local.ext_at ((atBand_depth ..).push F _) (atBand_depth ..) fun l => ?_
  rw [Band.Local.push_app _ _ (atBand_depth ..), atBand_app, atBand_app, F.map_comp]; rfl


namespace Global

def push (x : X.Global U) : (X.push F hX).Global (F.obj U) where
  view v := (x.view v).push F (hX.band v)
  exists_rep := by
    obtain ⟨a,ha,f,rfl⟩ := x.exists_of
    exact ⟨a,ha,F.map f,funext (atBand_push F hX ha f)⟩

variable {x : X.Global U}

lemma Bound.push (h : x.Bound a) : (x.push F hX).Bound a :=
  fun v => (h v).push F (hX.band v)

lemma of_push (ha : X.High a) (f : U ⟶ X.E a) :
    (of ha f).push F hX = of (X := X.push F hX) ha (F.map f) :=
  ext (atBand_push F hX ha f)

@[reassoc] lemma push_app [Nonempty V] (ha : X.High a) (h : x.Bound a) :
    (x.push F hX).app ha (h.push F hX) = F.map (x.app ha h) := by
  apply of_injective (X := X.push F hX) ha
  rw [app_of, ← of_push, app_of]

variable (x)

lemma push_view (v : V) :
    (x.push F hX).view v = (x.view v).push F (hX.band v) := rfl

@[simp] lemma zero_push [Nonempty V] : (0 : X.Global U).push F hX = 0 :=
  ext fun _ => Band.Local.zero_push ..

@[simp] lemma add_push (y : X.Global U) :
    (x+y).push F hX = x.push F hX + y.push F hX :=
  ext fun v => Band.Local.add_push F _ (x.view v) (y.view v)


lemma pre_push (f : U' ⟶ U) :
    (x.pre f).push F hX = (x.push F hX).pre (F.map f) :=
  ext fun v => Band.Local.pre_push F _ (x.view v) f

lemma map_push (m : X ⟶ Y) :
    (x.map m).push F hY = (x.push F hX).map (m.push F hX hY) :=
  ext fun v => Band.Local.map_push F (hX.band v) (hY.band v) (x.view v) (m.localMap v)

variable {F} in
lemma map_pushNat (hG : X.CanPush G) (α : F ⟶ G) :
    (x.push F hX).map (pushNat α hX hG) = (x.push G hG).pre (α.app U) :=
  ext fun v => Band.Local.map_pushNat (hX.band v) (x.view v) (hG.band v) α

end Global

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
