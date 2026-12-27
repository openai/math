module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DoubleData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.DoubleImpl

/-!
# Double cover

The double cover of X consisting of roots in L of a section of L⊗L. Points are
implementation-transparent; `bc` commutes definitionally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.LineBundle

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R} (L : LineBundle X) (s : (L*L).Section)
variable {f : R →+* S}

theorem double_representable : L.DoubleRepresentable s := by
  exact double_representable_impl L s

@[instance_reducible]
def double : Sch R where
  pt := L.doublePt s
  map := L.mapDouble s
  representable := L.double_representable s

def doubleProj : L.double s ⟶ X where
  app _ z := z.point
  naturality _ _ _ := rfl

def doubleFlip : L.double s ⟶ L.double s where
  app _ z := ⟨z.point, -z.root⟩
  naturality i h z := congrArg (LineMod.Double.mk _) (L.mapRoot_neg s i h rfl z.root).symm

@[simp] theorem doubleFlip_squared : L.doubleFlip s ≫ L.doubleFlip s = 𝟙 _ := by
  ext S _ f z
  exact congrArg (LineMod.Double.mk _) (neg_neg z.root)

@[simp] theorem doubleFlip_doubleProj : L.doubleFlip s ≫ L.doubleProj s = L.doubleProj s := rfl

/-- The tautological section on the double cover. -/
def doubleSection : (L.pull (L.doubleProj s)).Section where
  app z := z.root.val
  naturality i h e := by cases e; rfl

theorem doubleSection_sq :
    (L.doubleSection s).mul (L.doubleSection s) = s.pull (L.doubleProj s) := by
  ext S _ f z
  exact z.root.sq

/-- Base change along a morphism. -/
abbrev doublePull (u : Y ⟶ X) := (L.pull u).double (s.pull u)

def doubleMap (u : Y ⟶ X) : L.doublePull s u ⟶ L.double s where
  app _ z := ⟨u.app _ z.point, z.root⟩
  naturality i h z :=
    (L.mapDouble_eq s i h (u.naturality i h z.point).symm _).symm

theorem doubleMap_doubleProj (u : Y ⟶ X) :
    L.doubleMap s u ≫ L.doubleProj s = (L.pull u).doubleProj (s.pull u) ≫ u := rfl

theorem doubleMap_doubleFlip (u : Y ⟶ X) :
    L.doubleMap s u ≫ L.doubleFlip s =
      (L.pull u).doubleFlip (s.pull u) ≫ L.doubleMap s u := rfl

theorem doublePull_ext (u : Y ⟶ X) {z z' : (L.doublePull s u).pt f}
    (h : z.point = z'.point)
    (h' : (L.doubleMap s u).app f z = (L.doubleMap s u).app f z') : z = z' := by
  obtain ⟨x, r⟩ := z
  obtain ⟨y, t⟩ := z'
  change x = y at h
  subst y
  exact congrArg (LineMod.Double.mk _) (eq_of_heq (LineMod.Double.mk.inj h').2)

/-- Point over a given pair. -/
@[instance_reducible]
def doubleLift (u : Y ⟶ X) (y : Y.pt f) (z : (L.double s).pt f)
    (h : u.app f y = z.point) : (L.doublePull s u).pt f :=
  ⟨y, show L.Root s (u.app f y) from h.symm ▸ z.root⟩

@[simp] theorem point_doubleLift (u : Y ⟶ X) (y : Y.pt f) (z : (L.double s).pt f)
    (h : u.app f y = z.point) : (L.doubleLift s u y z h).point = y := rfl

@[simp] theorem doubleMap_doubleLift (u : Y ⟶ X) (y : Y.pt f) (z : (L.double s).pt f)
    (h : u.app f y = z.point) :
    (L.doubleMap s u).app f (L.doubleLift s u y z h) = z := by
  obtain ⟨x,r⟩ := z
  change _ = x at h
  subst x; rfl

theorem map_doubleLift {g : R →+* T} (i : S →+* T) (hi : i.comp f = g)
    (u : Y ⟶ X) (y : Y.pt f) (z : (L.double s).pt f) (h : u.app f y = z.point) :
    (L.doublePull s u).map i hi (L.doubleLift s u y z h) =
      L.doubleLift s u (Y.map i hi y) ((L.double s).map i hi z)
        (by rw [u.naturality, h]; rfl) := by
  refine L.doublePull_ext s u rfl ?_
  rw [doubleMap_doubleLift, (L.doubleMap s u).naturality, doubleMap_doubleLift]

/-- Universal property: lift a compatible pair of maps. -/
def doublePullLift (u : Y ⟶ X) (a : Z ⟶ Y) (b : Z ⟶ L.double s)
    (comm : a ≫ u = b ≫ L.doubleProj s) : Z ⟶ L.doublePull s u where
  app f z := L.doubleLift s u (a.app f z) (b.app f z) (by exact congr($(comm).app f z))
  naturality i h z := by
    refine L.doublePull_ext s u (a.naturality i h z) ?_
    rw [doubleMap_doubleLift, (L.doubleMap s u).naturality, doubleMap_doubleLift, b.naturality]

@[simp] theorem doublePullLift_doubleMap (u : Y ⟶ X) (a : Z ⟶ Y) (b : Z ⟶ L.double s)
    (comm : a ≫ u = b ≫ L.doubleProj s) :
    L.doublePullLift s u a b comm ≫ L.doubleMap s u = b := by
  ext S _ f z
  simp [doublePullLift]

@[simp] theorem doublePullLift_doubleProj (u : Y ⟶ X) (a : Z ⟶ Y) (b : Z ⟶ L.double s)
    (comm : a ≫ u = b ≫ L.doubleProj s) :
    L.doublePullLift s u a b comm ≫ (L.pull u).doubleProj (s.pull u) = a := rfl

theorem doublePull_isPullback (u : Y ⟶ X) :
    IsPullback ((L.pull u).doubleProj (s.pull u)) (L.doubleMap s u) u (L.doubleProj s) := by
  refine IsPullback.mk' (L.doubleMap_doubleProj s u).symm ?_
    (fun _ a b h => ⟨L.doublePullLift s u a b h, rfl, L.doublePullLift_doubleMap ..⟩)
  intro Z f g h₁ h₂
  ext S _ i x
  exact L.doublePull_ext s u (congr($(h₁).app i x)) (congr($(h₂).app i x))

end BSD.Common.LineBundle

end OAI.NumberTheory.BirchSwinnertonDyer
