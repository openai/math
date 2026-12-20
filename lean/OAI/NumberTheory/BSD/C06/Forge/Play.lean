module

public import OAI.NumberTheory.BSD.C06.Forge.Pairing
public import OAI.NumberTheory.BSD.C06.Rename.Basic
public import OAI.NumberTheory.BSD.FParts

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06

open EP

universe u v

structure Play (X : Scope → Type u) where
  rel {s} : X s → X s → Prop
  join {s t u} (d : FParts₂ s t u) : X s → X t → X u
  rename {s t f} (h : RenameEq s t f) : X s → X t
  poly {s} : X s → Poly

  allDiv {s} : X s → AllDiv s
  equivalence (s) : Equivalence (@rel s)
  join_rel {s t u} (d : FParts₂ s t u) {x x' y y'} :
    rel x x' → rel y y' → rel (join d x y) (join d x' y')
  rename_rel {s t f} (h : RenameEq s t f) {x y} :
    rel x y → rel (rename h x) (rename h y)
  comm {s t u} (d : FParts₂ s t u) (x y) :
    rel (join d x y) (join d.swap y x)
  assoc {s t u v a b} (d : FParts₂ s t a) (e : FParts₂ a u v)
      (r : FParts₂ t u b) (g : FParts₂ s b v) (x y z) :
    rel (join e (join d x y) z) (join g x (join r y z))
  rename_id {s} (x) : rel (rename (.refl s) x) x
  rename_congr {s t f g} (h : RenameEq s t f) (k : RenameEq s t g)
      (e : Set.EqOn f g s) (x) :
    rel (rename h x) (rename k x)
  rename_comp {s t u f g} (h : RenameEq s t f) (k : RenameEq t u g) (x) :
    rel (rename k (rename h x)) (rename (h.trans k) x)
  rename_join {s t u s' t' u' f} (d : FParts₂ s t u) (e : FParts₂ s' t' u')
      (h : RenameEq s s' f) (k : RenameEq t t' f) (l : RenameEq u u' f) (x y) :
    rel (rename l (join d x y)) (join e (rename h x) (rename k y))

  poly_on {s} (x : X s) : (poly x).On s
  nonneg {s} (x : X s) : (poly x).Nonneg 0
  poly_rel {s} {x y : X s} : rel x y → poly x = poly y
  poly_join {s t u} (d : FParts₂ s t u) (x y) :
    Split s t (poly (join d x y)) (poly x) (poly y)
  poly_rename {s t f} (h : RenameEq s t f) (x) {W} (hw : RealWidth W) :
    poly (rename h x) (pullW (graphW s f) W) = poly x W

namespace Play

variable {X : Scope → Type u} {Y : Scope → Type v} (A : Play X)
variable {s t u : Scope} {f : Axis → Axis}

private def setoid (s : Scope) : Setoid (X s) := ⟨_,A.equivalence s⟩

private structure Packet (A : Play X) where
  scope : Scope
  obj : Quotient (A.setoid scope)

private def pk (x : X s) : A.Packet := ⟨s, Quotient.mk _ x⟩

private theorem surj (p : A.Packet) : ∃ s, ∃ x : X s, A.pk x = p := by
  rcases p with ⟨s,q⟩
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨s,x,rfl⟩

private theorem eq_pk {x y : X s} (h : A.rel x y) :
    A.pk x = A.pk y :=
  congrArg (Packet.mk s) (Quotient.sound h)

open Classical in
private def joint (p q : A.Packet) : A.Packet :=
  if h : Disjoint p.scope q.scope then
    let d := FParts₂.of_disjoint h
    Quotient.lift₂ (fun x y => A.pk (A.join d x y)) (fun _ _ _ _ r s =>
      A.eq_pk (A.join_rel d r s)) p.obj q.obj
  else p

open Classical in
private def renamed (p : A.Packet) (f : Axis → Axis) : A.Packet :=
  if h : Renames p.scope f then
    Quotient.lift (fun x => A.pk (A.rename h.eqImage x)) (fun _ _ r =>
      A.eq_pk (A.rename_rel h.eqImage r)) p.obj
  else p

private theorem joint_pk (d : FParts₂ s t u) (x y) :
    A.joint (A.pk x) (A.pk y) = A.pk (A.join d x y) := by
  obtain rfl := d.union
  rw [joint,dite_eq_left (show Disjoint (A.pk x).scope (A.pk y).scope from d.disj)]
  rfl

private theorem renamed_pk (h : RenameEq s t f) (x) :
    A.renamed (A.pk x) f = A.pk (A.rename h x) := by
  obtain rfl := h.image
  rw [renamed,dite_eq_left (show Renames (A.pk x).scope f from h.toRenames)]
  rfl

def scene : Scene.{u} where
  Piece := A.Packet
  scope := Packet.scope
  allDiv p := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    exact A.allDiv x
  join := A.joint
  rename := A.renamed
  scope_join {p q} h := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    obtain ⟨t,y,rfl⟩ := A.surj q
    change Disjoint s t at h
    rw [A.joint_pk (.of_disjoint h)]
    rfl
  join_comm {p q} h := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    obtain ⟨t,y,rfl⟩ := A.surj q
    change Disjoint s t at h
    have d := FParts₂.of_disjoint h
    rw [A.joint_pk d, A.joint_pk d.swap]
    exact A.eq_pk (A.comm d x y)
  join_assoc {p q r} h g k := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    obtain ⟨t,y,rfl⟩ := A.surj q
    obtain ⟨u,z,rfl⟩ := A.surj r
    change Disjoint s t at h
    have d := FParts₂.of_disjoint h
    have l : Disjoint (s ∪ t) u := Finset.disjoint_union_left.mpr ⟨g,k⟩
    have e := FParts₂.of_disjoint l
    obtain ⟨b,c⟩ := d.assoc e
    rw [A.joint_pk d,A.joint_pk e,A.joint_pk b,A.joint_pk c]
    exact A.eq_pk (A.assoc d e b c x y z)
  scope_rename {p f} h := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    change Renames s f at h
    rw [A.renamed_pk h.eqImage]
    rfl
  rename_id p := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    rw [A.renamed_pk (.refl _)]
    exact A.eq_pk (A.rename_id x)
  rename_congr {p f g} h e := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    change Renames s f at h
    rw [A.renamed_pk h.eqImage,A.renamed_pk (h.eqImage.congr e)]
    exact A.eq_pk (A.rename_congr _ _ e x)
  rename_comp {p f g} h k := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    change Renames s f at h
    change Renames (s.image f) g at k
    rw [A.renamed_pk h.eqImage,A.renamed_pk k.eqImage,A.renamed_pk (h.eqImage.trans k.eqImage)]
    exact A.eq_pk (A.rename_comp ..)
  rename_join {p q} h {f} k := by
    obtain ⟨s,x,rfl⟩ := A.surj p
    obtain ⟨t,y,rfl⟩ := A.surj q
    change Disjoint s t at h
    change Renames (s ∪ t) f at k
    have d := FParts₂.of_disjoint h
    have e := d.image k.inj
    rw [A.joint_pk d,A.renamed_pk k.eqImage,A.renamed_pk (k.mono d.left).eqImage,
      A.renamed_pk (k.mono d.right).eqImage,A.joint_pk e]
    exact A.eq_pk (A.rename_join ..)

def put (x : X s) : A.scene.Piece := A.pk x

@[simp] theorem scope_put (x : X s) : A.scene.scope (A.put x) = s := by rfl

theorem join_put (d : FParts₂ s t u) (x y) :
    A.scene.join (A.put x) (A.put y) = A.put (A.join d x y) :=
  A.joint_pk d x y

theorem rename_put (h : RenameEq s t f) (x) :
    A.scene.rename (A.put x) f = A.put (A.rename h x) :=
  A.renamed_pk h x

theorem exists_put (p : A.scene.Piece) : ∃ s, ∃ x : X s, A.put x = p :=
  A.surj p

theorem represents {p : A.scene.Piece} (h : A.scene.scope p = s) :
    ∃ x : X s, A.put x = p := by
  obtain ⟨_,x,rfl⟩ := A.exists_put p
  subst s
  exact ⟨x,rfl⟩

def P (p : A.scene.Piece) : Poly :=
  let q : A.Packet := p
  Quotient.lift A.poly (fun _ _ => A.poly_rel) q.obj

@[simp] theorem P_put (x : X s) : A.P (A.put x) = A.poly x := by rfl

theorem law : A.scene.Law A.P where
  on' p := by
    obtain ⟨_,x,rfl⟩ := A.exists_put p
    exact A.poly_on x
  rename {p f} h {W} hw := by
    obtain ⟨_,x,rfl⟩ := A.exists_put p
    rw [scope_put] at h
    rw [A.rename_put h.eqImage]
    exact A.poly_rename _ x hw
  split {p q} h := by
    obtain ⟨_,x,rfl⟩ := A.exists_put p
    obtain ⟨_,y,rfl⟩ := A.exists_put q
    rw [scope_put,scope_put] at h
    rw [A.join_put (.of_disjoint h)]
    exact A.poly_join _ x y

theorem positive : A.scene.Positive A.P := by
  intro p
  obtain ⟨_,x,rfl⟩ := A.exists_put p
  exact A.nonneg x


structure Map (A : Play X) (B : Play Y) where
  obj {s : Scope} : X s → Y s
  rel {s : Scope} {x y : X s} : A.rel x y → B.rel (obj x) (obj y)
  poly {s : Scope} (x : X s) : B.poly (obj x) = A.poly x
  join {s t u : Scope} (d : FParts₂ s t u) (x y) :
    B.rel (obj (A.join d x y)) (B.join d (obj x) (obj y))
  rename {s t : Scope} {f : Axis → Axis} (h : RenameEq s t f) (x) :
    B.rel (obj (A.rename h x)) (B.rename h (obj x))

namespace Map

variable {A} {B : Play Y} (m : Map A B)

private def send (p : A.scene.Piece) : B.scene.Piece :=
  let q : A.Packet := p
  Quotient.lift (fun x => B.put (m.obj x))
    (fun _ _ r => B.eq_pk (m.rel r)) q.obj

private theorem sends (x : X s) : m.send (A.put x) = B.put (m.obj x) := rfl

def hom : A.scene.Hom B.scene where
  map := m.send
  scope_map p := by
    obtain ⟨_,x,rfl⟩ := A.exists_put p
    rfl
  map_join {p q} h := by
    obtain ⟨_,x,rfl⟩ := A.exists_put p
    obtain ⟨_,y,rfl⟩ := A.exists_put q
    rw [scope_put,scope_put] at h
    have d := FParts₂.of_disjoint h
    rw [A.join_put d,sends,sends,sends,B.join_put d]
    exact B.eq_pk (m.join d x y)
  map_rename {p f} h := by
    obtain ⟨_,x,rfl⟩ := A.exists_put p
    rw [scope_put] at h
    rw [A.rename_put h.eqImage,sends,sends,B.rename_put h.eqImage]
    exact B.eq_pk (m.rename h.eqImage x)

theorem put (x : X s) : m.hom.map (A.put x) = B.put (m.obj x) := m.sends x

theorem eq_poly (p : A.scene.Piece) : B.P (m.hom.map p) = A.P p := by
  obtain ⟨_,x,rfl⟩ := A.exists_put p
  exact m.poly x

end Map
end Play
end OAI.NumberTheory.BSD.C06


namespace OAI.NumberTheory.BSD.C06.Play

universe u

variable {X : Scope → Type u} (A : Play X) {β : Type*}
    (f : ∀ {s}, X s → β)
    (hf : ∀ {s} {x y : X s}, A.rel x y → f x = f y)

def lift (p : A.scene.Piece) : β :=
  let q : A.Packet := p
  Quotient.lift f (fun _ _ => hf) q.obj

theorem lift_put {s} (x : X s) : A.lift f hf (A.put x) = f x := by rfl

end OAI.NumberTheory.BSD.C06.Play
