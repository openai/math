module
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Shape
public import OAI.NumberTheory.BSD.C04.Face.Join
public import OAI.NumberTheory.BSD.C05.Var.Site
public import OAI.NumberTheory.BSD.Cat.Tensor

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05

variable {ι κ : Bool → Type}

namespace Term

abbrev Vtx (ι : Bool → Type) := FVtx ι (fun _ => True)

/-- Full vertex. -/
@[implicit_reducible] def vx (f : DFace ι) (A : DWidth ι) : Vtx ι := ⟨⟨f,trivial⟩, A⟩

@[simp] theorem face_vx (f : DFace ι) (A : DWidth ι) :
    (vx f A).face = ⟨f,trivial⟩ := rfl

@[simp] theorem width_vx (f : DFace ι) (A : DWidth ι) :
    (vx f A).width = A := rfl

end Term
open Term

def DFace.Apart (f g : DFace ι) : Prop :=
  ∀ b, Disjoint (f b).span (g b).span

open Classical in
/-- Union if apart. -/
def DFace.merge (f g : DFace ι) : DFace ι :=
  if h : f.Apart g then fun b => (f b).union (g b) (h b) else ⊥

/-- Addition of vertices (when faces apart). -/
def FVtx.merge (x y : Vtx ι) : Vtx ι :=
  vx (x.face.val.merge y.face.val) (x.width + y.width)

variable [∀ b, Finite (ι b)]

def DFace.Away (f : DFace κ) (e : DInc ι κ) : Prop :=
  ∀ b, Disjoint (f b).span (e.toEmb b).space

/-! Carry data along inclusion/renaming of axes. -/

def DWidth.carry (A : DWidth ι) (e : DInc ι κ) : DWidth κ :=
  fun b => (A b).lift (e.toEmb b)

variable [∀ b, Finite (κ b)]

def DFace.carry (f : DFace ι) (e : DInc ι κ) : DFace κ :=
  fun b => (f b).lift (e.toEmb b)

def DWallPos.carry (p : DWallPos ι) (e : DInc ι κ) : DWallPos κ :=
  fun b => WallPos.lift (e.toEmb b) (p b)

def FVtx.carry (x : Vtx ι) (e : DInc ι κ) : Vtx κ :=
  vx (x.face.val.carry e) (x.width.carry e)

namespace Term

variable {M : MarkAlg}

abbrev Edge (x : Vtx ι) (a : FLbl M ι) (y : Vtx ι) : Prop :=
  (FShape M ι _).Has x a y

/-! ## Scope and validity -/

variable {s t : Scope}

/-- Scope inclusion. -/
abbrev subaxes (h : s ≤ t) : DInc (idx s) (idx t) := inc h

abbrev Site.On.inc {σ : Site} (h : σ.On s) : DInc (idx s) σ.ax := h.emb

/-- Allowed faces at a site. -/
structure Site.OK (σ : Site) (s : Scope) (f : DFace σ.ax) : Prop where
  on : σ.On s
  away : f.Away on.inc

structure World where
  site : Site
  v : Vtx site.ax

def World.Valid (w : World) (s : Scope) : Prop :=
  w.site.OK s w.v.face.val

/-- Vertex transformation. -/
abbrev Warp := ∀ σ : Site, Vtx σ.ax → Vtx σ.ax

@[implicit_reducible] def Warp.world (r : Warp) (w : World) : World :=
  ⟨w.site, r w.site w.v⟩

/-- A warp which is translation by a fixed offset, on valid worlds. -/
def Warp.Offset (r : Warp) (a : Vtx (idx s)) : Prop :=
  ∀ (σ : Site) (x : Vtx σ.ax) (h : σ.OK s x.face.val),
    r σ x = x.merge (a.carry h.on.inc)

open Classical in
/-- Translate by a fixed offset. -/
def shift (a : Vtx (idx s)) : Warp :=
  fun σ x => if h : σ.On s then x.merge (a.carry h.inc) else x

theorem offset_shift (a : Vtx (idx s)) : (shift a).Offset a :=
  fun _ _ h => dite_eq_left h.on

/-! ## Joins

Abstract the part of split structure needed for term compatibility.
On adding some axes and translating, suppose new objects are identified
with old object tensor a fixed right factor, naturally for pure wall
and restriction maps. We will require terms to be compatible with
**each such family** of identifications.
-/

abbrev Ground (M : MarkAlg) (C : Stage) :=
  ∀ (ι : Bool → Type) [∀ b, Finite (ι b)], FDiag M ι C

variable {C : Stage} [C.Tensor]

/-- Axis extension and translation. -/
structure Extension (ι κ : Bool → Type) [∀ b, Finite (ι b)] where
  inc : DInc ι κ
  extra : Vtx κ
  away : extra.face.val.Away inc

def Extension.vtx (E : Extension ι κ) (x : Vtx ι) : Vtx κ :=
  (x.carry E.inc).merge E.extra

/-- Alignment at sites. -/
structure Align (s : Scope) (σ τ : Site) (e : DInc σ.ax τ.ax) : Prop where
  left : σ.On s
  right : τ.On s
  comm : left.inc.trans e = right.inc

/-- Transport test. -/
structure Join (W : Ground M C)
    (ι κ : Bool → Type) [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
    extends Extension ι κ where
  right : C.Obj
  push (x : Vtx ι) (z : Vtx κ) : (W ι).obj x ⊗ₒ right ⟶ₒ (W κ).obj z
  bij {x z} (h : toExtension.vtx x = z) : Function.Bijective (push x z)
  nat {x x' z z'} (h : toExtension.vtx x = z) (h' : toExtension.vtx x' = z')
    (p : DWallPos ι)
    (h₁ : Edge x (FLbl.ofWalls (M := M) p) x')
    (h₂ : Edge z (FLbl.ofWalls (M := M) (p.carry inc)) z') :
    push x' z' ∘ₒ (W ι).map _ h₁ ⊗ₕ right.id =
    (W κ).map _ h₂ ∘ₒ push x z

variable {W : Ground M C}

/-- Test applies at valid worlds. -/
structure Runs (s : Scope) (σ τ : Site) (J : Join W σ.ax τ.ax)
    (x : Vtx σ.ax) (z : Vtx τ.ax) : Prop where
  ok : σ.OK s x.face.val
  align : Align s σ τ J.inc
  eqn : J.vtx x = z

/-! ## Bundles -/

/-- A family with actions (totalized on invalid data). -/
structure Bundle (W : Ground M C) where
  obj : World → C.Obj
  act (σ : Site) (x y : Vtx σ.ax) (a : FLbl M σ.ax) :
    obj ⟨σ,x⟩ ⟶ₒ obj ⟨σ,y⟩
  join (σ τ : Site) (J : Join W σ.ax τ.ax) (x : Vtx σ.ax) (z : Vtx τ.ax) :
    obj ⟨σ,x⟩ ⊗ₒ J.right ⟶ₒ obj ⟨τ,z⟩

open Classical in
/-- Totalized action. -/
def groundAct (W : Ground M C) (x y : Vtx ι) (a : FLbl M ι) :
    (W ι).obj x ⟶ₒ (W ι).obj y :=
  if h : Edge x a y then (W ι).map a h else 0

omit [C.Tensor] in
theorem groundAct_of_edge (W : Ground M C) {x y : Vtx ι} {a : FLbl M ι} (h : Edge x a y) :
    groundAct W x y a = (W ι).map a h := dite_eq_left h

namespace Bundle

@[implicit_reducible] def atom (W : Ground M C) (K : C.Obj) (r : Warp) : Bundle W where
  obj w := K ⊗ₒ (W w.site.ax).obj (r w.site w.v)
  act σ x y a := K.id ⊗ₕ groundAct W (r σ x) (r σ y) a
  join σ τ J x z := K.id ⊗ₕ J.push (r σ x) (r τ z) ∘ₒ (Obj.assoc ..).hom

@[implicit_reducible] def prod (X Y : Bundle W) : Bundle W where
  obj w := X.obj w ×ₒ Y.obj w
  act σ x y a := (X.act σ x y a).prodMap (Y.act σ x y a)
  join σ τ J x z :=
    (X.join σ τ J x z ∘ₒ fst _ _ ⊗ₕ J.right.id).prod
      (Y.join σ τ J x z ∘ₒ snd _ _ ⊗ₕ J.right.id)

@[implicit_reducible] def pi {I : Type} [Finite I] (X : I → Bundle W) : Bundle W where
  obj w := C.pi fun i => (X i).obj w
  act σ x y a := Hom.piMap fun i => (X i).act σ x y a
  join σ τ J x z := Hom.pi fun i =>
    (X i).join σ τ J x z ∘ₒ eval _ i ⊗ₕ J.right.id

@[implicit_reducible] def pull (X : Bundle W) (r : Warp) : Bundle W where
  obj w := X.obj (r.world w)
  act σ x y := X.act σ (r σ x) (r σ y)
  join σ τ J x z := X.join σ τ J (r σ x) (r τ z)

/-- Our bundles are built from atomic ones, themselves given (on
valid worlds) by adding a fixed face and width offset, then evaluating
the given system, then tensoring with a fixed coefficient. -/
inductive Good (s : Scope) : Bundle W → Prop
  | atom (K : C.Obj) {r : Warp} {a : Vtx (idx s)}
      (h : r.Offset a) : Good s (atom W K r)
  | prod {X Y : Bundle W} : Good s X → Good s Y → Good s (X.prod Y)
  | pi {I : Type} [Finite I] {X : I → Bundle W} : (∀ i, Good s (X i)) → Good s (pi X)

abbrev Map (X Y : Bundle W) := ∀ w, X.obj w ⟶ₒ Y.obj w

abbrev Cut (X : Bundle W) := ∀ w, (X.obj w).Cut

end Bundle

/-- A single atomic lane. -/
structure Lane (C : Stage) (s : Scope) where
  coeff : C.Obj
  offset : Vtx (idx s)

@[implicit_reducible] def Lane.bundle (L : Lane C s) (W : Ground M C) : Bundle W :=
  .atom W L.coeff (shift L.offset)

theorem Lane.good (L : Lane C s) (W : Ground M C) : (L.bundle W).Good s :=
  .atom _ (offset_shift _)

/-! ## Arrows, cuts -/

variable {X Y : Bundle W}

/-- An arrow need not have a fixed syntactic expression as long as it
is sufficiently natural. -/
structure Arrow (s : Scope) (f : X.Map Y) : Prop where
  src : X.Good s
  tgt : Y.Good s
  act (σ : Site) {x y : Vtx σ.ax}
      (hx : σ.OK s x.face.val) (hy : σ.OK s y.face.val)
      {a : FLbl M σ.ax} (h : Edge x a y) :
    f ⟨σ,y⟩ ∘ₒ X.act σ x y a = Y.act σ x y a ∘ₒ f ⟨σ,x⟩
  join {σ τ : Site} {J : Join W σ.ax τ.ax} {x z} (h : Runs s σ τ J x z) :
    f ⟨τ,z⟩ ∘ₒ X.join σ τ J x z = Y.join σ τ J x z ∘ₒ f ⟨σ,x⟩ ⊗ₕ J.right.id

/-- A term (PP cut). On all valid worlds given by an equation with
an existential: `f x ∈ range g`. -/
def PP (s : Scope) (U : X.Cut) : Prop :=
  ∃ (Y Z : Bundle W) (f : X.Map Z) (g : Y.Map Z), Arrow s f ∧ Arrow s g ∧
    ∀ w, w.Valid s → U w = (f w).comap (g w).range

theorem PP.good {U : X.Cut} (h : PP s U) : X.Good s := by
  obtain ⟨_,_,_,_,hf,_⟩ := h
  exact hf.src

/-! ## Operations on maps and cuts

Pointwise lifts of Stage operations. These do not require Arrow/PP. -/

namespace Bundle

variable {Z : Bundle W}
variable {I : Type} [Finite I] {A B : I → Bundle W}

def id (X : Bundle W) : X.Map X := fun _ => Obj.id _

def fst (X Y : Bundle W) : (X.prod Y).Map X := fun _ => Obj.fst _ _

def snd (X Y : Bundle W) : (X.prod Y).Map Y := fun _ => Obj.snd _ _

def inl (X Y : Bundle W) : X.Map (X.prod Y) := fun _ => Obj.inl _ _

def inr (X Y : Bundle W) : Y.Map (X.prod Y) := fun _ => Obj.inr _ _

def eval (A : I → Bundle W) (i : I) : (pi A).Map (A i) :=
  fun _ => Obj.eval _ i

def single [DecidableEq I] (A : I → Bundle W) (i : I) : (A i).Map (pi A) :=
  fun w => Obj.single (fun j => (A j).obj w) i

namespace Map

def pull (f : X.Map Y) (r : Warp) : (X.pull r).Map (Y.pull r) :=
  fun w => f (r.world w)

def comp (g : Y.Map Z) (f : X.Map Y) : X.Map Z := fun w => g w ∘ₒ f w

def prod (f : X.Map Y) (g : X.Map Z) : X.Map (Y.prod Z) :=
  fun w => (f w).prod (g w)

def prodMap {X' Y' : Bundle W} (f : X.Map X') (g : Y.Map Y') :
    (X.prod Y).Map (X'.prod Y') :=
  fun w => (f w).prodMap (g w)

def pi (f : ∀ i, X.Map (A i)) : X.Map (pi A) :=
  fun w => Hom.pi fun i => f i w

def piMap (f : ∀ i, (A i).Map (B i)) : (Bundle.pi A).Map (Bundle.pi B) :=
  fun w => Hom.piMap fun i => f i w

def map (f : X.Map Y) (U : X.Cut) : Y.Cut := fun w => (f w).map (U w)

def comap (f : X.Map Y) (V : Y.Cut) : X.Cut := fun w => (f w).comap (V w)

def ker (f : X.Map Y) : X.Cut := fun w => (f w).ker

def range (f : X.Map Y) : Y.Cut := fun w => (f w).range

end Map

namespace Cut

def pull (U : X.Cut) (r : Warp) : (X.pull r).Cut :=
  fun w => U (r.world w)

def prod (U : X.Cut) (V : Y.Cut) : (X.prod Y).Cut :=
  fun w => (U w).prod (V w)

def pi (U : ∀ i, (A i).Cut) : (pi A).Cut :=
  fun w => Obj.Cut.pi fun i => U i w

end Cut

end Bundle

/-! ## Change of offsets -/

abbrev Warp.id : Warp := fun _ x => x

open Classical in
def Site.width (σ : Site) (d : DWidth (idx s)) : DWidth σ.ax :=
  if h : σ.On s then d.carry h.inc else 0

open Classical in
def Site.walls (σ : Site) (p : DWallPos (idx s)) : DWallPos σ.ax :=
  if h : σ.On s then p.carry h.inc else 0

@[implicit_reducible] def shiftWidth (d : DWidth (idx s)) : Warp :=
  fun σ x => ⟨x.face, x.width + σ.width d⟩

/-- Fixed wall label between shifted bundles. One may use `Warp.id` at either
end for definitional equality with the original bundle. -/
def Bundle.slide (X : Bundle W) (r r' : Warp) (p : DWallPos (idx s)) :
    (X.pull r).Map (X.pull r') :=
  fun w => X.act w.site _ _ (.ofWalls (w.site.walls p))

/-- Change lane by a coefficient map and a wall label. -/
def Lane.map (L L' : Lane C s) (W : Ground M C)
    (f : L.coeff ⟶ₒ L'.coeff) (p : DWallPos (idx s)) :
    (L.bundle W).Map (L'.bundle W) :=
  fun w => f ⊗ₕ groundAct W
    (shift L.offset w.site w.v) (shift L'.offset w.site w.v)
    (.ofWalls (w.site.walls p))


end Term
end OAI.NumberTheory.BSD.C05
