module
public import OAI.NumberTheory.BSD.C06.Transfer.Shape
public import OAI.NumberTheory.BSD.C06.Transfer.TileRep
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Transfer
open ShaFiniteness ShaFiniteness.Stage
open scoped ShaFiniteness.AddSeed

variable {N : Stage} [N.Tensor] {C : Stage}

/-- Unit-coefficient wall representation from a model. -/
@[implicit_reducible] def Shape.rep (P : Shape N) (M : P.S.Model C) : TileRep ℚ C where
  obj a := M.obj (P.gen a)
  map f := M.map (P.genMap f)
  map_id a := by rw [P.gen_id, M.map_id]
  map_comp g f := by rw [P.gen_comp, M.map_comp]

def atomVol (a : Tile ℚ) (X : N.Obj) : ℝ :=
  algebraMap ℚ ℝ a.A.delta * X.vol


/-- A good transfer state up to normalization. No smallness or
completeness is needed to state this condition. -/
structure Good (P : Shape N) (M : P.S.Model C) (c : ℝ) : Prop where
  valid : (P.rep M).Valid c
  triangle : (P.rep M).Triangle
  coeff_rank {X Y : N.Obj} (φ : X ⟶ₒ Y) :
    (M.map (P.map (Tile.unit ℚ).id φ)).rk = c * φ.rk
  append {d e : P.S.Obj} (f : d ⟶ₚ e) (a : Tile ℚ) (X : N.Obj) :
    (M.map (f ⊗ₘₚ P.S.id (P.atom a X))).rk = (M.map f).rk * atomVol a X

variable {S : AddSeed}

/-- A cut preserved by a diagram. -/
@[ext]
structure Boundary (M : S.Model C) where
  cut (x : S.Obj) : (M.obj x).Cut
  respects {x y : S.Obj} (f : x ⟶ₚ y) : (M.map f).map (cut x) ≤ cut y

namespace Boundary

variable {M : S.Model C} (B D : Boundary M)

/-- The model on a subquotient of cuts. -/
@[implicit_reducible] def interval : S.Model C where
  obj x := (B.cut x).interval (D.cut x)
  map f := (M.map f).intervalMap _ _ _ _ (B.respects f) (D.respects f)
  map_id x := by
    ext t
    obtain ⟨z,rfl⟩ := (B.cut x).cls_surjective _ t
    rw [Obj.Hom.intervalMap_cls]
    refine congrArg ((B.cut x).cls (D.cut x)) ?_
    apply Subtype.ext
    change M.map (S.id x) z.val = z.val
    rw [M.map_id]; rfl
  map_comp {x y w} g f := by
    ext t
    obtain ⟨z,rfl⟩ := (B.cut x).cls_surjective _ t
    rw [Obj.Hom.comp_apply, Obj.Hom.intervalMap_cls,
      Obj.Hom.intervalMap_cls, Obj.Hom.intervalMap_cls]
    refine congrArg ((B.cut w).cls (D.cut w)) ?_
    apply Subtype.ext
    exact DFunLike.congr_fun (M.map_comp g f) z.val
  map_add {x y} f g := by
    ext t
    obtain ⟨z,rfl⟩ := (B.cut x).cls_surjective _ t
    rw [Obj.Hom.add_apply, Obj.Hom.intervalMap_cls,
      Obj.Hom.intervalMap_cls, Obj.Hom.intervalMap_cls, ← map_add]
    refine congrArg ((B.cut y).cls (D.cut y)) ?_
    apply Subtype.ext
    exact DFunLike.congr_fun (M.map_add f g) z.val

end Boundary

variable [S.Tensor]

/-- Append spectator on the left of the diagram. -/
@[implicit_reducible] def front (M : S.Model C) (d : S.Obj) : S.Model C :=
  M.pre (S.tensLeft d)

/-- Append spectator on the right. -/
@[implicit_reducible] def rear (M : S.Model C) (x : S.Obj) : S.Model C :=
  M.pre (S.tensRight x)

theorem front_obj (M : S.Model C) (d x : S.Obj) :
    (front M d).obj x = M.obj (d ⊗ₚ x) := rfl
theorem front_map (M : S.Model C) (d : S.Obj) {x y : S.Obj} (f : x ⟶ₚ y) :
    (front M d).map f = M.map (S.id d ⊗ₘₚ f) := rfl

theorem rear_obj (M : S.Model C) (x d : S.Obj) :
    (rear M x).obj d = M.obj (d ⊗ₚ x) := rfl
theorem rear_map (M : S.Model C) (x : S.Obj) {d e : S.Obj} (f : d ⟶ₚ e) :
    (rear M x).map f = M.map (f ⊗ₘₚ S.id x) := rfl

/-- A finite filtration after extending the spectator. -/
structure Frame (M : S.Model C) (d : S.Obj) (n : ℕ) where
  step : Fin (n+1) → Boundary (front M d)
  mono (i : Fin n) (x) : (step i.castSucc).cut x ≤ (step i.succ).cut x
  zero (x) : (step 0).cut x = ⊥
  last (x) : (step (.last n)).cut x = ⊤

namespace Frame

variable {M : S.Model C} {d : S.Obj} {n : ℕ}
variable (s : Frame M d n)

/-- Cut on the object of the original model. -/
def line (j : Fin (n+1)) (x : S.Obj) : (M.obj (d ⊗ₚ x)).Cut :=
  (s.step j).cut x

@[implicit_reducible] def grade (i : Fin n) : S.Model C :=
  (s.step i.castSucc).interval (s.step i.succ)

variable (i : Fin n) {x y : S.Obj}

@[implicit_reducible] def lo (x : S.Obj) : (M.obj (d ⊗ₚ x)).Cut := s.line i.castSucc x
@[implicit_reducible] def hi (x : S.Obj) : (M.obj (d ⊗ₚ x)).Cut := s.line i.succ x

theorem respects (j : Fin (n+1)) (f : x ⟶ₚ y) :
    (M.map (S.id d ⊗ₘₚ f)).map (s.line j x) ≤ s.line j y :=
  (s.step j).respects f

theorem grade_obj (x) :
    (s.grade i).obj x = (s.lo i x).interval (s.hi i x) := rfl

theorem grade_map (f : x ⟶ₚ y) :
    (s.grade i).map f = (M.map (S.id d ⊗ₘₚ f)).intervalMap
      (s.lo i x) (s.hi i x) (s.lo i y) (s.hi i y) (s.respects _ f) (s.respects _ f) := rfl

/--
The filtration is preserved by commutants on the spectator,
also after exact realization.
-/
def Honest : Prop :=
  ∀ {D : Stage} (F : AddFun C D) [F.Exact] (x : S.Obj)
    (t : let L := (rear M x).post F; L.NatTrans L)
    (j : Fin (n+1)),
    (t.app d).map (F.cut (s.line j x)) ≤ F.cut (s.line j x)

end Frame

section Lift

variable {X Y : C.Obj}

/-- Pullback of a relation through an interval presentation. -/
def liftRel (L H : X.Cut) (L' H' : Y.Cut)
    (U : (L.interval H ×ₒ L'.interval H').Cut) : (X ×ₒ Y).Cut :=
  (H.incl.prodMap H'.incl).map (((L.cls H).prodMap (L'.cls H')).comap U)

theorem mem_liftRel (L H : X.Cut) (L' H' : Y.Cut)
    (U : (L.interval H ×ₒ L'.interval H').Cut) (x : X) (y : Y) :
    (x,y) ∈ liftRel L H L' H' U ↔
      ∃ (hx : x ∈ H) (hy : y ∈ H'), (L.cls H ⟨x,hx⟩, L'.cls H' ⟨y,hy⟩) ∈ U := by
  rw [liftRel, Obj.Hom.mem_map]
  constructor
  · rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,h,e⟩
    change (a,b) = (x,y) at e
    cases e
    exact ⟨ha,hb,h⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,h,rfl⟩

end Lift

variable {M : S.Model C} {d : S.Obj} {n : ℕ}
variable {p q x y z : S.Obj}

/-- Split after appending spectator. -/
def reassoc (d : S.Obj) (ex : x ≅ₚ p ⊗ₚ z) :
    d ⊗ₚ x ≅ₚ (d ⊗ₚ p) ⊗ₚ z :=
  ((AddSeed.Iso.refl d).tens ex).trans (S.associator _ _ _).symm

/--
A relation preserves commutants off the `z` block, relative to a
chosen splitting. (In the application these commutants include the
projectors internal to the `z` block.)
-/
def SplitInvariant (ex : x ≅ₚ p ⊗ₚ z) (ey : y ≅ₚ q ⊗ₚ z)
    (U : (M.obj (d ⊗ₚ x) ×ₒ M.obj (d ⊗ₚ y)).Cut) : Prop :=
  ∀ {D : Stage} (F : AddFun C D) [F.Exact]
    (t : let L := (rear M z).post F; L.NatTrans L)
    (g : F.obj (M.obj (d ⊗ₚ x)) ⟶ₒ F.obj (M.obj (d ⊗ₚ x)))
    (h : F.obj (M.obj (d ⊗ₚ y)) ⟶ₒ F.obj (M.obj (d ⊗ₚ y))),
    let ax := F.map (M.map (reassoc d ex).hom)
    let ay := F.map (M.map (reassoc d ey).hom)
    ax ∘ₒ g = t.app (d ⊗ₚ p) ∘ₒ ax →
    ay ∘ₒ h = t.app (d ⊗ₚ q) ∘ₒ ay →
    let V := ((F.root _).prod (F.root _)).cut U
    (g.prodMap h).map V ≤ V

namespace Frame

variable (s : Frame M d n) (i : Fin n)

/-- Lift a relation through the filtration. -/
def lift (U : ((s.grade i).obj x ×ₒ (s.grade i).obj y).Cut) :
    (M.obj (d ⊗ₚ x) ×ₒ M.obj (d ⊗ₚ y)).Cut :=
  liftRel (s.lo i x) (s.hi i x) (s.lo i y) (s.hi i y) U

/-- A relation whose lift preserves commutants. -/
def HonestRel (ex : x ≅ₚ p ⊗ₚ z) (ey : y ≅ₚ q ⊗ₚ z)
    (U : ((s.grade i).obj x ×ₒ (s.grade i).obj y).Cut) : Prop :=
  SplitInvariant ex ey (s.lift i U)

end Frame

end OAI.NumberTheory.BSD.Transfer
