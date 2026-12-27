module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineAPI

/-!
# The double-cover functor

For a line bundle L on X and a section s of L⊗L, consider the double cover of
X consisting of roots of s in L. Here we give the explicit functor of points;
representability separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace LineMod

/-- Square roots of an element of the tensor square of a line. -/
@[ext]
structure Root (M : LineMod S) (v : M * M) where
  val : M
  sq : tmul val val = v

namespace Root

variable {M : LineMod S} {N : LineMod T} {v : M * M} {w : N * N}

def map (r : Root M v) {i : S →+* T} (f : Trans i M N)
    (h : f.tensor f v = w) : Root N w where
  val := f r.val
  sq := by rw [← f.tensor_tmul, r.sq, h]

/-- Coordinates in a frame. -/
def coord (e : M.Frame) : Root M v ≃ {z : S // z^2 = (e.mul e).coord v} where
  toFun r := ⟨e.coord r.val, by rw [pow_two, ← Frame.coord_mul, r.sq]⟩
  invFun z := ⟨e.coord.symm z, by
    apply (e.mul e).coord.injective
    rw [Frame.coord_mul, LinearEquiv.apply_symm_apply, ← pow_two, z.property]⟩
  left_inv _ := Root.ext (e.coord.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.coord.apply_symm_apply _)

@[simp] theorem val_map (r : Root M v) {i : S →+* T} (f : Trans i M N)
    (h : f.tensor f v = w) : (r.map f h).val = f r.val := rfl

instance : Neg (Root M v) :=
  ⟨fun r => ⟨-r.val, by
    simpa only [tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg] using r.sq⟩⟩

@[simp] theorem val_neg (r : Root M v) : (-r).val = -r.val := rfl

instance : InvolutiveNeg (Root M v) where
  neg_neg _ := Root.ext (neg_neg _)

end Root

/-- Point with a square root in a family. -/
structure Double {P : Type} (M : P → LineMod S) (v : (x:P) → M x * M x) where
  point : P
  root : Root (M point) (v point)

end LineMod

namespace LineBundle

variable {X : Sch R} (L : LineBundle X) (s : (L*L).Section)
variable {f : R →+* S} {g : R →+* T} {k : R →+* U}

abbrev Root (x : X.pt f) := (L.fiber x).Root (s.app x)
abbrev doublePt (f : R →+* S) := LineMod.Double (P := X.pt f) L.fiber s.app

def mapRoot {x : X.pt f} {y : X.pt g} (i : S →+* T) (h : i.comp f = g)
    (e : X.map i h x = y) (r : L.Root s x) : L.Root s y :=
  r.map (L.map i h e) (s.naturality i h e)

def mapDouble (i : S →+* T) (h : i.comp f = g) (z : L.doublePt s f) :
    L.doublePt s g :=
  ⟨_, L.mapRoot s i h rfl z.root⟩

@[simp] theorem mapRoot_id (x : X.pt f) (r : L.Root s x) :
    L.mapRoot s (.id S) rfl (X.map_id x) r = r :=
  LineMod.Root.ext (L.map_id x _)

theorem mapRoot_mapRoot {x : X.pt f} {y : X.pt g} {z : X.pt k}
    (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y)
    (j : T →+* U) (h' : j.comp g = k) (e' : X.map j h' y = z) (r : L.Root s x) :
    L.mapRoot s j h' e' (L.mapRoot s i h e r) =
      L.mapRoot s (j.comp i) (ringHom_triangle h h') (point_triangle e e') r :=
  LineMod.Root.ext (L.map_map i h e j h' e' _)

/-- Eliminate dependent equality after mapping a point. -/
theorem mapDouble_eq {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y) (r : L.Root s x) :
    L.mapDouble s i h ⟨x,r⟩ = ⟨y,L.mapRoot s i h e r⟩ := by
  subst y; rfl

@[simp] theorem mapRoot_neg {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y) (r : L.Root s x) :
    L.mapRoot s i h e (-r) = -L.mapRoot s i h e r :=
  LineMod.Root.ext (map_neg (L.map i h e) _)

@[simp] theorem mapDouble_id (z : L.doublePt s f) :
    L.mapDouble s (g := f) (.id S) rfl z = z := by
  obtain ⟨x, r⟩ := z
  rw [mapDouble_eq _ _ _ _ (X.map_id x), mapRoot_id]

theorem mapDouble_mapDouble (i : S →+* T) (h : i.comp f = g)
    (j : T →+* U) (h' : j.comp g = k) (z : L.doublePt s f) :
    L.mapDouble s j h' (L.mapDouble s i h z) =
      L.mapDouble s (j.comp i) (ringHom_triangle h h') z := by
  obtain ⟨x, r⟩ := z
  rw [mapDouble_eq _ _ i _ rfl,
    mapDouble_eq _ _ j _ (X.map_map i h j h' x), mapRoot_mapRoot]
  rfl

abbrev DoubleRepresentable : Prop :=
  Nonempty (SchemeModel (fun f => L.doublePt s f) (fun i h => L.mapDouble s i h))

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
