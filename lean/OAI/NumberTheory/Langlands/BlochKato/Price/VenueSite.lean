module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PriceSite
public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic

/-!
# The corner category of a site
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal
variable {O : Type} [CommRing O]

namespace Corner
variable (D : Site O)

abbrev Ob := {p : D.R // D.Obj p}

theorem idm (x : Ob D) : x.val * x.val = x.val := D.idem x.2

def hom (x y : Ob D) : Submodule O D.R where
  carrier := {f | y.val * f = f ∧ f * x.val = f}
  add_mem' {f g} h k := ⟨by rw [mul_add, h.1, k.1], by rw [add_mul, h.2, k.2]⟩
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  smul_mem' a _ h := ⟨by rw [mul_smul_comm, h.1], by rw [smul_mul_assoc, h.2]⟩

def seq {x y z} (f : hom D x y) (g : hom D y z) : hom D x z :=
  ⟨g.val * f.val, by rw [← mul_assoc, g.2.1], by rw [mul_assoc, f.2.2]⟩

variable (u : D.Frame)

/-- Insertion into slot j, via tensoring with copy j of the unit. -/
def insert (j : ℕ) (x : Ob D) : D.R := D.t (u.c j) x.val * D.Linv x.val

def extract (j : ℕ) (x : Ob D) : D.R := D.L x.val * D.t (u.r j) x.val

theorem insert_hits (j) (x) : insert D u j x * x.val = insert D u j x := by
  rw [insert, mul_assoc]
  have h := D.left.gr x.val x.val
  rw [idm, id] at h
  rw [h]

theorem hits_extract (j) (x) : x.val * extract D u j x = extract D u j x := by
  rw [extract, ← mul_assoc]
  have h := D.left.fl x.val x.val
  rw [idm, id] at h
  rw [h]

theorem diagonal (j) (x) : extract D u j x * insert D u j x = x.val := by
  rw [extract, insert, mul_assoc, ← mul_assoc (D.t _ _), D.tt, u.rc, ite_eq_left rfl, idm,
    D.left.gl, idm, D.left.fg, idm]
  rfl

theorem separate {i j} (h : i ≠ j) (x y) : extract D u i x * insert D u j y = 0 := by
  rw [extract, insert, mul_assoc, ← mul_assoc (D.t _ _), D.tt, u.rc, ite_eq_right h, map_zero,
    LinearMap.zero_apply, zero_mul, mul_zero]

theorem tag_eq (j) (x) :
    insert D u j x * extract D u j x = D.t (u.c j * u.r j) x.val := by
  rw [insert, extract, mul_assoc, ← mul_assoc (D.Linv _), D.left.gf, idm,
    D.tt, u.er, idm, D.tt, idm]

theorem tag_obj (j) (x) : D.Obj (insert D u j x * extract D u j x) := by
  rw [tag_eq]
  exact D.obj_t (u.cr _) x.2

theorem tag_orth {i j} (h : i ≠ j) (x y) :
    insert D u i x * extract D u i x * (insert D u j y * extract D u j y) = 0 := by
  rw [mul_assoc, ← mul_assoc (extract ..), separate _ _ h, zero_mul, mul_zero]

end Corner

namespace Corner
variable (D : Site O) (u : D.Frame)

def plus (x y : Ob D) : Ob D :=
  ⟨insert D u 0 x * extract D u 0 x + insert D u 1 y * extract D u 1 y,
    D.obj_add (tag_obj ..) (tag_obj ..)
      (tag_orth _ _ (by decide) _ _) (tag_orth _ _ (by decide) _ _)⟩

def cat : Ac where
  Carrier := Ob D
  Hom x y := hom D x y
  id x := ⟨x.val, idm _ _, idm _ _⟩
  seq := seq D
  id_seq f := Subtype.ext f.2.2
  seq_id f := Subtype.ext f.2.1
  seq_assoc f g h := Subtype.ext (mul_assoc ..).symm
  add_seq f g h := Subtype.ext (mul_add ..)
  seq_add f g h := Subtype.ext (add_mul ..)
  zero := ⟨0, D.obj_zero⟩
  id_zero := rfl
  plus := plus D u
  inl {x y} := ⟨insert D u 0 x, by
    simp [plus, add_mul, mul_assoc, diagonal, separate, insert_hits], insert_hits ..⟩
  inr {x y} := ⟨insert D u 1 y, by
    simp [plus, add_mul, mul_assoc, diagonal, separate, insert_hits], insert_hits ..⟩
  fst {x y} := ⟨extract D u 0 x, hits_extract .., by
    simp [plus, mul_add, ← mul_assoc, diagonal, separate, hits_extract]⟩
  snd {x y} := ⟨extract D u 1 y, hits_extract .., by
    simp [plus, mul_add, ← mul_assoc, diagonal, separate, hits_extract]⟩
  inl_fst x y := Subtype.ext (diagonal ..)
  inl_snd x y := Subtype.ext (separate _ _ (by decide) _ _)
  inr_fst x y := Subtype.ext (separate _ _ (by decide) _ _)
  inr_snd x y := Subtype.ext (diagonal ..)
  total x y := rfl

end Corner

namespace Corner
variable {D : Site O} {u : D.Frame}

section between
variable {T : Type} [Mul T] {F G f g : T → D.R}
    (b : Between F G f g)

def iso (b : Between F G f g) (x : T) (h : x * x = x) {p q : cat D u} (hp : p.1 = F x) (hq : q.1 = G x) :
    IsoA p q where
  hom := ⟨f x, by rw [hq, b.fl, h], by rw [hp, b.fr, h]⟩
  inv := ⟨g x, by rw [hp, b.gl, h], by rw [hq, b.gr, h]⟩
  hom_inv := Subtype.ext ((b.gf x x).trans (by rw [h]; exact hp.symm))
  inv_hom := Subtype.ext ((b.fg x x).trans (by rw [h]; exact hq.symm))

include b in
theorem natural (x y z : T) (hx : y * x = y) (hz : z * y = y) :
    f z * F y = G y * f x := by rw [b.fr, b.fl, hx, hz]

end between
end Corner

namespace Corner
variable (D : Site O) (u : D.Frame)

theorem pair {T S : Type} [Mul T] [Mul S] {a b c : T} {x y z : S}
    (h : a * b = c) (k : x * y = z) : (a, x) * (b, y) = (c, z) :=
  Prod.ext h k

@[instance_reducible]
def tensor : Tensor (cat D u) where
  tObj x y := ⟨D.t x.1 y.1, D.obj_t x.2 y.2⟩
  tMap f g := ⟨D.t f.1 g.1,
    by change D.t _ _ * _ = _; rw [D.tt, f.2.1, g.2.1],
    by change _ * D.t _ _ = _; rw [D.tt, f.2.2, g.2.2]⟩
  tMap_aid x y := rfl
  tMap_seq _ _ _ _ := Subtype.ext (D.tt ..).symm
  add_tMap f g h := Subtype.ext
    (show D.t (f.1 + g.1) h.1 = D.t f.1 h.1 + D.t g.1 h.1 by
      rw [map_add, LinearMap.add_apply])
  tMap_add f g h := Subtype.ext (map_add (D.t f.1) g.1 h.1)
  tAssoc x y z := iso D.assoc (x.1, y.1, z.1)
    (pair (idm _ _) (pair (idm _ _) (idm _ _))) rfl rfl
  tBraid x y := iso D.braid (x.1, y.1) (pair (idm _ _) (idm _ _)) rfl rfl
  tAssoc_nat f g h := Subtype.ext (natural D.assoc _ _ _
    (pair f.2.2 (pair g.2.2 h.2.2)) (pair f.2.1 (pair g.2.1 h.2.1)))
  tBraid_nat f g := Subtype.ext (natural D.braid _ _ _
    (pair f.2.2 g.2.2) (pair f.2.1 g.2.1))
  tSymmetry x y := (iso (p := ⟨D.t x.1 y.1, D.obj_t x.2 y.2⟩)
    (q := ⟨D.t y.1 x.1, D.obj_t y.2 x.2⟩)
    D.braid (x.1, y.1) (pair (idm _ _) (idm _ _)) rfl rfl).hom_inv
  tPentagon x y z w := Subtype.ext (D.pentagon x.2 y.2 z.2 w.2)
  tHexagon x y z := Subtype.ext (D.hexagon x.2 y.2 z.2)
  tUnit := ⟨D.e, D.obj_e⟩
  tLUnit x := iso D.left x.1 (idm _ _) rfl rfl
  tRUnit x := iso D.right x.1 (idm _ _) rfl rfl
  tLUnit_nat f := Subtype.ext (natural D.left _ _ _ f.2.2 f.2.1)
  tRUnit_nat f := Subtype.ext (natural D.right _ _ _ f.2.2 f.2.1)
  tTriangle x y := Subtype.ext (D.triangle x.2 y.2)

end Corner

def Site.venue (D : Site O) (u : D.Frame) : Venue O where
  ac := Corner.cat D u
  tensor := Corner.tensor D u
  scale {x y} a f := (a • (show Corner.hom D x y from f) : Corner.hom D x y)
  scale_add _ _ _ := Subtype.ext (smul_add ..)
  add_scale _ _ _ := Subtype.ext (add_smul ..)
  mul_scale _ _ _ := Subtype.ext (mul_smul ..)
  one_scale f := Subtype.ext (one_smul ..)
  scale_seq _ _ _ := Subtype.ext (mul_smul_comm ..)
  seq_scale _ _ _ := Subtype.ext (smul_mul_assoc ..)
  tMap_scale a f g := Subtype.ext (map_smul (D.t f.1) a g.1)
  scale_tMap a f g := Subtype.ext
    (show D.t (a • f.1) g.1 = a • D.t f.1 g.1 by rw [map_smul, LinearMap.smul_apply])

variable {D : Site O} {u : D.Frame}

section
variable {x y z x' y' : D.venue u}

/-- Read object as idempotent. -/
def spot (x : D.venue u) : D.R := x.1

/-- Read arrow as element of algebra. -/
def stamp (f : Mor x y) : D.R := f.1

theorem spot_obj (x : D.venue u) : D.Obj (spot x) := x.2

theorem stamp_inj : Function.Injective (stamp : Mor x y → _) := fun _ _ => Subtype.ext

@[simp] theorem spot_idem (x : D.venue u) : spot x * spot x = spot x := D.idem x.2

@[simp] theorem spot_stamp (f : Mor x y) : spot y * stamp f = stamp f := f.2.1

@[simp] theorem stamp_spot (f : Mor x y) : stamp f * spot x = stamp f := f.2.2

@[simp] theorem spot_tObj (x y : D.venue u) :
    spot (x ⊗ₒ y) = D.t (spot x) (spot y) := rfl

@[simp] theorem spot_unit :
    spot (tUnit (D.venue u)) = D.e := rfl

@[simp] theorem stamp_add (f g : Mor x y) :
    stamp (f + g) = stamp f + stamp g := rfl

@[simp] theorem stamp_zero :
    stamp (0 : Mor x y) = 0 := rfl

@[simp] theorem stamp_aid (x : D.venue u) :
    stamp (aid x) = spot x := rfl

@[simp] theorem stamp_seq (f : Mor x y) (g : Mor y z) :
    stamp (f ≫ₐ g) = stamp g * stamp f := rfl

@[simp] theorem stamp_tMap (f : Mor x y) (g : Mor x' y') :
    stamp (f ⊗ₐ g) = D.t (stamp f) (stamp g) := rfl

@[simp] theorem stamp_scale (a) (f : Mor x y) :
    stamp ((D.venue u).scale a f) = a • stamp f := rfl

@[simp] theorem stamp_tAssoc_hom (x y z : D.venue u) :
    stamp (tAssoc x y z).hom = D.A (spot x) (spot y) (spot z) := rfl

@[simp] theorem stamp_tAssoc_inv (x y z : D.venue u) :
    stamp (tAssoc x y z).inv = D.Ainv (spot x) (spot y) (spot z) := rfl

@[simp] theorem stamp_tBraid_hom (x y : D.venue u) :
    stamp (tBraid x y).hom = D.B (spot x) (spot y) := rfl

@[simp] theorem stamp_tBraid_inv (x y : D.venue u) :
    stamp (tBraid x y).inv = D.B (spot y) (spot x) := rfl

@[simp] theorem stamp_tLUnit_hom (x : D.venue u) :
    stamp (tLUnit x).hom = D.L (spot x) := rfl

@[simp] theorem stamp_tLUnit_inv (x : D.venue u) :
    stamp (tLUnit x).inv = D.Linv (spot x) := rfl

@[simp] theorem stamp_tRUnit_hom (x : D.venue u) :
    stamp (tRUnit x).hom = D.Rho (spot x) := rfl

@[simp] theorem stamp_tRUnit_inv (x : D.venue u) :
    stamp (tRUnit x).inv = D.Rinv (spot x) := rfl

/-- Identity stamp. -/
def Clear (f : Mor x y) : Prop := stamp f = spot x ∧ stamp f = spot y

namespace Clear
variable {f : Mor x y}

theorem left (h : Clear f) (g : Mor y z) : stamp (f ≫ₐ g) = stamp g := by
  rw [stamp_seq, h.2, stamp_spot]

theorem right (h : Clear f) (g : Mor z x) : stamp (g ≫ₐ f) = stamp g := by
  rw [stamp_seq, h.1, spot_stamp]

theorem aid (x : D.venue u) : Clear (Langlands.aid x) := ⟨rfl, rfl⟩

theorem tensor (h : Clear f) {g : Mor x' y'} (k : Clear g) : Clear (f ⊗ₐ g) :=
  ⟨by rw [stamp_tMap, h.1, k.1, spot_tObj], by rw [stamp_tMap, h.2, k.2, spot_tObj]⟩

end Clear

def spotIso (h : spot y = spot x) : IsoA x y where
  hom := ⟨spot y, (spot_idem y), by change spot y * spot x = _; rw [h, spot_idem]⟩
  inv := ⟨spot y, by change spot x * spot y = _; rw [h, spot_idem], (spot_idem y)⟩
  hom_inv := stamp_inj ((spot_idem y).trans h)
  inv_hom := stamp_inj (spot_idem y)

theorem clear_spotIso (h : spot y = spot x) : Clear (spotIso h).hom := ⟨h, rfl⟩

end

/-- Present a strict tensor functor into the corner category by stamps. -/
structure Script (C : Ac) [Tensor C] (D : Site O) where
  map {x y : C} : Mor x y → D.R
  obj (x) : D.Obj (map (aid x))
  add {x y} (f g : Mor x y) : map (f + g) = map f + map g
  seq {x y z} (f : Mor x y) (g : Mor y z) : map (f ≫ₐ g) = map g * map f
  unit : map (aid (tUnit C)) = D.e
  t {x y z w} (f : Mor x y) (g : Mor z w) : map (f ⊗ₐ g) = D.t (map f) (map g)
  L (x) : map (tLUnit x).hom = D.L (map (aid x))
  R (x) : map (tRUnit x).hom = D.Rho (map (aid x))
  B (x y) : map (tBraid x y).hom = D.B (map (aid x)) (map (aid y))
  A (x y z) : map (tAssoc x y z).hom = D.A (map (aid x)) (map (aid y)) (map (aid z))

namespace Script
variable {C : Ac} [Tensor C] (s : Script C D) (v : D.Frame)

def af : AF C (D.venue v) where
  obj x := ⟨s.map (aid x), s.obj x⟩
  map f := ⟨s.map f, (s.seq ..).symm.trans (congrArg _ (Mor.seq_aid _)),
    (s.seq ..).symm.trans (congrArg _ (Mor.aid_seq _))⟩
  map_aid _ := rfl
  map_add _ _ := Subtype.ext (s.add ..)
  map_seq _ _ := Subtype.ext (s.seq ..)

def mul (x y) : IsoA (s.af v x ⊗ₒ s.af v y) (s.af v (x ⊗ₒ y)) :=
  spotIso (by
    change s.map (aid _) = _
    rw [← tMap_aid, s.t]
    rfl)

theorem clear (x y) : Clear (s.mul v x y).hom := clear_spotIso _

def tfun : TFun C (D.venue v) where
  toAF := s.af v
  mul := s.mul v
  mul_nat f g := by
    apply stamp_inj
    rw [(s.clear ..).right, (s.clear ..).left]
    exact (s.t ..).symm
  assoc x y z := by
    apply stamp_inj
    rw [((s.clear ..).tensor (Clear.aid _)).left, (s.clear ..).left]
    rw [← Mor.seq_assoc, (s.clear ..).right, ((Clear.aid _).tensor (s.clear ..)).right]
    exact s.A ..
  braid x y := by
    apply stamp_inj
    rw [(s.clear ..).left, (s.clear ..).right]
    exact s.B ..
  unit := spotIso s.unit
  lunit x := by
    apply stamp_inj
    erw [((clear_spotIso _).tensor (Clear.aid _)).left, (s.clear ..).left]
    exact s.L ..
  runit x := by
    apply stamp_inj
    erw [((Clear.aid _).tensor (clear_spotIso _)).left, (s.clear ..).left]
    exact s.R ..

end Script

namespace Site.Hom
variable {E : Site O} (f : D.Hom E) (u : D.Frame) (v : E.Frame)

def script : Script (D.venue u) E where
  map a := f (stamp a)
  obj x := f.obj (spot_obj x)
  add a b := map_add f.map (stamp a) (stamp b)
  seq a b := f.mul (stamp b) (stamp a)
  unit := f.e
  t _ _ := f.t ..
  L _ := f.L ..
  R _ := f.Rho ..
  B _ _ := f.B ..
  A _ _ _ := f.A ..

def tfun : TFun (D.venue u) (E.venue v) :=
  (f.script u).tfun v

theorem linear : VLinear (f.tfun u v) := fun _ _ a g =>
  stamp_inj (f.map.map_smul a (stamp g))

@[simp] theorem spot_tfun (x : D.venue u) : spot (f.tfun u v x) = f (spot x) := rfl

@[simp] theorem stamp_tfun {x y : D.venue u} (g : Mor x y) :
    stamp ((f.tfun u v).map g) = f (stamp g) := rfl

theorem clear_mul (x y) : Clear ((f.tfun u v).mul x y).hom :=
  (f.script u).clear ..

theorem clear_unit : Clear (f.tfun u v).unit.hom := ⟨f.e, rfl⟩

end Site.Hom

end OAI.NumberTheory.Langlands.BlochKato.Price
