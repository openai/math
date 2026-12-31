module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Flip
public import OAI.NumberTheory.Langlands.BlochKato.Price.Rate
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
import OAI.NumberTheory.Langlands.EquivBasic

/-! # Installing a site and its opposite at two positions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Studio

open scoped Ac
variable {O I : Type} [CommRing O] {i j : I} {D : Site O}

/-- A local category with its action on the space of integral coupons D.R.
We eventually install the input station (opposite of D, action by right
multiplication) and the output station (D, left multiplication) at named
slots. This intermediate record packages that dependent elimination. -/
structure Station (D : Site O) where
  S : Site O
  frame : S.Frame
  act : S.R →ₛₗ[algebraMap O O] Module.End O D.R
  law (x y) : act (x * y) = act x * act y
  e : act S.e D.e = D.e
  nat (a b x y) : act (S.t a b) (D.t x y) = D.t (act a x) (act b y)
  support (x : D.R) : ∃ a, S.Obj a ∧ act a x = x
  price (t : D.Rate) (a x) : t.val (act a x) ≤ t.val x

abbrev Station.venue (s : Station D) := s.S.venue s.frame

def dst (u : D.Frame) : Station D where
  S := D
  frame := u
  act := {
    toFun := LinearMap.mulLeft O
    map_add' := fun a b => LinearMap.ext fun x => add_mul a b x
    map_smul' := fun a b => LinearMap.ext fun x => smul_mul_assoc a b x
  }
  law x y := LinearMap.ext fun z => mul_assoc x y z
  e := D.idem D.obj_e
  nat a b x y := D.tt a b x y
  support x := by obtain ⟨a, h, f, _⟩ := D.units x x; exact ⟨a, h, f.1⟩
  price t a x := t.left a x

open MulOpposite

def src (u : D.Frame) : Station D where
  S := D.op u
  frame := D.opFrame u
  act := {
    toFun := fun a => LinearMap.mulRight O (unop a)
    map_add' := fun a b => LinearMap.ext fun x => mul_add x (unop a) (unop b)
    map_smul' := fun a b => LinearMap.ext fun x => mul_smul_comm a x (unop b)
  }
  law x y := LinearMap.ext fun z => (mul_assoc z (unop y) (unop x)).symm
  e := D.idem D.obj_e
  nat a b x y := D.tt x y (unop a) (unop b)
  support x := by obtain ⟨a, h, f, _⟩ := D.units x x; exact ⟨op a, h, f.2⟩
  price t a x := t.right x (unop a)

lemma commute {u : D.Frame} (a b : Station D) (ha : a = src u) (hb : b = dst u)
    (x y) : Commute (a.act x) (b.act y) := by
  subst a b
  exact LinearMap.ext fun z => mul_assoc y z (unop x)

/-- Port identifications, spelling out structural compatibility for
actions on regular bimodule. -/
structure Links (u : D.Frame) (a b : Station D) where
  A : TFun (D.venue u) b.venue
  B : TFun (D.venue u).ac.op a.venue
  linear : VLinear A
  linearB : VLinear (C := (D.venue u).op) B
  equiv : A.IsEquiv
  equivB : B.IsEquiv
  left {X Y} (f : Mor X Y) (v) : b.act (stamp (A.map f)) v = stamp f * v
  right {X Y : D.venue u} (f : Mor X Y) (v) : a.act (stamp (B.map f.op)) v = v * stamp f
  gate_unit :
    D.e = a.act (stamp B.unit.hom) (b.act (stamp A.unit.hom) D.e)
  gate_mul {X Y Z W : D.venue u} (f : Mor X Y) (g : Mor Z W) :
    stamp (f ⊗ₐ g) = a.act (stamp (B.mul X.op Z.op).hom)
      (b.act (stamp (A.mul Y W).hom) (D.t (stamp f) (stamp g)))

theorem flip_equiv (u : D.Frame) : (D.toOp u).IsEquiv where
  full x y f :=
    ⟨(show Mor y.unop x.unop from ⟨unop f.1, congrArg unop f.2.2, congrArg unop f.2.1⟩).op, rfl⟩
  faithful {_ _ f g} h :=
    stamp_inj (congrArg unop (congrArg stamp h)) (a₁ := f.unop) (a₂ := g.unop)
  essSurj x :=
    ⟨(show D.venue u from ⟨unop x.1, x.2⟩).op, ⟨IsoA.refl x⟩⟩

theorem links {u : D.Frame} (a b : Station D) (ha : a = src u) (hb : b = dst u) :
    Nonempty (Links u a b) := by
  subst a b
  exact ⟨{
    A := TFun.id (D.venue u)
    B := D.toOp u
    linear := fun _ _ _ _ => rfl
    linearB := D.toOp_linear u
    equiv := AF.IsEquiv.id (D.venue u)
    equivB := flip_equiv u
    left := fun _ _ => rfl
    right := fun _ _ => rfl
    gate_unit := by
      change D.e = D.e * D.e * D.e
      rw [D.idem D.obj_e, D.idem D.obj_e]
    gate_mul := fun {X Y Z W} f g => by
      change stamp (f ⊗ₐ g) = spot (Y ⊗ₒ W) * stamp (f ⊗ₐ g) * spot (X ⊗ₒ Z)
      rw [spot_stamp, stamp_spot]
  }⟩

structure Plan (u : D.Frame) (i j : I) where
  d : i ≠ j
  atSite : ({i, j} : Set I) → Station D
  src_eq : atSite (input i j) = src u
  dst_eq : atSite (output i j) = dst u

theorem plan (u : D.Frame) (d : i ≠ j) : Nonempty (Plan u i j) := by
  classical
  exact ⟨⟨d, fun l => if l.val = i then src u else dst u,
    ite_eq_left rfl, ite_eq_right d.symm⟩⟩

theorem either (l : ({i, j} : Set I)) :
    l = input i j ∨ l = output i j :=
  (Set.mem_insert_iff.mp l.2).imp Subtype.ext Subtype.ext

namespace Plan
variable {u : D.Frame} (p : Plan u i j)

def base : Base O O ({i, j} : Set I) where
  S l := (p.atSite l).S
  V := D.R
  act l := (p.atSite l).act
  law l := (p.atSite l).law
  commute {l n} h := by
    rcases either l with rfl|rfl <;> rcases either n with rfl|rfl
    · exact (h rfl).elim
    · exact commute _ _ p.src_eq p.dst_eq
    · exact fun x y => (commute _ _ p.src_eq p.dst_eq y x).symm
    · exact (h rfl).elim
  u := D.e
  t := D.t

def conf : Links u (p.atSite (input i j)) (p.atSite (output i j)) :=
  (links _ _ p.src_eq p.dst_eq).some

variable (v : p.base.Valid)

def pre (v : p.base.Valid) : Pre O O ({i, j} : Set I) :=
  ⟨p.base, v, fun l => (p.atSite l).frame⟩

def scene :
    PairMap (p.pre v) (input i j) (output i j) p.conf.B p.conf.A where
  ne := fun h => p.d (congrArg Subtype.val h)
  val := AddMonoidHom.mk' stamp stamp_add
  lives _ := fun l h => (h l.2).elim
  pre f g := (p.conf.right f (stamp g)).symm
  post f g := (p.conf.left g (stamp f)).symm
  tensor f g := p.conf.gate_mul f g
  unit := p.conf.gate_unit

lemma dst_aid (Y) (x : D.R) :
    (p.pre v).act (output i j) (spot (p.conf.A Y)) x = spot Y * x := by
  have h := p.conf.left (aid Y) x
  rw [AF.map_aid, stamp_aid, stamp_aid] at h
  exact h

lemma src_aid (X : D.venue u) (x : D.R) :
    (p.pre v).act (input i j) (spot (p.conf.B X.op)) x = x * spot X := by
  have h := p.conf.right (aid X) x
  rw [Mor.op_aid, AF.map_aid, stamp_aid, stamp_aid] at h
  exact h

lemma gate_stamp (X Y : D.venue u) (x : D.R) :
    ∃ f : Mor X Y,
      (p.pre v).gate (input i j) (output i j)
        (spot (p.conf.B X.op)) (spot (p.conf.A Y)) x = stamp f := by
  erw [Pre.gate_apply, p.dst_aid, p.src_aid]
  exact ⟨Rank.pinch X Y x, rfl⟩

end Plan
end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Studio
