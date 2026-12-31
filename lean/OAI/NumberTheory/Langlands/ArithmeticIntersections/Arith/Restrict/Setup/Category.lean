module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Closed
import OAI.NumberTheory.Langlands.AFExact

/-!
# The restricted abelian category
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

namespace Setup
variable {R : Arith} {D : Set R.Token} (p : Setup D) {s : Side}

abbrev Ob (D : Set R.Token) (s : Side) := {X // Token.obj s X ∈ D}

def H (X Y : Ob D s) : AddSubgroup (Mor X.1 Y.1) where
  carrier := {f | p.scene.Ok (p.scene.seed X.2) (p.scene.seed Y.2) f}
  zero_mem' := p.laws.zero
  neg_mem' := p.laws.neg
  add_mem' a b := p.laws.add a b

structure Plus (X Y : Ob D s) where
  Z : Ob D s
  i : p.H X Z
  j : p.H Y Z
  l : p.H Z X
  r : p.H Z Y
  il : i.val ≫ₐ l.val = aid _
  ir : i.val ≫ₐ r.val = 0
  jl : j.val ≫ₐ l.val = 0
  jr : j.val ≫ₐ r.val = aid _
  total : l.val ≫ₐ i.val + r.val ≫ₐ j.val = aid _

def plus (X Y : Ob D s) : p.Plus X Y := by
  apply Classical.choice
  obtain ⟨Z, i, j, l, r, hi, hj, hl, hr, a, b, c, d, e⟩ := p.closed.bip X.2 Y.2
  exact ⟨⟨⟨Z, (p.closed.ends _ hi).2⟩, ⟨i, p.laws.arr.mpr hi⟩, ⟨j, p.laws.arr.mpr hj⟩,
    ⟨l, p.laws.arr.mpr hl⟩, ⟨r, p.laws.arr.mpr hr⟩, a, b, c, d, e⟩⟩


def cat (s : Side) : Ac where
  Carrier := Ob D s
  Hom X Y := ↥(p.H X Y)
  id _ := ⟨aid _, p.laws.identity⟩
  seq f g := ⟨_, p.laws.comp f.property g.property⟩
  id_seq _ := Subtype.ext (Mor.aid_seq _)
  seq_id _ := Subtype.ext (Mor.seq_aid _)
  seq_assoc _ _ _ := Subtype.ext (Mor.seq_assoc ..)
  add_seq _ _ _ := Subtype.ext (Mor.add_seq ..)
  seq_add _ _ _ := Subtype.ext (Mor.seq_add ..)
  zero := ⟨_, (p.closed.zero s).choose_spec.1⟩
  id_zero := Subtype.ext (p.closed.zero s).choose_spec.2
  plus X Y := (p.plus X Y).Z
  fst := (p.plus _ _).l
  snd := (p.plus _ _).r
  inl := (p.plus _ _).i
  inr := (p.plus _ _).j
  inl_fst X Y := Subtype.ext (p.plus X Y).il
  inl_snd X Y := Subtype.ext (p.plus X Y).ir
  inr_fst X Y := Subtype.ext (p.plus X Y).jl
  inr_snd X Y := Subtype.ext (p.plus X Y).jr
  total X Y := Subtype.ext (p.plus X Y).total

/-- Inclusion. -/
def inc : AF (p.cat s) (s.cat R) where
  obj X := X.1
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {X Y : p.cat s}

theorem faithful : Injective (p.inc.map (X := X) (Y := Y)) := fun _ _ => Subtype.ext

def tag (X : p.cat s) : p.scene.Tag (p.inc X) := p.scene.seed X.2


theorem ok (f : Mor X Y) : p.scene.Ok (p.tag X) (p.tag Y) (p.inc.map f) := f.2

theorem mem (f : Mor X Y) : Token.arr s (p.inc.map f) ∈ D := p.laws.arr.mp (p.ok f)

def lift (f : Mor (p.inc X) (p.inc Y))
    (h : p.scene.Ok (p.tag X) (p.tag Y) f) : Mor X Y := ⟨f, h⟩

def ofMem (f : Mor (p.inc X) (p.inc Y)) (h : Token.arr s f ∈ D) : Mor X Y :=
  p.lift f (p.laws.arr.mpr h)

instance (s : Side) : Abel (p.cat s) where
  model := {
    El := fun X => El (p.inc X)
    act := fun f => (p.inc.map f).addHom
    act_aid := fun x => Mor.aid_apply x
    act_seq := fun f g => Mor.seq_apply (p.inc.map f) (p.inc.map g)
    act_add := fun f g => Mor.add_apply (p.inc.map f) (p.inc.map g)
  }
  good := {
    faithful := fun _ _ h => p.faithful (Mor.ext h)
    hasKer := by
      intro X Y f
      obtain ⟨K, i, h, a, b⟩ := (p.closed.kernels X.2 Y.2 (p.mem f)).1
      exact ⟨⟨K, (p.closed.ends _ h).1⟩, p.ofMem _ h, a, b⟩
    hasCoker := by
      intro X Y f
      obtain ⟨Q, q, h, a, b⟩ := (p.closed.kernels X.2 Y.2 (p.mem f)).2
      exact ⟨⟨Q, (p.closed.ends _ h).2⟩, p.ofMem _ h, a, b⟩
    reflects := by
      intro X Y f hf
      obtain ⟨g, a, b⟩ := Abel.good.reflects (p.inc.map f) hf
      refine ⟨p.lift g ?_, p.faithful a, p.faithful b⟩
      apply p.laws.mono (p.ok f) hf.1
      rw [b]
      exact p.laws.identity
  }

theorem exact (s : Side) : (p.inc (s := s)).Exact := by
  rintro X Y Z f g ⟨a, b, c⟩
  exact ⟨a, b, c⟩


theorem isIso_iff (f : Mor X Y) : f.IsIso ↔ (p.inc.map f).IsIso := by
  rw [Mor.isIso_iff, Mor.isIso_iff]; rfl

instance (s : Side) : QLinear (p.cat s) where
  isIso_nsmul_aid X n h := by
    have : QLinear (s.cat R) := match s with
      | .c => R.qlinearC
      | .g => R.qlinearG
    rw [p.isIso_iff, show p.inc.map (n • aid X) = n • aid (p.inc X) from rfl]
    exact QLinear.isIso_nsmul_aid _ n h

end Setup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
