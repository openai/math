module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Defs
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Tensor

/-!
# Tensor-compatible data for assembling the five-cable test

A wire can be fed into a circuit, specializing an index to finitely
many fine mask tiles. This file handles the core data (not circuit
nodes). A companion handles factoring through nodes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

abbrev Tile := Fin 4 → {m : Mask // MeasurableSet m}

def Tile.left (m : Tile) : Masks := ((m 0).1, (m 1).1)
def Tile.right (m : Tile) : Masks := ((m 2).1, (m 3).1)
lemma Tile.bleft (m : Tile) : Borel m.left := ⟨(m 0).2,(m 1).2⟩
lemma Tile.bright (m : Tile) : Borel m.right := ⟨(m 2).2,(m 3).2⟩
def Tile.Away (m n : Tile) : Prop := ∃ i, Disjoint (m i).1 (n i).1

lemma Tile.Away.apart {m n} (h : Tile.Away m n) :
    Apart m.left n.left ∨ Apart m.right n.right := by
  obtain ⟨i,h⟩ := h
  fin_cases i
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

@[ext] structure Wire (T : Tower) (C : Sheet) (J : Type) where
  src : Cable T C
  pkt : J → Cable T C
  aux : Cable T C
  f : Tile → J → Widths → C.Arr
  r : Widths → C.Arr
  sep : Tile → Widths → C.Arr
  hom m j : src.Hom (pkt j) 1 (f m j)
  epic : aux.Epic src 1 r
  lift m : aux.Hom src 1 (sep m)
  same {c} : Above 1 c → ∀ m j, f m j c ⊚ sep m c = f m j c ⊚ r c

namespace Wire

variable {T : Tower} {C : Sheet} {J : Type} {c : Widths}

/-- Data access to all of a given cable. -/
def all (src : Cable T C) : Wire T C J where
  src := src
  aux := src
  pkt _ := src
  f _ _ := src.id
  r := src.id
  sep _ := src.id
  hom _ _ := src.hom_id _
  epic := src.epic_id _
  lift _ := src.hom_id _
  same _ _ _ := rfl

lemma plug (X : Wire T C J) (hc : Above 1 c) (m n j) :
    (X.sep n c).tgt = (X.f m j c).src :=
  ((X.lift n).on hc).tgt.trans ((X.hom m j).on hc).src.symm

lemma plug' (X : Wire T C J) (hc : Above 1 c) (m j) :
    (X.r c).tgt = (X.f m j c).src :=
  (X.epic.on hc).tgt.trans ((X.hom m j).on hc).src.symm

def Mutes (X : Wire T C J) (m n : Tile) : Prop :=
  ∀ ⦃c⦄, Above 1 c → ∀ j,
    X.f m j c ⊚ X.sep n c = (X.aux.obj c).zero ((X.pkt j).obj c)

variable [C.Tensor] [C.RightExact]

instance : Mul (Wire T C J) where
  mul X Y := {
    src := X.src * Y.src
    aux := X.aux * Y.aux
    pkt := X.pkt * Y.pkt
    f := X.f * Y.f
    sep := X.sep * Y.sep
    r := X.r * Y.r
    hom m j := (X.hom m j).mul (Y.hom m j)
    lift m := (X.lift m).mul (Y.lift m)
    epic := X.epic.mul Y.epic
    same hc m j := by
      simp only [Pi.mul_apply]
      rw [← Arr.comp_mul_comp (X.plug hc ..) (Y.plug hc ..),
        ← Arr.comp_mul_comp (X.plug' hc ..) (Y.plug' hc ..),
        X.same hc, Y.same hc]
  }

variable (X Y : Wire T C J)

@[simp] lemma src_mul : (X * Y).src = X.src * Y.src := rfl
@[simp] lemma aux_mul : (X * Y).aux = X.aux * Y.aux := rfl
@[simp] lemma pkt_mul : (X * Y).pkt = X.pkt * Y.pkt := rfl
@[simp] lemma f_mul : (X * Y).f = X.f * Y.f := rfl
@[simp] lemma r_mul : (X * Y).r = X.r * Y.r := rfl
@[simp] lemma sep_mul : (X * Y).sep = X.sep * Y.sep := rfl

instance : Semigroup (Wire T C J) where
  mul_assoc x y z := by
    apply Wire.ext <;> simp only [src_mul, aux_mul, pkt_mul, f_mul, r_mul, sep_mul, mul_assoc]

lemma all_mul (A B : Cable T C) :
    all (A * B) = (all A : Wire T C J) * all B := by
  apply Wire.ext <;> try rfl
  · funext m j c; exact Ob.id_mul _ _
  · funext c; exact Ob.id_mul _ _
  · funext m c; exact Ob.id_mul _ _

lemma mutes_mul {m n} (h : X.Mutes m n ∨ Y.Mutes m n) : (X*Y).Mutes m n := by
  intro c hc j
  simp only [aux_mul, pkt_mul, f_mul, sep_mul, Pi.mul_apply, Cable.obj_mul]
  rw [← Arr.comp_mul_comp (X.plug hc ..) (Y.plug hc ..)]
  rcases h with h|h
  · have on := ((Y.hom m j).on hc).comp ((Y.lift n).on hc)
    rw [h hc j, Arr.zero_mul_arr, on.src, on.tgt]
  · have on := ((X.hom m j).on hc).comp ((X.lift n).on hc)
    rw [h hc j, Arr.mul_zero_arr, on.src, on.tgt]

end Wire

variable [EvalTheory] {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB] {J : Type}
    {v : W.Place} {ω : v.Ev} {d : ℝ} {Y : Tests T W.C} {c : Widths}

structure Wire.Sound (X : Wire T W.C J) (v : W.Place) (d : ℝ) (S : Finset ℕ) : Prop where
  src : X.src.Sound (v.Flat d) S 1
  aux : X.aux.Sound (v.Flat d) S 1
  pkt (j) : (X.pkt j).Sound (v.Flat d) S 1

theorem Wire.Sound.mul [EvalFlatTheory] [Pen.Laws] [T.Laws] [W.C.Compatible KB]
    {X Z : Wire T W.C J} {S U}
    (hx : X.Sound v d S) (hz : Z.Sound v d U) (hd : 0 ≤ d) (h : Disjoint S U) :
    (X * Z).Sound v d (S ∪ U) where
  src := hx.src.mul hz.src hd h
  aux := hx.aux.mul hz.aux hd h
  pkt j := (hx.pkt j).mul (hz.pkt j) hd h

namespace Shuttle.Valid

variable {L : Shuttle T W.C J} {y : ℕ} (h : L.Valid d ω y)
include h

lemma signal (j) {m} (hm : Borel m) :
    L.src.Hom (L.pkt j) 1 (L.signal j m) :=
  (h.sector j).comp ((h.read j).comp ((h.act hm).mono zero_le_one))

variable {π : Tile → Masks} (hp : ∀ m, Borel (π m))
include hp

def wire : Wire T W.C J where
  src := L.src
  aux := L.aux
  pkt := L.pkt
  f m j := L.signal j (π m)
  r := L.r
  sep m := L.sep (π m)
  hom m j := h.signal _ (hp m)
  lift m := (h.sep (hp m)).mono zero_le_one
  epic := h.r.mono zero_le_one
  same hc m _ := by simp [Shuttle.signal, Arr.comp_assoc, h.same hc (hp m)]

theorem sound : (h.wire hp).Sound v d {y} where
  src := h.src.mono zero_le_one
  aux := h.aux.mono zero_le_one
  pkt := h.pkt

theorem mutes {m n} (hne : Apart (π m) (π n)) : (h.wire hp).Mutes m n := by
  intro c hc j
  simp [wire, Shuttle.signal, Arr.comp_assoc, h.diff hc (hp m) (hp n) hne,
    Arr.comp_zero, ((h.sector j).on hc).tgt]

end Shuttle.Valid

namespace Rail.Valid

variable {A : Rail T W.C J} {z : ℕ} (h : A.Valid d ω z)
include h

def wire : Wire T W.C J where
  src := A.src
  aux := A.src
  pkt := A.pkt
  f _ := A.read
  r := A.src.id
  sep _ := A.src.id
  hom _ j := (h.read j).toHom
  lift _ := A.src.hom_id _
  epic := A.src.epic_id _
  same _ _ _ := rfl

theorem sound : h.wire.Sound v d {z} where
  src := h.src
  aux := h.src
  pkt := h.pkt

end Rail.Valid

namespace Bench.Valid

variable {F : Bench T W.C J} (h : F.Valid d ω)
include h

/-- Group the two vertical systems on the left. -/
def wire : Wire T W.C J :=
  (h.left.wire Tile.bleft * h.right.wire Tile.bright) *
  (h.a.wire * h.b.wire * h.c.wire)

theorem mutes {m n} (hne : Tile.Away m n) : h.wire.Mutes m n :=
  Wire.mutes_mul _ _ (.inl <| Wire.mutes_mul _ _ <|
    hne.apart.imp (h.left.mutes _) (h.right.mutes _))

variable [EvalFlatTheory] [Pen.Laws] [T.Laws] [W.C.Compatible KB]

theorem sound (hd : 0 ≤ d) : h.wire.Sound v d F.x.supp := by
  have eq : F.x.supp = ({F.x.y} ∪ {F.x.w}) ∪ ({F.x.z0} ∪ {F.x.z1} ∪ {F.x.z2}) := by
    ext; simp only [Axes.supp, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_assoc]
  have hn := h.axes.nodup
  simp at hn
  rw [eq]
  refine ((h.left.sound _).mul (h.right.sound _) hd ?_).mul
    ((h.a.sound.mul h.b.sound hd ?_).mul h.c.sound hd ?_) hd ?_
  all_goals simp; grind

end Bench.Valid
end OAI.NumberTheory.BSD.RADCOM.Braid
