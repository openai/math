module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Palette.Matrix
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Wires in the matrix algebra

A wire is an embedding supported on an idempotent of the matrix
algebra, exhibited via isomorphism to a port. Tensor of wires;
additive closure of represented idempotents.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Palette

open scoped Ac

variable {O : Type} [CommRing O] {C : Venue O}

structure Wire (P : Palette C) (X : C) where
  i : P.I
  iso : IsoA X (P.obj i)
  put : P.Mat
  get : P.Mat
  gp : get * put = P.bar i
  put_bar : put * P.bar i = put
  bar_get : P.bar i * get = get

variable {P : Palette C} {X Y Z X' Y' : C}

def draw (a : P.Wire X) (b : P.Wire Y) (f : Mor X Y) : P.Mat :=
  b.put * P.slot (a.iso.inv ≫ₐ f ≫ₐ b.iso.hom) * a.get

theorem draw_add (a : P.Wire X) (b : P.Wire Y) (f g : Mor X Y) :
    draw a b (f+g) = draw a b f + draw a b g := by
  simp only [draw, Mor.add_seq, Mor.seq_add, map_add, mul_add, add_mul]

theorem draw_zero (a : P.Wire X) (b : P.Wire Y) :
    draw a b 0 = 0 := by simp [draw]

theorem draw_scale (a : P.Wire X) (b : P.Wire Y) (r) (f : Mor X Y) :
    draw a b (C.scale r f) = P.action r (draw a b f) := by
  rw [draw, draw, C.scale_seq, C.seq_scale, ← action_slot, mul_act, act_mul]

theorem draw_mul (a : P.Wire X) (b : P.Wire Y) (c : P.Wire Z)
    (f : Mor X Y) (g : Mor Y Z) :
    draw b c g * draw a b f = draw a c (f ≫ₐ g) := by
  rw [draw, draw, draw, mul_assoc, ← mul_assoc b.get, ← mul_assoc b.get, b.gp,
    (P.corner_in _).1, ← mul_assoc, mul_assoc c.put, ← slot_seq]
  simp only [Mor.seq_assoc, IsoA.hom_inv_seq]

theorem recover (a : P.Wire X) (b : P.Wire Y) (f : Mor X Y) :
    b.get * draw a b f * a.put = P.slot (a.iso.inv ≫ₐ f ≫ₐ b.iso.hom) := by
  rw [draw, ← mul_assoc b.get, ← mul_assoc b.get, b.gp, (P.corner_in _).1,
    mul_assoc, a.gp, (P.corner_in _).2]

theorem draw_inj (a : P.Wire X) (b : P.Wire Y) : Function.Injective (draw a b) := by
  intro f g h
  replace h := congrArg (fun z => b.get * z * a.put) h
  rw [recover, recover] at h
  replace h := congrArg (fun z => a.iso.hom ≫ₐ z ≫ₐ b.iso.inv) (P.slot_injective h)
  simpa only [Mor.seq_assoc, IsoA.hom_inv_seq, IsoA.hom_inv, Mor.seq_aid] using h

def dot (a : P.Wire X) := draw a a (aid X)

theorem dot_eq (a : P.Wire X) : dot a = a.put * a.get := by
  rw [dot, draw, Mor.aid_seq, IsoA.inv_hom, a.put_bar]

theorem draw_full (a : P.Wire X) (b : P.Wire Y) (x : P.Mat)
    (hb : dot b * x = x) (ha : x * dot a = x) :
    ∃ f : Mor X Y, draw a b f = x := by
  obtain ⟨g, hg⟩ := P.corner_full a.i b.i (b.get * x * a.put)
  refine ⟨a.iso.hom ≫ₐ g ≫ₐ b.iso.inv, ?_⟩
  simp only [draw, Mor.seq_assoc, IsoA.inv_hom_seq, IsoA.inv_hom, Mor.seq_aid, hg]
  rw [← mul_assoc b.put, ← mul_assoc b.put, b.put_bar, mul_assoc _ (P.bar _), a.bar_get,
    ← mul_assoc b.put, ← mul_assoc b.put, ← dot_eq, hb, mul_assoc, ← dot_eq, ha]

def join (a : P.Wire X) (b : P.Wire Y) : P.Wire (X ⊗ₒ Y) where
  i := P.pair a.i b.i
  iso := (a.iso.tensor b.iso).trans (P.merge ..)
  put := P.loom a.put b.put
  get := P.loom a.get b.get
  gp := by rw [← loom_mul, a.gp, b.gp, loom_bar]
  put_bar := by rw [← loom_bar, ← loom_mul, a.put_bar, b.put_bar]
  bar_get := by rw [← loom_bar, ← loom_mul, a.bar_get, b.bar_get]

theorem draw_tensor (a : P.Wire X) (b : P.Wire Y) (c : P.Wire X') (d : P.Wire Y')
    (f : Mor X Y) (g : Mor X' Y') :
    P.loom (draw a b f) (draw c d g) = draw (join a c) (join b d) (f ⊗ₐ g) := by
  simp only [draw, loom_mul, loom_slot, braidSlot, join, IsoA.trans, IsoA.tensor, tMap_seq, Mor.seq_assoc]
  rfl

def Obj (P : Palette C) (p : P.Mat) : Prop :=
  ∃ (X : C) (a : P.Wire X), dot a = p

theorem obj_dot (a : P.Wire X) : P.Obj (dot a) := ⟨_, a, rfl⟩

theorem idem {p} (h : P.Obj p) : p * p = p := by
  obtain ⟨X, a, rfl⟩ := h
  rw [dot, draw_mul, Mor.aid_seq]

theorem obj_loom {p q} (h : P.Obj p) (k : P.Obj q) : P.Obj (P.loom p q) := by
  obtain ⟨X, a, rfl⟩ := h
  obtain ⟨Y, b, rfl⟩ := k
  rw [dot, dot, draw_tensor, tMap_aid]
  exact obj_dot _

def port (P : Palette C) (i : P.I) : P.Wire (P.obj i) where
  i := i
  iso := IsoA.refl _
  put := P.bar i
  get := P.bar i
  gp := (P.corner_in _).1
  put_bar := (P.corner_in _).1
  bar_get := (P.corner_in _).1

theorem dot_port (P : Palette C) (i) : dot (P.port i) = P.bar i :=
  (dot_eq _).trans (P.corner_in _).1

theorem obj_bar (P : Palette C) (i) : P.Obj (P.bar i) := ⟨_, P.port i, P.dot_port i⟩

-- Closure under orthogonal sums.

theorem relocate (a : P.Wire X) (u v : P.Mat) (h : v * u = dot a)
    (hu : u * dot a = u) : P.Obj (u*v) := by
  let b : P.Wire X :=
    { i := a.i
      iso := a.iso
      put := u*a.put
      get := a.get*v
      gp := by rw [mul_assoc, ← mul_assoc v, h, dot_eq, mul_assoc, a.gp, a.put_bar, a.gp]
      put_bar := by rw [mul_assoc, a.put_bar]
      bar_get := by rw [← mul_assoc, a.bar_get] }
  refine ⟨_, b, (dot_eq _).trans ?_⟩
  change u*a.put * (a.get*v) = _
  rw [mul_assoc, ← mul_assoc a.put, ← dot_eq, ← mul_assoc, hu]

theorem cross (a : P.Wire X) (b : P.Wire Y) (c : P.Wire X') (d : P.Wire Y')
    (f : Mor X Y) (g : Mor X' Y') (h : dot a * dot d = 0) :
    draw a b f * draw c d g = 0 := by
  have h₁ : draw a b f * dot a = _ := (draw_mul ..).trans (congrArg _ (Mor.aid_seq _))
  have h₂ : dot d * draw c d g = _ := (draw_mul ..).trans (congrArg _ (Mor.seq_aid _))
  rw [← h₁, ← h₂, mul_assoc, ← mul_assoc (dot a), h, zero_mul, mul_zero]

variable (e : ∀ Z, Nonempty (P.Wire Z))
include e

theorem obj_zero : P.Obj 0 := by
  obtain ⟨a⟩ := e C.ac.zero
  refine ⟨_, a, ?_⟩
  erw [dot, show aid _ = 0 from C.ac.id_zero, draw_zero]

theorem obj_add {p q} (hp : P.Obj p) (hq : P.Obj q) (hpq : p*q = 0) (hqp : q*p = 0) :
    P.Obj (p+q) := by
  obtain ⟨X, a, rfl⟩ := hp
  obtain ⟨Y, b, rfl⟩ := hq
  obtain ⟨c⟩ := e (bip X Y)
  let u := draw c a bip.fst + draw c b bip.snd
  let v := draw a c bip.inl + draw b c bip.inr
  have uv : u * v = dot a + dot b := by
    simp only [u, v, add_mul, mul_add, draw_mul, bip.inl_fst, bip.inl_snd, bip.inr_fst,
      bip.inr_snd, draw_zero, zero_add, add_zero, dot]
  rw [← uv]
  refine relocate c _ _ ?_ ?_
  · unfold u v
    rw [add_mul, mul_add, mul_add, cross a c c b _ _ hpq, cross b c c a _ _ hqp,
      add_zero, zero_add, draw_mul, draw_mul, ← draw_add, bip.total]
    rfl
  · simp only [u, add_mul, dot, draw_mul, Mor.aid_seq]

theorem obj_sum_bar (t : Finset P.I) : P.Obj (∑ i ∈ t, P.bar i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact obj_zero e
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    refine obj_add e (P.obj_bar _) ih ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero (fun j hj => P.mismatch _ _ (by rintro rfl; contradiction))
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero (fun j hj => P.mismatch _ _ (by rintro rfl; contradiction))

theorem units (x y : P.Mat) :
    ∃ p, P.Obj p ∧ (p*x=x ∧ x*p=x) ∧ p*y=y ∧ y*p=y := by
  classical
  obtain ⟨t, h⟩ := P.backing {x, y}
  exact ⟨_, obj_sum_bar e t, h x (by simp), h y (by simp)⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Venue.Palette
