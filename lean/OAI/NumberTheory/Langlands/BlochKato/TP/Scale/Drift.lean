module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Pigment
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Sub

/-!
# Drifting balls and windows on complexes
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function
open scoped DC

variable {R : Type} [Ring R]
variable {V X : DC R}
variable {B : Ball R V}
variable {W : Window B X}

namespace Ball

/-- Compatibility with a cochain structure. -/
structure Drift (V : DC R) (B : Ball R V) : Prop where
  d_mem {r v} : v ∈ B.b r → V.d v ∈ B.b r
  p_mem (i) {r v} : v ∈ B.b r → V.p i v ∈ B.b r
  d_hz (a : HZ) v : V.d (B.hz a v) = B.hz a (V.d v)
  p_hz (i) (a : HZ) v : V.p i (B.hz a v) = B.hz a (V.p i v)

namespace Drift

@[instance_reducible] def dot (p : B.Drift V) (r : HR) : V.Sub := ⟨B.b r,p.d_mem,fun i => p.p_mem i⟩

def z (p : B.Drift V) (a : HZ) : V ⟶d V := ⟨B.hz a,p.d_hz a,fun i => p.p_hz i a⟩

lemma sub (p : B.Drift V) (S : V.Sub) (h : B.Pure S.space) :
    (B.sub _ h).Drift S.cx where
  d_mem hy := p.d_mem hy
  p_mem i _ _ hy := p.p_mem i hy
  d_hz a v := Subtype.ext (p.d_hz a v)
  p_hz i a v := Subtype.ext (p.p_hz i a v)

lemma mod (p : B.Drift V) (S : V.Sub) (h : B.Pure S.space) :
    (B.mod _ h).Drift S.quot where
  d_mem := by rintro r _ ⟨v,hv,rfl⟩; exact ⟨_,p.d_mem hv,rfl⟩
  p_mem := by rintro i r _ ⟨v,hv,rfl⟩; exact ⟨_,p.p_mem i hv,rfl⟩
  d_hz a v := by
    obtain ⟨v,rfl⟩ := S.space.mkQ_surjective v
    exact congrArg S.space.mkQ (p.d_hz a v)
  p_hz i a v := by
    obtain ⟨v,rfl⟩ := S.space.mkQ_surjective v
    exact congrArg S.space.mkQ (p.p_hz i a v)

end Drift
end Ball
namespace Window

-- Explicit complexes to avoid reconstructing from carriers.
structure Walk (V X : DC R) {B : Ball R V} (W : Window B X) : Prop where
  drift : B.Drift V
  d_π (v : (drift.dot topCut).cx) :
    X.d (W.π v) = W.π ((drift.dot topCut).cx.d v)
  p_π (i) (v : (drift.dot topCut).cx) :
    X.p i (W.π v) = W.π ((drift.dot topCut).cx.p i v)

namespace Walk
variable (h : W.Walk V X)

def tip (h : W.Walk V X) : (h.drift.dot topCut).cx ⟶d X :=
  ⟨W.π,h.d_π,h.p_π⟩

include h
theorem rep_d {a v x} (k : W.Rep a v x) : W.Rep a (V.d v) (X.d x) := by
  obtain ⟨y,rfl,k⟩ := k
  refine ⟨_,(h.d_π y).symm,?_⟩
  simpa only [map_sub,h.drift.d_hz] using! h.drift.d_mem k

theorem rep_p (i) {a v x} (k : W.Rep a v x) : W.Rep a (V.p i v) (X.p i x) := by
  obtain ⟨y,rfl,k⟩ := k
  refine ⟨_,(h.p_π i y).symm,?_⟩
  simpa only [map_sub,h.drift.p_hz] using! h.drift.p_mem i k

theorem sub (S : V.Sub) (T : X.Sub) (p : B.Pure S.space) (e : W.pigment S.space = T.space) :
    (W.sub p e).Walk S.cx T.cx where
  drift := h.drift.sub S p
  d_π v := Subtype.ext (h.d_π ⟨v.val,v.property⟩)
  p_π i v := Subtype.ext (h.p_π i ⟨v.val,v.property⟩)

theorem mod (S : V.Sub) (T : X.Sub) (p : B.Pure S.space) (e : W.pigment S.space = T.space) :
    (W.mod p e).Walk S.quot T.quot where
  drift := h.drift.mod S p
  d_π := by
    rintro ⟨_,v,hv,rfl⟩
    rw [mod_π p e ⟨v,hv⟩]
    exact (congrArg T.space.mkQ (h.d_π ⟨v,hv⟩)).trans (mod_π p e _).symm
  p_π := by
    rintro i ⟨_,v,hv,rfl⟩
    rw [mod_π p e ⟨v,hv⟩]
    exact (congrArg T.space.mkQ (h.p_π i ⟨v,hv⟩)).trans (mod_π p e _).symm

end Walk
end Window

namespace Ball.Drift

abbrev space (p : B.Drift V) : DC R := (p.dot 1).interval (p.dot topCut)

theorem walk (p : B.Drift V) : B.quotientWindow.Walk V p.space where
  drift := p
  d_π _ := rfl
  p_π _ _ := rfl

end Ball.Drift

namespace Ball.Map
variable {V' X' : DC R} {B' : Ball R V'} {W' : Window B' X'}
variable {a : HZ}

/-- Scaled map as morphism of complexes. -/
def scaledDC (f : V ⟶d V') (m : B.Map B' a f.f)
    (h : W.Walk V X) (k : W'.Walk V' X') : X ⟶d X' where
  f := m.scaled W W'
  d_f x := by
    obtain ⟨v,hv⟩ := W.exists_rep 1 x
    have j := k.rep_d (m.scaled_one W' hv)
    rw [f.d_f] at j
    exact j.unique (m.scaled_one W' (h.rep_d hv)) m.den
  p_f i x := by
    obtain ⟨v,hv⟩ := W.exists_rep 1 x
    have j := k.rep_p i (m.scaled_one W' hv)
    rw [f.p_f] at j
    exact j.unique (m.scaled_one W' (h.rep_p i hv)) m.den

theorem scaledDC_rep (f : V ⟶d V') (m : B.Map B' a f.f)
    (h : W.Walk V X) (k : W'.Walk V' X')
    {d v x} (hd : Den d) (r : W.Rep d v x) :
    W'.Rep (a*d) (f.f v) ((m.scaledDC f h k).f x) :=
  m.scaled_rep W' hd r

end Ball.Map

namespace Window.Walk

-- Shifting a window forward by a denominator
variable (h : W.Walk V X) {d : HZ}
include h

theorem shift_exists (hd : Den d) :
    ∃ g : X ⟶d (h.drift.dot d.intReal).quot,
      ∀ v x, W.Rep d v x ↔ (h.drift.dot d.intReal).proj.f v = g.f x := by
  let S := h.drift.dot d.intReal
  obtain ⟨f,k⟩ := factor_linear W.π W.surj
    (S.proj.f.comp ((B.hz d).comp (B.b topCut).subtype)) (by
      intro v hv
      exact S.proj_zero.mpr ((B.hz_min_iff hd).mpr ((W.eq_zero _).mp hv)))
  have j (v x) : W.Rep d v x ↔ S.proj.f v = f x := by
    obtain ⟨y,rfl⟩ := W.surj x
    rw [k]
    change _ ↔ S.proj.f v = S.proj.f (B.hz d y)
    rw [← sub_eq_zero, ← map_sub, S.proj_zero]
    exact ⟨fun h => (h.eq_iff (W.rep_π d y) hd).mp rfl, fun h => ⟨y,rfl,h⟩⟩
  refine ⟨⟨f,?_,?_⟩,j⟩
  · intro x
    obtain ⟨v,hv⟩ := W.exists_rep d x
    rw [← (j _ _).mp hv]
    exact (S.proj.d_f v).trans ((j _ _).mp (h.rep_d hv))
  · intro i x
    obtain ⟨v,hv⟩ := W.exists_rep d x
    rw [← (j _ _).mp hv]
    exact (S.proj.p_f i v).trans ((j _ _).mp (h.rep_p i hv))

def shift (hd : Den d) : X ⟶d (h.drift.dot d.intReal).quot :=
  (h.shift_exists hd).choose

theorem rep_shift (hd : Den d) {v x} :
    W.Rep d v x ↔ (h.drift.dot d.intReal).proj.f v = (h.shift hd).f x :=
  (h.shift_exists hd).choose_spec v x

theorem shift_inj (hd : Den d) : Injective (h.shift hd).f := by
  intro x y e
  obtain ⟨v,k⟩ := W.exists_rep d x
  exact k.unique ((h.rep_shift hd).mpr (((h.rep_shift hd).mp k).trans e)) hd

theorem rep_range (hd : Den d) (v : V) :
    (h.drift.dot d.intReal).proj.f v ∈ Set.range (h.shift hd).f ↔
      v ∈ B.b (d.intReal * topCut) := by
  constructor
  · rintro ⟨x,k⟩
    exact ((h.rep_shift hd).mpr k.symm).mem hd
  · intro hv
    obtain ⟨x,k⟩ := W.rep_of_mem hd hv
    exact ⟨_,((h.rep_shift hd).mp k).symm⟩

end Window.Walk
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
