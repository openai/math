module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RadicalMaps

/-!
# Levi subgroups
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G R : QGrp} {L : G.QSub}

abbrev QSub.Levi (L : G.QSub) := IsLevi G.sub L.sub

lemma levi (G : QGrp) : ∃ L : G.QSub, L.Levi := by
  obtain ⟨L,r,d⟩ := G.theory.exists_levi G.rational
  exact ⟨{ sub := L, le := r.le, closed := r.closed, rational := d },r⟩

namespace QSub.Levi

lemma decomp (l : L.Levi) (x : G) :
    ∃ (g : L.group) (u : G.unipRad.group), L.inc g * G.unipRad.inc u = x := by
  obtain ⟨g,h,u,k,e⟩ := l.mul _ x.property
  exact ⟨⟨_,h⟩,⟨_,k⟩,Subtype.ext e⟩

lemma iso (l : L.Levi) {q : G.Hom R} (hq : q.QuotientBy G.unipRad.sub) :
    Function.Bijective (q.comp L.inc) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    have h : x.val ∈ L.sub ⊓ G.W := ⟨x.property,(hq.2 _).mp hx⟩
    exact Subtype.ext (Subgroup.mem_bot.mp (l.disjoint.le_bot h))
  · intro y
    obtain ⟨x,rfl⟩ := hq.1 y
    obtain ⟨g,u,rfl⟩ := decomp l x
    exact ⟨g,by rw [map_mul,(hq.2 (G.unipRad.inc u)).mpr u.property,mul_one]; rfl⟩

lemma projection (l : L.Levi) :
    ∃ p : G.Hom L.group, Function.LeftInverse p L.inc ∧ p.QuotientBy G.unipRad.sub := by
  obtain ⟨R,q,h⟩ := G.rind_drop.normal.quotient
  obtain ⟨k,a,b⟩ := (q.comp L.inc).inverse (iso l h)
  refine ⟨k.comp q,a,(show Function.LeftInverse (k.comp q) L.inc from a).surjective,fun x => ?_⟩
  rw [← h.2]
  exact ((show Function.LeftInverse _ k from b).injective.eq_iff' (map_one k.hom))

lemma conn (l : L.Levi) (h : G.Conn) : L.Conn := by
  obtain ⟨p,-,hp⟩ := projection l
  exact p.conn hp.1 h
