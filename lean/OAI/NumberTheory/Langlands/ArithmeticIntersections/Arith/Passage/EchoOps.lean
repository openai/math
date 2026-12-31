module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Echo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AFExact

/-! Echo transports comparisons -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

theorem IsogenyEcho.compare {p : Passage U R S}
    {u u' : ∀ i, (R i).Isogeny} {v v' : S.Isogeny}
    (h : p.IsogenyEcho u v) (h' : p.IsogenyEcho u' v')
    (le : ∀ᶠ i in U.f, (u i).Compare (u' i)) :
    v.Compare v' := by
  classical
  obtain ⟨a,b,ab⟩ := h
  obtain ⟨c,d,cd⟩ := h'
  let f (i) := if e : (u i).Compare (u' i) then e.choose else 0
  refine ⟨(b.tensor c).mor (a.tensor d) f, ?_⟩
  rw [← ab,← cd,← d.mor_aid,← b.mor_aid,← Bridge.mor_tMap,← Bridge.mor_tMap,← Bridge.mor_seq]
  apply Bridge.mor_congr
  filter_upwards [le] with i hi
  rw [show f i = _ from dite_eq_left hi]
  exact hi.choose_spec

variable {H : Arith} {m : Map H S} {p : Passage U (fun _ => S) S}

theorem Retells.compare {u u' : I → H.Isogeny} {v v' : H.Isogeny}
    (h : p.Retells m u v) (h' : p.Retells m u' v')
    (le : ∀ᶠ i in U.f, (u i).Compare (u' i)) :
    v.Compare v' :=
  (m.compare_iff m.faithfulC _ _).mp <|
    IsogenyEcho.compare h h' (le.mono fun _ hi => hi.map m.toTMap)

theorem retells_via (u : I → H.Isogeny) (A D : H.Bundle)
    (g : Mor A.obj D.obj) {X Y : S.Bundle}
    (s : I → S.Isogeny) (hs : s = fun i => m.isogeny (u i))
    (a : Bridge p (fun i => (s i).src) X)
    (d : Bridge p (fun i => (s i).tgt) Y)
    (x : IsoA (m.bundle A).obj X.obj)
    (y : IsoA (m.bundle D).obj Y.obj)
    (eq : m.c.map g ≫ₐ y.hom = x.hom ≫ₐ a.mor d (fun i => (s i).f)) :
    ∃ iso, p.Retells m u ⟨A,D,g,iso⟩ := by
  subst s
  change _ = _ ≫ₐ a.mor d (fun i => m.c.map (u i).f) at eq
  let b : Bridge p _ (m.bundle A) := a.via x.symm
  let c : Bridge p _ (m.bundle D) := d.via y.symm
  have e : b.mor c (fun i => m.c.map (u i).f) = m.c.map g := by
    unfold b c
    rw [Bridge.via_mor, IsoA.symm_hom, IsoA.symm_inv, ← Mor.seq_assoc,
        ← eq, Mor.seq_assoc, y.hom_inv]
    exact Mor.seq_aid (m.c.map g)
  refine ⟨?_,b,c,e⟩
  apply m.faithfulG.of_map_isIso
  rw [← m.fiber_eq', ← e]
  exact (b.GenMor_mor c _).isIso (.of_forall fun i => (m.isogeny (u i)).iso)
