module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sq

/-!
# Maps commuting with patch presentations

A map respecting window actions can be lifted to splices with a common
grid; characterize the lift by the commuting étale squares.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

open BSD.P2
variable {d e : T}

section
variable {D : Type*} [Category* D]
variable {F G F' G' : T ⥤ C ⥤ D}
variable {f : Sat F G d} {g : Sat F' G' d} {u : Sat F F' e} {v : Sat G G' e}

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sq.testMap_apply (h : Sat.Sq f g u v)
    (r : D ⥤ AddCommGrpCat) (x) :
    testMap v r (testMap f r x) = testMap g r (testMap u r x) := by
  rw [← Map.comp_apply, ← testMap_comp, h.eq, testMap_relax_eq, testMap_comp, Map.comp_apply]
  exact add_comm ..

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sq.testComp (h : Sat.Sq f g u v)
    (r : D ⥤ AddCommGrpCat) (a x) :
    (testMap v r).compAt a ((testMap f r).compAt a x) =
      (testMap g r).compAt a ((testMap u r).compAt a x) := by
  rw [← Map.comp_apply, ← Map.compAt_comp, ← testMap_comp, h.eq, testMap_relax_eq,
    testMap_comp, Map.compAt_comp, Map.comp_apply]
  exact add_comm ..

end


open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P]
variable {N : Net I T}
variable {F G : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}

variable {F' G' : T ⥤ C ⥤ Obj P}
variable {u' : Skylight N F'} {v' : Skylight N G'}

theorem sq_of_testMap {f : Sat F G d} {g : Sat F' G' d}
    {j : Sat F F' e} {k : Sat G G' e}
    (h : ∀ r x,
      testMap k (Obj.eval r) (testMap f (Obj.eval r) x) =
        testMap g (Obj.eval r) (testMap j (Obj.eval r) x)) : Sat.Sq f g j k := by
  unfold Sat.Sq
  refine testMap_ext fun r => ?_
  rw [testMap_relax_eq _ _ (add_comm ..), testMap_comp, testMap_comp]
  exact Map.ext (h r)

theorem Space.BoxReg.compAt_one {X : Space C T} (h : BoxReg N X) (i j) :
    Injective ((X.compAt (N.c i)).shift (N.c j)) := by
  rcases eq_or_ne j i with rfl | hne
  · exact injective_shift_compAt (h.one j)
  rw [← Map.compAt_shift]
  apply Map.injective_compAt
  intro n
  rw [Map.slot_shift]
  exact h.pair hne n

variable [Finite I]

theorem Space.BoxReg.compAt_cost {X : Space C T} (h : BoxReg N X) (i k) :
    Injective ((X.compAt (N.c i)).shift (N.cost k)) :=
  injective_shift_cost (h.compAt_one i) _


namespace Splice

section
variable (η : Splice u v B)
variable (r : Obj P ⥤ AddCommGrpCat.{u}) [r.Additive]

theorem testComp_back_out (c : Cut T) (k hk l hl x) :
    ∑ a, (testMap (η.back l hl a) r).compAt c
      ((testMap (η.out k hk a) r).compAt c x) =
      ((test G r).compAt c).shift (N.cost (k+l)) x := by
  have h := congrArg (fun f => compAdd c (testMapAdd r f) x) (η.out_back k hk l hl)
  rw [map_sum, map_sum, Map.sum_apply, testMapAdd_apply,
    testMap_inc G (N.cost k + N.cost l), compAdd_apply, Map.compAt_shift,
    ← N.cost_add] at h
  simpa only [testMapAdd_apply, testMap_comp, compAdd_apply, Map.compAt_comp, Map.comp_apply]
    using h

variable [PreservesFiniteLimits r] [PreservesFiniteColimits r]

/-- The étale column remains injective on each completion. -/
theorem testComp_cancel (i : I) (k hk) {x y}
    (h : ∀ a, (testMap (η.out k hk a) r).compAt (N.c i) x =
      (testMap (η.out k hk a) r).compAt (N.c i) y) : x = y := by
  obtain ⟨l,hl⟩ := Grid.clear B⁻¹
  apply (v.test r).box.compAt_cost i (k+l)
  simp_rw [← η.testComp_back_out r _ k hk l hl, h]

end


variable (η : Splice u v B)

theorem reflects_out (k hk) {g : Sat G' G d}
    (h : ∀ a, v'.Respects u (g.comp (η.out k hk a))) :
    v'.Respects v g := by
  rw [Skylight.respects_iff_eval]
  intro r i x y
  refine η.testComp_cancel (Obj.eval r) i k hk fun a => ?_
  rw [(η.respects_out k hk a).test (Obj.eval r) i x]
  have hh := (h a).test (Obj.eval r) i x y
  rwa [testMap_comp, Map.compAt_comp] at hh

theorem testMap_out_comm (k l hk hl a) (r : Obj P ⥤ AddCommGrpCat) (x) :
    (test F r).shift (N.cost l) (testMap (η.out k hk a) r x) =
      (test F r).shift (N.cost k) (testMap (η.out l hl a) r x) :=
  congrArg (proj a) (η.testOut_comm k l hk hl r x)

variable (ζ : Splice u' v' B)

/-- Étale presentation of g as induced by f. -/
def Chord (f : Sat F F' d) (g : Sat G G' d) : Prop :=
  ∀ k hk a, Sat.Sq g f (η.out k hk a) (ζ.out k hk a)

namespace Chord
variable {η ζ} {f : Sat F F' d} {g : Sat G G' d}

theorem unique (h : η.Chord ζ f g)
    {g' : Sat G G' d} (h' : η.Chord ζ f g') : g = g' := by
  obtain ⟨k,hk⟩ := B.clear
  exact ζ.out_cancel k hk fun a => (h k hk a).eq.trans (h' k hk a).eq.symm


theorem respects (h : η.Chord ζ f g) (hf : u.Respects u' f) : v.Respects v' g := by
  rw [Skylight.respects_iff_eval]
  intro r i x y
  obtain ⟨k,hk⟩ := B.clear
  refine ζ.testComp_cancel (Obj.eval r) i k hk fun a => ?_
  rw [(ζ.respects_out k hk a).test (Obj.eval r) i x, (h k hk a).testComp,
    (h k hk a).testComp, (η.respects_out k hk a).test (Obj.eval r) i x,
    hf.test (Obj.eval r) i x]

theorem of_sq (k hk)
    (h : ∀ a, Sat.Sq g f (η.out k hk a) (ζ.out k hk a)) :
    η.Chord ζ f g := by
  intro l hl a
  refine sq_of_testMap fun r x => ?_
  apply (u'.eval r).box.cost k
  rw [← (testMap f _).map_shift, ζ.testMap_out_comm _ _ hl hk,
    η.testMap_out_comm _ _ hl hk, (h a).testMap_apply, (testMap f _).map_shift]

end Chord

theorem exists_chord {f : Sat F F' d} (hf : u.Respects u' f) :
    ∃ g, η.Chord ζ f g := by
  obtain ⟨k,hk⟩ := B.clear
  have hr := ζ.lift (d := d) k hk
    (fun a => ((η.out k hk a).comp f).relax (add_comm ..).le)
  obtain ⟨g,hg⟩ := hr (by
    intro i r x
    have hp := ((η.patch k hk r).pass i x).map (hf.test (Obj.eval r))
    refine (congrArg ((u'.eval r).Pass hk i) ?_).mp hp
    apply pi_ext
    intro a
    rw [proj_testCol, testMap_relax_eq _ _ (add_comm ..), testMap_comp]
    rfl)
  exact ⟨g, Chord.of_sq k hk hg⟩

end Splice

namespace Stitch

variable {H H' : T ⥤ C ⥤ Obj P} {w : Skylight N H} {w' : Skylight N H'}
variable {t r : Type} [Fintype t] [DecidableEq t] [Fintype r] [DecidableEq r]
variable {D : Grid I N.P t} {K : Grid I N.P r}
variable {η : Splice v w B} {θ : Splice u v D} {ζ : Splice u w K}
variable {η' : Splice v' w' B} {θ' : Splice u' v' D} {ζ' : Splice u' w' K}
variable {σ : s × t ≃ r}

theorem chord (p : Stitch η θ ζ σ) (q : Stitch η' θ' ζ' σ)
    {f : Sat F F' d} {g : Sat G G' d} {h : Sat H H' d}
    (hg : θ.Chord θ' f g) (hh : ζ.Chord ζ' f h) :
    η.Chord η' g h := by
  intro k hk a
  obtain ⟨l,hl⟩ := D.clear
  refine sq_of_testMap fun r x => (θ'.patch l hl r).injective (pi_ext fun b => ?_)
  rw [proj_testCol, proj_testCol, (hg l hl b).testMap_apply]
  have ep := p.testOut k hk l hl (Obj.eval r) x a b
  have eq := q.testOut k hk l hl (Obj.eval r) (testMap h (Obj.eval r) x) a b
  simp only [Splice.testOut, proj_testCol] at ep eq
  rw [← ep, ← eq]
  exact (hh ..).testMap_apply _ _

end Stitch
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
