module

public import OAI.NumberTheory.Langlands.ED.Diagram.Determined
public import OAI.NumberTheory.Langlands.ED.Family
public import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Pencil determination
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

namespace IsPencil
universe u
variable [PencilExtension.{u}] {C : Ac.{u}} {T : Target C} {A B : Diagram d C}

/-- A natural transformation of all-width pencils is determined at any one width.
Propagate up by pencil epi and down by pencil mono. -/
theorem natural_ext (ha : IsPencil T Set.univ A) (hb : IsPencil T Set.univ B)
    (ht : T.Effective) {f g} (hf : A.Natural B Set.univ f) (hg : A.Natural B Set.univ g)
    {W} (he : f W = g W) : f = g := by
  classical
  obtain ⟨r⟩ := ht.realization
  have hr : SendsShort T r.j := fun _ _ _ _ _ => (r.short_iff _ _).mp
  funext V
  have one := Width.positive_one (d := d)
  obtain ⟨q,hW,hV⟩ := ((one.eventually_smul_sub W).and (one.eventually_smul_sub V)).exists
  let P (U : Width d) := f U = g U
  refine Upper.univ.path_down trivial hV.nonneg P ?_
      (Upper.univ.path_induction trivial hW.nonneg P ?_ he)
  · intro U _ x _ _ e
    unfold P at *
    apply (r.bijective _ _).1
    apply (hb.sq_short ht Upper.univ hr (Set.mem_univ U) x).monic.cancel.mp
    simp only [bip.seq_lift, ← AF.map_seq, ← hf.univ, ← hg.univ, e]
  · intro U _ x hx _ e
    unfold P at *
    apply (r.bijective _ _).1
    apply (ha.sq_epic ht Upper.univ hr hx).cancel.mp
    simp only [bip.desc_seq, Mor.neg_seq, ← AF.map_seq, hf.univ, hg.univ, e]

theorem determined (ha : IsPencil T Set.univ A)
    (ht : T.Effective) : A.Determined := fun _ _ => ha.natural_ext ha ht (W := 0)

end IsPencil

variable [PencilExtension.{0}] {s : Scalar R} {A : Diagram d R.B}

theorem Scalar.Horizontal.determined (ha : s.Horizontal A) (hs : s.Valid) : A.Determined :=
  ha.pencil.determined hs.effective

theorem Scalar.Family.determined (ha : s.Family Set.univ A) : A.Determined :=
  ha.pencil.determined ha.effective

end OAI.NumberTheory.Langlands.ED
