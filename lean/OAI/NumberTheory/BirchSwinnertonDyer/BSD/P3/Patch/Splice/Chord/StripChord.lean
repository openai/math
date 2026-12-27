module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PatchChord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.StripTest

/-! White compatibility with lifted maps. -/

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
variable {P : Type*} [Category* P] [Preadditive P]
variable [Finite I] {N : Net I T}
variable {F G : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}
variable {d : T} {i : I}
variable {F' G' : T ⥤ C ⥤ Obj P}
variable {u' : Skylight N F'} {v' : Skylight N G'}
variable {η : Splice u v B} {ζ : Splice u' v' B}
variable {f : Sat F F' d} {g : Sat G G' d}

namespace Splice.Chord

variable (h : η.Chord ζ f g) (hf : u.Respects u' f)
variable (w : η.Strip i) (w' : ζ.Strip i)
variable (r : Obj P ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r]
variable [PreservesFiniteColimits r] [r.Additive]
include h hf

theorem strip_π (a x) :
    w'.π r a ((testMap g r).compAt (N.c i) x) =
      (testMap f r).compAt (N.c i) (w.π r a x) := by
  obtain ⟨k,hk⟩ := B.clear
  obtain ⟨l,hl⟩ := N.P.clear_matrix ((B i)⁻¹).val
  let y := N.P.z ^ l
  let m := hl.integral a
  have e b : N.P.incl (m b) = N.P.incl y * (B i)⁻¹.val a b := by
    unfold y; rw [map_pow]
    exact congrFun (congrFun hl.map_integral a) b

  let D := (u'.test r).desk i
  have inj : Injective (((u'.test r).w i).act y) := by
    intro v v' eq
    change D.act _ _ = D.act _ _ at eq
    rw [← sub_eq_zero, ← map_sub, (D.dur_pow l).kernel, map_sub, sub_eq_zero] at eq
    exact injective_shift_nsmul D.reg l eq
  apply inj
  apply (u'.test r).box.compAt_cost i k
  rw [w'.π_formula r k hk a y m e, ← hf.test r i y, ← Map.map_shift,
    w.π_formula r k hk a y m e, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(h k hk b).testComp, hf.test r i (m b)]

theorem strip_ι (a x) :
    w'.ι r a ((testMap f r).compAt (N.c i) x) =
      (testMap g r).compAt (N.c i) (w.ι r a x) := by
  refine w'.π_ext r fun b => ?_
  rw [h.strip_π hf w, Strip.π_ι, Strip.π_ι]
  split <;> simp

variable {ps : List (Cut T)}
variable (p : QSlot.Live F [N.c i] ps) (q : QSlot.Live G [N.c i] ps)
variable (p' : QSlot.Live F' [N.c i] ps) (q' : QSlot.Live G' [N.c i] ps)


theorem white_π (a) :
    (g.qslot ps).append ((w'.parts ps p' q').π a) =
      (f.qslot ps).prepend ((w.parts ps p q).π a) := by
  refine testMap_ext fun r => Map.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (isSlot_winπ G (Obj.eval r) q).surjective x
  rw [testMap_append, Map.comp_apply, testMap_prepend, Map.comp_apply, ← winπ_map _ q q',
    ← Strip.winπ_π, h.strip_π hf w, winπ_map _ p p', Strip.winπ_π _ _ p q]

theorem white_ι (a) :
    (f.qslot ps).append ((w'.parts ps p' q').ι a) =
      (g.qslot ps).prepend ((w.parts ps p q).ι a) := by
  refine testMap_ext fun r => Map.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (isSlot_winπ F (Obj.eval r) p).surjective x
  rw [testMap_append, Map.comp_apply, testMap_prepend, Map.comp_apply, ← winπ_map _ p p',
    ← Strip.winπ_ι, h.strip_ι hf w, winπ_map _ q q', Strip.winπ_ι _ _ p q]

end Splice.Chord
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
