module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ED.FieldPass.FieldPassOps
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-! # Fixing diagrams under return -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ED Cardinal Filter
open scoped Ac

variable [Division]
variable {d : Type} [Fintype d]
variable {R S : Arith} {m : Map R S} {θ : Cardinal}

theorem ReturnFilter.diagram (ret : ReturnFilter m θ) (large : ℵ₀ < θ)
    (A : Diagram d R.B) :
    ∀ᶠ r in ret.l, (A.post (m.seq r.toMap).bundleAF).IsoOn A Set.univ := by
  have small (α : Type) [Countable α] : #α < θ := mk_le_aleph0.trans_lt large
  have hi : ∀ᶠ r in ret.l, ∀ W, (r.backC (R.obj (A W))).IsIso :=
    (eventually_cardinal_forall (small _)).mpr (fun _ => ret.isoC _)
  have hn : ∀ᶠ r in ret.l, ∀ W V (a : Division.Arrow W V),
      r.c.map (m.c.map (R.obj.map (A.map a))) ≫ₐ r.backC (R.obj (A V)) =
        r.backC (R.obj (A W)) ≫ₐ R.obj.map (A.map a) :=
    (eventually_cardinal_forall (small _)).mpr fun _ =>
      (eventually_cardinal_forall (small _)).mpr fun _ =>
        (eventually_cardinal_forall (small _)).mpr fun _ => ret.naturalC _
  filter_upwards [hi,hn] with r i n
  exact .mk (fun W _ => isoObj (i W).iso) (fun W V _ _ a => n W V a)

variable {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S}

theorem Diagonal.fieldPass_iso (diag : Diagonal p m) {A : Diagram d R.B} {B : Diagram d S.B}
    (e : (A.post m.bundleAF).IsoOn B Set.univ) :
    Nonempty (FieldPass p (fun _ => A) B) := by
  obtain ⟨i,n⟩ := e.exists_iso
  exact ⟨(FieldPass.diagonal diag A).via (fun W => i W (Set.mem_univ W))
    (fun _ _ hw hv a => n hw hv a)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
