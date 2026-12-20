module
public import OAI.NumberTheory.BSD.C03.Ops

/-!
# Strictness of direct sums
-/

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Bundle.Hom.IsStrict

private theorem tfker {S : Stage} {X Y : S.Obj} (f : X ⟶ₒ Y) (hy : TF Y)
    {U : X.Cut} (h : U = f.ker) : TF U.quot :=
  h.symm ▸ (hy.sub _).of_injective f.isoRange.hom f.isoRange.injective

variable {A : AC} {B C D E : A.Bundle}

public theorem prodMap {f : B ⟶ᵦ D} {g : C ⟶ᵦ E} (hf : f.IsStrict) (hg : g.IsStrict) :
    (f.prodMap g).IsStrict := by
  refine tfker (f.obj.range.proj.prodMap g.obj.range.proj) (TF.prod hf hg) ?_
  ext ⟨d,e⟩
  rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
  change (∃ a : B.obj × C.obj, (f.obj a.1, g.obj a.2) = (d,e)) ↔
    (f.obj.range.proj d, g.obj.range.proj e) = (0,0)
  simp [Obj.Hom.mem_range, exists_and_left, exists_and_right]

public theorem piMap {ι : Type} [Finite ι] {B C : ι → A.Bundle}
    {f : ∀ i, B i ⟶ᵦ C i} (hf : ∀ i, (f i).IsStrict) : (Hom.piMap f).IsStrict := by
  refine tfker (Obj.Hom.piMap fun i => (f i).obj.range.proj) (TF.pi hf) ?_
  ext a
  rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
  change (∃ x : ∀ i, (B i).obj, (fun i => (f i).obj (x i)) = a) ↔
    (fun i => (f i).obj.range.proj (a i)) = fun _ => 0
  simp [funext_iff, Obj.Hom.mem_range, Classical.skolem]

end OAI.NumberTheory.BSD.AC.Bundle.Hom.IsStrict
