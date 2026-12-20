module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Lattice
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Tensoring cuts with spectator
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact]
variable {F : Pen T C} {X : HMat ℕ → C.Cut}

theorem Stable.tensR (x : F.Stable X) (A : C.Ob) :
    (F.tensR A).Stable (fun u => X u * A.full) :=
  x.pushT A.tensorRight

theorem LexCut.tensR (x : F.LexCut X) (A : C.Ob) :
    (F.tensR A).LexCut (fun u => X u * A.full) :=
  x.pushT A.tensorRight

theorem FlatCut.tensR (x : F.FlatCut X) (A : C.Ob) :
    (F.tensR A).FlatCut (fun u => X u * A.full) :=
  x.pushT A.tensorRight

theorem Stable.iso_tensR_sub (x : F.Stable X) (A : C.Ob) :
    ∃ e, ((F.sub X).tensR A).IsoOn ((F.tensR A).sub (fun u => X u * A.full)) e F.dom := by
  have f := x.incl.tensR (show A.id :ₒ A ⟶ A by wt)
  have g := (x.tensR A).incl
  refine ⟨_, f.iso_into g (fun _ _ => A.flat.mono_mul_id (F.mono_incl ..))
    (fun _ _ => (F.tensR A).mono_incl ..) (fun u hu => ?_)⟩
  rw [Arr.im_mul, Ob.im_id, x.im_incl hu, (x.tensR A).im_incl hu]

theorem FlatCut.crossR [T.BasicLaws] (x : F.FlatCut X) (h : F.Ex)
    {A : C.Ob} {K : C.Cut} (k : K ≤ A.full) :
    (F.tensR A).FlatCut (fun u => X u * A.full ⊔ (F.obj u).full * K) := by
  have cf := x.proj.tensR (Ob.proj_on A K)
  have cg := cf.flatCut_ker_of_epi
    (fun _ _ => (F.epi_proj ..).mul (A.epi_proj K)) (h.tensR A.flat)
    ((x.quot h).tensR (A.quot K).flat).toLex (fun _ hu => hu)
  apply cg.congr
  intro u hu
  beta_reduce
  rw [(F.epi_proj ..).ker_mul (A.epi_proj K), src_proj, Ob.src_proj, x.ker_proj hu, Ob.ker_proj k]
  rfl

/-- Generic of tensor. -/
theorem gen_tensR {W : Coh} [W.Strict] (P : Pen T W.C) (B : W.C.Ob) :
    (P.tensR B).gen = P.gen.tensR (W.η.ob B) := by
  refine Pen.ext rfl rfl (fun _ => W.η.ob_mulT _ _) fun u v s => ?_
  rw [gen, gen, push_map, tensR_map, tensR_map, push_map, W.η.arr_mulT, W.η.arr_idT]

end OAI.NumberTheory.BSD.RADCOM.Pen
