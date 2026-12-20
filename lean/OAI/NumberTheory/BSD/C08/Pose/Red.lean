module

public import OAI.NumberTheory.BSD.C08.Pose.Add
public import OAI.NumberTheory.BSD.C03.Place.Defs
import OAI.NumberTheory.BSD.C08.Pose.Seg
import OAI.NumberTheory.BSD.C03.Place.Spec

/-!
# Poses after reduction

Reduction preserves an interval and all its descended bundle arrows. It
intertwines specialization with interval identification on **all** cuts;
we use strictness of the embedding leg of a pose to ensure its injectivity
survives.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC} {B C X Y : A.Bundle}

section
variable (P : B.Pose X) (Q : C.Pose Y) (v : A.BarePlace) (t : ℝ)

theorem red_surjective : Surjective ((v.red t).map P.π.obj) :=
  (v.red t).map_surjective P.surjective

theorem red_injective : Injective ((v.red t).map P.ι.obj) :=
  v.red_injective_of_strict t P.isStrict P.injective

@[implicit_reducible] def red : (v.R t B).Pose (v.R t X) :=
  ⟨v.R t P.bar, (v.red t).map P.π.obj, (v.red t).map P.ι.obj,
    P.red_surjective v t, P.red_injective v t⟩

theorem proj : P.obj.Desc (P.red v t) (v.proj t B.obj) (v.proj t X.obj) :=
  .of_square (v.proj t P.bar.obj)
    (v.red_map_comp_proj t _) (v.red_map_comp_proj t _)

theorem shorter {s t : ℝ} (h : s ≤ t) :
    (P.red v t).Desc (P.red v s) (v.shorter h B.obj) (v.shorter h X.obj) :=
  .of_square (v.shorter h P.bar.obj)
    (v.shorter_natural h _).symm (v.shorter_natural h _).symm

theorem red_prod :
    ((P.prod Q).red v t).DescIso ((P.red v t).prod (Q.red v t))
      ((v.red t).prodIso B.obj C.obj) ((v.red t).prodIso X.obj Y.obj) := by
  refine .of_square ((v.red t).prodIso P.bar.obj Q.bar.obj) ?_ ?_
  · exact (((v.red t).root_rel_map P.π.obj).prodMap
      ((v.red t).root_rel_map Q.π.obj)).comm.symm
  · exact (((v.red t).root_rel_map P.ι.obj).prodMap
      ((v.red t).root_rel_map Q.ι.obj)).comm.symm

theorem red_full : (full B).red v t = Obj.Pose.full (v.R t B) := by
  unfold red full Obj.Pose.full
  simp

variable {P Q}

theorem Desc.red {f : B ⟶ᵦ C} {g : X ⟶ᵦ Y} (d : P.Desc Q f g) :
    (P.red v t).Desc (Q.red v t) ((v.red t).map f.obj) ((v.red t).map g.obj) := by
  obtain ⟨j,hπ,hι⟩ := d.obj.square
  refine .of_square ((v.red t).map j) ?_ ?_
  · simpa only [AddFun.map_comp] using! congrArg (v.red t).map hπ
  · simpa only [AddFun.map_comp] using! congrArg (v.red t).map hι

theorem DescIso.red {e : B ≅ᵦ C} {u : X ≅ᵦ Y} (d : P.DescIso Q e u) :
    (P.red v t).DescIso (Q.red v t) ((v.red t).mapIso e.obj) ((v.red t).mapIso u.obj) :=
  ⟨d.hom.red v t, by
    rw [← AddFun.mapIso_symm, ← AddFun.mapIso_symm]
    exact d.inv.red v t⟩

end

theorem red_pi {ι : Type} [Finite ι] {B X : ι → A.Bundle}
    (P : ∀ i, (B i).Pose (X i)) (v : A.BarePlace) (t : ℝ) :
    ((pi P).red v t).DescIso (Obj.Pose.pi fun i => (P i).red v t)
      ((v.red t).piIso (fun i => (B i).obj)) ((v.red t).piIso (fun i => (X i).obj)) := by
  refine .of_square ((v.red t).piIso (fun i => (P i).bar.obj)) ?_ ?_
  · exact (AddFun.Link.rel_piMap
      (fun i => (v.red t).root_rel_map (P i).π.obj)).comm.symm
  · exact (AddFun.Link.rel_piMap
      (fun i => (v.red t).root_rel_map (P i).ι.obj)).comm.symm

variable [A.Tensor] (P : B.Pose X) (v : A.Place) (t : ℝ)

theorem spec_pre (U : X.Cut) :
    v.spec t B (P.pre U) = (P.red v t).pre (v.spec t X U) := by
  rw [pre, v.spec_comap t P.π P.surjective, v.spec_map t P.ι P.isStrict P.injective]
  rfl

theorem spec_lo : v.spec t B P.lo = (P.red v t).lo := by
  rw [lo, spec_pre, v.spec_bot, Obj.Pose.pre_bot]

theorem spec_hi : v.spec t B P.hi = (P.red v t).hi := by
  rw [hi, spec_pre, v.spec_top, Obj.Pose.pre_top]

end OAI.NumberTheory.BSD.AC.Bundle.Pose
