module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.CharacterTint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Vector

/-!
On connected affines the character factors through K by the GL theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark

open BSD.Plate Dia Character

variable {S T : QP ℚ} {r s : ℕ} {d e : ℤ}

open Paint Aces AlgebraicGeometry

namespace Character

variable [ConnectedSpace S.space.scheme.left] [ConnectedSpace T.space.scheme.left]
variable [IsAffine S.space.scheme.left] [IsAffine T.space.scheme.left]

theorem hued :
    ∃ f : VB.K S d →ₗ[ℚ] M (of S) M.point,
      ∀ x, f ((VB.aces S).red x) = tint x.val := by
  obtain ⟨u,h⟩ := Module.projective_lifting_property _ LinearMap.id
    ((VB.gl S).onto (d:=d))
  let g := tint.comp (Light (VB S) d).subtype
  refine ⟨g.comp u,fun x => ?_⟩
  change g _ = g x
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨y,e⟩ := ((VB.gl S).relations (u ((VB.aces S).red x) - x)).mp
    (by rw [map_sub, ← LinearMap.comp_apply,h,LinearMap.id_apply,sub_self])
  rw [← e]
  change tint (run (VB.prodF S) y.val - run (CategoryTheory.Prod.fst _ _) y.val -
    run (CategoryTheory.Prod.snd _ _) y.val) = 0
  rw [map_sub,map_sub,tint_prod,add_sub_cancel_left,sub_self]

def hue : VB.K S d →ₗ[ℚ] M (of S) M.point :=
  hued.choose

theorem hue_red (x : Light (VB S) d) :
    hue ((VB.aces S).red x) = tint x.val :=
  hued.choose_spec x

theorem hue_deg (x : VB.K S d) : (hue x).KDeg d := by
  obtain ⟨y,rfl⟩ := (VB.gl S).onto x
  rw [hue_red]
  exact tint_deg _

theorem hue_pull (u : T ⟶ S) (x : VB.K S d) :
    hue (VB.K.pull u x) = M.of u ≫ᵐ hue x := by
  obtain ⟨y,rfl⟩ := (VB.gl S).onto x
  rw [VB.K.pull,(VB.pullOK u).map_red,hue_red,hue_red]
  exact tint_pull u y.val

theorem hue_mul {f} (h : d+e=f) (x : VB.K S d) (y : VB.K S e) :
    hue (VB.K.mul h x y) = (hue x).cup (hue y) := by
  obtain rfl := h
  obtain ⟨x,rfl⟩ := (VB.gl S).onto x
  obtain ⟨y,rfl⟩ := (VB.gl S).onto y
  rw [VB.K.mul,(VB.tensorOK S).tex_red,hue_red,hue_red,hue_red]
  exact tint_tensor x.val y.val

theorem hue_unit :
    hue (VB.K.obj (VB.one S)) = M.top S := by
  rw [VB.K.obj,Aces.vertex,hue_red]
  change tint (spot _ - spot _) = _
  rw [map_sub,tint_one,tint_nil,sub_zero]

open Joist in
theorem hue_loop {A : VB S} (e : A ≅ A) (g : A.Rank r) :
    hue (VB.K.loop e) = (twirl_rank e g).stitch swing spring.coda := by
  rw [VB.K.loop,Aces.loop,hue_red]
  exact tint_spin e g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
