module
public import OAI.NumberTheory.EllipticRank.HX.Biprod
public import OAI.NumberTheory.RankCircuits.HX.Join
public import OAI.NumberTheory.RankCircuits.HX.Meet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Hom
variable {X Y : C.Obj}

/-- Splice conservation. -/
theorem splice_dim (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    (U ⊓ f.preimage V).dim + (f.image U ⊔ V).dim = U.dim + V.dim := by
  have e := f.leak_image U V
  rw [Obj.Sub.leak_eq,Obj.Sub.leak] at e
  linarith

theorem id_preimage (U : X.Sub) : (id X).preimage U = U := by ext; simp
theorem id_image (U : X.Sub) : (id X).image U = U := by ext; simp [hx_mem]

end Hom
namespace Obj.Sub
variable {X : C.Obj} (U V : X.Sub) (I : NSA.Obj.{0}) [G.Small I]

theorem pow_bot : (⊥ : X.Sub).pow I = ⊥ := pi_bot
theorem pow_top : (⊤ : X.Sub).pow I = ⊤ := pi_top (by legal)

theorem pow_inf : (U ⊓ V).pow I = U.pow I ⊓ V.pow I := pi_inf
theorem pow_sup : (U ⊔ V).pow I = U.pow I ⊔ V.pow I := pi_sup
