module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Exactness

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route
open OAI.NumberTheory.Transcendence Curves _root_.AlgebraicGeometry CategoryTheory

variable {X : Scheme.{0}} {T : Type} [TopologicalSpace T]
variable (g : C(T,X.pt ℂ)) (π : X ⟶ Sp ℚ) (x : T)

def loopMap : ProPath x x →* (colorHom π (g x)).ker :=
  MonoidHom.mk' (fun p => ⟨cross g p,color_cross ..⟩)
    fun _ _ => Subtype.ext (cross_trans ..)

variable {g π}

def Exact.loop (h : Exact g π) (x : T) :
    ProPath x x ≃ₜ* (colorHom π (g x)).ker :=
  let e := MulEquiv.ofBijective (loopMap g π x)
    ⟨fun _ _ hp => h.inj (congrArg Subtype.val hp),
      fun r => by obtain ⟨p,hp⟩ := h.onto r.val r.property; exact ⟨p,Subtype.ext hp⟩⟩
  have hc : Continuous e.toEquiv := (continuous_cross _).subtype_mk _
  { e with
    continuous_toFun := hc
    continuous_invFun := hc.homeoOfEquivCompactToT2.symm.continuous }

lemma Exact.loop_val (h : Exact g π) (p : ProPath x x) :
    (h.loop x p).val = cross g p := rfl

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route
