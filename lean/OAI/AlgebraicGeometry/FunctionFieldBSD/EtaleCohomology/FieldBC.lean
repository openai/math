module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.DirectImage

/-!
# Equivariance of field extension base change

General coefficients version of `Model.j` in
`OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge.Model`. Stop at base-change hypothesis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence
variable {S : Site} {T : Site}

lemma Geom.act_toStalk (a : Geom S T) (A : CxSh S) {x y} (g : T.Gen x y) :
    (g.actCx _).comp (a.toStalk A x) = a.toStalk A y :=
  congrArg (fun u => Cx.Hom.comp u (a.globalToPush A.god)) (g.actCx_global (a.Rpush A))

namespace MumfordTate.H.AJ.Edge.Gen

attribute [local irreducible] CxSh.Arrow.rg Geom.toStalk

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
variable {a : Geom S (site k)} {b : Geom T (site Ω)}
    {A : CxSh S} {B : CxSh T}
variable (u : A.Arrow B) (sq : (base k Ω).comp b = a.comp u.base)

local notation "x" => closedPt Ω

def bc : (a.Rpush A).stalk (pt k Ω) ⟶ₖ B.Rsections :=
  ((b.toStalk B x).binv (b.toStalk_bijective B (Model.center x))).comp
    ((u.Rpush _ _ _ sq).app x)

lemma toStalk_bc :
    (b.toStalk B x).comp (bc u sq) = (u.Rpush _ _ _ sq).app x := by
  rw [bc, ← Cx.Hom.comp_assoc, Cx.Hom.comp_binv, Cx.Hom.id_comp]

lemma bc_toStalk :
    (bc u sq).comp (a.toStalk A (pt k Ω)) = u.rg := by
  unfold bc pt
  rw [Cx.Hom.comp_assoc, u.toStalk, ← Cx.Hom.comp_assoc, Cx.Hom.binv_comp, Cx.Hom.id_comp]

lemma bc_equivariance (σ : Gal(Ω/k)) (v : B.Arrow B)
    (h : (shift σ).comp b = b.comp v.base)
    (hu : v.comp u = u) :
    v.rg.comp (bc u sq) = (bc u sq).comp ((gen σ).actCx _) := by
  suffices eq : (b.toStalk B x).comp (v.rg.comp (bc u sq)) =
      (b.toStalk B x).comp ((bc u sq).comp ((gen σ).actCx _)) from
    Cx.Hom.ext fun i z => (b.toStalk_bijective B (Model.center x) i).injective
      (Cx.Hom.congr_f eq z)
  have square : (v.Rpush _ _ _ h).comp (u.Rpush _ _ _ sq) = (u.Rpush _ _ _ sq) := by
    rw [CxSh.Arrow.Rpush_comp]
    exact CxSh.Arrow.Rpush_congr hu (base_shift σ) _ _
  rw [← Cx.Hom.comp_assoc, ← Cx.Hom.comp_assoc _ (bc ..), toStalk_bc,
    ← v.toStalk h, Cx.Hom.comp_assoc, ← b.act_toStalk B (move σ),
    Cx.Hom.comp_assoc, toStalk_bc]
  exact (compat_iff σ (u.Rpush _ _ _ sq).hom (v.Rpush _ _ _ h).hom).mp square

lemma bc_qiso_of_qiso (h : (u.Rpush _ _ _ sq).Qiso) : (bc u sq).Qiso :=
  (b.toStalk_qiso B (Model.center x)).cancel_left (by rw [toStalk_bc]; exact h x)

lemma bc_qiso {g : Geom T S} {w : (base k Ω).comp b = a.comp g}
    (h : Geom.BaseChange w A) (e : u.base = g) (hu : u.IsPull) :
    (bc u sq).Qiso :=
  bc_qiso_of_qiso u sq (h.arrow u e hu)

end MumfordTate.H.AJ.Edge.Gen

end OAI.NumberTheory.Transcendence
