module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BaseOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Based
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rename

/-!
# Changing coefficients in a scalar system

Base-change sends licensed tensor presentations to licensed tensor
presentations with mapped matrices. It therefore also transports all
the isomorphism properties in families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD
open Log

variable {A R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']
variable {φ : R →+* R'} {ψ : R' →+* R''}

namespace Log

namespace Presentation.Sent
variable {S T U : Subring R} {S' T' U' : Subring R'}
variable (h : Cross S T U) (k : Cross S' T' U')
variable {X : RawOver S} {Y : RawOver T} {X' : RawOver S'} {Y' : RawOver T'}
variable {p : Presentation X.raw} {p' : Presentation X'.raw}
variable {q : Presentation Y.raw} {q' : Presentation Y'.raw}

theorem tensor (hp : Sent φ p p') (hq : Sent φ q q') (ovP ovP' ovQ ovQ') :
    Sent φ (tensor h p q ovP ovQ) (tensor k p' q' ovP' ovQ') :=
  ⟨hp.i.matrix.kron hq.i.matrix, hp.p.matrix.kron hq.p.matrix⟩

end Presentation.Sent

namespace VP
variable {L : Plot R} {L' : Plot R'}
variable {I : Type} {b : Budget I}
variable {S T U : I → Subring R} {S' T' U' : I → Subring R'}
variable (h : ∀ i, Cross (S i) (T i) (U i)) (k : ∀ i, Cross (S' i) (T' i) (U' i))

variable {X X₁ : VP L b S} {Y Y₁ : VP L b T}
variable {X' X₁' : VP L' b S'} {Y' Y₁' : VP L' b T'}
variable {F : PlotHom L L'}

theorem Sent.tensor {f : X ⟶ X₁} {f' : X' ⟶ X₁'}
    {g : Y ⟶ Y₁} {g' : Y' ⟶ Y₁'}
    (hf : Sent φ f f') (hg : Sent φ g g') :
    Sent φ ((tensor h).map f g) ((tensor k).map f' g') :=
  fun i => (hf i).matrix.kron (hg i).matrix

theorem Based.tensor (hx : Based F X X') (hy : Based F Y Y') :
    Based F ((tensor h).obj X Y) ((tensor k).obj X' Y') :=
  let ⟨_,p,_,p',x⟩ := hx
  let ⟨_,q,_,q',y⟩ := hy
  ⟨_,tensor_licensed h p q,_,tensor_licensed k p' q',
    fun i => Presentation.Sent.tensor (h i) (k i) (x i) (y i) ..⟩

theorem Based.transferIso
    (hx : Based F X X') (hy : Based F X₁ X₁')
    (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i)
    {f : ∀ i, X.raw i ⟶ X₁.raw i} {f' : ∀ i, X'.raw i ⟶ X₁'.raw i}
    {P : Prop}
    (h : LiftWith X X₁ f (fun g => P → IsIso g))
    (hf : ∀ i, Raw.Sent F.f (f i) (f' i)) :
    LiftWith X' X₁' f' (fun g => P → IsIso g) :=
  ⟨hx.castMap hy hs h.hom,
    fun i => (hx.ofCastMap hy hs h.hom i).unique (hf i) rfl, by
      intro hp
      have := h.prop hp
      infer_instance⟩

end VP
end Log

namespace P2
variable {L : Plot R} {L' : Plot R'} {L'' : Plot R''}
variable {M : Support A R} {M' : Support A R'} {M'' : Support A R''}
variable {P S : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] {r : P}
variable {G G' : Layout A P S r}
variable (W : Scalar G L M)
variable (H : PlotHom L L') (p : H.Supported M M')
variable (J : PlotHom L' L'') (q : J.Supported M' M'')
variable {ι : Type} {b : Budget ι}

theorem ScalarCore.based (W : ScalarCore G L M) {s D} (d : G.Fits b s D) :
    VP.Based H (W.obj d) ((W.baseChange H p).obj d) :=
  VP.Based.graph H (p.via s) (W.obj d)

namespace Scalar

/-- Change coefficients in a scalar system. This is strictly compatible
with composition, identity and restriction. -/
@[instance_reducible]
def baseChange (W : Scalar G L M) (H : PlotHom L L') (p : H.Supported M M') : Scalar G L' M' where
  toScalarOps := W.toScalarOps.baseChange H p
  laws := W.laws.baseChange H p
  lift_mul := by
    intro _ _ _ _ z x _ _ _ d e f h
    exact VP.Based.transferIso
      (VP.Based.tensor (fun i => M.cross (x i)) (fun i => M'.cross (x i))
        (W.based H p d) (W.based H p e))
      (W.based H p f) (p.via z) (W.lift_mul x d e f h)
      (fun i => (ScalarOps.Sent.graph H p W.toScalarOps).mul (d.good i) (e.good i)
        ((d.on i).disjoint (e.on i) (x i)) (f.good i) (h i))
  lift_unit := by
    intro _ b s _ d h
    exact VP.Based.transferIso (VP.Based.free H _ _ _ (Budget.Fits.const b 1))
      (W.based H p d) (p.via s) (W.lift_unit d h)
      (fun i => (ScalarOps.Sent.graph H p W.toScalarOps).unit (d.good i) (h i))

theorem baseChange_core :
    (W.baseChange H p).toScalarCore = W.toScalarCore.baseChange H p := rfl

theorem baseChange_ops :
    (W.baseChange H p).toScalarOps = W.toScalarOps.baseChange H p := rfl

theorem baseChange_id : W.baseChange _ (PlotHom.supported_id _ _) = W := rfl

theorem baseChange_trans :
    (W.baseChange H p).baseChange J q = W.baseChange (H.trans J) (p.trans q) := rfl

theorem baseChange_restrict (g : G' ≤ G) :
    (W.restrict g).baseChange H p = (W.baseChange H p).restrict g := rfl

theorem sent_baseChange :
    ScalarOps.Sent H.f W.toScalarOps (W.baseChange H p).toScalarOps := by
  exact ScalarOps.Sent.graph ..

end Scalar

namespace ScalarCore.Eqv.Sent

theorem hereApp {W V : ScalarCore G L M} {W' V' : ScalarCore G L' M'}
    {e : Eqv W V} {e' : Eqv W' V'} (h : Sent φ e e') {s D} (d : G.On s D) :
    RawOver.Sent φ (e.hereApp d) (e'.hereApp d) :=
  h.app d.good

end ScalarCore.Eqv.Sent

namespace Scalar.Eqv

variable {W} {V V' : Scalar G L M}

/-- Change coefficients on an equivalence. -/
@[instance_reducible]
def baseChange (e : Eqv W V) (H : PlotHom L L') (p : H.Supported M M') :
    Eqv (W.baseChange H p) (V.baseChange H p) where
  toEqv := e.toEqv.baseChange H p
  app_unit d h := by
    have q := ScalarCore.Eqv.Sent.graph H p e.toEqv
    exact (((W.sent_baseChange H p).hereUnit d h).comp (q.hereApp d)).unique
      ((V.sent_baseChange H p).hereUnit d h) (e.app_unit d h)
  app_mul x _ _ _ d d' f h := by
    have q := ScalarCore.Eqv.Sent.graph H p e.toEqv
    exact (((W.sent_baseChange H p).hereMul x d d' f h).comp (q.hereApp f)).unique
      ((RawOver.Sent.kron (M.kron x) (M'.kron x) (q.hereApp d) (q.hereApp d')).comp
       ((V.sent_baseChange H p).hereMul x d d' f h))
      (e.app_mul x d d' f h)

variable (e : Eqv W V)

theorem baseChange_eqv :
    (e.baseChange H p).toEqv = e.toEqv.baseChange H p := rfl

theorem sent_baseChange : ScalarCore.Eqv.Sent H.f e.toEqv (e.baseChange H p).toEqv :=
  ScalarCore.Eqv.Sent.graph H p e.toEqv

theorem baseChange_id : e.baseChange _ (PlotHom.supported_id _ _) = e := rfl

theorem baseChange_trans :
    (e.baseChange H p).baseChange J q = e.baseChange (H.trans J) (p.trans q) := rfl

theorem baseChange_restrict (g : G' ≤ G) :
    (e.restrict g).baseChange H p = (e.baseChange H p).restrict g := rfl

theorem refl_baseChange :
    (refl W).baseChange H p = refl (W.baseChange H p) := rfl

theorem trans_baseChange (g : Eqv V V') :
    (e.trans g).baseChange H p = (e.baseChange H p).trans (g.baseChange H p) :=
  Eqv.ext (e.toEqv.trans_baseChange H p g.toEqv)

theorem symm_baseChange :
    e.symm.baseChange H p = (e.baseChange H p).symm :=
  Eqv.ext (e.toEqv.symm_baseChange H p)

end Scalar.Eqv


section Rename
/-! ## Compatibility with axis renaming -/

variable {A₀ P₀ S₀ : Type*} [AddCommGroup P₀] [PartialOrder P₀]
variable [AddCommGroup S₀] [PartialOrder S₀] [SeamFlip S₀] {r₀ : P₀}
variable {G₀ : Layout A₀ P₀ S₀ r₀}
variable {M₀ : Support A₀ R} {M₀' : Support A₀ R'}
variable (p₀ : H.Supported M₀ M₀')
variable (ρ : Layout.Rename G₀ G) (m : ρ.Admits M₀ M) (m' : ρ.Admits M₀' M')

namespace ScalarCore

theorem baseChange_rename (W : ScalarCore G L M) :
    (W.rename ρ m).baseChange H p₀ = (W.baseChange H p).rename ρ m' := rfl

theorem Eqv.baseChange_rename {W V : ScalarCore G L M} (e : Eqv W V) :
    (e.rename ρ m).baseChange H p₀ = (e.baseChange H p).rename ρ m' := rfl

theorem Sent.rename {W : ScalarCore G L M} {W' : ScalarCore G L' M'}
    (h : Sent φ W W') :
    Sent φ (W.rename ρ m) (W'.rename ρ m') :=
  ⟨fun d e k => h.map (ρ.good d) (ρ.good e) (ρ.mono d e k)⟩

theorem Eqv.Sent.rename {W V : ScalarCore G L M} {W' V' : ScalarCore G L' M'}
    {e : Eqv W V} {e' : Eqv W' V'} (h : Eqv.Sent φ e e') :
    Eqv.Sent φ (e.rename ρ m) (e'.rename ρ m') :=
  ⟨fun d => h.app (ρ.good d)⟩

end ScalarCore

namespace ScalarOps

theorem baseChange_rename (W : ScalarOps G L M) :
    (W.rename ρ m).baseChange H p₀ = (W.baseChange H p).rename ρ m' := rfl

theorem Sent.rename {W : ScalarOps G L M} {W' : ScalarOps G L' M'}
    (h : Sent φ W W') :
    Sent φ (W.rename ρ m) (W'.rename ρ m') :=
  ⟨h.toSent.rename ρ m m',
   fun d e hd f k =>
     h.mul (ρ.good d) (ρ.good e) (ρ.disjoint hd) (ρ.good f) (ρ.box_le d e hd f k),
   fun d k => h.unit (ρ.good d) (ρ.base_le d k)⟩

end ScalarOps

namespace Scalar

theorem baseChange_rename :
    (W.rename ρ m).baseChange H p₀ = (W.baseChange H p).rename ρ m' := rfl

theorem Eqv.baseChange_rename {W V : Scalar G L M} (e : Eqv W V) :
    (e.rename ρ m).baseChange H p₀ = (e.baseChange H p).rename ρ m' := rfl

end Scalar

end Rename
end P2
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
