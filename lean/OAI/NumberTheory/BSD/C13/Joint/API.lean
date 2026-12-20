module
public import OAI.NumberTheory.BSD.C13.Joint.Defs
public import OAI.NumberTheory.BSD.C13.Renew.Reborn
public import OAI.NumberTheory.BSD.C08.Ext.Vertical
public import OAI.NumberTheory.BSD.C07.Persistence.Plus

/-!
# Joint module after renewal

Connection to elliptic teeth by evaluation on marker-diagonal
and elliptic widths, naturally for elliptic actions. Construction
statement for the joint module.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C13
open C07

namespace Joint

variable [RFClosed] [BagAPI]
variable {X : Case} {S T : ArithSys} {G : PhaseGroup} {e : S.Ext T}
variable {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
variable (v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k)
variable {d : ℕ} (D : Kit S X.E G (Fin d)) {K : ℝ} (h : D.Good K R)

/-- Full vertical-extension slot at marker tuple `a`. -/
abbrev toothSlot (B : Box) (w : ℝ) (a : Fin d → ℚ) : VerticalSlot R :=
  .full (D.obj h (.diag a)) B w

variable (J : Joint X (D.reborn h v.renew))

structure Connection (B : Box) (w : ℝ) {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) where
  iso {U W} (hu : GoodWidthIn {lam X} U) (hw : W = vWidth X a 0 + U) :
    (J.V B w).eval W ≅ᵦ (v.slot (toothSlot D h B w a)).eval U
  naturality {U U' W W'} (hu : GoodWidthIn {lam X} U) (hu' : GoodWidthIn {lam X} U')
      (hw : W = vWidth X a 0 + U) (hw' : W' = vWidth X a 0 + U')
      {s} (hs : s ∈ marks X.E (U' - U)) :
    (iso hu' hw').hom ∘ᵦ (J.V B w).act W W' s =
      (v.slot (toothSlot D h B w a)).act U U' s ∘ᵦ (iso hu hw).hom
  diag_eq : J.diag B w ha =
    (iso .zero (add_zero _).symm).trans (v.slotIso (toothSlot D h B w a))

def Connected : Prop :=
  ∀ B w {a : Fin d → ℚ} (ha : ∀ i, 0 < a i),
    Nonempty (J.Connection v D h B w ha)

end Joint

class JointAPI : Prop where
  build [RFClosed] [BagAPI] {X : Case} {S T : ArithSys} {G : PhaseGroup} {e : S.Ext T}
      {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
      (v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k)
      {d : ℕ} (hd : 0 < d) (D : Kit S X.E G (Fin d))
      {K K' : ℝ} (h : D.Good K R) (h' : (D.reborn h v.renew).Good K' R') :
    ∃ J : Joint X (D.reborn h v.renew), J.Aligns ∧ J.Connected v D h

end OAI.NumberTheory.BSD.C13
