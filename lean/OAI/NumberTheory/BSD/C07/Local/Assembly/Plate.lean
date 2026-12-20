module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.FocusRay
public import OAI.NumberTheory.BSD.C07.Local.Assembly.Invoice
public import OAI.NumberTheory.BSD.C07.Payload.Local
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Ray gives a clean cut
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet OrderDual
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

namespace Beacon

section
variable {b : Beacon S E p ω} {J : Scope} {F : BLex (widthChart E J) S.A}
variable {D D' : b.pt.D.Obj} {W : Width}

private theorem Shows.link {i : (F.red b.pt).eval W ≅ₒ D}
    {u : D.Cut} {l : Set Phase → (D ⟶ₒ D)} {x t}
    (h : Shows (b := b) (F := F) (W := W) i u l x t)
    (e : D ≅ₒ D') {u' : D'.Cut} {l' : Set Phase → (D' ⟶ₒ D')}
    (cut : e.hom.map u = u')
    (sq : ∀ s, Sq e.hom e.hom (l s) (l' s)) :
    Shows (b := b) (F := F) (W := W) (i.trans e) u' l' x t := by
  subst u'
  refine ⟨h.clean, ?_, h.cleanThrough, ?_, ?_⟩
  · rw [Iso.trans_hom, Hom.comp_map, h.cut]
  · intro s
    rw [Iso.trans_hom, Hom.comp_map, h.cutThrough, (sq s).w_map_comap]
  · intro s
    rw [← (sq s).w_map]
    exact e.hom.map_mono (h.stable s)

end

variable [RFClosed] {κ : Type} [Finite κ]
variable (b : Beacon S E p ω) {D : Kit S E ⊤ κ} {v : Veil κ}
variable {q w : ℚ} {r : Ray} {m : Axis} {K : ℝ}

abbrev pitLamp (b : Beacon S E p ω) (D : Kit S E ⊤ κ) (v : Veil κ)
    (q w : ℚ) (s : Set Phase) :
    b.pit D v q w ⟶ₒ b.pit D v q w :=
  (v.lower b D q).proj s ⊗ₕ (b.horiz w).id

private theorem socket_square (s) :
    Sq (b.socket D v q w).hom (b.socket D v q w).hom
      ((v.studio m).boardProjAt D b.pt s (v.fill q) (singleW w))
      (b.pitLamp D v q w s) :=
  dockOp b.pt (b.jack w) (b.jack w) ((v.lower b D q).proj s) (.hid _)

variable [BoardAPI]

private theorem socket_cut (h : D.Valid K) (fit : r.Fits v.B q w) :
    (b.socket D v q w).hom.map
      (ofDual (b.pt.dspec _ (v.tableCut D r q w))) =
        b.kernel D v q w r := by
  rw [Veil.tableCut,
    (v.table_valid h fit).dspec_diag b.good v.col () r.τ fit.slope (v.crit D fit)]
  exact b.socket_diag D v q w r

variable [AmbientAPI] [LexRedAPI] [CoupledCutsAPI] [MosaicAPI] [LocalMosaicAPI]

theorem shows (hm : Port m) (h : D.Valid K) (sp : D.DiagSpecial)
    (fit : r.Fits v.B q w) :
    Shows (b := b) (F := (v.pair D m).F) (W := v.wt D m q w)
      (b.tune (v.valid D m h hm) fit.pos)
      (b.kernel D v q w r) (b.pitLamp D v q w)
      (v.diag D m r) (v.through D m r) := by
  have pic := v.picture hm h fit
  have fromBoard : Shows (b := b) (F := (v.pair D m).F) (W := v.wt D m q w)
      (pic.redIso b.pt)
      (ofDual (b.pt.dspec _ (v.tableCut D r q w)))
      (fun s => (v.studio m).boardProjAt D b.pt s (v.fill q) (singleW w))
      (v.diag D m r) (v.through D m r) :=
    ⟨pic.clean b.good, pic.redCut b.good,
      pic.clean_through sp b.good, pic.redCut_through sp b.good,
      pic.stableAt sp b.good⟩
  exact fromBoard.link _ (b.socket_cut h fit) b.socket_square

end Beacon
end OAI.NumberTheory.BSD.C07.Local
