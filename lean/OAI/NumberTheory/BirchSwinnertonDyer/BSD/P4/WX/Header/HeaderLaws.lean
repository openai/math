module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FiLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeaderJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WardT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardLaws

/-!
# Compatibility through shortening, coefficient maps, and layer

VP-level formulas, hence joint in all the finite coordinates at once.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 Bead Log

open Common Hodge
open scoped ObjLinear

variable {C : Context} {W : WX C} (H : W.Header)
variable (V : Primary) (p : Nat.Primes)

lemma dVP_geo (Y : Primary) (τ : ℕ)
    (f : Coeff.GeoMap V.obj Y.obj) (v : V.dR p)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y : ι → Y.dR p) (h : f.DRFormula v a y) :
    (H.dVP V p τ).col v ≫ H.dmap (H.G p) τ V Y f =
      ∑ i, (H.jetVP p τ (GJet.embed p τ (a i))).coeHom ≫ (H.dVP Y p τ).col (y i) := by
  simp only [jetVP_apply, dVP_col, ← record_geo, ← record_comp, ← record_sum]
  exact congrArg (H.record (H.G p) (H.S τ) (H.D Y τ))
    ((H.chamber τ).jet_geo V p Y f v a y h)

lemma betaVP_short (i : V.obj.ι) :
    H.betaVP V p 2 i ≫ H.short (H.G p) (plus V H.s.lo) =
      H.short (H.G p) 1 ≫ H.betaVP V p 1 i := by
  rw [betaVP, betaVP, ← record_shrink, ← record_shrink, ← record_comp, ← record_comp]
  exact congrArg (H.record (H.G p) (H.S 2) (H.L V 1))
    ((H.ward 2).toHolster.res_beta H.x H.s.lo V p (H.ward 1).toHolster H.restrict i)

lemma jetVP_short (z : GJet p 2) :
    (H.jetVP p 2 z).coeHom ≫ H.short (H.G p) 1 =
      H.short (H.G p) 1 ≫ (H.jetVP p 1 (GJet.trunc (by decide : 1 ≤ 2) z)).coeHom := by
  rw [jetVP_apply, jetVP_apply, ← record_shrink, ← record_comp, ← record_comp]
  exact congrArg (H.record (H.G p) (H.S 2) (H.S 1))
    ((H.chamber 2).res_mist p _ (H.chamber 1) H.restrict z)

lemma dVP_row_short (l : Module.Dual ℚ_[p] (V.dR p)) :
    (H.dVP V p 2).row l ≫ H.short (H.G p) 1 =
      H.short (H.G p) (plus V H.s.hi) ≫ (H.dVP V p 1).row l := by
  rw [dVP_row, dVP_row, ← record_shrink, ← record_shrink, ← record_comp, ← record_comp]
  exact congrArg (H.record (H.G p) (H.D V 2) (H.S 1))
    ((H.ward 2).row_res V p (H.ward 1) H.restrict l)

lemma dVP_short (v : V.dR p) :
    (H.dVP V p 2).col v ≫ H.short (H.G p) (plus V H.s.hi) =
      H.short (H.G p) 1 ≫ (H.dVP V p 1).col v := by
  apply (H.dVP V p 1).row_ext
  intro l
  rw [Category.assoc, ← dVP_row_short, Category.assoc, Columns.col_row_assoc, Columns.col_row,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

lemma layer_iso :
    ∃ i : H.vpF p (H.S 1) ≅ H.layer (H.G p) 1,
      (H.jetVP p 2 (GJet.t p 2)).coeHom =
        H.short (H.G p) 1 ≫ i.hom ≫ H.inc (H.G p) 1 := by
  rw [jetVP_apply]
  have h : P3.Patch.NatDuration (H.mist p 2 (GJet.t p 2)) (H.cut 1) :=
    H.cut_one.symm ▸ (H.chamber 2).duration p
  obtain ⟨e,he⟩ := h.t_layer H.le_two H.double H.d
  exact H.recognizes_layer (H.G p) 1 _ e he


/-! ## Integrality by testing the Fi exit on nominal sections -/

open Box Skip

private lemma integral_send {x y : W.Box} {X Y : W.vp}
    (r : RepBy x.sec X) (t : RepBy y.sec Y)
    {f : x.xsFi p ⟶ y.xsFi p} {g : x.boxF p ⟶ y.boxF p}
    (w : here f ≫ₛ y.leaveFi p = x.leaveFi p ≫ₛ here g) (i : W.α) :
    (((atopF r p).send (atopF t p) g).raw i).over (C.R.fi p) := by
  let j := Viewer.Bridge.square_id (A := Raw.baseChange (C.R.fi p).subtype)
    (x := (C.R.floorF p).obj (X.raw i)) (x' := (C.R.floorF p).obj (Y.raw i))
    (bridge_leaveFi (atop_forwardF r p i)) (bridge_leaveFi (atop_forwardF t p i)) w
  rw [show _ = _ from (at_peer _ _ ((atopF r p).rel_send (atopF t p) g) i).symm.trans j]
  exact fun _ _ => Subtype.property _

private lemma atop_eq (u : Key) :
    atopF (x := H.box u) (H.rep (.clear _) u) p = H.rep (H.G p) u :=
  H.onRep (.clear _) u (H.G p)

lemma record_integral (u v : Key) {f : H.slotF p u ⟶ H.slotF p v}
    (h : (H.tray u).PaidFi (H.tray v) p f) (i : W.α) :
    ((H.record (H.G p) u v f).raw i).over (C.R.fi p) := by
  obtain ⟨a,w⟩ := h
  rw [record, ← H.atop_eq p u, ← H.atop_eq p v]
  exact integral_send p (x := H.box u) (y := H.box v) _ _ (f := (Γmap a).app H.d)
    (square_iff.mpr (w H.d)) i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header
