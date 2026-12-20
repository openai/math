module
public import OAI.NumberTheory.BSD.C07.Rays.Column
public import OAI.NumberTheory.BSD.C07.Rays.Together
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Vertical
import OAI.NumberTheory.BSD.C04.Herm.RankOne

/-!
Vertical triangle at a high diagonal width and preservation
to a lower real width, via full realization of the vertical module.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped ComplexOrder
namespace OAI.NumberTheory.BSD.C07

public section

variable [RFClosed]
variable {S : ArithSys} {G E : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

namespace Coupled

abbrev vat := rfG (S.goodEnv G) (.slot C.B C.w)

/-- Burst for the vertical push. -/
@[expose] def liftNorth (W : Width) (a : κ → ℚ) :
    Burst (C.V.gen.eval W) (C.pkt.slot (Herm.diag a) C.B C.w).fiber
      (RayKey E (C.view.wt a - W)) :=
  (C.V.gen.spread W (C.view.wt a)).post
    (C.vat.map (C.marks.vertMap C.view a))

abbrev northPkt (A : Herm κ ℚ) (v : Col κ) (g : Dyad) (d : ℝ) :=
  C.pkt.Y A C.B C.w v g d

private lemma pull {A A'} {X : (S.R G).Obj}
    (f : C.pkt.W A ⟶ₒ C.pkt.W A') (g : X ⟶ₒ C.pkt.W A) (k : X ⟶ₒ C.pkt.W A')
    (hf : C.pkt.Respects f) (sq : f.comp g = k) (v b d) :
    (C.vat.map k).dmap (C.northPkt A' v b d) ≤
      (C.vat.map g).dmap (C.northPkt A v b d) := by
  rw [← sq, AddFun.map_comp, Hom.comp_dmap]
  refine Hom.dmap_mono _ ?_
  exact Hom.map_le.mp (hf C.B C.w v b d)

private lemma send_pkt (h : C.Valid) (M : C.marks.Realization C.view)
    {W A} (hf : C.view.FullFit W A) {a} (ha : C.view.Fit a)
    (v b d) :
    (C.liftNorth W a).send (C.northPkt (Herm.diag a) v b d) ≤
      (C.vat.map (M.iso hf).hom).dmap (C.northPkt A v b d) := by
  have hh : C.view.FullFit (C.view.wt a) (Herm.diag a) :=
    ⟨h.view.good_wt, ha.pd, RealMatrix.diagW, ha.full_wt.symm⟩
  refine Burst.send_le _ fun s => ?_
  let act := (C.marks.vertical C.view).act W (C.view.wt a) s.val
  change ((C.vat.map (C.marks.vertMap C.view a)).comp
    (C.vat.map act)).dmap _ ≤ _
  rw [← AddFun.map_comp]
  refine pull C _ _ _ (M.respects hf hh s.2) ?_ v b d
  simp [Hom.assoc, M.diag ha hh, act]

variable {C} {δ : ℝ}

private lemma sign (hp : C.pkt.Base .full δ) (A) (x : κ) (s : ℤˣ) (b d) :
    C.northPkt A (.axis x) b d =
    C.northPkt A (SignedAxis.mk x s).col ((s : ℤ) • b) d := by
  rw [← SignedAxis.col_pos]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [Units.val_one, one_smul]; rfl
  · rw [show SignedAxis.mk x (-1) = -(SignedAxis.pos x) from rfl, SignedAxis.col_neg,
      Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact (hp.neg ..).symm

private lemma triangle (hp : C.pkt.Base .full δ) (R : Rays.Scene C.B Y η)
    {a} (ha : C.view.Fit a) (p q) {d : ℝ} (hd : 0 ≤ d) :
    C.northPkt (Herm.diag a) (.axis (C.view.e R.y.i)) p d ⊓
    C.northPkt (Herm.diag a) (.axis (C.view.e R.y.j)) q d ≤
    C.northPkt (Herm.diag a) (R.column C.view) ((R.s : ℤ) • p + q) (2*d) := by
  rw [sign hp _ _ R.s, ← SignedAxis.col_pos, two_mul]
  exact hp.mix rfl (Herm.pd_diag_iff.mpr ha.pos) (Herm.isDiag_diag _) _ _
    (R.idx_ne C.view) _ _ hd hd

/-- Vertical data for gathering. -/
lemma Valid.north [VerticalAPI] (h : C.Valid) (hp : C.pkt.Base .full δ)
    (hm : C.marks.IsFull) (R : Rays.Scene C.B Y η) {t} (ht : 0 ≤ t)
    {a} (ha : C.view.Fit a) {d : ℝ} (hd : 0 ≤ d) :
    ∃ f : C.V.gen.eval (R.V t) ≅ₒ (C.pkt.slot (C.view.full (R.V t)) C.B C.w).fiber,
    ∀ p q, (C.liftNorth (R.V t) a).send
      (C.northPkt (Herm.diag a) (.axis (C.view.e R.y.i)) p d ⊓
       C.northPkt (Herm.diag a) (.axis (C.view.e R.y.j)) q d)
      ≤ f.hom.dmap (C.northPkt (C.view.full (R.V t))
        (R.column C.view) ((R.s : ℤ) • p + q) (2*d)) := by
  obtain ⟨M⟩ := VerticalAPI.realized hm hp h.view
  have hf : C.view.FullFit (R.V t) (C.view.full (R.V t)) :=
    ⟨R.V_good h.view.uni t, R.V_pd h.view.uni ht, R.V_real t, rfl⟩
  refine ⟨C.vat.mapIso (M.iso hf), fun p q => ?_⟩
  exact (Burst.mono _ (triangle hp R ha p q hd)).trans (C.send_pkt h M hf ha ..)

end Coupled
end
end OAI.NumberTheory.BSD.C07
