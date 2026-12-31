module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Film
public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Specialized slot rectangles between tapes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L) (k : ℝ)

lemma kernel_zero (w) : (m.hl k).kernel w 0 = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [m.kernel_rk k (f := 0) (by simp),L.unary.rk_top,m.mass]
  simp

variable [B.R.Ambient] [RectangleTheory] [JetLevelAPI]
    {X A F H : Profile L.K} {w : ℝ≥0} (r : ℝ) (v : ℝ≥0)

lemma rectangle₂ (hw : (H+X).mass ≤ w) (h : SecondRect X A F) :
    L.unary.ten.cyl _ ((m.hl r).kernel v F) ⊓ L.unary.ten.lcyl _ ((m.hl k).kernel w H) ≤
      (m.hl k).jet w (H+X) ((m.hl r).kernel v A) := by
  apply L.D.sub.incl.app_le_app.mp
  rw [(m.hl k).onWires.incl_jet hw,RawPP.Hom.app_inf,L.D.sub.incl.app_cyl,L.D.sub.incl.app_lcyl]
  simp only [(m.hl k).onWires.incl_kernel,(m.hl r).onWires.incl_kernel]
  erw [wires_cyl,wires_lcyl]
  exact RectangleTheory.second (m.hl k).jetSetup (m.hl r).jetSetup (p := .tape)
    (w := w) (H := H) hw v.property h

lemma rectangle₁ (hw : (H+X).mass ≤ w) (h : FirstRect X A F) :
    (m.hl k).jet w (H+X) ((m.hl r).kernel v A) ⊓ L.unary.ten.lcyl _ ((m.hl k).kernel w H) ≤
      L.unary.ten.cyl _ ((m.hl r).kernel v F) ⊔ L.unary.ten.lcyl _ ((m.hl k).kernel w (H+X)) := by
  apply L.D.sub.incl.app_le_app.mp
  rw [RawPP.Hom.app_inf,(m.hl k).onWires.incl_jet hw,RawPP.Hom.app_sup,L.D.sub.incl.app_cyl,
    L.D.sub.incl.app_lcyl,L.D.sub.incl.app_lcyl]
  simp only [(m.hl k).onWires.incl_kernel,(m.hl r).onWires.incl_kernel]
  erw [wires_cyl,wires_lcyl,wires_lcyl]
  exact RectangleTheory.first (m.hl k).jetSetup (m.hl r).jetSetup (p := .tape)
    (w := w) (H := H) hw v.property h

variable {d : ℝ} (hd : 0 < d)
include hd

lemma rect₂ (hw : (H+X).mass ≤ w) (h : SecondRect X A F) :
    (m.χ.read d).sp (L.unary.ten.cyl _ ((m.hl r).kernel v F)) ⊓
      (m.χ.read d).sp (L.unary.ten.lcyl _ ((m.hl k).kernel w H)) ≤
        (m.χ.read d).sp ((m.hl k).jet w (H+X) ((m.hl r).kernel v A)) := by
  have := independent (L := L)
  rw [← (drift m.χ).rect_inf hd]
  exact ((drift m.χ).tan.good d).obs.mono (m.rectangle₂ k r v hw h)

lemma rect₁ (hw : X.mass ≤ w) (h : FirstRect X A F) :
    (m.χ.read d).sp ((m.hl k).jet w X ((m.hl r).kernel v A)) ≤
      (m.χ.read d).sp (L.unary.ten.cyl _ ((m.hl r).kernel v F)) ⊔
        (m.χ.read d).sp (L.unary.ten.lcyl _ ((m.hl k).kernel w X)) := by
  have := independent (L := L)
  have t := m.rectangle₁ k r v (w := w) (H := 0) (by simpa) h
  rw [zero_add,m.kernel_zero,TensorPP.lcyl_top,inf_top_eq] at t
  rw [← (drift m.χ).rect_sup hd]
  exact ((drift m.χ).tan.good d).obs.mono t

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
