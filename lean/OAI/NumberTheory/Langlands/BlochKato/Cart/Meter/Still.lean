module

public import OAI.NumberTheory.Langlands.BlochKato.Meter
public import OAI.NumberTheory.Langlands.BlochKato.Descent.ShiftWear
import OAI.NumberTheory.Langlands.BlochKato.Section.Crisp

/-!
# Global centering

At a tray with every patch centered, the scalar derivative vanishes
and the price of applying a twist differs by the pure scalar form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Model Descent Trace _root_.MeasureTheory ArithmeticIntersections.Packet

namespace Cart.Meter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F] {C : Cart F}
variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
variable [Fintype B.Bad] {ι : Type} [Fintype ι] {d : ι → B.D}
variable (A : C.Meter) (t : Tray d)
variable {x : ι → Score2 C.Ext} (fx : Fine x) {m : Mint F} (hm : Coin m)
variable (xc : ∀ i, (x i).mean = 0) (mc : ∀ p, rk (cash m p) = 0)
include A t fx hm xc mc

theorem still (e : B.D) : inc χ e (C.bill d x m) = B.form e := by
  have free : inc χ e F.free = B.form e := by
    rw [A.affine.full A.affine.free, F.ax.charges_free, A.affine.spectral_free]
    simp [polar]
  rw [← free]
  apply A.affine.euler.still A.affine.free (split C t)
    ((A.law t).mosaic (A.hit t fx hm))
  rw [free]
  rintro (j|p) -
  · obtain ⟨_,_,_,_,_,H,f,_,hf,-⟩ := finite_pair (fx j) (fx j)
    have glow : Glow C.ext (d j) (x j).toScore (C.chips d x m (.inl j)) :=
      (A.hit t fx hm (.inl j)).2
    rw [Trace.inc_price A.affine.line (C.ext.crisp A.std A.affine) (t.slot j).nonneg
      (I := B.cross (d j) e)
      (fun t => by simp [B.form_add,mul_comm]) hf glow,
      integral_add .of_finite .of_finite, integral_const_mul, ← hf.mean, xc, mul_zero,
      add_zero, integral_const]
    have mass : rk (⊤ : C.Ext) = 1 := by
      simpa [show C.hom.scale = 1 by rfl, F.basic.rk_top] using (C.hom.rk_apply ⊤).symm
    simp [H.total,mass]
  · change inc χ e (m p) = _
    have r : rk ((F.axisScope (B.far p.1 p.2) F.free p.1).pt (m p)) = 0 := mc p
    rw [Strand.inc_pt (B.far_nonneg _ _) (by simp) (B.deg_far_pos _ _) A.affine
      (by simp) (hm p).adm (hm p).near,r,mul_zero,add_zero]

theorem charges : (C.bill d x m).charges = 0 := by
  ext j
  obtain ⟨p,-,h⟩ := B.D.axis (!j) (a := 1) zero_le_one
  have k := A.still t fx hm xc mc p.val
  rw [A.affine.full (A.adm t fx hm), h] at k
  cases j <;> simpa [B.cls_pr, wp, polar] using k

/-- A scalar twist of the centered patches: no assumptions on
the result except the gluing identity. -/
theorem moved {Y : ι ⊕ Bank B → F.Model} {w}
    (s : ι ⊕ Bank B → ℝ)
    (parts : ∀ j, Y j = twist (s j • (C.board d).d j) (C.chips d x m j))
    (whole : Paste F.free Finset.univ (C.board d).d Y w) :
    let d' := ∑ j, s j • (C.board d).d j
    w.Admissible ∧ w.charges = B.D.deg d' ∧ χ w = C.price d x (cash m) + B.form d' := by
  intro d'
  have e := whole.unique
    (sum_step_paste (split C t) s (A.paste t fx hm) (fun j _ => parts j))
  change w = twist d' _ at e
  rw [e,F.ax.charges_twist,A.charges t fx hm xc mc,zero_add,A.pay t fx hm]
  exact ⟨A.affine.twist (A.adm t fx hm) _, rfl,
    (sub_eq_iff_eq_add'.mp (A.still t fx hm xc mc d'))⟩

end Cart.Meter
end OAI.NumberTheory.Langlands.BlochKato
