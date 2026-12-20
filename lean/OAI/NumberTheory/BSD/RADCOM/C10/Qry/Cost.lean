module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarLaw

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

namespace GapProfile
variable {L : Type*} [SemilatticeSup L] [OrderTop L] {rank : L → ℝ}
  (g : GapProfile rank)

theorem antitone : Antitone g.g := by
  intro U V le
  simpa only [sup_eq_left.mpr le, sub_self, sub_nonpos] using g.sub_le V U

theorem nonneg (U : L) : 0 ≤ g.g U :=
  g.top.ge.trans (g.antitone le_top)

@[simp] theorem payoff_single [OrderBot L] (w : ℝ) (U : L) (t) :
    g.payoff (.single w U) t = t * g.g ⊥ - w * g.g U := by
  simp [payoff, Pens.single]

end GapProfile

variable {s : Kit} [s.StarLaw]
variable {I I' : Type} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}
variable {Y Z : s.N.Ob} {X : HMat I} {t r : ℝ}

open Sheet Kit
namespace Term

omit [s.StarLaw] in
private theorem pn (U : Term s P Y) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (Pens.single (t+r) U).Nonneg :=
  fun _ => add_nonneg ht hr


theorem F_le (hx : P.Legal X) (z) (U : Term s P Y) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    U.F X z t r ≤ t * U.rk X :=
  sub_le_self _ (W_nonneg hx z (pn U ht hr) t)

theorem F_le' (hx : P.Legal X) (z) (U : Term s P Y) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    U.F X z t r ≤ r * (Y.rk - U.rk X) := by
  have h := le_W_top hx z (pn U ht hr) t
  simp only [Fintype.sum_unique, show (Pens.single (t+r) U).tgt default = U from rfl,
    show (Pens.single (t+r) U).w default = t+r from rfl] at h
  rw [F]
  linarith

theorem F_scale (hx : P.Legal X) (z) (U : Term s P Y) (ht : 0 ≤ t) (hr : 0 ≤ r)
    {c : ℝ} (hc : 0 < c) :
    U.F X (c • z) (c ^ 2 * t) (c ^ 2 * r) = c ^ 2 * U.F X z t r := by
  rw [F, F, mul_sub, ← mul_assoc, ← W_scale hx z (pn U ht hr) t hc, ← mul_add]
  rfl

variable [s.PPRank]

theorem F_amp (hx : P.Legal X) (z) (U : Term s P Y) (Z : s.N.Ob) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (U.amp Z).F X z t r = U.F X z t r * Z.rk := by
  rw [F, F, rk_amp hx, ← mul_assoc, sub_mul, ← W_amp hx z (pn U ht hr)]
  rfl


theorem F_lift {X' : HMat I'} (hx : P'.Legal X') (z') {e : PinEmb P P'} (he : e.Free)
    (U : Term s P Y) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (U.lift e).F X' z' t r = U.F (X'.select e.anc) (QMat.select e.anc * z') t r := by
  rw [F, F, rk_lift hx he, ← W_lift hx z' he (pn U ht hr)]
  rfl

theorem F_map (hx : P.Legal X) (z) {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (hi : f.Iso)
    (U : Term s P Y) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (U.map Z f).F X z t r = U.F X z t r := by
  rw [F, F, rk_map_of_mono hx hf hi.1, ← W_map hx z (pn U ht hr) t hf hi]
  rfl

theorem F_mono (hx : P.Legal X) (z) (U : Term s P Y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) {t' r'} (ht' : t ≤ t') (hr' : r ≤ r') :
    U.F X z t r ≤ U.F X z t' r' := by
  obtain ⟨g, _, _, h, hb⟩ := opt_W hx z (pn U (ht.trans ht') (hr.trans hr')) t'
  rw [F, F, h, g.payoff_single]
  have b := hb (pn U ht hr) t
  rw [g.payoff_single] at b
  have c := g.sub_le ⊥ U
  rw [bot_sup_eq, rk_bot hx] at c
  nlinarith [g.nonneg U]


theorem F_nonneg (hx : P.Legal X) (z) (U : Term s P Y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) : 0 ≤ U.F X z t r := by
  apply le_trans _ (F_mono hx z U le_rfl le_rfl ht hr)
  obtain ⟨g, _, hn, h, _⟩ := opt_W hx z (pn U le_rfl le_rfl) 0
  rw [F, h, g.payoff_single]
  linarith

theorem F_zero (hx : P.Legal X) (U : Term s P Y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) : U.F X 0 t r = 0 :=
  le_antisymm ((F_le_of_BReached hx (.zero _ _) ht hr).trans_eq (neg_zero))
    (F_nonneg hx 0 U ht hr)

theorem F_bot (hx : P.Legal X) (z) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (⊥ : Term s P Y).F X z t r = 0 := by
  exact le_antisymm ((F_le hx z _ ht hr).trans_eq (by rw [rk_bot hx, mul_zero]))
    (F_nonneg hx z _ ht hr)

theorem F_top (hx : P.Legal X) (z) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (⊤ : Term s P Y).F X z t r = 0 := by
  exact le_antisymm ((F_le' hx z _ ht hr).trans_eq (by rw [rk_top hx, sub_self, mul_zero]))
    (F_nonneg hx z _ ht hr)

omit [s.PPRank] in
theorem F_sub_le (hx : P.Legal X) (z) (U V : Term s P Y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    U.F X z t r - V.F X z t r ≤
      t * ((U ⊔ V).rk X - V.rk X) + r * ((U ⊔ V).rk X - U.rk X) := by
  obtain ⟨g, _, _, h, hb⟩ := opt_W hx z (pn V ht hr) t
  rw [F, F, h, g.payoff_single]
  have b := hb (pn U ht hr) t
  rw [g.payoff_single] at b
  nlinarith [g.sub_le U V]

theorem F_sub_le_rdist (hx : P.Legal X) (z) (U V : Term s P Y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    U.F X z t r - V.F X z t r ≤ max t r * rdist X U V := by
  refine (F_sub_le hx z U V ht hr).trans
    ((add_le_add (mul_le_mul_of_nonneg_right (le_max_left t r)
      (sub_nonneg.mpr (rk_mono hx le_sup_right)))
      (mul_le_mul_of_nonneg_right (le_max_right t r)
      (sub_nonneg.mpr (rk_mono hx le_sup_left)))).trans_eq ?_)
  rw [← mul_add, rdist]
  congr 1
  linarith [rk_val hx U V]

theorem abs_F_sub_le (hx : P.Legal X) (z) (U V : Term s P Y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    |U.F X z t r - V.F X z t r| ≤ max t r * rdist X U V := by
  refine abs_sub_le_iff.mpr ⟨F_sub_le_rdist hx z U V ht hr, ?_⟩
  simpa only [rdist, sup_comm V U, inf_comm V U] using F_sub_le_rdist hx z V U ht hr

omit [s.PPRank] in
theorem locallyLipschitzOn_F [s.PPLL] (U : Term s P Y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    LocallyLipschitzOn {v : HMat I × QCol I | P.Legal v.1}
      (fun v => U.F v.1 v.2 t r) := by
  let S := {v : HMat I × QCol I | P.Legal v.1}
  let f (v : S) : {X | P.Legal X} := ⟨v.val.1, v.property⟩
  let g (v : S) : {v : HMat I × QCol I × ℝ | P.Legal v.1} :=
    ⟨(v.val.1, v.val.2, t), v.property⟩
  have hf : LipschitzWith 1 f :=
    fun v w => LipschitzWith.prod_fst v.val w.val
  have hg : LipschitzWith 1 g := by
    intro v w
    rw [ENNReal.coe_one, one_mul]
    change edist (v.val.1, v.val.2, t) (w.val.1, w.val.2, t) ≤ edist v.val w.val
    simp [Prod.edist_eq]
  rw [locallyLipschitzOn_iff_restrict]
  have h := U.locallyLipschitzOn_rk.restrict.comp hf.locallyLipschitz
  exact ((t • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.locallyLipschitz.comp h).sub
    ((locallyLipschitzOn_W (pn U ht hr)).restrict.comp hg.locallyLipschitz)

end Term
end OAI.NumberTheory.BSD.RADCOM.C10
