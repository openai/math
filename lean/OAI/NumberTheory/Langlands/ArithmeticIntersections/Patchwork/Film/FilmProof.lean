module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.StripBlock

/-!
# Priced seam of a lawful film
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Filter
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {I : Type} {S : Specs I}
variable [Rows C] {L : LabelCat C S.sensors} [L.Law] {A B : Row L.cat}
namespace Film
variable {D A' B' : Row L.cat} {F : Film L}
variable {x : F.Strip A} {y : F.Strip B} {z : F.Strip D}
variable {x' : F.Strip A'} {y' : F.Strip B'}
variable {f : Mor A.obj B.obj} {g : Mor B.obj D.obj} {f' : Mor A'.obj B'.obj}
variable (hv : F.Lawful)
variable {J K : ℝ}
namespace Strip

theorem Partnered.finite (hx : x.Partnered) (hJ : 0 < J) : x.val (aid _) x J < ⊤ := by
  rw [← expAt.lt_top hJ, hx hJ]
  exact ENNReal.ofReal_lt_top

lemma Both.symm {e : A.Iso B} (h : x.Both e y) : y.Both e.symm x := ⟨h.2,h.1⟩

include hv

theorem gap_le {x' : F.Strip A} {y' : F.Strip B} (e : A.Iso B)
    (l : x.Route e.hom y) (r : y'.Route e.inv x') (hJ : 0 < J) :
    x.val (aid _) x' J ≤ y.val (aid _) y' J := by
  have h := l.pre hv e.same r.tgt hJ e.inv
  have k := r.post hv l.tgt hJ (aid _)
  simp at h k
  exact h.trans k

theorem Both.gap_eq {x' : F.Strip A} {y' : F.Strip B} {e : A.Iso B}
    (l : x.Both e y) (r : x'.Both e y') (hJ : 0 < J) :
    x.val (aid _) x' J = y.val (aid _) y' J :=
  (gap_le hv e l.1 r.2 hJ).antisymm (gap_le hv e.symm l.2 r.1 hJ)

lemma Good.refl (h : x.Good) : x.Both (.refl _) x := ⟨.id hv h, .id hv h⟩

namespace Admissible

theorem origin (A : Row L.cat) : (F.origin A).Admissible :=
  ⟨.origin hv A, hv.origin A, (hv.origin A).finite, (hv.origin A).finite⟩

theorem transfer (hx : x.Admissible) {e : A.Iso B} (h : x.Both e y) : y.Admissible := by
  have t : (F.origin A).Both e (F.origin B) := ⟨.origin hv .., .origin hv ..⟩
  refine ⟨h.1.tgt, ?_, ?_, ?_⟩
  · intro J hJ
    rw [← h.gap_eq hv h hJ, hx.partner hJ, e.dim_eq]
  · intro J hJ
    rw [← h.gap_eq hv t hJ]
    exact hx.lower hJ
  · intro J hJ
    rw [← t.gap_eq hv h hJ]
    exact hx.upper hJ

theorem shift (hx : x.Admissible) (t) : (x.shift t).Admissible := by
  have hx' := hx.good.shift t
  refine ⟨hx', ?_, ?_, ?_⟩
  · intro J hJ
    rw [val_shift_left hv hx.good hx' _ hJ, val_shift_right hv hx.good hx.good _ hJ,
      add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, hx.partner hJ]
  · intro J hJ
    rw [val_shift_left hv hx.good (.origin hv A) _ hJ]
    exact EReal.add_lt_top (hx.lower hJ).ne (by simp)
  · intro J hJ
    rw [val_shift_right hv (.origin hv A) hx.good _ hJ]
    exact EReal.add_lt_top (hx.upper hJ).ne (by simp)

theorem finite_origin (hy : y.Admissible) (h : A.Same B) (f : Mor A.obj B.obj) (hJ : 0 < J) :
    (F.origin A).val f y J < ⊤ := by
  have k := (Route.origin hv A B f).pre hv h hy.good hJ (aid _)
  simp at k
  exact k.trans_lt (hy.upper hJ)

theorem finite (hx : x.Admissible) (hy : y.Admissible) (h : A.Same B) (f) (hJ : 0 < J) :
    x.val f y J < ⊤ := by
  have l := hx.lower (half_pos hJ)
  have r := hy.finite_origin hv h f (half_pos hJ)
  have k := val_sew hv (.refl _) hx.good hy.good l r (half_pos hJ) (half_pos hJ)
  rw [add_halves] at k
  simp at k
  exact k.trans_lt (EReal.add_lt_top l.ne r.ne)

lemma of_origin {z : F.Strip A} (hx : x.Good) (hz : z.Both (.refl _) (F.origin A))
    (p : x.Partnered) (l : ∀ ⦃J⦄, 0 < J → x.val (aid _) z J < ⊤)
    (r : ∀ ⦃J⦄, 0 < J → z.val (aid _) x J < ⊤) : x.Admissible := by
  refine ⟨hx,p,?_,?_⟩
  · intro J hJ
    rw [← (hx.refl hv).gap_eq hv hz hJ]
    exact l hJ
  · intro J hJ
    rw [← hz.gap_eq hv (hx.refl hv) hJ]
    exact r hJ

/-- Generic closure by a finite price formula on diagonal channels. -/
lemma combine (hx : x.Admissible) (hy : y.Admissible)
    (op : F.Strip A → F.Strip B → F.Strip D)
    (m : ENNReal → ENNReal → ENNReal)
    (hg : (op x y).Good)
    (ho : (op (F.origin A) (F.origin B)).Both (.refl _) (F.origin D))
    (pr : ∀ {x x' : F.Strip A} {y y' : F.Strip B}, x.Admissible → x'.Admissible →
      y.Admissible → y'.Admissible → ∀ ⦃J⦄, 0 < J →
        expAt J ((op x y).val (aid _) (op x' y') J) =
          m (expAt J (x.val (aid _) x' J)) (expAt J (y.val (aid _) y' J)))
    (md : m (ENNReal.ofReal A.dim) (ENNReal.ofReal B.dim) = ENNReal.ofReal D.dim)
    (mf : ∀ {a b}, a < ⊤ → b < ⊤ → m a b < ⊤) :
    (op x y).Admissible := by
  apply of_origin hv hg ho
  · intro J hJ
    rw [pr hx hx hy hy hJ, hx.partner hJ, hy.partner hJ, md]
  · intro J hJ
    rw [← expAt.lt_top hJ, pr hx (origin hv A) hy (origin hv B) hJ]
    exact mf ((expAt.lt_top hJ).mpr (hx.lower hJ)) ((expAt.lt_top hJ).mpr (hy.lower hJ))
  · intro J hJ
    rw [← expAt.lt_top hJ, pr (origin hv A) hx (origin hv B) hy hJ]
    exact mf ((expAt.lt_top hJ).mpr (hx.upper hJ)) ((expAt.lt_top hJ).mpr (hy.upper hJ))

theorem sum (hx : x.Admissible) (hy : y.Admissible) (h : A.Same B) :
    (x.sum h y).Admissible := by
  apply hx.combine hv hy (.sum h) (·+·) (hx.good.sum hv hy.good h) (both_origin_sum hv h)
  · intro z z' w w' hz hz' hw hw' J hJ
    simpa only [bip.map_aid] using! val_sum hv h h hz.good hz'.good hw.good hw'.good
      (aid _) (aid _) hJ
  · rw [Row.dim_sum, ENNReal.ofReal_add A.dim_pos.le B.dim_pos.le]
  · exact fun a b => ENNReal.add_lt_top.mpr ⟨a,b⟩

lemma price_mul (hx : x.Admissible) (hy : y.Admissible)
    (hx' : x'.Admissible) (hy' : y'.Admissible) (h : A.Same B) (k : A'.Same B')
    (f : Mor A.obj B.obj) (f' : Mor A'.obj B'.obj) (hJ : 0 < J) :
    expAt J ((x.mul x').val (f ⊗ₐ f') (y.mul y') J) =
      expAt J (x.val f y J) * expAt J (x'.val f' y' J) := by
  rw [val_mul hv hx.good hy.good hx'.good hy'.good (hx.finite hv hy h f hJ)
      (hx'.finite hv hy' k f' hJ) hJ, expAt.add hJ]

theorem mul (hx : x.Admissible) (hy : y.Admissible) : (x.mul y).Admissible := by
  apply hx.combine hv hy .mul (·*·) (hx.good.mul hv hy.good) (both_origin_mul hv A B)
  · intro z z' w w' hz hz' hw hw' J hJ
    simpa using! hz.price_mul hv hz' hw hw' (.refl _) (.refl _) (aid _) (aid _) hJ
  · rw [Row.dim_mul, ENNReal.ofReal_mul A.dim_pos.le]
  · exact ENNReal.mul_lt_top

end Admissible

theorem Uses.admissible (h : x.Uses) : x.Admissible := by
  induction h with
  | mk h => exact h
  | origin A => exact .origin hv A
  | shift _ t ih => exact ih.shift hv t
  | act _ e ih => exact ih.transfer hv (both_act hv ih.good e)
  | sum _ _ h ih jh => exact ih.sum hv jh h
  | mul _ _ ih jh => exact ih.mul hv jh

end Strip

include hv

lemma Chart.adm (x : F.Chart A) : x.strip.Admissible := x.uses.admissible hv

namespace Lawful

variable {x : F.charts A} {y : F.charts B}

lemma finite (h : A.Same B) (x : F.charts A) (f) (y : F.charts B) (hJ : 0 < J) :
    x.strip.val f y.strip J < ⊤ := (x.adm hv).finite hv (y.adm hv) h f hJ

lemma small (h : A.Same B) (x : F.charts A) (f) (y : F.charts B) (hJ : 0 < J) :
    expAt J (x.strip.val f y.strip J) ≠ ⊤ :=
  ((expAt.lt_top hJ).mpr (hv.finite h x f y hJ)).ne

lemma leftOK : F.price.LeftOK F.moves where
  toStable := hv.stable
  mono h k _ _ _ m g z _ hJ := ENNReal.toReal_mono (hv.small k _ g z hJ)
    (expAt.mono hJ ((Chart.route hv m).pre hv h (z.good hv) hJ g))

lemma rightOK : F.price.RightOK F.moves where
  toStable := hv.stable
  mono _ k _ _ _ m g z _ hJ := ENNReal.toReal_mono (hv.small k z g _ hJ)
    (expAt.mono hJ ((Chart.route hv m).post hv (z.good hv) hJ g))

lemma left (m : F.moves x f y) : F.price.Left x f y := ⟨_, hv.leftOK, m⟩
lemma right (m : F.moves x f y) : F.price.Right x f y := ⟨_, hv.rightOK, m⟩

omit hv in
lemma price_pow (x : F.charts A) (f) (y : F.charts B) (hJ : 0 < J) :
    F.price x f y J ^ J = (x.strip.val f y.strip J).exp.toReal := by
  change (expAt _ _).toReal ^ _ = _
  rw [ENNReal.toReal_rpow, expAt.inv hJ]

omit hv in
lemma price_pow_mul (x : F.charts A) (f) (y : F.charts B) (hJ : 0 < J) (a : ℝ) :
    F.price x f y J ^ (a*J) = (↑a * x.strip.val f y.strip J).exp.toReal := by
  change (expAt _ _).toReal ^ _ = _
  rw [ENNReal.toReal_rpow, expAt.rpow, mul_div_cancel_right₀ _ hJ.ne']

omit hv in
lemma pow_bound {a b c : EReal} (hb : b < ⊤) (hc : c < ⊤) (h : a ≤ b+c) :
    a.exp.toReal ≤ b.exp.toReal * c.exp.toReal := by
  rw [← ENNReal.toReal_mul, ← EReal.exp_add]
  apply ENNReal.toReal_mono _ (EReal.exp_monotone h)
  rw [← EReal.exp_top]
  exact (EReal.exp_strictMono (EReal.add_lt_top hb.ne hc.ne)).ne

omit hv in
lemma shift_result {a b : EReal} {t : ℝ} (hJ : 0 < J) (h : a = b + ↑t) :
    (expAt J a).toReal = Real.exp (t/J) * (expAt J b).toReal := by
  rw [h, expAt.add hJ, expAt.coe, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

open Strip

lemma good : F.price.Good where
  lower := hv.structural _ (fun m => hv.left m)
  upper := hv.structural _ (fun m => hv.right m)
  nonneg _ _ _ _ _ _ := ENNReal.toReal_nonneg
  zero _ x y _ hJ := by
    change (expAt _ _).toReal = _
    rw [val_zero hv (x.good hv) (y.good hv) hJ, expAt.bot hJ, ENNReal.toReal_zero]
  shift_left _ x f y t _ hJ :=
    shift_result hJ (val_shift_left hv (x.good hv) (y.good hv) f hJ t)
  shift_right _ x f y t _ hJ :=
    shift_result hJ (val_shift_right hv (x.good hv) (y.good hv) f hJ t)
  partner {A} x _ hJ := by
    change (expAt _ _).toReal = _
    rw [(x.adm hv).partner hJ, ENNReal.toReal_ofReal A.dim_pos.le]
  sum h k l x x' f g y y' _ hJ :=
    (congrArg ENNReal.toReal (val_sum hv h k (x.good hv) (y.good hv)
      (x'.good hv) (y'.good hv) f g hJ)).trans (ENNReal.toReal_add (hv.small l x f y hJ)
        (hv.small ((h.symm.trans l).trans k) x' g y' hJ))
  face h k l x x' u y y' tri _ hJ := by
    refine le_trans (ENNReal.toReal_add (hv.small l x _ y hJ)
      (hv.small ((h.symm.trans l).trans k) x' _ y' hJ)).symm.le ?_
    exact ENNReal.toReal_mono (hv.small ((h.left.symm.trans l).trans k.left)
      (F.charts.sum h x x') u (F.charts.sum k y y') hJ)
      (val_face hv h k (x.good hv) (y.good hv) (x'.good hv) (y'.good hv) u tri hJ)
  mul h k x x' f g y y' _ hJ :=
    (congrArg ENNReal.toReal ((x.adm hv).price_mul hv (y.adm hv)
      (x'.adm hv) (y'.adm hv) h k f g hJ)).trans ENNReal.toReal_mul
  sew h k x f g y _ _ hJ hK := by
    rw [price_pow _ _ _ (add_pos hJ hK), price_pow _ _ _ hJ, price_pow _ _ _ hK]
    have hf := hv.finite h x f (F.charts.origin _) hJ
    have hg := hv.finite k (F.charts.origin _) g y hK
    exact pow_bound hf hg (val_sew hv h (x.good hv) (y.good hv) hf hg hJ hK)
  convex h x f y _ _ hJ hK _ _ ha hb hs := by
    rw [price_pow _ _ _ (by positivity), price_pow_mul _ _ _ hJ, price_pow_mul _ _ _ hK]
    have hf := hv.finite h x f y hJ
    have hg := hv.finite h x f y hK
    exact pow_bound (mul_small ha hf) (mul_small hb hg)
      (val_convex hv (x.good hv) (y.good hv) hJ hK hf hg ha hb hs)

theorem results : F.Results where
  good := hv.good
  admissible := Chart.adm hv
  finite h x f y _ hJ := hv.finite h x f y hJ
  left m := hv.left m
  right m := hv.right m

end Lawful
end Film
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
