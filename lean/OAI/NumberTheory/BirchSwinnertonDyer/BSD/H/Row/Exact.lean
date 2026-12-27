module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Capital

/-!
# Exact earnings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open MeasureTheory

section
open Flat
open Mat hiding pull pull_one
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

variable {g l : Lot J} {e : Axis}
open Band Plane

variable {x y x' y' : Band m A} {z w : Band m B}
variable {p q : Plane m A} {u : Plane m B}

open _root_.Filter Filter Topology MeasureTheory
variable {a : Mat B A K} {d : ℝ} {v : Plane m B}

def cap (d t : ℝ) : ℝ :=
  (∫ s in Set.Iic (0 : ℝ), Real.exp ((d⁻¹ - t⁻¹)*s) * (d/t^2)) +
  (∫ s in Set.Ioi (0 : ℝ), Real.exp (((2*t)⁻¹ - t⁻¹)*s) * ((2*t)/t^2))

theorem Opp.cap_le (h : Opp e g u v) {p : Plane m B} (hp : Frayed e g p)
    (hd : 0 < d) {t : ℝ} (ht : d < t)
    (hq : Q e g d p v ≤ g.size m B) :
    earnings e g t (sheet p) 1 (sheet u) ≤ cap d t * g.size m B := by
  let n : ℝ := g.size m B
  let G := curve e g (sheet p) 1 (sheet u)
  have hn : 0 ≤ n := hp.fits.nonneg
  have ht0 : 0 < t := hd.trans ht
  have hu := h.aligned.frayed.ready
  have low (s) : G s ≤ d * Real.exp (s/d) * n := by
    have := curve.sharp hp h (m.limited_one B) hd s
    rw [act_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left hq (by positivity))


  have hi (s) (hs : 0 < s) : G s ≤ (2*t) * Real.exp (s/(2*t)) * n := by
    have k : G s - G 0 ≤ s * n := by
      simpa using curve.diff hp.ready hu (m.limited_one B) hs.le
    have h0 : G 0 ≤ 2*t*n :=
      (low 0).trans (mul_le_mul_of_nonneg_right (by simp; linarith) hn)
    have he := Real.add_one_le_exp (s/(2*t))
    field_simp at he
    linarith only [mul_le_mul_of_nonneg_right he hn,k,h0]
  have i := curve.integrable hp.ready hu (m.limited_one B) ht0
  unfold earnings cap
  rw [← integral_add_compl (s:=Set.Iic (0:ℝ)) measurableSet_Iic i,
    Set.compl_Iic,add_mul,← integral_mul_const,← integral_mul_const]
  apply add_le_add
  · refine setIntegral_mono_on i.integrableOn
      ((((integrableOn_exp_mul_Iic (sub_pos.mpr ((inv_lt_inv₀ ht0 hd).mpr ht)) _).integrable
        ).mul_const _).mul_const _) measurableSet_Iic (fun s _ => ?_)
    exact (curve.weighted_le _ _ (low s)).trans_eq (by unfold n; ring)
  · have hneg : (2*t)⁻¹ - t⁻¹ < 0 := sub_neg.mpr ((inv_lt_inv₀
      (by positivity) ht0).mpr (by linarith))
    refine setIntegral_mono_on i.integrableOn
      (((integrableOn_exp_mul_Ioi hneg _).integrable.mul_const _).mul_const _)
      measurableSet_Ioi (fun s hs => ?_)
    exact (curve.weighted_le _ _ (hi s hs)).trans_eq (by unfold n; ring)


private theorem bounded_of (E : ℝ → Prop)
    (sq : ∀ r, E r → E (r^2)) (c : ℝ) (bd : ∀ r, E r → r ≤ c) (r) (h : E r) : r ≤ 1 := by
  let S := {r | E r}
  have hb : BddAbove S := ⟨c,fun _ hr => bd _ hr⟩
  have hs : sSup S ≤ (sSup S+1)/2 :=
    csSup_le ⟨_,h⟩ (fun x hx => by linarith [sq_nonneg (x-1),le_csSup hb (sq _ hx)])
  exact (le_csSup hb h).trans (by linarith)


variable {p : Plane m B}

theorem floor_one (h : Opp e g u v) (hp : Frayed e g p) (hd : 0 < d)
    (hq : Q e g d p v ≤ g.size m B) :
    earnings e g d (sheet p) 1 (sheet u) ≤ g.size m B := by
  have cont := earnings.continuous hp.ready h.aligned.frayed.ready (m.limited_one B) hd
  refine le_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi d)))
    (eventually_nhdsWithin_of_forall (fun t (ht : d < t) => ?_))
  rcases (hp.fits.nonneg (m:=m)).eq_or_lt.imp_left Eq.symm with k|k
  · simpa [k] using h.cap_le hp hd ht hq
  let E : ℝ → Prop := fun r =>
    ∃ (A : Shape J), ∃ (p u v : Plane m A) (g : Lot J),
      Opp e g u v ∧ Frayed e g p ∧ 0 < g.size m A ∧ Q e g d p v ≤ g.size m A ∧
      r = earnings e g t (sheet p) 1 (sheet u) / g.size m A
  refine (div_le_one (by positivity)).mp
    (bounded_of E ?_ (cap d t) ?_ _ ⟨_,_,_,_,_,h,hp,k,hq,rfl⟩)

  · rintro _ ⟨A,p,u,v,g,h,hp,k,hq,rfl⟩
    refine ⟨_,_,_,_,_,h.ten h,hp.ten hp,?_,?_,?_⟩
    · rw [Lot.size_mul hp.fits hp.fits]; positivity
    · rw [Q_ten hd hp.full.good h.right hp.full.good h.right,Lot.size_mul hp.fits hp.fits]
      exact mul_self_le_mul_self Q_nonneg hq
    · rw [← bind_sheet,← bind_sheet,earnings.unit_square hp.ready h.aligned.frayed.ready (hd.trans ht),
        Lot.size_mul hp.fits hp.fits,div_pow,sq (g.size m A : ℝ)]
  · rintro _ ⟨A,p,u,v,g,h,hp,k,hq,rfl⟩
    exact (div_le_iff₀ (by positivity)).mpr (h.cap_le hp hd ht hq)


theorem floor_id (h : Opp e g u v) (hp : Frayed e g p) (hd : 0 < d) :
    earnings e g d (sheet p) 1 (sheet u) ≤ Q e g d p v := by
  rcases (hp.fits.nonneg (m:=m)).eq_or_lt.imp_left Eq.symm with k|k
  · have he := Q_null hd hp.full.good h.right k
    simpa [he,k] using floor_one h hp hd (by rw [he,k])
  refine le_of_forall_gt_imp_ge_of_dense (fun r hr => ?_)
  have hr0 : 0 < r := Q_nonneg.trans_lt hr
  let s := Real.log (g.size m B / r) * d
  have he : Real.exp (s/d) = g.size m B / r := by
    rw [mul_div_cancel_right₀ _ hd.ne', Real.exp_log (by positivity)]
  have hq : Q e g d (shift s p) v ≤ g.size m B := by
    rw [Q_shift hd,he, div_mul_eq_mul_div]
    exact (div_le_iff₀ hr0).mpr (mul_le_mul_of_nonneg_left hr.le (by positivity))
  have := floor_one h (hp.shift s) hd hq
  rw [← raise_sheet,earnings.raised hp.ready,he] at this
  exact le_of_mul_le_mul_left (this.trans_eq (div_mul_cancel₀ _ hr0.ne').symm) (by positivity)

theorem aligned_exact {p : Plane m A} (h : Opp e g u v) (hp : Aligned e g p)
    (ha : m.Limited a) (hd : 0 < d) :
    earnings e g d (sheet p) a (sheet u) = Q e g d (act a p) v := by
  apply le_antisymm _ (h.ceiling hp ha hd)
  by_contra! hg
  obtain ⟨t, ht⟩ := ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hd)).eventually
    (eventually_gt_atTop (Q e g d u v /
      (earnings e g d (sheet p) a (sheet u) - Q e g d (act a p) v)))).exists
  rw [div_lt_iff₀ (by linarith), Function.comp_apply, id_eq] at ht
  have hm := earnings.merge (hp.shift t) h.aligned ha hd
  have hf := (h.aligned.frayed).sup_push (hp.frayed.shift t) ha
  have k := (hm.trans (floor_id h hf hd)).trans
    (Q_sup hd h.left ((hp.good.shift t).act h.fits ha) h.right)
  rw [act_shift,Q_shift hd, ← raise_sheet, earnings.raised hp.frayed.ready] at k
  linarith

/-- Exact Mellin for any bounded matrix on a frayed (i.e. projected
aligned) source and aligned target. -/
theorem Opp.earnings_eq {p : Plane m A} (h : Opp e g u v) (hp : Frayed e g p)
    (ha : m.Limited a) (hd : 0 < d) :
    earnings e g d (sheet p) a (sheet u) = Q e g d (act a p) v := by
  obtain ⟨_,_,k,rfl⟩ := hp.out
  rw [← (m.split_right _ _).pushes, ← earnings.out, act_act]
  exact aligned_exact h k (ha.mm (m.limited_fst ..)) hd

end
open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical

variable {I J K R : Type} [Nonempty I] [Field K] {M : Menu I} [CommRing R] [CharZero R]
  {X Y Z W X' Y' Z' : M.rig R}

variable {d : ℝ}

namespace Venue
variable (v : Venue J K M R)

/-- The completed geometry. -/
abbrev room := v.raw.completion

abbrev Planes (X : M.rig R) := Plane v.hub (v.shape X)
abbrev Fit {X : M.rig R} (p : v.Planes X) := Frayed v.axis (v.lot X) p
abbrev Pair {X : M.rig R} (p u : v.Planes X) := Opp v.axis (v.lot X) p u

def sit (X : M.rig R) (p : v.Planes X) : v.raw.pt X :=
  if h : v.Fit p then v.usher X h.ready else 0

def point (X : M.rig R) (p : v.Planes X) : v.room.pt X :=
  v.raw.cmp (v.sit X p)

variable {p q u : v.Planes X} {r : v.Planes Y}
open Plane hiding act shift

theorem holds_sit (hp : v.Fit p) : Holds (v.sit X p) (sheet p) := by
  rw [sit,_root_.dite_eq_left hp]
  exact v.holds_usher ..

theorem point_le (hp : v.Fit p) (hq : v.Fit q) (h : p ≤ q) : v.point X p ≤ v.point X q :=
  v.raw.cmpEmb.mono X ((v.holds_sit hp).le (v.holds_sit hq) (sheet_mono h))


theorem point_base (X : M.rig R) : v.point X (base _ _) = 0 := by
  rw [point,← v.raw.cmp_zero X]
  apply congrArg _
  exact (v.holds_sit (Aligned.origin (v.fits X)).frayed).eq (v.holds_zero X) rfl

theorem point_ten (hp : v.Fit p) (hr : v.Fit r) :
    v.point (X ⊗ Y) (p.ten r) = v.point X p ⊗ₛ v.point Y r := by
  rw [point,point,point,← Raw.cmp_ten]
  apply congrArg _
  exact (v.holds_sit (X:=X ⊗ Y) (hp.ten hr)).eq ((v.holds_sit hp).ten (v.holds_sit hr))
    (bind_sheet ..).symm

theorem point_shift (hp : v.Fit p) (t) :
    v.point X (Plane.shift t p) = shift t (v.point X p) := by
  rw [point,point,← Raw.cmp_shift]
  apply congrArg _
  exact (v.holds_sit (hp.shift t)).eq ((v.holds_sit hp).shift t) (raise_sheet ..).symm

theorem fit_act (hp : v.Fit p) (f : X ≅ Y) :
    v.Fit (Plane.act (v.mat f.hom) p) := by
  unfold Fit
  rw [← v.lot_eq (gd_iso f)]
  exact hp.basis (v.frame f).basis

theorem point_act (hp : v.Fit p) (f : X ≅ Y) :
    v.point Y (Plane.act (v.mat f.hom) p) = f ◃ v.point X p := by
  rw [point,point,← Raw.cmp_act]
  apply congrArg _
  exact (v.holds_sit (v.fit_act hp f)).eq ((v.holds_sit hp).act f)
    ((v.frame f).basis.sheet_push p)


def joinMat (s : SumFrame X Y Z) := cols (v.mat s.inl) (v.mat s.inr)

theorem fit_blk (hp : v.Fit p) (hr : v.Fit r) (s : SumFrame X Y Z) :
    v.Fit (Plane.act (v.joinMat s) (p.sum r)) := by
  unfold Fit at hp hr
  rw [v.lot_eq s.gd₁] at hp; rw [v.lot_eq s.gd₂] at hr
  exact (hp.sum hr).basis (v.parts s).frame.basis

theorem point_blk (hp : v.Fit p) (hr : v.Fit r) (s : SumFrame X Y Z) :
    v.point Z (Plane.act (v.joinMat s) (p.sum r)) = s⟬v.point X p,v.point Y r⟭ := by
  rw [point,point,point,← Raw.cmp_blk]
  apply congrArg _
  apply (v.holds_sit (v.fit_blk hp hr s)).eq ((v.holds_sit hp).blk s (v.holds_sit hr))
  rw [joinMat,(v.parts s).frame.basis.sheet_push,sheet_sum,pair_cols]

theorem vol_point (hp : v.Fit p) :
    vol (v.point X p) = V v.axis (v.lot X) p / wt X := by
  rw [point,Raw.vol_cmp,(v.holds_sit hp).vol,total,hp.value]

theorem mellin (h : v.Pair q u) (hp : v.Fit p) (hd : 0 < d) :
    Integrable (fun t => Real.exp (t/d)) (disp (v.point X q) (v.point X p)) ∧
    ∫ t, Real.exp (t/d) ∂disp (v.point X q) (v.point X p) =
      Q v.axis (v.lot X) d p u / wt X := by
  simpa [point,h.earnings_eq hp (v.hub.limited_one _) hd] using
    mgf_earnings (v.holds_sit hp) (v.holds_sit h.aligned.frayed) hd

theorem positive (h : v.Pair q u) (hp : v.Fit p) (hd : 0 < d) :
    0 < Q v.axis (v.lot X) d p u / wt X := by
  obtain ⟨i,g⟩ := v.mellin h hp hd
  have := disp_prob (v.room.mass_eq _) (v.point X q) (v.point X p)
  rw [← g,integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le) i]
  simp [Function.support]

private theorem zero_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ d > 0, Integrable (fun t => Real.exp (t/d)) μ ∧
      ∫ t, Real.exp (t/d) ∂μ = 1) : ∫ t, t^2 ∂μ = 0 := by
  obtain ⟨i,g⟩ := h 1 (by norm_num)
  simp only [div_one] at i g
  obtain ⟨j,k⟩ := h (1/2) (by norm_num)
  simp_rw [one_div,div_inv_eq_mul,mul_two,Real.exp_add,← sq] at j k
  have e : ∀ᵐ t ∂μ, Real.exp t ^ 2 - 2 * Real.exp t + 1 = 0 := by
    have m : Integrable (fun t => Real.exp t ^ 2 - 2 * Real.exp t) μ := j.sub (i.const_mul 2)
    have n : Integrable (fun t => Real.exp t ^ 2 - 2 * Real.exp t + 1) μ :=
      m.add (integrable_const _)
    apply (integral_eq_zero_iff_of_nonneg (fun t => by
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg (Real.exp t - 1)]) n).mp
    rw [integral_add m (integrable_const _),
      integral_sub j (i.const_mul 2),integral_const_mul,k,g]
    norm_num
  apply integral_eq_zero_of_ae
  filter_upwards [e] with t ht
  have : t = 0 := Real.exp_injective (by rw [Real.exp_zero]; nlinarith)
  simp [this]


theorem point_eq (h : v.Pair q u) (k : v.Pair p u) :
    v.point X q = v.point X p := by
  have := disp_prob (v.room.mass_eq _) (v.point X q) (v.point X p)
  rw [← dist_eq_zero,← sq_eq_zero_iff,← (H2.near (v.point X q) (v.point X p)).disp_sq]
  apply zero_sq
  intro d hd
  simpa [k.equal hd,v.size_wt,(wt_pos X).ne'] using v.mellin h k.aligned.frayed hd

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
