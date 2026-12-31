module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Page.Post

/-!
# Ratios on the axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

private lemma convex {f : ℝ → ℝ} (pos : ∀ t, 0 ≤ f t) (mono : Monotone f)
    (mid : ∀ s t, f ((s+t)/2) + f ((s+t)/2) ≤ f s + f t)
    (x y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    f (a*x+b*y) ≤ a*f x + b*f y := by
  let e (t : ℝ) := f (t*x+(1-t)*y)-(t*f x + (1-t)*f y)
  let S := e '' Set.Icc 0 1
  have non : S.Nonempty := ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩
  have bound : BddAbove S := by
    refine ⟨f (max x y), ?_⟩
    rintro _ ⟨t,⟨p,h⟩,rfl⟩
    have q := sub_nonneg.mpr h
    refine le_trans (sub_le_self _ (add_nonneg (mul_nonneg p (pos _)) (mul_nonneg q (pos _))))
      (mono ?_)
    linarith only [mul_le_mul_of_nonneg_left (le_max_left x y) p,
      mul_le_mul_of_nonneg_left (le_max_right x y) q]
  have h (t : ℝ) (p : 0 ≤ t) (q : t ≤ 1) : e t ≤ sSup S :=
    le_csSup bound ⟨t,⟨p,q⟩,rfl⟩
  have m : sSup S ≤ sSup S / 2 := by
    apply csSup_le non
    rintro _ ⟨t,⟨p,q⟩,rfl⟩
    dsimp only [e] at *
    rcases le_total (2*t) 1 with l|l
    · have v := mid (2*t*x+(1-2*t)*y) y
      rw [show (_+y)/2 = t*x+(1-t)*y from ?_] at v
      · linarith only [v,h (2*t) (by linarith only [p]) l]
      · ring
    · have v := mid ((2*t-1)*x+(1-(2*t-1))*y) x
      rw [show (_+x)/2 = t*x+(1-t)*y from ?_] at v
      · linarith only [v,h (2*t-1) (by linarith only [l]) (by linarith only [q])]
      · ring
  rw [show b = 1-a by linarith only [s]]
  exact sub_nonpos.mp ((h a ha (by linarith only [s,hb])).trans (by linarith only [m]))

open Section
open scoped NNReal

variable {D : DivSys} {F : Fam D} {x y : F.Generic}
namespace Page

variable [F.Sound] (P : Page x y)


private abbrev prefixSize (z : F.Generic) := P.M.hilb ⊥ z

omit [F.Sound] in
private lemma tip_size (z) (w) :
    P.prefixSize z w = F.ell w (P.M.val ⊓ F.rep z) ⊥ := by
  rw [prefixSize,Fam.Model.hilb,P.M.sect_bot,F.rep_bot]

omit [F.Sound] in
private lemma tip_finite (z w) : P.prefixSize z w < ∞ := by
  rw [tip_size]
  exact (P.M.small.mono inf_le_left).finite _ _

omit [F.Sound] in
private lemma tip_rate (i z a) :
    Tendsto (fun b => (P.prefixSize z (wp i a b)).toReal / b) atTop
      (𝓝 (P.M.ribbon i z a)) := by
  simp only [tip_size]
  exact F.tendsto_band i a (P.M.small.mono inf_le_left) _

private lemma tip_asymptotic (i) {z} (g : F.Good z) :
    Tendsto (fun t => P.M.ribbon i z t - rk z * t) atTop (𝓝 ((P.axis i).bill z)) := by
  apply EReal.tendsto_coe.mp
  rw [show ((P.axis i).bill z : EReal) = P.M.charge i z from g.charge P.M i]
  exact P.M.tendsto_charge i g.1

private lemma call_rate (i) :
    Tendsto (fun t => (P.lot i).call.A t / t) atTop (𝓝 (rk y-rk x)) := by
  let C := (P.lot i).call
  have v := ((C.L_lim.add_const C.total).div_atTop tendsto_id).add_const (rk y-rk x)
  rw [zero_add] at v
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Call.L,RankIcc.rk_eq,RankIcc.val_top,id_eq,C]
  field_simp
  ring

/-- Letting t go to infinity more slowly than b. The opposite
call bounds total loss from horizontal t down to a. -/
private lemma affine (h : P.Dispatch) (f : ∀ w, P.hilb w < ∞)
    (i a) {c} (p : c < (P.axis i).ask x a y) :
    ∀ᶠ b in atTop, c < (P.hilb (wp i a b)).toReal / b := by
  have v := ((P.tip_asymptotic i P.right).sub (P.tip_asymptotic i P.left)).add_const
    (a * (rk y-rk x))
  obtain ⟨t,e,at'⟩ := ((v.eventually (lt_mem_nhds p)).and (eventually_ge_atTop a)).exists
  have e' : c < P.M.ribbon i y t - P.M.ribbon i x t - (t-a)*(rk y-rk x) := by
    change c < _ - _ + _ at e
    linarith only [e]
  have u := ((P.tip_rate i y t).sub (P.tip_rate i x t)).sub
    ((P.call_rate (!i)).const_mul (t-a))
  filter_upwards [u.eventually (lt_mem_nhds e'), eventually_gt_atTop 0] with b cb pos
  refine lt_of_lt_of_le cb ?_
  rw [← sub_div, ← mul_div_assoc, ← sub_div]
  apply div_le_div_of_nonneg_right _ pos.le
  let w := wp i t b
  have g : (P.prefixSize y w).toReal ≤
      (P.prefixSize x w).toReal + (P.hilb w).toReal := by
    rw [← ENNReal.toReal_add (P.tip_finite _ _).ne (f _).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(P.tip_finite _ _).ne,(f _).ne⟩)
      (P.M.hilb_subadd bot_le P.le w)
  unfold w at g
  linarith only [g,h.horizontal f i at' b]

private lemma ratio
    (dispatch : ∀ {x y : F.Generic} (Q : Page x y), Q.Dispatch)
    (f : ∀ w, P.hilb w < ∞) (i a) :
    Tendsto (fun b => (P.hilb (wp i a b)).toReal / b)
      atTop (𝓝 ((P.axis i).call x y a)) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    have k : {z | (P.axis i).good z ∧ x ≤ z ∧ z ≤ y}.Nonempty := ⟨x,P.left,le_rfl,P.le⟩
    obtain ⟨_,⟨z,⟨g,xz,zy⟩,rfl⟩,p⟩ := exists_lt_of_lt_csSup (k.image _) hc
    let Q : Page x z := ⟨P.M,xz,P.left,g⟩
    have u w : Q.hilb w ≤ P.hilb w :=
      (F.ell w).mono_left (Fam.Model.sect_mono le_rfl le_rfl zy)
    have v := Q.affine (dispatch Q) (fun w => (u w).trans_lt (f w)) i a p
    filter_upwards [v,eventually_ge_atTop 0] with b cb b0
    exact cb.trans_le (div_le_div_of_nonneg_right (ENNReal.toReal_mono (f _).ne (u _)) b0)
  · rw [← (P.echo _).call]
    intro c hc
    have u := ((tendsto_const_nhds (x := (P.hilb (wp (!i) 0 a)).toReal)).div_atTop tendsto_id).add_const
      ((P.lot i).call.A a)
    rw [zero_add] at u
    filter_upwards [u.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with b cb pos
    have k := (dispatch P).horizontal f (!i) pos.le a
    rw [sub_zero,Bool.not_not] at k
    refine lt_of_le_of_lt ?_ cb
    rw [id_eq, ← wp_flip, ← sub_le_iff_le_add', ← sub_div]
    exact (div_le_iff₀' pos).mpr k

end Page

lemma axes [F.Sound] (dispatch : ∀ {x y : F.Generic} (Q : Page x y), Q.Dispatch) :
    AxisFormulas F where
  prefix_finite P w := P.tip_finite _ _
  convex P f i c u v a b ha hb s := by
    let H t := (P.hilb (wp i t c)).toReal
    refine convex (f := H) (fun _ => ENNReal.toReal_nonneg)
      (fun _ _ h => ENNReal.toReal_mono (f _).ne (P.mono i h c)) ?_ u v ha hb s
    have k {t w} (h : t ≤ w) :
        H ((t+w)/2) + H ((t+w)/2) ≤ H w + H t := by
      unfold H
      rw [← ENNReal.toReal_add (f _).ne (f _).ne,
        ← ENNReal.toReal_add (f _).ne (f _).ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(f _).ne,(f _).ne⟩)
        (P.midpoint i h c)
    intro t w
    rcases le_total t w with h|h
    · exact (k h).trans_eq (add_comm ..)
    · rw [add_comm t]
      exact k h
  rate P f := P.ratio dispatch f
end OAI.NumberTheory.Langlands.BlochKato.Joint
