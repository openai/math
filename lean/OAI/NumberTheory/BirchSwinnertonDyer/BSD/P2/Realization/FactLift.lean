module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Descended
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectQuick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Program.Fact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.DigitBall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerateAPI

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization
open Probe Stone Privacy P3 Vol Box Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

section
variable (R : Realization)
variable {D E : R.Rect} {p : R.rectProgram D E} {c d L : ℝ}

theorem compile (w : p.Price c d L) :
    ∃ f, R.Transcribes f p ∧
      ∀ t : ℝ, 1 ≤ t → ocost (R.readV f).arch (c + d * t) ≤ ENNReal.ofReal (L * exp (-t)) := by
  let g := Lat.ofDisc (R.V D) (R.V E) (Ban.homOf _) w.discrete
    (w.realize_discrete (R.q_le_rect _) (R.q_le_rect _))
  have s : Lat.HasDisc _ _ g.arch w.discrete := w.realize_discrete ..
  have cost t (ht : 1 ≤ t) : ocost g.arch (c+d*t) ≤ ENNReal.ofReal (L * exp (-t)) := by
    rw [Ban.ocost_preimage,R.V_ball,R.V_ball]
    exact w.realize_cost _ _ ht
  have tame : g.IsTame := by
    refine .of_integral ?_ ⟨_,s⟩
    refine ScaledWeight.of_exp_tail (a := fun _ => c) ?_ (.const _ d) (.const _ _ L)
      (fun _ t ht => by simpa using cost t ht)
    exact Poly.const _ _
  obtain ⟨f,e⟩ := R.readV_lift tame ⟨_,s⟩
  refine ⟨f,?_,by simpa [e]⟩
  have s' : Lat.HasDisc _ _ (R.readV f).arch w.discrete := by rwa [e]
  have z : R.readPanel f 0 = w.discreteMod :=
    (R.readV_disc f).symm.trans (Lat.Hom.disc_eq _ s')
  intro m _
  have : Epi ((R.rect D).up.pCast R.q.up (dvd_zero m)) :=
    inferInstanceAs (Epi ((R.label D).map (CoeffMod.cast (dvd_zero m))))
  rw [Scans,← cancel_epi ((R.rect D).up.pCast R.q.up (dvd_zero m)),R.readPanel_cast_assoc,z,
    w.discrete_cast]

end

variable (R : Realization) {ι : Type} {b : Budget ι}
variable {D E : ι → R.Rect}
variable {f : ∀ i, R.rectW.obj (D i) ⟶ R.rectW.obj (E i)}

theorem good_priced (hD : Fast b D) (hE : Fast b E)
    {p : ∀ i, R.rectProgram (D i) (E i)} {c d L : ι → ℝ}
    (hc : Poly b.v (fun i => c i / scale (b.T i))) (hd : Poly b.v d)
    (hL : ScaledModerate b.v b.T L)
    (w : ∀ i, (p i).Price (c i) (d i) (L i))
    (h : ∀ i, R.Transcribes (f i) (p i)) : R.plot.Good b (fun i => (f i).matrix) := by
  rw [R.good_iff_readV _ hD hE]
  refine .of_integral (ScaledWeight.of_exp_tail hc hd hL ?_) (fun _ => R.integral_readV _)
  intro i t ht
  obtain ⟨g,k,l⟩ := R.compile (w i)
  rw [(h i).unique k,zero_add]
  exact l t ht

theorem good_of_boxEstimate_impl (hD : Fast b D) (hE : Fast b E)
    {C L : ι → ℝ} (hC : ScaledModerate b.v b.T C) (hL : ScaledModerate b.v b.T L)
    (k : ℕ)
    (h : ∀ i (t r : ℝ), 2 ≤ t → 0 < r → ∀ m, 1 < m →
      R.digitCost (R.readLabel (f i)) m r (C i * r * t ^ k) ≤ ENNReal.ofReal (L i / t))
    (hd : ∀ i, R.Descended (f i)) :
    R.plot.Good b (fun i => (f i).matrix) := by
  choose p hp using fun i => (hd i).program
  refine R.good_priced hD hE (c := fun i => ell (C i)) hC (.const _ k) hL ?_ hp
  intro i m _ hm t ht r hr
  rw [(hp i m).cost,exp_neg,← div_eq_mul_inv,exp_add,exp_ell,exp_nat_mul,mul_right_comm]
  exact le_trans (R.digitCost_mono _ _ le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (C i)]) hr.le) (by positivity)))
    (h i _ _ (by linarith [add_one_le_exp t]) hr _ hm)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
