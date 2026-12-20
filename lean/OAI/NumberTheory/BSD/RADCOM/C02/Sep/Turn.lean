module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Fare
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Tour
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.HeckeWeil.T.System
import OAI.NumberTheory.HeckeWeil.T.Score.Symmetry
import OAI.NumberTheory.HeckeWeil.T.Core.Shift

/-!
# Turning prices

Our ordinary volumes use a hub off the cloud plane, while the rational
comparisons use a hub along the distinguished direction in that plane.
A rigid motion puts the three relevant sites in correspondence.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil G T Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

private def spin (d : Plane) (x : Site) : Site :=
  let s := x.ofLp.1
  let a := x.ofLp.2 0
  let b := x.ofLp.2 1
  WithLp.toLp 2 (b, !₂[-s * d 0 - a * d 1, -s * d 1 + a * d 0])

/-- A transverse location in the original comparison coordinates. -/
public def across (d : Plane) (h : ℝ) : Plane :=
  !₂[-h * d 1, h * d 0]

private def offset (h : ℝ) : Plane := !₂[h, 0]


private lemma norm_offset {h : ℝ} (hh : 0 < h) : ‖offset h‖ = h := by
  apply (sq_eq_sq₀ (norm_nonneg _) hh.le).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp [offset, Fin.sum_univ_two]

private lemma spin_iso {d : Plane} (hd : ‖d‖ = 1) : Isometry (spin d) := by
  have h : d 0 ^ 2 + d 1 ^ 2 = 1 := by
    simpa [hd, Fin.sum_univ_two] using (EuclideanSpace.norm_sq_eq d).symm
  refine Isometry.of_dist_eq fun x y => ?_
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp_rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
  simp [spin, Fin.sum_univ_two]
  linear_combination ((x.fst-y.fst)^2 + (x.snd 0-y.snd 0)^2) * h

variable {τ : Type} {D : Decor τ}

private lemma spin_hub (D : Decor τ) (J : ℝ) :
    spin D.dir (hub J) = cloud 1 (D.spot J) := by
  apply WithLp.ofLp_injective; ext i
  · rfl
  · fin_cases i <;> simp [spin, hub, cloud, Decor.spot]

private lemma spin_zero (d : Plane) :
    spin d (cloud 1 0) = cloud 1 0 := by
  apply WithLp.ofLp_injective; ext i
  · simp [spin, cloud]
  · fin_cases i <;> simp [spin, cloud]

private lemma spin_offset (d : Plane) (h : ℝ) :
    spin d (cloud 1 (offset h)) = cloud 1 (across d h) := by
  apply WithLp.ofLp_injective; ext i
  · simp [spin, cloud, offset]
  · fin_cases i <;> simp [spin, cloud, offset, across]

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

private lemma view_mono (D : Decor τ) (L : Layout τ) (t : τ)
    (mono : ∀ i, L.tag i = t) :
    D.view L = View.atom (D.site t) _ := by
  refine View.ext fun z x y => ?_
  simp only [Decor.view, View.rel_pi, View.rel_atom]
  constructor
  · exact fun h e => funext fun i => h i (by rw [mono]; exact e)
  · exact fun h i e => congrFun (h (e.trans (congrArg _ (mono i)))) i

private lemma view_card (r : QRC D) (J : ℝ) :
    (r.card ℚ J).view =
      (View.atom (D.spot J) r.r).prod (View.atom 0 r.box.C) := by
  refine View.ext ?_
  rintro z ⟨a,c⟩ ⟨b,e⟩
  exact r.card_rel ℚ J z a b c e


variable [Price.ScoreRules]

private lemma quote_card (P : Price Site (Tariff.cold ℚ)) (r : QRC D)
    {h : ℝ} {t : τ} (hs : D.site t = across D.dir h) (mono : ∀ i, r.L.tag i = t) (J : ℝ) :
    D.quote P (r.card ℚ J) =
      (P.pull (spin_iso D.unit)).hubPrice 1 (r.box.plant (offset h)) J := by
  let x := r.box.plant (offset h)
  let V := x.place 1 (hub J)
  have hx : V.Score (x.s ∘ Prod.snd) :=
    (x.hs.map _).comap Prod.snd (fun _ _ _ h => h.2)
  have ha {S X : Type} (z : S) : (View.atom z X).Separates := fun _ _ h => h z rfl
  unfold Price.hubPrice
  rw [← P.sc_pull _ (f := spin D.dir) (fun _ _ => rfl) hx]
  unfold Decor.quote
  rw [view_mono D _ t mono]
  have ht : ((View.atom (D.site t) (D.Let r.L)).prod (r.card ℚ J).view).Score
      ((r.card ℚ J).s ∘ Prod.snd) :=
    (r.card ℚ J).hs.comap Prod.snd (fun _ _ _ h => h.2)
  refine Price.score_congr P (((ha _).prod (r.card ℚ J).sep).map _)
      (((ha _).prod (x.sep.map _)).map _)
      (ht.map _)
      (hx.map _) id (fun i => (i.2.1, i.2.2, i.1)) ?_ ?_ ?_ ?_ ?_
  · rintro z ⟨i,a,c⟩ ⟨j,b,e⟩
    simp only [view_card, x, QBox.plant, View.map_prod, View.map_atom, spin_offset,
      spin_zero, spin_hub, hs, id_eq, View.rel_prod, View.rel_atom]
    erw [View.map_prod, View.map_atom, View.map_atom]
    exact and_rotate
  · exact fun i _ => ⟨i,rfl⟩
  · exact fun i _ => ⟨(i.2.2,i.1,i.2.1),rfl⟩
  · rintro ⟨i,a,c⟩
    exact r.card_s ℚ J a c
  · rintro ⟨i,a,c⟩
    exact (r.card_val ℚ J i a c).trans (Rat.cast_id _)

public lemma turn {cold : Cold D} (P : Price Site (Tariff.cold ℚ))
    (hk : ∀ {L} (x : Card ℚ D L), cold x = (D.quote P x).unbotD 0)
    {t : τ} {h : ℝ} (hh : 0 < h) (hs : D.site t = across D.dir h) :
    ∃ f : Fare, f.h = h ∧ ∀ r : QRC D, (∀ i, r.L.tag i = t) →
      r.rawVol cold = f.w r.box := by
  have hn : offset h ≠ 0 := norm_pos_iff.mp ((norm_offset hh).symm ▸ hh)
  refine ⟨⟨P.pull (spin_iso D.unit),offset h,hn⟩, norm_offset hh, fun r mono => ?_⟩
  unfold Fare.w Price.vol QRC.rawVol
  rw [ite_eq_left (by infer_instance)]
  congr 1
  funext J
  simp only [QRC.raw, hk, quote_card P r hs mono, Tariff.cold_c, add_zero]

end OAI.NumberTheory.BSD.RADCOM.Sep
