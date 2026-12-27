module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BoxBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
# Lattice costs and box construction estimates
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

open Real (exp exp_pos)

variable {I : Type*} {u : I → ℝ} [P.Saturated]

section
variable (X : Lat P)

/-- Both lattice costs at once. -/
def lcost (t : ℝ) : ℝ≥0∞ :=
  X.dcost (exp (-t)) ⊔ X.ccost (exp t)

omit [P.Saturated] in
theorem lcost_anti : Antitone X.lcost := fun _ _ h ↦
  sup_le_sup (X.dcost_mono (Real.exp_le_exp.mpr (neg_le_neg h))) (X.ccost_anti (Real.exp_le_exp.mpr h))

theorem ball_shrink (t s : ℝ) :
    h (X.arch.ball (exp t)) (X.arch.ball (exp s)) ≤
      ENNReal.ofReal X.dim * ENNReal.ofReal (1 + (t-s)) := by
  have g := Ban.ocost_id_shrink X.arch (t-s)
  rw [Ban.ocost_scaled_preimage _ _ (exp_pos t), ← Real.exp_add,
    show -(t-s)+t = s by ring, ← X.finite.ofReal_dim] at g
  exact g

theorem dcost_shrink (t s : ℝ) :
    X.dcost (exp t) ≤ X.dcost (exp s) +
      ENNReal.ofReal X.dim * ENNReal.ofReal (1 + (t-s)) := by
  rw [add_comm]
  exact (h_triangle_inf _ (X.arch.ball (exp s)) _).trans (add_le_add
    ((h_mono_left inf_le_right _).trans (X.ball_shrink t s))
    (h_mono_left (inf_le_inf inf_le_left le_rfl) _))

theorem ccost_shrink (t s : ℝ) :
    X.ccost (exp s) ≤ X.ccost (exp t) +
      ENNReal.ofReal X.dim * ENNReal.ofReal (1 + (t-s)) := by
  refine (h_triangle _ (X.L + X.arch.ball (exp t)) _).trans (add_le_add le_rfl
    ((h_add_add_le ..).trans ?_))
  rw [h_self,zero_add]
  exact X.ball_shrink t s

theorem lcost_shrink (t s : ℝ) :
    X.lcost s ≤ X.lcost t + ENNReal.ofReal X.dim * ENNReal.ofReal (1 + (t-s)) := by
  have d := X.dcost_shrink (-s) (-t)
  rw [neg_sub_neg] at d
  exact sup_le (d.trans (add_le_add le_sup_left le_rfl))
    ((X.ccost_shrink t s).trans (add_le_add le_sup_right le_rfl))

theorem IsControlled.lcost_ne_top {X : Lat P} (hx : X.IsControlled) (s : ℝ) :
    X.lcost s ≠ ∞ := by
  obtain ⟨Q,h⟩ := hx
  have h' : X.lcost (Q 1) ≤ err 1 := sup_le_iff.mpr (h 1 le_rfl () (by norm_num))
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h',
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) (X.lcost_shrink _ _)

end

section

variable {X : I → Lat P} {v : I → ℝ}

omit [P.Saturated] in
theorem controlled_iff_lcost :
    Controlled u X ↔ ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t → ∀ i, |u i| ≤ t →
      (X i).lcost (Q t) ≤ err t := by
  simp only [Controlled,lcost,sup_le_iff]

theorem Controlled.stretched_lcost (hx : Controlled (fun i ↦ |u i| + |v i|) X)
    (low : Stretched u v (fun i ↦ ENNReal.ofReal (X i).dim))
    {a : I → ℝ} (ha : Poly (fun i ↦ |u i| + |v i|) a) :
    Stretched u v (fun i ↦ (X i).lcost (a i)) := by
  let w := fun i ↦ |u i| + |v i|
  have pv : Poly w v := (Poly.refl w).of_le' fun i ↦ le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨p,hp,_,hp'⟩ := hx.test id (Poly.refl _) v pv
  exact ((Stretched.exp u v).add
    (low.mul_poly ((Poly.const w 1).add (hp.sub ha)))).of_le
    fun i ↦ ((X i).lcost_shrink (p i) (a i)).trans
      (add_le_add (sup_le_iff.mpr (hp' i)) le_rfl)

theorem Controlled.unpad_stretched (hx : Controlled (fun i ↦ |u i| + |v i|) X)
    (low : Stretched u (fun i ↦ |v i|) (fun i ↦ ENNReal.ofReal (X i).dim)) :
    Controlled u X := by
  obtain ⟨Q,hQ⟩ := controlled_iff_lcost.mp hx
  obtain ⟨R,hR⟩ := Controlled.stretched_lcost (by simpa using hx) low (Poly.const _ 0)
  refine controlled_iff_lcost.mpr ⟨Q.comp (Growth.id + R), fun t ht i hi ↦ ?_⟩
  rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right (zero_le_one.trans ht)]
  rcases le_total (R t) (|v i|) with hr|hr
  · exact ((X i).lcost_anti (Q.nonneg _)).trans (hR i t ht hi hr)
  have tt : t ≤ t + R t := le_add_of_nonneg_right (R.nonneg _)
  refine (hQ _ (ht.trans tt) _ ?_).trans (err_anti tt)
  rw [abs_of_nonneg (by positivity : 0 ≤ |u i| + |v i|)]
  exact add_le_add hi hr

end

namespace GoodBox

variable {J : I → Type} {G : Grading u J} {X : ∀ i, J i → Lat P}

theorem controlled_base (hx : GoodBox G X) :
    Controlled (fun p : Sigma J ↦ u p.1) (fun p ↦ X p.1 p.2) := by
  refine Controlled.unpad_stretched (v := fun p ↦ G.deg p.1 p.2) ?_ ?_
  · simpa using hx.controlled
  · simpa using hx.decay

theorem decay_lcost (hx : GoodBox G X)
    {a : Sigma J → ℝ} (ha : Poly G.cost a) :
    G.Decays (fun p ↦ (X p.1 p.2).lcost (a p)) :=
  Controlled.stretched_lcost (by simpa using hx.controlled) hx.decay (by simpa using ha)

theorem sum_lcost (hx : GoodBox G X) :
    ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t → ∀ i, |u i| ≤ t →
      (∑' j, (X i j).lcost (Q t)) ≤ err t := by
  obtain ⟨R,hR⟩ := controlled_iff_lcost.mp hx.controlled_base
  exact Grading.decay_sum (G := G) (F := fun p ↦ (X p.1 p.2).lcost)
    (fun _ ↦ lcost_anti _) (hx.decay_lcost (Poly.const _ 0))
    ⟨R,fun t ht p hp ↦ hR t ht p ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hp)⟩

end GoodBox

section

open BoxData

variable {A : Type} {X : A → Lat P}

theorem HasBox.sum_lcost_ne_top (hx : HasBox X) (t : ℝ) :
    ∑' j, (X j).lcost t ≠ ∞ :=
  (hx.choose_spec.decay_lcost (Poly.const _ t)).tsum_ne_top ()
    (fun j ↦ (hx.isControlled j).lcost_ne_top t)

theorem HasBox.sum_dcost_ne_top (hx : HasBox X) (r : ℝ) :
    ∑' j, (X j).dcost r ≠ ∞ := by
  refine ne_top_of_le_ne_top (hx.sum_lcost_ne_top (-r)) (ENNReal.tsum_le_tsum fun j ↦ ?_)
  rw [lcost, neg_neg]
  exact ((X j).dcost_mono (Real.add_one_le_exp r |>.trans' (by linarith))).trans le_sup_left

theorem HasBox.sum_ccost_ne_top (hx : HasBox X) {r : ℝ} (hr : 0 < r) :
    ∑' j, (X j).ccost r ≠ ∞ := by
  refine ne_top_of_le_ne_top (hx.sum_lcost_ne_top (Real.log r))
    (ENNReal.tsum_le_tsum fun j ↦ ?_)
  rw [lcost, Real.exp_log hr]
  exact le_sup_right

theorem HasBox.image (hx : HasBox X) :
    Part.image ⊤ (BoxData.incl X) = H X := by
  have := hx.countable
  exact image_eq_H X hx.sum_dcost_ne_top

end

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
