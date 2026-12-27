module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxRapid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sigma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.ImageControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank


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

variable [P.Saturated] {I : Type*} {u : I → ℝ} {J : I → Type} {G : Grading u J} {U : P.C}

section

variable {X Y : Lat P}

theorem h_zero_le (f : X ⟶ Y) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    h (X.L ⊓ X.arch.ball r) (Part.preimage ⊥ f.arch.hom) ≤
      (f.denom + ocost f.arch (a - Real.log r)) + Y.dcost (exp a) := by
  rw [Ban.ocost_scaled_preimage _ _ hr, Real.exp_sub, Real.exp_log hr, div_mul_cancel₀ _ hr.ne']
  refine (h_triangle _ ((Y.L ⊓ Y.arch.ball (exp a)).preimage f.arch.hom) _).trans
    (add_le_add ?_ (h_preimage_le ..))
  exact (h_inf_le _ (Y.L.preimage f.arch.hom) ((Y.arch.ball (exp a)).preimage f.arch.hom)).trans
    (add_le_add (h_mono_left inf_le_left _) (h_mono_left inf_le_right _))

private theorem eventually_loc {B : P.RAb} {A : B.Part} {K : Type} [Countable K]
    (D : K → B.Part) (hs : ∑' k, h A (D k) ≠ ∞) {x : B U} (hx : A x) :
    Loc (fun g ↦ ∀ᶠ k in cofinite, D k (B.res g x)) :=
  (cost_support_loc A D hs hx).mono fun _ ⟨s,h⟩ ↦
    mem_of_superset s.finite_toSet.compl_mem_cofinite (fun _ ↦ h _)

theorem loc_QL {K : Type} [Countable K] (F : K → (X ⟶ Y))
    (hs : ∀ r : ℝ, 0 < r →
      ∑' k, h (X.L ⊓ X.arch.ball r) (Part.preimage ⊥ (F k).arch.hom) ≠ ∞)
    {x : X.arch.obj U} (hx : X.QL x) :
    Loc (fun g ↦ ∀ᶠ k in cofinite, (F k).arch.hom (X.arch.obj.res g x) = 0) := by
  refine ((QL_iff).mp hx).bind ?_
  rintro V g ⟨n, hn, hm⟩
  refine (X.arch.gauge.loc (n • X.arch.obj.res g x)).bind ?_
  rintro W g' ⟨r, hr, hb⟩
  refine (eventually_loc _ (hs r hr) ⟨X.L.res g' hm,hb⟩).mono fun g'' h ↦ ?_
  filter_upwards [h] with k hk
  have := (SharedCat.Frac.isLocal_none_iff Y.arch.obj).mp Y.toQ.local_arch n hn
  apply (mono_iff (n • 𝟙 Y.arch.obj)).mp inferInstance
  simpa using hk

end

variable {X Y : I → Lat P}

namespace GradedSeries

variable {F : ∀ i, J i → (X i ⟶ Y i)}

theorem sum_denom (h : GradedSeries G F) (i : I) :
    ∑' j, (F i j).denom ≠ ∞ :=
  Grading.Decays.tsum_ne_top (G := G) (f := fun p ↦ (F p.1 p.2).denom)
    (DenomTame.stretched (by simpa using h.tame.denom) h.decay) i
    (fun _ ↦ Hom.denom_ne_top _)

theorem sum_ocost (h : GradedSeries G F) {a : Sigma J → ℝ}
    (ha : Poly G.cost a) (i : I) :
    ∑' j, ocost (F i j).arch (a ⟨i,j⟩) ≠ ∞ :=
  Grading.Decays.tsum_ne_top (G := G) (f := fun p ↦ ocost (F p.1 p.2).arch (a p))
    (Tame.stretched_ocost (by simpa using h.tame) h.decay (by simpa using ha)) i
    (fun _ ↦ Ban.ocost_ne_top (X i).finite _ _)

theorem sum_zero (hF : GradedSeries G F) (i : I) (hy : (Y i).IsControlled)
    {r : ℝ} (hr : 0 < r) :
    ∑' j, h ((X i).L ⊓ (X i).arch.ball r) (Part.preimage ⊥ (F i j).arch.hom) ≠ ∞ := by
  obtain ⟨a,ha,-,ha'⟩ := (hy.const G.cost).test id (Poly.refl _) _ G.cost_deg
  have hs : ∑' j, err (G.deg i j) ≠ ∞ :=
    Grading.Decays.tsum_ne_top (G := G)
      (f := fun p ↦ err (G.deg p.1 p.2)) (Stretched.exp ..) i
      (fun _ ↦ ENNReal.ofReal_ne_top)
  have hs' := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨hF.sum_denom i, hF.sum_ocost (ha.neg.sub (Poly.const _ (Real.log r))) i⟩, hs⟩
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add] at hs'
  exact ne_top_of_le_ne_top hs' (ENNReal.tsum_le_tsum fun j ↦
    (h_zero_le (F i j) hr (-a ⟨i,j⟩)).trans (add_le_add le_rfl (ha' _).1))

theorem loc_generic (h : GradedSeries G F) (i : I) (hy : (Y i).IsControlled)
    (x : (X i).generic U) :
    Loc (fun g ↦ ∀ᶠ j in cofinite, (F i j).generic ((X i).generic.res g x) = 0) := by
  have := G.countable i
  refine (loc_QL (F i) (fun _ ↦ h.sum_zero i hy) (toArch_mem x)).mono fun g hg ↦ ?_
  filter_upwards [hg] with j hj
  apply (mono_iff (Y i).toArch).mp inferInstance
  dsimp only
  rw [← RAb.comp_apply,toArch_naturality,RAb.comp_apply,← (X i).toArch.natural]
  simpa using hj

theorem loc_arch (hF : GradedSeries G F) (i : I) (x : (X i).arch.obj U)
    {a : Sigma J → ℝ} (ha : Poly G.cost a) :
    Loc (fun g ↦ ∀ᶠ j in cofinite, (Y i).arch.ball (exp (a ⟨i,j⟩))
      ((F i j).arch.hom ((X i).arch.obj.res g x))) := by
  have := G.countable i
  refine ((X i).arch.gauge.loc x).bind ?_
  rintro V g ⟨r,hr,hb⟩
  let D := fun j ↦ ((Y i).arch.ball (exp (a ⟨i,j⟩))).preimage (F i j).arch.hom
  have hs : ∑' j, h ((X i).arch.ball r) (D j) ≠ ∞ := by
    simpa only [Ban.ocost_scaled_preimage _ _ hr, Real.exp_sub, Real.exp_log hr,
      div_mul_cancel₀ _ hr.ne'] using hF.sum_ocost (ha.sub (Poly.const _ (Real.log r))) i
  simpa only [D,Part.preimage_apply,Pre.res_comp] using eventually_loc D hs hb

end GradedSeries

namespace Rapid

variable {F : ∀ i, ℕ → (X i ⟶ Y i)} {f : ∀ i, X i ⟶ Y i}

theorem series_error (h : Rapid u F) (lim : ∀ i, Converges (F i) (f i)) :
    GradedSeries (Grading.nat u) (fun i n ↦ F i n - f i) := by
  let r := fun p : Σ _ : I, ℕ ↦ (p.1,p.2)
  have ht := (h.of_rank_limit (fun i ↦ (lim i).rank)).1
  exact ⟨(h.tame.reindex r).sub ((ht.reindex Sigma.fst).mono (Grading.nat u).cost_base),
    (h.stretched_rank (fun i ↦ (lim i).arch)).reindex r⟩

theorem loc_generic (h : Rapid u F) (lim : ∀ i, Converges (F i) (f i))
    (i : I) (hy : (Y i).IsControlled) (x : (X i).generic U) :
    Loc (fun g ↦ ∀ᶠ n in atTop, (F i n).generic ((X i).generic.res g x) =
      (f i).generic ((X i).generic.res g x)) := by
  simpa [Nat.cofinite_eq_atTop, sub_eq_zero] using (h.series_error lim).loc_generic i hy x

theorem loc_arch (h : Rapid u F) (lim : ∀ i, Converges (F i) (f i))
    (i : I) (x : (X i).arch.obj U) :
    Loc (fun g ↦ ∀ᶠ n : ℕ in atTop, (Y i).arch.ball (Real.exp (-(n : ℝ)))
      ((F i n).arch.hom ((X i).arch.obj.res g x) -
        (f i).arch.hom ((X i).arch.obj.res g x))) := by
  simpa [Nat.cofinite_eq_atTop] using
    (h.series_error lim).loc_arch i x (Grading.nat u).cost_deg.neg

end Rapid

namespace GradedSeries

/-- Special case of ordinary sequences. -/
theorem nat {F : ∀ i, ℕ → (X i ⟶ Y i)}
    (hf : Tame (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ F p.1 p.2))
    (low : StretchedSeq u (fun p ↦ ENNReal.ofReal (F p.1 p.2).rank)) :
    GradedSeries (Grading.nat u) F :=
  let r := fun p : Σ _ : I, ℕ ↦ (p.1,p.2)
  ⟨hf.reindex r,low.reindex r⟩

theorem cut_nat (i : I) (n : ℕ) : (Grading.nat u).cut i n = Finset.range n := by
  ext; simp

variable {F : ∀ i, J i → (X i ⟶ Y i)}

theorem goodBox_image (h : GradedSeries G F) (hx : Controlled u X) (hy : Controlled u Y)
    (Z : ∀ i j, Image (F i j)) :
    GoodBox G (fun i j ↦ (Z i j).lat) where
  controlled :=
    ((hx.reindex Sigma.fst).mono G.cost_base).image
      ((hy.reindex Sigma.fst).mono G.cost_base) h.tame (fun p ↦ Z p.1 p.2)
  decay := by simp only [Image.dim_lat]; exact h.decay

/-- Factor a sum by a column and a row on the box of images. Use with
`Z` the canonical family `fun i j ↦ (F i j).image`. -/
theorem factor (h : GradedSeries G F) (hx : Controlled u X) (hy : Controlled u Y)
    (Z : ∀ i j, Image (F i j)) :
    let hz := h.goodBox_image hx hy Z
    ∃ (a : ∀ i, X i ⟶ hz.box i) (b : ∀ i, hz.box i ⟶ Y i),
      Tame u a ∧ Tame u b ∧
      (∀ i j, a i ≫ hz.π i j = (Z i j).proj) ∧
      (∀ i j, hz.ι i j ≫ b i = (Z i j).incl) ∧
      ∀ i, Converges (fun n ↦ ∑ j ∈ G.cut i n, F i j) (a i ≫ b i) := by
  intro hz
  obtain ⟨a,ha,ea⟩ := hz.exists_lift_aux (fun i j ↦ (Z i j).proj)
    (h.tame.image_proj (fun p ↦ Z p.1 p.2))
  obtain ⟨b,hb,eb⟩ := hz.exists_desc_aux (fun i j ↦ (Z i j).incl)
    (Tame.image_incl (fun p : Sigma J ↦ Z p.1 p.2))
  exact ⟨a,b,ha,hb,ea,eb,fun i ↦ by
    simpa only [ea,eb,Image.fac] using hz.converges_matrix_mul i (a i) (b i)⟩

end GradedSeries
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
