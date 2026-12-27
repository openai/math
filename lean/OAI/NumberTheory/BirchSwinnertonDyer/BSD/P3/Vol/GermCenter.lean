module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Bin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dominated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Recentering

For analytic series in a linear cost category we justify recentering
by affine substitution `ζ ↦ z + r ζ`; this includes scalar evaluation
(zero-degree term of the recentered series). We establish joint weight
bounds and preservation of limits on bounded families. Algebraic
relations are checked by continuous extension from monomials.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound Filter Topology

namespace BSD.P3.Vol

open Formal

section Induction

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {X Y : C} {f : Series X Y}

lemma IsEntire.monomial {u : X ⟶ Y} (hu : Tame u) (m : ℕ) :
    IsEntire (Formal.monomial m u) := by
  intro c
  refine ScaledWeight.cases (fun n => n = m) ?_ ?_
  · refine ((hu.weight _).of_le_add (Poly.const _ (c * m)) ?_).congr ?_
    · intro n; simp [n.property]
    · intro n; simp [n.property]
  · exact ScaledWeight.zero.congr (fun n => by simp [monomial_apply, n.property])

/-- Density of the span of monomials, with simultaneous weight control. -/
@[elab_as_elim] lemma IsEntire.monomial_induction (hf : IsEntire f) {P : Series X Y → Prop}
    (hmon : ∀ m u, IsEntire (Formal.monomial m u) → P (Formal.monomial m u))
    (hadd : ∀ g h, IsEntire g → IsEntire h → P g → P h → P (g + h))
    (hlim : ∀ g (G : ℕ → Series X Y), EWeight (fun _ => 0) (fun _ => 0) G →
      Tendsto G atTop (𝓝 g) → (∀ n, P (G n)) → P g) :
    P f := by
  let S (s : Finset ℕ) := ∑ n ∈ s, Formal.monomial n (f n)
  have hs : EWeight (fun _ => 0) (fun _ => 0) S := by
    refine (hf.eWeight _).of_ocost_le fun s n t => ?_
    dsimp [S]
    rw [sum_monomial_apply s f]
    split <;> simp
  refine hlim _ _ (hs.reindex Finset.range) (hasSum_monomial f).tendsto_sum_nat ?_
  intro n
  induction n with
  | zero =>
    simpa [S] using hmon 0 0 (by simpa using (zero (X := X) (Y := Y)))
  | succ n ih =>
    have hm : IsEntire (Formal.monomial n (f n)) := by simpa [S] using hs.isEntire {n}
    simpa only [S, Finset.sum_range_succ] using
      hadd _ _ (hs.isEntire (Finset.range n)) hm ih (hmon _ _ hm)

end Induction

variable {𝕜 : Type*} [RCLike 𝕜]

section Family

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
  [∀ i, Linear 𝕜 (C i)] [∀ i, CostLinear 𝕜 (C i)]
  {X Y : ∀ i, C i} {F : ∀ i, Series (X i) (Y i)}
  {u w : ι → ℝ} {z r : ι → 𝕜} {R : ℝ}

/-- Uniform estimate on the terms for affine substitution. -/
lemma EWeight.bin_smul (hf : EWeight u w F)
    (hz : ∀ i, ‖z i‖ + ‖r i‖ ≤ R) (c d : ℝ) (m n : ι → ℕ) :
    Weight u (fun i => w i - c * n i - d * m i)
      (fun i => bin (z i) (r i) (m i) (n i) • F i (m i)) := by
  let b := R + R * Real.exp c
  refine ((hf.coeff (d+b) m).smul (b := fun i => b * m i - c * n i) ?_).of_le ?_
  · intro i
    rw [Real.exp_sub, le_div_iff₀ (by positivity), mul_comm c, mul_comm b,
      Real.exp_nat_mul, Real.exp_nat_mul]
    refine (norm_bin_mul_le _ _ _ _ (Real.exp_pos c).le).trans
      (pow_le_pow_left₀ (by positivity) ?_ _)
    refine le_trans (b := b) ?_ (by linarith [Real.add_one_le_exp b])
    dsimp [b]
    gcongr
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hz i)
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hz i)
  · intro; apply le_of_eq; ring

private lemma center_apply_aux (hf : EWeight u w F)
    (hz : ∀ i, ‖z i‖ + ‖r i‖ ≤ R) (c : ℝ) (n : ι → ℕ) :
    Weight u (fun i => w i - c * n i)
      (fun i => Formal.center (F i) (z i) (r i) (n i)) ∧
    ∀ i, HasSum (fun m => bin (z i) (r i) m (n i) • F i m)
      (center (F i) (z i) (r i) (n i)) := by
  let G := Grading.nat u
  let D i m := bin (z i) (r i) m (n i) • F i m
  have h : Weight G.param (G.decay (fun i => w i - c * n i)) (fun p => D p.1 p.2) :=
    (((hf.reindex Sigma.fst).bin_smul (fun _ => hz _) c 1 Sigma.snd
      (fun p => n p.1)).mono G.poly_base).of_le
        (by simp [Grading.decay, G])
  exact ⟨Weight.tsum (F := D) G h, fun i => (Weight.summable (F := D) G h i).hasSum⟩

lemma EWeight.center_bounded (hf : EWeight u w F) (hz : ∀ i, ‖z i‖ + ‖r i‖ ≤ R) :
    EWeight u w (fun i => Formal.center (F i) (z i) (r i)) :=
  fun c => (center_apply_aux (hf.reindex Prod.fst) (fun _ => hz _) c Prod.snd).1.mono (by growth_bound)

lemma EWeight.center (hf : EWeight u w F) (z r : 𝕜) :
    EWeight u w (fun i => Formal.center (F i) z r) :=
  hf.center_bounded (fun _ => le_rfl)

lemma EWeight.eval_bounded (hf : EWeight u w F) (hz : ∀ i, ‖z i‖ ≤ R) :
    Weight u w (fun i => eval (F i) (z i)) := by
  simpa using (hf.center_bounded (r := fun _ => 0) (z := z)
    (by simpa using hz)).coeff' (fun _ => 0)

lemma EWeight.eval (hf : EWeight u w F) (z : 𝕜) :
    Weight u w (fun i => eval (F i) z) :=
  hf.eval_bounded (fun _ => le_rfl)

end Family

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  [Linear 𝕜 C] [CostLinear 𝕜 C]
  {X Y Z : C} {f g : Series X Y}

section Tendsto

variable {ι : Type*} {l : Filter ι} {F : ι → Series X Y}
  {z r : ι → 𝕜} {z' r' : 𝕜}

private lemma tendsto_center_aux (hf : EWeight (fun _ => 0) (fun _ => 0) F)
    (h : Tendsto F l (𝓝 f)) (hz : Tendsto z l (𝓝 z')) (hr : Tendsto r l (𝓝 r'))
    {R : ℝ} (hb : ∀ i, ‖z i‖ + ‖r i‖ ≤ R) :
    Tendsto (fun i => Formal.center (F i) (z i) (r i)) l (𝓝 (Formal.center f z' r')) := by
  rw [Formal.tendsto_iff] at h ⊢
  intro n
  simp only [center_apply]
  refine Weight.tendsto_tsum_nat ?_ (fun m => ?_)
  · refine (((hf.reindex Prod.fst).bin_smul (fun _ => hb _) 0 1 Prod.snd
      (fun _ => n)).mono (Poly.const _ 0)).of_le ?_
    simp
  · exact (((tendsto_const_nhds.mul (hz.pow _)).mul (hr.pow _))).smul (h m)

lemma EWeight.tendsto_center {u w : ℝ} (hf : EWeight (fun _ => u) (fun _ => w) F)
    (h : Tendsto F l (𝓝 f)) (hz : Tendsto z l (𝓝 z')) (hr : Tendsto r l (𝓝 r')) :
    Tendsto (fun i => Formal.center (F i) (z i) (r i)) l (𝓝 (Formal.center f z' r')) := by
  let s := {i | ‖z i‖ + ‖r i‖ ≤ ‖z'‖ + ‖r'‖ + 1}
  have hs : Set.range (Subtype.val : s → ι) ∈ l := by
    rw [Subtype.range_val]
    exact (hz.norm.add hr.norm) (ge_mem_nhds (lt_add_one _))
  rw [← map_comap_of_mem hs, tendsto_map'_iff]
  have hf0 : EWeight (fun _ => 0) (fun _ => 0) F :=
    (hf.mono (Poly.const _ _)).of_le_add (Poly.const _ w) (fun _ => (zero_add _).ge)
  exact tendsto_center_aux (hf0.reindex Subtype.val) (h.comp tendsto_comap)
    (hz.comp tendsto_comap) (hr.comp tendsto_comap) (fun i => i.property)

lemma EWeight.tendsto_eval {u w : ℝ} (hf : EWeight (fun _ => u) (fun _ => w) F)
    (h : Tendsto F l (𝓝 f)) (hz : Tendsto z l (𝓝 z')) :
    Tendsto (fun i => Formal.eval (F i) (z i)) l (𝓝 (Formal.eval f z')) := by
  simpa using Formal.tendsto_iff.mp
    (hf.tendsto_center h hz (r' := 0) tendsto_const_nhds) 0

end Tendsto

namespace IsEntire

lemma continuous_center (hf : IsEntire f) :
    Continuous (fun p : 𝕜 × 𝕜 => center f p.1 p.2) :=
  continuous_iff_continuousAt.mpr (fun _ =>
    (hf.eWeight (fun _ => 0)).tendsto_center tendsto_const_nhds continuous_fst.continuousAt
      continuous_snd.continuousAt)

lemma continuous_eval (hf : IsEntire f) :
    Continuous (fun z : 𝕜 => eval f z) :=
  continuous_iff_continuousAt.mpr (fun _ =>
    (hf.eWeight (fun _ => 0)).tendsto_eval tendsto_const_nhds tendsto_id)

lemma hasSum_center (hf : IsEntire f) (z r : 𝕜) (n : ℕ) :
    HasSum (fun m => bin z r m n • f m) (center f z r n) :=
  (center_apply_aux (hf.eWeight (fun _ => 0)) (z := fun _ => z) (r := fun _ => r)
    (fun _ => le_rfl) 0 (fun _ => n)).2 ()

lemma hasSum_eval (hf : IsEntire f) (z : 𝕜) :
    HasSum (fun m => z^m • f m) (eval f z) := by
  simpa using hf.hasSum_center z 0 0

lemma center (hf : IsEntire f) (z r : 𝕜) : IsEntire (center f z r) :=
  ((hf.eWeight (fun _ => 0)).center z r).isEntire ()

lemma center_add (hf : IsEntire f) (hg : IsEntire g) (z r : 𝕜) :
    Formal.center (f+g) z r = Formal.center f z r + Formal.center g z r := by
  ext n
  apply ((hf.add hg).hasSum_center z r n).unique
  simpa [smul_add] using (hf.hasSum_center z r n).add (hg.hasSum_center z r n)

lemma center_smul (hf : IsEntire f) (a z r : 𝕜) :
    Formal.center (a • f) z r = a • Formal.center f z r := by
  ext n
  apply ((hf.smul a).hasSum_center z r n).unique
  simpa [smul_comm a] using (hf.hasSum_center z r n).const_smul a

lemma center_center (hf : IsEntire f) (z r y a : 𝕜) :
    Formal.center (Formal.center f z r) y a = Formal.center f (z + r*y) (r*a) := by
  refine hf.monomial_induction ?_ ?_ ?_
  · exact fun _ _ _ => center_center_monomial ..
  · intro g h hg hh eg eh
    rw [hg.center_add hh, (hg.center z r).center_add (hh.center z r), eg, eh, hg.center_add hh]
  · intro g G hG hg e
    refine tendsto_nhds_unique
      ((hG.center z r).tendsto_center
        (hG.tendsto_center hg tendsto_const_nhds tendsto_const_nhds)
        tendsto_const_nhds tendsto_const_nhds)
      (Tendsto.congr (fun n => (e n).symm)
        (hG.tendsto_center hg tendsto_const_nhds tendsto_const_nhds))

lemma center_comp {g : Series Y Z} (hf : IsEntire f) (hg : IsEntire g) (z r : 𝕜) :
    Formal.center (f ≫ g) z r = Formal.center f z r ≫ Formal.center g z r := by
  refine hf.monomial_induction ?_ ?_ ?_
  · intro i u hu
    refine hg.monomial_induction ?_ ?_ ?_
    · exact fun _ _ _ => center_comp_monomial ..
    · intro v w hv hw ev ew
      rw [Preadditive.comp_add, (hu.comp hv).center_add (hu.comp hw), ev, ew,
        hv.center_add hw, Preadditive.comp_add]
    · intro v V hV hv e
      have h : EWeight (fun _ => 0) (fun _ => 0) (fun n => Formal.monomial i u ≫ V n) := by
        simpa using (hu.eWeight _).comp hV
      exact tendsto_nhds_unique
        (h.tendsto_center (tendsto_comp tendsto_const_nhds hv) tendsto_const_nhds tendsto_const_nhds)
        (Tendsto.congr (fun n => (e n).symm)
          (tendsto_comp tendsto_const_nhds
            (hV.tendsto_center hv tendsto_const_nhds tendsto_const_nhds)))
  · intro u v hu hv eu ev
    rw [Preadditive.add_comp, (hu.comp hg).center_add (hv.comp hg), eu, ev,
      hu.center_add hv, Preadditive.add_comp]
  · intro u U hU hu e
    have h : EWeight (fun _ => 0) (fun _ => 0) (fun n => U n ≫ g) := by
      simpa using hU.comp (hg.eWeight _)
    exact tendsto_nhds_unique
      (h.tendsto_center (tendsto_comp hu tendsto_const_nhds) tendsto_const_nhds tendsto_const_nhds)
      (Tendsto.congr (fun n => (e n).symm)
        (tendsto_comp (hU.tendsto_center hu tendsto_const_nhds tendsto_const_nhds) tendsto_const_nhds))

lemma eval_add (hf : IsEntire f) (hg : IsEntire g) (z : 𝕜) :
    eval (f+g) z = eval f z + eval g z := by
  simpa using congrFun (hf.center_add hg z 0) 0

lemma eval_smul (hf : IsEntire f) (a z : 𝕜) :
    eval (a • f) z = a • eval f z := by
  simpa using congrFun (hf.center_smul a z 0) 0

lemma eval_center (hf : IsEntire f) (z r y : 𝕜) :
    eval (Formal.center f z r) y = eval f (z + r*y) := by
  simpa using congrFun (hf.center_center z r y 0) 0

lemma eval_comp {g : Series Y Z} (hf : IsEntire f) (hg : IsEntire g) (z : 𝕜) :
    eval (f ≫ g) z = eval f z ≫ eval g z := by
  simpa [Formal.comp_apply] using congrFun (hf.center_comp hg z 0) 0

end IsEntire

section Sums

variable {ι : Type*} {F : ι → Series X Y}

lemma IsEntire.center_sum {s : Finset ι} (h : ∀ i ∈ s, IsEntire (F i)) (z r : 𝕜) :
    Formal.center (∑ i ∈ s, F i) z r = ∑ i ∈ s, Formal.center (F i) z r := by
  classical induction s using Finset.induction_on with
  | empty =>
    simpa using center_const (0 : X ⟶ Y) z r
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.1.center_add (sum h.2), ih h.2]

lemma IsEntire.eval_sum {s : Finset ι} (h : ∀ i ∈ s, IsEntire (F i)) (z : 𝕜) :
    eval (∑ i ∈ s, F i) z = ∑ i ∈ s, eval (F i) z := by
  simpa using congrFun (center_sum h z 0) 0

lemma EWeight.center_hasSum {u w : ℝ}
    (h : EWeight (fun _ => u) (fun _ => w) (fun s => ∑ i ∈ s, F i))
    (hf : HasSum F f) (z r : 𝕜) :
    HasSum (fun i => Formal.center (F i) z r) (Formal.center f z r) := by
  have hF i : IsEntire (F i) := by simpa using h.isEntire {i}
  exact (h.tendsto_center hf tendsto_const_nhds tendsto_const_nhds).congr
    (fun _ => IsEntire.center_sum (fun _ _ => hF _) z r)

lemma EWeight.eval_hasSum {u w : ℝ}
    (h : EWeight (fun _ => u) (fun _ => w) (fun s => ∑ i ∈ s, F i))
    (hf : HasSum F f) (z : 𝕜) :
    HasSum (fun i => Formal.eval (F i) z) (Formal.eval f z) := by
  simpa using Formal.hasSum_iff.mp (h.center_hasSum hf z 0) 0

end Sums

namespace IsEntire

lemma center_square {A B : C} {g : Series A B}
    (hf : IsEntire f) (hg : IsEntire g) {x : X ⟶ A} {y : Y ⟶ B}
    (h : ∀ m, f m ≫ y = x ≫ g m) (z r : 𝕜) (n : ℕ) :
    Formal.center f z r n ≫ y = x ≫ Formal.center g z r n := by
  refine ((hf.hasSum_center z r n).post y).unique ?_
  refine ((hg.hasSum_center z r n).pre x).congr_fun ?_
  intro m
  rw [Linear.smul_comp, Linear.comp_smul, h]

lemma eval_square {A B : C} {g : Series A B}
    (hf : IsEntire f) (hg : IsEntire g) {x : X ⟶ A} {y : Y ⟶ B}
    (h : ∀ m, f m ≫ y = x ≫ g m) (z : 𝕜) :
    eval f z ≫ y = x ≫ eval g z := by
  simpa using hf.center_square hg h z 0 0

lemma tame_eval (hf : IsEntire f) (z : 𝕜) : Tame (eval f z) := by
  simpa using (hf.center z 0).tame 0

end IsEntire

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
