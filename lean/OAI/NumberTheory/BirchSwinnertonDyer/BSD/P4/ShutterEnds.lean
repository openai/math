module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Shutter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.NestTariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Relief
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory BSD.Bound Depth RankCat

variable {I : Type} {u : I → ℝ}

/-- Overshoot estimate. For any moderate warm-up and budget,
sum over a moderately graded set using exponential decay in
`(graded size − warm-up)₊ / budget`. -/
private lemma spend {J : I → Type} (G : Grading u J)
    {Z : I → Type*} [∀ i, NormedAddCommGroup (Z i)]
    {f : ∀ i, J i → Z i} {g : ∀ i, Z i} (hg : ∀ i, HasSum (f i) (g i))
    {H K N : I → ℝ} (mH : Moderate u H) (mK : Moderate u K) (pK : ∀ i, 0 < K i)
    (P : Growth) (b : ∀ i j,
      ‖f i j‖ ≤ Real.exp (P (G.param ⟨i,j⟩) - N i - max ((G.deg i j : ℝ) - H i) 0 / K i)) :
    ∃ Q : Growth, ∀ i, ‖g i‖ ≤ Real.exp (Q |u i| - N i) := by
  obtain ⟨a,ha,-,ta⟩ := G.allocation
  let n (x : Sigma J) := max ((G.deg x.1 x.2 : ℝ) - H x.1) 0 / K x.1
  let v (x : Sigma J) := |u x.1| + ell (n x)
  have mv : Poly v (fun x => u x.1) := by unfold v; growth_bound
  have mv' : Poly v G.param := by
    have mn : Moderate v n := by unfold v; growth_bound
    refine mv.abs.add ((((mn.mul ((mK.comp Sigma.fst).mono mv)).add
      ((mH.comp Sigma.fst).mono mv)).of_le' ?_).ell)
    intro x
    unfold n
    rw [div_mul_cancel₀ _ (pK _).ne', abs_of_nonneg (Nat.cast_nonneg _), ← sub_le_iff_le_add]
    exact le_max_left ..

  obtain ⟨P',hP⟩ := (mv'.growth P).add (ha.mono mv')
  obtain ⟨Q,q⟩ := Relief.absorb P'
  have e x : P (G.param x) + a x ≤ Q |u x.1| + n x := by
    have hn : 0 ≤ n x := div_nonneg (le_max_right ..) (pK _).le
    refine (le_abs_self _).trans ((hP x).trans ?_)
    rw [abs_of_nonneg (by unfold v; positivity)]
    exact (q |u x.1| (abs_nonneg _) _ hn).trans (by linarith)

  refine ⟨Q,fun i => le_of_tendsto (hg i).norm (.of_forall fun s => ?_)⟩
  let c := Real.exp (Q |u i| - N i)
  calc
    _ ≤ ∑ j ∈ s, ‖f i j‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ s, c * Real.exp (-a ⟨i,j⟩) := by
      refine Finset.sum_le_sum fun j _ => (b i j).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [e ⟨i,j⟩]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (ta i s)

/-- Still get the desired decay after paying for the overshoot. -/
private lemma excess {x y k l r : ℝ} (a : x - k ≤ r) (b : l - y ≤ r) (p : 0 < r) :
    max (x - y) 0 / r + max (|k| + |l| - (4 * (|x| + |y| + r))) 0 / r ≤
      max (k - l) 0 / r + 2 := by
  have t₁ : |k| ≤ k + 2 * (|x| + r) :=
    abs_le.mpr (by constructor <;> linarith [neg_le_abs x, abs_nonneg x])
  have t₂ : |l| ≤ -l + 2 * (|y| + r) :=
    abs_le.mpr (by constructor <;> linarith [le_abs_self y, abs_nonneg y])
  rw [← add_div, div_le_iff₀ p, add_mul, div_mul_cancel₀ _ p.ne',
    add_max, max_add, max_add _ _ 0]
  apply max_le <;> apply max_le <;>
    linarith [le_max_left (k-l) 0, le_max_right (k-l) 0, le_abs_self x,
      neg_le_abs y, abs_nonneg x, abs_nonneg y]

open Rays
variable {v : I → ℝ}
section
variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] {T : TameSys C}
  [T.Law] [T.RankComplete] {U V : I → RCat T .L}

/-- Compose an estimate on entries with two structural maps,
converting it to an estimate of the same form, only requiring
a drop bound on each outer map. Use `hg` with both intermediate
indices arbitrary; sum by `spend`. -/
private lemma through (mv : Poly u v)
    (l : ∀ i, U i ⟶ V i) (g : ∀ i, V i ⟶ V i) (r : ∀ i, V i ⟶ U i)
    (mV : Format u (fun i => (V i).toShape))
    {H : I → ℝ} (mH : ExpLin v H)
    (ml : ∀ i, (l i).mat.Drop (H i)) (mr : ∀ i, (r i).mat.Drop (H i))
    {x y : ∀ i, (U i).ι}
    (mx : Moderate u (fun i => (U i).d (x i))) (my : Moderate u (fun i => (U i).d (y i)))
    (d : I → ℝ)
    (hg : ∀ {J : Type} (p : J → I) (w : J → ℝ), Poly w (fun j => u (p j)) →
      ∀ k e : ∀ j, (V (p j)).ι,
      Moderate w (fun j => (V (p j)).d (k j)) → Moderate w (fun j => (V (p j)).d (e j)) →
      ∃ K : ℝ, ∃ P : Growth, ∀ j,
        rk (g (p j) (e j) (k j)) ≤ Real.exp (P |w j| - d (p j) -
          max ((V (p j)).d (k j) - ((V (p j)).d (e j) : ℝ)) 0 / rate (v (p j)) K)) :
    ∃ K : ℝ, ∃ P : Growth, ∀ i,
      rk ((l i ≫ g i ≫ r i) (y i) (x i)) ≤ Real.exp (P |u i| - d i -
        max ((U i).d (x i) - ((U i).d (y i) : ℝ)) 0 / rate (v i) K) := by
  let F : Grading u (fun i => (V i).ι) :=
    ⟨fun i k => ((V i).d k).natAbs, fun i => (V i).toShape.finite, mV⟩
  let G := F.prod F
  have deg i a : (G.deg i a : ℝ) = |((V i).d a.1 : ℝ)| + |((V i).d a.2 : ℝ)| := by
    simp [G,F]
  obtain ⟨K,P,z⟩ := hg _ _ G.poly_base (fun p => p.2.1) (fun p => p.2.2)
    (G.moderate_deg.of_le' fun p => by rw [deg]; exact le_add_of_nonneg_right (abs_nonneg _))
    (G.moderate_deg.of_le' fun p => by rw [deg]; exact le_add_of_nonneg_left (abs_nonneg _))

  obtain ⟨c,-,m⟩ := le_rate mH
  let R i := rate (v i) (max K c)
  have p i : 0 < R i := rate_pos ..
  have mR : Moderate u R := (rate_expLin ..).moderate.mono mv
  let N i := d i + max ((U i).d (x i) - ((U i).d (y i) : ℝ)) 0 / R i
  suffices ∃ Q : Growth, ∀ i, rk ((l i ≫ g i ≫ r i) (y i) (x i)) ≤
      Real.exp (Q |u i| - N i) by
    exact ⟨_,_,fun i => by simpa only [N, ← sub_sub] using this.choose_spec i⟩
  let f i (a : (V i).ι × (V i).ι) :=
    l i a.1 (x i) ≫ g i a.2 a.1 ≫ r i (y i) a.2
  refine spend (N := N) (f := f) (g := fun i => (l i ≫ g i ≫ r i) (y i) (x i)) G
    (fun i => ?_) ((Moderate.const _ 4).mul ((mx.abs.add my.abs).add mR)) mR p
    (P + Growth.const 2) ?_
  · have t := (l i).triple (g i) (r i)
    rw [MatSystem.mat_comp, MatSystem.mat_comp, (t.right ((g i).pair _)).eq]
    exact (t (y i) (x i)).hasSum
  rintro i ⟨k,e⟩
  change rk (l i k (x i) ≫ g i e k ≫ r i (y i) e) ≤ _
  by_cases hl : l i k (x i) = 0
  · rw [hl, Limits.zero_comp, rk_zero]; positivity
  by_cases hr : r i (y i) e = 0
  · rw [hr, Limits.comp_zero, Limits.comp_zero, rk_zero]; positivity
  refine (rk_comp_le_right ..).trans ((rk_comp_le_left ..).trans ((z ⟨i,k,e⟩).trans ?_))
  rw [Real.exp_le_exp,Growth.add_apply,Growth.const_apply,abs_of_nonneg
    (show 0 ≤ G.param ⟨i,k,e⟩ by unfold Grading.param; positivity), deg]
  have le : H i ≤ R i := (m i).trans (rate_mono _ (le_max_right ..))
  have extra := excess ((ml i hl).trans le) ((mr i hr).trans le) (p i)
  have mo := div_le_div_of_nonneg_left (le_max_right
    (((V i).d k : ℝ) - (V i).d e) 0) (rate_pos ..)
    (show rate (v i) K ≤ R i from rate_mono _ (le_max_left ..))
  dsimp only [N]
  linarith only [extra, mo, le_abs_self (2 : ℝ)]

end

namespace Ribbon.Speed

open Wide

variable {C : Context} {X : I → Ribbon} (hx : Speed C u v X)
  {s : I → Times} (hs : ∀ i, IntervalSector (X i).star.face (s i))
  {a b : I → ℝ} (ha : ∀ i, a i ∈ (X i).star.face) (hb : ∀ i, b i ∈ (X i).star.face)
  (ne : ∀ i, a i ≠ b i) {d W c : I → ℝ}
  (hd : ∀ i, 0 ≤ d i) (hw : Moderate u W)
  (e : ∀ i, ∀ t ∈ (X i).times, t ∈ s i →
    |t (a i) - t (b i) - c i| ≤ W i * Real.exp (-d i))
  {S : I → Finset (Place ℚ)} (ms : SmallSet Place.sizeR u S) (arch : ∀ i, .infinite () ∈ S i)
  {θ : ℝ}

local notation "A" i:max => (Valid.atl (Speed.valid hx i))
local notation "M" i:max => (Atlantic.model (A i) (S i) 0 (arch i))
local notation "L" i:max => (Atlantic.locals (A i) (S i))

include hs ha hb ne hd hw e ms in
private lemma locals {x y : ∀ i, (L i).ι}
    (mx : Moderate u (fun i => (L i).d (x i))) (my : Moderate u (fun i => (L i).d (y i)))
    (hθ : θ < 1) :
    ∃ K : ℝ, ∃ P : Growth, ∀ i,
      rk (((hx.valid i).prism.cut (s i)).locals (S i) (y i) (x i)) ≤
        Real.exp (P |u i| - θ * d i -
          max ((L i).d (x i) - ((L i).d (y i) : ℝ)) 0 / rate (v i) K) := by
  obtain ⟨K,P,q⟩ := hx.shutter hs ha hb ne hd hw e (ms.mem (fun i => (x i).1.property))
    (x := fun i => (x i).2) (y := fun i => (y i).2) mx my hθ
  refine ⟨K,P,fun i => ?_⟩
  specialize q i
  rw [Atlantic.Hom.locals, Atlantic.localSum]
  generalize x i = x₀, y i = y₀ at q ⊢
  by_cases h : y₀.1 = x₀.1
  · obtain ⟨_,_⟩ := x₀
    obtain ⟨_,_⟩ := y₀
    cases h
    rw [RCat.sigmaMap_self]
    exact q
  · rw [RCat.sigmaMap_ne _ h,rk_zero]
    positivity

include hs ha hb ne hd hw e ms
private lemma outer {U : I → RCat C.tame .L} (l : ∀ i, U i ⟶ L i) (r : ∀ i, L i ⟶ U i)
    (ml : ∀ i, (l i).mat.Drop (M i).H) (mr : ∀ i, (r i).mat.Drop (M i).H)
    {x y : ∀ i, (U i).ι}
    (mx : Moderate u (fun i => (U i).d (x i))) (my : Moderate u (fun i => (U i).d (y i)))
    (hθ : θ < 1) :
    ∃ K : ℝ, ∃ P : Growth, ∀ i,
      rk ((l i ≫ ((hx.valid i).prism.cut (s i)).locals (S i) ≫ r i) (y i) (x i)) ≤
        Real.exp (P |u i| - θ * d i -
          max ((U i).d (x i) - ((U i).d (y i) : ℝ)) 0 / rate (v i) K) := by
  refine through hx.poly l (fun i => ((hx.valid i).prism.cut (s i)).locals (S i)) r
    ?_ ?_ ml mr mx my (fun i => θ * d i) ?_
  · exact Format.sigma (S := fun i (_ : S i) => Band.intShape)
      (.const ..) (by simpa using ms.card)
  · exact Laurent.expLin_radius (h := Place.sizeR) hx.basic_ceil
      (hx.toGeo.floor hx.leaves_card_v C) S (by simpa using ExpLin.const v 0)
  intro J p w z k k' mk mk'
  exact (hx.test p z).locals (fun _ => hs _) (fun _ => ha _) (fun _ => hb _)
    (fun _ => ne _) (fun _ => hd _) ((hw.comp p).mono z)
    (fun j => e (p j)) ((ms.comp p).mono z) mk mk' hθ

local notation "Γobj" i:max => (Atlantic.Γ (A i) (S i) 0 (arch i))

/-- Exponential rank decay in slab width and reach, on Γ.
The estimate for this composite does not require any condition on
the unpunctured places. For the action on the split diagram, apply
when the puncture set also contains all places requiring puncture. -/
public lemma shutterΓ {x y : ∀ i, (Γobj i).ι}
    (mx : Moderate u (fun i => (Γobj i).d (x i))) (my : Moderate u (fun i => (Γobj i).d (y i)))
    (hθ : θ < 1) :
    ∃ K : ℝ, ∃ P : Growth, ∀ i,
      rk (((hx.valid i).prism.cut (s i)).actΓ (S i) 0 0 (arch i) (y i) (x i)) ≤
        Real.exp (P |u i| - θ * d i -
          max ((Γobj i).d (x i) - ((Γobj i).d (y i) : ℝ)) 0 / rate (v i) K) :=
  hx.outer hs ha hb ne hd hw e ms arch
    (fun i => (A i).incl ..) (fun i => (A i).ret ..)
    (fun i => (M i).incl_drop) (fun i => (M i).ret_drop) mx my hθ

local notation "Yobj" i:max => (Atlantic.Y (A i) (S i) 0 (arch i))

/-- Exponential rank decay in slab width and reach, on Y.
The estimate for this composite does not require any condition on
the unpunctured places. For the action on the split diagram, apply
when the puncture set also contains all places requiring puncture. -/
public lemma shutterY {x y : ∀ i, (Yobj i).ι}
    (mx : Moderate u (fun i => (Yobj i).d (x i))) (my : Moderate u (fun i => (Yobj i).d (y i)))
    (hθ : θ < 1) :
    ∃ K : ℝ, ∃ P : Growth, ∀ i,
      rk (((hx.valid i).prism.cut (s i)).actY (S i) 0 0 (arch i) (y i) (x i)) ≤
        Real.exp (P |u i| - θ * d i -
          max ((Yobj i).d (x i) - ((Yobj i).d (y i) : ℝ)) 0 / rate (v i) K) :=
  hx.outer hs ha hb ne hd hw e ms arch
    (fun i => (A i).sec ..) (fun i => (A i).proj ..)
    (fun i => (M i).sec_drop) (fun i => (M i).proj_drop) mx my hθ

end Ribbon.Speed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
