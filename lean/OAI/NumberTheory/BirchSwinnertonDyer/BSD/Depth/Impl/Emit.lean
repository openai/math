module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DecayComp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCost
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Summation giving the emitted operator
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.Depth.Impl

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasTower C] [Linear ℝ C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

private lemma emits_of_sum [IsTopCat C] {X Y : DSeq C} {F : Mat X Y}
    {p : X.ι → ℝ} {q : Y.ι → ℝ} {f : X.tower ⟶ Y.tower}
    (h : HasSum (fun a : X.ι × Y.ι => X.rProj p a.1 ≫ F a.2 a.1 ≫ Y.rIn q a.2) f) :
    Emits F p q f := by
  intro y
  have hi : Function.Injective (fun x : X.ι => (x,y)) := fun _ _ e => congrArg Prod.fst e
  have hz (a : X.ι × Y.ι) (ha : a ∉ Set.range (fun x : X.ι => (x,y))) :
      (X.rProj p a.1 ≫ F a.2 a.1 ≫ Y.rIn q a.2) ≫ Y.rProj q y = 0 := by
    have : a.2 ≠ y := fun e => ha ⟨a.1, Prod.ext rfl e.symm⟩
    simp [Y.rIn_proj_ne q this]
  exact ((hi.hasSum_iff hz).mpr (h.post (Y.rProj q y))).congr_fun (fun x => by simp)

variable {R : Type} [AddCommMonoid R] [SemilatticeSup R] {S : WSys.{w} C R}
    [S.Law] [S.Towers] [WSys.LawLinear ℝ S]
    {I : Type w}

section
omit [(X Y : C) → TopologicalSpace (X ⟶ Y)] [SemilatticeSup R] [S.Law]

private lemma proj (X : I → DSeq C) (p : ∀ i, (X i).ι → ℝ)
    (x : ∀ i, (X i).ι) (u : I → ℝ) :
    S.Good u (fun _ => 0) (fun i => p i (x i)) (fun i => (X i).rProj (p i) (x i)) := by
  simpa only [zero_add, DSeq.rProj] using
    (WSys.Towers.proj (S := S) X x u).smul (e := fun i => p i (x i))
      (fun i => Real.exp (p i (x i))) (fun _ => by rw [Real.norm_of_nonneg (Real.exp_pos _).le])

private lemma inj (X : I → DSeq C) (p : ∀ i, (X i).ι → ℝ)
    (x : ∀ i, (X i).ι) (u : I → ℝ) :
    S.Good u (fun _ => 0) (fun i => -p i (x i)) (fun i => (X i).rIn (p i) (x i)) := by
  simpa only [zero_add, DSeq.rIn] using
    (WSys.Towers.inj (S := S) X x u).smul (e := fun i => -p i (x i))
      (fun i => Real.exp (-p i (x i))) (fun _ => by rw [Real.norm_of_nonneg (Real.exp_pos _).le])

end

variable {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    {p : ∀ i, (X i).ι → ℝ} {q : ∀ i, (Y i).ι → ℝ}
    {u c w : I → ℝ} {r : I → R}

lemma emit_rpow [IsTopCat C]
    (source : Format u (fun i => (X i).toShape))
    (target : Format u (fun i => (Y i).toShape))
    (rate : DecayRate u c) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (entries : S.Good (Entry.param u) (fun e : MEntry X Y => r e.i)
      (fun e => w e.i - c e.i * (|(e.dx:ℝ)|^a + |(e.dy:ℝ)|^a) - p e.i e.x + q e.i e.y)
      (fun e => F e.i e.y e.x)) :
    S.Good u r w (fun i => (F i).emit (p i) (q i)) ∧
    ∀ i, Emits (F i) (p i) (q i) ((F i).emit (p i) (q i)) ∧
      HasSum (fun a : (X i).ι × (Y i).ι => (X i).rProj (p i) a.1 ≫ F i a.2 a.1 ≫
        (Y i).rIn (q i) a.2) ((F i).emit (p i) (q i)) := by
  let J (i : I) := (X i).ι × (Y i).ι
  let G : Grading u J := source.depthGrading.prod target.depthGrading
  let terms (i : I) (a : J i) :=
    (X i).rProj (p i) a.1 ≫ F i a.2 a.1 ≫ (Y i).rIn (q i) a.2
  have deg (i : I) (a : J i) :
      (G.deg i a : ℝ) = |((X i).d a.1:ℝ)| + |((Y i).d a.2:ℝ)| := by
    simp [G]
  have hx : Moderate G.param (fun x => (X x.1).d x.2.1) :=
    G.moderate_deg.of_le' fun x => by
      rw [deg]
      exact le_add_of_nonneg_right (abs_nonneg _)
  have hy : Moderate G.param (fun x => (Y x.1).d x.2.2) :=
    G.moderate_deg.of_le' fun x => by
      rw [deg]
      exact le_add_of_nonneg_left (abs_nonneg _)
  have good : S.Good G.param (fun x => r x.1)
      (fun x => w x.1 - c x.1 * (G.deg x.1 x.2 : ℝ)^a) (fun x => terms x.1 x.2) := by
    have hf := (entries.reindex fun x : Sigma J => ⟨x.1, x.2.1, x.2.2⟩).mono
      ((G.poly_base.abs.add hx.ell).add hy.ell)
    have hp := proj (S := S) (fun x => X x.1) (fun x => p x.1) (fun x => x.2.1) G.param
    have hi := inj (S := S) (fun x => Y x.1) (fun x => q x.1) (fun x => x.2.2) G.param
    have H := hp.comp (hf.comp hi)
    simp only [add_zero, zero_add] at H
    refine H.of_le fun x => ?_
    rw [deg]
    have hs := Real.rpow_add_le_add_rpow
      (abs_nonneg ((X x.1).d x.2.1:ℝ)) (abs_nonneg ((Y x.1).d x.2.2:ℝ)) ha.le ha'
    linarith only [mul_le_mul_of_nonneg_left hs (rate.pos x.1).le]
  obtain ⟨hs,hw⟩ := WSys.Good.series_rpow (F := terms) (r := r) (w := w) rate G ha good
  have he (i : I) : Emits (F i) (p i) (q i) (∑' a, terms i a) :=
    emits_of_sum (hs i).hasSum
  refine ⟨hw.congr (fun i => (he i).emit_eq.symm), fun i => ?_⟩
  rw [(he i).emit_eq]
  exact ⟨he i, (hs i).hasSum⟩

lemma theorem_emit [IsTopCat C] (h : DecayWt S u F p q c r w) :
    S.Good u r w (fun i => (F i).emit (p i) (q i)) ∧
    ∀ i, Emits (F i) (p i) (q i) ((F i).emit (p i) (q i)) ∧
      HasSum (fun a : (X i).ι × (Y i).ι => (X i).rProj (p i) a.1 ≫ F i a.2 a.1 ≫
        (Y i).rIn (q i) a.2) ((F i).emit (p i) (q i)) := by
  refine emit_rpow h.source h.target h.rate (show (0:ℝ) < 1/2 by norm_num) (by norm_num) ?_
  simpa only [Real.sqrt_eq_rpow] using h.entries

end BSD.Depth.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
