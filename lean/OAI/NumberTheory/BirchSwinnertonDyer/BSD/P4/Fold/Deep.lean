module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Parity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCut

/-!
# Deep unipotent case

A folded matrix operator strictly raising nonnegative depth
has strictly triangular output cutoffs. If its fold has a sum
representation and each matrix has a depth-squares sum
representation, these output cutoffs converge in cost.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol Filter Topology
open scoped ENNReal

namespace BSD.P4.Fold
noncomputable section

/-! ## Nilpotent-cutoff criterion -/

section
variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {X Y : C}

structure CutNil (a : X ⟶ X) (p : ℕ → (X ⟶ X)) : Prop where
  contract : ∀ n, ocost (p n) 0 = 0
  start : p 0 = 0
  chain : ∀ n m, p n ≫ p m = p (min n m)
  raises : ∀ n, p n ≫ a ≫ p (n+1) = a ≫ p (n+1)
  tendsto : Tendsto (fun n => a ≫ p n) atTop (𝓝 a)

namespace CutNil

variable {a : X ⟶ X} {p : ℕ → (X ⟶ X)} (h : CutNil a p)

include h

@[reassoc] theorem idem (n : ℕ) : p n ≫ p n = p n := by rw [h.chain,min_self]

theorem triangular (n : ℕ) : (𝟙 _ - p n) ≫ a ≫ p n = 0 := by
  have hh := h.raises n =≫ p n
  simp only [Category.assoc,h.chain,min_eq_right (n.le_succ)] at hh
  rw [Preadditive.sub_comp,Category.id_comp,hh,sub_self]

theorem nilpotent (n : ℕ) : IsNilpotent (show End X from a ≫ p n) := by
  let b : End X := a ≫ p n
  have hn m (hm : m ≤ n) : (b^m) ≫ p m = 0 := by
    induction m with
    | zero => simp [h.start]
    | succ m ih =>
      rw [pow_succ']
      change ((b^m) ≫ a ≫ p n) ≫ p (m+1) = _
      rw [Category.assoc,Category.assoc,h.chain,min_eq_right hm,← h.raises m,
        ← Category.assoc,ih (by omega),Limits.zero_comp]
  have hh := h.raises n =≫ p n
  simp only [Category.assoc,h.chain,min_eq_right (n.le_succ)] at hh
  refine ⟨n+1, ?_⟩
  rw [pow_succ']
  change (b^n) ≫ a ≫ p n = 0
  rw [← hh,← Category.assoc,hn _ le_rfl,Limits.zero_comp]

end CutNil

theorem edist_post_le {Z : C} {a : Y ⟶ Z} (ha : ocost a 0 = 0)
    (f g : X ⟶ Y) :
    edist (f ≫ a) (g ≫ a) ≤ edist f g := by
  change CostCat.gauge _ ≤ CostCat.gauge _
  rw [← Preadditive.sub_comp]
  refine iInf_mono fun t => max_le_max le_rfl ?_
  simpa only [ha,add_zero] using ocost_comp (f - g) a t 0

theorem tendsto_cut_sum {ι : Type*} {f : ι → (X ⟶ Y)} {a : X ⟶ Y}
    {p : ℕ → (Y ⟶ Y)}
    (hp : ∀ n, ocost (p n) 0 = 0) (hf : HasSum f a)
    (hi : ∀ i, Tendsto (fun n => f i ≫ p n) atTop (𝓝 (f i))) :
    Tendsto (fun n => a ≫ p n) atTop (𝓝 a) := by
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨s,hs⟩ := (EMetric.tendsto_nhds.mp hf _ he).exists
  let b := ∑ i ∈ s, f i
  have hb : Tendsto (fun n => b ≫ p n) atTop (𝓝 b) := by
    simp only [b,Preadditive.sum_comp]
    exact tendsto_finsetSum _ (fun i _ => hi i)
  filter_upwards [EMetric.tendsto_nhds.mp hb _ he] with n hn
  refine (edist_triangle4 ..).trans_lt (lt_of_lt_of_eq
    (ENNReal.add_lt_add (ENNReal.add_lt_add ?_ hn) hs) (ENNReal.add_thirds ε))
  exact (edist_post_le (hp n) a b).trans_lt ((edist_comm ..).trans_lt hs)

end

section
variable {C : Type*} [Category C] [Preadditive C] [HasTower C] [Linear ℝ C]
    (X : DSeq C)

/-- Depth-strict triangularity. -/
def Raises (F : Mat X X) : Prop :=
  ∀ y x, X.d y ≤ X.d x → F y x = 0

theorem eventually_rIn_cut (q : X.ι → ℝ) (y : X.ι) :
    ∀ᶠ n : ℕ in atTop, X.rIn q y ≫ X.tCut n = X.rIn q y := by
  filter_upwards [eventually_gt_atTop (X.d y).natAbs] with n hn
  refine X.tower_ext' q (fun x => ?_)
  rw [Category.assoc,DSeq.tCut_rProj]
  split
  · rfl
  next h =>
    have hy : |(X.d y : ℝ)| < n := by simpa using (Nat.cast_lt (α := ℝ)).mpr hn
    have hne : y ≠ x := by rintro rfl; contradiction
    rw [DSeq.rIn_proj_ne _ _ hne,Limits.comp_zero]

variable [CostCat C] {X} {F : Mat X X} {p q : X.ι → ℝ}

theorem Raises.cut (hr : Raises X F) (hx : X.Nonneg)
    {a : X.tower ⟶ X.tower} (ha : Emits F p q a) (n : ℕ) :
    X.tCut n ≫ a ≫ X.tCut (n+1) = a ≫ X.tCut (n+1) := by
  refine X.tower_ext' q (fun y => ?_)
  rw [Category.assoc,Category.assoc,DSeq.tCut_rProj]
  split
  next hy =>
    refine HasSum.unique ?_ (ha y)
    refine ((ha y).pre (X.tCut n)).congr_fun (fun x => ?_)
    rw [DSeq.tCut_rProj_assoc]
    split
    · rfl
    next h =>
      have : X.d y ≤ X.d x := by
        norm_cast at h hy
        rw [abs_of_nonneg (hx x)] at h
        rw [abs_of_nonneg (hx y)] at hy
        omega
      simp [hr y x this]
  · simp

variable [TowerCost C] [CostLinear ℝ C]

theorem Raises.cutNil (hr : Raises X F) (hx : X.Nonneg)
    (hf : PDecays F p q) :
    CutNil (F.emit p q) (fun n => X.tCut n) where
  contract := by simp
  start := by simp
  chain := by simp
  raises n := by simpa using hr.cut hx hf.emits n
  tendsto := by
    refine tendsto_cut_sum (by simp) hf.emit_sum (fun xy => tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_rIn_cut X q xy.2] with n hn
    simp [hn]

end

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

theorem RollSum.cutNil {Y : ℤ → Ban 𝕜 P}
    {a : ∀ k, Y k ⟶ Y k} (ha : RollSum .id a)
    {p : ∀ k, ℕ → (Y k ⟶ Y k)}
    (hp : ∀ k, CutNil (a k) (p k)) (i : ZMod 2) :
    CutNil (roll .id a i) (fun n => roll .id (fun k => p k n) i) := by
  have hc n k := (hp k).contract n
  have hc' n := ocost_roll_zero (k := .id) i (hc n)
  have h n := canRoll_of_ocost_zero (k := .id) (hc n)
  refine ⟨hc',
    (h 0).transfer_zero (joint_pπ _) (fun k => (hp k).start) i,
    fun n m => ((h n).comp (h m)).transfer (h _) (joint_pπ _)
      (fun k => (hp k).chain n m) i,
    fun n => ((h n).comp (ha.canRoll.comp (h _))).transfer
      (ha.canRoll.comp (h _)) (joint_pπ _) (fun k => (hp k).raises n) i,
    tendsto_cut_sum hc' (ha i) (fun k => ?_)⟩
  refine (((IsTopCat.continuous_pre (pπ Y k i k.2)).tendsto _).comp
    (((IsTopCat.continuous_post (pι Y k i k.2)).tendsto _).comp
      (hp k).tendsto)).congr (fun n => ?_)
  dsimp [fleck]
  rw [Category.assoc,Category.assoc,Category.assoc,(h n).pι_rolls]


end
end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
