module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Edges.Probe
open H SharedCat

variable {A : Arith}

variable {X M : A.C}

def fold (X : A.C) : X ⊞ X ⟶ X := biprod.desc (𝟙 _) (𝟙 _)

def both (S T : Subobject X) : Subobject (X ⊞ X) :=
  S.push biprod.inl ⊔ T.push biprod.inr

variable (S T : Subobject X) (f : X ⟶ M)
open Subobject

lemma both_deg : subdeg (both S T) = subdeg S + subdeg T := by
  let i := S.push (biprod.inl (Y := X))
  let j := T.push (biprod.inr (X := X))
  have h : j ≤ pull biprod.fst ⊥ := by
    rw [← push_le_iff_le_pull,← push_comp,biprod.inr_fst,push_zero]
  have e : i ⊓ j = ⊥ := by
    apply bot_unique
    apply (inf_le_inf_left i h).trans
    rw [← push_inf_pull, ← pull_comp, biprod.inl_fst,pull_id,inf_bot_eq,push_bot]
  simpa only [both,e,subdeg_bot,add_zero,i,j,subdeg_push_mono] using subdeg_modular i j

lemma both_fold : (both S T).push (fold _) = S ⊔ T := by
  simp [both, push_sup, ← push_comp, fold]

variable [Neutral X] [Bundle M]

/-- Loss against saturated image, with both fixed-radix and distant-prime
contributions combined in one depth. -/
private lemma loss {V : Subobject M} {d : Depth A} (h : V ≤ d.down M) :
    size (liftCut V) * d.cost ≤ cutDeg (liftCut V) - subdeg V := by
  have e : V.push (d.π M) = ⊥ :=
    bot_unique (by rw [push_le_iff_le_pull,pull_bot,d.kernel_π]; exact h)
  have r := d.loss_le V
  rwa [e,dirDist,inf_bot_eq,size_bot,sub_zero,d.size_spec (rational_liftCut V)] at r

lemma charge (D : Cut X) {ν : ℝ} (hp : 0 < ν)
    (price : ∀ Z : Cut X, Rational Z → Z ≤ pullCut f ⊥ → cutDeg Z + ν * dirDist Z D ≤ 0)
    (w : ℝ) (d : Depth A) (hS : S.push f ≤ d.down _) (hT : T.push f ≤ d.down _) :
    ν * dirDist (liftCut S ⊔ liftCut T) D ≤
      mass M * (ν + (w - d.cost)⁺) + deviation M w - (subdeg S + subdeg T) := by
  rw [← liftCut_sup, ← both_deg]
  let C := both S T
  let U := fold X ≫ f
  let K := C ⊓ kernelSubobject U
  let V := C.push U
  let L := liftCut V
  let l := size L
  have img : V = (S ⊔ T).push f := by rw [← both_fold, ← push_comp]
  have upper : cutDeg L + -w*l ≤ deviation M w :=
    ((rational_liftCut V).le_H0 _).trans (H0_le_deviation ..)
  have lower : l*d.cost ≤ cutDeg L - (subdeg C - subdeg K) := by
    have low : l*d.cost ≤ cutDeg L - subdeg V :=
      loss (by rw [img,push_sup]; exact sup_le hS hT)
    rwa [← subdeg_push]
  let Z := liftCut (K.push (fold X))
  have profit : subdeg K ≤ cutDeg Z :=
    (subdeg_le_push ..).trans (subdeg_le_cutDeg _)
  let Y := liftCut (S ⊔ T)
  have zk : Z = Y ⊓ pullCut f ⊥ := by
    unfold Z Y K U C
    rw [← pull_bot,pull_comp,push_inf_pull,both_fold,liftCut_inf,liftCut_pull,liftCut_bot]
  have codim : dirDist Y Z = l := by
    unfold l L Y
    rw [img, liftCut_push,pushCut,size_push_eq_dirDist,zk,pullCut,pull_bot]
    rw [dirDist,dirDist, ← inf_assoc, inf_idem]
  have pay := price Z (rational_liftCut _) (by rw [zk]; exact inf_le_right)
  have triangle := mul_le_mul_of_nonneg_left (dirDist_triangle Y Z D) hp.le
  rw [codim] at triangle
  have use : l * (ν + (w-d.cost)) ≤ mass M * (ν + (w-d.cost)⁺) :=
    mul_le_mul_of_nonneg ((size_mono (show L ≤ ⊤ from le_top)).trans (by rw [size_top]; exact le_rfl))
      (add_le_add_right (le_posPart _) _) (size_nonneg L) (add_nonneg hp.le (posPart_nonneg _))
  linarith only [triangle,use,pay,profit,lower,upper]

lemma charge_lim (D : Cut X) {ν : ℝ} (hp : 0 < ν)
    (price : ∀ Z : Cut X, Rational Z → Z ≤ pullCut f ⊥ → cutDeg Z + ν * dirDist Z D ≤ 0)
    (w : ℝ) {d : ℝ → Depth A} {fee r : ℝ} (limit : Tendsto (fun n => (d n).cost) atTop (𝓝 fee))
    {X₁ X₂ : ℝ → Subobject X}
    (rank : ∀ n, dirDist (liftCut (X₁ n) ⊔ liftCut (X₂ n)) D = r)
    (cheap₁ : Tendsto (fun n => subdeg (X₁ n)) atTop (𝓝 0))
    (cheap₂ : Tendsto (fun n => subdeg (X₂ n)) atTop (𝓝 0))
    (falls₁ : ∀ᶠ n in atTop, (X₁ n).push f ≤ (d n).down M)
    (falls₂ : ∀ᶠ n in atTop, (X₂ n).push f ≤ (d n).down M) :
    ν * r ≤ mass M * (ν + (w - fee)⁺) + deviation M w := by
  have lim := (((((limit.const_sub w).max (tendsto_const_nhds (x := 0))).const_add ν).const_mul
    (mass M)).add_const (deviation M w)).sub (cheap₁.add cheap₂)
  rw [add_zero, sub_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [falls₁,falls₂] with n i j
  rw [← rank n]
  exact charge _ _ f D hp price w _ i j

end BSD.P2.Edges.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
