module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.PutVec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.InsertDye

/-! # Column/row operations against backgrounds -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory CategoryTheory.Preadditive SharedCat P2 P3
open scoped _root_.Matrix
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (STw p I))} {i : I}

variable (x : Wrd I) (bg : Option (Wrd I)) (hx : x.axes ⊆ {i}) (m : S.Moored ps i)

include hx m in
/-- White column. -/
def puff : (x.ι → Brume p) →+ (S.slot (bg.getD 1) ps ⟶ S.slot (x.onRight bg) ps) where
  toFun v := ∑ a, S.brume _ m (v a) ≫ (S.white x bg hx m).ι a
  map_zero' := by
    simp only [Pi.zero_apply, map_zero]
    exact Finset.sum_eq_zero fun _ _ => Limits.zero_comp ..
  map_add' v w := by
    simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => add_comp ..

include hx m in
/-- White row. -/
def waft : (x.ι → Brume p) →+ (S.slot (x.onRight bg) ps ⟶ S.slot (bg.getD 1) ps) where
  toFun v := ∑ a, (S.white x bg hx m).π a ≫ S.brume _ m (v a)
  map_zero' := by
    simp only [Pi.zero_apply, map_zero]
    exact Finset.sum_eq_zero fun _ _ => Limits.comp_zero ..
  map_add' v w := by
    simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => comp_add ..

variable (v : x.ι → Brume p)

lemma puff_apply :
    S.puff x bg hx m v = ∑ a, S.brume _ m (v a) ≫ (S.white x bg hx m).ι a := rfl

lemma waft_apply :
    S.waft x bg hx m v = ∑ a, (S.white x bg hx m).π a ≫ S.brume _ m (v a) := rfl

lemma tints_puff :
    S.Tints i (S.puff x bg hx m v) (x.putVec bg v) := by
  rw [puff_apply, WW.putVec]
  exact .sum _ fun _ _ => .brume_pre .ι m _

lemma tints_waft :
    S.Tints i (S.waft x bg hx m v) (x.takeVec bg v) := by
  rw [waft_apply, WW.takeVec]
  exact .sum _ fun _ _ => .brume_post .π m _

@[reassoc]
lemma res_puff (h : S.Restr ps qs) :
    S.res _ h ≫ S.puff x bg hx (m.res h) v =
      S.puff x bg hx m v ≫ S.res _ h :=
  (S.tints_puff ..).res (S.tints_puff ..) m h

@[reassoc]
lemma res_waft (h : S.Restr ps qs) :
    S.res _ h ≫ S.waft x bg hx (m.res h) v =
      S.waft x bg hx m v ≫ S.res _ h :=
  (S.tints_waft ..).res (S.tints_waft ..) m h

@[reassoc]
lemma puff_π (a) :
    S.puff x bg hx m v ≫ (S.white x bg hx m).π a =
      S.brume _ m (v a) :=
  (((S.tints_puff ..).comp .π).congr (x.take_putVec ..)).unique .brume m

@[reassoc]
lemma ι_waft (a) :
    (S.white x bg hx m).ι a ≫ S.waft x bg hx m v =
      S.brume _ m (v a) :=
  ((Tints.ι.comp (S.tints_waft ..)).congr (x.takeVec_put ..)).unique .brume m

@[reassoc]
lemma puff_waft (w : x.ι → Brume p) :
    S.puff x bg hx m v ≫ S.waft x bg hx m w = S.brume _ m (dotProduct w v) :=
  (((S.tints_puff ..).comp (S.tints_waft ..)).congr
    (x.takeVec_putVec ..)).unique .brume m

lemma puff_congr {v w : x.ι → Brume p}
    (h : ∀ a, S.brume (bg.getD 1) m (v a) = S.brume (bg.getD 1) m (w a)) :
    S.puff x bg hx m v = S.puff x bg hx m w := by
  simp only [puff_apply, h]

lemma waft_congr {v w : x.ι → Brume p}
    (h : ∀ a, S.brume (bg.getD 1) m (v a) = S.brume (bg.getD 1) m (w a)) :
    S.waft x bg hx m v = S.waft x bg hx m w := by
  simp only [waft_apply, h]

namespace Tints

variable {S x bg} {y : Wrd I}

@[reassoc]
lemma puff_comp {f : S.slot (x.onRight bg) ps ⟶ S.slot (y.onRight bg) ps} {M}
    (hf : S.Tints i f (WW.rightMat x y bg M)) (hy : y.axes ⊆ {i}) :
    S.puff x bg hx m v ≫ f = S.puff y bg hy m (M *ᵥ v) :=
  (((S.tints_puff ..).comp hf).congr (x.rightMat_putVec ..)).unique (S.tints_puff ..) m

@[reassoc]
lemma comp_waft {f : S.slot (y.onRight bg) ps ⟶ S.slot (x.onRight bg) ps} {M}
    (hf : S.Tints i f (WW.rightMat y x bg M)) (hy : y.axes ⊆ {i}) :
    f ≫ S.waft x bg hx m v = S.waft y bg hy m (v ᵥ* M) :=
  ((hf.comp (S.tints_waft ..)).congr (x.takeVec_rightMat ..)).unique (S.tints_waft ..) m

end Tints

omit [Finite I] [LinearOrder I] in
lemma putVec_smul (r : Brume p) :
    x.putVec bg (r • v) = r • x.putVec bg v := by
  simp [WW.putVec, Finset.smul_sum, smul_smul]

omit [Finite I] [LinearOrder I] in
lemma takeVec_smul (r : Brume p) :
    x.takeVec bg (r • v) = r • x.takeVec bg v := by
  simp [WW.takeVec, Finset.smul_sum, smul_smul]

@[reassoc]
lemma brume_puff (r : Brume p) :
    S.brume _ m r ≫ S.puff x bg hx m v = S.puff x bg hx m (r • v) :=
  (((S.tints_puff ..).brume_pre m _).congr (putVec_smul ..).symm).unique (S.tints_puff ..) m

@[reassoc]
lemma waft_brume (r : Brume p) :
    S.waft x bg hx m v ≫ S.brume _ m r = S.waft x bg hx m (r • v) :=
  (((S.tints_waft ..).brume_post m _).congr (takeVec_smul ..).symm).unique (S.tints_waft ..) m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
