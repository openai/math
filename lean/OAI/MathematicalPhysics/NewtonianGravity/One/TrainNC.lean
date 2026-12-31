module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Train
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

/-!
# Analytic NC operations on train ingredients
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Train

open NC
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

variable {ι κ : Type} {d : ℕ} (T : Train ι κ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}
variable [Fintype ι] {m : E → Mass ι}

@[nc]
lemma ncAt_M (hm : NCAt m x) :
    NCAt (fun z => T.M (m z)) x :=
  (hm.apply _).add (hm.apply _)

@[nc]
lemma ncAt_mu (hm : NCAt m x) (hp : (m x).Pos) :
    NCAt (fun z => T.μ (m z)) x :=
  ((hm.apply _).mul (hm.apply _)).div (T.ncAt_M hm) (T.M_pos hp).ne'

@[nc]
lemma ncAt_k (hm : NCAt m x) (hp : (m x).Pos) :
    NCAt (fun z => T.k (m z)) x := by
  unfold k
  nc
  exact (T.μ_pos hp).ne'

@[nc]
lemma ncAt_sep [Fintype κ] (hm : NCAt m x) :
    NCAt (fun z => T.sep (m z)) x := by
  apply NCAt.pi
  refine Y.cases_split (T.ncAt_M hm) fun i => ?_
  simp only [sep_station]
  exact hm.apply _

@[nc]
lemma ncConst_sign (i : Option κ) : NCConst (sign i) := by
  cases i
  · change NCConst (-(-1 : ℝ)); nc
  · change NCConst (-(1 : ℝ)); nc

@[nc]
lemma ncAt_rel (hm : NCAt m x) (hp : (m x).Pos) (i : Option κ) :
    NCAt (fun z => T.rel (m z) i) x := by
  have h : NCAt (fun z => Y.red (T.sep (m z)) i) x := by
    simp only [Y.red, sep_station, sep_traveler]
    nc
    exact (add_pos (hp _) (T.M_pos hp)).ne'
  have hr := Y.red_pos (T.sep_pos hp) i
  exact (NCAt.const (ncConst_sign i)).div (h.sqrt hr.ne') (Real.sqrt_pos_of_pos hr).ne'

@[nc]
lemma ncAt_offset (hm : NCAt m x) (hp : (m x).Pos) :
    NCAt (fun z => T.offset (m z)) x := by
  apply NCAt.pi
  refine T.cases_lab (fun a => ?_) (fun i => ?_)
  · simp only [offset, bodies_bin]
    refine NCAt.div ?_ ((T.ncAt_mu hm hp).sqrt (T.μ_pos hp).ne') (T.sqrt_pos hp).ne'
    refine NCAt.div ?_ (T.ncAt_M hm) (T.M_pos hp).ne'
    by_cases h : a = 0
    · simp only [ite_eq_left h]; exact (hm.apply _).neg
    · simp only [ite_eq_right h]; exact hm.apply _
  · simp only [offset_sta]; exact .zero

variable {q : E → Config ι d}

@[nc 1050]
lemma ncAt_relBin (hm : NCAt m x) (hp : (m x).Pos) (hq : NCAt q x) :
    NCAt (fun z => T.relBin (m z) (q z)) x := by
  simp only [relBin_apply]
  nc
  exact (T.μ_pos hp).ne'

@[nc 1050]
lemma ncAt_binary (hm : NCAt m x) (hp : (m x).Pos) {f : E → Phase ι d} (hf : NCAt f x) :
    NCAt (fun z => T.binary (m z) (f z)) x := by
  simp only [binary_apply]
  nc

@[nc 1050]
lemma ncAt_center (hm : NCAt m x) (hp : (m x).Pos) (hq : NCAt q x) :
    NCAt (fun z => T.center (m z) (q z)) x := by
  simp only [center_apply]
  nc
  exact (T.M_pos hp).ne'

@[nc 1050]
lemma ncAt_sites [Fintype κ] (hm : NCAt m x) (hp : (m x).Pos) (hq : NCAt q x) :
    NCAt (fun z => T.sites (m z) (q z)) x := by
  apply NCAt.pi
  refine Y.cases_split (T.ncAt_center hm hp hq) fun i => ?_
  simp only [sites_station]
  exact hq.apply _

@[nc]
lemma ncAt_lay [Fintype κ] (hm : NCAt m x) (hp : (m x).Pos)
    {b : E → V d} {p : E → Config (Option (Option κ)) d}
    (hb : NCAt b x) (hp' : NCAt p x) :
    NCAt (fun z => T.lay (m z) (b z) (p z)) x := by
  apply NCAt.pi
  intro i
  simp only [lay_apply]
  nc

end OAI.MathematicalPhysics.NewtonianGravity.One.Train

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Bin

open NC
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  {x : E} {b : E → Bin d}

@[nc]
lemma ncAt_n (hb : NCAt b x) (hp : (b x).1 ≠ 0) : NCAt (fun z => (b z).n) x :=
  ((hb.fst.norm hp).inv (norm_ne_zero_iff.mpr hp)).smul hb.fst

@[nc]
lemma ncAt_ray (hb : NCAt b x) (hp : (b x).1 ≠ 0) : NCAt (fun z => (b z).ray) x :=
  (ncAt_n hb hp).pair ((hb.fst.norm hp).smul hb.snd)

@[nc]
lemma ncAt_H {k : E → ℝ} (hk : NCAt k x) (hb : NCAt b x) (hp : (b x).1 ≠ 0) :
    NCAt (fun z => (b z).H (k z)) x := by
  unfold H
  nc
  exact norm_ne_zero_iff.mpr hp

end OAI.MathematicalPhysics.NewtonianGravity.One.Bin
