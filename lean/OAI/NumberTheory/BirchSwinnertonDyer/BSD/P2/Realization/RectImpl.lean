module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerateAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cleft

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


namespace BSD.P2.Realization
open P3 P3.Vol Box Probe Probe.Stone Subobject SharedCat
open scoped ENNReal
variable (R : Realization) {D E F : R.Rect} {i : ℝ}

lemma vol_zero (h : Box.Split i D E F) : R.vol (E ⊓ F) = 0 := by
  rw [vol_volume]
  exact Box.volume_zero _ i h.unary.zero.le

lemma split_apart (h : Box.Split i D E F) : R.rect E ⊓ R.rect F = R.q := by
  rw [← R.rect_inf]
  exact ((R.rect_width _).eq_zero_iff.mp (R.vol_zero h)).antisymm (R.q_le_rect _)

lemma boxCleft (h : Box.Split i D E F) :
    R.Cleft D (R.rect E) (R.rect F) (R.vol E) (R.vol F) :=
  ⟨R.rect_mono h.left,R.rect_mono h.right,R.split_apart h,R.rect_width _,R.rect_width _,
    by rw [vol_volume,vol_volume,vol_volume,h.volume]⟩

lemma labelSum_int (h : Box.Split i D E F) :
    IsSum (inc (R.labelDiagram EW.Z) h.left) (inc (R.labelDiagram EW.Z) h.right) := by
  exact (R.boxCleft h).zSum

lemma labelSum (h : Box.Split i D E F) (M : ModuleCat ℤ) :
    IsSum (inc (R.labelDiagram M) h.left) (inc (R.labelDiagram M) h.right) := by
  let l : R.label E ⟶ R.label D := R.labelFunctor.map (homOfLE h.left)
  let r : R.label F ⟶ R.label D := R.labelFunctor.map (homOfLE h.right)
  obtain ⟨p,q,a,b,c,d,e⟩ : IsSum (l.app EW.Z) (r.app EW.Z) := R.labelSum_int h
  have w : IsSum l r := by
    refine ⟨EW.lift _ _ p, EW.lift _ _ q, ?_,?_,?_,?_,?_⟩ <;>
      apply EW.nt_ext <;> simp [a,b,c,d,e]
  exact (w.duo.map ((evaluation _ _).obj M)).isSum

local instance binaryLbl (M : ModuleCat ℤ) : Binary (R.labelDiagram M) where
  vanishes D i h := (R.isZero_label D M).mpr (.inl (by rw [vol_volume]; exact D.volume_zero i h))
  split h := R.labelSum h M

lemma V_split_disc (h : Box.Split i D E F) :
    ∃ H : IsSum (inc R.VDiagram h.left) (inc R.VDiagram h.right),
      Lat.HasDisc _ _ H.fst.arch (h.proj (R.labelDiagram EW.Z)) := by
  exact (R.boxCleft h).sum_disc

local instance binaryViaDisc : Binary R.VDiagram where
  vanishes _ i hi := (Lat.zero_disc_iff _).mp (Binary.vanishes (V := R.labelDiagram EW.Z) _ i hi)
  split h := (R.V_split_disc h).choose

lemma proj_branch (h : Box.Split i D E F) :
    R.Branch (𝟙 (R.V D)) (h.proj R.VDiagram) (R.rect E) (R.rect F) := by
  have e : R.archOut (R.boxCleft h).gate = R.archOut (h.proj R.VDiagram) := by
    change R.archOut (h.proj R.VDiagram ≫ inc R.VDiagram h.left) = _
    rw [archOut,Lat.comp_arch,Ban.comp_hom,Category.assoc,inc,R.VDiagram_arch]
    exact congrArg (_ ≫ ·) (ofLE_arrow ..)
  have b := (R.boxCleft h).branch
  refine ⟨b.apart, le_rfl, b.right, ?_,?_⟩
  · rw [← e]; exact b.first
  · rw [← e]; exact b.second

open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

lemma log_fee (v t : ℝ) :
    v * log (1 + exp (-(ell v + t))) ≤ exp (-t) :=
  calc
    _ ≤ exp (ell v) * exp (-(ell v + t)) := by
      apply mul_le_mul _ _ (log_nonneg (le_add_of_nonneg_right (exp_pos _).le)) (exp_pos _).le
      · rw [exp_ell]; linarith [le_abs_self v]
      · exact (log_le_sub_one_of_pos (by positivity)).trans (by simp)
    _ = _ := by rw [← exp_add]; congr 1;ring

section
variable {R} {ι : Type*} {D E F : ι → R.Rect} {S T : ι → R.B.Privacy}
variable {u v : ι → ℝ}

lemma weighted_branch {g : ∀ i, R.V (D i) ⟶ R.V (F i)}
    {f : ∀ i, R.V (D i) ⟶ R.V (E i)}
    (b : ∀ i, R.Branch (g i) (f i) (S i) (T i))
    (he : ScaledModerate u v (fun i => R.vol (E i)))
    (hg : ScaledWeight u v (fun _ => 0) (fun i => (g i).arch)) :
    ScaledWeight u v (fun _ => 0) (fun i => (f i).arch) := by
  apply ScaledWeight.of_test
  intro κ d r hd h hh _
  have ph := hh.add (Poly.const d 1)
  obtain ⟨p,hp,-,bd⟩ := hg.test r hd _ ph
  refine ⟨_, hp.add ((hd.trans (he.comp r)).add ph), fun i => ?_⟩
  let s := scale (v (r i))
  let m := R.vol (E (r i))
  change ocost _ (0 + s * (p i + (ell m / s + (h i+1)))) ≤ _
  rw [mul_add,mul_add _ (ell m / s),mul_div_cancel₀ _ (scale_pos _).ne',←add_assoc]
  refine ((b _).cost ..).trans (le_trans (add_le_add (bd i)
    (ENNReal.ofReal_le_ofReal (log_fee ..))) (ScaledWeight.add_allowance (one_le_scale _)))
end

lemma tame_branch {g : R.V D ⟶ R.V F} {f : R.V D ⟶ R.V E} {S T : R.B.Privacy}
    (b : R.Branch g f S T) (hg : g.IsTame) (hf : f.Integral) : f.IsTame :=
  Lat.Hom.IsTame.of_integral
    (weighted_branch (fun _ => b) (ScaledModerate.const ..) hg.arch) hf

theorem prove_rectSplit : R.RectSplit where
  binaryV := inferInstance
  binaryLabel _ := inferInstance
  proj_disc h := (R.V_split_disc h).choose_spec
  proj_cost h t := by
    have z := (R.proj_branch h).cost 0 t
    rw [Lat.id_arch, ocost_id _ le_rfl,zero_add,zero_add,R.vol_volume] at z
    exact z
  proj_tame h := R.tame_branch (R.proj_branch h) .id ⟨_,(R.V_split_disc h).choose_spec⟩

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
