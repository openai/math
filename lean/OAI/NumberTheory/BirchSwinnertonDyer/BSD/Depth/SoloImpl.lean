module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Picture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Old
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Comparison

/-! # Single pivot comparison, by level powering -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.P3 Vol Germ Precision

namespace BSD.Depth

section
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {X Y : EntCat C} {f : X ⟶ Y} {s t : Speed}

lemma SpeedSlack.strict (h : SpeedSlack f s t) : Lv.Strict f Lv.half s t := by
  obtain ⟨_,⟨l,_,hl,k⟩,e⟩ := h.bound
  refine ⟨h.source, h.target, l, k, Lv.fits_half.mpr (lt_of_le_of_lt ?_ e)⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) s.pos.le

end

namespace Lv.SoloImpl

variable {S : Probe} [S.Saturated] (i : Index) (D : Disk)
  {X : EntCat (Ban ℂ S)} {p : X ⟶ X} {f : stage X ⟶ stage X}

theorem rootSquare {s : Speed} (hf : Acts p s s f) (hp : SpeedSlack (p - 𝟙 _) s s) :
    BicartesianSq ((O i D).map f) (growthι (O i D) X s) (growthι (O i D) X s)
      ((growth (O i D)).map p) := by
  have k := hp.strict.focus (Hol.self D)
  rw [Functor.map_sub,CategoryTheory.Functor.map_id] at k
  obtain ⟨r⟩ := k.leg_runup (reach_reader i D) (focus_acts hf _) (oldPools i D p)
  erw [← arcSelf]
  exact r.bicartesian

theorem linearSquare (hne : X.seq.toShape.Nonneg)
    {l : Label} (hb : EBound l (p - 𝟙 _).mat) (ha : 0 < l.a)
    {s : ℝ} (hs : 0 < s) (hk : s * l.K < 1)
    (hf : Emits p.mat (fun x => s * X.d x) (fun x => s * X.d x) f.series) :
    ∃ a, BicartesianSq ((growth (O i D)).map p) a a ((O i D).map f) := by
  let t : Speed := ⟨s,hs⟩
  have hp : Strict (p - 𝟙 _) linear t t :=
    ⟨hne,hne, l,hb, fits_self.mpr ⟨ha,fun _ => hk⟩⟩
  have k := hp.focus (Hol.self D)
  rw [Functor.map_sub,CategoryTheory.Functor.map_id] at k
  have hj : Shows p (geo linear t) (geo linear t) f := by
    have e : radius X (geo linear t) = _ :=
      funext fun x => geo_linear t (Int.cast_nonneg (hne x))
    rw [Shows,e]
    exact hf
  obtain ⟨r⟩ := k.send_runup (reach_reader i D) (oldPools i D p) (hj.focus _)
  erw [← arcSelf]
  exact ⟨_,r.bicartesian⟩

end Lv.SoloImpl
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
