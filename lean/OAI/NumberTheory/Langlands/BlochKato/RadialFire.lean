module

public import OAI.NumberTheory.Langlands.BlochKato.Meter
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Region
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Radial law for finite fires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open _root_.Filter _root_.Topology

section

variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]

def aim (x : Score2 E) := dilate (dist x 0)⁻¹ x

lemma dial_aim (x : Score2 E) : dilate (dist x 0) (aim x) = x := by
  by_cases h : x = 0
  · simp [h]
  have p := dist_pos.mpr h
  rw [aim,dilate_dilate _ p.le (inv_nonneg.mpr p.le),mul_inv_cancel₀ p.ne',one_dilate]

lemma aim_dilate {r : ℝ} (h : 0 < r) (x : Score2 E) : aim (dilate r x) = aim x := by
  unfold aim
  rw [dist_dilate_zero _ h.le,dilate_dilate _ (by positivity) h.le,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ h.ne',mul_one]

def ration (x : Score2 E) (n : ℕ) := dilate (dist x 0) ((aim x).binApprox n)

@[simp] lemma ration_zero (n) : ration (0 : Score2 E) n = 0 := by simp [ration]

lemma ration_dilate {r : ℝ} (h : 0 ≤ r) (x : Score2 E) (n) :
    ration (dilate r x) n = dilate r (ration x n) := by
  rcases h.eq_or_lt with e|p
  · simp [←e]
  unfold ration
  rw [dist_dilate_zero _ h,aim_dilate p,dilate_dilate _ h dist_nonneg]

lemma finite_dilate (r) {x : Score2 E} (hx : x.FiniteStep) : (dilate r x).FiniteStep := by
  rw [Score2.dilate_eq]
  exact hx.scale _

lemma ration_finite (x : Score2 E) (n) : (ration x n).FiniteStep :=
  finite_dilate _ (Score.finiteStep_binStep ..)

lemma ration_tendsto (x : Score2 E) : Tendsto (ration x) atTop (𝓝 x) := by
  have h : Continuous (fun y : Score2 E => dilate (dist x 0) y) := by fun_prop
  have k := (h.tendsto _).comp ((aim x).tendsto_binApprox)
  simp only [dial_aim] at k
  exact k

end

end Descent
namespace Cart
open Section Fam Descent

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}
variable [Scene F] [Gates F] (C : Cart F)

abbrev flame (d : B.D) (x : Score2 C.Ext) : F.Model := C.ext.flame C.exact d x

namespace Meter

variable {C} (A : C.Meter) [BasicAPI] [F.Sound]
variable {d e : B.D} {x y : Score2 C.Ext}
include A

lemma glow (hd : 0 ≤ d) (fx : x.FiniteStep) : Glow C.ext d x (C.flame d x) :=
  C.ext.flame_glow C.exact A.std hd fx.bounded

lemma flame_zero (hd : 0 ≤ d) : C.flame d 0 = F.free :=
  let f : (0 : Score2 C.Ext).FiniteStep := Score.finiteStep_constant _
  (A.glow hd f).unique (Glow.zero hd)

lemma flame_nil (fx : x.FiniteStep) : C.flame 0 x = F.free :=
  (A.glow le_rfl fx).unique (Glow.nil fx)

lemma flame_dilate (hd : 0 ≤ d) {r : ℝ} (hr : 0 ≤ r) (fx : x.FiniteStep) :
    C.flame d (dilate r x) = C.flame (r • d) x := by
  rcases hr.eq_or_lt with e|p
  · rw [←e,zero_dilate,zero_smul,A.flame_zero hd,A.flame_nil fx]
  apply (A.glow hd (finite_dilate r fx)).unique
  intro e
  rw [A.glow (smul_nonneg hr hd) fx e,Score2.dilate_eq]
  apply congrArg
  simp only [Score2.toScore_scale,Score.ge_scale _ p, smul_smul]
  apply le_antisymm
  · exact iSup_le fun t => le_iSup_of_le (t*r) (by rw [mul_div_cancel_right₀ _ p.ne'])
  · exact iSup_le fun t => le_iSup_of_le (t/r) (by rw [div_mul_cancel₀ _ p.ne'])

variable {s : Set (Spot B)}

lemma flame_blank (hd : 0 ≤ d) (fx : x.FiniteStep) (h : ∀ p∈s, p.r d = 0) :
    Agrees s F.free (C.flame d x) :=
  ⟨_,hd,(A.glow hd fx).near hd A.std fx,h⟩

lemma flame_congr (hd : 0 ≤ d) (he : 0 ≤ e) (fx : x.FiniteStep)
    (h : ∀ p∈s, p.r d = p.r e) :
    Agrees s (C.flame d x) (C.flame e x) := by
  have mono {d e : B.D} (hd : 0 ≤ d) (le : d ≤ e) (h : ∀ p∈s, p.r d = p.r e) :
      Agrees s (C.flame d x) (C.flame e x) :=
    ⟨_,sub_nonneg.mpr le, (A.glow hd fx).near_add A.std hd (sub_nonneg.mpr le) fx
      (by rw [add_sub_cancel]; exact A.glow (hd.trans le) fx),
      fun p hp => by rw [map_sub,h p hp,sub_self]⟩
  exact (mono hd (le_sup_left (b:=e)) (fun p hp => by rw [map_sup,h p hp,sup_idem])).trans
    (mono he le_sup_right (fun p hp => by rw [map_sup,h p hp,sup_idem])).symm

lemma flame_agrees (hd : 0 ≤ d) (he : 0 ≤ e) (fx : x.FiniteStep) (fy : y.FiniteStep)
    (h : ∀ p∈s, dilate (p.r d) x = dilate (p.r e) y) :
    Agrees s (C.flame d x) (C.flame e y) := by
  have e1 : (aim x).FiniteStep := finite_dilate _ fx
  have e2 : (aim y).FiniteStep := finite_dilate _ fy

  rw [←dial_aim x, A.flame_dilate hd dist_nonneg e1,
      ←dial_aim y, A.flame_dilate he dist_nonneg e2]
  have mag (p : Spot B) : p.r (dist x 0 • d) = dist (dilate (p.r d) x) 0 := by
    rw [map_smul,smul_eq_mul,mul_comm,dist_dilate_zero _ (p.r.nonneg hd)]
  have same (p : Spot B) (hp : p ∈ s) : p.r (dist x 0 • d) = p.r (dist y 0 • e) := by
    rw [mag,h p hp,dist_dilate_zero _ (p.r.nonneg he),map_smul,smul_eq_mul,mul_comm]
  by_cases z : ∀ p∈s, dilate (p.r d) x = 0
  · have v : ∀ p∈s, p.r (dist x 0 • d) = 0 := fun p hp => by rw [mag,z p hp,dist_self]
    exact (A.flame_blank (smul_nonneg dist_nonneg hd) e1 v).symm.trans
      (A.flame_blank (smul_nonneg dist_nonneg he) e2 fun p hp => by rw [←same p hp,v p hp])
  push Not at z
  obtain ⟨p,hp,z⟩ := z
  have u : 0 < p.r d := (p.r.nonneg hd).lt_of_ne (fun e => z (by rw [←e,zero_dilate]))
  have v : 0 < p.r e := (p.r.nonneg he).lt_of_ne (fun e => z (by rw [h p hp,←e,zero_dilate]))
  have a : aim x = aim y := by rw [←aim_dilate u x,h p hp,aim_dilate v]
  rw [a]
  exact A.flame_congr (smul_nonneg dist_nonneg hd) (smul_nonneg dist_nonneg he) e2 same

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
