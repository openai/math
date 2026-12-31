module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PlayChord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Run
public import OAI.NumberTheory.Langlands.PlacesAction
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window

/-!
# Geometry of the long arc

Given an excess in leaf duration and arbitrary target root duration,
make an arc of sufficient leaf mass. Spray with apportionment
parameter close enough to one; make the arc long to dilute the
additive length overhead; move it far away to accommodate the duration.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Arc
open _root_.MeasureTheory

lemma sector_smul (A : GField) (x : PinPoint) (g : AbsGal ℚ) :
    (g • x).place A = A.proj g • x.place A :=
  Place.ext fun y => by
    rw [PinPoint.abv_place,PinPoint.abv_smul,Place.abv_smul,PinPoint.abv_place,
      ← A.emb_proj,map_inv]
    rfl

section
variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

lemma piece_mass (w : Win) (A : GField) (σ : A.G) :
    (A.d : ℝ) * ((w.run K).piece A σ).mass = w.mass := by
  have same (τ : A.G) : ((w.run K).piece A τ).mass = ((w.run K).piece A σ).mass := by
    obtain ⟨g,e⟩ := GalCompact.artin_surjective K A (τ*σ⁻¹)
    rw [Seam.mass_def, Seam.mass_def, ← integral_mul_left_eq_self _ (1,g)]
    congr 1
    funext z
    simp [Seam.piece_apply]
    have cond : color K A (1,g) * color K A z = τ ↔ color K A z = σ := by
      rw [show color K A (1,g) = τ * σ⁻¹ from e, ← eq_inv_mul_iff_mul_eq]
      simp
    simp only [cond]
  have r := congrArg Seam.mass ((w.run K).sum_piece A)
  rw [map_sum,w.run_mass K] at r
  rw [← A.card_G,Nat.card_eq_fintype_card,← r,← nsmul_eq_mul,
    ← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_congr rfl (fun τ _ => (same τ).symm)
end

private lemma belt (s : ℝ) {l H : ℝ} (n : 0 ≤ l) (h : 0 ≤ H) :
    ∃ w : Win, l * H ≤ w.mass ∧ (∀ t, w t ≤ H) ∧
      (∀ t, 0 < w t → t ∈ Set.Icc s (s + (l+2))) := by
  let f (t) := H * Window.shade 1 s (s+1+l) t
  have k : s ≤ s + 1 + l := by linarith
  have supp : Function.support f ⊆ Set.Icc s (s + (l+2)) := by
    intro t m
    have b := Window.shade_support zero_lt_one k (right_ne_zero_of_mul (show f t ≠ 0 from m))
    exact ⟨b.1.le,by linarith [b.2]⟩
  let w : Win := ⟨f,fun _ => mul_nonneg h (Window.shade_nonneg zero_le_one k _),
    contDiff_const.mul (Window.shade_bound le_rfl s _ 0).smooth,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc supp⟩
  refine ⟨w,?_,fun _ => mul_le_of_le_one_right h (Window.shade_le_one ..),fun _ m => supp m.ne'⟩
  let I := Set.Icc (s+1) (s+1+l)
  calc
    _ = ∫ _ in I, H := by simp [I,Real.volume_real_Icc_of_le (le_add_of_nonneg_right n)]
    _ = ∫ t in I, w t := by
      refine setIntegral_congr_fun measurableSet_Icc (fun t m => ?_)
      change H = H * _
      rw [Window.shade_one zero_lt_one,mul_one]
      simpa [I]
    _ ≤ _ := setIntegral_le_integral w.integrable (Filter.Eventually.of_forall w.nonneg)

/-- Scalar choices. -/
private lemma scalar {m r d T k : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (ex : m/r < T) (t : ℝ) :
    ∃ η s l H : ℝ, 0 < η ∧ η < 1 ∧ 0 < l ∧ 0 < H ∧ d*m ≤ l*H ∧
      (l+k) / (r*d) * (η⁻¹ * H) ≤ T ∧
      (l+k) * ((1-η)⁻¹ * t) ≤ T * Real.exp s := by
  have tp := (div_pos hm hr).trans ex
  obtain ⟨η,a,b⟩ := exists_between ((div_lt_one (mul_pos tp hr)).mpr ((div_lt_iff₀ hr).mp ex))
  have ep : 0 < η := (by positivity : 0 < m/(T*r)).trans a
  have sp : 0 < η*(T*r) - m := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mp a)
  obtain ⟨l,lp,c⟩ := (exists_gt (max 0 (k*m/(η*(T*r)-m)))).imp fun _ => max_lt_iff.mp
  let s := ((l+k) * ((1-η)⁻¹ * t)) / T
  refine ⟨η,s,l,d*m/l,ep,b,lp,by positivity,(mul_div_cancel₀ _ lp.ne').symm.le,?_,
    (div_le_iff₀' tp).mp ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s))⟩
  have cl := (div_lt_iff₀ sp).mp c
  field_simp
  linarith

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [HaveSpray] {R : Type} [Ring R] {F : Fabric R (Paint K)}

/-- Probe on a color taking root place to leaf place. -/
lemma kayak (f : F.BasicWeft) (r : Pixel.ReceiptAPI K) {i j} (ne : i ≠ j)
    (A : GField) (σ : A.G) (v u : Place A) (act : σ • v = u)
    {m t T : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (ex : m/u.weight < T) :
    ∃ w : Win, m ≤ ((w.run K).piece A σ).mass ∧
      F.Guard {seam j i ((w.run K).piece A σ), tack K i (t • Pin.stud A v)}
        (tack K j (T • Pin.stud A u)) := by
  have tp : 0 ≤ T := ((div_pos hm u.weight_pos).trans ex).le
  rw [← act,Place.weight_smul] at ex
  have dp : 0 < (A.d : ℝ) := by exact_mod_cast A.d_pos
  obtain ⟨η,s,l,H,ep,b,lp,hp,mass,cost,cost'⟩ :=
    scalar (k:=2+2*(v.period+1)) hm v.weight_pos dp ex t
  rw [← add_assoc] at cost cost'
  obtain ⟨w,a,h,span⟩ := belt s lp.le hp.le
  refine ⟨w,(mul_le_mul_iff_right₀ dp).mp (by rw [piece_mass]; exact mass.trans a),?_⟩
  have pn := Seam.piece_nonneg (w.run_nonneg K) A σ
  have pe := Seam.piece_le (w.run_nonneg K) A σ
  have px := smul_nonneg tp (Pin.stud_nonneg A u)
  apply f.apportion r ne.symm pn _ ep b px (smul_nonneg ht (Pin.stud_nonneg A v))
  · intro x pos G g eq
    have vx : x.place A.base = v := by
      by_contra e
      simp [e] at pos
    have ps z (m : 0 < G z) : 0 < (w.run K).piece A σ z := by
      rw [eq] at m
      exact pos_of_mul_pos_right m (by positivity)
    have k z (m : 0 < G z) := span _ ((ps z m).trans_le (pe z))
    have co z (m : 0 < G z) : color K A z = σ := by
      by_contra e
      simpa [Seam.piece_apply,e] using ps z m
    apply (HaveSpray.rules x g (mul_pos (inv_pos.mpr (sub_pos.mpr b)) pos) px).arc
      (E:=A) (L:=l+2) (by positivity) ⟨s,k⟩ (fun z z' m m' _ => (co z m).trans (co z' m').symm)
    dsimp only
    intro z m
    have zu : (z • x).pinPoint.place A = u := by
      rw [PlacePt.pinPoint_smul,sector_smul,PlacePt.pinPoint_place,vx]
      exact (co z m).symm ▸ act
    have vx' : x.pinPoint.place A = v := by simpa
    simp only [vx,Voice.smul_apply,Pin.stud_apply,zu,vx',ite_true,mul_one]
    refine max_le ?_ ((div_le_iff₀ (TimeGroup.scale_pos _)).mpr (cost'.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (k z m).1) tp)))
    have vr := v.weight_pos
    have vp := v.period_nonneg
    have c : 0 ≤ (l+2+2*(v.period+1)) / (v.weight * (A.d:ℝ)) := by positivity
    rw [eq]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((pe z).trans (h _)) (by positivity)) c).trans cost
  · obtain ⟨x,k⟩ := Seam.exists_box (w.run_compact K)
    refine ⟨x,fun z m => k z (ne_of_gt ((lt_of_le_of_ne' (pn z) m).trans_le (pe z)))⟩

end Arc
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
