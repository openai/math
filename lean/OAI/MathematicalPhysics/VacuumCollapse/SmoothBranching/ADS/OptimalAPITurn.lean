module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Grades
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Turning and shifting

Transport of slab Sobolev estimates (`Action.Energy.Cost`) by
spatial inversion, tensor frame change, and time shift.
Also `Live.connDiff`, the linearized vacuum connection equation with
its quadratic remainder. Used in the parity argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open Ultra Action CEFE Set MeasureTheory Reflection
open scoped FastInstances FastInstances.Normed ContDiff

namespace Action.Energy
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {σ : Strength} {w : Box} {k d : ℕ} {a s t : Hy ℝ} {u : Hy (ESU → E)}
  {T : S3 → E → E}

namespace Cost
open scoped Ultra.Grow

lemma stationary_clm (h : Cost σ w k u a) {L : S3 → E →L[ℝ] F} (hd : Cm S3 ∞ L) :
    Cost σ w k (fun p => L p.2 (u p)) a := by
  have hL : Cm ESU ∞ (fun p => L p.2) := hd.comp (cd_snd S3.reg)
  refine ⟨Ev.mono h.sm fun g => hL.clm_apply g, h.fee.pre ?_⟩
  obtain ⟨C, -, hC⟩ := exists_dNorm_stationary_clm k (hd.of_le (by
    rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top))
  calc
    _ ≲ C * w.fee k u := .of_le (w.nn _ _) ((h.sm.good w k).mono fun g => (hC g).2)
    _ ≲ _ := by ugrow []

lemma stationary_map [FiniteDimensional ℝ E] (h : Cost σ w k u a) {L : S3 → E → F}
    (hd : ∀ x, Cm S3 ∞ (fun q => L q x)) (hl : ∀ q, IsLinearMap ℝ (L q)) :
    Cost σ w k (fun p => L p.2 (u p)) a :=
  h.stationary_clm (L := fun q => linear (L q) (hl q)) (fun q =>
    cmAt_of_apply_CLM fun x => hd x q)

lemma turn [FiniteDimensional ℝ E] (h : Cost σ w k u a) (hT : Turns T d) :
    Cost σ w k (fun p => T p.2 (u p)) a :=
  h.stationary_map hT.smooth hT.lin

lemma inversion_iSlab_mp {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurePreserving ESU.inversion (iSlabVol I) (iSlabVol I) := by
  have hm : MeasurePreserving ESU.inversion volESU volESU :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod S3.area_mp_inv
  have he : ESU.inversion ⁻¹' iSlab I = iSlab I := by
    ext p
    change p.1 ∈ I ∧ 0 ≤ ESU.z (ESU.inversion p) ↔ _
    rw [ESU.z_inversion]
    rfl
  have h := hm.restrict_preimage (SlabLaw.ms_half hI)
  rwa [he] at h

lemma reflect (h : Cost σ w k u a) :
    Cost σ w k (u ∘ inversion.map) a := by
  change Cost σ w k (u ∘ ESU.inversion) a
  refine ⟨Ev.mono h.sm fun g => g.comp ESU.cd_inversion, h.fee.pre ?_⟩
  obtain ⟨C, -, hC⟩ := exists_dNorm_comp E k ESU.cd_inversion (fun _ _ => rfl)
  calc
    _ ≲ C * w.fee k u := .of_le (w.nn _ _) ((h.sm.good w k).mono fun g =>
      (hC (inversion_iSlab_mp measurableSet_Icc) g).2)
    _ ≲ _ := by ugrow []

lemma pull [FiniteDimensional ℝ E] (h : Cost σ w k u a) (hT : Turns T d) :
    Cost σ w k (inversion.pull T u) a :=
  h.reflect.turn hT

end Cost

lemma shift_iSlab_mp (s x y : ℝ) :
    MeasurePreserving (ESU.shift s)
      (iSlabVol (Icc x y)) (iSlabVol (Icc (x+s) (y+s))) := by
  have hm : MeasurePreserving (ESU.shift s) volESU volESU :=
    (measurePreserving_add_right volume s).prod (MeasurePreserving.id area3)
  have he : ESU.shift s ⁻¹' iSlab (Icc (x+s) (y+s)) = iSlab (Icc x y) := by
    ext p
    change (x+s ≤ p.1+s ∧ p.1+s ≤ y+s) ∧ 0 ≤ ESU.z p ↔ _
    rw [add_le_add_iff_right, add_le_add_iff_right]
    rfl
  have h := hm.restrict_preimage (SlabLaw.ms_half (I := Icc (x+s) (y+s)) measurableSet_Icc)
  rwa [he] at h

lemma dNorm_shift (s x y : ℝ) {u : ESU → E}
    (h : DGood k (iSlabVol (Icc (x+s) (y+s))) u) :
    dNorm k (iSlabVol (Icc x y)) (u ∘ ESU.shift s) =
      dNorm k (iSlabVol (Icc (x+s) (y+s))) u := by
  refine Finset.sum_congr rfl fun is hi => ?_
  rw [show Ederivs is (u ∘ ESU.shift s) = Ederivs is u ∘ ESU.shift s from
    funext (Ederivs_shift s is u)]
  exact ltwo_comp (h.fits is (mem_frameWords.mp hi)) (shift_iSlab_mp ..)

@[expose] def Box.slide (w : Box) (s : Hy ℝ) : Box :=
  ⟨w.l+s,w.r+s⟩

namespace Cost

lemma shift (h : Cost σ (w.slide s) k u a) :
    Cost σ w k (u ∘ ESU.shift s) a :=
  h.of_le (Ev.mono h.sm fun g => g.comp (ESU.cd_shift _))
    ((h.sm.good (w.slide s) k).mono fun g => (dNorm_shift _ _ _ g).le)

lemma move (h : Cost σ ⟨t+s,t+s+1⟩ k u a) :
    Cost σ ⟨t,t+1⟩ k (u ∘ ESU.shift s) a :=
  (h.shrink (v := Box.slide ⟨t,t+1⟩ s) (.of_forall
    ⟨le_rfl, (add_right_comm _ _ _).le⟩)).shift

lemma ahead (h : Cost σ ⟨t+Real.pi,t+Real.pi+1⟩ k u a) :
    Cost σ ⟨t,t+1⟩ k (u ∘ Optimal.ahead) a :=
  h.move (s := Real.pi)

lemma around [FiniteDimensional ℝ E] (h : Cost σ ⟨t+Real.pi,t+Real.pi+1⟩ k u a)
    (hT : Turns T d) :
    Cost σ ⟨t,t+1⟩ k (inversion.pull T (u ∘ Optimal.ahead)) a :=
  h.ahead.pull hT

end Cost
end Action.Energy

namespace Optimal
open scoped VRing

lemma tSquare_add (A B : Frm TAlg) :
    tSquare (A + B) = tSquare A + w11 TAlg.br A B + tSquare B := by
  have key (a b c d : TAlg) :
      (a + c).br (b+d) = a.br b + (a.br d - b.br c) + c.br d := by vring
  have plus {E : Type} [Add E] (f g : Fin 4 → Fin 4 → E) :
      two f + two g = two (f+g) := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl
  rw [tSquare, tSquare, w11, tSquare, plus, plus]
  exact congrArg two (funext fun i => funext fun j => key _ _ _ _)

lemma Live.connDiff [GeoExterior] [StillAPI] {a b : ℝ} {g : Reel}
    (h : Live a b g) {p : ESU} (hp : p ∈ iSlab (Icc a b)) :
    connDiff (conn g) p = map₂ (insertJ (ESU.I₀ p)) (weyl g p) - tSquare (conn g p) := by
  have hf := congrArg Res.F (h.actual p hp)
  change Ed₁ (fun x => (g x).A) p + tSquare (g p).A -
    map₂ (insertJ (g p).I) (weyl g p) = 0 at hf
  have he (x) : (g x).A = ESU.A₀ + conn g x :=
    (add_sub_cancel _ _).symm
  have hh : CmAt ESU 1 (conn g) p :=
    ((cm_conn h.smooth) p).of_le (by decide)
  have e : (fun x => (g x).A) = (fun _ => ESU.A₀) + conn g := funext he
  rw [e, Ed₁_add cmAt_const hh, (h.good p hp).infEq, he p, tSquare_add] at hf
  rw [Action.connDiff, ← sub_eq_zero]
  convert (sub_eq_zero.mpr (hf.trans (flat_A₀ p).symm)) using 1
  abel

end Optimal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
