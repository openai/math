module

public import OAI.NumberTheory.Langlands.Calibration.FlashAPI
public import OAI.NumberTheory.Langlands.Calibration.Dye
import all OAI.NumberTheory.Langlands.Calibration.Palet
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Mass
import all OAI.NumberTheory.Langlands.Calibration.Dye

/-!
# Incomplete sparks

Apply the spark argument upstairs, pull the probe back before
recording its support (the diagonal may not preserve strict High).
-/

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

open Price _root_.CategoryTheory DG Pair

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [AllLengths A]
  [Deformation] [Law.Calc] [Law.EnvelopeAPI]

omit [AllLengths A] [Law.EnvelopeAPI] in
private lemma deform [LocalAPI A] {C : TriCat.{0}} {S : ActionA C.ac A} {P : Price C}
    {y : C → ℝ} (r : Regular S) (l : Lit S P) (cp : P.Complete)
    (m : y ∈ dir S P) (b : Bound P y (1/100)) :
    ∃ Q, Lit S Q ∧ P.Close Q (1/10) ∧ ∀ X, (Q.Z X).re = (P.Z X).re + y X := by
  let Z X := P.Z X + y X
  have a : Admits S P Z := by
    simp only [Admits, Z, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    exact ⟨(dir S P).add_mem l.admits.1 m, l.admits.2⟩
  have z : IsCharge Z := fun _ _ _ t => by
    simp only [Z, P.add t, (vector_of_dir m).charge t, Complex.ofReal_add]
    exact add_add_add_comm ..
  have e : P.Error Z (1/100) := fun X => by simpa [Z] using b X
  obtain ⟨Q,_,q,d⟩ := Deformation.exists_price P Z _ cp z (by norm_num) (by norm_num) e
  have g : P.Disp Q (1/8) := d.mono ((arc_le (by norm_num) (by norm_num)).trans (by norm_num))
  rw [← q] at a e
  exact ⟨Q, (LocalAPI.deform r l cp g e).mpr a,
    (g.close e (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num),
    fun X => by simp [q,Z]⟩

open BUP

private lemma pullFlash {I : Type} {U : UFrame I} [U.CI] {C : DGCat.{0}} [Stable C]
    {K : BUP U (fun _ => C)} [Stable K.pre] [BUP.Law] [WedgeAPI A]
    {P : Price C.triCat} (m : K.MatchesNow (fun _ => P))
    {S : ActionA C.triCat.ac A} {T : ActionA K.cat.triCat.ac A}
    (a : K.SeriesMove (fun _ => S) T)
    {x} (l : Lit S P) (r : Regular T) (g : x ∈ dir S P) (b : Bound P x (1/100)) :
    Spark S P (fun X => (P.Z X).re + x X) := by
  have u : Lit T m.fare := Lit.ultra m a (fun _ => l)
  obtain ⟨y,h,t⟩ := Palet.lifts m a r u g
  have c := (vector_of_dir h).charge
  have : LocalAPI A := Local.api A
  obtain ⟨Q,p,q,e⟩ := deform r u m.complete h (Palet.bound m b c t)
  have f : K.diagonal.Toll P m.fare 0 := m.roll_toll (.of_forall fun _ => .refl P)
  have slide := a.exec m.exec_diagonal (fun _ => .id S)
  let F : C.triCat ⥤ K.cat.triCat := K.diagonal.h
  have fe : TriCat.Exact F := K.diagonal.rep.exact
  have eq (X) : (Q.Z (F.obj X)).re = (P.Z X).re + x X := by
    rw [e]
    have v : Palet.Up (fun X => (P.Z X).re) (fun Y => (m.fare.Z Y).re) :=
      fun X => (Complex.continuous_re.tendsto _).comp (m.stamp X).tendsto_Z
    exact congrArg₂ _ (congrFun (Palet.back m
      (fun _ _ _ t => by rw [m.fare.add t,Complex.add_re]) v) X)
      (congrFun (Palet.back m c t) X)
  have mass (X) : Q.mass (F.obj X) ≤ 4 * P.mass X := by
    have b := f.mass X
    rw [Real.exp_zero,one_mul] at b
    refine (q.mass _).trans (mul_le_mul ?_ b (m.fare.mass_nonneg _) (by norm_num))
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)
  refine ⟨?_,?_, _, (p (0-1/2)).pull fe slide, ?_, ⟨?_,?_⟩, ?_⟩
  · intro X Y Z t
    dsimp only
    rw [← eq,← eq,← eq,Q.add (t.map fe),Complex.add_re]
  · intro X
    dsimp only
    rw [← eq]
    exact (Complex.abs_re_le_norm _).trans ((Q.norm_Z_le_mass _).trans (mass X))
  · intro X
    rw [Function.comp_apply, abs_of_nonneg (Q.r_nonneg ..)]
    exact (Q.r_le_mass ..).trans (mass X)
  · intro X l
    exact Q.r_low (Q.low_mono (q.disp.low (f.sends.low l)) (by norm_num))
  · intro X h
    exact Q.r_ge (by convert q.disp.ge (f.sends.ge (P.high_ge h)) using 1; norm_num)
  · intro X i
    rw [Function.comp_apply, ← eq, Q.r_of_icc _, turnIm_sub_half, turnRe_zero_left]
    exact ⟨Q.high_ge (q.disp.ge (f.sends.ge i.1) (by norm_num)),
      Q.low_mono (q.disp.low (f.sends.low i.2)) (by norm_num)⟩

public theorem flashAPI [BUP.Law] [Lifting.DeformationAPI]
    (join : Law.JoinPrinciple A) : FlashAPI A := by
  constructor
  intro C _ e P _ r f l h b
  have m := BUP.matches_now UFrame.omega (fun _ => C) (fun _ => P)
  let := m.valid.pre_stable
  obtain ⟨cast⟩ := (safe e f).cast m.valid
  have := wedgeAPI join
  exact pullFlash m cast.seriesMove l
    ⟨⟨cast.endgame.actionShift⟩,
      cast.seriesMove.uniform m.valid m.thin (.of_forall fun _ => r.uniform)⟩ h b

end OAI.NumberTheory.Langlands.Calibration
