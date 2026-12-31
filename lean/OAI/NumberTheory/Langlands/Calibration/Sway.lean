module

public import OAI.NumberTheory.Langlands.Calibration.Swing
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.Mass
import all OAI.NumberTheory.Langlands.Calibration.Local

/-!
# Calibration gluing

The square probes stabilize on the supports. Pass to limits; uniform
bounds on the data themselves are unnecessary.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Calibration.Swing

open LatticeModifications

open Price Filter Topology

variable {C : TriCat.{0}} {P Q R : Price C} {U V : ℕ → C → Prop} {k N : ℕ}
  {p : ℝ} {X : C}

private lemma d_le (cv : IsCover P U V N) (q : P.Close Q (1/8)) (r : P.Close R (1/8))
    (agree : ∀ X, U N X ∧ V N X → turnIm p (Q.Z X) = turnIm p (R.Z X))
    (x : U N X ∧ V N X) : Q.D p X ≤ R.D p X := by
  have d := (q.symm.trans r).disp
  have t := Q.cut p X
  rw [Q.D_eq t, agree _ (cv.cut q.disp t x).1]
  exact R.turnIm_le_D_of_ext t.ext (R.high_ge (R.high_mono (d.high t.high) (by linarith)))
    (R.low_mono (d.low t.low) (by linarith))

private lemma reading (cv : IsCover P U V N) (q : P.Close Q (1/8)) (r : P.Close R (1/8))
    (agree : ∀ X, U N X ∧ V N X → turnIm p (Q.Z X) = turnIm p (R.Z X))
    (X) (x : U N X ∧ V N X) : Q.r p X = R.r p X := by
  have eq (a) (e : ∀ Y, U N Y ∧ V N Y → turnIm a (Q.Z Y) = turnIm a (R.Z Y)) :=
    (d_le cv q r e x).antisymm (d_le cv r q (fun Y y => (e Y y).symm) x)
  rw [r_eq, r_eq, eq p agree, eq (p+1)]
  intro Y y
  rw [turnIm_add_one, turnIm_add_one, agree Y y]

private abbrev f : ℝ := -1 / 2

private abbrev c := Real.cos (Real.pi * (1/10))

private lemma narrow (q : P.Close Q (1/8)) (r : P.Close R (1/8)) {K J : C}
    (t : C.ext K X J) (u : P.Ioc (p - 1/10) (p + 1/10) K)
    (v : P.Ioc (p - 1/10) (p + 1/10) J) :
    Q.r f K + R.r f J ≤ (Real.exp (1/8) * c⁻¹) * P.mass X := by
  rw [mul_assoc]
  refine (add_le_add ((Q.r_le_mass ..).trans (q.mass K))
    ((R.r_le_mass ..).trans (r.mass J))).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← div_eq_inv_mul, le_div_iff₀' (show 0 < c from cos_pi_mul_pos (by norm_num)), mul_add]
  refine (add_le_add (P.cos_mul_mass_le_narrow (by norm_num) (by norm_num) u)
    (P.cos_mul_mass_le_narrow (by norm_num) (by norm_num) v)).trans ?_
  rw [← turnRe_add, ← P.add t, turnRe]
  refine (Complex.re_le_norm _).trans ?_
  simpa [norm_mul] using P.norm_Z_le_mass X

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Law.Calc]
  {S : ActionA C.ac A} {w : ℝ → C → ℝ}

private abbrev F : Ultrafilter ℝ := Ultrafilter.of atTop

private lemma limit (cv : IsCover P U V N) (q : P.Close Q (1/8)) (r : P.Close R (1/8))
    (h : ∀ i, Probe S (w i)) (l : ∀ X, U 1 X → ∀ᶠ i in F, w i X = Q.r f X)
    (m : ∀ X, V 1 X → ∀ᶠ i in F, w i X = R.r f X) :
    ∃ a, Probe S a ∧ Broad P a ∧ (∀ X, U 1 X → a X = Q.r f X) ∧
      (∀ X, V 1 X → a X = R.r f X) := by
  let d := Real.exp (1/8) * c⁻¹
  have δ : (0:ℝ) < 1/100 := by norm_num
  have bound : ∀ X, ∀ᶠ i in F, w i X ≤ d * P.mass X := by
    refine P.induction δ ?_ ?_
    · intro x y X _ e s
      obtain ⟨K, J, t, u, v, g, b⟩ := cv.narrow ⟨s.1, P.low_mono s.2 e⟩
      filter_upwards [l _ u, m _ v] with i hk hj
      refine ((h i).triangle t).trans ?_
      rw [hk, hj]
      exact narrow q r t g b
    · intro _ _ _ _ t u v
      filter_upwards [u,v] with i x y
      rw [P.mass_split t, mul_add]
      exact ((h i).triangle t.ext).trans (add_le_add x y)
  have lim (X) : ∃ y, y ∈ Set.Icc 0 (d * P.mass X) ∧ Tendsto (fun i => w i X) F (𝓝 y) :=
    isCompact_Icc.ultrafilter_le_nhds' (F.map fun i => w i X)
      ((bound X).mono fun i e => ⟨(h i).nonneg _,e⟩)
  choose a b t using lim
  have left X u := tendsto_nhds_unique_of_eventuallyEq (t X) tendsto_const_nhds (l X u)
  have right X u := tendsto_nhds_unique_of_eventuallyEq (t X) tendsto_const_nhds (m X u)
  have zero {K X J} (e : C.ext K X J) (x : a K = 0) (y : a J = 0) : a X = 0 := by
    have le := le_of_tendsto_of_tendsto' (t X) ((t K).add (t J)) (fun i => (h i).triangle e)
    rw [x,y,add_zero] at le
    exact le.antisymm (b X).1
  have sp : Supported P a (-3/4) (3/4) := by
    constructor
    · apply P.induction (R := fun X => P.Low (-3/4) X → a X = 0) δ
      · intro x y X _ e s low
        let p := min x (-3/4)
        have u : P.Low (p + 1/100) X := by
          unfold p
          rcases min_choice x _ with h|h <;> rw [h]
          · exact P.low_mono s.2 e
          · exact P.low_mono low (by norm_num)
        have le : p ≤ -3/4 := min_le_right ..
        obtain ⟨K,J,t,g,v,j,i⟩ := cv.narrow (p := p) ⟨P.high_mono s.1 (min_le_left ..),u⟩
        exact zero t ((left K g).trans
          (Q.r_low (Q.low_mono (q.disp.low j.2) (by unfold f; linarith)))) ((right J v).trans
          (R.r_low (R.low_mono (r.disp.low i.2) (by unfold f; linarith))))
      · intro _ _ _ _ t u v h
        exact zero t.ext (u (t.low_of_low h).1) (v (t.low_of_low h).2)
    · apply P.induction (R := fun X => P.High (3/4) X → a X = 0) δ
      · intro x y X _ e s high
        let p := max x (3/4)
        have u : P.High p X := by
          unfold p
          rcases max_choice x _ with h|h <;> rw [h]
          · exact s.1
          · exact high
        have le : 3/4 ≤ p := le_max_right ..
        have e' : y ≤ p + 1/100 := e.trans (by gcongr; exact le_max_left ..)
        obtain ⟨K,J,t,g,v,j,i⟩ := cv.narrow ⟨u,P.low_mono s.2 e'⟩
        exact zero t ((left K g).trans (Q.r_ge
          (Q.high_ge (Q.high_mono (q.disp.high j.1) (by unfold f; linarith)))))
          ((right J v).trans (R.r_ge
          (R.high_ge (R.high_mono (r.disp.high i.1) (by unfold f; linarith)))))
      · intro _ _ _ _ t u v h
        exact zero t.ext (u (t.high_of_high h).1) (v (t.high_of_high h).2)
  refine ⟨a, Probe.limit h sp.bounded t, ⟨.inr sp,d,?_⟩, left, right⟩
  exact fun X => (abs_of_nonneg (b X).1).le.trans (b X).2

private lemma chiSide {a : C → ℝ} (u : IsSupport U) (h : Probe S (Q.r f))
    (e : ∀ X, U 1 X → a X = Q.r f X) (x : U 1 X) : chi a X = Local.X Q X := by
  rw [← Local.x_eq, ← h.chi_floor]
  apply finsum_congr
  intro n
  rw [e _ (u.shift x n)]

variable [AllLengths A] [Law.EnvelopeAPI] [Lifting.DeformationAPI]
  [Deformation]

public theorem swayAPI (join : Law.JoinPrinciple A) : SwayAPI A where
  glue {C} {S} {P} {U V} {k N} {l r g} reg lit cp sw le cv hl hr eq ch := by
    let := wedgeAPI join
    have b : Local.Base S P := ⟨reg,lit,cp⟩
    obtain ⟨t, ⟨⟨Q,q,e,left⟩,⟨R,s,h,right⟩⟩, nz⟩ :=
      ((((b.line hl).and (b.line hr)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0:ℝ)) (s := {(0:ℝ)}ᶜ))).exists
    change t ≠ 0 at nz
    have agree X (x : U N X ∧ V N X) : Q.r f X = R.r f X := by
      refine reading cv q s ?_ _ x
      intro Y y
      rw [Local.x_eq, Local.x_eq, e,h]
      simp [eq.agree Y y.1 y.2]
    choose d meets tail using sw
    choose w pw u v using fun i => probe (d i) join reg (meets i) le cv.left cv.right
      left right agree
    have away {T : Price C} (c : P.Close T (1/8)) (X) :
        ∀ᶠ i in F, T.r f ((d i).tail X) = 0 := by
      obtain ⟨_,b,_,_,low⟩ := P.bounded_lt X
      apply Ultrafilter.of_le
      filter_upwards [eventually_ge_atTop (b+1)] with i hi
      exact T.r_low (T.low_mono (c.disp.low (tail i _ _ low)) (by unfold f; linarith))
    obtain ⟨a,p,ba,L,R'⟩ := limit cv q s pw
      (fun X x => (away q X).mono fun i z => (u i X x).trans (by rw [z,add_zero]))
      (fun X x => (away s X).mono fun i z => (v i X x).trans (by rw [z,add_zero]))
    let m := Local.X P + t • g
    have cm : IsCharge m := by
      intro X Y Z tri
      simp only [m, Local.X, Pi.add_apply, Pi.smul_apply, ch tri, smul_eq_mul, P.add tri,
        Complex.add_re]
      ring
    have ma : m = chi a := by
      have step {A X B} (tri : C.ext A X B) (y : m A = chi a A) (z : m B = chi a B) :
          m X = chi a X := by rw [cm tri, p.charge tri, y,z]
      apply funext
      refine P.induction (by norm_num : (0:ℝ)<1/100) ?_ (fun _ _ _ _ t => step t.ext)
      intro x y X _ le s
      obtain ⟨_,_,tri,b,c,_⟩ := cv.narrow ⟨s.1,P.low_mono s.2 le⟩
      apply step tri
      · rw [chiSide cv.left left L b,e]
        simp [m,eq.left _ b]
      · rw [chiSide cv.right right R' c,h]
        simp [m,eq.right _ c]
    have mem : m ∈ dir S P := Submodule.subset_span ⟨a,p,ba,ma.symm⟩
    have sub : m - Local.X P ∈ dir S P := (dir S P).sub_mem mem lit.admits.1
    simpa [m,inv_smul_smul₀ nz] using (dir S P).smul_mem t⁻¹ sub

end OAI.NumberTheory.Langlands.Calibration.Swing
