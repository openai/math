module

public import OAI.NumberTheory.Langlands.Calibration.Directions
public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler

/-!
# Transport and closure for calibrated directions

We use a buffered representation: a pair of broad probes, both with
a uniform bound and support slightly smaller than the definition
requires. Local calibration gives such a representation at a cost
controlled by the bound on the charge.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open Price _root_.CategoryTheory

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
  {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {S : ActionA C.ac A} {T : ActionA D.ac A}
  {x v : C → ℝ} {a k : ℝ}

public structure Tint (S : ActionA C.ac A) (P : Price C) (a k : ℝ) (v : C → ℝ) : Prop where
  probe : Probe S v
  support : Supported P v (-a) a
  bound : Bound P v k

@[expose] public def Color (S : ActionA C.ac A) (P : Price C) (a k : ℝ) (x : C → ℝ) : Prop :=
  ∃ v w, Tint S P a k v ∧ Tint S P a k w ∧ chi v - chi w = x

public lemma Tint.mem_dir (h : Tint S P a k v) (le : a ≤ 3/4) : chi v ∈ dir S P :=
  h.probe.mem_dir ⟨Or.inr (h.support.wide (by linarith) le),k,h.bound⟩

public lemma Color.mem_dir (h : Color S P a k x) (le : a ≤ 3/4) : x ∈ dir S P := by
  obtain ⟨_,_,v,w,rfl⟩ := h
  exact (dir S P).sub_mem (v.mem_dir le) (w.mem_dir le)

variable [TensorMeasured A]

public lemma Tint.smul [AllLengths A] (h : Tint S P a k v) {c : ℝ} (hc : 0 ≤ c) :
    Tint S P a (c*k) (c • v) :=
  ⟨h.probe.smul hc, ⟨fun _ l => by simp [h.support.low l], fun _ l => by simp [h.support.high l]⟩,
    by simpa only [abs_of_nonneg hc] using h.bound.smul c⟩

variable [Law.Calc] {F : C ⥤ D}

public lemma Lit.pull (h : Lit T Q) (d : P.Display Q F) (m : S.Slide T d.exact.af) :
    Lit S P := by
  intro p
  have eq : P.r p = Q.r p ∘ F.obj := funext fun X => (d.r p X).symm
  rw [eq]
  exact (h p).pull d.exact m

public lemma dir_sharp {y} (e : TriCat.Exact F) (m : S.Slide T e.af)
    (low : ∀ ⦃p X⦄, P.Low p X → Q.Low p (F.obj X))
    (high : ∀ ⦃p X⦄, P.High p X → Q.High p (F.obj X))
    (mass : ∀ X, Q.mass (F.obj X) ≤ k * P.mass X) (h : y ∈ dir T Q) :
    y ∘ F.obj ∈ dir S P := by
  induction h using Submodule.span_induction with
  | zero => exact (dir S P).zero_mem
  | add _ _ _ _ h k => exact (dir S P).add_mem h k
  | smul c _ _ h => exact (dir S P).smul_mem c h

  | mem y h =>
    obtain ⟨v,h,b,rfl⟩ := h
    obtain ⟨a,bnd⟩ := b.bound
    have s {p q} (w : Supported Q v p q) : Supported P (v ∘ F.obj) p q :=
      ⟨fun _ l => w.low (low l), fun _ l => w.high (high l)⟩
    rw [← h.chi_pull e]
    refine (h.pull e m).mem_dir ⟨b.supported.imp s s, max a 0 * k, fun X => ?_⟩
    rw [mul_assoc]
    exact (bnd.mono (le_max_left a 0) _).trans
      (mul_le_mul_of_nonneg_left (mass _) (le_max_right _ _))

public lemma dir_display {y} (d : P.Display Q F) (m : S.Slide T d.exact.af) (h : y ∈ dir T Q) :
    y ∘ F.obj ∈ dir S P :=
  dir_sharp (k := 1) d.exact m d.low d.high (fun X => by rw [one_mul,d.mass]) h

lemma tint_close {Q : Price C} (l : Lit S Q) (c : P.Close Q (1/8)) (g : P.Disp Q (1/16)) :
    ∃ v, Tint S P (9/16) 2 v ∧ chi v = fun X => (Q.Z X).re := by
  have b : Real.exp (1/8) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  refine ⟨Q.r (0-1/2), ⟨l _, ⟨?_,?_⟩, ?_⟩, funext fun X => ?_⟩
  · intro X h
    exact Q.r_low (Q.low_mono (g.low h) (by norm_num))
  · intro X h
    exact Q.r_ge (Q.high_ge (Q.high_mono (g.high h) (by norm_num)))

  · intro X
    rw [abs_of_nonneg (Q.r_nonneg ..)]
    exact (Q.r_le_mass ..).trans ((c.mass X).trans
      (mul_le_mul_of_nonneg_right b (P.mass_nonneg X)))
  · rw [(l _).chi_floor, turnIm_sub_half, turnRe_zero_left]

public lemma color' [AllLengths A] [LocalAPI A] [Deformation]
    (r : Regular S) (l : Lit S P) (cp : P.Complete)
    (h : x ∈ dir S P) (b : Bound P x k) (hk : 0 < k) :
    Color S P (9/16) (200*k) x := by
  let a := 100*k
  let y := a⁻¹ • x
  let Z X := P.Z X + y X
  have pa : 0 < a := by unfold a; positivity
  have m := (dir S P).smul_mem a⁻¹ h
  have cy : IsCharge y := (vector_of_dir m).charge
  have z : IsCharge Z := fun _ _ _ t => by
    simp only [Z, cy t, P.add t, Complex.ofReal_add]; ring
  have adm : Admits S P Z := by
    simp only [Admits, Z, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    exact ⟨(dir S P).add_mem l.admits.1 m, l.admits.2⟩
  have e : P.Error Z (1/100) := by
    intro X
    have t := b.smul a⁻¹ X
    have eq : |a⁻¹| * k = 1/100 := by
      rw [abs_of_pos (inv_pos.mpr pa)]
      field_simp; dsimp only [a]; ring
    rw [eq] at t
    simpa [Z,y] using t
  obtain ⟨Q,_,q,d⟩ := Deformation.exists_price P Z _ cp z (by norm_num) (by norm_num) e

  rw [← q] at adm e
  have g := d.mono (b := 1/8) ((arc_le (by norm_num) (by norm_num)).trans (by norm_num))
  have cl := (g.close e (by norm_num) (by norm_num) (by norm_num)).mono
    (b := 1/8) (by norm_num)
  have lq := (LocalAPI.deform r l cp g e).mpr adm
  obtain ⟨v,t,u⟩ := tint_close lq cl
    (d.mono ((arc_le (by norm_num) (by norm_num)).trans (by norm_num)))
  obtain ⟨w,s,i⟩ := tint_close l ((Close.refl P).mono (by norm_num))
    ((Disp.refl P).mono (by norm_num))
  rw [show 200*k = a*2 by unfold a; ring]
  refine ⟨_,_,t.smul pa.le,s.smul pa.le,?_⟩
  rw [chi_smul, chi_smul, ← smul_sub, u,i,q]
  ext X
  simp only [Z, Complex.add_re, Complex.ofReal_re, Pi.smul_apply, Pi.sub_apply,
    add_sub_cancel_left,y]
  exact smul_inv_smul₀ pa.ne' _

public lemma color [AllLengths A] [LocalAPI A] [Deformation]
    (r : Regular S) (l : Lit S P) (cp : P.Complete)
    (h : x ∈ dir S P) (b : Bound P x k) (hk : 0 < k) :
    Color S P (5/8) (200*k) x := by
  obtain ⟨_,_,u,v,rfl⟩ := color' r l cp h b hk
  exact ⟨_, _, ⟨u.probe, u.support.wide (by norm_num) (by norm_num), u.bound⟩,
    ⟨v.probe, v.support.wide (by norm_num) (by norm_num), v.bound⟩, rfl⟩

/-- Uniform realizability of directions by colors. -/
@[expose] public def Dyed {D : TriCat.{0}} (S : ActionA D.ac A) (P : Price D) : Prop :=
  ∀ ⦃x : D → ℝ⦄, x ∈ dir S P → ∀ ⦃k⦄, Bound P x k → 0 < k → Color S P (5/8) (200*k) x

public lemma Lit.dyed [AllLengths A] [LocalAPI A] [Price.Deformation]
    {D : TriCat.{0}} {S : ActionA D.ac A} {P : Price D}
    (h : Lit S P) (r : Regular S) (c : P.Complete) : Dyed S P :=
  fun _ e _ => color r h c e


public lemma Color.pull {y} (h : Color T Q a k y) (hk : 0 ≤ k) {b d c : ℝ} (lt : a + d < b)
    (e : TriCat.Exact F) (m : S.Slide T e.af) (g : P.Sends Q F d)
    (mass : ∀ X, Q.mass (F.obj X) ≤ c * P.mass X) :
    Color S P b (k*c) (y ∘ F.obj) := by
  have get {w} (t : Tint T Q a k w) : Tint S P b (k*c) (w ∘ F.obj) := by
    refine ⟨t.probe.pull e m, ⟨?_,?_⟩, ?_⟩
    · intro X x
      exact t.support.low (Q.low_mono (g.low x) (by linarith))
    · intro X x
      exact t.support.high (g.ge (P.high_ge x) (by linarith))
    · intro X
      rw [mul_assoc]
      exact (t.bound _).trans (mul_le_mul_of_nonneg_left (mass _) hk)
  obtain ⟨_,_,u,v,rfl⟩ := h
  exact ⟨_,_,get u,get v, by rw [u.probe.chi_pull e,v.probe.chi_pull e]; rfl⟩

public lemma Dyed.dir_wobble {y}
    (c : Dyed T Q)
    (e : TriCat.Exact F) (m : S.Slide T e.af) (d : P.Sends Q F (1/10))
    (mass : ∀ X, Q.mass (F.obj X) ≤ k * P.mass X) (h : y ∈ dir T Q) :
    y ∘ F.obj ∈ dir S P := by
  obtain ⟨b,bnd⟩ := (vector_of_dir h).bound
  let a := max b 1
  have pa : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ((c h (bnd.mono (le_max_left _ _)) pa).pull (by positivity)
    (by norm_num) e m d mass).mem_dir le_rfl

public lemma dir_wobble [AllLengths A] [LocalAPI A] [Deformation] {y}
    (r : Regular T) (l : Lit T Q) (cq : Q.Complete)
    (e : TriCat.Exact F) (m : S.Slide T e.af) (d : P.Sends Q F (1/10))
    (mass : ∀ X, Q.mass (F.obj X) ≤ k * P.mass X) (h : y ∈ dir T Q) :
    y ∘ F.obj ∈ dir S P :=
  (l.dyed r cq).dir_wobble e m d mass h

open Filter Topology

variable {ι : Type*}

omit [TensorMeasured A] [Law.Calc] in
lemma tint_chi_lim {v : ι → C → ℝ} {w : C → ℝ} (U : Ultrafilter ι)
    (s : ∀ i, Supported P (v i) (-a) a) (sw : Supported P w (-a) a)
    (t : ∀ X, Tendsto (fun i => v i X) U (𝓝 (w X))) (X : C) :
    Tendsto (fun i => chi (v i) X) U (𝓝 (chi w X)) := by
  obtain ⟨p,q,_,h⟩ := P.bounded_lt X
  let span := Finset.Icc ⌊-a-q⌋ ⌈a-p⌉
  have eq {v} (s : Supported P v (-a) a) :
      chi v X = ∑ n ∈ span, (-1)^n * v (C.shift X n) := by
    apply finsum_eq_sum_of_support_subset
    intro n hn
    rw [Function.mem_support,mul_ne_zero_iff] at hn
    refine Finset.mem_Icc.mpr ⟨?_,?_⟩
    · by_contra! l
      have le := (Int.cast_le (R := ℝ)).mpr l.le
      exact hn.2 (s.low (P.low_mono ((P.low_shift_int n).mpr h.2)
        (by linarith [Int.floor_le (-a-q)])))
    · by_contra! l
      have le := (Int.cast_le (R := ℝ)).mpr l.le
      exact hn.2 (s.high (P.high_mono ((P.high_shift_int n).mpr h.1)
        (by linarith [Int.le_ceil (a-p)])))
  rw [eq sw, funext (fun i => eq (s i))]
  exact tendsto_finsetSum _ (fun n _ => (t _).const_mul _)

private lemma tint_limit {v : ι → C → ℝ} (U : Ultrafilter ι)
    (h : ∀ i, Tint S P a k (v i)) :
    ∃ w, Tint S P a k w ∧ ∀ X, Tendsto (fun i => chi (v i) X) U (𝓝 (chi w X)) := by
  have cv (X) : ∃ y, |y| ≤ k * P.mass X ∧ Tendsto (fun i => v i X) U (𝓝 y) := by
    have e : ∀ᶠ i in (U : Filter ι), v i X ∈ Set.Icc (-(k * P.mass X)) (k * P.mass X) :=
      .of_forall fun i => abs_le.mp ((h i).bound X)
    obtain ⟨y,b,t⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => v i X) e
    exact ⟨y, abs_le.mpr b,t⟩
  choose w b t using cv
  have s : Supported P w (-a) a := by
    constructor
    · intro X x
      exact tendsto_nhds_unique_of_eventuallyEq (t X) tendsto_const_nhds
        (.of_forall fun i => (h i).support.low x)
    · intro X x
      exact tendsto_nhds_unique_of_eventuallyEq (t X) tendsto_const_nhds
        (.of_forall fun i => (h i).support.high x)
  exact ⟨w, ⟨Probe.limit (fun i => (h i).probe) s.bounded t,s,b⟩,
    tint_chi_lim U (fun i => (h i).support) s t⟩

public lemma Color.limit {F : Filter ι} [F.NeBot] {y : ι → C → ℝ}
    (h : ∀ i, Color S P a k (y i))
    (t : ∀ X, Tendsto (fun i => y i X) F (𝓝 (x X))) :
    Color S P a k x := by

  choose v w b c e using h
  obtain ⟨_,b,r⟩ := tint_limit (Ultrafilter.of F) b
  obtain ⟨_,c,s⟩ := tint_limit (Ultrafilter.of F) c
  refine ⟨_,_,b,c,funext fun X => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((r X).sub (s X))
    ((t X).mono_left (Ultrafilter.of_le _)) (.of_forall fun i => congrFun (e i) X)

public lemma Dyed.dir_limit
    (c : Dyed S P)
    {F : Filter ι} [F.NeBot] {y : ι → C → ℝ}
    (m : ∀ i, y i ∈ dir S P) (b : ∀ i, Bound P (y i) k)
    (t : ∀ X, Tendsto (fun i => y i X) F (𝓝 (x X))) :
    x ∈ dir S P :=
  (Color.limit (fun i => c (m i) ((b i).mono (le_max_left k 1))
    (lt_of_lt_of_le zero_lt_one (le_max_right ..))) t).mem_dir (by norm_num)

public lemma dir_limit [AllLengths A] [LocalAPI A] [Deformation]
    (r : Regular S) (l : Lit S P) (cp : P.Complete)
    {F : Filter ι} [F.NeBot] {y : ι → C → ℝ}
    (m : ∀ i, y i ∈ dir S P) (b : ∀ i, Bound P (y i) k)
    (t : ∀ X, Tendsto (fun i => y i X) F (𝓝 (x X))) :
    x ∈ dir S P :=
  (l.dyed r cp).dir_limit m b t

public lemma Dyed.admits_limit (c : Dyed S P)
    {F : Filter ι} [F.NeBot] {z : ι → C → ℂ} {y : C → ℂ}
    (m : ∀ i, Admits S P (z i)) (b : ∀ i X, ‖z i X‖ ≤ k * P.mass X)
    (t : ∀ X, Tendsto (fun i => z i X) F (𝓝 (y X))) :
    Admits S P y :=
  ⟨c.dir_limit (fun i => (m i).1) (fun i X => (Complex.abs_re_le_norm _).trans (b i X))
      (fun X => (Complex.continuous_re.tendsto _).comp (t X)),
    c.dir_limit (fun i => (m i).2) (fun i X => (Complex.abs_im_le_norm _).trans (b i X))
      (fun X => (Complex.continuous_im.tendsto _).comp (t X))⟩

end OAI.NumberTheory.Langlands.Calibration
