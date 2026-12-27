module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextMorphisms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Cube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology

/-!
Holomorphic splitting on both axes together.

Near zero, choose a holomorphic frame that agrees with the rigidification
on the axes. In each addition law the ratio of the two sides differs
from 1 by at most a constant times the cubed norm of the arguments.
This cubic bound makes the series of logarithms in `IsCube.solve`
converge. Its exponential gives a correction to the frame so that it
respects simultaneous doubling. Doubling then extends holomorphicity
to the whole Lie space and forces both addition laws (`exists_split`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Filter Topology
open scoped Analytic

variable {A : AV ℚ} {P : Biext A.toGS A.toGS}

local notation "Q" => P.obj (algebraMap ℚ ℂ)
local notation "D" => A.LieOver ℂ
local notation "e" => A.expOver ℂ

abbrev Plot (P : Biext A.toGS A.toGS) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  P.space.AnalyticPtAt (f := algebraMap ℚ ℂ) (E := E)

namespace Plot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u v : E → (P.obj (algebraMap ℚ ℂ)).E} {a : E}

lemma hadd (hu : Plot P u a) (hv : Plot P v a)
    (eqs : ∀ t, (Q).snd (u t) = (Q).snd (v t)) :
    Plot P (fun t ↦ (Q).h.add (u t) (v t)) a := by
  have : (Sch.fiberProd P.snd P.snd).AnalyticPtAt (f := algebraMap ℚ ℂ)
      (fun t ↦ ⟨(u t, v t), eqs t⟩) a :=
    (Sch.fiberSquare _ _).analyticPtAt_iff.mpr ⟨hu,hv⟩
  exact this.app P.hadd

lemma ratio (hu : Plot P u a) (hv : Plot P v a)
    (h₁ : ∀ t, (Q).fst (u t) = (Q).fst (v t))
    (h₂ : ∀ t, (Q).snd (u t) = (Q).snd (v t)) :
    AnalyticAt ℂ (fun t ↦ ((Q).ratio (u t) (v t) : ℂ)) a := by
  have : (Sch.fiberProd P.proj P.proj).AnalyticPtAt (f := algebraMap ℚ ℂ)
      (fun t ↦ ⟨(u t, v t), Prod.ext (h₁ t) (h₂ t)⟩) a :=
    (Sch.fiberSquare _ _).analyticPtAt_iff.mpr ⟨hu,hv⟩
  exact GS.Gm.analyticPtAt_iff.mp (this.app P.ratio)

lemma smul {f : E → ℂˣ} (hu : Plot P u a)
    (hf : AnalyticAt ℂ (fun t ↦ (f t : ℂ)) a) :
    Plot P (fun t ↦ f t • u t) a := by
  have : ((GS.Gm ℚ).space.prod P.space).AnalyticPtAt (f := algebraMap ℚ ℂ)
      (fun t ↦ (.ofMul (f t), u t)) a :=
    Sch.analyticPtAt_prod.mpr ⟨GS.Gm.analyticPtAt_iff.mpr hf, hu⟩
  exact this.app P.action

lemma hzero (a : D) :
    Plot P (fun t ↦ (Q).h.zero (e t)) a :=
  Sch.AnalyticPtAt.app (A.analyticPtAt_expOver a) P.hzero

lemma vzero (a : D) :
    Plot P (fun t ↦ (Q).v.zero (e t)) a :=
  hzero (P := P.flip) _


lemma sub {D' : Type} [NormedAddCommGroup D'] [NormedSpace ℂ D']
    {b : D'} {g : D' → E} (hu : Plot P u a) (hg : AnalyticAt ℂ g b)
    (ha : g b = a := by simp) :
    Plot P (fun t ↦ u (g t)) b := by
  subst a; exact hu.comp hg

end Plot

variable (P)

/-- Axis-normalized frame holomorphic near (0,0). -/
structure Seed where
  f : D → D → (Q).E
  fst : ∀ x y, (Q).fst (f x y) = e x
  snd : ∀ x y, (Q).snd (f x y) = e y
  hzero : ∀ y, f 0 y = (Q).h.zero (e y)
  vzero : ∀ x, f x 0 = (Q).v.zero (e x)
  hol : Plot P (fun p : D × D ↦ f p.1 p.2) 0

attribute [simp] Seed.fst Seed.snd Seed.hzero Seed.vzero

structure Split extends Seed P where
  global : ∀ u, Plot P (fun p : D × D ↦ f p.1 p.2) u
  hadd : ∀ x y z, f (x+y) z = (Q).h.add (f x z) (f y z)
  vadd : ∀ x y z, f x (y+z) = (Q).v.add (f x y) (f x z)

lemma exists_raw :
    ∃ f : D × D → (Q).E, Plot P f 0 ∧
      (∀ p, (Q).fst (f p) = e p.1) ∧ (∀ p, (Q).snd (f p) = e p.2) ∧
      f 0 = (Q).h.zero 0 := by
  classical
  let g (p : D × D) := (e p.1, e p.2)
  have hg : (A.space.prod A.space).AnalyticPtAt g 0 :=
    Sch.analyticPtAt_prod.mpr ⟨(A.analyticPtAt_expOver _).comp analyticAt_fst,
      (A.analyticPtAt_expOver _).comp analyticAt_snd⟩
  obtain ⟨f,hf,f0,h⟩ := P.proj.exists_analytic_lift hg ((Q).h.zero 0) (by simp [g])
  let F (p : D × D) : (Q).E :=
    if P.proj.app _ (f p) = g p then f p else P.pick (e p.1) (e p.2)
  have hF (p) : P.proj.app (algebraMap ℚ ℂ) (F p) = g p := by
    dsimp only [F]; split
    · assumption
    · simp [g]
  have eqf : f =ᶠ[𝓝 0] F := h.mono fun p hp ↦ (_root_.ite_eq_left hp).symm
  exact ⟨F, hf.congr eqf, fun p ↦ congrArg Prod.fst (hF p), fun p ↦ congrArg Prod.snd (hF p),
    eqf.self_of_nhds.symm.trans f0⟩

lemma exists_seed : Nonempty (Seed P) := by
  obtain ⟨f,hf,f₁,f₂,f0⟩ := exists_raw P
  let a (x) := (Q).ratio ((Q).v.zero (e x)) (f (x,0))
  let b (y) := (Q).ratio ((Q).h.zero (e y)) (f (0,y))
  have ha : AnalyticAt ℂ (fun x ↦ (a x:ℂ)) 0 :=
    Plot.ratio (Plot.vzero _) (hf.sub (analyticAt_id.prod analyticAt_const))
      (by simp [f₁]) (by simp [f₂])
  have hb : AnalyticAt ℂ (fun y ↦ (b y:ℂ)) 0 :=
    Plot.ratio (Plot.hzero _) (hf.sub (analyticAt_const.prod analyticAt_id))
      (by simp [f₁]) (by simp [f₂])
  change f (0,0) = _ at f0
  have a0 : a 0 = 1 := by simp [a,f0,(Q).zero_eq]
  have b0 : b 0 = 1 := by simp [b,f0]
  refine ⟨⟨fun x y ↦ (a x * b y) • f (x,y), by simp [f₁], by simp [f₂], ?_, ?_, ?_⟩⟩
  · simp [a0,b,f₁,f₂]
  · simp [b0,a,f₁,f₂]
  · apply hf.smul
    exact (ha.comp_of_eq analyticAt_fst rfl).mul (hb.comp_of_eq analyticAt_snd rfl)

namespace Seed

variable {P} (S : Seed P)

def flip : Seed P.flip :=
  ⟨fun x y ↦ S.f y x, fun x y ↦ S.snd y x, fun x y ↦ S.fst y x, S.vzero, S.hzero,
    S.hol.sub (analyticAt_snd.prod analyticAt_fst)⟩

def defect (p : D × D × D) :=
  (Q).ratio ((Q).h.add (S.f p.1 p.2.2) (S.f p.2.1 p.2.2)) (S.f (p.1+p.2.1) p.2.2)

lemma defect_spec (x y z) :
    S.defect (x,y,z) • S.f (x+y) z = (Q).h.add (S.f x z) (S.f y z) :=
  (Q).ratio_smul (by simp) (by simp)

lemma cube : IsCube S.defect where
  hol := by
    have h₁ : AnalyticAt ℂ (fun p : D × D × D ↦ p.1) 0 := analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun p : D × D × D ↦ p.2.1) 0 := analyticAt_fst.comp analyticAt_snd
    have h₃ : AnalyticAt ℂ (fun p : D × D × D ↦ p.2.2) 0 := analyticAt_snd.comp analyticAt_snd
    exact ((S.hol.sub (h₁.prod h₃)).hadd (S.hol.sub (h₂.prod h₃)) (by simp)).ratio
      (S.hol.sub ((h₁.add h₂).prod h₃)) (by simp) (by simp)
  one := by rintro x y z (rfl|rfl|rfl) <;> simp [defect]

variable (P) in
def double (x : (Q).E) : (Q).E := (Q).v.mul 2 ((Q).h.mul 2 x)

lemma double_smul (r : ℂˣ) (x : (Q).E) :
    double P (r • x) = r^4 • double P x := by
  rw [double, FrameGrid.h_mul_smul, FrameGrid.v_mul_smul, ← zpow_mul]; rfl

def Fixed := ∀ x y, S.f (x+x) (y+y) = double P (S.f x y)

lemma exists_fixed : ∃ S : Seed P, S.Fixed := by
  obtain ⟨S⟩ := exists_seed P
  obtain ⟨a,ha,ea⟩ := S.cube.solve
  obtain ⟨b,hb,eb⟩ := S.flip.cube.solve
  let c x y := a (x,x,y)^2 * b (y,y,x+x)
  have c₁ y : c 0 y = 1 := by simp [c,ha.one,hb.one]
  have c₂ x : c x 0 = 1 := by simp [c,ha.one,hb.one]
  refine ⟨⟨fun x y ↦ c x y • S.f x y, by simp, by simp, by simp [c₁], by simp [c₂], ?_⟩, ?_⟩
  · apply S.hol.smul
    exact ((ha.hol.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.prod analyticAt_snd)) rfl).pow
      2).mul (hb.hol.comp_of_eq (analyticAt_snd.prod (analyticAt_snd.prod
        (analyticAt_fst.add analyticAt_fst))) (by simp))
  intro x y
  change c _ _ • S.f _ _ = double P (c _ _ • S.f _ _)
  have ev : (Q).v.mul 2 (S.f (x+x) y) = S.flip.defect (y,y,x+x) • S.f (x+x) (y+y) := by
    rw [FrameGrid.Side.two_mul]
    exact (S.flip.defect_spec y y (x+x)).symm
  have ec : c (x+x) (y+y) = c x y^4 * (S.defect (x,x,y)^2 * S.flip.defect (y,y,x+x)) := by
    change a ((x,x,y)+(x,x,y))^2 * b ((y,y,x+x)+(y,y,x+x)) = _
    rw [ea,eb]; apply Units.ext; simp only [c,Units.val_pow_eq_pow_val,Units.val_mul]; ring
  rw [ec, double_smul, double, (Q).h.two_mul, ← S.defect_spec, (Q).v_mul_smul, ev,
    mul_smul, mul_smul]
  rfl

variable {S}

lemma Fixed.flip (h : S.Fixed) : S.flip.Fixed :=
  fun x y ↦ (h y x).trans ((Q).hmul_vmul 2 2 _).symm

lemma Fixed.hadd (h : S.Fixed) (x y z) :
    S.f (x+y) z = (Q).h.add (S.f x z) (S.f y z) := by
  rw [← S.defect_spec, S.cube.trivial, one_smul]
  rintro ⟨x,y,z⟩
  symm
  apply (Q).eq_ratio
  change _ • S.f ((x+x)+(y+y)) (z+z) =
    (Q).h.add (S.f (x+x) (z+z)) (S.f (y+y) (z+z))
  rw [add_add_add_comm,h,h,h,← double_smul,S.defect_spec]
  unfold double
  rw [(Q).h.mul_add _ (by simp), (Q).vmul_hadd _ (by simp)]

lemma Fixed.global (h : S.Fixed) (u) : Plot P (fun p : D × D ↦ S.f p.1 p.2) u := by
  let F (p : D × D) := S.f p.1 p.2
  let z := (2:ℂ)⁻¹
  have step (u) (hh : Plot P F (z • u)) : Plot P F u := by
    have ha : AnalyticAt ℂ (fun t ↦ z • t) u := analyticAt_const.smul (f := fun _ ↦ z) (z := u) analyticAt_id
    have : Plot P (fun p ↦ double P (F (z • p))) u :=
      ((hh.sub ha).app (P.hmul 2)).app (P.vmul 2)
    apply this.congr
    filter_upwards with p
    exact (h (z • p).1 (z • p).2).symm.trans
      (congrArg F (show z • p + z • p = p by rw [← add_smul]; norm_num [z]))
  have ht : Tendsto (fun n : ℕ ↦ z^n • u) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖z‖ < 1 by norm_num [z])).smul_const u
  obtain ⟨n,hn⟩ := (ht.eventually S.hol.eventually).exists
  change Plot P F (z^n • u) at hn
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ',mul_smul] at hn
    exact ih (step _ hn)

end Seed

theorem exists_split : Nonempty (Split P) := by
  obtain ⟨S,h⟩ := Seed.exists_fixed (P := P)
  exact ⟨⟨S,h.global,h.hadd,fun x y z ↦ h.flip.hadd y z x⟩⟩

/-! ### Adjustment of a real form -/

open ComplexConjugate
open Complex (I)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma complex_linear (f : E →ₗ[ℝ] ℂ) (hi : ∀ x, f (I • x) = I * f x)
    (c : ℂ) (x : E) : f (c • x) = c * f x := by
  rw [← Complex.re_add_im c, add_smul, mul_smul]
  simp only [Complex.coe_smul, map_add, map_smul, hi, Complex.real_smul]
  ring

private lemma extend_form (m : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    ∃ h : E →ₗ[ℝ] E →ₗ[ℝ] ℂ, (∀ x y, (h x y).re = m x y) ∧
      ∀ (c : ℂ) x y, h (c • x) y = c * h x y := by
  let h (x y : E) : ℂ := ⟨m x y,-m (I • x) y⟩
  let H := LinearMap.mk₂ ℝ h
    (by intros; apply Complex.ext <;> simp [h, smul_add,add_comm])
    (by intros; apply Complex.ext <;> simp [h, smul_comm I (_ : ℝ)])
    (by intros; apply Complex.ext <;> simp [h,add_comm])
    (by intros; apply Complex.ext <;> simp [h])
  refine ⟨H, fun x y ↦ rfl, fun c x y ↦ complex_linear (H.flip y) ?_ _ _⟩
  intro u
  change h (I • u) y = I * h u y
  apply Complex.ext <;> simp [h,smul_smul]

lemma decompose (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    ∃ (l : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (h : E →ₗ[ℝ] E →ₗ[ℝ] ℂ),
      (∀ x y, (l x y + h x y).re = b x y) ∧
      (∀ (c : ℂ) x y, h (c • x) y = c * h x y) ∧
      (∀ (c : ℂ) x y, conj (h x (c • y)) = c * conj (h x y)) := by
  obtain ⟨m,mre,mc⟩ := extend_form b
  let k := LinearMap.mk₂ ℝ (fun x y ↦ (m x y - I * m x (I • y))/2)
    (by intros; simp; ring)
    (by intros; simp [Complex.real_smul]; ring)
    (by intros; simp [smul_add]; ring)
    (by intros; simp [smul_comm I (_:ℝ),Complex.real_smul]; ring)
  have kc (c : ℂ) (x y) : k (c • x) y = c * k x y := by
    simp only [k,LinearMap.mk₂_apply,mc]
    ring
  let l := LinearMap.mk₂ ℂ (fun x y ↦ k x y)
    (by simp) kc (by simp)
    (fun c x y ↦ complex_linear (k x) (by
      intro y
      simp [k,smul_smul]
      linear_combination m x (I • y) / 2 * Complex.I_mul_I) c y)
  let h := m-k
  have hi x y : h x (I • y) = -I * h x y := by
    simp [h,k,smul_smul]
    linear_combination m x (I • y) / 2 * Complex.I_mul_I
  refine ⟨l,h, ?_, ?_, ?_⟩
  · simp [l,h,mre]
  · simp [h,mc,kc,mul_sub]
  · intro c x y
    refine complex_linear (Complex.conjAe.toLinearMap.comp (h x)) ?_ c y
    intro z
    change conj (h x (I • z)) = I * conj (h x z)
    simp [hi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
