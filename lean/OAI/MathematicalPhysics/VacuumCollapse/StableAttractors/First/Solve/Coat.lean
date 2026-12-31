module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.SolveCoat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.PrincipalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Normalized -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Scaling and continuity of the positivity target

Two tools for reducing strict positivity to a compact belt, and
then making stable coat selections.

* `target_scale`: transport metric and coat by base dilation.
* `target_homo`: under the prescribed coat homogeneities, target
  has frequency degree `2*s`.

Both follow from scale covariance of sheet products (simultaneous
base and frequency dilations), even under totalized derivatives.

* `target_cv`: CvJet continuity of target at nonzero base, for
  second-order jets and lift values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Coat

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive

open scoped Matrix.Norms.Elementwise

@[expose] def scale (t : ℝ) (p : Coat) : Coat :=
  (fun z => p.b (t • z.1, z.2), fun z => p.lift (t • z.1, z.2), fun s z => p.S s (t • z.1, z.2))

-- begin internal

section
open Normalized Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma atx_scale (f : Met) {u : ℝ} (hu : 0 < u) (x : X 4) :
    Tay.atx (Gear.scale u f) x = Tay.atx f (u • x) :=
  Tay.atx_dilate' hu

private def D (u v : ℝ) (z : Loc) : Loc := (u • z.1, v • z.2)

variable {u v c : ℝ} {z : Loc} {f g : Loc → E}

private lemma nkD (hu : 0 < u) (hv : 0 < v)
    (h : ∀ᶠ w in 𝓝 z, f (D u v w) = c • g w) (i) :
    nk i f (D u v z) = (v⁻¹*c) • nk i g z := by
  have eq : D u v (dk i) = v • dk i := by simp [D, dk]
  rw [nk_eq, nk_eq, mul_smul, eq_inv_smul_iff₀ hv.ne', ← map_smul, ← eq]
  exact fderiv_rescale_prod hu.ne' hv.ne' h (dk i)

private lemma angD (hu : 0 < u) (x : X 4) (i) :
    (u • x) i / len (u • x) = x i / len x := by
  simp [abs_of_pos hu, mul_div_mul_left _ _ hu.ne']

private lemma nxD (hu : 0 < u) (hv : 0 < v)
    (h : ∀ᶠ w in 𝓝 z, f (D u v w) = c • g w) (i) :
    nx i f (D u v z) = c • nx i g z := by
  have eq : dx (D u v z) i = D u v (dx z i) := by
    dsimp only [D, dx, n]
    rw [angD hu, len_smul, abs_of_pos hu, mul_smul, smul_comm v]
  rw [nx_eq, nx_eq, eq]
  exact fderiv_rescale_prod hu.ne' hv.ne' h (dx z i)

private lemma nkxD (hu : 0 < u) (hv : 0 < v)
    (h : ∀ᶠ w in 𝓝 z, f (D u v w) = c • g w) (i) :
    nk i (nx i f) (D u v z) = (v⁻¹*c) • nk i (nx i g) z :=
  nkD hu hv (h.eventually_nhds.mono fun _ hw => nxD hu hv hw i) i

-- How a sheet scales at a point, under both dilation actions.
-- Weight v⁻¹ c: v stretches frequency, c total factor for principal.

private lemma extendSub {w t : Sheet} {A B : Staff}
    (h : w = Sheet.weight v⁻¹ c t) (e : A = (v⁻¹*c) • B) :
    w + Sheet.sub A = Sheet.weight v⁻¹ c (t + Sheet.sub B) := by
  rw [Sheet.weight_add, Sheet.weight_subSheet, e, h]

private lemma scalarD (hu : 0 < u) (hv : 0 < v) {f g : Loc → ℂ}
    (h : ∀ᶠ w in 𝓝 z, f (D u v w) = c • g w) :
    scalar f (D u v z) = Sheet.weight v⁻¹ c (scalar g z) := by
  simp only [Sheet.weight, Sheet.a, Sheet.dx, Sheet.dk, Sheet.q, scalar, h.self_of_nhds,
    nxD hu hv h, nkD hu hv h, nkxD hu hv h, ← Finset.smul_sum, mul_smul_comm, smul_assoc,
    Pi.smul_def]

private lemma leftD (hu : 0 < u) (hv : 0 < v) {f g : Loc → Staff}
    (h : ∀ᶠ w in 𝓝 z, f (D u v w) = c • g w) :
    left f (D u v z) = Sheet.weight v⁻¹ c (left g z) := by
  simp only [Sheet.weight, Sheet.a, Sheet.dx, Sheet.dk, Sheet.q, left, h.self_of_nhds,
    nxD hu hv h, nkD hu hv h, nkxD hu hv h, ← Finset.smul_sum, Pi.smul_def,
    smul_comm _ (v⁻¹*c)]

private lemma targetD (hu : 0 < u) (hv : 0 < v) (bg g : Met) (p p' : Coat) (s : ℝ)
    (hb : ∀ᶠ w in 𝓝 z, p.b (D u v w) = v⁻¹ * p'.b w)
    (hl : p.lift (D u v z) = (v^2)⁻¹ • p'.lift z)
    (hS : ∀ᶠ w in 𝓝 z, p.S s (D u v w) = c * p'.S s w) :
    p.target bg g s (D u v z) = c • p'.target (Gear.scale u bg) (Gear.scale u g) s z := by
  have M : p.msheet (D u v z) = Sheet.weight v⁻¹ v⁻¹ (p'.msheet z) := by
    refine extendSub (scalarD hu hv ?_) ?_
    · filter_upwards [hb] with w hw
      dsimp only [a]; rw [hw]; dsimp only [D]; rw [angD hu]
      rw [Complex.real_smul]; push_cast
      ring
    · rwa [← sq, inv_pow]
  have L : linSheet bg g (D u v z) =
      Sheet.weight v⁻¹ (v^2) (linSheet (Gear.scale u bg) (Gear.scale u g) z) := by
    refine extendSub (leftD hu hv ?_) ?_
    · exact Eventually.of_forall fun w => principal_homo ..
    · rw [show v⁻¹ * v^2 = v by field_simp]
      simp only [leftSub, D, atx_scale _ hu, Pi.smul_apply, smul_eq_mul, mul_smul,
        ← Finset.smul_sum]
      exact smul_comm ..
  have W : scalar (fun w => p.S s w) (D u v z) =
      Sheet.weight v⁻¹ c (scalar (fun w => p'.S s w) z) :=
    scalarD hu hv (hS.mono fun w hw => by rw [hw, Complex.ofReal_mul, Complex.real_smul])
  have V : Sheet.vol z.1 = Sheet.vol (D u v z).1 := by
    simp only [Sheet.vol, D, mul_div_assoc, angD hu]
  dsimp only [target]
  rw [W, L, M, ← Sheet.weight_hash, ← Sheet.weight_test _ _ _ V]
  change (v⁻¹ * _) • _ = _
  rw [show v⁻¹ * (c * (v^2 * v⁻¹)) = c by field_simp]

end

-- end internal

theorem target_scale (p : Coat) (bg g : Met) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (z : Loc) :
    (scale t p).target (Gear.scale t bg) (Gear.scale t g) s z =
      p.target bg g s (t • z.1, z.2) := /-impl-/ by
  symm
  simpa only [D, one_smul] using
    targetD (c := 1) (z := z) ht zero_lt_one bg g p (p.scale t) s
      (.of_forall fun w => by simp [D, scale, b])
      (by simp [D, scale, lift]) (.of_forall fun w => by simp [D, scale, S])

theorem target_homo (p : Coat) (bg g : Met) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (hb : ∀ z ∈ phase, p.b (z.1, t • z.2) = t⁻¹ * p.b z)
    (hl : ∀ z ∈ phase, p.lift (z.1, t • z.2) = (t^2)⁻¹ • p.lift z)
    (hS : ∀ z ∈ phase, p.S s (z.1, t • z.2) = t ^ (2*s) * p.S s z)
    {z} (hz : z ∈ phase) :
    p.target bg g s (z.1, t • z.2) = t ^ (2*s) • p.target bg g s z := /-impl-/ by
  have e := isOpen_phase.eventually_mem hz
  have one (g : Met) : Gear.scale 1 g = g := by
    funext x; change g (1 • x) = g x; rw [one_smul]
  simpa only [D, one_smul, one] using
    targetD (c := t ^ (2*s)) zero_lt_one ht bg g p p s
      (e.mono fun w hw => by simpa only [D, one_smul] using hb w hw)
      (by simpa only [D, one_smul] using hl z hz)
      (e.mono fun w hw => by simpa only [D, one_smul] using hS w hw)

theorem Style.target_homo {css k I p} (h : Style css k I p)
    (bg g : Met) {s : ℝ} (hs : s ∈ I) {t : ℝ} (ht : 0 < t)
    {z} (hz : z ∈ phase) :
    p.target bg g s (z.1, t • z.2) = t ^ (2*s) • p.target bg g s z := /-impl-/ by
  refine Coat.target_homo p bg g s ht (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => (h.S_reg s hs).homo z hz t ht) hz
  · simpa [Real.rpow_neg ht.le] using h.b_reg.homo z hz t ht
  · simpa [Real.rpow_neg ht.le] using h.lift_reg.homo z hz t ht

-- begin internal

section

variable {z : ℋ Loc} {z₀ : Loc}
variable (hz : Cv z z₀) (hx : z₀.1 ≠ 0)
include hz hx

private lemma ang_cv (k : ℕ∞) (i : Fin 4) :
    CvJet k (fun w => w.1 i / len w.1) z (fun w => w.1 i / len w.1) z₀ :=
  .fixed (by have := len_ne_zero.mpr hx; unfold CAt; fun_prop) hz

private lemma cv_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℋ (Loc → E)} {p₀ : Loc → E} (hp : CvJet 2 p z p₀ z₀) :
    (∀ i, Cv (nx i p z) (nx i p₀ z₀)) ∧ (∀ i, Cv (nk i p z) (nk i p₀ z₀)) ∧
    Cv (∑ i, nk i (nx i p) z) (∑ i, nk i (nx i p₀) z₀) := by
  have id := CvJet.id (k := 1) hz
  have a i := hp.pd (l := 1) i le_rfl
  have d i : CvJet 1 (nx i p) z (nx i p₀) z₀ :=
    .add ((id.fst.smooth (contDiffAt_len hx)).smul (a _))
      ((ang_cv hz hx 1 i).smul (.sum _ fun j _ => (id.snd.apply j).smul (a _)))
  exact ⟨fun i => (d i).val, fun i => (a _).val,
    tendsto_finsetSum _ fun i _ => ((d i).pd (l := 0) _ (by simp)).val⟩

private lemma scalar_cv {p : ℋ (Loc → ℂ)} {p₀ : Loc → ℂ} (hp : CvJet 2 p z p₀ z₀) :
    Cv (scalar p z) (scalar p₀ z₀) := by
  obtain ⟨x, k, m⟩ := cv_base hz hx hp
  exact (hp.val.smul cv_const).prodMk_nhds
    ((tendsto_pi_nhds.mpr fun i => (x i).smul cv_const).prodMk_nhds
    ((tendsto_pi_nhds.mpr fun i => (k i).smul cv_const).prodMk_nhds
      ((cv_const.mul m).smul cv_const)))

private lemma atx_cv {g : ℋ Met} {g₀ : Met} (hg : CvJet 2 g z.1 g₀ z₀.1) :
    Cv (Tay.atx g z.1) (Tay.atx g₀ z₀.1) := by
  refine tendsto_pi_nhds.mpr fun s => ?_
  have h := hg.cv s.1.word (Tay.len_word _)
  have r := Cv.post (hz.post continuousAt_fst) (contDiffAt_len (n := 1) hx).continuousAt
  exact (r.pow (Tay.deg s)).smul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h s.2.1) s.2.2)

omit hz hx in
private lemma sub_cv {A : ℋ Staff} {A₀ : Staff} (h : Cv A A₀) :
    Cv (Sheet.sub A) (Sheet.sub A₀) := h.post (by unfold Sheet.sub; fun_prop)

private lemma lin_cv {bg g : ℋ Met} {bg₀ g₀ : Met}
    (hg₀ : Temporal (g₀ z₀.1)) (hb₀ : Temporal (bg₀ z₀.1))
    (hg : CvJet 2 g z.1 g₀ z₀.1)
    (hb : CvJet 2 bg z.1 bg₀ z₀.1) :
    Cv (linSheet bg g z) (linSheet bg₀ g₀ z₀) := by
  have id := CvJet.id (k := 2) hz
  have P := ((hg.comp id.fst).prodMk id.snd).smooth
    ((principal_smooth _ hg₀).lower le_top)
  obtain ⟨x, k, m⟩ := cv_base hz hx P
  unfold linSheet
  refine Filter.Tendsto.add (P.val.prodMk_nhds
    ((tendsto_pi_nhds.mpr x).prodMk_nhds
      ((tendsto_pi_nhds.mpr k).prodMk_nhds (cv_const.smul m)))) (sub_cv ?_)
  have det {g : Met} (h : Temporal (g z₀.1)) : (Tay.met (Tay.atx g z₀.1)).det ≠ 0 := by
    rw [Tay.atx, Tay.met_jet h.lorentz.isMetric.symm]
    exact h.lorentz.isMetric.det
  have L := Cv.post ((atx_cv hz hx hb).prodMk_nhds (atx_cv hz hx hg))
    ((Tay.l_smooth (det hb₀) (det hg₀)).continuousAt)
  unfold leftSub
  refine cv_const.smul (tendsto_finsetSum _ fun i _ => ((id.snd.apply i).val.smul ?_))
  exact L.post (f := fun p => row p (.one i))
    (by apply Continuous.continuousAt; unfold row; fun_prop)

omit hz hx in
private lemma hash_cv {w t : ℋ Sheet} {w₀ t₀ : Sheet} (h : Cv w w₀) (e : Cv t t₀) :
    Cv (w.hash t) (w₀.hash t₀) :=
  Cv.post (h.prodMk_nhds e) (f := Function.uncurry Sheet.hash)
    (by unfold Function.uncurry Sheet.hash Sheet.a Sheet.dx Sheet.dk Sheet.q; fun_prop)

private lemma vol_cv : Cv (Sheet.vol z.1) (Sheet.vol z₀.1) :=
  hz.post (f := fun z => Sheet.vol z.1) (by
    have := len_ne_zero.mpr hx
    unfold Sheet.vol; fun_prop)

end

-- end internal

theorem target_cv {pb : ℋ Coat} {bg g : ℋ Met} {z : ℋ Loc}
    {pb₀ : Coat} {bg₀ g₀ : Met} {z₀ : Loc} (s : ℝ)
    (hz : Cv z z₀) (hx : z₀.1 ≠ 0) (hg₀ : Temporal (g₀ z₀.1)) (hb₀ : Temporal (bg₀ z₀.1))
    (hg : CvJet 2 g z.1 g₀ z₀.1)
    (hb : CvJet 2 bg z.1 bg₀ z₀.1)
    (hpb : CvJet 2 pb.b z pb₀.b z₀)
    (hl : Cv (pb.lift z) (pb₀.lift z₀))
    (hS : CvJet 2 (pb.S s) z (pb₀.S s) z₀) :
    Cv (pb.target bg g s z) (pb₀.target bg₀ g₀ s z₀) := /-impl-/ by
  have M : Cv (pb.msheet z) (pb₀.msheet z₀) :=
    (scalar_cv hz hx (.mul (.const cv_const)
      (((ang_cv hz hx 2 0).mul hpb).clm Complex.ofRealCLM))).add (sub_cv hl)
  exact (hash_cv (scalar_cv hz hx (hS.clm Complex.ofRealCLM)).star
    (hash_cv (vol_cv hz hx) (hash_cv (lin_cv hz hx hg₀ hb₀ hg hb) M))).post
      (f := Sheet.q) (by unfold Sheet.q; fun_prop)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Coat
