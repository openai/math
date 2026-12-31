module

public import OAI.MathematicalPhysics.NewtonianGravity.GPredDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NC.Transport

/-!
# Prediction of normalized base tensors and coordinates

All the data are NC on compact subsets of the domain of centers,
provided the scales are supplied. The only issue for tensor evaluation
would be division by a width; this causes no problem at power widths.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Topology Asymptotics NC
open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore
set_option maxSynthPendingDepth 3
variable {ι : Type} {C : Ctx ι} {D : Dim}

lemma Lands.runsR {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {p : ι → E} {S} (h : Lands p C.l S) {f : E → F}
    (hf : ∀ x ∈ S, NCAt f x)
    {m} (hp : RunsR m C p) :
    RunsR m C (fun i => f (p i)) := by
  obtain ⟨_, hk, hs, ht⟩ := Lands.iff_compact.mp h
  exact NCAt.runsR_compact hk (fun x hx => hf x (hs hx)) hp ht

variable {F : Type} [FastBox F] [Coord F]

namespace NBScale.Precise
variable {s : ι → NBScale D} (h : NBScale.Precise C s)
include h

private lemma runs : RunsR .nc C (fun i => (s i).record) := h

theorem reindex {κ : Type} {T : Ctx κ} {f : κ → ι} (e : Ext C T f) :
    NBScale.Precise T (s ∘ f) :=
  h.runs.lift e

theorem runs_raw {a : ι → Alpha} (ha : RunsR .nc C a) :
    RunsR .nc C (fun i => (s i).raw (a i)) :=
  h.runs.fst.add ((h.runs.snd.fst.mul ha.fst).pair (h.runs.snd.snd.fst.smul ha.snd))

variable (v : NBScale.Valid s C.l)
include v

section
variable {p : ι → D.NB} (hp : Lands p C.l D.nbDom) (hq : RunsR .nc C p)
include hp hq

theorem runs_regular {f : NBScale D → D.NB → F}
    (hf : ∀ {t x}, Good t x → Regular t x f) :
    RunsR .nc C (fun i => f (s i) (p i)) := by
  obtain ⟨s₀, hs⟩ := v.limit
  have hl := (Lands.of_tendsto hs.record (Set.mem_singleton _)).prodMk hp
  have hf' : ∀ z ∈ {s₀.record} ×ˢ D.nbDom, NCAt (family f s₀.idx) z := by
    rintro ⟨r, x⟩ ⟨(hr : r = s₀.record), hx⟩
    rw [hr]
    exact hf (hs.good x hx)
  apply (hl.runsR hf' (h.runs.pair hq)).congr
  filter_upwards [hs.idx] with i hi
  rw [← hi]
  rfl

theorem runs_base : RunsR .nc C (fun i => (s i).base (p i)) :=
  h.runs_regular v hp hq Good.reg_base

theorem runs_par : RunsR .nc C (fun i => (s i).par (p i)) :=
  h.runs_regular v hp hq Good.reg_par

theorem runs_inputs : RunsR .nc C (fun i => (s i).inputs (p i)) :=
  h.runs_regular v hp hq Good.reg_inputs

theorem runs_sc : RunsR .nc C (fun i => (s i).sc (p i)) :=
  h.runs_regular v hp hq Good.reg_sc

theorem runs_sc_inv : RunsR .nc C (fun i => ((s i).sc (p i))⁻¹) :=
  h.runs_regular v hp hq Good.reg_scInv

-- Avoid expanding pointwise operations during defeq
attribute [local irreducible] HAdd.hAdd HSMul.hSMul

theorem runs_tensor (hell : (fun i => (s i).ell⁻¹) =O[C.l] (fun i => scaleL (C.n i))) :
    RunsR .nc C (fun i => (s i).tensor (p i)) := by
  have hm : NC.Moderate C (fun i => (s i).ell⁻¹) := by
    obtain ⟨c, hc⟩ := isBigO_iff.mp hell
    refine ((NC.Moderate.const c).mul (.two_pow NC.IsPoly.self)
      (.of_forall fun i => (scaleL.pos (C.n i)).le)).mono ?_
    filter_upwards [hc] with i hi
    rw [Real.norm_of_nonneg (scaleL.pos _).le] at hi
    exact (le_abs_self _).trans hi
  have hg := Guarded.of_inv (v.pos.mono fun _ h => h.ell) hm
  have he := h.runs.snd.fst.real_inv (hg.mono (.of_forall fun _ => le_abs_self _))
  apply ((h.runs_regular v hp hq Good.reg_thick).add
    (he.smul (h.runs_regular v hp hq Good.reg_thin))).congr
  exact ((hp.tendsto_local tendsto_id).eventually v.good).mono
    fun _ hi => (tensor_sum hi.inputs).symm

end

omit v in
private lemma predict {a : NGerm D C.l F} {f} (ha : a.Rep f)
    (hf : ∀ t : GermTrial C D.nbDom,
      Precise t.T (s ∘ t.i) → RunsR .nc t.T (fun i => f (t.i i) (t.x i))) (r b : ℝ) :
    GPred C r b a := by
  intro t
  have he := (t.lands.tendsto_local t.tends).eventually ha.rep_eq
  exact ((hf t (h.reindex t.ext)).approx b).up.congr (EventuallyEq.symm he)

theorem sc (r b : ℝ) : GPred C r b v.sc :=
  h.predict v.sc_rep (fun t hr => hr.runs_sc (v.reindex t.tends) t.lands t.arg) r b

theorem scInv (r b : ℝ) : GPred C r b v.scInv :=
  h.predict v.scInv_rep (fun t hr => hr.runs_sc_inv (v.reindex t.tends) t.lands t.arg) r b

theorem tensor (hell : (fun i => (s i).ell⁻¹) =O[C.l] (fun i => scaleL (C.n i))) (r b : ℝ) :
    GPred C r b v.tensor.tensor :=
  h.predict v.tensor_rep (fun t hr =>
    hr.runs_tensor (v.reindex t.tends) t.lands t.arg (hell.comp_tendsto t.tends)) r b

end NBScale.Precise

theorem Setup.nb_precise (S : Setup D) (k : Knobs) {j : ℝ}
    (hj : ∃ q : ℚ, j = q)
    {s : ι → Setting D} (hs : Runs .nc C s) :
    NBScale.Precise C (fun i => S.nb j k (C.n i) (s i)) := by
  obtain ⟨q, rfl⟩ := hj
  have hj : RunsR .nc C (fun _ => (q : ℝ)) := by nc
  have h₁ := (Setting.runsQ_mass_fst k hs Runs.n NC.IsPoly.self).runsR
  have h₂ := (Setting.runsQ_mass_snd k hs Runs.n NC.IsPoly.self).runsR
  have hL : RunsR .nc C (fun i => scaleL (C.n i)) := by unfold scaleL; nc
  have hX : RunsR .nc C (fun i => k.X (C.n i)) :=
    hL.rpow_const ((Guarded.const one_pos).mono (.of_forall fun _ => scaleL.one_le _))
      ((k.runsQ_lo 1000).runsR)
  have hg := (Guarded.const (C := C) one_pos).mono
    (.of_forall fun i => k.one_le_X (C.n i))
  have hE := hX.rpow_const hg (y := -1.001) (by nc)
  have hM := hX.rpow_const hg (y := -1.00101) (by nc)
  have hQ := hX.rpow_const hg (y := -10) (by nc)
  exact (hj.pair (h₁.pair h₂)).pair (hE.pair (hM.pair hQ))

end OAI.MathematicalPhysics.NewtonianGravity.Three
