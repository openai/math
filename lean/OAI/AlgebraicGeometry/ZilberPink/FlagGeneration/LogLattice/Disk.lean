module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Growth

/-!
# Extension from upper half-plane to disk, in q-coordinate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Regular in q with this value. -/
def Reg (f : ℂ → E) (a : E) : Prop :=
  ∃ g : ℂ → E, AnalyticAt ℂ g 0 ∧ g 0 = a ∧ f =ᶠ[high] g ∘ q

def Ext (f : ℂ → E) := ∃ a, Reg f a

namespace Reg

variable {f f' : ℂ → E} {a a' : E}

lemma ext (h : Reg f a) : Ext f := ⟨_,h⟩

lemma congr (h : Reg f a) (e : f =ᶠ[high] f') : Reg f' a := by
  obtain ⟨g,h,r,t⟩ := h
  exact ⟨g,h,r,e.symm.trans t⟩

lemma tends (h : Reg f a) : Tendsto f high (𝓝 a) := by
  obtain ⟨g,h,rfl,t⟩ := h
  exact (h.continuousAt.tendsto.comp qzero).congr' t.symm

lemma unique (h : Reg f a) (h' : Reg f a') : a = a' :=
  tendsto_nhds_unique h.tends h'.tends

lemma const (a : E) : Reg (fun _ => a) a :=
  ⟨_, analyticAt_const, rfl, .of_forall fun _ => rfl⟩

lemma param : Reg q 0 := ⟨id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩

lemma map (h : Reg f a) {u : E → F} (hu : AnalyticAt ℂ u a) :
    Reg (fun z => u (f z)) (u a) := by
  obtain ⟨g,h,rfl,t⟩ := h
  exact ⟨_,hu.comp h,rfl,t.fun_comp u⟩

lemma prod {g : ℂ → F} {b : F} (h : Reg f a) (k : Reg g b) :
    Reg (fun z => (f z, g z)) (a,b) := by
  obtain ⟨_,h,rfl,t⟩ := h
  obtain ⟨_,k,rfl,u⟩ := k
  exact ⟨_,h.prod k,rfl,(t.and u).mono fun _ e => Prod.ext e.1 e.2⟩

lemma add (h : Reg f a) (k : Reg f' a') :
    Reg (fun z => f z + f' z) (a+a') :=
  (h.prod k).map (analyticAt_fst.add analyticAt_snd)

lemma sub (h : Reg f a) (k : Reg f' a') :
    Reg (fun z => f z - f' z) (a-a') :=
  (h.prod k).map (analyticAt_fst.sub analyticAt_snd)

lemma smul {u : ℂ → ℂ} {b : ℂ} (h : Reg u b) (k : Reg f a) :
    Reg (fun z => u z • f z) (b • a) :=
  (h.prod k).map (analyticAt_fst.smul analyticAt_snd)

lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℂ R]
    {u v : ℂ → R} {x y : R} (h : Reg u x) (k : Reg v y) :
    Reg (fun z => u z * v z) (x * y) :=
  (h.prod k).map (analyticAt_fst.mul analyticAt_snd)

/-- Dividing out the parameter if the value vanishes. -/
lemma cancel (h : Reg (fun z => q z • f z) 0) : Ext f := by
  obtain ⟨g,⟨p,h⟩,hg,e⟩ := h
  refine ⟨_,dslope g 0,⟨_, h.has_fpower_series_dslope_fslope⟩,rfl,?_⟩
  filter_upwards [e] with z ez
  apply smul_right_injective _ (q_ne z)
  simpa [ez,hg] using (sub_smul_dslope g 0 (q z)).symm

lemma deriv [CompleteSpace E] (h : Reg f a) :
    (∀ᶠ z in high, DifferentiableAt ℂ f z) ∧ Reg (_root_.deriv f) 0 := by
  obtain ⟨g,hg,_,e⟩ := h
  let b := 2 * (Real.pi : ℂ) * Complex.I
  have d : ∀ᶠ z in high, HasDerivAt f ((b * q z) • _root_.deriv g (q z)) z := by
    filter_upwards [high_nhds e, qzero.eventually hg.eventually_analyticAt] with z e h
    refine (h.differentiableAt.hasDerivAt.scomp z (show HasDerivAt q (b * q z) z from ?_)
      ).congr_of_eventuallyEq e
    rw [show q = _ from funext q_eq_exp, mul_comm b]
    simpa using ((hasDerivAt_id' z).const_mul b).cexp
  exact ⟨d.mono fun _ h => h.differentiableAt, _,
    (analyticAt_const.mul analyticAt_id).smul hg.deriv, by simp, d.mono fun _ h => h.deriv⟩

end Reg

namespace Ext

variable {f : ℂ → E}

lemma cong {g : ℂ → E} (h : Ext f) (e : f =ᶠ[high] g) : Ext g :=
  h.imp fun _ r => r.congr e

lemma smul {u : ℂ → ℂ} (hu : Ext u) (h : Ext f) :
    Ext (fun z => u z • f z) :=
  (hu.choose_spec.smul h.choose_spec).ext

lemma recover (N : ℕ) (h : Ext (fun z => q z ^ N • f z))
    (v : Tendsto (fun z => q z • f z) imray (𝓝 0)) :
    Ext f := by
  have : imray.NeBot := by unfold imray; infer_instance
  induction N with
  | zero => simpa using h
  | succ N ih =>
    obtain ⟨a,h⟩ := h
    have t : Tendsto (fun z => q z ^ (N+1) • f z) imray (𝓝 0) := by
      simpa only [smul_smul, ← pow_succ, smul_zero] using
        ((qzero.mono_left imray_le_high).pow N).smul v
    obtain rfl := tendsto_nhds_unique (h.tends.mono_left imray_le_high) t
    exact ih (Reg.cancel (by simpa only [smul_smul, ← pow_succ'] using h))

end Ext
