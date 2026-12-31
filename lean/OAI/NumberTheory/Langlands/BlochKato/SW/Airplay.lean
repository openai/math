module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Spine
public import OAI.NumberTheory.Langlands.BlochKato.SW.Perform
public import OAI.Probability.Langlands.Cov.TangentAPI
import OAI.NumberTheory.Langlands.BlochKato.SW.Extract
import OAI.NumberTheory.Langlands.BlochKato.SW.Spindle
import OAI.NumberTheory.Langlands.BlochKato.SW.TwinCosts
import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated.Tangent

/-!
# Running the programs

Ready broadcasts at width. Power via calibration. This ends
the model leg of the argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
  {r : Roll K} {R : Theater B.C r} {d : Drum T} {f : ∀ k, T → Age (B.C.G k)} {L : ℝ} {ρ : ℕ → ℝ}
  {F : Env H W R}

def Drum.bound (d : Drum T) (n) := max (d.weight n false) (d.weight n true)

def lineup (d : Drum T) {k : ℕ} (A : Show B (R k) T) (j) :=
  charge A j + d.weight n j

namespace Env.Sound
variable (h : F.Sound)
include h

lemma ready (fit : d.Fits H r f) {i : W.I} {A : Show B (W.engine R i) T}
    (m : Broadcast H d A)
    (v : UnitSpeed B (W.engine R i).X (W.k i))
    {ε} (he : 0 < ε) (le : ε ≤ 1) :
    Ready (W.engine R i) A.plan (F.center i 0) ε H.t⁻¹ (bulk n)
      (d.bound n) (d.pay n) (lineup d A) (d.feeCap n) where
  sound := (h.fine i).toSound
  split := (h.fine i).split
  rate := v.voice
  valid := m.valid
  passive := m.passive
  coerce := m.guard ε he le
  pay := m.cost
  error _ l j :=
    (m.error h.hall (h.core i) v l fit j).trans (by cases j; exact le_max_left ..; exact le_max_right ..)
  cap _ l := m.capacity h.hall (h.core i) v l fit
  swaps _ l :=
    ⟨_, (h.stable i).swaps,
      fun c j => (m.swap_cost h.hall (h.core i) v l fit c j).le⟩

end Env.Sound

namespace Env.Sound

open Probability.Langlands

variable (h : F.Sound)
include h

lemma thermal (b : ℝ) :
    Tendsto (fun i => dist (warm (F.center i 0) b) (F.center i (b • 1))) W.U.f (𝓝 0) := by
  have e := h.calibrated.weighs.thermal H.panel.stack (F.point 0) b
  unfold Env.center
  rw [show F.point (b • 1) = Cov.scale (-b) (F.point 0) by
    rw [Env.point,Env.point,Cov.scale_smul,← Cov.exp_add_one,neg_smul,neg_zero,zero_add]]
  exact e

lemma programs_of_rig (fit : d.Fits H r f) (tangent : TangentLaw (ReelIx n T))
    (A : Rig W R T) (m : ∀ᶠ i in W.U.f, Broadcast H d (A i)) :
    F.Programs d := by
  have co (j) : ∃ x ≤ d.total H j, Tendsto (fun i => lineup d (A i) j) W.U.f (𝓝 x) := by
    have b : ∀ᶠ i in W.U.f, lineup d (A i) j ∈ Set.Icc (d.weight n j) (d.total H j) := by
      filter_upwards [m] with i hi
      rw [lineup,Drum.total,add_comm (charge ..)]
      exact ⟨le_add_of_nonneg_right (hi.charge j).1, add_le_add le_rfl (hi.charge j).2⟩
    obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (W.U.ultra.map (fun i => lineup d (A i) j)) b
    exact ⟨x,hx.2,ht⟩
  choose M total ht using co
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α:=ℝ))] with ε he
  exact ⟨A,M, ⟨f,fit⟩, total, m.mono (fun _ hi => hi.notated),
    d.bound n, ⟨W.k,h.calibrated.wide⟩, (inv_pos.mpr h.hall.pos).le, he.1,
    ⟨_,ht,(m.and h.speed).mono fun _ hi => h.ready fit hi.1 hi.2 he.1 he.2⟩,
    (fun _ => ⟨h.calibrated.metric_frame tangent H.panel.stack F.frame,
      fun x => h.calibrated.quiet H.panel.stack (F.point x)⟩),
    h.thermal⟩

lemma programs [Engine.PrefixAPI] [EmitAdds]
    (tangent : TangentLaw (ReelIx n T))
    (pe : ∀ k, (R k).Permit B.enc ρ)
    (split : ∀ k, (R k).SplitOK)
    (st : Stock H r (ρ B.d) d f L) :
    F.Programs d := by
  have z : ∀ᶠ i in W.U.f, ∃ A : Show B (W.engine R i) T, Broadcast H d A := by
    filter_upwards [h.calibrated.wide.eventually (eventually_ge_atTop 1), h.speed] with i hk v
    exact st.broadcast h.sw hk (h.fine i).toWorks (split _) v (pe _)
  let : ∀ i, Nonempty (Show B (W.engine R i) T) := fun _ => ⟨0⟩
  obtain ⟨A,m⟩ := W.U.eventually_exists.mp z
  exact h.programs_of_rig st.fits tangent A m

end Env.Sound

theorem modelLaw [Engine.PrefixAPI] [EmitAdds]
    (tangent : ∀ (M : Type) [Fintype M] [DecidableEq M], TangentLaw M) :
    ModelLaw := by
  intro _ _ _ _ _ _ _ _ _ _ pe split _ _ _ _ _ _ _ _ h st
  exact h.programs (tangent _) pe split st

end OAI.NumberTheory.Langlands.BlochKato.SW
