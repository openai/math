module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Parcel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

@[internal] def Batch.stage (x : Batch a) : Stage z := ★(x.ctx)

/-- Small arity, active tokens. -/
abbrev Batch.Ready (x : Batch a) := x.stage.Sound

namespace Plan
open FiniteEnum

@[legal] theorem legal_foot : Legal (@Plan.foot z) := by unfold foot; legal

section

@[internal] def srcRaw (s : Foot z) : z.shapes := ★(Parcel.src s)
@[internal] def testRaw (g : Guard (abc z)) : z.shapes := ★(Parcel.testSrc g)

theorem active_src {s} (h : (stock z).Fits s) : z.Active (srcRaw s) := by
  have := h.1
  let w := opack fun i => rawShape (Key.tag (atIdx s i))
  rw [show srcRaw s = z.pi₀ w from by standardize; rw [dite_eq_left (by infer_instance)]]
  apply z.pi_active
  intro i; unfold w; rw [opack_apply (by legal)]
  exact (h.2 _ (mem ..)).1.1

theorem active_test {g} (h : (stock z).Ok g) : z.Active (testRaw g) := by
  have := h.1
  let w := opack fun i => targetShape (Claim.target (atIdx g i))
  rw [show testRaw g = z.pi₀ w from by standardize; rw [dite_eq_left (by infer_instance)]]
  apply z.pi_active
  intro i; unfold w; rw [opack_apply (by legal)]
  exact (h.2 _ (mem ..)).1.1

end

variable (E : Plan a)

abbrev input : z.sig.Wire := ⟨_,active_src E.fits_foot⟩
abbrev query : z.sig.Wire := ⟨_,active_test E.ok⟩

@[internal] def load : Batch E.input := ★[s := E.foot](Parcel.load s)
@[internal] def probe : z.sig.Arr E.input E.query :=
  ★[s := E.foot, g := E.g](Parcel.testMap s g)
@[internal] def read : z.sig.Arr E.input a :=
  ★[s := E.foot, x := E.x](Parcel.dataMap s x)

@[legal] theorem legal_input : Legal (@input z) := by legal
@[legal] theorem legal_query : Legal (@query z) := by legal
@[legal] theorem legal_load : Legal (@load z) := by legal
@[legal] theorem legal_probe : Legal (@probe z) := by legal
@[legal] theorem legal_read : Legal (@read z) := by legal

theorem ready_load : E.load.Ready :=
  (free_rack Oracle.master (cold z) E.foot E.fits_foot).ok.1.sound.project (by
    standardize; exact ⟨_,.of_reindex (Parcel.view _)⟩)

/-- Cold depiction of arbitrary plan: batch on product wire,
test wiring `probe`, output wiring `read`. -/
theorem depicts (ω : Oracle.Eye) :
    Depicts ω (((E.load.scene (cold z)).ker E.probe).map E.read) E := by
  refine ⟨_,_,free_rack ω _ _ E.fits_foot,?_⟩
  unfold shoot
  standardize
  exact Parcel.represent ..
