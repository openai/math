module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.LaurentFlags

/-!
# Frame characterization of represented flags

Via valuation ring frames from `FormalFlags.IntegralFrames`.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Function Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open scoped PowerSeries

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L]

namespace Loop

variable (d : Loop K R L)

open scoped LaurentSeries

variable [IsDomain R] [CharZero L]
variable {i j : Type} [Fintype i] [Fintype j]

variable [DecidableEq i]

/-- A regular frame over the representable power series, giving
a Laurent flag and specializing to a frame over the loop ring R. -/
def FrameExists (F : ModuleFlag K⸨X⸩ i) (a : i → ℤ) (X : Matrix i i R) : Prop :=
  ∃ M : GL i d.shelf,
    F = framed ((M.val.map d.includePS).map (algebraMap _ _)) a ∧
    M.val.map d.run = X

lemma showcase {M : Matrix i i K⟦X⟧} {X : Matrix i i R}
    (h : ∀ r s, d.Rep (M r s) (X r s))
    (hm : IsUnit M) (a : i → ℤ) :
    d.FrameExists (framed (M.map (algebraMap _ _)) a) a X := by
  let W : Matrix i i d.shelf := .of fun r s => ⟨_, _, h r s⟩
  have he : W.map d.includePS = M := rfl
  have hu : IsUnit W := by
    rw [isUnit_iff_isUnit_det] at hm ⊢
    have hh : IsUnit (d.includePS W.det) := by
      rw [RingHom.map_det]
      change IsUnit (W.map d.includePS).det
      rwa [he]
    obtain ⟨z,hz,e⟩ := d.shelf_unit W.det.property
      (PowerSeries.isUnit_iff_constantCoeff.mp hh).ne_zero
    exact isUnit_iff_exists_inv.mpr ⟨⟨z,hz⟩, Subtype.ext e⟩

  exact ⟨hu.unit, rfl, Matrix.ext fun r s => (d.run_spec (W r s)).unique (h r s)⟩

omit [DecidableEq i] in
private lemma scale_shelf (M : Matrix i i d.shelf) (a : i → ℤ) :
    (framed (M.map d.inj) a).vecScale d.formal =
      framed ((M.map d.includePS).map (algebraMap _ _)) a := by
  rw [ModuleFlag.scale_frame]
  exact congrArg (fun Y => framed Y a) (Matrix.ext fun _ _ => d.formal_inj _)

variable {d} {F : ModuleFlag K⸨X⸩ i} {a : i → ℤ} {X : Matrix i i R}

lemma FrameExists.reel (h : d.FrameExists F a X) : d.DescendsToFractionField F := by
  obtain ⟨_,rfl,-⟩ := h
  exact (book (scale_shelf ..)).1

lemma DescendsToFractionField.showcase (h : d.DescendsToFractionField F) (g : F.Good) : ∃ a X, d.FrameExists F a X := by
  obtain ⟨M,a,e⟩ := (h.deckGood g).exists_integral_frame _ d.dvd_total
  refine ⟨a, _, M, ?_, rfl⟩
  rw [← h.back, e]
  exact scale_shelf ..

lemma FrameExists.view (h : d.FrameExists F a X) (p : d.Probe) :
    p.view F = framed (X.map p.atPoint) a := by
  obtain ⟨M,rfl,rfl⟩ := h
  rw [Probe.view, (book (scale_shelf ..)).2, ModuleFlag.scale_frame]
  exact congrArg (fun Y => framed Y a) (Matrix.ext fun _ _ => p.eval_inj _)

lemma FrameExists.center (h : d.FrameExists F a X) :
    F.sp.vecScale d.σ = framed (X.map d.ev) a := by
  obtain ⟨M,rfl,rfl⟩ := h
  let P : GL i K⟦X⟧ := M.map d.includePS
  change (framed (P.val.map (algebraMap _ _)) a).sp.vecScale d.σ = _
  rw [ModuleFlag.sp_framed, ModuleFlag.scale_frame]
  exact congrArg (fun Y => framed Y a) (Matrix.ext fun _ _ => (d.run_ev _).symm)

lemma FrameExists.unit (h : d.FrameExists F a X) : IsUnit X := by
  obtain ⟨M,-,rfl⟩ := h
  exact (M.map d.run.toRingHom).isUnit

lemma FrameExists.good (h : d.FrameExists F a X) : F.Good := by
  obtain ⟨M,rfl,-⟩ := h
  exact ModuleFlag.frame_good ((M.map d.includePS).map
    (algebraMap K⟦X⟧ K⸨X⸩)).isUnit _

end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability
