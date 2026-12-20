module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
public import OAI.NumberTheory.Transcendence.Geo.Cx.RBC
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CxFiber
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Finiteness

/-!
# Cohomology and base change

Single-digit constant fiber dimension criterion.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits
namespace OAI.NumberTheory.Transcendence.ModSh

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Scheme.{0}}
  {f : X ⟶ Sp R} {g : Y ⟶ Sp S} {p : Y ⟶ X} {σ : R →+* S}
  {M : X.Mod} {N : Y.Mod} {u : Map p.map𝒪 M N}

/-- Constancy of i-th cohomology dimension on fibers. -/
def FiberDim (M : X.Mod) (f : X ⟶ Sp R) (i : ℤ) (d : ℕ) : Prop :=
  ∀ (k : Type) [Field k] (σ : R →+* k),
    (M.pb (pullback.fst f (Sp.map σ))).h (pullback.snd _ _) i = d

structure CommutesBC (M : X.Mod) (f : X ⟶ Sp R) (i : ℤ) : Prop where
  bc : ∀ {S : Type} [CommRing S] {Y : Scheme.{0}} {g : Y ⟶ Sp S} {p : Y ⟶ X} {σ : R →+* S}
    {N : Y.Mod} {u : Map p.map𝒪 M N}, IsPullback p g f (Sp.map σ) → u.IsBC →
      letI := M.scalar f.spSections
      letI := N.scalar g.spSections
      IsBC σ (u.H i)

lemma CommutesBC.sections (h : M.CommutesBC f 0)
    (sq : IsPullback p g f (Sp.map σ)) (hu : u.IsBC) :
    letI := Module.compHom M.Sections f.spSections
    letI := Module.compHom N.Sections g.spSections
    IsBC σ u.sections := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  let := Module.compHom M.Sections f.spSections
  let := Module.compHom N.Sections g.spSections
  exact (IsBC.iff_equiv_square (M.hZeroLinear _) (N.hZeroLinear _)
    (fun x => (u.H_hZero x).symm)).mpr (h.bc sq hu)

variable {i : ℤ} {d : ℕ}

section
open TopologicalSpace
variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma Map.IsBC.rbc (hu : u.IsBC) (sq : IsPullback p g f (Sp.map σ))
    (q : M.QC) (flat : M.FlatOver f) :
    letI := M.scalar f.spSections
    letI := N.scalar g.spSections
    (u.arrow.single 0).rg.RBC σ :=
  (OAI.NumberTheory.Transcendence.QC.cohRBC sq).single u ⟨q,.inr flat⟩ hu 0

lemma commutesBC_of_flat (q : M.QC) (flat : M.FlatOver f)
    (h : letI := M.scalar f.spSections
         ∀ j : ℤ, i < j → Module.Flat R (M.H j)) :
    M.CommutesBC f i := by
  constructor
  intro S _ Y g p σ N u sq hu
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  exact (hu.rbc sq q flat).isBC _ (.inr h)

lemma Acyclic.commutesBC (h : M.Acyclic) (q : M.QC) (flat : M.FlatOver f) (hi : 0 ≤ i) :
    M.CommutesBC f i := by
  let := M.scalar f.spSections
  exact commutesBC_of_flat q flat (fun j hj => have := h j (by omega); inferInstance)

lemma Map.IsBC.acyclic (hu : u.IsBC) (sq : IsPullback p g f (Sp.map σ))
    (q : M.QC) (flat : M.FlatOver f) (h : M.Acyclic) :
    N.Acyclic := by
  intro j hj
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have := h j hj
  exact ((h.commutesBC q flat hj.le).bc sq hu).subsingleton_target

lemma Acyclic.fiberDim (h : M.Acyclic) (q : M.QC) (flat : M.FlatOver f) (hi : 0 < i) :
    M.FiberDim f i 0 := by
  intro k _ σ
  have := (M.isBC_unit _).acyclic (IsPullback.of_hasPullback f (Sp.map σ)) q flat h i hi
  let := (M.pb (pullback.fst f (Sp.map σ))).scalar (Scheme.Hom.spSections (pullback.snd _ _))
  exact Module.finrank_eq_zero_of_subsingleton _ _

private lemma fiber_dim_cx
    (h : ∀ (k : Type) [Field k] (σ : R →+* k), (d = 0 → (RingHom.ker σ).IsMaximal) →
      (M.pb (pullback.fst f (Sp.map σ))).h (pullback.snd _ _) i = d)
    (q : M.QC) (flat : M.FlatOver f) :
    letI := M.scalar f.spSections
    (M.ab.single 0).Rsections.FiberDim R i d := by
  let := M.scalar f.spSections
  intro k _ σ hk
  let := (M.pb (pullback.fst f (Sp.map σ))).scalar (Scheme.Hom.spSections (pullback.snd _ _))
  exact ⟨_, _, _, (M.isBC_unit _).rbc (IsPullback.of_hasPullback f (Sp.map σ)) q flat,
    h k σ hk⟩

private lemma FiberDim.cx (h : M.FiberDim f i d) (q : M.QC) (flat : M.FlatOver f) :
    letI := M.scalar f.spSections
    (M.ab.single 0).Rsections.FiberDim R i d :=
  fiber_dim_cx (fun k _ σ _ => h k σ) q flat

private lemma commutesBC (q : M.QC) (flat : M.FlatOver f)
    (h : letI := M.scalar f.spSections
         (M.ab.single 0).Rsections.CommutesBC R i) :
    M.CommutesBC f i := by
  constructor
  intro S _ Y g p σ N u sq hu
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  exact h (hu.rbc sq q flat)

end

namespace FiberDim
variable [IsNoetherianRing R] [IsProper f]

theorem of_closed (fp : M.FP) (flat : M.FlatOver f)
    (h : ∀ (k : Type) [Field k] (σ : R →+* k), (RingHom.ker σ).IsMaximal →
      (M.pb (pullback.fst f (Sp.map σ))).h (pullback.snd _ _) i = 0) :
    M.FiberDim f i 0 := by
  have := f.noetherian_dom
  let := M.scalar f.spSections
  have fin := OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper f fp
  have d := fiber_dim_cx (fun k _ σ hm => h k σ (hm rfl)) fp.qc flat
  have := d.vanish fin
  intro k _ σ
  let := (M.pb (pullback.fst f (Sp.map σ))).scalar (Scheme.Hom.spSections (pullback.snd _ _))
  have := ((commutesBC fp.qc flat (d.baseChange fin (.inr rfl)).2.1).bc
    (IsPullback.of_hasPullback f (Sp.map σ)) (M.isBC_unit _)).subsingleton_target
  exact Module.finrank_eq_zero_of_subsingleton _ _

theorem baseChange (h : M.FiberDim f i d) (fp : M.FP) (flat : M.FlatOver f)
    (red : IsReduced R ∨ d = 0) :
    letI := M.scalar f.spSections
    Module.Projective R (M.H i) ∧ M.CommutesBC f i ∧ M.CommutesBC f (i-1) ∧
    (M.FiberDim f (i-2) 0 → Module.Projective R (M.H (i-1))) := by
  have := f.noetherian_dom
  let := M.scalar f.spSections
  obtain ⟨a,b,c,t⟩ := (h.cx fp.qc flat).baseChange (OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper f fp) red
  exact ⟨a, commutesBC fp.qc flat b, commutesBC fp.qc flat c,
    fun h' => t (h'.cx fp.qc flat)⟩

theorem vanish (h : M.FiberDim f i 0) (fp : M.FP) (flat : M.FlatOver f) :
    Subsingleton (M.H i) := by
  have := f.noetherian_dom
  let := M.scalar f.spSections
  exact (h.cx fp.qc flat).vanish (OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper f fp)

theorem vanish_bc (h : M.FiberDim f i 0) (fp : M.FP) (flat : M.FlatOver f)
    (sq : IsPullback p g f (Sp.map σ)) (hu : u.IsBC) :
    Subsingleton (N.H i) := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have := h.vanish fp flat
  exact ((h.baseChange fp flat (.inr rfl)).2.1.bc sq hu).subsingleton_target

theorem of_one (h : M.FiberDim f 1 0) (fp : M.FP) (flat : M.FlatOver f) :
    letI := M.scalar f.spSections
    Module.Projective R (M.H 0) ∧ M.CommutesBC f 0 := by
  let := M.scalar f.spSections
  obtain ⟨_,_,c,t⟩ := h.baseChange fp flat (.inr rfl)
  refine ⟨t ?_, c⟩
  intro k _ σ
  let := (M.pb (pullback.fst f (Sp.map σ))).scalar (Scheme.Hom.spSections (pullback.snd _ _))
  have := AbSh.H_neg (M.pb (pullback.fst f (Sp.map σ))).ab (show (1:ℤ)-2 < 0 by decide)
  exact Module.finrank_eq_zero_of_subsingleton _ _

end FiberDim
end OAI.NumberTheory.Transcendence.ModSh
