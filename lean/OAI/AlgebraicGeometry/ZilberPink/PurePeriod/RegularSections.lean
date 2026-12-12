module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundlePolar
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MeromorphicMatrix
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveSNCModel
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg

/-!
# Regular sections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG

lemma ez {X : Type} [Var X] {x : X} {P : X → Prop}
    (h : ∀ᶠ y in znhds x, P y) : ∀ᶠ y in znhds x, ∀ᶠ w in znhds y, P w :=
  letI := zar X
  h.eventually_nhds

namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {e f : C.T → Mat s.n} {v w : C.T → s.n → ℂ}

/-- Meromorphic section. -/
def MV (C : SNCModel V) (v : C.T → s.n → ℂ) (x : C.T) : Prop :=
  ∀ ⦃e⦄, C.Frame e x → Mer (fun y => (e y)⁻¹ *ᵥ v y) x

/-- Regular section. -/
structure AV (C : SNCModel V) (v : C.T → s.n → ℂ) (x : C.T) : Prop where
  mer (y) : C.MV v y
  hol : ∀ᶠ y in znhds x, C.HV v y

lemma Frame.mv (he : C.Frame e x) (h : Mer (fun y => (e y)⁻¹ *ᵥ v y) x) : C.MV v x :=
  fun _ hf => ((hf.ratio he).lit_mer.mulVec h).congr (by
    filter_upwards [he.eventually] with y hy
    rw [← mulVec_mulVec,miv hy.unit])

lemma HV.mv (hv : C.HV v x) : C.MV v x := fun _ he => (hv he).lit_mer

namespace MV

lemma zero : C.MV (fun _ => 0) x := HV.zero.mv

lemma add (hv : C.MV v x) (hw : C.MV w x) : C.MV (fun y => v y + w y) x :=
  fun _ he => by
    simp only [mulVec_add]
    exact (hv he).add (hw he)

lemma smul {a : C.T → ℂ} (hv : C.MV v x) (ha : Mer a x) :
    C.MV (fun y => a y • v y) x :=
  fun _ he => by
    simp only [mulVec_smul]
    exact ha.smul (hv he)

lemma congr {t} (hv : C.MV v x) (eq : v =ᶠ[znhds t] w) : C.MV w x :=
  let ⟨_,ha,h⟩ := C.projModel.avoid eq x
  fun _ he => (hv he).congr_off ha (.of_forall fun y hy => by simp only [h y hy])

lemma bil (hv : C.MV v x) (hw : C.MV w x) :
    Mer (fun y => C.bil y (v y) (w y)) x := by
  have h := C.frame_origin x
  have hg := h.gram.lit_mer.mulVec (hw h)
  exact (Mer.sum (s := Finset.univ) fun i _ => ((hv h).apply i).mul (hg.apply i)).congr
    (h.eventually.mono fun y hy => (C.bil_mul _ _ _ _).symm.trans
      (by rw [miv hy.unit,miv hy.unit]))

end MV

namespace AV

lemma hv (h : C.AV v x) : C.HV v x := self_of_znhds h.hol

lemma eventually (h : C.AV v x) : ∀ᶠ y in znhds x, C.AV v y :=
  (ez h.hol).mono fun _ hy => ⟨h.mer,hy⟩

lemma congr (h : C.AV v x) (eq : v =ᶠ[znhds x] w) : C.AV w x :=
  ⟨fun y => (h.mer y).congr eq, (h.hol.and (ez eq)).mono
    fun _ hy => hy.1.congr (hy.2.filter_mono nhds_le_znhds)⟩

lemma zero : C.AV (fun _ => 0) x :=
  ⟨fun _ => .zero,.of_forall fun _ => .zero⟩

lemma add (hv : C.AV v x) (hw : C.AV w x) : C.AV (fun y => v y + w y) x :=
  ⟨fun y => (hv.mer y).add (hw.mer y), (hv.hol.and hw.hol).mono fun _ hy => hy.1.add hy.2⟩

lemma smul {a : C.T → ℂ} (hv : C.AV v x) (ha : MorphAt a x) :
    C.AV (fun y => a y • v y) x :=
  ⟨fun y => (hv.mer y).smul (C.projModel.mer_of ha y),
    (hv.hol.and ha.eventually).mono fun _ hy => hy.1.smul hy.2.holAt⟩

lemma const_smul (hv : C.AV v x) (c : ℂ) : C.AV (fun y => c • v y) x :=
  hv.smul (.const _)

lemma bil (hv : C.AV v x) (hw : C.AV w x) :
    MorphAt (fun y => C.bil y (v y) (w y)) x :=
  C.projModel.gaga (fun y => (hv.mer y).bil (hw.mer y))
    ((hv.hol.and hw.hol).mono fun _ hy => hy.1.bil hy.2)

end AV
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
