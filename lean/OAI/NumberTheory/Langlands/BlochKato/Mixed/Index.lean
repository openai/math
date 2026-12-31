module

public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Connection.Connecting
public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Lift
import OAI.NumberTheory.Langlands.BlochKato.Mixed.Invariant
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-!
# Identifying pole counts with kernel and cokernel dimensions

Using upgrade at f-classes to receive full g/f increments.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open Module Connection FRep

private theorem c_dim {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
    [WeilDegree W] {D : WD k W} (ss : D.r.Semisimple) :
    finrank k (C D) = (D.dual.tate 1).eulerPart.h0 := by
  have t : (D.tate (-1)).dual = D.dual.tate 1 := D.dual_tate _
  let f : D.r.Hom (D.tate (-1)).r := (D.monodromy' 1).r
  have ef : f.toLinearMap = (D.tate (-1)).N := pow_one D.N
  have en : f.pushH0 = n D :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun ef x.val)
  unfold C
  rw [← t, euler_dim, WD.N_dual, LinearMap.ker_neg, ← en, ← ef]
  exact transpose_dim ss (Y := (D.tate (-1)).r) (ss.twist _) f

private theorem k_dim {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
    [WeilDegree W] (D : WD k W) :
    finrank k (K D) = D.eulerPart.h0 := by
  rw [euler_dim]
  unfold K n
  rw [LinearMap.ker_restrict, ← Submodule.map_comap_subtype,
    Submodule.finrank_map_subtype_eq]

public theorem k_dim_one {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
    [WeilDegree W] {D : WD k W} (h : D.Iso 1) :
    finrank k (K D) = 1 := by
  rw [k_dim, euler_iso h, euler_dim]
  change finrank k ↥(_ ⊓ LinearMap.ker (0 : k →ₗ[k] k)) = 1
  have inv : (1 : WD k W).r.ρ.invariants = ⊤ := top_unique (fun _ _ _ => rfl)
  rw [LinearMap.ker_zero, inv, inf_top_eq, finrank_top, finrank_self]

variable [PeriodRings] [LocalWDData] {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}

variable [Fss]

public theorem k_count (h : X.Geometric) (v : FinPlace F) :
    finrank (QpBar p) (K (X.wd v)) = X.oneCount v := by
  rw [one_count (Fss.wd h v), k_dim]

variable [LocalWDTheory] [GeoAPI]

public theorem c_count (h : X.Geometric) (v : FinPlace F) :
    finrank (QpBar p) (C (X.wd v)) = X.dagger.oneCount v := by
  have hd : X.dagger.Geometric := h.dual.tate 1
  have iso : (X.dagger.wd v).Iso ((X.wd v).dual.tate 1) :=
    (h.dual.wd_tate 1 v).trans ((h.wd_dual v).tate _)
  rw [one_count (Fss.wd hd v), euler_iso iso, c_dim (Fss.wd h v).semisimple]

variable [PeriodRingFacts] [LocalWDCrisAPI] [BK.Geo] [GlobalBK]

public theorem increment (h : X.Geometric) (T : Finset (FinPlace F)) :
    X.selmerChi T = X.selmerChi ∅ + ∑ v ∈ T, (finrank (QpBar p) (C (X.wd v)) : ℤ) := by
  have d : X.dagger.Geometric := h.dual.tate 1
  have count (v : FinPlace F) : (X.dagger.loc v).poleDim = X.dagger.oneCount v :=
    (pole (d.loc v)).trans (one_count (Fss.wd d v)).symm
  unfold selmerChi hSelmer
  rw [h.selmer_increment T (fun v _ => upgrade_loc d v)]
  simp only [count, Nat.cast_add, Nat.cast_sum, c_count h]
  abel

end OAI.NumberTheory.Langlands.BlochKato.Mixed
