module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.One
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Denominator
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Generated
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
public import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact

/-! The high-degree generation criterion follows from Serre vanishing. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

open ModSh Filter

def SV (L : X.Line) : Prop :=
  ∀ M : X.Mod, M.FP → ∀ᶠ n : ℕ in atTop, (M.twist (L^n)).Acyclic

variable [IsLocallyNoetherian X] {L : X.Line}

lemma family [CompactSpace X] [QuasiSeparatedSpace X]
    (sv : SV L) (U : Fin 3 → X.Opens) (hc : ∀ z, ∃ i, z ∈ U i)
    (x : Fin 3 → X.Raw) (rx : ∀ i, L.Reg (x i)) (ux : ∀ i, X.unitOpen (x i) = U i) :
    Family U := by
  let s : Fin 3 → L.toMod.Sections := fun i ↦
    L.toMod.sheets.mkGlobal (x i) (Sheets.global_of_regAt (rx i))
  let v := fromFree s
  have se := v.shortExact_ker (by
    intro p a
    obtain ⟨i, h⟩ := hc p
    rw [← ux] at h
    let u : (X.𝒪 p)ˣ := (Scheme.isUnit_of_mem_unitOpen h).unit
    change X.𝒪 p at a
    refine ⟨Finsupp.single i (a * ↑(u⁻¹)), ?_⟩
    rw [fromFree_stalk, Finsupp.linearCombination_single]
    change a * ↑(u⁻¹) * ↑u = a
    exact Units.inv_mul_cancel_right _ _)
  have fp := FP.ker v (X.𝒪.vb_free _).fp L.vb.fp.qc
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((sv _ fp).and (sv _ X.𝒪.vb_self.fp))
  refine family_of_generation hc rx ux (N:=N) ?_ (fun n hn ↦ oneVanish U hc ?_)
  · intro n hn a ra
    rw [pow_succ] at ra
    let A : (L.toMod.twist (L^n)).Sections :=
      (L.toMod.twist _).sheets.mkGlobal a (Sheets.global_of_regAt ra)
    obtain ⟨b, e⟩ := (se.twist (L^n)).surjective_sections (hN n hn).1 A
    refine ⟨fun i p ↦ b p () i, fun i p ↦ ?_, ?_⟩
    · have r := ((homRegOn_lapply i).hom.twist (L^n)).regAt (b.isGlobal.regAt p)
      change ((L^n) * 1).RegAt p _ at r
      rw [mul_one] at r
      exact r
    · ext p
      have h : v p (b p ()) = a p :=
        congrArg (fun z => z.app p ()) e
      rw [fromFree_stalk, Finsupp.linearCombination_apply, Finsupp.sum_fintype] at h
      · let t (i : Fin 3) : X.Os p := b p () i
        change (∑ i, t i * x i p) = a p at h
        rw [← h, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · exact fun _ ↦ zero_smul _ _
  · have h := (hN n hn).2
    change ((L^n)*1).toMod.Acyclic at h
    rwa [mul_one] at h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
