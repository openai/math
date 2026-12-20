module

public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Slots
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Masked

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Weaver
open Sheet Ob Arr Cut Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}


namespace Cloth
variable (c : L.Cloth ι)

variable [Finite ι] [Finite J] [W.Metric]
variable {T : Kernel W G} {M U X : W.G.Cut}

theorem le_net_diag (hu : U ≤ (W.η.ob T.obj).full) (hm : M ≤ c.full)
    {P} : X ≤ (c.net M).diag T U P ↔ X ≤ U * M ∧
      ∀ i, X ≤ T.diag (c.slot i) (P i) * (c.erase i).full := by
  rw [(c.net M).le_diag_iff]
  refine and_congr_right fun h => forall_congr' fun i => ?_
  change X ≤ ((W.η.ob T.obj).id * c.baseOb.id).comap _ ↔ _
  rw [← Ob.id_mul, Ob.comap_id, le_inf_iff]
  exact and_iff_left_of_imp (fun _ => h.trans (mul_le_full hu hm))

theorem le_incident {P} : X ≤ c.incident T P ↔
    X ≤ (W.η.ob T.obj).full * c.full ∧
      ∀ i, X ≤ T.diag (c.slot i) (P i) * (c.erase i).full :=
  c.le_net_diag le_rfl le_rfl

theorem incident_le (T P) : c.incident T P ≤ (W.η.ob T.obj).full * c.full :=
  (c.le_incident.mp le_rfl).1

theorem incident_le_slot (T P i) :
    c.incident T P ≤ T.diag (c.slot i) (P i) * (c.erase i).full :=
  (c.le_incident.mp le_rfl).2 i

theorem incident_meets (T P) :
    c.incident T P = meets ((W.η.ob T.obj).full * c.full)
      (fun i => T.diag (c.slot i) (P i) * (c.erase i).full) :=
  eq_of_forall_le_iff fun _ => c.le_incident.trans le_meets_iff.symm

theorem incident_anti (T) : Antitone (c.incident T) := by
  intro P Q h
  refine c.le_incident.mpr ⟨c.incident_le ..,fun i => (c.incident_le_slot T Q i).trans ?_⟩
  exact mul_le_mul' (T.diag_antitone _ (h i)) le_rfl

theorem net_diag (hu : U ≤ (W.η.ob T.obj).full) (hm : M ≤ c.full) (P) :
    (c.net M).diag T U P = c.incident T P ⊓ U * M := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [c.le_net_diag hu hm, le_inf_iff, c.le_incident]
  exact ⟨fun ⟨h,p⟩ => ⟨⟨h.trans (mul_le_mul' hu hm),p⟩,h⟩,fun ⟨⟨_,p⟩,h⟩ => ⟨h,p⟩⟩

variable [L.Ready]

theorem net_kernel (hm : M ≤ c.full) (P z) :
    (c.net M).kernel P z = M ⊓ c.kernels (fun i => (P i).rt z) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [(c.net M).le_kernel_iff, le_inf_iff, ← c.kAll_false, c.le_kAll]
  refine and_congr_right (fun h => ?_)
  rw [and_iff_right (h.trans hm)]
  refine forall_congr' fun i => ?_
  change X ≤ c.baseOb.id.comap (c.kAt false i ((P i).rt z)) ↔ _
  rw [Ob.comap_id, le_inf_iff]
  exact and_iff_left (h.trans hm)

theorem sec_peel {i} (d : Removes i f) (E) :
    c.sec E = ((c.pull f).net ((c.pull f).sec (E.submatrix f))).diag
      (c.slot i) (c.fiber i).full (fun j => E i (f j)) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [c.le_sec_peel d, (c.pull f).le_net_diag le_rfl ((c.pull f).sec_le _)]
  simp_rw [c.edge_peel d]

theorem sec_peel_incident {i} (d : Removes i f) (E) :
    c.sec E = (c.pull f).incident (c.slot i) (fun j => E i (f j)) ⊓
      (c.fiber i).full * (c.pull f).sec (E.submatrix f) :=
  (c.sec_peel d E).trans ((c.pull f).net_diag le_rfl ((c.pull f).sec_le _) _)

theorem sec_le_incident {i} (d : Removes i f) (E) :
    c.sec E ≤ (c.pull f).incident (c.slot i) (fun j => E i (f j)) :=
  (c.sec_peel_incident d E).le.trans inf_le_left

theorem sec_inf_peel {i} (d : Removes i f) (E)
    (hu : U ≤ (c.fiber i).full) (hm : M ≤ (c.pull f).full) :
    c.sec E ⊓ U * M = ((c.pull f).net ((c.pull f).sec (E.submatrix f) ⊓ M)).diag
      (c.slot i) U (fun j => E i (f j)) := by
  rw [c.sec_peel_incident d, (c.pull f).net_diag hu (inf_le_right.trans hm),
    inf_assoc, mul_inf_mul_cut le_rfl hu ((c.pull f).sec_le _) hm, inf_eq_right.mpr hu]

theorem sec_kAll_peel {i} (d : Removes i f) (b : Bool) [L.Mode b] (E F) :
    c.sec E ⊓ c.kAll b F =
      ((c.pull f).net ((c.pull f).sec (E.submatrix f) ⊓ (c.pull f).kAll b (F ∘ f))).diag
        (c.slot i) (c.needle b i (F i)) (fun j => E i (f j)) := by
  rw [c.kAll_peel b d, c.sec_inf_peel d E (c.needle_le ..) ((c.pull f).kAll_le ..)]

theorem sec_kernels_peel {i} (d : Removes i f) (E F) :
    c.sec E ⊓ c.kernels F =
      ((c.pull f).net ((c.pull f).sec (E.submatrix f) ⊓ (c.pull f).kernels (F ∘ f))).diag
        (c.slot i) ((c.slot i).ker (F i)) (fun j => E i (f j)) :=
  c.sec_kAll_peel d false E F

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
