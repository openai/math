module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin.Glitter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Reflect
import OAI.NumberTheory.Langlands.BlochKato.TP.Quasi
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Cover
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Chart
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Reflecting bounds to the base
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin

open Filter Scale DC
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {P : Packets K} {b : ℕ → ℝ}
  {E : Point} {M : Type} [AddCommGroup M] [Module E.R M]
  {X : Paint K → Submodule E.R M} {c : ℝ}
variable (T : Dew E)

local notation "I" => DewBatch
local notation "U" => P.dew b X c T
local notation "ι" => HD.const I

private lemma detect (st : E.Stone M)
    (z : Subsingleton (T.lanes (fun _ (_ : Unit) => M))) : Subsingleton M := by
  have tt := T.tendsto_length (fun _ => Unit → M)
  have eq : E.length (Unit → M) = T.target.length (T.lanes (fun _ (_ : Unit) => M)) := by
    simp only [one_mul] at tt
    exact tendsto_nhds_unique tendsto_const_nhds tt
  rw [Point.length_pi, T.target.length_subsingleton] at eq
  exact st.subsingleton_of_length_eq_zero (by simpa using eq)

variable [RawPortal] [Bar.Portal]

private lemma reflects (frost : Fabric.FrostTheorem) (h : P.Basin b X c) :
    (P.paint b X).ReflectVan ((U).F I) := by
  intro J hJ hr hs d i v
  have ae : ∀ᶠ n in uf.f, ∀ a ∈ J, ∀ k, reps (ι a) n k = a :=
    (eventually_all_finite hJ).mpr (fun a _ => (HD.draw_const a).eventually)
  have hc : Cart (ι '' J) (fun _ _ => J) := by
    refine ⟨hJ.image _, fun _ => hs.nonneg, ?_⟩
    filter_upwards [ae] with n hn k
    ext a
    constructor
    · rintro ⟨_,⟨d,hd,rfl⟩,rfl⟩
      simpa [hn d hd] using hd
    · intro ha; exact ⟨_,⟨a,ha,rfl⟩,hn a ha k⟩
  let F (n) (_ : I n) := P.paint b X
  have hp : ((U).pool I).Reg (ι '' J) := by
    refine T.fleet_reg_of_rigid F hc (.of_forall (fun _ _ => hr)) ?_
    filter_upwards [ae] with n hn k
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ e
    rw [hn a ha, hn b hb] at e
    rw [e]
  have quasi := (h.dew_ok T).migrate_quasi (h.aligned_above T).alit
    (fun _ => h.alit T) hc.finite hp (ι d)
  have vanish : (((T.fleet F).slot (ι '' J) (ι d))).Van i := (quasi.van_iff i).mp v
  let chart := T.slotChart F hc (HD.draw_const d)
  apply detect T (((h.polished T frost).slot hJ hr d).stone i)
  exact (chart.H i).toEquiv.subsingleton_congr.mp vanish

include T in
lemma glint (frost : Fabric.FrostTheorem) (h : P.Basin b X c) : P.Glint b X c where
  aligned := (reflects T frost h).aligned (h.alit T) (h.aligned_above T)
  polished := h.polished T frost
  guard := h.guard T
  boost f all := (reflects T frost h).boost f (all T).1 (all T).2

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin
