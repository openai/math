module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Basin
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Stone reflection for a constant batch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open scoped ENNReal
open Point

variable {E : Point} {M : Type} [AddCommGroup M] [Module E.R M]

lemma stone_equiv_back {N : Type} [AddCommGroup N] [Module E.R N]
    (e : M ≃ₗ[E.R] N) (h : E.Stone N) : E.Stone M :=
  h.of_bijective (E.equivar_linearMap e.toLinearMap) e.bijective

section
variable {A B L : Submodule E.R M}

lemma stone_inside (h : A ≤ L) (ha : E.Stone A) :
    E.Compact (A.comap L.subtype : Set L) := by
  simpa only [Submodule.range_inclusion] using ha.linear_range (Submodule.inclusion h)

lemma stone_inside_sup (hl : E.Stone L)
    (a : A ≤ L) (b : B ≤ L) (ha : E.Stone A) (hb : E.Stone B) :
    E.Compact ((A ⊔ B).comap L.subtype : Set L) := by
  rw [Submodule.comap_sup_of_injective L.subtype_injective (by simpa using a) (by simpa using b)]
  exact hl.sup (stone_inside a ha) (stone_inside b hb)

lemma dew_reflect (T : Dew E) (hl : E.Stone L) (ha : A ≤ L)
    (hb : E.Compact (B.comap L.subtype : Set L))
    (h : T.lane (I := DewBatch) (M := fun _ _ => M) (fun _ _ => A) ≤ T.lane (fun _ _ => B)) :
    A ≤ B := by
  have le : A ≤ E.close B := by
    simpa [DewBatch,tendsto_const_nhds_iff,E.le_close_iff] using T.lane_le_iff _ _ |>.mp h
  intro x hx
  have : (⟨x,ha hx⟩ : L) ∈ B.comap L.subtype := by
    rw [← hl.close_eq hb,E.close_comap]
    exact le hx
  exact this

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {P : Packets K} {b : ℕ → ℝ}
  {X : Paint K → Submodule E.R M} {c : ℝ}

lemma Packets.Basin.sat (h : P.Basin b X c) (d) :
    E.Stone ((P.bar b).sat X d) ∧ E.length ((P.bar b).sat X d) ≠ ∞ := by
  obtain ⟨s,⟨u,hu⟩,hi,eq⟩ := h.source.finite_sat d
  rw [eq]
  have le : (⨅ e ∈ s, X e) ≤ X u := iInf₂_le u hu
  have fin : E.length (X u) < ∞ := by
    rw [h.length u (hi _ hu).2]
    exact ENNReal.ofReal_lt_top
  refine ⟨?_, ((E.length_mono le).trans_lt fin).ne⟩
  -- Lift all the finite intersections to an ambient Stone submodule.
  obtain ⟨_,⟨v,hv⟩,hi',-⟩ := h.source.finite_sat (d + ∑ e ∈ s, (e-d))
  obtain ⟨le',hh⟩ := hi' v hv
  have lv (e) (he : e ∈ s) : X e ≤ X v := by
    apply h.source.mono (hi e he).2 hh
    refine le_trans ?_ le'
    rw [add_comm, ← sub_le_iff_le_add]
    exact Finset.single_le_sum (f := fun x => x-d)
      (fun i hi' => sub_nonneg.mpr (hi i hi').1) he
  apply stone_equiv_back (Submodule.comapSubtypeEquivOfLe (le.trans (lv u hu))).symm
  have st := h.stone v hh
  apply st.submodule
  simp only [Submodule.comap_iInf]
  exact st.iInf fun e => st.iInf fun he => stone_inside (lv e he) (h.stone e (hi e he).2)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
