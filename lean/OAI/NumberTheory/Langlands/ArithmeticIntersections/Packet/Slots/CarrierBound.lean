module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore

/-!
# Elementary secant bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S} {e t : ℝ} {W : Chart G ι → Cut S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {D E : A.Divisor} {x y : Cut S}

/-- Sizes of carriers. -/
def costs (A : Slots G ι S) (e) (W) (t : ℝ) :=
  {z | ∃ Q : Chart G ι, Q.width = t ∧ ∃ Y, A.Carrier e W Q Y ∧ (A.obj Q).size Y = z}

lemma costs_nonneg {z} (hz : z ∈ A.costs e W t) : 0 ≤ z := by
  obtain ⟨Q,-,y,hy,rfl⟩ := hz
  exact hy.has.size_nonneg

lemma carryInf_nonneg (A : Slots G ι S) (e W t) : 0 ≤ A.carryInf e W t := by
  change 0 ≤ sInf (A.costs e W t)
  rcases Set.eq_empty_or_nonempty (A.costs e W t) with h|h
  · simp [h]
  · exact le_csInf h fun _ => costs_nonneg

lemma Carrier.bound (hy : A.Carrier e W Q y) :
    A.carryInf e W Q.width ≤ (A.obj Q).size y :=
  csInf_le (s := A.costs e W Q.width) ⟨0,fun _ => costs_nonneg⟩ ⟨Q,rfl,y,hy,rfl⟩

lemma approaches (hk : A.carryInf e W t < t)
    (ha : ∀ m : ℝ, 0 < m → m < t → ∃ F : MP G ι, F.mass = m ∧ A.Avoids e W t F)
    (l) (hl : l < t - A.carryInf e W t) :
    ∃ F : MP G ι, l < F.mass ∧ F.mass < t - A.carryInf e W t ∧ A.Avoids e W t F := by
  obtain ⟨m,hm,hm'⟩ := exists_between (max_lt hl (sub_pos.mpr hk))
  obtain ⟨hl',hm⟩ := max_lt_iff.mp hm
  obtain ⟨F,rfl,hf⟩ := ha m hm (hm'.trans_le (sub_le_self _ (A.carryInf_nonneg ..)))
  exact ⟨_,hl',hm',hf⟩

lemma Scene.secant_all [A.SecantLaws] (h : A.Scene)
    (hw : A.Invariant e W) (hx : A.Carrier e W Q x) (he : Q.width < e)
    (hlt : (A.obj Q).size x < Q.width)
    (ha : ∀ m : ℝ, 0 < m → m < Q.width →
      ∃ F : MP G ι, F.mass = m ∧ A.Avoids e W Q.width F) :
    ∃ D, A.Hull e W Q.width D :=
  let hk := hx.bound.trans_lt hlt
  h.secant hw (hx.has.size_nonneg.trans_lt hlt) he hk (approaches hk ha)

lemma Scene.carryInf_le [A.SecantLaws] [Nonempty ι] (h : A.Scene)
    (hle : ∀ P : Chart G ι, P.width = e → W P ≤ D P)
    (hd : D.deg < t) (he : t < e) :
    A.carryInf e W t ≤ D.deg := by
  obtain ⟨Q,rfl⟩ := Chart.exists_width G ι t
  exact (h.carrier_divisor hle hd he).bound.trans_eq (D.size_eq_deg h.mds hd.le)

namespace Hull

variable [Infinite ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

lemma le_of_carrier (hd : A.Hull e W t D) (hq : Q.width = t) (he : E.deg < t)
    (hc : A.Carrier e W Q (E Q)) : D ≤ E :=
  (Divisor.le_iff h (he.trans_eq hq.symm)).mpr (hd.least hq hc)

lemma le_of_sd [A.SecantLaws] (hd : A.Hull e W t D)
    (hle : ∀ P : Chart G ι, P.width = e → W P ≤ E P)
    (ht : E.deg < t) (he : t < e) :
    D ≤ E := by
  obtain ⟨Q,rfl⟩ := Chart.exists_width G ι t
  exact hd.le_of_carrier h rfl ht (h.carrier_divisor hle ht he)

lemma unique (hd : A.Hull e W t D) (he : A.Hull e W t E) : D = E := by
  obtain ⟨Q,rfl⟩ := Chart.exists_width G ι t
  exact le_antisymm (hd.le_of_carrier h rfl he.lt (he.carrier rfl))
    (he.le_of_carrier h rfl hd.lt (hd.carrier rfl))

end Hull
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
