module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck.Pin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Rim.Widths
import Mathlib.Tactic.Ring

/-!
# Global and sector lengths in one rectangle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

namespace Rim
variable (r : Rim)

/-- Expand both widths. -/
def add (u v : ℝ) := { r with x := r.x + u, y := r.y + v }

@[simp] theorem add_zero : r.add 0 0 = r := by simp [add]

theorem after_add (u v w : ℝ) :
    (r.add u v).after w = (r.after w).add u v := by
  simp only [after,add]
  rw [add_sub_right_comm]

theorem after_recover (u : ℝ) : (r.after u).add u 0 = r := by simp [after,add]

variable {r} {u v τ t : ℝ}

theorem Wide.add (h : r.Wide τ) (a : 0 ≤ u) (b : 0 ≤ v) :
    (r.add u v).Wide τ :=
  ⟨h.1.trans_le (le_add_of_nonneg_right a),h.2.1.trans_le (le_add_of_nonneg_right b),h.2.2⟩

theorem Admits.add (h : r.Admits τ t) (hg : r.Good) (ht : 0 ≤ t)
    (a : 0 ≤ u) (b : 0 ≤ v) :
    (r.add u v).Admits τ t :=
  h.expand hg ht (sub_le_sub (le_add_of_nonneg_right a) le_rfl)
    (sub_le_sub (le_add_of_nonneg_right b) le_rfl)

theorem Good.add (h : r.Good) (u v : ℝ) : (r.add u v).Good :=
  ⟨h.hx,h.hy,h.hz,h.f⟩

end Rim

namespace Deck

open Fusion

variable {L Δ : Type} [CompleteLattice L]
variable (D : Length L) (d : Deck L Δ)

/-- Full wire length and wall sector lengths. -/
structure Funded (r : Rim) : Prop extends d.Valid D where
  good : r.Good
  vol : D.d d.W = r.vol
  joint {ι : Type} [Fintype ι] [Nonempty ι] {η : ι → Δ} {t : ι → ℝ} :
    Function.Injective η → (∀ i, 0 ≤ t i) →
    D.d (⨅ i, d.wall (η i) (t i)) = r.retained (∑ i, t i)

/-- With base seam lengths, and wide enough for them. -/
structure Premium (r : Rim) (ρ : Rate) : Prop extends d.Funded D r where
  wide : r.Wide ρ.τ
  tau : 0 ≤ ρ.τ
  region : Global D.d d.W d.Z d.wall r ρ

variable {D d} {r : Rim} {ρ : Rate}

namespace Funded
variable (h : d.Funded D r)
include h

theorem single (η : Δ) {t : ℝ} (ht : 0 ≤ t) :
    D.d (d.wall η t) = r.retained t := by
  simpa using h.joint (η := fun _ : Unit => η) (fun _ _ _ => Subsingleton.elim ..)
    (t := fun _ => t) (fun _ => ht)

theorem independent : d.Independent D (r.Admits 0) := by
  intro ι _ _ η t he ht ho
  have ind i := ho.mono h.good (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i))
  rw [h.vol,h.joint he ht,ho.retained,sub_sub_cancel]
  simp only [Rim.loss,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.single _ (ht i), (ind i).retained, sub_sub_cancel]
  rfl

theorem of_unary (wide : r.Wide 0) (hy : r.hy = 0)
    (hz : d.Z = ⊥) (bot : D.d ⊥ = 0) :
    d.Premium D r ⟨0,r.y,0,0,fun _ => r.y*r.hx⟩ where
  toFunded := h
  wide := wide
  tau := le_rfl
  region := {
    full := by simp [h.vol,wide.vol_eq,hz,bot,Rate.full,Rate.area]
    individual := by
      intro η t ht ho
      change r.Admits 0 t at ho
      rw [hz,bot_sup_eq,h.single _ ht,h.vol,ho.retained,sub_sub_cancel]
      simp [Rate.loss,Rate.area,Rim.active,hy] }

theorem blank (wide : r.Wide 0) (hx : r.hx = 0) (hy : r.hy = 0) (bot : D.d ⊥ = 0) :
    Marked D.d d.W ⊥ d.wall r (r.x*r.y) (fun t => t*r.hz ≤ r.z) where
  full := by rw [h.vol, wide.vol_eq, bot, sub_zero]
  joint η s he hs ho := by
    simp only [bot_sup_eq]
    rw [h.vol,h.joint he hs,Rim.retained_blank wide hx hy ho,sub_sub_cancel]

end Funded

namespace Premium
variable (h : d.Premium D r ρ)
include h

theorem area : d.area D = ρ.full r := h.region.full

theorem bill (η : Δ) {t : ℝ} (ht : 0 ≤ t) (ho : r.Admits ρ.τ t) :
    d.bill D η t = ρ.loss r t := h.region.individual η t ht ho

theorem expect {u : ℝ} {e : Deck L Δ} (k : e.Premium D (r.add u 0) ρ)
    (link : d.Link D e) (hu : 0 ≤ u) :
    d.Expect D e (r.Admits ρ.τ) (r.f * (u*ρ.ν)) r.z r.hz where
  toLink := link
  indep := by
    intro ι _ _ η t he ht ho
    have ht' := Finset.sum_nonneg (s := Finset.univ) fun i _ => ht i
    exact k.toFunded.independent he ht
      ((ho.add h.good ht' hu le_rfl).threshold k.good ht' k.tau)
  delta := by
    rw [k.area,h.area]
    simp only [Rate.full,Rate.area,Rim.full,Rim.add]
    ring
  delta_bill η t ht ho := by
    rw [k.bill η ht (ho.add h.good ht hu le_rfl), h.bill η ht ho]
    simp only [Rate.loss,Rate.area,Rim.loss,Rim.add]
    ring
  anti ho := ho.mono h.good

end Premium

end Deck

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
