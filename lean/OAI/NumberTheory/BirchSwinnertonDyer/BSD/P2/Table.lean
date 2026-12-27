module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Classical

namespace BSD.P2
open SharedCat

variable {ι : Type} {P : ι → Pencil}

/-- Prior cuts and jet levels on one ambient tape. -/
@[ext] structure Table (P : ι → Pencil) (X : Type*) where
  cut : Pole → X
  jet : ∀ i, (P i).Point → ℝ → X

namespace Table

variable {X Y : Type*} (t : Table P X)

/-- The raw weak levels after a prior. -/
def raw [SemilatticeInf X] [OrderBot X] (A : Pole) : Marker P → ℝ → X
  | .pin d, a =>
    if d.IsPin ∧ 0 < d then t.cut (A + a⁺ • d) else if a ≤ 0 then t.cut A else ⊥
  | .jet i x, a => t.jet i x a ⊓ t.cut A

def prior [SemilatticeInf X] (A : Pole) : Table P X where
  cut d := t.cut (A+d)
  jet i x a := t.jet i x a ⊓ t.cut A

def map (φ : X → Y) : Table P Y where
  cut d := φ (t.cut d)
  jet i x a := φ (t.jet i x a)

/-- Agreement on the effective part. -/
structure Same (u : Table P X) : Prop where
  cut {A} (ha : 0 ≤ A) : t.cut A = u.cut A
  jet : t.jet = u.jet

variable [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

/-- Generic section laws with normalized ranks. -/
structure Models (r : ℝ → Term (Marker P) → ℝ → ℝ) (w : ℝ) : Prop where
  sup {A B} (ha : 0 ≤ A) (hb : 0 ≤ B) : t.cut (A ⊔ B) = t.cut A ⊓ t.cut B
  size_eq {A} (ha : 0 ≤ A) : size (t.cut A) = (w - A.width)⁺
  jet_le (i x a) : t.jet i x a ≤ t.cut 0
  law {A} (ha : 0 ≤ A) : Law (r (w - A.width)) (t.cut A) (t.raw A)

variable {t} {r : ℝ → Term (Marker P) → ℝ → ℝ} {w : ℝ} {A B : Pole}

omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
lemma Same.raw {u : Table P X} (h : t.Same u) (ha : 0 ≤ A) : t.raw A = u.raw A := by
  funext m a
  cases m
  · rw [Table.raw,Table.raw]; split
    · rename_i hp
      exact h.cut (add_nonneg ha (smul_nonneg (posPart_nonneg _) hp.2.le))
    · rw [h.cut ha]
  · rw [Table.raw,Table.raw,h.jet,h.cut ha]


lemma Models.congr {u : Table P X} (h : t.Models r w) (hs : u.Same t) : u.Models r w where
  sup ha hb := by rw [hs.cut (ha.trans le_sup_left),hs.cut ha,hs.cut hb,h.sup ha hb]
  size_eq ha := by rw [hs.cut ha,h.size_eq ha]
  jet_le i x a := by rw [hs.jet,hs.cut le_rfl]; exact h.jet_le ..
  law ha := by rw [hs.cut ha,hs.raw ha]; exact h.law ha

lemma Models.cut_anti (h : t.Models r w) (ha : 0 ≤ A) (hle : A ≤ B) : t.cut B ≤ t.cut A := by
  simpa [sup_eq_right.mpr hle] using (h.sup ha (ha.trans hle)).trans_le inf_le_left

lemma Models.prior (h : t.Models r w) (ha : 0 ≤ A) :
    (t.prior A).Models r (w-A.width) where
  sup hb hc := by
    dsimp [Table.prior]
    rw [add_sup,h.sup (add_nonneg ha hb) (add_nonneg ha hc)]
  size_eq hb := by
    dsimp [Table.prior]
    rw [h.size_eq (add_nonneg ha hb),Pole.width_add,sub_add_eq_sub_sub]
  jet_le i x a := by simp [Table.prior]
  law {B} hb := by
    have he : (t.prior A).raw B = t.raw (A+B) := by
      funext m a
      cases m
      · simp [raw,Table.prior,add_assoc]
      · simp [raw,Table.prior,inf_assoc,
          inf_eq_right.mpr (h.cut_anti ha (le_add_of_nonneg_right hb))]
    rw [he,← sub_add_eq_sub_sub,← Pole.width_add]
    exact h.law (add_nonneg ha hb)

variable [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

theorem models_map_iff {φ : X → Y} (h : RoomMap φ) :
    (t.map φ).Models r w ↔ t.Models r w := by
  have he (A) : (t.map φ).raw A = fun m a => φ (t.raw A m a) := by
    funext m a
    cases m
    · simp [raw,map,apply_ite φ,h.bot]
    · exact (h.inf _ _).symm
  constructor
  · intro ht
    exact {
      sup ha hb := h.injective (by rw [h.inf]; exact ht.sup ha hb)
      size_eq ha := by rw [← h.size_eq]; exact ht.size_eq ha
      jet_le i x a := h.le_iff.mp (ht.jet_le ..)
      law ha := h.law_iff.mp (by rw [← he]; exact ht.law ha)
    }
  · intro ht
    exact {
      sup ha hb := by dsimp [map]; rw [ht.sup ha hb,h.inf]
      size_eq ha := (h.size_eq _).trans (ht.size_eq ha)
      jet_le i x a := h.mono (ht.jet_le ..)
      law ha := by rw [he]; exact h.law_iff.mpr (ht.law ha)
    }

end Table
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
