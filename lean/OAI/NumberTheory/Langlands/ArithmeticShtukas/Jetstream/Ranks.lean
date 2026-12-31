module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Underwrite
public import OAI.NumberTheory.Langlands.Cube.Round
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Reading by ranks

For dimension zero boards this also takes care of the transfer from
the home assay.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

variable (r : Reader M D) (X : Board M D n)

abbrev wire (v) := r.obj (X.obj v)
def lead (v w) (g : Edge v w) : Mor (wire r X v) (wire r X w) :=
  r.map _ _ (X.map g.le)

def fullRank (k) :=
  len r.heart.C (bipro fun s : Layer n k => wire r X s) ≤
    (len _).rk (Round.incoming _ (lead r X) k) + (len _).rk (diff _ (lead r X) k)

lemma clear_iff (k) (pair : Round.Pair _ (lead r X) k) :
    r.Clear X k ↔ fullRank r X k := by
  refine pair.clear_iff_exact.trans ?_
  rw [(len_faithful _).exact_iff]
  exact ⟨fun h => h.2.ge,
         fun h => ⟨pair, ((len _).rk_add_le_of_seq_zero pair).antisymm h⟩⟩


lemma clear_null (X : Board M D 0) (k) :
    r.Clear X k ↔ (∑ s : Layer 0 k, len _ (wire r X s)) ≤ 0 := by
  have nodiff l : diff _ (lead r X) l = 0 := by
    apply bipro.ext
    rintro ⟨v,h⟩ _
    simp [level] at h
  have noinc l : Round.incoming _ (lead r X) l = 0 := by
    cases l
    · rfl
    · exact nodiff _
  have pair : Round.Pair _ (lead r X) k := by
    unfold Round.Pair
    rw [noinc]
    simp
  rw [clear_iff _ _ _ pair, fullRank, noinc, nodiff, Length.rk_zero,
    Length.rk_zero, add_zero, Length.apply_bipro]

variable [AddCommGroup D] {e : Edict M D ι} {p : Passage M D} {a : Dose M D}
variable {r} {home : Reader M D}

theorem Dock.checks (h : Dock e p a r) (adj : e.st.Adjusted)
    (ok : a.Orders e) (good : e.guard.Good e.st.U) (valid : p.Valid e)
    (checks : home.Checks e)
    (length : ∀ x, Lit e.st e.head x → len _ (r.obj x) = len _ (home.obj x)) :
    r.Checks e := by
  apply h.checks_of_null adj ok good valid
  intro X x run cube hx u live k
  rw [clear_null]
  refine le_of_eq_of_le ?_ ((clear_null ..).mp (checks.primitive X x run cube hx u live k))
  exact Finset.sum_congr rfl fun s _ => length _ (hx.lit (run.ok _).toParcel (u _) (live _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
