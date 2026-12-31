module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Stencil
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.BigOperators

/-!
# Stripe decomposition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Set

variable {E : Type} [CompleteLattice E] [Ranked E]

namespace Stencil

/-- x distributes across lower set joins. -/
def Striped (S : Stencil E) (x : E) :=
  ∀ ⦃s⦄, IsLowerSet s → x ⊓ row S.pin s = row (fun i => x ⊓ S.pin i) s

variable {S T : Stencil E} {x : E}

lemma Chain.striped (h : S.Chain) (x : E) : S.Striped x := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨i,hi,max⟩ := (toFinite s).exists_maximalFor id s ne
  have e : s = Iic i := Subset.antisymm
    (fun j g => (h j i).elim id (max g))
    (fun j l => hs l hi)
  rw [e,row_principal S.mono,row_principal (fun _ _ l => inf_le_inf le_rfl (S.mono l))]

lemma lower_step {I : Type} [PartialOrder I] {s : Set I} (hs : IsLowerSet s)
    {i} (h : Iio i ⊆ s) : IsLowerSet (insert i s) := by
  rintro j k l (rfl|m)
  · exact l.eq_or_lt.imp_right (fun lk => h lk)
  · exact .inr (hs l m)

lemma striped_scaled {c : ℝ}
    (h : ∀ ⦃s⦄, IsLowerSet s → rk (x ⊓ row S.pin s) = c * rk (row S.pin s)) : S.Striped x := by
  intro s hs
  refine lower_induction (P := fun s => x ⊓ row S.pin s = row (fun i => x ⊓ S.pin i) s)
    (by simp) (fun i s hs hi lt ih => ?_) hs
  rw [row_insert (fun _ => _ ⊓ _), ← ih]
  symm
  refine eq_of_le_of_rk_ge ?_ ?_
  · rw [row_insert]
    exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)
  · have m := rk_sup_add_rk_inf (x ⊓ S.pin i) (x ⊓ row S.pin s)
    have u := S.meet_edge hs hi lt
    have k := h (isLowerSet_Iic i)
    rw [row_principal S.mono] at k
    rw [inf_inf_inf_comm, inf_idem, u, h (isLowerSet_Iio i), k, h hs] at m
    have p := rk_sup_add_rk_inf (S.pin i) (row S.pin s)
    rw [u] at p
    rw [h (lower_step hs lt), row_insert]
    linarith only [m, congrArg (c * ·) p]

/-- Cell increment for an ambient test. -/
def chip (S : Stencil E) (x : E) (i : S.I) :=
  rk (x ⊓ S.pin i) - rk (x ⊓ S.prev i)

/-- Sum the cell increments of stripes. -/
lemma rank_stripes {x : S.I → E} (m : Antitone x) (h : ∀ i, S.Striped (x i))
    {s} (hs : IsLowerSet s) :
    rk (row (fun i => x i ⊓ S.pin i) s) = ∑ i, s.indicator (fun i => S.chip (x i) i) i := by
  let a (i : S.I) := x i ⊓ S.pin i
  let w (i : S.I) := S.chip (x i) i
  refine lower_induction (P := fun s => rk (row a s) = ∑ i, s.indicator w i)
    (by simp [S.zero]) (fun i s hs hi lt ih => ?_) hs
  have e : a i ⊓ row a s = x i ⊓ S.prev i := by
    unfold a
    apply le_antisymm
    · rw [inf_assoc, ← S.meet_edge hs hi lt]
      exact inf_le_inf le_rfl (inf_le_inf le_rfl (row_le fun j hj =>
        inf_le_right.trans (le_row _ hj)))
    · refine le_inf (inf_le_inf le_rfl (S.prev_le i)) ?_
      rw [h i (isLowerSet_Iio i)]
      exact row_le fun j hj =>
        (inf_le_inf (m (mem_Iio.mp hj).le) le_rfl).trans (le_row a (lt hj))
  have v := rk_sup_add_rk_inf (a i) (row a s)
  rw [e] at v
  rw [row_insert,tally_insert hi, ← ih]
  unfold w chip a at *
  linarith only [v]

lemma Striped.rank (h : S.Striped x) {s} (hs : IsLowerSet s) :
    rk (x ⊓ row S.pin s) = ∑ i, s.indicator (S.chip x) i := by
  rw [h hs]
  exact rank_stripes antitone_const (fun _ => h) hs

structure Cross (S T : Stencil E) : Prop where
  fst {s} (hs : IsLowerSet s) : T.Striped (row S.pin s)
  snd {t} (ht : IsLowerSet t) : S.Striped (row T.pin t)

lemma Cross.fst_pin (h : Cross S T) (i) : T.Striped (S.pin i) := by
  rw [← row_principal S.mono]
  exact h.fst (isLowerSet_Iic _)

lemma Cross.flip (h : Cross S T) : Cross T S := ⟨h.snd, h.fst⟩

lemma Chain.cross (h : S.Chain) (k : T.Chain) : Cross S T :=
  ⟨fun _ => k.striped _, fun _ => h.striped _⟩

def cells (S T : Stencil E) : S.I × T.I → E := fun (i,j) => S.pin i ⊓ T.pin j

lemma Cross.rect (h : Cross S T) {s t} (hs : IsLowerSet s) (ht : IsLowerSet t) :
    row (cells S T) (s ×ˢ t) = row S.pin s ⊓ row T.pin t := by
  refine le_antisymm (row_le fun _ h => inf_le_inf (le_row _ h.1) (le_row _ h.2)) ?_
  rw [inf_comm, h.snd ht hs]
  refine row_le fun i hi => ?_
  rw [inf_comm, h.fst_pin i ht]
  exact row_le fun j hj => le_row (cells S T) (i := (i,j)) ⟨hi,hj⟩

def massFn (S T : Stencil E) : S.I × T.I → ℝ := fun (i,j) =>
  T.chip (S.pin i) j - T.chip (S.prev i) j

lemma weighs (h : Cross S T) {s} (hs : IsLowerSet s) :
    rk (row (cells S T) s) = ∑ i, s.indicator (massFn S T) i := by
  let r (i : S.I) := {j | (i,j) ∈ s}
  let x i := row T.pin (r i)
  have hr (i) : IsLowerSet (r i) := fun _ _ l => hs ⟨le_rfl,l⟩
  have ax : Antitone x := fun _ _ l => row_mono _ (fun _ => hs ⟨l, le_rfl⟩)
  have e : row (cells S T) s = row (fun i => x i ⊓ S.pin i) univ := by
    apply le_antisymm
    · refine row_le ?_
      rintro ⟨i,j⟩ hij
      change S.pin i ⊓ T.pin j ≤ _
      rw [inf_comm]
      exact (inf_le_inf (le_row T.pin (show j ∈ r i from hij)) le_rfl).trans
        (le_row (fun i => x i ⊓ S.pin i) (mem_univ i))
    · refine row_le fun i _ => ?_
      rw [inf_comm]
      unfold x
      rw [h.fst_pin i (hr i)]
      exact row_le fun j hj => le_row (cells S T) (i := (i,j)) hj
  rw [e, rank_stripes ax (fun i => h.snd (hr i)) isLowerSet_univ,
    indicator_univ, Fintype.sum_prod_type (s.indicator _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold x chip
  rw [inf_comm, inf_comm _ (S.prev i),
    (h.fst_pin i).rank (hr i), (h.fst (isLowerSet_Iio i)).rank (hr i),
    ← Finset.sum_sub_distrib]
  classical
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : (i,j) ∈ s <;> simp [r, hij, massFn]

def Cross.pair (h : Cross S T) : Stencil E where
  I := S.I × T.I
  order := inferInstance
  fin := inferInstance
  pin := cells S T
  mono := fun _ _ l => inf_le_inf (S.mono l.1) (T.mono l.2)
  full := by simpa [S.full,T.full] using h.rect isLowerSet_univ isLowerSet_univ
  wt := massFn S T
  mass hs := weighs h hs
  unit := S.unit

lemma Cross.split (h : Cross S T) (hs : S.Split) (ht : T.Split) : h.pair.Split :=
  fun _ _ l => Prod.ext (hs l.1) (ht l.2)

end Stencil

end OAI.NumberTheory.Langlands.BlochKato.Sheets
