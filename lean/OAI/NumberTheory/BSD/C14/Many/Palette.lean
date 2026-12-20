module

public import OAI.NumberTheory.BSD.C14.Many.Partition

/-!
# Cell palette functoriality

We can select any set of cells in the vertical bin decomposition.
For specialization, since cells are intersections with known lengths
after specializing all packets, they specialize exactly; hence also any
selection specializes exactly. For relabelings, we need only packet
inclusions and depth-downward closed selections: the fresh label does
not enter here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many.Bins

set_option autoImplicit false
open HeckeWeil.AR ShaFiniteness

variable {G H L M : Type*} {d : ℕ} [RankLat L] [RankLat M]
variable (b : Bins G d) (t : Tags G H)

def Down (s : Set b.Ticket) : Prop :=
  ∀ ⦃r : Fin d → G⦄ ⦃i j : b.Idx⦄, (r,i) ∈ s → j ≤ i → (r,j) ∈ s

/-- Valid palette: commuting panels of the given width. -/
def Valid (p : Fin d → H → ℝ → L) : Prop :=
  ∃ a : Fin d → Panel L H, (∀ i, (a i).width = b.W) ∧
    (Pairwise fun i j => (a i).Comm (a j)) ∧ (fun i => (a i).pkt) = p

variable [Fintype G]

/-- A cell selection. -/
def pick (p : Fin d → H → ℝ → L) (s : Set b.Ticket) : L :=
  ⨆ i ∈ s, b.cell t p i

open Classical in
/-- Fraction of cells selected. -/
def share (s : Set b.Ticket) : ℝ :=
  ∑ i, if i ∈ s then (1 : ℝ) / Fintype.card b.Ticket else 0

variable {p : Fin d → H → ℝ → L} {q : Fin d → H → ℝ → M}

lemma le_pick (p : Fin d → H → ℝ → L) {s} {i} (h : i ∈ s) :
    b.cell t p i ≤ b.pick t p s :=
  le_iSup₂_of_le i h le_rfl

lemma map_cell_le {f : L → M} (hf : Monotone f)
    (h : ∀ a x u, f (p a x u) ≤ q a x u) (i) :
    f (b.cell t p i) ≤ b.cell t q i :=
  le_iInf (fun a => le_inf
    ((hf (iInf_le_of_le a inf_le_left)).trans (h ..))
    ((hf (iInf_le_of_le a inf_le_right)).trans (h ..)))

lemma map_pick_le {f : L → M} {g : M → L} (hf : GaloisConnection f g)
    (h : ∀ a x u, f (p a x u) ≤ q a x u) (s) :
    f (b.pick t p s) ≤ b.pick t q s :=
  (hf ..).mpr (iSup₂_le (fun i hi => (hf ..).mp
    ((b.map_cell_le t hf.monotone_l h i).trans (b.le_pick t q hi))))

variable [Nonempty G] [Infinite H]

namespace Valid
variable {b}

lemma cover (hp : b.Valid p) : (⨆ i, b.cell t p i) = ⊤ := by
  obtain ⟨a, hw, hc, rfl⟩ := hp
  exact b.cover t a hw hc

lemma len_cell (hp : b.Valid p) (i) :
    len (b.cell t p i) = total L / Fintype.card b.Ticket := by
  obtain ⟨a, hw, hc, rfl⟩ := hp
  exact b.len_cell t a hw hc i

lemma len_pick (hp : b.Valid p) (s) :
    len (b.pick t p s) = total L * b.share s := by
  classical
  obtain ⟨a, hw, hc, rfl⟩ := hp
  change len ((b.blocks t a hw hc).mask s) = _
  rw [Blocks.len_mask, share, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split
  · rw [mul_one_div]
    exact b.len_cell t a hw hc i
  · rw [mul_zero]

lemma rect_le_pick (hp : b.Valid p) {s} (hs : b.Down s) {r i} (hi : (r,i) ∈ s) :
    b.rect t p (r,i) ≤ b.pick t p s := by
  obtain ⟨a, hw, hc, rfl⟩ := hp
  exact b.rect_le' t a hw hc r i (fun _ hj => b.le_pick _ _ (hs hi hj))

section

variable (hp : b.Valid p) (hq : b.Valid q) {f : L → M} (hf : Monotone f)
    {c : ℝ} (hlen : ∀ x, len (f x) = c * len x) (ht : total M = c * total L)
    (h : ∀ a x u, f (p a x u) ≤ q a x u)
include hp hq hf hlen ht h

lemma map_cell (i) : f (b.cell t p i) = b.cell t q i := by
  apply eq_of_len_eq (b.map_cell_le t hf h i)
  rw [hlen, hp.len_cell, hq.len_cell, ht, mul_div_assoc]

lemma map_pick (s) : f (b.pick t p s) = b.pick t q s := by
  symm
  apply eq_of_len_eq
  · refine iSup₂_le (fun i hi => ?_)
    rw [← hp.map_cell t hq hf hlen ht h i]
    exact hf (b.le_pick t _ hi)
  · rw [hlen, hp.len_pick, hq.len_pick, ht, mul_assoc]

end

/-- Relabeling: to verify inclusion of a selected part in a down-set,
one only needs inclusions of packets on each axis.
In particular, there's no compatibility requirement at the fresh label. -/
lemma map_pick_down (hq : b.Valid q) {f : L → M} {g : M → L} (hf : GaloisConnection f g)
    {s s'} (hs : b.Down s')
    (h : ∀ r i, (r,i) ∈ s → ∃ r', (r',i) ∈ s' ∧
      ∀ a u, f (p a (t.label (r a)) u) ≤ q a (t.label (r' a)) u) :
    f (b.pick t p s) ≤ b.pick t q s' := by
  apply (hf ..).mpr
  refine iSup₂_le ?_
  rintro ⟨r,i⟩ hi
  apply (hf ..).mp
  obtain ⟨r', hi', hle⟩ := h r i hi
  apply le_trans _ (hq.rect_le_pick t hs hi')
  exact le_iInf (fun a =>
    (hf.monotone_l (iInf_le_of_le a inf_le_left)).trans (hle a _))

end Valid

end OAI.NumberTheory.BSD.C14.Many.Bins
