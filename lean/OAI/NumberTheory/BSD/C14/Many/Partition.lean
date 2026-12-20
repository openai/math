module

public import OAI.NumberTheory.BSD.C04.Panel.Rect
public import OAI.NumberTheory.BSD.C14.Many.Bins
import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open HeckeWeil.AR ShaFiniteness

/-- Distinct packet labels and a fresh one. -/
structure Tags (G H : Type*) where
  label : G ↪ H
  fresh : H
  diff (r) : label r ≠ fresh

namespace Bins
variable {G H L : Type*} {d : ℕ} [RankLat L] [Fintype G]
variable (b : Bins G d) (t : Tags G H)

/-- One axis. -/
def slice (pkt : H → ℝ → L) (r : G) (i : Fin b.n) :=
  pkt (t.label r) (b.upper i) ⊓ pkt t.fresh (b.W - b.line i)

variable (pkt : Fin d → H → ℝ → L)

/-- Cell of the vertical bin decomposition. -/
def cell (i : b.Ticket) := ⨅ a, b.slice t (pkt a) (i.1 a) (i.2 a)

/-- Prefix rectangle. -/
def rect (i : b.Ticket) := ⨅ a, pkt a (t.label (i.1 a)) (b.up i.2 a)

lemma cell_le_rect (i) : b.cell t pkt i ≤ b.rect t pkt i :=
  iInf_mono (fun _ => inf_le_left)

variable [Nonempty G] [Infinite H] {x : L}

section Axis
variable (p : Panel L H) (hw : p.width = b.W) (hx : p.Stable x)
include hw hx

omit [Fintype G] [Nonempty G] in
private lemma len_pkt (r : H) {u} (hu : u ∈ Set.Icc 0 b.W) :
    len (x ⊓ p.pkt r u) = len x * (u / b.W) := by
  rw [hx.len_inf_pkt, hw, max_eq_left hu.1, min_eq_right ((div_le_one b.positive).mpr hu.2)]

omit [Fintype G] [Nonempty G] in
private lemma split (r : G) {u} (hu : u ∈ Set.Icc 0 b.W) :
    (x ⊓ p.pkt (t.label r) u) ⊔ (x ⊓ p.pkt t.fresh (b.W - u)) = x := by
  have dis : Disjoint (p.pkt (t.label r) u) (p.pkt t.fresh (b.W - u)) := by
    rw [← hw]
    exact (p.isCompl_pkt (t.diff r) u).disjoint
  apply eq_of_len_eq (sup_le inf_le_left inf_le_left)
  have h := len_val (x ⊓ p.pkt (t.label r) u) (x ⊓ p.pkt t.fresh (b.W - u))
  rw [(dis.mono inf_le_right inf_le_right).eq_bot, len_bot,
    b.len_pkt p hw hx _ hu, b.len_pkt p hw hx _ ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩,
    sub_div, div_self b.positive.ne'] at h
  linarith

omit [Infinite H] hw hx in
private lemma bound {k : ℕ} (hk : k ≤ b.n) : b.line k ∈ Set.Icc 0 b.W :=
  ⟨(b.line_bounds hk).1, (b.line_bounds hk).2.trans b.depth_le⟩

private lemma step (r : G) (i : Fin b.n) :
    (x ⊓ p.pkt (t.label r) (b.upper i)) =
      (x ⊓ p.pkt (t.label r) (b.line i)) ⊔ (x ⊓ b.slice t p.pkt r i) := by
  let lo := p.pkt (t.label r) (b.line i)
  let hi := p.pkt (t.label r) (b.upper i)
  let f := p.pkt t.fresh (b.W - b.line i)
  change x ⊓ hi = x ⊓ lo ⊔ x ⊓ (hi ⊓ f)
  have le : x ⊓ lo ≤ hi :=
    inf_le_right.trans (p.mono _ (b.line_mono (Nat.le_succ _)))
  calc
    x ⊓ hi = (x ⊓ lo ⊔ x ⊓ f) ⊓ hi :=
      congrArg (· ⊓ hi) (b.split t p hw hx r (b.bound i.isLt.le)).symm
    _ = _ := by rw [sup_inf_assoc_of_le _ le, inf_assoc, inf_comm f]

private lemma len_slice (r : G) (i : Fin b.n) :
    len (x ⊓ b.slice t p.pkt r i) = len x / ((Fintype.card G : ℝ) * b.n) := by
  let lo := p.pkt (t.label r) (b.line i)
  have h := len_val (x ⊓ lo) (x ⊓ b.slice t p.pkt r i)
  have dis : Disjoint lo (p.pkt t.fresh (b.W - b.line i)) := by
    rw [← hw]
    exact (p.isCompl_pkt (t.diff r) _).disjoint
  have dis' : Disjoint (x ⊓ lo) (x ⊓ b.slice t p.pkt r i) :=
    dis.mono inf_le_right (inf_le_right.trans inf_le_right)
  rw [dis'.eq_bot,
    len_bot, ← b.step t p hw hx r i, upper,
    b.len_pkt p hw hx _ (b.bound i.isLt), b.len_pkt p hw hx _ (b.bound i.isLt.le),
    b.line_step, add_div] at h
  have e : b.mesh / b.W = 1 / ((Fintype.card G : ℝ) * b.n) := by
    rw [mesh, depth]
    have hw := b.positive
    field_simp
  rw [e, mul_add, mul_one_div] at h
  linarith

private lemma fill (r : G) (k : ℕ) (hk : k ≤ b.n) {u : L}
    (h : ∀ i : Fin b.n, i.val < k → x ⊓ b.slice t p.pkt r i ≤ u) :
    x ⊓ p.pkt (t.label r) (b.line k) ≤ u := by
  induction k with
  | zero => simp [b.line_zero]
  | succ k ih =>
    rw [← show b.upper ⟨k, hk⟩ = b.line (k+1) from rfl, b.step t p hw hx r]
    exact sup_le (ih (Nat.le_of_succ_le hk) (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h _ (Nat.lt_succ_self k))

end Axis

section Multi
variable (p : Fin d → Panel L H)
  (hw : ∀ a, (p a).width = b.W) (hc : Pairwise fun a a' => (p a).Comm (p a'))
include hw hc

local notation "φ" => (fun a => Panel.pkt (p a))

private lemma fill_all (r : Fin d → G) (i : b.Idx) (s : Finset (Fin d))
    (hx : ∀ a ∈ s, (p a).Stable x) {u : L}
    (h : ∀ j : b.Idx, j ≤ i → x ⊓ (s.inf fun a => b.slice t (p a).pkt (r a) (j a)) ≤ u) :
    x ⊓ Panel.fRect p s (t.label ∘ r) (b.up i) ≤ u := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using h i le_rfl
  | @insert a s ha ih =>
    have ne {c} (h : c ∈ s) : c ≠ a := fun e => ha (e ▸ h)
    rw [Panel.fRect_insert, inf_comm (Panel.pkt ..), ← inf_assoc]
    have hs := Panel.stable_fRect (P := p) (fun c h => hc (ne h).symm)
      (t.label ∘ r) (b.up i)
    apply b.fill t (p a) (hw a) ((hx a (Finset.mem_insert_self ..)).inf hs) (r a) _ (i a).isLt
    intro k hk
    rw [inf_right_comm]
    apply ih
    · intro c cs
      exact (hx c (Finset.mem_insert_of_mem cs)).inf ((hc (ne cs) _ _).inf (hc (ne cs) _ _))
    · intro j hj
      let j' := Function.update j a k
      have here : j' a = k := Function.update_self ..
      have there {c} (hn : c ≠ a) : j' c = j c := Function.update_of_ne hn ..
      have le : j' ≤ i := by
        intro c
        by_cases e : c = a
        · subst c; rw [here]; exact Nat.le_of_lt_succ hk
        · rw [there e]; exact hj c
      specialize h j' le
      have eq : (s.inf fun c => b.slice t (p c).pkt (r c) (j' c)) =
          s.inf fun c => b.slice t (p c).pkt (r c) (j c) :=
        Finset.inf_congr rfl (fun c cs => by rw [there (ne cs)])
      rw [Finset.inf_insert, here, eq, ← inf_assoc] at h
      exact h

/-- A prefix rectangle is generated by its cells, also after intersecting
with a stable cut. -/
lemma rect_le (hx : ∀ a, (p a).Stable x) (r) (i : b.Idx) {u}
    (h : ∀ j, j ≤ i → b.cell t φ (r,j) ⊓ x ≤ u) : b.rect t φ (r,i) ⊓ x ≤ u := by
  rw [inf_comm]
  change x ⊓ Panel.rect p (t.label ∘ r) (b.up i) ≤ _
  rw [← Panel.fRect_univ]
  apply b.fill_all t p hw hc r i _ (fun a _ => hx a)
  intro j hj
  rw [inf_comm]
  simp [Finset.inf_eq_iInf]
  exact h j hj

lemma rect_le' (r) (i : b.Idx) {u}
    (h : ∀ j, j ≤ i → b.cell t φ (r,j) ≤ u) : b.rect t φ (r,i) ≤ u := by
  simpa using b.rect_le t p hw hc (fun _ => Panel.stable_top _) r i
    (fun j hj => inf_le_left.trans (h j hj))

lemma cover : (⨆ i, b.cell t φ i) = ⊤ := by
  let k : Fin b.n := ⟨b.n - 1, Nat.sub_lt b.nonzero Nat.one_pos⟩
  have end_ : b.upper k = b.depth := by
    unfold upper
    rw [show k.val + 1 = b.n from Nat.sub_add_cancel b.nonzero, b.line_end]
  let coarse := Panel.blocksRect hc (fun _ => t.label) (fun _ _ => b.upper k) (fun a => by
    rw [hw a, end_, max_eq_left b.depth_pos.le, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, depth]
    field_simp)
  apply top_unique
  rw [← coarse.cover]
  refine iSup_le (fun r => b.rect_le' t p hw hc r (fun _ => k) (fun j _ => ?_))
  exact le_iSup (b.cell t φ) (r,j)

private lemma len_all (i : b.Ticket) (s : Finset (Fin d))
    (hx : ∀ a ∈ s, (p a).Stable x) :
    len (x ⊓ (s.inf fun a => b.slice t (p a).pkt (i.1 a) (i.2 a))) =
      len x / (((Fintype.card G : ℝ) * b.n) ^ s.card) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.inf_insert, ← inf_assoc, ih, b.len_slice t _ (hw a) (hx a (by simp)),
      Finset.card_insert_of_notMem ha, pow_succ', ← div_mul_eq_div_div]
    intro c cs
    have h : (p c).Comm (p a) := hc (fun e => ha (e ▸ cs))
    exact (hx c (Finset.mem_insert_of_mem cs)).inf ((h _ _).inf (h _ _))

lemma len_inf_cell (hx : ∀ a, (p a).Stable x) (i) :
    len (b.cell t φ i ⊓ x) = len x / Fintype.card b.Ticket := by
  rw [inf_comm]
  simpa [cell, Ticket, Idx, Finset.inf_eq_iInf, mul_pow]
    using b.len_all t p hw hc i Finset.univ (fun a _ => hx a)

lemma len_cell (i) :
    len (b.cell t φ i) = total L / Fintype.card b.Ticket := by
  simpa using b.len_inf_cell t p hw hc (fun _ => Panel.stable_top _) i

def blocks : Blocks L b.Ticket where
  block := b.cell t φ
  cover := b.cover t p hw hc
  mass := by
    simp only [b.len_cell t p hw hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hn : (0:ℝ) < Fintype.card b.Ticket := Nat.cast_pos.mpr Fintype.card_pos
    field_simp

end Multi

end Bins

end OAI.NumberTheory.BSD.C14.Many
