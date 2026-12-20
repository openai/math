module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Pair

/-!
# Finite coupling loss
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


namespace Coupling

open OAI.NumberTheory.HeckeWeil.AR Finset Filter
open scoped Topology

/-- A block with a slot, together with cylinder extension to a product. -/
structure Flank (L : Type*) [ValLat L] where
  host : L
  cyl : L → L
  join : ∀ ⦃X Y⦄, X ≤ host → Y ≤ host → cyl (X ⊔ Y) = cyl X ⊔ cyl Y
  good : L → Prop
  on : ∀ ⦃X⦄, good X → X ≤ host
  nonneg : ∀ X : L, 0 ≤ len X
  Index : Type
  early : Filter Index
  neBot : early.NeBot
  slot : Index → L
  slot_on : ∀ v, slot v ≤ host
  good_slot : ∀ ⦃X⦄, good X → ∀ v, good (X ⊓ slot v)
  loss : L → ℝ
  tends : ∀ ⦃X⦄, good X → Tendsto (fun v => gap X (slot v)) early (𝓝 (loss X))
  sup_loss : ∀ ⦃X⦄, good X → ∀ v, gap X (slot v) ≤ loss X

attribute [instance] Flank.neBot

variable {L : Type*} [ValLat L]

namespace Flank

variable (A B : Flank L)

lemma mono {X Y : L} (h : X ≤ Y) (hy : Y ≤ A.host) : A.cyl X ≤ A.cyl Y :=
  (le_sup_left (b := A.cyl Y)).trans (by rw [← A.join (h.trans hy) hy, sup_eq_right.mpr h])

lemma loss_nonneg {X : L} (h : A.good X) : 0 ≤ A.loss X :=
  ge_of_tendsto' (A.tends h) (fun _ => gap_nonneg _ _)

lemma loss_mono {X Y : L} (hx : A.good X) (hy : A.good Y) (h : X ≤ Y) :
    A.loss X ≤ A.loss Y :=
  le_of_tendsto_of_tendsto' (A.tends hx) (A.tends hy) (fun _ => gap_mono_left h _)

/-- Recursive budget: slots, successively placed sufficiently early,
will exhaust the family. -/
def Budget : ℕ → (ℕ → L) → Prop
  | 0, X => ∀ i, len (X i) = 0
  | n+1, X => ∀ᶠ v in A.early, Budget n (fun i => X i ⊓ A.slot v)

lemma budget_loss (n : ℕ) (X : ℕ → L) (hx : ∀ i, A.good (X i)) (hb : A.Budget n X)
    (i : ℕ) : len (X i) ≤ n * A.loss (X i) := by
  induction n generalizing X with
  | zero =>
    rw [Budget] at hb
    simp [hb i]
  | succ n ih =>
    rw [Budget] at hb
    obtain ⟨v,hv⟩ := hb.exists
    have hg := A.good_slot (hx i) v
    have step := (ih _ (fun j => A.good_slot (hx j) v) hv).trans
      (mul_le_mul_of_nonneg_left (A.loss_mono hg (hx i) inf_le_left) (Nat.cast_nonneg n))
    have loss := A.sup_loss (hx i) v
    rw [gap_eq] at loss
    rw [Nat.cast_succ]
    linarith only [loss, step]

end Flank

/-- Descending refinements on one side, with incidence implications to
right slots that are nearly maximizing image for any prescribed test family. -/
def Refinable (A B : Flank L) (D : L) : Prop :=
  ∀ d : ℕ, ∀ Y : ℕ → L, (∀ i, B.good (Y i)) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ v in A.early, ∃ n, ∃ f : ℕ → L,
      f 0 = A.host ∧ f n = A.slot v ∧
      ∀ j < n, f (j+1) ≤ f j ∧
        ∃ T ≤ B.host, D ⊓ A.cyl (f j) ≤ A.cyl (f (j+1)) ⊔ B.cyl T ∧
          (∀ i < d, B.loss (Y i) - ε ≤ gap (Y i) T)

structure Coupled (A B : Flank L) (D : L) : Prop where
  rect : ∀ ⦃X Y S T⦄, X ≤ A.host → Y ≤ B.host → S ≤ A.host → T ≤ B.host →
      gap (A.cyl X ⊓ B.cyl Y) (A.cyl S ⊔ B.cyl T) = gap X S * gap Y T
  left : Refinable A B D
  right : Refinable B A D

namespace Coupled
variable {A B : Flank L} {D : L}

lemma flip (h : Coupled A B D) : Coupled B A D where
  rect := by
    intro X Y S T hx hy hs ht
    rw [inf_comm, sup_comm, h.rect hy hx ht hs, mul_comm]
  left := h.right
  right := h.left

/-- Total rank violating incidence. -/
def phi (d : ℕ) (D : L) (W : ℕ → L) := ∑ i ∈ range d, gap (W i) D

lemma phi_nonneg (d : ℕ) (D : L) (W : ℕ → L) : 0 ≤ phi d D W :=
  sum_nonneg fun _ _ => gap_nonneg _ _

private lemma contain_inf
    {X Y W : ℕ → L} (hx : ∀ i, X i ≤ A.host)
    (hw : ∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j))
    {T : L} (ht : T ≤ A.host) (i j : ℕ) :
    A.cyl (X i ⊓ T) ⊓ B.cyl (Y j) ≤ W (i+j) ⊓ A.cyl T :=
  le_inf ((inf_le_inf (A.mono inf_le_left (hx i)) le_rfl).trans (hw _ _))
    (inf_le_left.trans (A.mono inf_le_right ht))

private lemma chain (h : Coupled A B D)
    (d : ℕ) (X Y W : ℕ → L)
    (hx : ∀ i, X i ≤ A.host) (hy : ∀ i, Y i ≤ B.host)
    (hw : ∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j))
    (r : ℕ → ℝ) (n : ℕ) (f : ℕ → L) (h0 : f 0 = A.host)
    (hf : ∀ j < n, f (j+1) ≤ f j ∧
        ∃ T ≤ B.host, D ⊓ A.cyl (f j) ≤ A.cyl (f (j+1)) ⊔ B.cyl T ∧
          (∀ i < d, r i ≤ gap (Y i) T)) :
    f n ≤ A.host ∧
    pair d (fun i => gap (X i) (f n)) r +
      phi d D (fun i => W i ⊓ A.cyl (f n)) ≤ phi d D W := by
  induction n with
  | zero =>
    rw [h0]
    have z : (fun i => gap (X i) A.host) = 0 := funext fun i => gap_of_le (hx i)
    rw [z, pair_zero_left, zero_add]
    exact ⟨le_rfl, sum_le_sum (fun _ _ => gap_mono_left inf_le_left _)⟩
  | succ n ih =>
    obtain ⟨hon, prev⟩ := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    obtain ⟨hstep, T, ht, hrect, hr⟩ := hf n (Nat.lt_succ_self _)
    have hon' := hstep.trans hon
    refine ⟨hon', ?_⟩
    have decomp : (fun i => gap (X i) (f (n+1))) =
        (fun i => gap (X i) (f n)) + (fun i => gap (X i ⊓ f n) (f (n+1))) :=
      funext fun i => gap_chain (X i) hstep
    rw [decomp, pair_add_left, add_assoc]
    refine le_trans (add_le_add le_rfl ?_) prev
    let a := fun i => gap (X i ⊓ f n) (f (n+1))
    have bound : pair d a r ≤ pair d a (fun i => gap (Y i) T) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr _ ?_) (gap_nonneg _ _)
      rw [mem_range] at hi
      omega
    have stair := staircase _ _ _ _ A.join h.rect d
      (fun i => X i ⊓ f n) Y (fun i => W i ⊓ A.cyl (f n))
      (fun i => inf_le_left.trans (hx i)) hy (contain_inf hx hw hon) (f (n+1)) T hon' ht
    refine (add_le_add (bound.trans stair) le_rfl).trans ?_
    unfold phi
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => gap_project ?_ (inf_le_inf le_rfl (A.mono hstep hon))
      (inf_le_right.trans le_sup_left)
    exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans hrect

/-- Main recursion assertion. -/
private def Claim (L : Type*) [ValLat L] (d n m : ℕ) : Prop :=
  ∀ {A B : Flank L} {D : L}, Coupled A B D →
    ∀ X Y W : ℕ → L,
    (∀ i, A.good (X i)) → (∀ i, B.good (Y i)) →
    (∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j)) →
    A.Budget n X → B.Budget m Y →
    ((n:ℝ) + m - 1) * pair d (len ∘ X) (len ∘ Y) ≤ n*m*phi d D W

private lemma recurse (h : Coupled A B D) (d n m : ℕ) (ih : Claim L d n m)
    (X Y W : ℕ → L)
    (hx : ∀ i, A.good (X i)) (hy : ∀ i, B.good (Y i))
    (hw : ∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j))
    (ha : A.Budget (n+1) X) (hb : B.Budget m Y) :
    let z := pair d (A.loss ∘ X) (B.loss ∘ Y)
    z ≤ phi d D W ∧
    ((n:ℝ) + m - 1) * pair d (len ∘ X - A.loss ∘ X) (len ∘ Y) ≤
      n*m*(phi d D W - z) := by
  have ax i := A.on (hx i)
  have ay i := B.on (hy i)
  let P (g : ℕ → ℝ) := ((n:ℝ) + m - 1) * pair d (len ∘ X - g) (len ∘ Y)
  let R (z : ℝ) := (n:ℝ)*m*(phi d D W - z)
  let s : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | pair d p.1 p.2 ≤ phi d D W ∧ P p.1 ≤ R (pair d p.1 p.2)}
  have closed : IsClosed s := by
    have cp : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => pair d p.1 p.2) :=
      continuous_iff_continuousAt.mpr fun _ =>
        pair_tendsto continuous_fst.continuousAt continuous_snd.continuousAt
    have cP : Continuous P :=
      continuous_iff_continuousAt.mpr fun _ =>
        tendsto_const_nhds.mul (pair_tendsto (tendsto_const_nhds.sub tendsto_id)
          tendsto_const_nhds)
    have cR : Continuous R := continuous_const.mul (continuous_const.sub continuous_id)
    exact (isClosed_le cp continuous_const).inter
      (isClosed_le (cP.comp continuous_fst) (cR.comp cp))
  let r (ε : ℝ) i := B.loss (Y i) - ε
  have rt : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 (B.loss ∘ Y)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [r, Function.comp_apply, id_eq, sub_zero] using (tendsto_const_nhds (x := B.loss (Y i))).sub
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  change (A.loss ∘ X, B.loss ∘ Y) ∈ s
  refine closed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds rt) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let g v i := gap (X i) (A.slot v)
  have gt : Tendsto g A.early (𝓝 (A.loss ∘ X)) :=
    tendsto_pi_nhds.mpr fun i => A.tends (hx i)
  refine closed.mem_of_tendsto (gt.prodMk_nhds tendsto_const_nhds) ?_
  rw [Flank.Budget] at ha
  filter_upwards [ha, h.left d Y hy ε hε] with v ba hv
  obtain ⟨n',f,h0,hend,hf⟩ := hv
  have z := (h.chain d X Y W ax ay hw (r ε) n' f h0 hf).2
  rw [hend] at z
  let X' i := X i ⊓ A.slot v
  let W' i := W i ⊓ A.cyl (A.slot v)
  have k := ih h X' Y W' (fun i => A.good_slot (hx i) v) hy
    (contain_inf ax hw (A.slot_on v)) ba hb
  have eg : len ∘ X' = len ∘ X - g v := by
    funext i
    change len (X i ⊓ A.slot v) = len (X i) - gap (X i) (A.slot v)
    rw [gap_eq, sub_sub_cancel]
  rw [eg] at k
  exact ⟨(le_add_of_nonneg_right (phi_nonneg d D W')).trans z,
    k.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr z) (by positivity))⟩

private lemma claim (d n m : ℕ) : Claim L d n m := by
  induction z : n + m using Nat.strong_induction_on generalizing n m with
  | h k ih =>
    intro A B D h X Y W hx hy hw ha hb
    cases n with
    | zero =>
      rw [Flank.Budget] at ha
      have : len ∘ X = 0 := funext ha
      simp [this]
    | succ n =>
    cases m with
    | zero =>
      rw [Flank.Budget] at hb
      have : len ∘ Y = 0 := funext hb
      simp [this]
    | succ m =>
    have ih₁ : Claim L d n (m+1) := ih (n+(m+1)) (by omega) n (m+1) rfl
    have ih₂ : Claim L d m (n+1) := ih (m+(n+1)) (by omega) m (n+1) rfl
    obtain ⟨gain,hl⟩ := h.recurse d n (m+1) ih₁ X Y W hx hy hw ha hb
    have hw' (i j) : B.cyl (Y i) ⊓ A.cyl (X j) ≤ W (i+j) := by
      rw [inf_comm, Nat.add_comm]; exact hw _ _
    obtain ⟨-,hr⟩ := h.flip.recurse d m (n+1) ih₂ Y X W hy hx hw' hb ha
    refine pair_bound (by exact_mod_cast Nat.succ_pos n) (by exact_mod_cast Nat.succ_pos m)
      (fun _ => A.nonneg _) (fun _ => B.nonneg _)
      (A.budget_loss _ _ hx ha) (B.budget_loss _ _ hy hb)
      gain ?_ ?_
    · rw [show (↑(n+1):ℝ)-1 = ↑n by simp]
      exact hl
    · rw [show (↑(m+1):ℝ)-1 = ↑m by simp]
      exact hr

/-- If testing cuts `W` against the diagonal, the total loss is bounded
from below by a fraction of the reverse-paired ranks of two families.
It suffices that family rectangles lie inside the testing cuts indexed
by the sum. The budgets are *numbers* of generic slots exhausting the
two families; the fraction for positive budgets is `(n+m-1)/(n*m)`.
-/
lemma loss_bound (h : Coupled A B D) (d n m : ℕ)
    (X Y W : ℕ → L)
    (hx : ∀ i, A.good (X i)) (hy : ∀ i, B.good (Y i))
    (hw : ∀ i j, A.cyl (X i) ⊓ B.cyl (Y j) ≤ W (i+j))
    (ha : A.Budget n X) (hb : B.Budget m Y) :
    ((n:ℝ) + m - 1) * pair d (len ∘ X) (len ∘ Y) ≤ n*m*phi d D W :=
  claim d n m h X Y W hx hy hw ha hb

end Coupled
end Coupling
end OAI.NumberTheory.BSD.RADCOM.C09
