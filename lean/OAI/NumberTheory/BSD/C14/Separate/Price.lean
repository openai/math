module

public import OAI.NumberTheory.BSD.C14.Separate.Market

/-!
# Price calculus
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR

variable {σ : Type*} {B : Bank σ} {V : Type*} {I J : Finset ℕ}
    {p q : V → B.X}

lemma Input.mono (h : Input B I p) (hIJ : I ⊆ J) : Input B J p :=
  fun v => (h v).mono (bits_mono hIJ)

lemma Input.act (h : Input B I p) {g : Gate} (hg : g.On I) :
    Input B I (fun v => B.act g (p v)) :=
  fun v => (h v).act hg le_rfl

namespace Market
variable (M : Market B V)

lemma extend (h : Input B I p) (hIJ : I ⊆ J) : M.price J p = M.price I p := by
  simpa [Finset.union_sdiff_of_subset hIJ] using
    M.external h (show Disjoint I (J \ I) from Finset.disjoint_sdiff) (B.step_zero _)

lemma reproduce {x : B.X} (hx : B.Step (bits I) x) : M.price I (fun _ => x) = x := by
  simpa [M.zero] using M.external
    (show Input B ∅ (fun _ => (0:B.X)) from fun _ => B.step_zero _)
    (by simp) hx

lemma gap_bound (hp : Input B I p) (hq : Input B I q) {c : ℝ}
    (h : ∀ v, gap (p v) (q v) ≤ c) :
    gap (M.price I p) (M.price I q) ≤ c := by
  have hu : Input B I (p ⊓ q) := fun v => (hp v).inf (hq v)
  apply le_trans _ (M.trace hp hu h)
  exact sub_le_sub_left
    (len_mono (le_inf (M.mono hu hp inf_le_left) (M.mono hu hq inf_le_right))) _

lemma d1_bound (hp : Input B I p) (hq : Input B I q) {c : ℝ}
    (h : ∀ v, d1 (p v) (q v) ≤ c) :
    d1 (M.price I p) (M.price I q) ≤ 2 * c := by
  rw [two_mul]
  refine add_le_add (M.gap_bound hp hq fun v => (gap_le_d1 ..).trans (h v))
    (M.gap_bound hq hp fun v => (gap_le_d1 ..).trans ?_)
  rw [d1_comm]; exact h v

lemma lower (hp : Input B I p) {c : ℝ} (h : ∀ v, -c ≤ len (p v)) :
    -c ≤ len (M.price I p) := by
  have hz : Input B I (fun _ : V => 0) := fun _ => B.step_zero _
  have a : len (M.price I (fun _ => 0)) - len (M.price I p) ≤ c :=
    M.trace hz hp fun v => by rw [len_zero]; linarith [h v]
  rw [M.zero, len_zero] at a
  linarith only [a]

lemma boxed (hp : Input B I p) (h : ∀ v, Boxed (p v)) : Boxed (M.price I p) := by
  have ha (a : ℝ) : B.Step (bits I) (anchor a) := by
    exact ⟨B.on_anchor _ _, B.neutral_anchor _, simple_anchor _⟩
  constructor
  · rw [← M.reproduce (ha (-1))]
    exact M.mono (fun _ => ha _) hp fun v => (h v).1
  · rw [← M.reproduce (ha 1)]
    exact M.mono hp (fun _ => ha _) fun v => (h v).2

end Market
end OAI.NumberTheory.BSD.C14.Separate
