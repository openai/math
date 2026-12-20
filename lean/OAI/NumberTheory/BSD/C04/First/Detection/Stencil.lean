module
public import OAI.NumberTheory.BSD.C04.Assembly.Index
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Detecting index cuts in a rank lattice

The pure-prime cuts are already known. At each index we have a family of
kernel candidates of the correct rank, containing the pure-prime cut.
There must be some candidate if the desired corank is positive.

The detection condition `Rules.step`: if we add a fresh wall starting in
positive corank, we can enlarge some kernel candidate by a specified cut,
reaching the desired length (or more). Moreover that cut is **in every
kernel candidate at every index** having at least the new wall value in
that coordinate. In contrast to projection rules between residuals, this
is an absolute test — no relation on any other entries. This
condition will be proved by wall detection, one marked axis and no
incurrence of bills on the original walls.

We show that such data give specified cuts of the right rank and with the
join rule, equal to every kernel candidate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First
open HeckeWeil.AR

/-- Induct on support, adding one fresh entry at a time. -/
lemma nonneg_induction {α β : Type*} [AddZeroClass β] [PartialOrder β]
    {P : (α →₀ β) → Prop} (zero : P 0)
    (add : ∀ f, 0 ≤ f → P f → ∀ i, f i = 0 → ∀ t, 0 < t → P (f + Finsupp.single i t))
    (f) : 0 ≤ f → P f := by
  classical
  induction f using Finsupp.induction₂ with
  | zero => exact fun _ => zero
  | add_single i t f hi ht ih =>
    intro h
    have hi := Finsupp.notMem_support_iff.mp hi
    have hf : 0 ≤ f := by
      intro j
      obtain rfl|hne := eq_or_ne j i
      · simp [hi]
      · simpa [hne.symm] using h j
    have hnt : 0 ≤ t := by simpa [hi] using h i
    exact add f hf (ih hf) i hi t (hnt.lt_of_ne' ht)

/-- Input data for index detection. -/
structure Stencil (ι : Type) (pr : Set Nat.Primes) (L : Type*) where
  /-- Pure prime cut -/
  pureCut : (pr →₀ ℝ) → L
  /-- Candidates (projection kernels) -/
  Ker : TIndex ι pr → L → Prop

namespace Stencil

variable {ι : Type} {pr : Set Nat.Primes} {L : Type*} [RankLat L]

/-- Largest cut contained in all kernel candidates where the thickness
of this wall is at least `t` (if `t` is positive). -/
def wall (m : Stencil ι pr L) (w : Wall ι) (t : ℚ) : L :=
  if 0 < t then
    ⨅ ξ : TIndex ι pr, ⨅ (_ : 0 ≤ ξ), ⨅ (_ : t ≤ ξ.1 w), ⨅ K, ⨅ (_ : m.Ker ξ K), K
  else ⊥

/-- The index cut. -/
def cut (m : Stencil ι pr L) (ξ : TIndex ι pr) : L :=
  m.pureCut ξ.2 ⊔ ⨆ w, m.wall w (ξ.1 w)

variable {m : Stencil ι pr L} {ξ : TIndex ι pr}

theorem le_wall {w : Wall ι} {t : ℚ} (ht : 0 < t) {x : L} :
    x ≤ m.wall w t ↔ ∀ ξ, 0 ≤ ξ → t ≤ ξ.1 w → ∀ K, m.Ker ξ K → x ≤ K := by
  simp only [wall, ite_eq_left ht, le_iInf_iff]

theorem wall_le {w : Wall ι} {t : ℚ} (hξ : 0 ≤ ξ) (h : t ≤ ξ.1 w) {K}
    (hK : m.Ker ξ K) :
    m.wall w t ≤ K := by
  by_cases ht : 0 < t
  · exact (le_wall ht).mp le_rfl ξ hξ h K hK
  · rw [wall, ite_eq_right ht]
    exact bot_le

theorem wall_mono (m : Stencil ι pr L) (w : Wall ι) : Monotone (m.wall w) := by
  intro t t' h
  by_cases ht : 0 < t
  · exact (le_wall (ht.trans_le h)).mpr fun _ hξ hξ' _ => wall_le hξ (h.trans hξ')
  · rw [wall, ite_eq_right ht]
    exact bot_le

theorem le_cut {w : Wall ι} {t : ℚ} (h : t ≤ ξ.1 w) :
    m.wall w t ≤ m.cut ξ :=
  le_sup_of_le_right (le_iSup_of_le w (m.wall_mono w h))

theorem cut_pure (m : Stencil ι pr L) (f : pr →₀ ℝ) : m.cut (0,f) = m.pureCut f := by
  simp [cut, wall]

/-- Rules ensuring successful detection by the stencil.
`sp` is the predicate of being a specified cut; `r` is the desired corank. -/
structure Rules (m : Stencil ι pr L) (sp : L → Prop) (r : TIndex ι pr → ℝ) : Prop where
  sup_sp {x y} : sp x → sp y → sp (x ⊔ y)
  nonneg {ξ : TIndex ι pr} : 0 ≤ ξ → 0 ≤ r ξ
  pure_sup (f g) : m.pureCut (f ⊔ g) = m.pureCut f ⊔ m.pureCut g
  pure_zero : m.pureCut 0 = ⊥
  pure_sp {f} (hf : 0 ≤ f) : sp (m.pureCut f)
  pure_rank {f} (hf : 0 ≤ f) : total L - len (m.pureCut f) = r (0,f)
  ker {ξ : TIndex ι pr} (hξ : 0 ≤ ξ) {K} (hK : m.Ker ξ K) :
    m.pureCut ξ.2 ≤ K ∧ total L - len K = r ξ
  enough {ξ : TIndex ι pr} (hξ : 0 ≤ ξ) (hr : 0 < r ξ) : ∃ K, m.Ker ξ K
  step {ξ : TIndex ι pr} (hξ : 0 ≤ ξ) (hr : 0 < r ξ) (w : Wall ι)
      (hw : ξ.1 w = 0) (t : ℚ) (ht : 0 < t) :
    ∃ K x, m.Ker ξ K ∧ sp x ∧
      (r ξ - r (ξ + TIndex.wall w t) ≤ len (K ⊔ x) - len K) ∧
      (∀ ζ : TIndex ι pr, 0 ≤ ζ → t ≤ ζ.1 w → ∀ K', m.Ker ζ K' → x ≤ K')

namespace Rules

variable {sp : L → Prop} {r : TIndex ι pr → ℝ} (d : m.Rules sp r)
include d

theorem cut_zero : m.cut 0 = ⊥ :=
  (m.cut_pure 0).trans d.pure_zero

theorem cut_sup (ξ ζ) : m.cut (ξ ⊔ ζ) = m.cut ξ ⊔ m.cut ζ := by
  unfold cut
  rw [Prod.snd_sup, Prod.fst_sup, d.pure_sup, sup_sup_sup_comm (m.pureCut ξ.2) _
    (m.pureCut ζ.2), ← iSup_sup_eq]
  refine congrArg (_ ⊔ ·) (iSup_congr fun w => ?_)
  exact (m.wall_mono w).map_sup ..

theorem monotone : Monotone m.cut := by
  intro _ _ h
  rw [← sup_eq_right, ← d.cut_sup, sup_eq_right.mpr h]

private theorem cut_le (hξ : 0 ≤ ξ) {K} (hK : m.Ker ξ K) : m.cut ξ ≤ K :=
  sup_le (d.ker hξ hK).1 (iSup_le fun _ => wall_le hξ le_rfl hK)

private theorem eq_ker_of_rank (hξ : 0 ≤ ξ) (h : total L - len (m.cut ξ) = r ξ)
    {K} (hK : m.Ker ξ K) : m.cut ξ = K :=
  eq_of_len_eq (d.cut_le hξ hK) (sub_right_injective (h.trans (d.ker hξ hK).2.symm))

private theorem rank_bound (hξ : 0 ≤ ξ) :
    r ξ ≤ total L - len (m.cut ξ) := by
  rcases lt_or_ge 0 (r ξ) with h | h
  · obtain ⟨K, hK⟩ := d.enough hξ h
    rw [← (d.ker hξ hK).2]
    exact sub_le_sub_left (len_mono (d.cut_le hξ hK)) _
  · exact h.trans (sub_nonneg.mpr (len_le_total _))

private theorem full (hξ : 0 ≤ ξ) {x : L} (hx : x ≤ m.cut ξ)
    (hs : sp x) (hl : total L - len x ≤ r ξ) :
    sp (m.cut ξ) ∧ total L - len (m.cut ξ) = r ξ := by
  have e := d.rank_bound hξ
  obtain rfl : x = m.cut ξ := eq_of_len hx ((sub_le_sub_iff_left _).mp (hl.trans e))
  exact ⟨hs, hl.antisymm e⟩

private theorem induction_step (hξ : 0 ≤ ξ)
    (hs : sp (m.cut ξ)) (hl : total L - len (m.cut ξ) = r ξ)
    (w : Wall ι) (hw : ξ.1 w = 0) (t : ℚ) (ht : 0 < t) :
    let ζ := ξ + TIndex.wall w t
    sp (m.cut ζ) ∧ total L - len (m.cut ζ) = r ζ := by
  intro ζ
  have hle : ξ ≤ ζ := le_add_of_nonneg_right ((TIndex.wall_nonneg ..).mpr ht.le)
  have hζ := hξ.trans hle
  rcases le_or_gt (r ξ) 0 with hr | hr
  · exact d.full hζ (d.monotone hle) hs ((hl.le.trans hr).trans (d.nonneg hζ))
  obtain ⟨K, x, hK, hx, hgain, hk⟩ := d.step hξ hr w hw t ht
  obtain rfl := d.eq_ker_of_rank hξ hl hK
  have htζ : t ≤ ζ.1 w := by simp [ζ, hw]
  refine d.full hζ (sup_le (d.monotone hle) (((le_wall ht).mpr hk).trans (le_cut htζ)))
    (d.sup_sp hs hx) ?_
  rw [← hl, sub_right_comm] at hgain
  exact sub_le_comm.mp ((sub_le_sub_iff_right _).mp hgain)

/-- Detection induction. -/
theorem detect (hξ : 0 ≤ ξ) :
    sp (m.cut ξ) ∧ total L - len (m.cut ξ) = r ξ := by
  obtain ⟨i,f⟩ := ξ
  have hf : 0 ≤ f := hξ.2
  refine nonneg_induction (P := fun i => sp (m.cut (i,f)) ∧
    total L - len (m.cut (i,f)) = r (i,f)) ?_ ?_ i hξ.1
  · rw [m.cut_pure]
    exact ⟨d.pure_sp hf, d.pure_rank hf⟩
  · rintro j hj ⟨hs,hl⟩ w hw t ht
    rw [show (j + Finsupp.single w t, f) = (j,f) + TIndex.wall w t from
      Prod.ext rfl (add_zero f).symm]
    exact d.induction_step (ξ := (j,f)) ⟨hj,hf⟩ hs hl w hw t ht

theorem eq_ker (hξ : 0 ≤ ξ) {K} (hK : m.Ker ξ K) : m.cut ξ = K :=
  d.eq_ker_of_rank hξ (d.detect hξ).2 hK

theorem eq_top (hξ : 0 ≤ ξ) (hr : r ξ ≤ 0) : m.cut ξ = ⊤ :=
  eq_of_len le_top (sub_nonpos.mp ((d.detect hξ).2.le.trans hr))

/-- Containment in index cut can be checked on candidates. -/
theorem contains (hξ : 0 ≤ ξ) {x} (h : ∀ K, m.Ker ξ K → x ≤ K) : x ≤ m.cut ξ := by
  rcases le_or_gt (r ξ) 0 with hr | hr
  · exact le_top.trans_eq (d.eq_top hξ hr).symm
  obtain ⟨K, hK⟩ := d.enough hξ hr
  rw [d.eq_ker hξ hK]
  exact h K hK

/-- Change at one prime: join the corresponding absolute thickness. -/
theorem cut_add_prime (hξ : 0 ≤ ξ) (p : pr) {t : ℝ} (ht : 0 ≤ t) :
    m.cut (ξ + TIndex.prime p t) = m.cut ξ ⊔ m.pureCut (Finsupp.single p (ξ.2 p + t)) := by
  classical
  rw [← m.cut_pure, ← d.cut_sup]
  refine congrArg m.cut (Prod.ext ?_ ?_)
  · exact (add_zero _).trans (sup_eq_left.mpr hξ.1).symm
  · ext q
    simp only [Prod.snd_add, Prod.snd_sup, TIndex.prime_snd, Finsupp.add_apply,
      Finsupp.sup_apply, Finsupp.single_apply]
    split
    · subst q
      exact (sup_eq_right.mpr (le_add_of_nonneg_right ht)).symm
    · exact (add_zero _).trans (sup_eq_left.mpr (hξ.2 q)).symm

theorem cut_add_walls (ξ) {u v : Wall ι} (hne : u ≠ v) {s t : ℚ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    m.cut (ξ + TIndex.wall u s + TIndex.wall v t) =
      m.cut (ξ + TIndex.wall u s) ⊔ m.cut (ξ + TIndex.wall v t) := by
  classical
  rw [add_assoc, ← d.cut_sup, ← add_sup]
  refine congrArg (fun x => m.cut (ξ + x)) (Prod.ext ?_ ?_)
  · ext w
    simp only [Prod.fst_add, Prod.fst_sup, TIndex.wall_fst, Finsupp.add_apply,
      Finsupp.sup_apply, Finsupp.single_apply]
    split_ifs <;> simp_all
  · simp

end Rules
end Stencil
end OAI.NumberTheory.BSD.C04.First
