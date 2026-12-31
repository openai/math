module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap
public import Mathlib.Order.LiminfLimsup

/-!
# Lower-continuous regularized gap limit

We take the greatest lower-continuous directed quasidistance (triangle
inequality; vanishing on order) under a liminf of gaps. It automatically
retains the stronger gap axioms. The key test is projecting above and
below some z, pulling the answer back to an admissible candidate again.
Meet continuity is the only lattice assumption.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Gap

open Filter
open scoped ENNReal

universe u
variable {α : Type u} [CompleteLattice α] {ι : Type*}

/-- A candidate minorant of C. Allow directed continuity on nonempty
directed sets; the empty case follows from vanishing on order. -/
structure Minor (C h : α → α → ℝ≥0∞) : Prop where
  le (x y) : h x y ≤ C x y
  zero {x y} (hxy : x ≤ y) : h x y = 0
  tri (x y z) : h x z ≤ h x y + h y z
  lower {κ : Type u} [Nonempty κ] {x : κ → α} (dx : Directed (· ≤ ·) x) (y : α) :
    h (⨆ k, x k) y ≤ ⨆ k, h (x k) y

def minorSup (C : α → α → ℝ≥0∞) (x y) := ⨆ h, ⨆ (_ : Minor C h), h x y

variable {C h : α → α → ℝ≥0∞}

theorem Minor.le_sup (hh : Minor C h) (x y) : h x y ≤ minorSup C x y :=
  le_iSup₂_of_le h hh le_rfl

theorem Minor.mono (hh : Minor C h) {x y z} (hxy : x ≤ y) : h x z ≤ h y z := by
  simpa [hh.zero hxy] using hh.tri x y z

theorem Minor.anti (hh : Minor C h) {x y z} (hyz : y ≤ z) : h x z ≤ h x y := by
  simpa [hh.zero hyz] using hh.tri x y z

theorem minor_minorSup (C : α → α → ℝ≥0∞) : Minor C (minorSup C) where
  le x y := iSup₂_le fun _ hh => hh.le x y
  zero hxy := nonpos_iff_eq_zero.mp (iSup₂_le fun _ hh => (hh.zero hxy).le)
  tri x y z := iSup₂_le fun _ hh =>
    (hh.tri x y z).trans (add_le_add (hh.le_sup ..) (hh.le_sup ..))
  lower dx y := iSup₂_le fun _ hh => (hh.lower dx y).trans (iSup_mono fun _ => hh.le_sup ..)

theorem sum_liminf_le {u v w : ι → ℝ≥0∞} (f : Filter ι) (h : ∀ i, u i + v i ≤ w i) :
    liminf u f + liminf v f ≤ liminf w f := by
  simp only [liminf_eq_iSup_iInf, iSup_subtype']
  have : Nonempty {s // s ∈ f} := ⟨Set.univ, univ_mem⟩
  rw [ENNReal.iSup_add]
  refine iSup_le fun s => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun t =>
    le_iSup_of_le (⟨s.val ∩ t.val, inter_mem s.prop t.prop⟩ : {s // s ∈ f}) ?_
  exact le_iInf₂ fun i hi =>
    (add_le_add (iInf₂_le i hi.1) (iInf₂_le i hi.2)).trans (h i)

variable (f : Filter ι) (g : ι → Gap α)

/-- Pointwise liminf. -/
def cost (x y : α) := liminf (fun i => g i x y) f

theorem cost_split (x y z : α) :
    cost f g (x ⊔ z) (y ⊔ z) + cost f g (x ⊓ z) (y ⊓ z) ≤ cost f g x y :=
  sum_liminf_le f fun i => (g i).diag ..

variable [MeetCont α]

variable {f g} in
theorem Minor.split (hh : Minor (cost f g) h) (z : α) :
    Minor (cost f g) (fun x y => h (x ⊔ z) (y ⊔ z) + h (x ⊓ z) (y ⊓ z)) where
  le x y := (add_le_add (hh.le ..) (hh.le ..)).trans (cost_split ..)
  zero hxy := by rw [hh.zero (sup_le_sup hxy le_rfl), hh.zero (inf_le_inf hxy le_rfl), add_zero]
  tri x y w := by rw [add_add_add_comm]; exact add_le_add (hh.tri ..) (hh.tri ..)
  lower {κ} _ {x} dx y := by
    have e : (⨆ k, x k) ⊔ z = ⨆ k, x k ⊔ z := by rw [iSup_sup_eq, iSup_const]
    rw [e, iSup_inf_dir dx]
    have ds : Directed (· ≤ ·) fun k => x k ⊔ z :=
      dx.mono_comp _ (g := (· ⊔ z)) (fun _ _ h => sup_le_sup h le_rfl)
    have di : Directed (· ≤ ·) fun k => x k ⊓ z :=
      dx.mono_comp _ (g := (· ⊓ z)) (fun _ _ h => inf_le_inf h le_rfl)
    refine (add_le_add (hh.lower ds _) (hh.lower di _)).trans_eq (ENNReal.iSup_add_iSup ?_)
    intro i j
    obtain ⟨k,a,b⟩ := dx i j
    exact ⟨k, add_le_add (hh.mono (sup_le_sup a le_rfl)) (hh.mono (inf_le_inf b le_rfl))⟩

theorem minorSup_split (x y z : α) :
    minorSup (cost f g) (x ⊔ z) (y ⊔ z) + minorSup (cost f g) (x ⊓ z) (y ⊓ z) ≤
      minorSup (cost f g) x y :=
  ((minor_minorSup _).split z).le_sup x y

/-- Regularized gap limit. -/
def reg : Gap α where
  run := minorSup (cost f g)
  zero := (minor_minorSup _).zero
  add {x y z} hy hz := by
    have h := minorSup_split f g x z y
    rw [sup_eq_left.mpr hy, sup_eq_right.mpr hz,
      inf_eq_right.mpr hy, inf_eq_left.mpr hz] at h
    exact le_antisymm h ((minor_minorSup _).tri ..)
  sup x y := by
    have h := minorSup_split f g x y y
    rw [sup_idem] at h
    exact le_antisymm (le_self_add.trans h) ((minor_minorSup _).mono le_sup_left)
  inf x y := by
    have h := minorSup_split f g x y x
    rw [inf_idem, inf_comm y x] at h
    exact le_antisymm (le_add_self.trans h) ((minor_minorSup _).anti inf_le_right)

theorem minor_reg : Minor (cost f g) (reg f g) := minor_minorSup _

theorem lower_reg : (reg f g).Lower := by
  intro κ x dx y
  cases isEmpty_or_nonempty κ
  · simp
  exact le_antisymm ((minor_reg f g).lower dx y)
    (iSup_le fun _ => (reg f g).mono_left (le_iSup ..))

end Gap

end OAI.NumberTheory.Langlands.BlochKato.Section
