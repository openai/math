module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Arc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMarginSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Going through thin margins

`Tiny` (power-small) and `Room` (inverse-subpower minimum) help with
halos and widths — in particular overspill from Tiny to Room.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K)

/-- Power small. -/
def Tiny {F : Type} [Norm F] (x : ℋ F) : Prop := ∃ b < 0, K.Bd b x

variable {F G : Type}

namespace Tiny

section

variable [Norm F] [Norm G] {x : ℋ F} {y : ℋ G}

lemma iff : Tiny x ↔ ¬ K.Lo 0 x := Scale.not_lo_iff.symm

lemma of_bd {b : ℝ} (h : K.Bd b x) (lt : b < 0) : Tiny x := ⟨b, lt, h⟩

lemma dom (hx : Tiny x) : K.Bd 0 x :=
  let ⟨_, lt, h⟩ := hx
  h.mono lt.le

lemma mono (hx : Tiny x) (h : Ev (‖y‖ ≤ ‖x‖)) : Tiny y :=
  let ⟨_, lt, hh⟩ := hx
  of_bd (hh.mono_left h) lt

lemma lt {δ : ℋ ℝ} (hx : Tiny x) (hδ : Room δ) : Ev (‖x‖ < δ) := by
  obtain ⟨_, l, h⟩ := hx
  evt [h.ev_lt hδ.2 l, hδ.1] with h pos
  rwa [Real.norm_of_nonneg pos.le] at h

lemma congr {y : ℋ F} (hx : Tiny x) (h : Ev (x = y)) : Tiny y :=
  let ⟨_, lt, hh⟩ := hx
  of_bd (hh.congr h) lt

end

section

variable [SeminormedAddCommGroup F] {x y z : ℋ F}

lemma zero : Tiny (0 : ℋ F) :=
  of_bd (b := -1) .zero (by norm_num)

lemma add (hx : Tiny x) (hy : Tiny y) : Tiny (x+y) :=
  let ⟨_, l, h⟩ := hx
  let ⟨_, l', h'⟩ := hy
  of_bd (h.add_max h') (max_lt l l')

lemma neg (hx : Tiny x) : Tiny (-x) :=
  let ⟨_, l, h⟩ := hx
  of_bd h.neg l

lemma trans (hx : Tiny (x-y)) (hy : Tiny (y-z)) : Tiny (x-z) :=
  (hx.add hy).congr (Ev.all (sub_add_sub_cancel ..))

lemma symm (hx : Tiny (x-y)) : Tiny (y-x) :=
  hx.neg.congr (Ev.all (neg_sub ..))

lemma dist {δ : ℋ ℝ} (hx : Tiny (x-y)) (hδ : Room δ) : Ev (dist x y < δ) := by
  simpa only [dist_eq_norm] using hx.lt hδ

end

lemma mul {x y : ℋ ℝ} (hx : Tiny x) (hy : K.Bd 0 y) : Tiny (x*y) :=
  let ⟨_, l, h⟩ := hx
  of_bd (h.mul hy) (by rwa [add_zero])

/-- Power-close times on a Lipschitz ruling give power-close events. -/
lemma pt {t u : ℋ ℝ} (h : Tiny (t-u)) (l : ℋ Ruling) (C : ℝ)
    (lip : Ev (Dist.dist (l.x t) (l.x u) ≤ C * Dist.dist t u)) :
    Tiny (l.pt t - l.pt u) := by
  apply (h.mul (K.const_bd (max 1 C))).mono
  evt [lip]
  rw [Ruling.pt, Ruling.pt, ← X.cons_sub, X.norm_cons, norm_mul, mul_comm,
    Real.norm_of_nonneg (zero_le_one.trans (le_max_left 1 C))]
  exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
    (lip.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg))

end Tiny

namespace Room

variable {δ η : ℋ ℝ}

lemma const {d : ℝ} (pos : 0 < d) : Room d :=
  ⟨Ev.all pos, (K.const_mag pos.ne').lo⟩

lemma mono (h : Room δ) (le : Ev (δ ≤ η)) : Room η := by
  constructor
  · evt [h.1, le] with p le
    exact p.trans_le le
  · apply h.2.mono_left
    evt [h.1, le] with p le
    rw [Real.norm_of_nonneg p.le, Real.norm_of_nonneg (p.le.trans le)]
    exact le

lemma min (h : Room δ) (g : Room η) : Room (min δ η) := by
  by_cases le : Ev (δ ≤ η)
  · exact h.mono (le.mono fun l => le_min le_rfl l)
  · exact g.mono ((Ev.not_iff.mpr le).mono fun l => le_min (le_of_not_ge l) le_rfl)

lemma mul (h : Room δ) (g : Room η) : Room (δ * η) :=
  ⟨by
    evt [h.1, g.1] with p q
    exact mul_pos p q,
   (h.2.mul g.2).mono (by norm_num)⟩

lemma div (h : Room δ) (p : Ev (0 < η)) (g : K.Bd 0 η) : Room (δ / η) := by
  simp only [div_eq_mul_inv]
  exact h.mul ⟨p.mono (fun p => inv_pos.mpr p), (g.inv (p.mono fun p => p.ne')).mono (by norm_num)⟩

lemma div_const (h : Room δ) {c : ℝ} (p : 0 < c) : Room (δ / c) :=
  h.div (Ev.all p) (K.const_bd c)

/-- Push a positive power width to inverse-subpower size. -/
lemma spill (P : (ℋ ℝ) → Prop) (sat : Sat P)
    (small : ∀ δ : ℋ ℝ, Ev (0 < δ) → Tiny δ → P δ) :
    ∃ δ : ℋ ℝ, Room δ ∧ P δ := /-impl-/ by
  obtain ⟨δ, h, -, p⟩ := Margin.saturate sat fun _ pos tiny => small _ pos (Tiny.iff.mpr tiny)
  exact ⟨δ, ⟨h.1.mono And.left, h.2⟩, p⟩

end Room

lemma Tiny.cv [SeminormedAddCommGroup F] {x : ℋ F} (h : Tiny x) : Cv x 0 := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simp only [dist_zero_right]
  exact h.lt (Room.const hε)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
