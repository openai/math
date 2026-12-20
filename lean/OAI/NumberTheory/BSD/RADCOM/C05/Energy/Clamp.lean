module

public import OAI.NumberTheory.ShaFiniteness.Flags.Interval
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic

/-!
# Interval calls via flag charges

Penalizing departure from `[a,b]` amounts, up to a constant and a
change of strike, to charging by a multiple of `clampFlag a b`.
We give both limit and infimum formulas for calls restricted to a
regular interval under weak hypotheses (relatively usc supermodular
degrees bounded above).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Set Topology

variable {L : Type*} [RankLat L] {a b : L}

/-- Sum of the two endpoint indicators. -/
def clampFlag (a b : L) : F L := cadd (indic a) (indic b)

lemma pair_clampFlag (hab : a ≤ b) (x : L) :
    pair (clampFlag a b) (indic x) = len (a ⊓ x) + len (b ⊓ x) := by
  have hc : IsChain (· ≤ ·) ({a,b} : Set L) :=
    IsChain.insert .singleton (by simpa using fun _ => Or.inl hab)
  obtain ⟨_,h,f,g⟩ := chains_flat (X := F L) (D := {x}) hc .singleton
  rw [← pair_indic, ← pair_indic]
  exact h.flat.linear (f a (by simp)) (f b (by simp)) (g x rfl)

namespace Deg

lemma EBase.finReg_clampFlag
    {V : Type*} [Add V] [Zero V] [LE V] {d : Deg L V}
    (h : d.EBase) (ha : d.Reg a) (hb : d.Reg b) :
    d.FinReg (clampFlag a b) :=
  h.finReg_cadd (h.finReg_indic ha) (h.finReg_indic hb)

lemma clamped_empty (d : Deg L ℝ) (hab : a ≤ b) (t n : ℝ) :
    d.clamped .empty (-t) a b n =
      (d.charge (clampFlag a b) n).H (t+n) - n * len a := by
  rw [clamped, P, H, H]
  refine congrArg (fun s : Set ℝ => sSup s - n * len a) (image_congr fun x _ => ?_)
  simp [score, penalize, charge, plus, gap]
  rw [pair_clampFlag hab, inf_comm a, inf_comm b]
  ring

variable {d k : Deg L ℝ}

lemma Feasible.restrict_le_clampCharge (h : d.Feasible)
    (ne : ∃ x, d.Reg x ∧ x ∈ Icc a b) (t n : ℝ) :
    (d.restrict (· ∈ Icc a b)).H t ≤ (d.charge (clampFlag a b) n).H (t+n) - n * len a := by
  have hab : a ≤ b := by obtain ⟨_,_,h₁,h₂⟩ := ne; exact h₁.trans h₂
  simpa only [P_empty, neg_neg, clamped_empty _ hab] using h.restrict_le_clamped ne .empty (-t) n

namespace Weak

variable (h : d.Weak) (ha : d.Reg a) (hb : d.Reg b) (hab : a ≤ b)
include h ha hb hab

lemma tendsto_clampCharge (t : ℝ) :
    Tendsto (fun n : ℝ => (d.charge (clampFlag a b) n).H (t+n) - n * len a)
      atTop (𝓝 ((d.restrict (· ∈ Icc a b)).H t)) := by
  have hp : (Pens.empty (L := L)).Nonneg := fun i => i.elim
  simpa only [← clamped_empty _ hab, P_empty, neg_neg] using h.tendsto_clamped ha hb hab hp (-t)

/-- Infimum formula in the form of a lower bound criterion. -/
lemma le_restrict_iff (t c : ℝ) :
    c ≤ (d.restrict (· ∈ Icc a b)).H t ↔
      ∀ n : ℝ, 0 ≤ n → c ≤ (d.charge (clampFlag a b) n).H (t+n) - n * len a where
  mp hc n _ := hc.trans (h.feasible.restrict_le_clampCharge ⟨a,ha,le_rfl,hab⟩ t n)
  mpr hc := ge_of_tendsto (h.tendsto_clampCharge ha hb hab t) ((eventually_ge_atTop 0).mono hc)

/-- One-sided comparison on intervals from comparison of charged calls.
Only the receiving degree needs regularity. -/
lemma restrict_le_of_clamp (hk : k.Feasible)
    (ne : ∃ x, k.Reg x ∧ x ∈ Icc a b)
    (hle : ∀ n : ℝ, 0 ≤ n →
      (k.charge (clampFlag a b) n).H ≤ (d.charge (clampFlag a b) n).H) :
    (k.restrict (· ∈ Icc a b)).H ≤ (d.restrict (· ∈ Icc a b)).H := by
  intro t
  exact (h.le_restrict_iff ha hb hab t _).mpr fun n hn =>
    (hk.restrict_le_clampCharge ne t n).trans (sub_le_sub_right (hle n hn _) _)

end Weak

lemma Feasible.H_interval_score (h : d.Feasible)
    (ha : d.Reg a) (hab : a ≤ b) (t : ℝ) :
    (d.interval a b).H t = (d.restrict (· ∈ Icc a b)).H t - d.score t a := by
  let : Fact (a ≤ b) := ⟨hab⟩
  obtain ⟨B,hB⟩ := h.bdd
  have h₁ : (d.interval a b).Feasible :=
    { nonempty := ⟨⊥,ha⟩
      bdd := ⟨B - d.deg a, fun _ hx => sub_le_sub_right (hB hx) _⟩ }
  have h₂ := h.restrict (r := (· ∈ Icc a b)) ⟨a,ha,le_rfl,hab⟩
  have e (x : Icc a b) :
      (d.interval a b).score t x =
        (d.restrict (· ∈ Icc a b)).score t x - d.score t a := by
    simp only [score, deg_interval, deg_restrict, len_Icc]
    ring
  refine eq_of_forall_ge_iff (fun c => ?_)
  rw [sub_le_iff_le_add, h₁.H_le_iff, h₂.H_le_iff]
  constructor
  · rintro h' x ⟨hx,hix⟩
    exact sub_le_iff_le_add.mp ((e ⟨x,hix⟩).ge.trans (h' ⟨x,hix⟩ hx))
  · intro h' x hx
    exact (e x).le.trans (sub_le_iff_le_add.mpr (h' x ⟨hx,x.2⟩))

lemma H_restrict_singleton (ha : d.Reg a) (t : ℝ) :
    (d.restrict (· ∈ Icc a a)).H t = d.score t a := by
  have e : {x | (d.restrict (· ∈ Icc a a)).Reg x} = {a} := by
    ext x; simp; exact fun h => h.symm ▸ ha
  rw [H, e, image_singleton, csSup_singleton]
  rfl

end Deg
end OAI.NumberTheory.BSD.RADCOM
