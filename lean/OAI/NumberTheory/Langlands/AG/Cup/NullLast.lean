module

public import OAI.NumberTheory.Langlands.AG.Cup.Tally
import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild

/-!
# Vanishing on lists ending in a weak-null argument
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

open GD
namespace Cup

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable [ChartDimAPI k] [ECyAPI k] [API k]
variable {O X : Space k} {G : GD O} {H : GD X} {f : X ⟶ O}
variable {d n : ℤ} {μ : Degree G d} {ls : List H.lineR} {z : ECy X n}

omit [ChartDimAPI k] in
private lemma null_single (h : μ.Valid) {L : H.lineR}
    (t : Ticket G d n H f [L]) (hp : L ∈ H.weak) (hm : -L ∈ H.weak) :
    μ.cup.app H f [L] z = 0 := by
  have pos (w : ECy X n) (hw : w.Effective) : μ.cup.app H f [L] w = 0 := by
    apply le_antisymm _ (h.laws.nonneg t.toStage t.dim t.port (by simpa) hw)
    have en := h.laws.nonneg t.toStage t.dim (ls := [(-1 : ℝ) • L])
      (by simpa only [List.mem_singleton, forall_eq] using
        (port H).smul_mem (-1 : ℝ) (t.port L List.mem_cons_self))
      (by simpa) hw
    rwa [μ.cup.smul, neg_one_smul, neg_nonneg] at en
  obtain ⟨w,hw⟩ := ECy.exists_coeff t.charted t.dim (fun x => |ECy.coeff x z|)
  have he : w.Effective := by
    intro x hx
    rw [hw x hx]
    exact abs_nonneg _
  have he' : (w - z).Effective := by
    intro x hx
    rw [map_sub, sub_nonneg, hw x hx]
    exact le_abs_self _
  exact ((sub_eq_zero.mp ((map_sub _ _ _).symm.trans (pos _ he'))).symm.trans (pos w he))

private lemma null_aux (h : μ.Valid) {r} (a : Tally μ H f ls z r) :
    ∀ L ∈ H.weak, -L ∈ H.weak → ∀ l, ls = l ++ [L] → r = 0 := by
  suffices Tally μ H f ls z r → ∀ L ∈ H.weak, -L ∈ H.weak → ∀ l, ls = l ++ [L] → r = 0 from
    this a
  induction a with
  | base => simp
  | zero => intros; rfl
  | add a b ia ib =>
    intro _ L hp hn l e
    rw [ia a L hp hn l e, ib b L hp hn l e, add_zero]
  | firstZero => intros; rfl
  | first u t a b ia ib =>
    intro c L hp hn l e
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact (c.cup_eq h).symm.trans (null_single h t hp hn)
    | cons v l =>
      have et := (List.cons.inj e).2
      rw [ia a L hp hn (_ :: l) (congrArg (_ :: ·) et),
        ib b L hp hn (_ :: l) (congrArg (_ :: ·) et), mul_zero,add_zero]
  | push _ _ _ F _ a ih =>
    rintro _ L hp hn l rfl
    exact ih a _ (weak_pull F hp) (by rw [← map_neg]; exact weak_pull F hn)
      _ (List.map_append ..)
  | cut D t _ _ _ _ F _ a ih =>
    intro c L hp hn l e
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact (c.cup_eq h).symm.trans (null_single h t hp hn)
    | cons v l =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ih a _ (weak_pull F hp) (by rw [← map_neg]; exact weak_pull F hn)
        _ (List.map_append ..)

/-- A line class in the lineality space makes any intersection zero. -/
lemma Degree.Valid.null_first (h : μ.Valid) {L : H.lineR}
    (t : Ticket G d n H f (L :: ls))
    (hp : L ∈ H.weak) (hm : -L ∈ H.weak) :
    μ.cup.app H f (L :: ls) z = 0 := by
  have e : List.Perm (ls ++ [L]) (L :: ls) := List.perm_append_singleton ..
  have t' : Ticket G d n H f (ls ++ [L]) :=
    ⟨t.toStage,t.dim,by rw [e.length_eq, ← t.len],fun _ a => t.port _ (e.mem_iff.mp a)⟩
  rw [μ.cup.perm _ e.symm]
  exact null_aux h (h.tally t' z) L hp hm ls rfl

end Cup
end OAI.NumberTheory.Langlands.AG
