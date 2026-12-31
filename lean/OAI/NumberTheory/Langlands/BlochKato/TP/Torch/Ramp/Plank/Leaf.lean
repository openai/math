module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Roots
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Lit

/-!
# Left-leveled block jets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

namespace Plank

open Edge

def leaf (P : Plank a) (u : Ultrafilter ℕ) (x : K) : ℝ → Word μ u :=
  close (P.wood u x)

variable {P : Plank a} {x : K} {s t : ℝ}

theorem wood_anti : Antitone (P.wood u x) := by
  intro s t h z
  induction z using Germ.inductionOn
  rw [mem_wood,mem_wood]
  exact fun hz => hz.mono fun n hn => dvd_trans (pow_dvd_pow _ (Nat.floor_mono
    (mul_le_mul_of_nonneg_left h (fac_pos n).le))) hn

theorem wood_low (hs : s ≤ 0) : P.wood u x s = ⊤ := by
  apply top_unique
  intro z _
  induction z using Germ.inductionOn
  refine mem_wood.mpr (Eventually.of_forall fun n => ?_)
  rw [factor,ticks,Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (fac_pos n).le hs),
    pow_zero]
  exact one_dvd _

theorem leaf_le (h : t < s) : P.leaf u x s ≤ P.wood u x t := close_le _ h
theorem le_leaf : P.wood u x s ≤ P.leaf u x s :=
  le_close_iff.mpr fun _ h => wood_anti h.le

theorem leaf_low (hs : s ≤ 0) : P.leaf u x s = ⊤ :=
  top_unique ((wood_low hs).ge.trans le_leaf)

open Classical in
def twig (P : Plank a) (x : K) : Fin P.m → K :=
  if h : x ≠ 0 then (exists_branches P.many x h).choose else 0

theorem branches_twig (hx : x ≠ 0) : Branches x (P.twig x) := by
  rw [twig,dite_eq_left hx]; exact (exists_branches P.many x hx).choose_spec

theorem wood_eq (hx : x ≠ 0) :
    P.wood u x s = ⨅ j, sprig u a P.i (some (P.twig x j)) s := by
  ext z
  induction z using Germ.inductionOn
  simp only [mem_wood, AddSubgroup.mem_iInf, sprig, mem_jet]
  rw [← eventually_all]
  exact eventually_congr (Eventually.of_forall fun _ => (P.branches_twig hx).dvd _ _)

theorem leaf_eq (hx : x ≠ 0) :
    (⨅ j, (Dial.site P.i (some (P.twig x j))).lit u F p a s)
      = deck u F p a ⊓ P.leaf u x s := by
  have : Nonempty (Fin P.m) := ⟨⟨0,P.many⟩⟩
  refine eq_of_forall_le_iff fun z => ?_
  simp only [Dial.lit_site,leaf,le_iInf_iff,le_inf_iff,le_close_iff,wood_eq hx]
  simp [forall_and]
  exact fun _ => ⟨fun h t ht j => h j t ht,fun h j t ht => h t ht j⟩

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
