module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Chain
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational

/-!
# Colimit property
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh}

open Arr

theorem isog_cancel {A B C} {i f g} (h : W.Isogeny A B i) (c : W.Bundle C)
    (hf : f :ₒ B ⟶ C) (hg : g :ₒ B ⟶ C) (e : f ⊚ i = g ⊚ i) : f = g := by
  refine c.ext hf hg (h.generic.epi.cancel (by wt) (by wt) ?_)
  rwₒ [← W.η.arr_compT,← W.η.arr_compT,e]

private theorem fraction [W.Strict] {A B C} {i f} (h : W.Isogeny A B i)
    (c : W.Bundle C) (hf : f :ₒ A ⟶ C) (M : W.G.Arr)
    (on : M :ₒ W.η.ob B ⟶ W.η.ob C)
    (e : M ⊚ W.η.arr i = W.η.arr f) :
    W.Rational B C M ∧ W.pole B C M ≤ W.d B - W.d A := by
  have hi := W.integral_eta h.source h.target h.on
  have hc := W.integral_eta h.source c hf
  have eq : M = W.η.arr f ⊚ (W.η.arr i).inv := by
    rwₒ [← e,comp_assoc,h.generic.comp_inv,comp_id]
  rw [eq]
  have j := hi.rational.inv h.generic
  refine ⟨hc.rational.comp j, (j.pole_postcomp_le hc).trans ?_⟩
  rw [hi.rational.pole_inv h.generic,hi.pole_zero,zero_add]

namespace Chain.End
variable [W.Strict] {s : Chain W} (e : s.End)

theorem desc {C} (c : W.Bundle C) (k : ℕ → W.C.Arr)
    (h : ∀ᶠ n in atTop, (k n :ₒ s.X n ⟶ C) ∧ k (n+1) ⊚ s.i n = k n) :
    ∃ f : W.C.Arr, (f :ₒ e.Y ⟶ C) ∧ ∀ᶠ n in atTop, f ⊚ e.leg n = k n := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (s.ready.and h)
  let M := W.η.arr (k a) ⊚ (W.η.arr (e.leg a)).inv
  have on : M :ₒ W.η.ob e.Y ⟶ W.η.ob C := by
    have := e.iso (ha a le_rfl).1
    have := (ha a le_rfl).2.1
    unfold M; wt
  have eq : ∀ n ≥ a, M ⊚ W.η.arr (e.leg n) = W.η.arr (k n) := by
    intro n le
    induction le with
    | refl =>
      have hi := e.iso (ha a le_rfl).1
      have := (ha a le_rfl).2.1
      unfold M
      rwₒ [comp_assoc,hi.generic.inv_comp,comp_id]
    | @step n le ih =>
      have g := (ha n le).1
      have i := s.next g
      have := e.iso (s.succ g)
      have := (ha (n+1) (Nat.le_succ_of_le le)).2.1
      apply i.generic.epi.cancel (by wt) (by wt)
      rwₒ [comp_assoc, ← W.η.arr_compT,e.sq g,ih,← W.η.arr_compT,(ha n le).2.2]
  have bound n (le : a ≤ n) :=
    fraction (e.iso (ha n le).1) c (ha n le).2.1 M on (eq n le)
  have hm : W.Integral e.Y C M := by
    apply (bound a le_rfl).1.pole_le_iff.mp
    rw [← sub_self (W.d e.Y)]
    apply ge_of_tendsto (tendsto_const_nhds.sub e.lim)
    filter_upwards [eventually_ge_atTop a] with n le
    exact (bound n le).2
  refine ⟨W.lift _ _ M,W.lift_on _ _ _,?_⟩
  filter_upwards [eventually_ge_atTop a] with n le
  have := e.iso (ha n le).1
  refine c.ext ?_ (ha n le).2.1 ?_
  · wt
  · rwₒ [W.η.arr_compT,hm.eta_lift,eq n le]

theorem induce {t : Chain W} (d : t.End) (k : ℕ → W.C.Arr)
    (h : ∀ᶠ n in atTop, (k n :ₒ s.X n ⟶ t.X n) ∧ k (n+1) ⊚ s.i n = t.i n ⊚ k n) :
    ∃ f : W.C.Arr, (f :ₒ e.Y ⟶ d.Y) ∧ ∀ᶠ n in atTop, f ⊚ e.leg n = d.leg n ⊚ k n := by
  apply e.desc d.bundle
  filter_upwards [h,t.ready] with n hn g
  refine ⟨(d.iso g).on.comp hn.1,?_⟩
  rwₒ [comp_assoc,hn.2,← comp_assoc,d.sq g]

end Chain.End
end OAI.NumberTheory.BSD.RADCOM.Completion
