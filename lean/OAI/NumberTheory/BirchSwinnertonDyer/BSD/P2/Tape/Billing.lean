module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Booth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Gamma


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

lemma colength_inf (M N : Subobject X) : dgap ⊤ (M ⊓ N) = dgap ⊤ M + dgap M N := by
  simp [dgap_eq]

lemma colength_sup (M N : Subobject X) : dgap ⊤ (M ⊔ N) = dgap ⊤ N - dgap M N := by
  simp [dgap]

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] [Neutral X]
    {U V : T.ChoirLine X} {M N : Subobject X} {x : Cut X}

/-- The loss from a coefficient lattice modification. -/
def fee (M : Subobject X) (x : Cut X) (a : ℝ) :=
  Hcut x a - H0 ((M ⊓ sat x : Subobject X) : A.C) a

omit [Shifts A] [H.Good A] [Neutral X] in
lemma tendsto_fee (hM : liftCut M = ⊤) (r : Rational x) :
    Tendsto (fee M x) atTop (𝓝 (dgap (sat x) M)) := by
  let S : Subobject X := sat x
  let N := M ⊓ S
  have e : mass (N : A.C) = mass (S : A.C) := by
    rw [← size_liftCut, ← size_liftCut, liftCut_inf, hM, top_inf_eq]
  have f : dgap (sat x) M = deg (S : A.C) - deg (N : A.C) := by
    rw [dgap_eq, inf_comm]
  have l := ((lim_H1 (S : A.C)).sub (lim_H1 (N : A.C))).add_const (dgap (sat x) M)
  rw [sub_zero, zero_add] at l
  refine l.congr fun a => ?_
  dsimp only [fee]
  rw [← r.H0_sat, f]
  have i := H0_sub_H1 (N : A.C) a
  have j := H0_sub_H1 (S : A.C) a
  rw [chi, e] at i
  rw [chi] at j
  linarith only [i,j]

lemma deficit_fee (U : T.ChoirLine X) (M : Subobject X) (c : T.Core F x) (a) :
    T.deficit U M x a = dirDist (T.Γ a x) (U a) - fee M x a := by
  rw [deficit, dirDist, fee, c.size_Γ]
  ring

lemma Judged.close (h : T.Judged F U M) (hM : liftCut M = ⊤)
    (c : T.Core F x) (r : Rational x)
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 (dgap (sat x) M)))
    (le : ∀ᶠ a in atTop, dirDist (T.Γ a x) (U a) ≤ f a)
    (a : ℝ) :
    T.deficit U M x a = 0 := by
  rcases le_total a 0 with ha|ha
  · exact deficit_zero U M x ha
  refine le_antisymm ?_ (h.nonneg c r a)
  have l := hf.sub (tendsto_fee hM r)
  rw [sub_self] at l
  apply ge_of_tendsto l
  filter_upwards [le, eventually_ge_atTop a] with b bound hab
  refine (h.monotoneOn_deficit c r ha (ha.trans hab) hab).trans ?_
  rw [deficit_fee _ _ c]
  exact sub_le_sub bound le_rfl

namespace Booth

variable {i : Booth A F}

omit [H.Good A] [T.Good] [Neutral X] in
lemma Cast.full (h : i.Cast U M) : liftCut M = ⊤ :=
  top_unique ((Depth.liftCut_down _ _).symm.le.trans (liftCut_mono h.local_le))

lemma Cast.limit (h : i.Cast U M) (c : T.Core F x) (r : Rational x)
    {b : ℝ} (l : Tendsto (fun a => dirDist (T.Γ a x) (U a)) atTop (𝓝 b)) :
    dgap (sat x) M ≤ b := by
  obtain ⟨W,j,w,_⟩ := h.extend
  refine le_of_tendsto_of_tendsto (tendsto_fee h.full r) l ?_
  filter_upwards [eventually_ge_atTop i.d.cost] with a ha
  have z := j.nonneg c r a
  rwa [deficit_fee _ _ c, w a ha, sub_nonneg] at z

variable [T.Detection]

/-- Rank ≤ length. -/
lemma Cast.bound (h : i.Cast U M) {a} (ha : i.d.cost ≤ a) :
    dgap ⊤ M ≤ dirDist ⊤ (U a) := by
  rw [← sat_top]
  refine h.limit (T.core_clear F (clear_top X)) (rational_top _) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i.d.cost] with b hb
  rw [T.Γ_of_clear (clear_top X), cylR, tensorCut_top_top, h.codim ha, h.codim hb]

lemma ExactCast.both (h : i.ExactCast U M) (k : i.ExactCast V N) :
    i.ExactCast (fun a => U a ⊓ V a) (M ⊓ N) ∧
    i.ExactCast (fun a => U a ⊔ V a) (M ⊔ N) := by
  have j := h.toCast.inf k.toCast
  have l := h.toCast.sup k.toCast
  refine ⟨⟨j, ?_⟩, ⟨l, ?_⟩⟩ <;> intro a ha
  all_goals
    have z := codim_pair (U a) (V a)
    rw [h.tight ha, k.tight ha] at z
    linarith only [j.bound ha, l.bound ha, z, colength_inf M N, colength_sup M N]

lemma ExactCast.gap (h : i.ExactCast U M) (k : i.ExactCast V N) {a} (ha : i.d.cost ≤ a) :
    dirDist (U a) (V a) = dgap M N := by
  have z := (h.both k).1.tight ha
  rw [dirDist_inf, top_inf_eq, h.tight ha, colength_inf] at z
  exact add_left_cancel z

end Booth

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
