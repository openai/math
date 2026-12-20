module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Degree
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Chain

/-!
# Graded degree: basic identities
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] {γ : Type} [Finite γ]
    {A : Type*} [AddCommGroup A] [Module ℝ A]
    {d : Deg C.Cut A} {f : C.Fil γ} {X Y : C.Cut} (s : γ → A)

section Basic
variable (d f)

theorem gradeFil_reg :
    (d.gradeFil f s).Reg X ↔ f.stack.Split X ∧ ∀ i, d.Reg (f.pull i X) := Iff.rfl

theorem gradeFil_deg_zero [Fintype γ] (X : C.Cut) :
    (d.gradeFil f 0).deg X = ∑ i, (d.deg (f.pull i X) - d.deg (f.lo i)) := by
  simp [gradeFil_deg]

theorem gradeFil_add_shift [Fintype γ] (t : γ → A) (X : C.Cut) :
    (d.gradeFil f (s + t)).deg X =
      (d.gradeFil f s).deg X + ∑ i, (len (f.pull i X) - len (f.lo i)) • t i := by
  rw [gradeFil_deg, gradeFil_deg, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, smul_add, add_assoc]

theorem gradeFil_deg_bot : (d.gradeFil f s).deg ⊥ = 0 := by
  let := Fintype.ofFinite γ
  simp [gradeFil_deg, Fil.pull_bot]

end Basic

section Basic

variable (d)

theorem gradeFil_deg_full [Fintype γ] (hf : f.Valid) :
    (d.gradeFil f s).deg f.gr.full =
      ∑ i, (d.deg (f.hi i) - d.deg (f.lo i) + (len (f.hi i) - len (f.lo i)) • s i) := by
  simp only [gradeFil_deg, hf.pull_full]

theorem gradeFil_deg_full_zero [LinearOrder γ] (hf : f.Chain) :
    (d.gradeFil f 0).deg f.gr.full = d.deg f.base.full - d.deg ⊥ := by
  let := Fintype.ofFinite γ
  simp only [gradeFil_deg_zero, hf.pull_full]
  exact hf.telesc d.deg

theorem gradeFil_deg_cut [Fintype γ] (hf : f.Valid) (X : C.Cut) :
    (d.gradeFil f s).deg (f.cut X) =
      ∑ i, (d.deg (X ⊓ f.hi i ⊔ f.lo i) - d.deg (f.lo i) +
        (len (X ⊓ f.hi i) - len (X ⊓ f.lo i)) • s i) := by
  rw [gradeFil_deg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf.pull_cut]
  have h := len_val (X ⊓ f.hi i) (f.lo i)
  rw [inf_assoc, inf_of_le_right (f.lo_le_hi i)] at h
  rw [show len (X ⊓ f.hi i ⊔ f.lo i) - len (f.lo i) =
    len (X ⊓ f.hi i) - len (X ⊓ f.lo i) from sub_eq_sub_iff_add_eq_add.mpr
      ((add_comm ..).trans h)]

end Basic

variable {s}

theorem gradeFil_split (hx : (d.gradeFil f s).Reg X) : f.stack.Split X := hx.1

theorem gradeFil_host (hx : (d.gradeFil f s).Reg X) : X ≤ f.gr.full :=
  (gradeFil_split hx).le_full

namespace Filters

omit [C.Length] [AddCommGroup A] [Module ℝ A] in
theorem map (h : d.Filters f) {B : Type*} (u : A → B) : (d.map u).Filters f :=
  ⟨h.valid, h.lo, h.hi⟩

theorem reg_bot (h : d.Filters f) (s : γ → A) : (d.gradeFil f s).Reg ⊥ :=
  ⟨f.stack.split_bot, fun i => by rw [Fil.pull_bot]; exact h.lo i⟩

theorem reg_full (h : d.Filters f) (s : γ → A) : (d.gradeFil f s).Reg f.gr.full :=
  ⟨f.stack.split_full, fun i => by rw [h.valid.pull_full]; exact h.hi i⟩

end Filters

namespace Law

variable [Preorder A] (hd : d.Law) (hf : d.Filters f)
include hd hf

theorem gradeFil_reg_cut (s : γ → A) (hx : d.Reg X) :
    (d.gradeFil f s).Reg (f.cut X) :=
  ⟨f.split_cut _, fun i => by
    rw [hf.valid.pull_cut]
    exact hd.sup (hd.inf hx (hf.hi i)) (hf.lo i)⟩

variable [IsOrderedAddMonoid A]

theorem gradeFil (s : γ → A) : (d.gradeFil f s).Law where
  bot := hf.reg_bot s
  deg_bot := gradeFil_deg_bot ..
  sup hx hy := ⟨(gradeFil_split hx).sup (gradeFil_split hy), fun i => by
    rw [hf.valid.pull_sup]
    exact hd.sup (hx.2 i) (hy.2 i)⟩
  inf hx hy := ⟨(gradeFil_split hx).inf (gradeFil_split hy), fun i => by
    rw [hf.valid.pull_inf i hx.1 hy.1]
    exact hd.inf (hx.2 i) (hy.2 i)⟩
  supermod {X Y} hx hy := by
    let := Fintype.ofFinite γ
    simp only [gradeFil_deg, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hf.valid.pull_sup, hf.valid.pull_inf i hx.1 hy.1]
    conv_lhs => rw [add_add_add_comm, sub_add_sub_comm, ← add_smul, sub_add_sub_comm]
    conv_rhs => rw [add_add_add_comm, sub_add_sub_comm, ← add_smul, sub_add_sub_comm, len_val]
    exact add_le_add (sub_le_sub (hd.supermod (hx.2 i) (hy.2 i)) le_rfl) le_rfl

theorem le_gradeFil [LinearOrder γ] (hc : f.Chain) (hx : d.Reg X) (hu : X ≤ f.base.full) :
    d.deg X ≤ (d.gradeFil f 0).deg (f.cut X) := by
  let := Fintype.ofFinite γ
  have e := hc.telesc (d.deg <| X ⊓ ·)
  rw [inf_eq_left.mpr hu, inf_bot_eq, hd.deg_bot, sub_zero] at e
  rw [gradeFil_deg_zero, ← e]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc.pull_cut]
  have h := hd.supermod (hd.inf hx (hf.hi i)) (hf.lo i)
  rw [inf_assoc, inf_eq_right.mpr (f.lo_le_hi i)] at h
  rw [sub_le_iff_le_add', ← add_sub_assoc, le_sub_iff_add_le]
  exact h

end Law

theorem gradeFil_eq [LinearOrder γ] (hc : f.Chain) (h0 : d.deg ⊥ = 0)
    (hu : X ≤ f.base.full) (hx : ∀ i, f.lo i ≤ X ∨ X ≤ f.lo i) :
    (d.gradeFil f 0).deg (f.cut X) = d.deg X := by
  let := Fintype.ofFinite γ
  have e := hc.telesc (d.deg <| X ⊓ ·)
  rw [inf_eq_left.mpr hu, inf_bot_eq, h0, sub_zero] at e
  rw [gradeFil_deg_zero, ← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc.pull_cut]
  rcases hx i with h|h
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr (le_inf h (f.lo_le_hi i))]
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (h.trans (f.lo_le_hi i)), sup_eq_right.mpr h,
        sub_self, sub_self]

theorem gradeFil_deg_sub [Fintype γ] :
    (d.gradeFil f s).deg X - (d.gradeFil f s).deg Y =
      ∑ i, (d.deg (f.pull i X) - d.deg (f.pull i Y) +
        (len (f.pull i X) - len (f.pull i Y)) • s i) := by
  rw [gradeFil_deg, gradeFil_deg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_sub_add_comm, ← sub_smul, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

end OAI.NumberTheory.BSD.RADCOM.Deg
