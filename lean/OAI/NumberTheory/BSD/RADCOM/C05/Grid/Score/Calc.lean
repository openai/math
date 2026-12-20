module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Pencil

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four




open Sheet

structure Bundle where
  ι : Type
  [ft : Fintype ι]
  face : ι → Face

attribute [instance] Bundle.ft

def Bundle.Valid (X : Bundle) (d : Face → Prop) : Prop := ∀ i, d (X.face i)

structure Diff (X Y : Bundle) where
  coef : Y.ι → X.ι → ResTest.Sign

variable {X Y Z : Bundle}

def Diff.test (f : Diff X Y) : ResTest :=
  ⟨_, _, X.face, Y.face, f.coef⟩

abbrev Diff.Valid (f : Diff X Y) (d : Face → Prop) := f.test.Valid d

def sgn : ResTest.Sign → ℤ
  | .zero => 0
  | .pos => 1
  | .neg => -1

/-- Successive maps multiply to zero as integer matrices. -/
def ComplexPair (f : Diff X Y) (g : Diff Y Z) : Prop :=
  ∀ k i, ∑ j, sgn (g.coef k j) * sgn (f.coef j i) = 0

variable {T : Tower} {C : Sheet} (W : Grid T C) (A : HMat ℕ)

def Bundle.atWidth (X : Bundle) : C.Stack X.ι :=
  stack (fun i => W.X (X.face i) A)


namespace Diff

def entry (f : Diff X Y) : Y.ι → X.ι → C.Arr := f.test.entry W A

def arr (f : Diff X Y) : C.Arr :=
  (X.atWidth W A).mat (Y.atWidth W A) (f.entry W A)

theorem arr_eq (f : Diff X Y) : f.arr W A = f.test.matrix W A := rfl

theorem on (f : Diff X Y) :
    f.arr W A :ₒ (X.atWidth W A).total ⟶ (Y.atWidth W A).total :=
  Stack.mat_on ..

theorem entry_apply (f : Diff X Y) (j i) (x : C.El) :
    f.entry W A j i x =
      sgn (f.coef j i) • W.res (X.face i) (Y.face j) A x := by
  simp only [entry, ResTest.entry, test]
  cases f.coef j i <;> simp [sgn]

end Diff

variable {W A} {D : GridDom} {f : Diff X Y} {g : Diff Y Z}

theorem entry_on (hf : f.Valid D.Node) (w : W.Site D A) (j i) :
    f.entry W A j i :ₒ (X.atWidth W A).part i ⟶ (Y.atWidth W A).part j :=
  hf.entry_on w.typed w.valid ..

theorem comp_entry (hf : f.Valid D.Node) (hg : g.Valid D.Node) (w : W.Site D A)
    (k j i) (x : C.El) :
    (g.entry W A k j ⊚ f.entry W A j i) x =
      (sgn (g.coef k j) * sgn (f.coef j i)) • W.res (X.face i) (Z.face k) A x := by
  rw [Arr.comp_apply, Diff.entry_apply, Diff.entry_apply, map_zsmul, mul_smul]

  by_cases a : f.coef j i = .zero
  · simp [a, sgn]
  by_cases b : g.coef k j = .zero
  · simp [b, sgn]
  rw [← Arr.comp_apply, w.res_trans (F := X.face i) (G := Y.face j)
    (H := Z.face k) (hf.src i) (hf.tgt j) (hg.tgt k)
    (hf.refines a) (hg.refines b)]

theorem ComplexPair.zero (c : ComplexPair f g) (hf : f.Valid D.Node) (hg : g.Valid D.Node)
    (w : W.Site D A) :
    g.arr W A ⊚ f.arr W A = (X.atWidth W A).total.zero (Z.atWidth W A).total := by
  rw [Diff.arr, Diff.arr, Stack.mat_comp_mat _ _ _ _ (entry_on hf w), ← Stack.mat_zero]
  refine congrArg _ (funext fun k => funext fun i => Arr.ext (by wt) (by wt) fun x => ?_)
  rw [Ob.sumAll_apply (fun j => (entry_on hg w k j).comp (entry_on hf w j i))]
  simp only [comp_entry hf hg w, ← Finset.sum_smul, c k i, zero_smul]
  rfl


theorem ComplexPair.im_le (c : ComplexPair f g) (hf : f.Valid D.Node) (hg : g.Valid D.Node)
    (w : W.Site D A) :
    (f.arr W A).im ≤ (g.arr W A).ker := by
  intro y hy
  refine Arr.mem_ker.mpr ⟨?_, ?_⟩
  · rw [(g.on W A).src, ← (f.on W A).tgt]
    exact (f.arr W A).im_le_full hy
  · obtain ⟨x, _, rfl⟩ := Arr.mem_im.mp hy
    rw [← Arr.comp_apply, c.zero hf hg w]
    rfl

/-! ## Peeling -/

/-- In the kernel equations, each variable of positive depth is determined
from ones at smaller depth (assuming monic restrictions). -/
def Peels (f : Diff X Y) (depth : X.ι → ℕ) : Prop :=
  ∀ i, depth i ≠ 0 → ∃ j, f.coef j i ≠ .zero ∧
    ∀ k, k ≠ i → f.coef j k ≠ .zero → depth k < depth i

def Diff.MonCon (f : Diff X Y) (W : Grid T C) (A : HMat ℕ) : Prop :=
  ∀ j i, f.coef j i ≠ .zero → (W.res (X.face i) (Y.face j) A).Mono

variable {depth : X.ι → ℕ} {x : C.El}

theorem Peels.zero (h : Peels f depth) (hf : f.Valid D.Node)
    (w : W.Site D A) (m : f.MonCon W A)
    (ker : x ∈ (f.arr W A).ker)
    (base : ∀ i, depth i = 0 → (X.atWidth W A).pr i x = 0) :
    x = 0 := by
  rcases Arr.mem_ker.mp ker with ⟨hx, fx⟩
  rw [(f.on W A).src] at hx

  refine (X.atWidth W A).el_ext hx (Cut.zero_mem _) ?_
  simp only [map_zero]
  intro i
  induction i using (measure depth).wf.induction with
  | h i ih =>
    by_cases d : depth i = 0
    · exact base i d
    obtain ⟨j, nj, lt⟩ := h i d
    have eq : ∑ k, f.entry W A j k ((X.atWidth W A).pr k x) = 0 := by
      rw [← Stack.pr_mat_apply _ _ (entry_on hf w), ← Diff.arr, fx, map_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Diff.entry_apply] at eq
    · have on : W.res (X.face i) (Y.face j) A :ₒ
          (X.atWidth W A).part i ⟶ (Y.atWidth W A).part j :=
        w.typed.res (hf.src i) (hf.tgt j) (hf.refines nj) w.valid
      refine (m j i nj).inj ?_ (Cut.zero_mem _) ?_
      · rw [on.src]; exact ((X.atWidth W A).pr_on i).apply_mem _
      · rw [map_zero]
        cases t : f.coef j i with
        | zero => exact (nj t).elim
        | pos | neg => simpa [t, sgn] using eq
    · intro k _ ne
      by_cases nz : f.coef j k = .zero
      · rw [Diff.entry_apply, nz, sgn, zero_smul]
      · rw [ih k (lt k ne nz), map_zero]


open OAI.NumberTheory.HeckeWeil.AR
variable [C.Length]


theorem Peels.len_le (h : Peels f depth) (hf : f.Valid D.Node)
    (w : W.Site D A) (m : f.MonCon W A) :
    f.test.len W A ≤ ∑ i, if depth i = 0 then (W.X (X.face i) A).rk else 0 := by
  let s := X.atWidth W A
  let U (i) := if depth i = 0 then ⊥ else (s.part i).full
  let K := (f.arr W A).ker
  change len K ≤ _
  have bot : K ⊓ s.box U = ⊥ := by
    refine le_bot_iff.mp ?_
    intro x hx
    rw [Cut.mem_inf] at hx
    refine Cut.mem_bot.mpr (h.zero hf w m hx.1 ?_)
    intro i e
    have := s.pr_mem_of_mem_box hx.2 i
    simp only [U, ite_eq_left e] at this
    exact Cut.mem_bot.mp this
  rw [← add_le_add_iff_right (len (s.box U))]
  rw [← len_val, bot, Cut.len_bot, zero_add]
  have kle : K ≤ s.total.full := by
    simpa only [(f.on W A).src] using (f.arr W A).ker_le_full
  apply (len_mono (sup_le kle (s.box_le_full U))).trans
  change s.total.rk ≤ _
  have u (i) : U i ≤ (s.part i).full := by dsimp [U]; split <;> simp
  rw [s.rk_total, s.len_box u, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases e : depth i = 0
  · simp only [U, e, ite_true, Cut.len_bot, add_zero]; exact le_rfl
  · simp only [U, ite_eq_right e, zero_add]; exact le_rfl


/-! ## Adjacent test length inequalities -/

open ResSq

/-- Diagram is two squares offset.

```
      • → •
      ↓   ↓
  • → • → •
  ↓   ↓
  • → •
```

More precisely, (r,s) shift vertically from stage 0→1 and (u,v)
from 1→2; horizontal rows are (a_i,b_i). Vertical through the middle
is exact. First squares push ker (b₀) into ker (b₁) at zero cost;
second squares ensure ker (b₁) pushes to include the image of (a₂) on im (u).
-/
theorem stair {a₁ a₂ b₀ b₁ r s u v : C.Arr}
    (h : Sq b₀ b₁ r s) (j : Sq a₁ a₂ u v)
    (m : r.Mono) (e : Exact r v) (c : a₁.im ≤ b₁.ker) :
    len b₀.ker + len u ≤ len b₁.ker + len a₂.ker := by
  have hl : len b₀.ker ≤ len (b₁.ker ⊓ v.ker) := by
    rw [← m.len_map (U := b₀.ker) (by rw [h.top.src]; wt), ← e.eq]
    exact len_mono (le_inf h.map_ker_le (Arr.map_le_im ..))
  have hr : len u ≤ len (v.map b₁.ker) + len a₂.ker := by
    rw [← u.len_im, ← a₂.len_map_add (U := u.im) (by rw [← j.top.tgt]; wt)]
    refine add_le_add (len_mono ?_) (len_mono inf_le_right)
    rw [← Arr.im_comp, ← j.comm, Arr.im_comp]
    exact v.map_mono c

  rw [← v.len_map_add (U := b₁.ker) (by rw [← e.mid, h.top.tgt]; wt)]
  linarith only [hl, hr]

def Bundle.rk (X : Bundle) (W : Grid T C) (A : HMat ℕ) : ℝ :=
  (X.atWidth W A).total.rk

theorem Bundle.rk_eq (X : Bundle) (W : Grid T C) (A : HMat ℕ) :
    X.rk W A = ∑ i, (W.X (X.face i) A).rk :=
  Stack.rk_total _

theorem ComplexPair.bound (c : ComplexPair f g) (hf : f.Valid D.Node) (hg : g.Valid D.Node)
    (w : W.Site D A) :
    X.rk W A ≤ f.test.len W A + g.test.len W A := by
  rw [Bundle.rk, ← (f.on W A).src, ← Arr.len_add_ker, ← Arr.len_im, add_comm]
  exact add_le_add le_rfl (len_mono (c.im_le hf hg w))


variable {B L : HMat ℕ}

namespace Stair

variable (P : Grid.Pencil D W A B L)

def left (X : Bundle) : C.Arr :=
  (X.atWidth W A).diag (X.atWidth P.mid B) (fun i => P.f (X.face i))

def right (X : Bundle) : C.Arr :=
  (X.atWidth P.mid B).diag (X.atWidth W L) (fun i => P.g (X.face i))

theorem mono (hX : X.Valid D.Node) : (left P X).Mono :=
  Stack.mono_diag _ _ (fun i => P.left.on (hX i)) (fun i => P.mono (hX i))

theorem exact (hX : X.Valid D.Node) : Exact (left P X) (right P X) :=
  (Stack.exact_diag_iff _ _ _ (fun i => P.left.on (hX i))
    (fun i => P.right.on (hX i))).mpr (fun i => P.exact (hX i))

theorem sq₁ (hf : f.Valid D.Node) :
    Sq (f.arr W A) (f.arr P.mid B) (left P X) (left P Y) :=
  hf.naturalitySq P.left

theorem sq₂ (hf : f.Valid D.Node) :
    Sq (f.arr P.mid B) (f.arr W L) (right P X) (right P Y) :=
  hf.naturalitySq P.right

theorem len (hX : X.Valid D.Node) :
    OAI.NumberTheory.HeckeWeil.AR.len (right P X) = 2 * X.rk W B - X.rk W A := by
  have e : (left P X).tgt.rk = 2 * X.rk W B := by
    rw [left, Stack.tgt_diag, two_mul]
    change X.rk P.mid B = _
    simp only [Bundle.rk_eq, P.rk, Finset.sum_add_distrib]
  rw [← e, (exact P hX).rk_eq, (mono P hX).len_eq, left, Stack.src_diag, Bundle.rk]
  ring

end Stair


/-- Along a pencil: exactness (numerical equality in `bound`) at the middle
and affine kernel length for the preceding test imply exactness at the start. -/
theorem ComplexPair.propagate (c : ComplexPair f g) (hf : f.Valid D.Node)
    (hg : g.Valid D.Node) (P : Grid.Pencil D W A B L)
    (w : W.Site D A)
    (mid : X.rk W B = f.test.len W B + g.test.len W B)
    (aff : f.test.len W A + f.test.len W L = 2 * f.test.len W B) :
    X.rk W A = f.test.len W A + g.test.len W A := by
  have e := stair (Stair.sq₁ P hg) (Stair.sq₂ P hf)
    (Stair.mono P hg.src) (Stair.exact P hg.src) (c.im_le hf hg P.site)
  rw [Stair.len P hf.src] at e
  change g.test.len W A + _ ≤ g.test.len P.mid B + f.test.len W L at e
  rw [P.len hg] at e
  apply le_antisymm (c.bound hf hg w)
  linarith only [e, mid, aff]


end OAI.NumberTheory.BSD.RADCOM.C05.Four
