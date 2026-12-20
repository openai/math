module
public import OAI.NumberTheory.EllipticRank.XTR.Whole
public import OAI.NumberTheory.RankCircuits.Flags.Via
public import OAI.NumberTheory.RankCircuits.Flags.Extract

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag

/-- Integer-valued rounding of the mean: on integer inputs `u` chooses lower or upper. -/
def halve (X Y : V.Flag) (u : fixed Bool) : V.Flag :=
  (((X + Y).scale (1/2)).shift (if u = std true then 1/2 else 0)
    (by split <;> trop)).zfloor

@[legal] theorem legal_halve : Legal (halve (V := V)) := by unfold halve; legal

variable {X Y : V.Flag} {a b : ℤˢ}

theorem ZOn.halve (hx : X.ZOn a b) (hy : Y.ZOn a b) (u) :
    (X.halve Y u).ZOn a b := by
  have t : ((X + Y).scale (1/2)).Within a b :=
    ((hx.within.add hy.within).scale (1/2)).mono
      (by rw [max_eq_left (by trop)]; linarith) (by rw [max_eq_left (by trop)]; linarith)
  refine ⟨integral_zfloor _,⟨?_,?_⟩⟩
  · intro r l; rw [Flag.halve,cut_zfloor,cut_shift]
    refine t.low ?_
    have : (hceil r : ℝˢ) ≤ a := by exact_mod_cast hceil_le.mpr l
    split <;> trop
  · intro r l; rw [Flag.halve,cut_zfloor,cut_shift]
    refine t.high ?_
    have : (b:ℝˢ) + 1 ≤ hceil r := by
      standardize with l
      exact_mod_cast Int.add_one_le_iff.mpr (Int.lt_ceil.mpr l)
    split <;> trop

private theorem turn (t : ℝˢ) :
    let a := hceil ((hceil (t - 1/2) : ℝˢ) / (1/2))
    let b := hceil (((hceil t : ℝˢ) - 1/2) / (1/2))
    let c := hceil (t / (1/2))
    let d := hceil ((t - 1/2) / (1/2))
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  standardize
  obtain ⟨n,h⟩ : ∃ n : ℤ, ⌈t⌉ = n := ⟨_,rfl⟩
  have e := Int.ceil_eq_iff.mp h
  push_cast
  by_cases g : (n:ℝ) - 1/2 < t
  · left
    rw [h, show ⌈t - 1 / 2⌉ = n by rw [Int.ceil_eq_iff]; constructor <;> linarith]
    refine ⟨Eq.trans (b := 2*n) ?_ (Eq.symm ?_), Eq.trans (b := 2*n-1) ?_ (Eq.symm ?_)⟩
    all_goals rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  · right
    rw [h, show ⌈t - 1 / 2⌉ = n-1 by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith]
    refine ⟨Eq.trans (b := 2*n-2) ?_ (Eq.symm ?_), Eq.trans (b := 2*n-1) ?_ (Eq.symm ?_)⟩
    all_goals rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith

def selfLeak (X : V.Flag) (f : V.End) := X.leak f X

@[legal] theorem legal_selfLeak : Legal (selfLeak (V := V)) := by unfold selfLeak; legal

theorem Integral.halve_loss (hx : X.Integral) (hy : Y.Integral) (f : V.End) :
    (X.halve Y (std false)).selfLeak f + (X.halve Y (std true)).selfLeak f ≤
      X.selfLeak f + Y.selfLeak f := by
  let M := (X+Y).scale (1/2)
  apply le_trans (b := M.selfLeak f + (M.shift (1/2)).selfLeak f)
  · unfold selfLeak
    rw [← leak_shift (a := 1/2) (ma := by trop)]
    apply le_of_eq
    layer t
    simp only [M,halve,cut_shift,cut_zfloor,cut_scale (by trop : (0:ℝˢ) < 1/2),
      ite_eq_right (show std false ≠ std true by standardize; decide),
      ite_true,sub_zero]
    rw [← funext (hx.add hy)]
    beta_reduce
    rcases turn t with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    exact add_comm ..
  unfold selfLeak M
  apply le_trans _ (leak_add_add ..)
  rw [leak_shift,leak_scale, show max (G.res (1/2)) 0 = 1/2 by rtrop]
  linarith

theorem Integral.free (hx : X.Integral) (f : V.End) :
    X.selfLeak f = 0 ↔ ∀ t, f.image (X.cut t) ≤ X.cut t := by
  refine ⟨fun h t => ?_, leak_eq_zero _ _ _⟩
  rw [← hx]
  generalize hceil t = n
  obtain ⟨g,k⟩ := X.grain
  rcases le_or_gt (n:ℝˢ) g.lo with l | l
  · rw [On.low k l]; exact le_top
  rcases lt_or_ge g.hi (n:ℝˢ) with u | u
  · simp [On.high k u]
  have m : G.Mod n := by trop
  have p := X.cut_le_leak f X (n - 1/2) n (by trop) m
  unfold selfLeak at h
  rw [h, ← hx ((n:ℝˢ)-1/2), show hceil ((n:ℝˢ)-1/2) = n by
      standardize; push_cast; rw [Int.ceil_eq_iff]; constructor <;> linarith,
    show max (G.res n - G.res (n - 1/2)) 0 = 1/2 by rtrop] at p
  exact Sub.leak_eq_zero.mp (le_antisymm (by linarith only [p]) (Sub.leak_nonneg ..))
