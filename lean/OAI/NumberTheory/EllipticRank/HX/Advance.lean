module

public import OAI.NumberTheory.EllipticRank.HX.Peel
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.HX.Factor
public import OAI.NumberTheory.RankCircuits.HX.PiMap

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {V : C.Obj}

/-- Triangular solve in HX: blocks at equal weight diagonal.
By peel and injectivity → bijectivity on endomorphisms. -/
theorem bijective_of_lower {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
    (D : (Πₕ i, A i) ⟶ₕ Πₕ i, A i)
    (w : I → ℝˢ)
    (diag : ∀ i, ((eval A i).comp (D.comp (single A i))).Injective)
    (off : ∀ i j, i ≠ j → w i ≤ w j →
      (eval A i).comp (D.comp (single A j)) = 0)
    (hA : Legal A := by legal)
    (hw : Legal w := by legal) :
    D.Bijective := by
  refine Injective.bijective (injective_iff_dim_le_rank.mpr ?_) le_rfl
  have t := Sub.triangular_rank w D.range
    (fun i => D.comp (single A i)) (eval A)
    (fun i => by rw [range,image_comp]; exact image_le_range ..)
    off
  rw [dim_pi A, rank]
  simpa only [rank_of_diag] using t
where
  rank_of_diag i : ((eval A i).comp (D.comp (single A i))).rank = (A i).dim :=
    (diag i).rank

namespace Advance

abbrev Span (n : ℕˢ) := HFin (n+1)

@[internal] def point (n k : ℕˢ) : Span n :=
  ★((⟨min k n, by omega⟩ : Fin (n+1)))

theorem val_point {n k} (le : k ≤ n) : hval (point n k) = k := by
  standardize with le; exact min_eq_left le

variable (n : ℕˢ) [G.Small (Span n)] (f : ℕˢ → (V ⟶ₕ V))

open Classical in
/-- Difference from recurrence, lower unipotent. -/
def drive : (Πₕ _ : Span n, V) ⟶ₕ (Πₕ _ : Span n, V) :=
  pi (fun i =>
    eval (fun _ => V) i - if hval i = 0 then 0 else
      (f (hval i-1)).comp (eval (fun _ => V) (point n (hval i-1))))

@[legal] theorem legal_drive : Legal (@drive G kx C) := by unfold drive; legal

variable (hf : Legal f)
include hf

theorem eval_zero (x : ((Πₕ _ : Span n, V)).El ⊤) :
    (drive n f x).eval (point n 0) = x.eval (point n 0) := by
  rw [drive,eval_pi,ite_eq_left (val_point (by standardize; omega))]
  simp

theorem eval_succ (x : ((Πₕ _ : Span n, V)).El ⊤) (k) (hk : k < n) :
    (drive n f x).eval (point n (k+1)) =
      x.eval (point n (k+1)) - f k (x.eval (point n k)) := by
  rw [drive,eval_pi,val_point (by standardize with hk; omega),
    ite_eq_right (by standardize; omega), show k+1-1=k by standardize; omega]
  simp

theorem col (i j : Span n) (le : hval i ≤ hval j) (x : V.El ⊤) :
    (drive n f (single (fun _ => V) j x)).eval i =
      (single (fun _ => V) j x).eval i := by
  rw [drive, eval_pi]
  split
  · simp
  · next hi =>
    have e : point n (hval i-1) ≠ j := by
      standardize with hi le
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [sub_apply,comp_apply,eval_apply,eval_apply, eval_single_of_ne e]; simp

theorem bij : (drive n f).Bijective := by
  refine bijective_of_lower _ (fun i => hval i) ?_ ?_
  · intro i
    apply injective_iff.mpr
    intro x
    rw [comp_apply,comp_apply,eval_apply,col n f hf i i le_rfl, eval_single_self]
    exact fun h => h
  · intro i j ne h
    ext x
    have le : hval i ≤ hval j := by standardize with h; exact_mod_cast h
    rw [comp_apply,comp_apply,eval_apply,col n f hf i j le, eval_single_of_ne ne, zero_apply]

def path (hf : Legal f) (k : ℕˢ) : V ⟶ₕ V :=
  (eval (fun _ => V) (point n k)).comp
    (((drive n f).inv (bij n f hf)).comp (single (fun _ => V) (point n 0)))

omit hf in
@[legal] theorem legal_path : Legal (@path G kx C) := by unfold path; legal

theorem path_zero : path n f hf 0 = id V := by
  ext x
  rw [path,comp_apply,comp_apply,eval_apply, id_apply, ← eval_zero n f hf,
    apply_inv,eval_single_self]

theorem path_succ (k) (hk : k < n) :
    path n f hf (k+1) = (f k).comp (path n f hf k) := by
  ext x
  have ne : point n (k+1) ≠ point n 0 := by
    standardize with hk; intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [path,comp_apply,eval_apply]
  rw [← sub_eq_zero, ← eval_succ n f hf _ k hk, apply_inv, eval_single_of_ne ne]

end Advance

open Advance

theorem Advance.small {n : ℕˢ} (hn : G.Mod (n : ℝˢ)) :
    G.Small (Span n) := by
  apply Scale.small_hFin
  have e : ((n+1 : ℕˢ):ℝˢ) = n+1 := by standardize; simp
  rw [e]; trop

/-- Products of endomorphisms through length n (saturating at n).
Input morphisms aren't internal, so we don't use ordinary recursion.
Build a legal family by reading a column of an inverse triangular map.
See `advance_zero` and `advance_succ` below. -/
def advance (n : ℕˢ) (hn : G.Mod n) (f : ℕˢ → (V ⟶ₕ V)) (hf : Legal f)
    (k : ℕˢ) : V ⟶ₕ V :=
  @path G kx C V n (small hn) f hf k

@[legal] theorem legal_advance : Legal (@advance G kx C) := by unfold advance; legal

variable (n : ℕˢ) (hn : G.Mod n) (f : ℕˢ → (V ⟶ₕ V)) (hf : Legal f)

@[simp] theorem advance_zero : advance n hn f hf 0 = id V := by
  have := small hn
  exact path_zero ..

theorem advance_succ (k) (hk : k < n) :
    advance n hn f hf (k+1) = (f k).comp (advance n hn f hf k) := by
  have := small hn
  exact path_succ _ _ _ k hk

end OAI.NumberTheory.RankCircuits.HX.Hom
