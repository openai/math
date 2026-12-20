module
public import OAI.NumberTheory.EllipticRank.Dense.Fold
public import OAI.NumberTheory.EllipticRank.Dense.Interval

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense.Runner
open NSA.Dense Growth

/-- Stores one array for each of a series of shapes. -/
abbrev Stack := ℕ → Sheet

@[internal] def layer (F : Hy Stack) (i : ℕˢ) : Hy Sheet := ★(F i)
@[internal] def opp (n i : ℕˢ) : ℕˢ := n - 1 - i
lemma opp_mod {n : ℕˢ} (hn : G.Mod n) (i : ℕˢ) : G.Mod (opp n i) := by
  have h : (opp n i : ℝˢ) ≤ n := by standardize; norm_cast; omega
  trop

variable (R : Runner X Y) {n k d : ℕˢ}

/-- Score for shape i × (n-1-i). -/
def entry (d : ℕˢ) (hn : G.Mod n) (F : Hy Stack) (i : HFin n) : G.R :=
  R.score d (hval i) (opp n (hval i)) (mod_val i hn) (opp_mod hn _) (layer F (hval i))

/-- Total score over shapes. -/
def total (d n : ℕˢ) (hn : G.Mod n) (F : Hy Stack) : G.R :=
  have := Scale.small_hFin hn
  Scale.sum (R.entry d hn F)

@[legal] lemma legal_entry : Legal (@entry G _ _ X Y R) := by unfold entry; legal
@[legal] lemma legal_total : Legal R.total := by unfold total; legal

variable {R}

/-- Peel bit to double `n`; use each input shape twice. -/
@[internal] def twice (F : Hy Stack) : Hy Stack :=
  ★(fun i => unfoldBit (F (i/2)))

lemma two_mod (hn : G.Mod n) : G.Mod (↑(n*2 : ℕˢ)) := by push_cast; trop

/-- Peeling at least quadruples total. -/
lemma total_twice (h : R.Rules k) (hd : d < k) (hn : G.Mod n) (F : Hy Stack) :
    4 * R.total (d+1) n hn F ≤ R.total d (n*2) (two_mod hn) (twice F) := by
  have := Scale.small_hFin hn
  have := Scale.small_hFin (two_mod hn)
  have step (i : HFin n) (j : HFin (n*2)) (he : hval j / 2 = hval i) :
      2 * R.entry (d+1) hn F i ≤ R.entry d (two_mod hn) (twice F) j := by
    have t : layer (twice F) (hval j) = expandSheet (layer F (hval i)) := by
      rw [← he]; standardize; rfl
    unfold entry
    rw [t]
    exact score_double h hd _ _ _ _
      (by standardize with he; push_cast at *; omega)
      (by standardize with he; push_cast at *; omega) _
  dsimp only [total]
  rw [sum_two (R.entry d (two_mod hn) (twice F)), ←Scale.sum_add, ← Scale.sum_mul]
  · refine Scale.sum_mono (by legal) (by legal) (fun i => ?_)
    rw [show (4 : G.R) = 2 + 2 by norm_num,add_mul]
    exact add_le_add
      (step _ _ (by rw [even_val]; standardize; push_cast; omega))
      (step _ _ (by rw [odd_val]; standardize; push_cast; omega))
  all_goals legal

/-- Shrink choices (uniform storage). -/
abbrev Seeds (w l : ℕˢ) := HFin w ⟶ᵢ (HFin l ×ᵢ HFin w)

variable {w l : ℕˢ}

/-- Shrink from `n+1` to `n`. -/
@[internal] def down (n : ℕˢ) (F : Hy Stack) (s : Seeds w l) : Hy Stack :=
  ★(fun i => if h : i < w then
    packBit i (n-1-i) (s ⟨i,h⟩).1 (s ⟨i,h⟩).2 (F (i+1)) (F i)
    else 0)

lemma score_congr {m n m' n' : ℕˢ}
    {hm : G.Mod m} {hn : G.Mod n} {hm' : G.Mod m'} {hn' : G.Mod n'}
    {A A' : Hy Sheet} (em : m = m') (en : n = n') (e : A = A') :
    R.score d m n hm hn A = R.score d m' n' hm' hn' A' := by subst_vars; rfl

/-- Shrink bound for total. Maximize scores (allow extra candidates to simplify indexing)
and sum shrink inequalities via `urn`. -/
lemma total_down [Flat Y] (h : R.Rules k) (hd : d ≤ k)
    (hn : G.Mod n) (hw : G.Mod w) (nw : n < w) (hl : G.Mod l) (lp : 0 < l) (F : Hy Stack) :
    ∃ s : Seeds w l,
      (G.res l-1) * ((G.res n-2) * R.total d (n+1) (succMod hn) F) ≤
        (G.res l * G.res n) * R.total d n hn (down n F s) := by
  have := Scale.small_hFin hn
  have := Scale.small_hFin (succMod hn)
  have := Scale.small_hFin hw
  have := Scale.small_hFin hl
  have ne : Nonempty (HFin l ×ᵢ HFin w) := by
    standardize with lp nw
    exact ⟨(⟨_,lp⟩,⟨_,nw⟩)⟩
  let packed (i : HFin n) (v : HFin l ×ᵢ HFin w) :=
    shrinkSheet (hval i) (opp n (hval i)) (hval (ifst v)) (hval (isnd v))
      (layer F (hval i+1)) (layer F (hval i))
  let f (i : HFin n) v :=
    R.score d (hval i) (opp n (hval i)) (mod_val i hn) (opp_mod hn _) (packed i v)
  have lf : Legal f := by unfold f packed; legal
  obtain ⟨v,lv,max⟩ := lf.choose_max (by legal)
  obtain ⟨v,rfl⟩ := lv.internal

  obtain ⟨s,image⟩ :
      ∃ s : Seeds w l, ∀ i : HFin n, layer (down n F s) (hval i) = packed i (v i) := by
    unfold packed
    standardize with nw ne
    refine ⟨(fun i => if h : i.val < n then v ⟨i.val,h⟩ else ne.some), fun i => ?_⟩
    simp [i.isLt.trans nw]
  refine ⟨s,?_⟩
  have l1 : (1 : ℝˢ) ≤ l := by standardize with lp; exact_mod_cast lp
  unfold total
  dsimp only
  refine urn _ (fun i => nonneg ..) _ _ _ (by rtrop) ?_
  intro i
  have hs := score_step h hd (mod_val i hn) (opp_mod hn (hval i))
    (layer F (hval i+1)) (layer F (hval i)) hl lp (R.entry d hn (down n F s) i)
    (fun t x ht hx => by
      rw [entry,image]
      obtain ⟨y,hy,hy'⟩ : ∃ y : HFin l ×ᵢ HFin w, hval (ifst y) = t ∧ hval (isnd y) = x := by
        standardize with ht hx nw
        exact ⟨(⟨_,ht⟩,⟨_,by omega⟩),rfl,rfl⟩
      subst t x
      exact max i y)

  have sz : G.res (hval i) + G.res (opp n (hval i)) + 1 = G.res n := by
    have : (hval i : ℝˢ) + (opp n (hval i)) + 1 = n := by
      standardize; norm_cast; omega
    rtrop only [hn,mod_val i hn,opp_mod hn (hval i),this]
  rw [sz, ← mul_assoc] at hs
  rw [show G.res n - 1 - G.res (hval i) = G.res (opp n (hval i)) by linear_combination -sz]
  refine le_trans (le_of_eq ?_) hs
  congr 1
  congr 1
  · congr 1
    exact score_congr (high_val i)
      (by rw [high_val]; standardize; omega)
      (by rw [high_val])
  · congr 1
    exact score_congr (low_val i)
      (by rw [low_val]; standardize; omega)
      (by rw [low_val])

@[internal] def monoStack (A : Hy Letter) : Hy Stack := ★(fun _ _ _ => A)

lemma total_init (A : Hy Letter) (hn : G.Mod n) (nh : 3 ≤ n) :
    (R.read d A).rank ≤ R.total d n hn (monoStack A) := by
  have := Scale.small_hFin hn
  obtain ⟨i,r,c⟩ :
      ∃ i : HFin n, Nonempty (HFin (hval i)) ∧ Nonempty (HFin (opp n (hval i))) := by
    standardize with nh
    push_cast at nh
    exact ⟨⟨1,by omega⟩, inferInstance, ⟨⟨0,by simp; omega⟩⟩⟩
  dsimp only [total]
  refine le_trans ?_ (Scale.single_le_sum (by legal) (fun j => nonneg ..) i)
  have := Scale.small_hFin (mod_val i hn)
  have := Scale.small_hFin (opp_mod hn (hval i))
  obtain ⟨a⟩ := r
  obtain ⟨b⟩ := c
  have e := rank_entry (R.block d _ _ (layer (monoStack A) (hval i))) a b
  rw [block_entry, show letter _ _ _ = A by standardize; rfl] at e
  exact e

lemma total_zero (h : R.Rules k) (F : Hy Stack) (hn : G.Mod n) : R.total 0 n hn F = 0 := by
  have := Scale.small_hFin hn
  dsimp only [total]
  rw [show R.entry 0 hn F = fun _ => 0 by funext i; exact score_zero h ..,
    Scale.sum_const,mul_zero]

end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
