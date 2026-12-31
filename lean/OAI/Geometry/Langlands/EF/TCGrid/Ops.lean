module
public import OAI.Geometry.Langlands.EF.TCGrid.Basic
public import Mathlib.Data.Nat.Pairing
import OAI.Geometry.Langlands.EF.BV.Arithmetic
import Mathlib.Tactic.Ring

/-! Pointwise column operations. -/

public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.TCGrid

variable {g : TCGrid} {γ X Y Z ι : Type} [Bits X] [Bits Y] [Bits Z] [Finite ι]
  {enc : γ → X} {k l m n : ℕ}

lemma Has.zip {f : γ → ι → Y} {f' : γ → ι → Z}
    (hf : g.Has enc k f) (hf' : g.Has enc l f') :
    g.Has enc (k+l) (fun a i => (f a i, f' a i)) :=
  (hf.pair hf').rewire (j := fun p i => (p.1 i, p.2 i)) <|
    .pi fun i => ((Rewire.eval i).comp .fst).pair ((Rewire.eval i).comp .snd)

lemma Has.point {f : γ → ι → Y} (card : Nat.card ι ≤ g.N) (hf : g.Has enc k f)
    {j : Y → Z} (h : TC ((g.w*(k+1))^9) j) :
    g.Has enc (k+1) (fun a i => j (f a i)) := by
  apply hf.nextTC (j := fun p i => j (p i))
  refine (TC.pi (fun i => h.comp (.rewire (.eval i)))).mono ?_
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at card
  simpa [finsum_eq_sum_of_fintype] using Nat.mul_le_mul_right ((g.w * (k+1))^9) card

namespace Col

variable {f f' x y : γ → ι → ℕ}

private lemma overhead {w : ℕ} (hw : 1000 ≤ w) : 100*w+100*(w+1)^2 ≤ w^9 := by
  calc
    _ ≤ w^3 := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hw
      ring_nf
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private abbrev BVn (g : TCGrid) (k : ℕ) := BitVec (g.w*k)

private lemma bin (hf : g.Col enc k f) (hf' : g.Col enc l f')
    (op : BVn g (k+l+1) → BVn g (k+l+1) → BVn g (k+l+1))
    (tc : TC ((g.w*(k+l+1))^9) (fun p : _ × _ => op p.1 p.2))
    {z : γ → ι → ℕ}
    (eq : ∀ a i u v, u.toNat = f a i → v.toNat = f' a i → (op u v).toNat = z a i) :
    g.Col enc (k+l+1) z :=
  ((((hf.toBitVec _).zip (hf'.toBitVec _)).point hf.card tc).toNat' hf.card le_rfl).congr
    fun a i => eq a i _ _ (hf.recover (by omega) a i) (hf'.recover (by omega) a i)

lemma add (hf : g.Col enc k f) (hf' : g.Col enc l f') :
    g.Col enc (k+l+1) (fun a i => f a i + f' a i) := by
  refine bin hf hf' (· + ·) (BV.tc_add.mono (le_trans ?_ (overhead (g.large' _)))) ?_
  · omega
  intro a i u v e e'
  rw [BitVec.toNat_add, e, e', Nat.mod_eq_of_lt]
  have h := (hf.mono (Nat.le_add_right _ l)).bound a i
  have h' := (hf'.mono (Nat.le_add_left _ k)).bound a i
  rw [Nat.mul_succ, pow_add]
  have two : 2 ≤ 2^g.w := Nat.le_self_pow (by have := g.large; omega) _
  exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ two)

lemma sub (hf : g.Col enc k f) (hf' : g.Col enc l f') :
    g.Col enc (k+l+1) (fun a i => f a i - f' a i) := by
  refine bin hf hf' (fun u v => cond (v.ule u) (u-v) 0) ?_ ?_
  · unfold BVn
    tvolume
    simp only [width_bitVec]
    exact le_trans (by omega) (overhead (g.large' _))
  intro a i u v e e'
  simp only [← e, ← e', Bool.cond_eq_ite, BitVec.ule_iff_le]
  split
  · exact BitVec.toNat_sub_of_le ‹_›
  · exact (Nat.sub_eq_zero_of_le (le_of_not_ge ‹¬v ≤ u›)).symm

lemma mul (hf : g.Col enc k f) (hf' : g.Col enc l f') :
    g.Col enc (k+l+1) (fun a i => f a i * f' a i) := by
  refine bin hf hf' (· * ·) (BV.tc_mul.mono (le_trans ?_ (overhead (g.large' _)))) ?_
  · omega
  intro a i u v e e'
  rw [BitVec.toNat_mul, e, e', Nat.mod_eq_of_lt]
  rw [Nat.mul_succ, pow_add, Nat.mul_add, pow_add]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (hf.bound a i) (hf'.bound a i))
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

lemma div (hf : g.Col enc k f) (hf' : g.Col enc l f') :
    g.Col enc (k+l+1) (fun a i => f a i / f' a i) :=
  bin hf hf' (· / ·) (BV.tc_div.mono (le_trans (by omega) (overhead (g.large' _))))
    (by intro a i u v e e'; rw [BitVec.toNat_udiv, e, e'])

lemma mod (hf : g.Col enc k f) (hf' : g.Col enc l f') :
    g.Col enc (k+l+1) (fun a i => f a i % f' a i) :=
  bin hf hf' (· % ·) (BV.tc_mod.mono (le_trans (by omega) (overhead (g.large' _))))
    (by intro a i u v e e'; rw [BitVec.toNat_umod, e, e'])

private lemma mux (test : ℕ → ℕ → Prop) [DecidableRel test]
    (hf : g.Col enc k f) (hf' : g.Col enc l f') (hx : g.Col enc m x) (hy : g.Col enc n y)
    (cmp : BVn g (k+l+m+n+1) → BVn g (k+l+m+n+1) → Bool)
    (tc : TC (13*(g.w*(k+l+m+n+1))) (fun p : _ × _ => cmp p.1 p.2))
    (eq : ∀ u v, cmp u v = true ↔ test u.toNat v.toNat) :
    g.Col enc (k+l+m+n+1) (fun a i => if test (f a i) (f' a i) then x a i else y a i) := by
  let w := g.w*(k+l+m+n+1)
  let B := BitVec w
  have tc' : TC (w^9) (fun p : ((B × B) × B) × B => cond (cmp p.1.1.1 p.1.1.2) p.1.2 p.2) := by
    tvolume [tc]
    simp only [B, w, width_bitVec]
    exact le_trans (by omega) (overhead (g.large' _))
  have z := (((hf.toBitVec w).zip (hf'.toBitVec w)).zip (hx.toBitVec w)).zip (hy.toBitVec w)
  apply ((z.point hf.card tc').toNat' hf.card le_rfl).congr
  intro a i
  simp only [Bool.cond_eq_ite, eq, w, hf.recover (l := k+l+m+n+1) (by omega),
    hf'.recover (l := k+l+m+n+1) (by omega)]
  split
  · exact hx.recover (by omega) a i
  · exact hy.recover (by omega) a i

lemma iteLT (hf : g.Col enc k f) (hf' : g.Col enc l f')
    (hx : g.Col enc m x) (hy : g.Col enc n y) :
    g.Col enc (k+l+m+n+1) (fun a i => if f a i < f' a i then x a i else y a i) :=
  mux (· < ·) hf hf' hx hy BitVec.ult
    (BV.tc_ult.mono (by have := g.large' (k+l+m+n); omega))
    (fun _ _ => BitVec.ult_iff_lt)

lemma iteLE (hf : g.Col enc k f) (hf' : g.Col enc l f')
    (hx : g.Col enc m x) (hy : g.Col enc n y) :
    g.Col enc (k+l+m+n+1) (fun a i => if f a i ≤ f' a i then x a i else y a i) :=
  mux (· ≤ ·) hf hf' hx hy BitVec.ule
    (BV.tc_ule.mono (by omega))
    (fun _ _ => BitVec.ule_iff_le)

lemma iteEq (hf : g.Col enc k f) (hf' : g.Col enc l f')
    (hx : g.Col enc m x) (hy : g.Col enc n y) :
    g.Col enc (k+l+m+n+1) (fun a i => if f a i = f' a i then x a i else y a i) :=
  mux (· = ·) hf hf' hx hy same
    (TC.same.mono (by simp only [BVn, width_bitVec]; omega))
    (fun _ _ => (same_eq_true ..).trans BitVec.toNat_inj.symm)

lemma pair (hf : g.Col enc k f) (hf' : g.Col enc l f') :
    g.Col enc (6*(k+l+1)) (fun a i => Nat.pair (f a i) (f' a i)) :=
  (hf.iteLT hf' ((hf'.mul hf').add hf) (((hf.mul hf).add hf).add hf')).mono (by omega)

lemma min (hf : g.Col enc k f) (hf' : g.Col enc l f') :
    g.Col enc (k+l+1) (fun a i => min (f a i) (f' a i)) := by
  refine bin hf hf' (fun u v => cond (u.ule v) u v) ?_ ?_
  · unfold BVn
    tvolume
    simp only [width_bitVec]
    exact le_trans (by omega) (overhead (g.large' _))
  intro a i u v e e'
  simp only [← e, ← e', Bool.cond_eq_ite, BitVec.ule_iff_le]
  split
  · exact (min_eq_left ‹u ≤ v›).symm
  · exact (min_eq_right (le_of_not_ge ‹¬ u ≤ v›)).symm

lemma max (hf : g.Col enc k f) (hf' : g.Col enc l f') :
    g.Col enc (k+l+1) (fun a i => max (f a i) (f' a i)) := by
  refine bin hf hf' (fun u v => cond (u.ule v) v u) ?_ ?_
  · unfold BVn
    tvolume
    simp only [width_bitVec]
    exact le_trans (by omega) (overhead (g.large' _))
  intro a i u v e e'
  simp only [← e, ← e', Bool.cond_eq_ite, BitVec.ule_iff_le]
  split
  · exact (max_eq_right ‹u ≤ v›).symm
  · exact (max_eq_left (le_of_not_ge ‹¬ u ≤ v›)).symm

end Col
end OAI.Geometry.Langlands.EF.TCGrid
