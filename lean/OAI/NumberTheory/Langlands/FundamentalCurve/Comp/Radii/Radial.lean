module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed

/-! Commuting-square transfer. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ}

namespace Radii
variable {x y : Radii B} {σ : Set Nat.Primes}

def shift (x : Radii B) (a : ℝ) : Radii B where
  obj w := x.obj (a+w)
  rad p u w := x.rad p (a+u) (a+w)

lemma Square.shift (h : x.Square σ) {a} (n : 0 ≤ a) : (x.shift a).Square σ where
  refl p u := h.refl p (add_nonneg n u)
  trans p u v w := h.trans p (add_nonneg n u) (by gcongr) (by gcongr)
  comm p q u v z e := h.comm p q (add_nonneg n u) (by gcongr) (by gcongr) (by linarith)

def Tracks (x y : Radii B) (σ : Set Nat.Primes)
    (f : (w : ℝ) → Mor (x.obj w).gen (y.obj w).gen) :=
  ∀ {p u w}, p ∈ σ → 0 ≤ u → u ≤ w →
    x.gen p u w ≫ₐ f u = f w ≫ₐ y.gen p u w

variable {f : (w : ℝ) → Mor (x.obj w).gen (y.obj w).gen}

lemma Tracks.chain (h : x.Tracks y σ f)
    {p q u v w} (i : p ∈ σ) (j : q ∈ σ) (n : 0 ≤ u) (l : u ≤ v) (r : v ≤ w) :
    (x.gen q v w ≫ₐ x.gen p u v) ≫ₐ f u =
      f w ≫ₐ y.gen q v w ≫ₐ y.gen p u v := by
  rw [Mor.seq_assoc,h i n l,←Mor.seq_assoc,h j (n.trans l) r,Mor.seq_assoc]

lemma Tracks.sub (h : x.Tracks y σ f)
    (m : ∀ w, 0 ≤ w → (f w).Monic) (k : y.Square σ) : x.Square σ where
  refl i n := by
    apply (m _ n).cancel.mp
    rw [h i n le_rfl,k.refl i n,Mor.seq_aid,Mor.aid_seq]
  trans i n l r := by
    apply (m _ n).cancel.mp
    rw [h.chain i i n l r,k.trans i n l r,h i n (l.trans r)]
  comm i j n v z e := by
    apply (m _ n).cancel.mp
    rw [h.chain i j n v (by linarith),h.chain j i n z (by linarith),
      k.comm i j n v z e]

lemma Tracks.quot (h : x.Tracks y σ f)
    (m : ∀ w, 0 ≤ w → (f w).Epic) (k : x.Square σ) : y.Square σ where
  refl i n := by
    apply (m _ n).cancel.mp
    rw [←h i n le_rfl,k.refl i n,Mor.seq_aid,Mor.aid_seq]
  trans i n l r := by
    apply (m _ ((n.trans l).trans r)).cancel.mp
    rw [←h.chain i i n l r,k.trans i n l r,h i n (l.trans r)]
  comm {p q u v z w} i j n l r e := by
    apply (m w (by linarith)).cancel.mp
    rw [←h.chain i j n l (by linarith),←h.chain j i n r (by linarith),
      k.comm i j n l r e]

lemma Spine.disjoint {c} (h : x.Spine σ c) {p q u v w}
    (i : p ∈ σ) (j : q ∈ σ) (d : p ≠ q)
    (u0 : 0 ≤ u) (u1 : u ≤ w) (v1 : v ≤ w) (b : w ≤ u+v) :
    Disjoint (x.gen p u w).ker (x.gen q v w).ker := by
  refine (h.pair i j d u0 (sub_nonneg.mpr u1)
    (show u + (w-u) = w by ring)).mono_right ?_
  rw [←h.trans j (sub_nonneg.mpr u1) (by linarith) v1]
  intro a k
  simp [Mor.mem_ker.mp k]

lemma Square.flat {f : (w : ℝ) → Sb (x.obj w).gen}
    (keep : ∀ {p u w}, p ∈ σ → 0 ≤ u → u ≤ w → (x.gen p u w).push (f w) = f u)
    {c} (rank : ∀ w, 0 ≤ w → rk (f w) = c)
    {p} (i : p ∈ σ) {u w} (n : 0 ≤ u) (b : u ≤ w) :
    Disjoint (f w) (x.gen p u w).ker := by
  have e : rk ((x.gen p u w).push (f w)) + rk (f w ⊓ (x.gen p u w).ker) = rk (f w) :=
    (len _).sb_push_add ..
  rw [keep i n b, rank u n,rank w (n.trans b)] at e
  rw [disjoint_iff]
  exact (eq_of_le_of_rk_ge bot_le (by rw [Sb.rk_bot]; linarith)).symm


lemma Tracks.quot_pair (h : x.Tracks y σ f)
    (m : ∀ w, 0 ≤ w → (f w).Epic) (k : x.Square σ)
    (keep : ∀ {p u w}, p ∈ σ → 0 ≤ u → u ≤ w →
      (x.gen p u w).push (f w).ker = (f u).ker)
    {c} (rank : ∀ w, 0 ≤ w → rk (f w).ker = c)
    {p q u v w} (i : p ∈ σ) (j : q ∈ σ)
    (a : 0 ≤ u) (b : 0 ≤ v) (e : u + v = w)
    (d : Disjoint (x.gen p u w).ker (x.gen q v w).ker) :
    Disjoint (y.gen p u w).ker (y.gen q v w).ker := by
  have U : u ≤ w := by linarith
  have V : v ≤ w := by linarith
  rw [disjoint_iff, ←le_bot_iff]
  intro z t
  obtain ⟨s,hs,rfl⟩ : z ∈ (f w).push (x.gen p u w).ker := by
    obtain ⟨s,rfl⟩ := m w (a.trans U) z
    have z : (x.gen p u w) s ∈ (f u).ker := by
      rw [Mor.mem_ker,←Mor.seq_apply,h i a U,Mor.seq_apply]
      exact Mor.mem_ker.mp t.1
    rw [←keep i a U] at z
    obtain ⟨r,o,l⟩ := z
    exact ⟨s-r,by simp [l], by simp [Mor.mem_ker.mp o]⟩
  have z : s ∈ (x.gen q v w).ker := by
    rw [Mor.mem_ker,←Sb.mem_bot]
    rw [←(Square.flat keep rank i le_rfl b).eq_bot]
    constructor
    · rw [Mor.mem_ker,←Mor.seq_apply,h j b V,Mor.seq_apply]
      exact Mor.mem_ker.mp t.2
    · rw [Mor.mem_ker,←Mor.seq_apply,k.comm i j le_rfl b a (by linarith),
        Mor.seq_apply,Mor.mem_ker.mp hs]
      simp
  have g : s ∈ (⊥ : Sb _) := d.eq_bot ▸ ⟨hs,z⟩
  simp [Sb.mem_bot.mp g]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Radii
