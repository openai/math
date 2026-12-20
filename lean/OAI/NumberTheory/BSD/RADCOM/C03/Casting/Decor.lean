module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Diagonal

/-!
# Decorated permutation wires

The elementary degree-preserving isomorphisms.
Here also a convenient test for plain permutations: an invertible
wire which carries pieces to identical pieces covering the source.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]
open Wire

def Decor (a : Dye S A ι) (b : Dye S A κ) (m : Wire A ι κ) : Prop :=
  ∃ σ : ι ≃ κ, ∃ g : ι → (A ⟶ᵍ A), line σ g = m ∧ Dye.act σ g a = b

namespace Decor

lemma one [DecidableEq ι] (a : Dye S A ι) : Decor a a 1 :=
  ⟨.refl _,_,fwd_id,Dye.perm_refl a⟩

variable {a : Dye S A ι} {b : Dye S A κ} {m : Wire A ι κ}

lemma tensor (z : A ▣ B ⟶ᵍ C) (h : Decor a b m)
    {c : Dye S B τ} {d : Dye S B υ} {n} (k : Decor c d n) :
    Decor (Dye.tensor z a c) (Dye.tensor z b d) (tensor z m n) := by
  obtain ⟨σ,g,rfl,rfl⟩ := h
  obtain ⟨e,f,rfl,rfl⟩ := k
  rw [Dye.tensor_act,tensor_line]
  exact ⟨σ.prodCongr e,_,rfl,rfl⟩

section
open Chip
variable [Polished S.X] [Cell.ExactTheory]

lemma reg (h : Decor a b m) (x : Chip S A ι) :
    (map m x).Reg ↔ x.Reg := by
  obtain ⟨σ,g,rfl,-⟩ := h
  exact reg_line σ g x

lemma deg (h : Decor a b m) (x : Chip S A ι) :
    deg b (map m x) = deg a x := by
  obtain ⟨σ,g,rfl,rfl⟩ := h
  exact deg_line σ g a x

end

variable [∀ v, Polished (S.Y v)]

lemma pack {D : Type*} {I K : D → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (K p)]
    {e : ∀ p, I p → ι} {f : ∀ p, K p → κ}
    (he : Divides e) (hf : Divides f)
    (h : ∀ p, ∃ x y n, Dye.Part (e p) x a ∧ Dye.Part (f p) y b ∧ Decor x y n ∧
      m * fwd A (e p) = fwd A (f p) * n) : Decor a b m := by
  choose x y n hx hy hn hm using h
  unfold Decor at hn
  choose σ g hs hg using hn
  obtain ⟨t,ht⟩ := he.exists_equiv hf σ
  obtain ⟨u,hu⟩ := he.exists_stitch _ g
  refine ⟨t,u,?_,?_⟩
  · apply eq_of_cover he
    intro p
    rw [hm p,← hs p]
    exact line_col (σ p) t (g p) u (ht p) (hu p)
  apply Dye.test_eq
  intro j
  obtain ⟨p,i,rfl⟩ := hf.cover j
  refine ⟨_,_,f p,y p,⟨i,rfl⟩,?_,hy p⟩
  rw [← hg p]
  exact (hx p).act (σ p) t (g p) u _ (ht p) (hu p)

lemma pair {σ ς : Type} [Fintype σ] [Fintype ς]
    {l : ι → σ} {r : τ → σ} {l' : κ → ς} {r' : υ → ς}
    (p : Fork l r) (q : Fork l' r')
    (h : Decor a b m) {c : Dye S A τ} {d : Dye S A υ} {n} (k : Decor c d n)
    (w : Wire A σ ς)
    (wl : w * fwd A l = fwd A l' * m)
    (wr : w * fwd A r = fwd A r' * n) :
    Decor (Dye.pair p a c) (Dye.pair q b d) w := by
  apply pack p.divides q.divides
  rintro (_|_)
  · exact ⟨a,b,m,Dye.pair_left p a c,Dye.pair_left q b d,h,wl⟩
  · exact ⟨c,d,n,Dye.pair_right p a c,Dye.pair_right q b d,k,wr⟩

open Chip in
lemma deg_graph [Polished S.X] [Cell.ExactTheory]
    (h : Decor a b m) {l : ι → τ} {r : κ → τ} (q : Fork l r)
    {x : Chip S A ι} (hx : x.Reg) :
    Chip.deg (Dye.pair q a b) (map (fwd A l + fwd A r * m) x) = Chip.deg a x := by
  classical
  let L : ι → ι ⊕ ι := Sum.inl
  let R : ι → ι ⊕ ι := Sum.inr
  have p : Fork L R := Fork.sum
  let w := fwd A l * back A L + (fwd A r * m) * back A R
  have wl : w * fwd A L = fwd A l * (1 : Wire A ι ι) := by
    unfold w
    rw [Matrix.add_mul,Matrix.mul_assoc,p.ll,Matrix.mul_assoc,p.rl,Matrix.mul_zero,add_zero]
  have wr : w * fwd A R = fwd A r * m := by
    unfold w
    rw [Matrix.add_mul,Matrix.mul_assoc,p.lr,Matrix.mul_zero,zero_add,
      Matrix.mul_assoc _ (back A R),p.rr,Matrix.mul_one]
  have hw := pair p q (one a) h w wl wr
  rw [Matrix.mul_one] at wl
  rw [← wl,← wr,← Matrix.mul_add,Chip.map_mul,hw.deg,deg_diagonal p a hx]

omit [∀ v, Polished (S.Y v)] [Fintype τ] [Fintype κ] in
private lemma fwd_inj (e f : τ → κ) (h : fwd A e = fwd A f) (i : τ) :
    e i = f i := by
  classical
  by_contra k
  have := Matrix.ext_iff.mpr h (e i) i
  simp [fwd_apply,k] at this

omit [∀ v, Polished (S.Y v)] in
private lemma fwd_bij [DecidableEq ι] [DecidableEq κ]
    (e : ι → κ) (n : Wire A κ ι) (l : n * fwd A e = 1) (r : fwd A e * n = 1) :
    Function.Bijective e := by
  constructor
  · intro i j k
    by_contra ne
    have a := Matrix.ext_iff.mpr l i i
    have b := Matrix.ext_iff.mpr l i j
    simp [k,ne] at a b
    exact one_ne_zero (a.symm.trans b)
  intro j
  by_contra! h
  have := Matrix.ext_iff.mpr r j j
  simp [Matrix.mul_apply, fwd_apply, fun i => (h i).symm] at this

theorem test_plain [DecidableEq ι] [DecidableEq κ]
    (iso : ∃ n : Wire A κ ι, n * m = 1 ∧ m * n = 1)
    (h : ∀ i, ∃ (τ : Type) (_ : Fintype τ) (e : τ → ι) (f : τ → κ)
      (x : Dye S A τ), i ∈ Set.range e ∧ Dye.Part e x a ∧ Dye.Part f x b ∧
      m * fwd A e = fwd A f) : Decor a b m := by
  have col (i) : ∃ j, ∀ k, m k i = if k = j then 1 else 0 := by
    obtain ⟨_,_,e,f,_,⟨i,rfl⟩,_,_,t⟩ := h i
    exact ⟨f i,fun k => by rw [← mul_fwd m e, t, fwd_apply]⟩
  choose s hs using col
  have w : m = fwd A s := Matrix.ext fun _ i => by rw [hs, fwd_apply]
  subst m
  obtain ⟨n,l,r⟩ := iso
  let σ := Equiv.ofBijective s (fwd_bij s n l r)
  refine ⟨σ,fun _ => S.F.id A, rfl, ?_⟩
  change Dye.perm σ a = b
  apply Dye.test_eq
  intro j
  obtain ⟨i,rfl⟩ := σ.surjective j
  obtain ⟨_,_,e,f,x,⟨i,rfl⟩,p,q,t⟩ := h i
  rw [fwd_comp] at t
  have : (fun i => σ (e i)) = f := funext (fwd_inj _ _ t)
  subst f
  exact ⟨_,_,_,x,⟨i,rfl⟩,p.trans (Dye.part_perm σ a),q⟩

end Decor
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
