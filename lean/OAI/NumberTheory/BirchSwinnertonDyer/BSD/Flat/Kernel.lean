module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Iso
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.Defs

/-! Separated kernels: action and restriction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

namespace Ker

variable {a b c d : Box P}

section Matrix

variable [CommMonoid K]

def const (b c : Box P) (x : K) : Ker b c K where
  val _ _ := x
  sep := Format.Sep.const x

@[simp] theorem const_val (x : K) (i j) : (const b c x).val i j = x := rfl

def push (k : Ker b c K) (f : P → Q) : Ker (b.push f) (c.push f) K where
  val := k.val
  sep := by
    change ((b.fmt.map f).prod (c.fmt.map f)).Sep _
    rw [← Format.map_prod]
    exact k.sep.map _

@[simp] theorem push_val (k : Ker b c K) (f : P → Q) (i j) :
    (k.push f).val i j = k.val i j := rfl

def transpose (k : Ker b c K) : Ker c b K where
  val i j := k.val j i
  sep := k.sep.comp Prod.swap fun _ _ _ h => ⟨h.2,h.1⟩

@[simp] theorem transpose_val (k : Ker b c K) (i j) :
    k.transpose.val i j = k.val j i := rfl

instance : SMul K (Ker b c K) := ⟨fun x k => ⟨fun i j => x * k.val i j,
  (Format.Sep.const x).mul k.sep⟩⟩

@[simp] theorem smul_val (x : K) (k : Ker b c K) (i j) :
    (x • k).val i j = x * k.val i j := rfl

def prod (k : Ker a b K) (l : Ker c d K) : Ker (a.prod c) (b.prod d) K where
  val i j := k.val i.1 j.1 * l.val i.2 j.2
  sep :=
    (k.sep.comp (F := (a.prod c).fmt.prod (b.prod d).fmt)
      (fun z => (z.1.1,z.2.1)) (fun _ _ _ h => ⟨h.1.1,h.2.1⟩)).mul
    (l.sep.comp (F := (a.prod c).fmt.prod (b.prod d).fmt)
      (fun z => (z.1.2,z.2.2)) (fun _ _ _ h => ⟨h.1.2,h.2.2⟩))

@[simp] theorem prod_val (k : Ker a b K) (l : Ker c d K) (i j) :
    (k.prod l).val i j = k.val i.1 j.1 * l.val i.2 j.2 := rfl

def pi [Finite L] {b c : L → Box P} (k : ∀ l, Ker (b l) (c l) K) :
    Ker (Box.pi b) (Box.pi c) K where
  val i j := ∏ᶠ l, (k l).val (i l) (j l)
  sep := by
    let := Fintype.ofFinite L
    simp only [finprod_eq_prod_of_fintype]
    exact Format.Sep.prod fun l _ =>
      (k l).sep.comp (F := (Box.pi b).fmt.prod (Box.pi c).fmt)
        (fun z => (z.1 l,z.2 l)) (fun _ _ _ h => ⟨h.1 l,h.2 l⟩)

@[simp] theorem pi_val [Finite L] {b c : L → Box P}
    (k : ∀ l, Ker (b l) (c l) K) (i j) :
    (pi k).val i j = ∏ᶠ l, (k l).val (i l) (j l) := rfl

def pow (k : Ker b c K) (n : ℕ) : Ker (b^n) (c^n) K :=
  pi (fun _ : Fin n => k)

end Matrix

variable [CommSemiring K]

instance : Zero (Ker b c K) := ⟨const _ _ 0⟩

@[simp] theorem zero_val (i j) : (0 : Ker b c K).val i j = 0 := rfl

open Classical in
def delta (K : Type) [CommSemiring K] (f : b.I → c.I) (hf : b.fmt.Morph c.fmt f) :
    Ker b c K where
  val i j := if f i = j then 1 else 0
  sep := Format.Sep.delta (F := b.fmt.prod c.fmt) (fun z => f z.1) Prod.snd (fun _ _ _ h => hf h.1) Format.morph_snd

theorem delta_val [DecidableEq c.I] (f : b.I → c.I) (hf : b.fmt.Morph c.fmt f) (i j) :
    (delta K f hf).val i j = if f i = j then 1 else 0 := by
  dsimp [delta]
  split <;> simp_all

def id (b : Box P) (K : Type) [CommSemiring K] : Ker b b K :=
  delta K (fun i => i) fun _ _ _ h => h

def trans (k : Ker a b K) (l : Ker b c K) : Ker a c K where
  val i j := l.act (k.val i) j
  sep := by
    let := Fintype.ofFinite b.I
    let f := (a.fmt.prod c.fmt).prod b.fmt
    simp only [act, finsum_eq_sum_of_fintype]
    exact ((k.sep.comp (F := f) (fun z => (z.1.1,z.2)) (fun _ _ _ h => ⟨h.1.1,h.2⟩)).mul
      (l.sep.comp (F := f) (fun z => (z.2,z.1.2)) (fun _ _ _ h => ⟨h.2,h.1.2⟩))).sum_right

theorem act_apply (k : Ker b c K) (u : b.I → K) (j) :
    k.act u j = ∑ᶠ i, u i * k.val i j := rfl

@[simp] theorem act_trans (k : Ker a b K) (l : Ker b c K) (u : a.I → K) :
    (k.trans l).act u = l.act (k.act u) := by
  let := Fintype.ofFinite a.I
  let := Fintype.ofFinite b.I
  funext j
  simp only [act,trans,finsum_eq_sum_of_fintype,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

@[simp] theorem act_zero (k : Ker b c K) : k.act 0 = 0 := by funext; simp [act]

@[simp] theorem zero_act (u : b.I → K) : (0 : Ker b c K).act u = 0 := by
  funext; simp [act]

@[simp] theorem act_id (u : b.I → K) : (id b K).act u = u := by
  classical
  let := Fintype.ofFinite b.I
  funext j
  simp [act,id,delta_val,finsum_eq_sum_of_fintype]

@[simp] theorem transpose_delta_act (f : b.I → c.I) (hf : b.fmt.Morph c.fmt f)
    (v : c.I → K) (i) : (delta K f hf).transpose.act v i = v (f i) := by
  classical
  let := Fintype.ofFinite c.I
  simp [act,delta_val,finsum_eq_sum_of_fintype]

@[simp] theorem act_add (k : Ker b c K) (u v : b.I → K) :
    k.act (u+v) = k.act u + k.act v := by
  let := Fintype.ofFinite b.I
  funext
  simp [act,add_mul,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

@[simp] theorem act_smul (k : Ker b c K) (x : K) (u : b.I → K) :
    k.act (x • u) = x • k.act u := by
  let := Fintype.ofFinite b.I
  funext
  simp [act,finsum_eq_sum_of_fintype,mul_assoc,Finset.mul_sum]

@[simp] theorem smul_act (x : K) (k : Ker b c K) (u : b.I → K) :
    (x • k).act u = x • k.act u := by
  let := Fintype.ofFinite b.I
  funext
  simp [act,finsum_eq_sum_of_fintype,Finset.mul_sum,mul_left_comm x]

theorem act_sum (k : Ker b c K) (s : Finset L) (u : L → b.I → K) :
    k.act (∑ l ∈ s, u l) = ∑ l ∈ s, k.act (u l) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert l s hl ih => simp [hl,ih]

theorem act_finsum [Finite L] (k : Ker b c K) (u : L → b.I → K) :
    k.act (∑ᶠ l, u l) = ∑ᶠ l, k.act (u l) := by
  let := Fintype.ofFinite L
  simp [finsum_eq_sum_of_fintype,act_sum]

@[simp] theorem push_act (k : Ker b c K) (f : P → Q) (u : b.I → K) :
    (k.push f).act u = k.act u := rfl

theorem prod_act (k : Ker a b K) (l : Ker c d K) (u : a.I → K) (v : c.I → K) (j) :
    (k.prod l).act (fun i => u i.1 * v i.2) j = k.act u j.1 * l.act v j.2 := by
  let := Fintype.ofFinite a.I
  let := Fintype.ofFinite c.I
  change ∑ᶠ i : a.I × c.I, u i.1 * v i.2 * (k.val i.1 j.1 * l.val i.2 j.2) = _
  simp only [act,finsum_eq_sum_of_fintype]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem pi_act [Finite L] {b c : L → Box P} (k : ∀ l, Ker (b l) (c l) K)
    (u : ∀ l, (b l).I → K) (j) :
    (pi k).act (fun i => ∏ᶠ l, u l (i l)) j = ∏ᶠ l, (k l).act (u l) (j l) := by
  classical
  let := Fintype.ofFinite L
  let : ∀ l, Fintype (b l).I := fun _ => Fintype.ofFinite _
  change ∑ᶠ i : ∀ l, (b l).I, (∏ᶠ l, u l (i l)) * ∏ᶠ l, (k l).val (i l) (j l) = _
  simp only [act,finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun l i => u l i * (k l).val i (j l))).symm

theorem prod_act_val (t v : Ten P K) (k : Ker t.toBox b K) (l : Ker v.toBox d K) (j) :
    (k.prod l).act (t*v).val j = k.act t.val j.1 * l.act v.val j.2 :=
  k.prod_act l _ _ _

theorem pi_act_val [Finite L] {c : L → Box P} (t : L → Ten P K)
    (k : ∀ l, Ker (t l).toBox (c l) K) (j) :
    (pi k).act (Ten.pi t).val j = ∏ᶠ l, (k l).act (t l).val (j l) :=
  pi_act k (fun l => (t l).val) _

theorem pow_act_val (t : Ten P K) (k : Ker t.toBox c K) (n : ℕ) (j) :
    (k.pow n).act (t^n).val j = ∏ l, k.act t.val (j l) :=
  (pi_act_val (fun _ : Fin n => t) (fun _ => k) _).trans (finprod_eq_prod_of_fintype _)

section Map

variable [CommSemiring M]

def map (k : Ker b c K) (f : K →+* M) : Ker b c M where
  val i j := f (k.val i j)
  sep := fun s i j => by rw [← map_mul, ← map_mul]; exact congrArg f (k.sep s i j)

@[simp] theorem map_val (k : Ker b c K) (f : K →+* M) (i j) :
    (k.map f).val i j = f (k.val i j) := rfl

theorem map_act (k : Ker b c K) (f : K →+* M) (u : b.I → K) (j) :
    (k.map f).act (fun i => f (u i)) j = f (k.act u j) := by
  let := Fintype.ofFinite b.I
  simp [act,finsum_eq_sum_of_fintype]

end Map
end Ker

namespace Box.Emb

variable [CommSemiring K] {a b c : Box P} (e : Emb b c)

def ker (e : Emb b c) (K : Type) [CommSemiring K] : Ker b c K := Ker.delta K e e.morph

theorem ker_val [DecidableEq c.I] (i j) :
    (e.ker K).val i j = if e i = j then 1 else 0 := Ker.delta_val ..

@[simp] theorem ker_act (u : b.I → K) : (e.ker K).act u = e.extend u := by
  classical
  let := Fintype.ofFinite b.I
  funext j
  simp only [Ker.act,finsum_eq_sum_of_fintype,ker_val]
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simp [e.injective.eq_iff]
  · rw [extend_of_not_mem _ _ hj]
    exact Finset.sum_eq_zero fun i _ => by simp [show e i ≠ j from fun h => hj ⟨i,h⟩]

@[simp] theorem transpose_ker_act (v : c.I → K) (i) :
    (e.ker K).transpose.act v i = v (e i) := Ker.transpose_delta_act ..

theorem trans_ker_val (k : Ker a b K) (i j) :
    (k.trans (e.ker K)).val i j = e.extend (k.val i) j := congrFun (e.ker_act _) j

@[simp] theorem ker_trans_val (k : Ker c a K) (i j) :
    ((e.ker K).trans k).val i j = k.val (e i) j := by
  classical
  let := Fintype.ofFinite c.I
  simp [Ker.trans,Ker.act,ker_val,finsum_eq_sum_of_fintype]

theorem act_extend (k : Ker c a K) (u : b.I → K) :
    k.act (e.extend u) = ((e.ker K).trans k).act u := by simp

end Box.Emb

namespace Ten

variable [CommSemiring K]

instance : Preorder (Ten P K) where
  le_refl t := ⟨Ker.id _ _, Ker.act_id _⟩
  le_trans _ _ _ := by
    rintro ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨l.trans k, by rw [Ker.act_trans, hl, hk]⟩

theorem le_of_not_nz {t : Ten P K} (ht : ¬ t.NZ) (u : Ten P K) : t ≤ u :=
  ⟨0, (Ker.zero_act _).trans (not_not.mp ht).symm⟩

theorem zero_le (t : Ten P K) : 0 ≤ t := le_of_not_nz not_zero_nz t

theorem NZ.of_le {t u : Ten P K} (h : t ≤ u) (ht : t.NZ) : u.NZ := by
  obtain ⟨k,hk⟩ := h
  intro hu
  exact ht (by rw [← hk,hu,Ker.act_zero])

theorem mul_le {t u v w : Ten P K} (h : t ≤ u) (h' : v ≤ w) : t*v ≤ u*w := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨k.prod l, funext fun j => (Ker.prod_act_val ..).trans (by rw [hk,hl]; rfl)⟩

theorem pi_le [Finite L] {t u : L → Ten P K} (h : ∀ l, t l ≤ u l) : pi t ≤ pi u := by
  choose k hk using fun l => (le_def ..).mp (h l)
  exact ⟨Ker.pi k, funext fun j =>
    (Ker.pi_act_val ..).trans (finprod_congr fun l => congrFun (hk l) _)⟩

theorem pow_le {t u : Ten P K} (h : t ≤ u) (n : ℕ) : t^n ≤ u^n :=
  pi_le fun _ : Fin n => h

theorem push_le {t u : Ten P K} (h : t ≤ u) (f : P → Q) : t.push f ≤ u.push f := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k.push f,hk⟩

theorem mapCoeff_le [CommSemiring M] {t u : Ten P K} (h : t ≤ u) (f : K →+* M) :
    t.mapCoeff f ≤ u.mapCoeff f := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k.map f, funext fun j => (k.map_act ..).trans (congrArg f (congrFun hk j))⟩

theorem Iso.act {t u : Ten P K} (e : Iso t u) :
    (e.toEmb.ker K).transpose.act u.val = t.val := by
  funext i
  simp

theorem Iso.le {t u : Ten P K} (e : Iso t u) : t ≤ u := ⟨_,e.act⟩

theorem Iso.ge {t u : Ten P K} (e : Iso t u) : u ≤ t := e.symm.le

theorem smul_le (x : K) (t : Ten P K) : x • t ≤ t :=
  ⟨x • Ker.id _ _, by rw [Ker.smul_act,Ker.act_id]; rfl⟩

end Ten
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
