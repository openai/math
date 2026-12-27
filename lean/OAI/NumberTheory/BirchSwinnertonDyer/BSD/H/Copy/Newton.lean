module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Star
import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy

open Flat Bose
open scoped Classical

variable {P K Λ I : Type} [Field K] {p : TF P K}


/-!
Upper bound on the price of broadcasting from a hub (one-row system)
as tap intercept tends to zero. The Newton interpolation degeneration
here works directly on the countable geometric diagonal.
-/

def ends (s : Finset P) (D : ℕ) : List (Pair P) :=
  s.toList.map (fun y => (y,-(D : ℝ)⁻¹))

def rent (p : TF P K) (x : P) (s : Finset P) (D : ℕ) : EReal :=
  star p 1 (x,0) (ends s D)

/-- Integral inverse Vandermondes. -/
structure Nodes (p : TF P K) where
  z : ℕ → K
  hz (i) : p.logVal (z i) ≤ 0
  w {n : ℕ} : Fin n → Fin n → K
  hw {n} (i j : Fin n) : p.logVal (w i j) ≤ 0
  eval {n} (i j : Fin n) :
    ∑ k : Fin n, z i ^ (k : ℕ) * w k j = if i = j then 1 else 0
  extr {n} (i j : Fin n) :
    ∑ k : Fin n, w i k * z k ^ (j : ℕ) = if i = j then 1 else 0

lemma nodes (h : p.Large) : Nonempty (Nodes p) := by
  obtain ⟨z,hz,sep⟩ := h
  let S : Subring K := {
    carrier := {x | p.logVal x ≤ 0}
    add_mem' := fun h g => (p.logVal.map_add_le_max ..).trans (max_le h g)
    mul_mem' := fun h g => (p.logVal.map_mul ..).le.trans (add_nonpos h g)
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by
      intro x h
      change p.logVal (-x) ≤ 0
      rw [←neg_one_mul x, p.logVal.map_mul,log_neg_one,zero_add]; exact h }
  let v (i) : S := ⟨z i,hz i⟩
  let M n := Matrix.vandermonde (fun i : Fin n => v i)
  have unit (a : S) (ha : p.logVal a = 0) : IsUnit a := by
    have ne : (a : K) ≠ 0 := by intro e; simp [e] at ha
    have e := p.logVal.map_mul a ((a : K)⁻¹)
    simp [ha,ne] at e
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,e.ge⟩,Subtype.ext (mul_inv_cancel₀ ne)⟩
  have det n : IsUnit (M n).det := by
    unfold M; rw [Matrix.det_vandermonde]
    refine Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun i _ =>
      Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun j hj =>
        unit _ (sep _ _ (show i.val < j.val from (Finset.mem_Ioi.mp hj : i < j)).ne')
  refine ⟨⟨z,hz,fun {n} i j => (M n)⁻¹ i j, fun {n} i j => ((M n)⁻¹ i j).property,?_,?_⟩⟩
  · intro n i j
    have e := congrArg (fun m => S.subtype (m i j)) ((M n).mul_nonsing_inv (det n))
    simp only [Matrix.mul_apply,Matrix.one_apply,map_sum,map_mul,M,Matrix.vandermonde_apply,
      map_pow,apply_ite S.subtype,map_one,map_zero] at e
    exact e
  · intro n i j
    have e := congrArg (fun m => S.subtype (m i j)) ((M n).nonsing_inv_mul (det n))
    simp only [Matrix.mul_apply,Matrix.one_apply,map_sum,map_mul,M,Matrix.vandermonde_apply,
      map_pow,apply_ite S.subtype,map_one,map_zero] at e
    exact e

lemma star_ext (a : Pair P) {l m} (h : ∀ b, b ∈ l ↔ b ∈ m) :
    star p 1 a l = star p 1 a m := by
  apply val_congr
  simp [bundle,h]

namespace Newton

abbrev IX (s : Finset P) := (s → ℕ) × (Unit →₀ ℕ)

variable {s : Finset P}

def k (i : IX s) := i.2 ()
def d (i : IX s) := ∑ y, i.1 y

def L (x : P) (s : Finset P) (D : ℕ) : Layout P (IX s) where
  fmt := (Format.legs ((↑) : s → P)).prod (Format.degrees (fun _ => x))
  score i := -(D:ℝ)⁻¹ * k i
  sep := Format.Local.asep (p:=x) (by intro i j g; simp [k,g.2 () rfl])

lemma price_star (x) (D : ℕ) :
    rent p x s D = p.price (L x s D) (fun i => if d i = k i then 1 else 0) := by
  let b (y : s) := ((y : P),-(D:ℝ)⁻¹)
  rw [rent, star_ext _ (m:=Finset.univ.toList.map b),star_all]
  · refine p.price_congr rfl ?_ ?_
    · intro i
      simp [Finsupp.ext_iff,d,k,Unique.forall_iff]
    · intro i h
      simp only [ite_ne_right_iff] at h
      simp [L,k,←h.1,b,Finset.mul_sum]
  · rintro ⟨_,_⟩; simp [b,ends]

variable (n : Nodes p)

/-- A perturbed tensor degenerating to the one for rent. -/
def b (i : IX s) :=
  ∑ j : Fin (k i + 1), n.w (Fin.last (k i)) j * n.z j ^ d i

lemma face (x : P) (D : ℕ) : rent p x s D ≤ p.price (L x s D) (b n) := by
  let wt (i : IX s) : ℤ := k i - (d i : ℤ)
  have e (i : IX s) (h : d i ≤ k i) : b n i = if d i = k i then 1 else 0 := by
    simpa [b,Fin.ext_iff,eq_comm] using n.extr (Fin.last (k i)) ⟨d i, by omega⟩
  rw [price_star,show (fun i => if d i = k i then 1 else 0) =
      {i | wt i = 0}.indicator (b n) from ?_]
  · apply TF.price_face
    · simp only [wt,sub_eq_add_neg,d,Nat.cast_sum,←Finset.sum_neg_distrib]
      apply Format.ASep.add
      · apply Format.Local.asep (p:=x)
        intro i j g; simp [k,g.2 () rfl]
      · apply Format.ASep.sum; intro y _
        apply Format.Local.asep (p:=y.val)
        intro i j g
        have h : i.1 y = j.1 y := g.1 y rfl
        simp only [h]
    · intro i
      dsimp [wt]
      contrapose!
      intro h
      rw [e i (by omega),_root_.ite_eq_right (by omega)]
  · funext i
    simp [wt,Set.indicator,sub_eq_zero,eq_comm (a:=k i)]
    split
    · rename_i h; rw [e i h.le,_root_.ite_eq_left h]
    · rfl

def diag (j : ℕ) : IX s := (fun _ => j,Finsupp.single () j)
lemma kd (j : ℕ) : k (diag (s:=s) j) = j := Finsupp.single_eq_same

def wt (r j : ℕ) :=
  if h : j < r+1 then n.w (Fin.last r) ⟨j,h⟩ else 0

def ker (i j : IX s) :=
  wt n (k j) (k i) * ∏ y, n.z (i.1 y) ^ j.1 y

lemma cost (x : P) (D : ℕ) (i j : IX s) :
    p.logVal (ker n i j) ≤ ↑((L x s D).score i - (L x s D).score j) := by
  unfold ker wt; split
  · rename_i h
    have le : k i ≤ k j := by omega
    refine le_trans (b:=0) ?_ (WithBot.coe_le_coe.mpr (sub_nonneg.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast le) (neg_nonpos.mpr (by positivity)))))
    rw [p.logVal.map_mul]
    refine add_nonpos (n.hw ..) ?_
    refine Finset.prod_induction _ (fun z => p.logVal z ≤ 0)
      (by simpa only [p.logVal.map_mul] using fun _ _ => add_nonpos) (by simp) ?_
    intro y _
    rw [log_pow]
    exact nsmul_nonpos (n.hz ..) _
  · simp

lemma bound {x : P} (hx : x ∈ s) {D : ℕ} (hD : 0 < D) :
    p.price (L x s D) (b n) ≤
      ↑(-p.width s * Real.log (1 - Real.exp (-(D:ℝ)⁻¹/p.width s))) := by
  let a : IX s → K := (Set.range diag).indicator (fun _ => 1)
  let f (j : IX s) : Fin (k j+1) ↪ IX s :=
    ⟨fun r => diag r,fun r l e => Fin.ext (by simpa [kd] using congrArg k e)⟩
  have supp j : Function.support (fun i => a i * ker n i j) ⊆ Set.range (f j) := by
    simp only [a,ker,wt,Function.support_subset_iff,ne_eq,mul_eq_zero,not_or]
    rintro i ⟨h,g,_⟩
    obtain ⟨r,rfl⟩ := (Set.mem_of_indicator_ne_zero h)
    rw [kd] at g
    split at g
    · exact ⟨⟨r,by assumption⟩,rfl⟩
    · contradiction
  rw [←price_geo p s (L x s D) ⟨_,hx⟩ _ diag]
  · change _ ≤ p.price _ a
    refine p.price_kernel₀ (ker n) ?_ (cost n x D) (fun j => (Set.finite_range _).subset (supp j)) ?_
    · unfold ker
      apply Format.Sep.mul
      · apply Format.Local.sep (p:=x)
        intro i j g; simp [k,g.1.2 () rfl,g.2.2 () rfl]
      · apply Format.Sep.prod; intro y _
        apply Format.Local.sep (p:=y.val)
        intro i j g
        simp only [show i.1.1 y = j.1.1 y from g.1.1 y rfl,
          show i.2.1 y = j.2.1 y from g.2.1 y rfl]
    · intro j
      rw [finsum_eq_sum_of_support_subset _ (s:=Finset.univ.map (f j)) (by simpa using supp j),
        Finset.sum_map]
      unfold b
      apply Finset.sum_congr rfl
      intro r _
      change _ = a (diag r) * ker n (diag r) j
      rw [ker,kd,wt,_root_.dite_eq_left r.isLt, show a (diag r) = 1 by simp [a],one_mul]
      rw [d,←Finset.prod_pow_eq_pow_sum]
      rfl
  · exact fun y hy i j g => g.1 ⟨_,hy⟩ rfl
  · simp; positivity
  · simp [L,kd]
  · intro y hy i j
    constructor
    · rintro z rfl; exact (hy z.property).elim
    · rintro _ rfl; exact (hy hx).elim

end Newton

lemma upper (hl : p.Large) {s : Finset P} {x : P} (hx : x ∈ s)
    {D : ℕ} (hD : 0 < D) :
    rent p x s D ≤ ↑(p.width s * Real.log D + p.width s * Real.log (1+p.width s)) := by
  obtain ⟨n⟩ := nodes hl
  refine (Newton.face n x D).trans ((Newton.bound n hx hD).trans (EReal.coe_le_coe_iff.mpr ?_))
  have hw := p.width_nonneg s
  generalize p.width s = w at *
  rcases hw.eq_or_lt with e|hw
  · simp [←e]
  rw [neg_div, Real.exp_neg, neg_mul,←mul_neg,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  rw [←Real.log_mul (by positivity) (by positivity),←Real.log_inv]
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have b := Real.add_one_le_exp ((D:ℝ)⁻¹/w)
  have a := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr b
  have c : (1+D*w)⁻¹ ≤ 1 - (Real.exp ((D:ℝ)⁻¹/w))⁻¹ := by
    refine le_trans ?_ (sub_le_sub_left a 1)
    apply le_of_eq
    field_simp
    ring
  have g := (inv_le_inv₀ (lt_of_lt_of_le (by positivity) c) (by positivity)).mpr c
  rw [inv_inv] at g
  exact Real.log_le_log (inv_pos.mpr (lt_of_lt_of_le (by positivity) c)) (g.trans (by linarith))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy
