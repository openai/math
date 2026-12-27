module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token.Node
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token.Jet

@[expose] public section
noncomputable section

/-!
# Tag invariant of token coefficients

Filtered grade for each listened jet, in tag and quiet moods.
At leaves the polynomial is at most linear. At root the truncated
jet gives the token; complementary jet tail gives quietness.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token

open Spectral
variable {R : Type} [CommRing R] [Spectra R]

def Start (D : ℕ) (b : R) (z : ℕ → R) (g : FilterInk R) (I : Band) : Mood → Prop
  | .tag => ∀ s, Paid s → g 1 (listen (window s I) ((D:R) * b + z s))
  | .quiet => ∀ s, Paid s → g 1 (listen (window s I) (z s))

variable {W : Type} [CommRing W]

def Color (t : Test W) (D : ℕ) (b : W) (z : ℕ → W) (s : ℕ) (c : ℕ → W) :=
  Active s → t b ^ 2 = t b →
    ∀ (g : FilterInk t.R) (I : Band) (p : Mood),
      Start D (t b) (fun a => t (z a)) g I p → ∀ j,
        g (p.grade s j) (listen (window s I) (t (jet D s j c)))

def leaf (b : W) (z : ℕ → W) (s : ℕ) (k : ℕ) :=
  if k = 0 then b else if k = 1 ∧ Active s then z s else 0

@[simp] lemma leaf_zero (b : W) (z s) : leaf b z s 0 = b := _root_.ite_eq_left rfl

variable {D s : ℕ} {b : W} {z : ℕ → W}

private lemma jet_leaf (hs : Active s) (j) :
    jet D s j (leaf b z s) =
      if j = 0 then ((D:ℤ)^(s-1)) • ((D:W)*b + z s)
      else if j = 1 then ((D:ℤ)^(s-1)) • z s else 0 := by
  have h : 1 ≤ s := le_trans (by decide) hs
  have e : jet D s j (leaf b z s) =
      weight D s j 0 • b + weight D s j 1 • z s := by
    have sub : ({0,1} : Finset ℕ) ⊆ Finset.Iic s := by
      intro n hn; simp at hn; rcases hn with rfl|rfl <;> simp [h]
    rw [jet,← Finset.sum_subset sub]
    · simp [leaf,hs]
    · intro n _ hn
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
      simp [leaf,hn.1,hn.2]
  rw [e]
  match j with
  | 0 =>
    have hD : (D:W)^s = (D:W)^(s-1)*D := by
      rw [← pow_succ,Nat.sub_add_cancel h]
    simp [weight,hD,mul_assoc]
  | 1 => simp [weight]
  | k+2 =>
    simp [weight,Nat.choose_eq_zero_of_lt (show 1 < k+2 by omega)]

lemma color_leaf (hs : s < 1000000) (t : Test W) :
    Color t D b z s (leaf b z s) := by
  intro a _ g I p hp j
  have paid : Paid s := ⟨a,hs⟩
  cases p with
  | tag =>
    simp only [Mood.grade]
    by_cases je : j = 0
    · subst j
      rw [jet_leaf a, _root_.ite_eq_left rfl, map_zsmul, map_add, map_mul, map_natCast,
        map_zsmul,tsub_zero]
      exact Ink.zsmul _ _ (g.lower (credit_paid paid) (hp s paid))
    · rw [tsub_eq_zero_of_le ((credit_paid paid).trans (by omega))]
      exact g.all _
  | quiet =>
    rw [jet_leaf a]
    split_ifs with e e'
    · subst j; exact g.all _
    · subst j
      rw [map_zsmul,map_zsmul]
      exact Ink.zsmul _ _ (hp s paid)
    · rw [map_zero,map_zero]
      exact Ink.zero _

lemma Color.valid {t : Test W} {m} (hm : 0 < m) {c} (hc : Color t D b z (root m) c)
    (hc0 : c 0 = b) (bit : t b ^ 2 = t b) :
    Valid m D (t b) (fun s => t (z s)) (t (trunc D (root m) m c)) := by
  have a := root_active hm
  constructor
  · intro g I hz
    rw [trunc,map_sum,map_sum]
    apply Ink.sum
    intro j hj
    rw [map_zsmul,map_zsmul]
    apply Ink.zsmul
    refine g.lower ?_ (hc a bit g I .tag hz j)
    have h := credit_root hm
    simp only [Mood.grade]
    rw [Finset.mem_range] at hj
    omega
  · intro g hz J
    obtain ⟨I,hi⟩ := exists_window a J
    apply Ink.on_sub _ hi
    have e : (D:t.R)^root m * t b = t (((D:ℤ)^root m) • c 0) := by
      simp [hc0]
    rw [e, ← map_sub,trunc_sub D (root_ge m),map_neg,map_neg,map_sum,map_sum]
    apply Ink.neg
    apply Ink.sum
    intro j hj
    rw [map_zsmul,map_zsmul]
    apply Ink.zsmul
    exact g.lower (hm.trans_le (Finset.mem_Icc.mp hj).1)
      (hc a bit g I .quiet (fun s h => hz s h _) j)

/-- In slot 2 use polynomial 3 - 2c; in the other slots no change. -/
def twist (i : Slot) (k : ℕ) (x : W) :=
  if i = 2 then (if k = 0 then (3:W) else 0) - (x+x) else x

lemma map_twist (t : Test W) (i k) (x) :
    t (twist i k x) = twist i k (t x) := by
  unfold twist
  split_ifs <;> simp [map_ofNat]

private lemma listen_three [Spectral R] (I : Band) :
    listen I (3:R) = 0 := by
  have u : listen I (1:R) = 0 :=
    listen_eq_zero compat_empty fun _ v r => (I.pos.trans_le r.1).ne' (live_one v)
  rw [show (3:R) = 1+1+1 by ring,map_add,map_add,u,add_zero,add_zero]

lemma Color.twist {t : Test W} {c} (hc : Color t D b z s c) (i) :
    Color t D b z s (fun k => twist i k (c k)) := by
  by_cases hi : i = 2
  · intro hs bit g I p hp j
    let f : W →+ t.R := (listen (window s I)).comp t.eval.toAddMonoidHom
    change g _ (f _)
    have e (k) : f (Token.twist i k (c k)) = (-(f+f)) (c k) := by
      let l := listen (R := t.R) (window s I)
      change l (t _) = -(l (t _) + l (t _))
      rw [map_twist,Token.twist,_root_.ite_eq_left hi]
      split <;> simp [l,listen_three]
    simp only [map_jet,e]
    rw [← map_jet]
    have a := hc hs bit g I p hp j
    exact Ink.neg _ (Ink.add _ a a)
  · simpa [Token.twist,hi]

private lemma kernel_three [Spectral R] (k : Knob) (I c) (x : R) :
    listen I (k.kernel I c 3 x) = 0 := by
  have u : listen I (k.kernel I c 1 x) = 0 := by
    apply listen_eq_zero compat_empty
    intro z v _
    obtain ⟨_,_,a,_,_,p⟩ := k.kernel_live free_empty v
    exact ((k.mid I).pos.trans_le p).ne' (live_one a)
  rw [show (3:R) = 1+1+1 by ring,
    (k.lace I c).add_left,(k.lace I c).add_left,map_add,map_add,u,add_zero,add_zero]

lemma residual_twist [Spectral R] (k : Knob) (I c) {x : R} (bit : x^2 = x) :
    listen I (k.residual I c (fun i => twist i 0 x)) = listen I x := by
  rw [pow_two] at bit
  let y := 3 - (x+x)
  have xy : x * y = x := by
    rw [show y = 3 - (x+x) by rfl, mul_sub,mul_add,bit]
    ring
  rw [k.residual_eval,prod_slot 0,sum_slot 0,← add_assoc]
  let K := k.kernel (R := R) I c
  change listen I (x*(x*y) - (K x (x*y) + K x (y*x) + K y (x*x))) = _
  have a (u v : R) : K u x + K v x = K (u+v) x := ((k.lace I c).add_left ..).symm
  rw [mul_comm y x,xy,bit,a,a,show x+x+y = 3 by dsimp [y]; abel,map_sub,kernel_three,sub_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Token
