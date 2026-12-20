module

public import OAI.NumberTheory.EllipticRank.Star.Twist.Cut
public import OAI.NumberTheory.EllipticRank.Star.Capacity.Sample
public import OAI.NumberTheory.RankCircuits.ModGeo.Detector
public import OAI.NumberTheory.RankCircuits.Modular.Normalization

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Clone

open OAI.NumberTheory.RankCircuits.Modular Mid
open Twist Capacity
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S : Type} {C : Cut S}

/-- Pair lies on one page (first or second; pages include the wall). -/
def Together (C : Cut S) (x y : S) :=
  (x ∉ C.right ∧ y ∉ C.right) ∨ (x ∉ C.left ∧ y ∉ C.left)

lemma together_root (C : Cut S) (x : S) : Together C x C.root := by
  by_cases h : x ∈ C.right
  · exact .inr ⟨fun g => Set.disjoint_left.mp C.disjoint g h, C.left_out⟩
  exact .inl ⟨h,C.right_out⟩

def bits (A : Token S) (q : MPrice S) : ℝ :=
  A.cost q / Real.log 2

lemma bits_val (A : Token S) (q : MPrice S) :
    q.price.val A.lay A.tensor = ↑(bits A q * Real.log 2) := by
  rw [bits, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']; exact A.val _

def Good (C : Cut S) (A : Token S) : Prop :=
  (∃ F : Fork C A.lay, F.Fixed A.tensor) ∧
    (∀ x, Whole (A.tensor x)) ∧ (∃ x, A.tensor x = 1)

lemma Good.mul {A B : Token S} (ha : Good C A) (hb : Good C B) : Good C (A.mul B) := by
  obtain ⟨⟨F,hF⟩,w,x,hx⟩ := ha
  obtain ⟨⟨G,hG⟩,v,y,hy⟩ := hb
  exact ⟨⟨_,hF.prod hG⟩, fun _ => (w _).mul (v _),
    (x,y), by change A.tensor x * B.tensor y = 1; rw [hx,hy,one_mul]⟩

lemma good_base : Good C (Token.base S) :=
  ⟨⟨_,Fork.fixedLeft (fun _ _ _ _ => trivial) _⟩, fun _ => Whole.one, (), rfl⟩

/-- Differences of good costs. -/
def mint (C : Cut S) : AddSubgroup (MPrice S → ℝ) where
  carrier := {g | ∃ A B, Good C A ∧ Good C B ∧ ∀ q, g q = bits A q - bits B q}
  zero_mem' := ⟨_,_,good_base,good_base, by simp⟩
  add_mem' := by
    rintro _ _ ⟨_,_,a,b,f⟩ ⟨_,_,a',b',g⟩
    refine ⟨_,_,a.mul a', b.mul b', fun q => ?_⟩
    simp only [Pi.add_apply, f, g, bits, Token.cost_mul]
    ring
  neg_mem' := by
    rintro _ ⟨_,_,a,b,f⟩
    exact ⟨_,_,b,a,by simp [f]⟩

def Page (C : Cut S) (e : S → S) :=
  (∀ x, e x ∉ C.right) ∨ (∀ x, e x ∉ C.left)

lemma Together.page {x y} (h : Together C x y) :
    ∃ e, Page C e ∧ e x = x ∧ e y = y ∧ ∀ z ∈ C.wall, e z = z := by
  rcases h with h | h
  · refine ⟨fun z => if z ∈ C.right then x else z, .inl (by intro z; dsimp only; split; exact h.1; assumption),
      ite_eq_right h.1, ite_eq_right h.2, fun _ hw => ite_eq_right (fun g => hw (.inr g))⟩
  · refine ⟨fun z => if z ∈ C.left then x else z, .inr (by intro z; dsimp only; split; exact h.1; assumption),
      ite_eq_right h.1, ite_eq_right h.2, fun _ hw => ite_eq_right (fun g => hw (.inl g))⟩

def thread (x y : S) (n : ℕ) : Token S :=
  ⟨_, Layout.wire x y (Bits n), wire _ _, fun h => by
    have := congrFun h (default,default)
    simp [wire] at this⟩

lemma bits_thread (x y : S) (n : ℕ) (q : MPrice S) :
    bits (thread x y n) q = n * q.d x y := by
  rw [bits, div_eq_iff (Real.log_pos one_lt_two).ne']
  exact (q.real_pair x y (Bits n)).trans (by rw [log_bits]; ring)

variable [Fintype S] [Nonempty S]

lemma Page.mem {e} (h : Page C e) (A : Token S) :
    (fun q => bits A (q.pull e)) ∈ mint C := by
  obtain ⟨t,w,⟨x,g⟩,a,b⟩ := normalize A.lay A.ne
  let T : Token S := ⟨_, A.lay.map e, t,
    fun ht => one_ne_zero (g.symm.trans (congrFun ht x))⟩
  refine ⟨T, _, ⟨?_, w, x,g⟩, good_base, fun q => ?_⟩
  · rcases h with h | h
    · exact ⟨_, Fork.fixedLeft (L := A.lay.map e) (fun s hs _ _ z hz => (h z (hz ▸ hs)).elim) _⟩
    · exact ⟨_, Fork.fixedRight (L := A.lay.map e) (fun s hs _ _ z hz => (h z (hz ▸ hs)).elim) _⟩
  · have v : A.cost (q.pull e) = T.cost q := by
      rw [← WithBot.coe_eq_coe, ← A.val, ← T.val]
      exact le_antisymm (q.preserves e a) (q.preserves e b)
    simp [bits, v, Token.cost_base]

lemma Together.money {x y} (h : Together C x y) (n : ℕ) :
    (fun q : MPrice S => n * q.d x y) ∈ mint C := by
  obtain ⟨e,g,hx,hy,_⟩ := h.page
  simpa [bits_thread,hx,hy] using g.mem (thread x y n)

lemma stack (A B : Token S) :
    ∃ D : Token S, ∀ q,
      max (bits A q) (bits B q) ≤ bits D q ∧
      bits D q ≤ max (bits A q) (bits B q) + q.W Finset.univ := by
  obtain ⟨D,h⟩ := A.exists_stack B
  refine ⟨D, fun q => ?_⟩
  unfold bits
  have l := Real.log_pos one_lt_two
  rw [max_div_div_right l.le]
  refine ⟨div_le_div_of_nonneg_right (h q).1 l.le, ?_⟩
  refine (div_le_div_of_nonneg_right (h q).2 l.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ l.ne']

variable {p : MPrice S} {v : S}

private lemma onePenalty {x y} (h : Together C x y) (hv : v ∈ C.wall)
    (hp : p.d v C.root = 1) :
    ∃ K : ℝ, ∀ n : ℕ, ∃ g ∈ mint C, g p ≤ K ∧ ∀ q,
      |(n:ℝ) * (q.d x y - p.d x y * q.d v C.root)| ≤ g q := by
  obtain ⟨e,he,ex,ey,ez⟩ := h.page
  refine ⟨(p.pull e).W Finset.univ + 2, fun n => ?_⟩
  let m := ⌊n * p.d x y⌋₊
  have mh : (m:ℝ) ≤ n * p.d x y :=
    Nat.floor_le (mul_nonneg (by positivity) (p.d_nonneg ..))
  have mh' : n * p.d x y < m + (1:ℝ) := Nat.lt_floor_add_one _
  obtain ⟨D,hd⟩ := stack (thread x y (2*n)) (thread v C.root (2*m))
  replace hd := fun q => hd (MPrice.pull q e)
  simp only [bits_thread,MPrice.pull_d,ex,ey,ez _ hv,ez _ C.on_wall,Nat.cast_mul,
    Nat.cast_ofNat] at hd
  have r := together_root C v
  refine ⟨_, (mint C).add_mem ((mint C).sub_mem ((mint C).sub_mem
    (he.mem D) (h.money n)) (r.money m)) (r.money 1), ?_, ?_⟩
  · have g := (hd p).2
    simp only [Pi.add_apply, Pi.sub_apply, hp, Nat.cast_one, mul_one] at g ⊢
    rw [max_eq_left (by linarith only [mh])] at g
    linarith only [mh',g]
  · intro q
    have r0 := q.d_nonneg v C.root
    obtain ⟨g,g'⟩ := max_le_iff.mp (hd q).1
    simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_one]
    rw [abs_le]
    constructor
    · linear_combination g' + q.d v C.root * mh'.le
    · linear_combination g + r0 + q.d v C.root * mh

/-- One penalty receipt enforces approximate proportionality on both pages. -/
lemma penalty (hv : v ∈ C.wall) (hp : p.d v C.root = 1) :
    ∃ K : ℝ, ∀ n : ℕ, ∃ g ∈ mint C, g p ≤ K ∧ ∀ q x y, Together C x y →
      |(n:ℝ) * (q.d x y - p.d x y * q.d v C.root)| ≤ g q := by
  let I := {i : S × S // Together C i.1 i.2}
  choose K g hg hp h using fun i : I => onePenalty i.2 hv hp
  refine ⟨∑ i, K i, fun n => ⟨∑ i, g i n, (mint C).sum_mem (fun i _ => hg i n), ?_, ?_⟩⟩
  · rw [Finset.sum_apply]; exact Finset.sum_le_sum (fun i _ => hp i n)
  · intro q x y t
    rw [Finset.sum_apply]
    exact (h ⟨(x,y),t⟩ n q).trans (Finset.single_le_sum
      (fun i _ => (abs_nonneg _).trans (h i n q)) (Finset.mem_univ _))

end Clone
end OAI.NumberTheory.EllipticRank.Star
