module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Geometry
import Mathlib.Tactic.Linarith

/-!
Finite triangle fan pattern and its connectivity. Near and far edges issuing
from the same root, subwindows fit over the edge from near leaf to far leaf.
Propagation pairs each full half with a critical test on another outgoing edge;
critical tests themselves pinned from the successor edge's center dot.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Real
namespace Board
variable {J : Finset ℕ} {b : Board}

private structure Halves (w : Win) where
  l : Win
  r : Win
  overlap : Win
  split : w.Split l r overlap

private def Halves.Fit {w} (h : Halves w) (c d : ℝ) :=
  (∀ t, 0 < h.l t → t ≤ c+d) ∧ (∀ t, 0 < h.r t → c-d ≤ t)

private theorem halvesExist (w : Win) (c d : ℝ) : ∃ h : Halves w, 0<d → h.Fit c d := by
  by_cases hd : 0<d
  · obtain ⟨l,r,m,s,p⟩ := w.split_at c (by linarith : 0 < d/2)
    rw [show 2*(d/2)=d by ring] at p
    exact ⟨⟨l,r,m,s⟩, fun _ => p⟩
  obtain ⟨l,r,m,s,-⟩ := w.split_at c zero_lt_one
  exact ⟨⟨l,r,m,s⟩, fun h => (hd h).elim⟩

private def halves (b : Board) (e : Edge J) :=
  (halvesExist (b.win e) (b.center e) b.τ).choose

inductive Pane
  | mid
  | shift (dir : Bool)
  | half (dir : Bool)
deriving DecidableEq, Fintype

def Pane.Thin : Pane → Prop
  | .mid | .shift _ => True
  | _ => False


def paneOffset (dir : Bool) : ℝ := if dir then 4 else -4

lemma abs_paneOffset (d) : |paneOffset d|=4 := by cases d <;> norm_num [paneOffset]

@[no_expose] def pane (b : Board) (e : Edge J) : Pane → Win
  | .mid => b.dot e 0
  | .shift dir => b.dot e (paneOffset dir)
  | .half false => (b.halves e).l
  | .half true => (b.halves e).r

lemma pane_split (b : Board) (e : Edge J) : ∃ u,
    (b.win e).Split (b.pane e (.half false)) (b.pane e (.half true)) u :=
  ⟨_,(b.halves e).split⟩

lemma pane_mid (b : Board) (e : Edge J) : b.pane e .mid = b.dot e 0 := by rw [pane]

inductive Fits : Pane → Pane → Prop
  | pin (d) : Fits .mid (.shift d)
  | relay (d) : Fits (.half d) (.shift d)
  | relay' (d) : Fits (.shift d) (.half d)

namespace Ready
variable (r : b.Ready) (j : J.card=4)
include r

lemma mass {p : Pane} (e : Edge J) (hp : p.Thin) : (b.pane e p).mass = 1 := by
  cases p
  · exact (r.dot_spec e 0).1
  · rw [pane]
    exact (r.dot_spec e _).1
  contradiction

include j
lemma pane_le (e : Edge J) (p) : b.pane e p ≤ b.win e := by
  have h := (b.halves e).split
  cases p with
  | mid => exact r.dot_le e j (by norm_num)
  | shift d => exact r.dot_le e j (abs_paneOffset d).le
  | half d =>
    cases d
    exact h.l_le
    exact h.r_le

private lemma other_radius (e : Edge J) (d : Bool) {p : Pane} (hp : p=.mid ∨ p=.half d)
    {s : ℝ} (hs : 0 < b.pane e p s) :
    |s-(b.center e + paneOffset d*b.τ)| ≤ 5*b.τ := by
  rcases hp with rfl | rfl
  · have hd := abs_le.mp ((r.dot_spec e 0).2.2 s hs)
    have ho : |paneOffset d*b.τ|=4*b.τ := by
      rw [abs_mul,abs_of_pos r.pos,abs_paneOffset]
    have := abs_le.mp ho.le
    rw [abs_le]
    constructor <;> linarith [r.pos]
  · have hw := abs_le.mp (r.radius j e (hs.trans_le (r.pane_le j e _ s)))
    have h := (halvesExist (b.win e) (b.center e) b.τ).choose_spec r.pos
    rw [abs_le]
    cases d
    · have := h.1 s hs
      simp [paneOffset]; constructor <;> linarith [r.pos]
    · have := h.2 s hs
      simp [paneOffset]; constructor <;> linarith [r.pos]

lemma difference {e f : Edge J} {p q : Pane} (k : Fits p q)
    {s t : ℝ} (hs : 0 < b.pane e p s) (ht : 0 < b.pane f q t) :
    |t-s - (b.center f - b.center e)| ≤ 7*b.τ := by
  rw [abs_le]
  cases k with
  | pin d =>
    have h := abs_le.mp (r.other_radius j e d (.inl rfl) hs)
    have g := abs_le.mp ((r.dot_spec f (paneOffset d)).2.2 _ ht)
    constructor <;> linarith [r.pos]

  | relay d =>
    have h := abs_le.mp (r.other_radius j e d (.inr rfl) hs)
    have g := abs_le.mp ((r.dot_spec f (paneOffset d)).2.2 _ ht)
    constructor <;> linarith [r.pos]
  | relay' d =>
    have h := abs_le.mp (r.other_radius j f d (.inr rfl) ht)
    have g := abs_le.mp ((r.dot_spec e (paneOffset d)).2.2 _ hs)
    constructor <;> linarith [r.pos]

end Ready

structure Triangle (J : Finset ℕ) where
  i : Edge J
  k : Edge J
  p : Pane
  q : Pane
  root : i.x=k.x
  lt : i.step < k.step
  fit : Fits p q

instance : Finite (Triangle J) :=
  Finite.of_injective (fun t => (t.i,t.k,t.p,t.q)) (by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h
    simp_all)

namespace Triangle
variable (t : Triangle J)

lemma leaves_ne : t.i.y ≠ t.k.y := by
  intro h; exact (Nat.ne_of_lt t.lt) (congr_arg Edge.step (Edge.ext t.root h))

def j : Edge J := ⟨t.i.y,t.k.y,t.leaves_ne⟩

lemma step (h : J.card=4) : t.j.step + t.i.step = t.k.step := by
  have hi := t.i.dial_y h
  rw [t.root] at hi
  have := t.k.dial_y h
  have : dial t.k.y = (dial t.i.y+t.j.step)%4 := t.j.dial_y h
  have := t.i.step_mem h
  have := t.k.step_mem h
  have := t.j.step_mem h
  have := t.lt
  omega


lemma project (r : b.Ready) (h : J.card=4)
    {s u : ℝ} (hs : 0 < b.pane t.i t.p s) (hu : 0 < b.pane t.k t.q u) :
    exp (-(u-s))*b.pane t.i t.p s + b.pane t.k t.q u < b.win t.j (u-s) := by
  have delta : (t.j.step : ℝ)+t.i.step=t.k.step := by exact_mod_cast t.step h
  have cx : b.center t.k - b.center t.i = b.center t.j := by
    unfold center; rw [←delta]; ring
  have fit := r.difference h t.fit hs hu
  rw [cx] at fit
  have lag' : b.lag ≤ u-s := by
    unfold lag
    linarith [(abs_le.mp fit).1,r.center_lower h t.j,r.small]
  have cost : exp (-(u-s))*b.pane t.i t.p s < b.H := by
    rw [exp_neg,← div_eq_inv_mul]
    apply (div_lt_iff₀ (exp_pos _)).mpr
    calc
      _ ≤ 3*b.H := (r.pane_le h _ _ s).trans ((r.upper h _ s).trans (r.hi h _))
      _ = b.H*3 := mul_comm _ _
      _ < _ := mul_lt_mul_of_pos_left (lt_of_lt_of_le
        (lt_trans (by norm_num) r.exp_lag) (Real.exp_le_exp.mpr lag')) r.hPos
  rw [r.plateau h _ fit]
  calc
    _ < b.H + b.height t.k :=
      add_lt_add_of_lt_of_le cost ((r.pane_le h _ _ u).trans (r.upper h _ u))
    _ ≤ b.height t.j := by
      unfold height
      rw [←delta]
      have : (1:ℝ) ≤ t.i.step := by exact_mod_cast (t.i.step_mem h).1
      linarith [mul_le_mul_of_nonneg_right this r.hPos.le]


def tree (b : Board) : Fan where
  face := {t.i.x.val,t.i.y.val,t.k.y.val}
  root := t.i.x
  rooted := by simp
  win := fun m => if m=t.i.y then b.pane t.i t.p else b.pane t.k t.q

lemma leaves (b) : (t.tree b).leaves = {t.i.y.val,t.k.y.val} := by
  have e : t.i.x.val ≠ t.k.y.val := by rw [t.root]; exact t.k.val_ne
  simp [tree,Fan.leaves,t.i.val_ne,e]

lemma win_i (b) : (t.tree b).win t.i.y = b.pane t.i t.p := ite_eq_left rfl

lemma win_k (b) : (t.tree b).win t.k.y = b.pane t.k t.q :=
  ite_eq_right t.j.val_ne.symm

lemma le_i (b) : t.tree b ≤ t.i.fan (b.pane t.i t.p) := by
  apply Fan.mk_le (by simp)
  intro i hi
  simp [t.i.val_ne] at hi
  subst i
  exact le_of_eq (t.win_i b)

lemma le_k (b) : t.tree b ≤ t.k.fan (b.pane t.k t.q) := by
  refine ⟨by simp [tree,t.root],?_⟩
  intro x hx m hm
  simp only [Edge.fan_leaves,Finset.mem_singleton] at hm
  subst m
  have h := hx t.k.y (by simp [t.leaves])
  have e : (t.tree b).root = t.k.x := congrArg Subtype.val t.root
  rw [win_k,e] at h
  exact h

lemma le_j (r : b.Ready) (h : J.card=4) : t.tree b ≤ t.j.fan (b.win t.j) := by
  refine ⟨by simp [tree,j],?_⟩
  intro x hx m hm
  simp only [Edge.fan_leaves,Finset.mem_singleton] at hm
  subst m

  let s := x.lag t.i.y t.i.x
  let u := x.lag t.k.y t.i.x
  change x.a t.k.y + exp (-(x.lag t.k.y t.i.y))*x.a t.i.y <
    b.win t.j (x.lag t.k.y t.i.y)
  rw [show x.lag t.k.y t.i.y = u-s by unfold s u Box.lag; ring]
  have k (m) (hm : m ∈ (t.tree b).leaves) :=
    lt_of_lt_of_le (lt_add_of_pos_right _
      (mul_pos (exp_pos _) (x.pos _))) (hx m hm).le
  have i : x.a t.i.y < b.pane t.i t.p s := by
    rw [← win_i]; exact k t.i.y (by simp [t.leaves])
  have g : x.a t.k.y < b.pane t.k t.q u := by
    rw [← win_k]; exact k t.k.y (by simp [t.leaves])
  rw [add_comm]
  exact lt_trans (add_lt_add (mul_lt_mul_of_pos_left i (exp_pos _)) g)
    (t.project r h ((x.pos _).trans i) ((x.pos _).trans g))

lemma short (r : b.Ready) (h : J.card=4) {w} (hw : 16*b.τ < w) : (t.tree b).Short w := by
  intro m hm
  simp [t.leaves] at hm
  rcases hm with rfl|rfl
  · rw [win_i]
    exact .of_le (r.pane_le h _ _) (r.short h _ hw)
  · rw [win_k]
    exact .of_le (r.pane_le h _ _) (r.short h _ hw)

end Triangle


lemma chase (p : Edge J → Pane → Prop) (h : J.card=4)
    (center : ∀ e, e.step = 1 → p e .mid)
    (cross : ∀ t : Triangle J, (t.p.Thin → p t.i t.p → p t.k t.q) ∧
      (t.q.Thin → p t.k t.q → p t.i t.p))
    (e d) : p e (.half d) := by
  have shift (k : Edge J) (hk : 1 < k.step) : p k (.shift d) := by
    obtain ⟨i,hx,hi⟩ := Edge.exists_step h k.x 1 le_rfl (by decide)
    exact (cross ⟨i,k,.mid,.shift d,hx,hi ▸ hk,.pin d⟩).1 trivial (center i hi)
  by_cases he : e.step < 3
  · obtain ⟨k,hx,hk⟩ := Edge.exists_step h e.x 3 (by decide) le_rfl
    exact (cross ⟨e,k,.half d,.shift d,hx.symm,by omega,.relay d⟩).2 trivial
      (shift k (by omega))
  · obtain ⟨i,hx,hi⟩ := Edge.exists_step h e.x 2 (by decide) (by decide)
    exact (cross ⟨i,e,.shift d,.half d,hx,by omega,.relay' d⟩).1 trivial
      (shift i (by omega))

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
