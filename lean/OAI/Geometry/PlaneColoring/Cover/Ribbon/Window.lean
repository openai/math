module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.WalkLogic
public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Labels

/-!
# Window semantics

Interpret the predicates for two windows around arbitrary indices of
a ribbon. Index bookkeeping with bit vectors is localized to the
`index` function.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid

structure Window (H : Cover) where
  w : H.Chain
  l : ℤ
  r : ℤ
  f : Labels

namespace Window

variable {H : Cover} (v : Window H) {i j k : I}

def index (i : I) : ℤ :=
  if i < 16 then v.l + (i.toNat - 8 : ℤ)
  else v.r + (i.toNat - 24 : ℤ)

theorem add (h : safe k i) (t : I)
    (hk : k < 16 := by decide) (ht : t ≤ k := by decide) :
    v.index (i+t) = v.index i + t.toNat := by
  unfold index
  unfold safe at h
  split_ifs <;> bv_omega

theorem succ (h : safe 1 i) : v.index (i+1) = v.index i + 1 := v.add h 1

theorem both (h : inner i) :
    v.index (i-1) = v.index i - 1 ∧ v.index (i+1) = v.index i + 1 := by
  have h₁ : v.index (i-1+1) = v.index (i-1)+1 := v.add h 1
  have h₂ : v.index (i-1+2) = v.index (i-1)+2 := v.add h 2
  rw [show i-1+1=i by bv_omega] at h₁
  rw [show i-1+2=i+1 by bv_omega] at h₂
  omega

theorem previous (hl : i < 16) (hr : 16 ≤ j) (h : j = i+15 ∨ j = i+14) :
    v.index j - v.index i = v.r - v.l - 1 ∨ v.index j - v.index i = v.r - v.l - 2 := by
  rw [index,index,ite_eq_left hl,ite_eq_right (by bv_omega : ¬ j < 16)]
  bv_omega

def knot (i : I) := v.w (v.index i)

def pair (i : I) (t : Tag) : Palette :=
  if t = 0 then (v.knot i).P else if t = 1 then (v.knot i).R else (v.knot i).J

theorem edge (h : safe 1 i) : (v.knot i).Adj (v.knot (i+1)) := by
  rw [knot,knot,v.succ h]
  exact v.w.adj _

theorem step (h : nbr i j) : (v.knot i).Adj (v.knot j) := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact v.edge h
  · exact (v.edge h).symm

theorem skip [H.Knots] (h : inner i) :
    Skip (v.knot (i-1)) (v.knot i) (v.knot (i+1)) := by
  unfold knot
  rw [(v.both h).1,(v.both h).2]
  exact skipAt v.w _

def stage : FiniteModel.Stage := ⟨0, 0, Unit, inferInstance, fun _ => inferInstance⟩

def sig : Sig stage where
  inPair _ i t c := v.f.color c ∈ v.pair i t
  meet _ i j t u := (v.pair i t ∩ v.pair j u).Nonempty
  dbl _ i := H.Double (v.knot i).x
  pos _ i := v.w.pos (v.index i)
  gray _ i := Gray v.w (v.index i)
  alt _ := Alternates v.w
  prev _ := Previous v.w (v.r - v.l)
  shaft _ i j := H.Shaft (v.knot i).x (v.knot j).x
  front _ i j := Front (v.knot i) (v.knot j).x
  lt' _ i j := dist (v.knot i).x (v.knot j).x < 1
  gt' _ i j := 1 < dist (v.knot i).x (v.knot j).x
  plus' _ i j := Plus H (v.knot i).x (v.knot j).x
  same' _ i j := (v.knot i).x = (v.knot j).x
  eqK' _ i j := v.knot i = v.knot j
  n' _ i j := H.NTie (v.knot i).x (v.knot j).x
  w' _ i j := H.WTie (v.knot i).x (v.knot j).x
  large' _ i j := 2 ≤ dist (v.knot i).x (v.knot j).x

variable (a : stage.Slot)

private theorem sorted {p : I → I → Prop} (h : p j i ↔ p i j) :
    p (lo i j) (hi i j) ↔ p i j := by
  unfold lo hi
  split
  · rfl
  · exact h

theorem eval_lt :
    v.sig.lt a i j ↔ dist (v.knot i).x (v.knot j).x < 1 := by
  unfold Sig.lt
  apply sorted
  dsimp only [sig]
  rw [dist_comm]

theorem eval_gt :
    v.sig.gt a i j ↔ 1 < dist (v.knot i).x (v.knot j).x := by
  unfold Sig.gt
  apply sorted
  dsimp only [sig]
  rw [dist_comm]

theorem eval_plus [H.Knots] :
    v.sig.plus a i j ↔ Plus H (v.knot i).x (v.knot j).x := by
  unfold Sig.plus
  apply sorted
  dsimp only [sig]
  exact ⟨Plus.symm, Plus.symm⟩

theorem eval_same :
    v.sig.same a i j ↔ (v.knot i).x = (v.knot j).x := by
  unfold Sig.same
  apply sorted
  dsimp only [sig]
  rw [eq_comm]

theorem eval_eqK :
    v.sig.eqK a i j ↔ v.knot i = v.knot j := by
  unfold Sig.eqK
  apply sorted
  dsimp only [sig]
  rw [eq_comm]

theorem eval_n :
    v.sig.n a i j ↔ H.NTie (v.knot i).x (v.knot j).x := by
  unfold Sig.n
  apply sorted
  dsimp only [sig]
  exact ⟨NTie.symm, NTie.symm⟩

theorem eval_w :
    v.sig.w a i j ↔ H.WTie (v.knot i).x (v.knot j).x := by
  unfold Sig.w
  apply sorted
  dsimp only [sig]
  exact ⟨WTie.symm, WTie.symm⟩

theorem eval_large :
    v.sig.large a i j ↔ 2 ≤ dist (v.knot i).x (v.knot j).x := by
  unfold Sig.large
  apply sorted
  dsimp only [sig]
  rw [dist_comm]

private theorem meet_sorted (t : Tag) :
    v.sig.meet a (lo i j) (hi i j) t t ↔ (v.pair i t ∩ v.pair j t).Nonempty :=
  sorted (p := fun i j => (v.pair i t ∩ v.pair j t).Nonempty) (by rw [Finset.inter_comm])

theorem eval_pp : v.sig.pp a i j ↔ ((v.knot i).P ∩ (v.knot j).P).Nonempty :=
  v.meet_sorted a 0
theorem eval_rr : v.sig.rr a i j ↔ ((v.knot i).R ∩ (v.knot j).R).Nonempty :=
  v.meet_sorted a 1
theorem eval_pr : v.sig.pr a i j ↔ ((v.knot i).P ∩ (v.knot j).R).Nonempty := .rfl
theorem eval_pj : v.sig.pj a i j ↔ ((v.knot i).P ∩ (v.knot j).J).Nonempty := .rfl
theorem eval_rj : v.sig.rj a i j ↔ ((v.knot i).R ∩ (v.knot j).J).Nonempty := .rfl

theorem eval_pm [H.Knots] : v.sig.pm a i j ↔ ((v.knot i).P ∩ (v.knot j).M).Nonempty := by
  rw [Sig.pm, eval_pp, eval_pr, Knot.M, ← (v.knot j).crown.narrow_union,
    Finset.inter_union_distrib_left, Finset.union_nonempty]

theorem eval_shaft :
    v.sig.shaft a i j ↔ H.Shaft (v.knot i).x (v.knot j).x := .rfl
theorem eval_dbl : v.sig.dbl a i ↔ H.Double (v.knot i).x := .rfl
theorem eval_pos : v.sig.pos a i ↔ v.w.pos (v.index i) := .rfl
theorem eval_gray : v.sig.gray a i ↔ Gray v.w (v.index i) := .rfl

theorem eval_good [H.Knots] : v.sig.good a i j ↔ GoodPair v.w (v.index i) (v.index j) := by
  rw [Sig.good, eval_plus]
  rfl

end Window

end OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid
