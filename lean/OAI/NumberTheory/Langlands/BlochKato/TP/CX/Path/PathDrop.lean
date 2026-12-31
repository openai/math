module

import Mathlib.Tactic.Abel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathTwins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Push

/-!
# Paths for principal parts

Drop is the residue (boundary) path. It has **negative** fee.
Push is the inclusion of one principal parts slot into another. We use
that it respects residues, operators and even operators defined only
on a doubled cut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
open Studio DC Classical

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {a b c r d e : D} {K L M K' L' M' : Set D}

def Plan.blank (X Y : Node R D) (r : D) : Plan X Y r where
  map _ := 0
  nat := by intros; simp

def dropPlan (s : F.Pierce K L a) (i : ℤ) :
    Plan (stage F L i) (stage F K (i+1)) (-a) where
  map {d e} _ := F.delta K L e d i (i+1)
  nat f g h k := LinearMap.ext <| (s.row (by rw [← f]; simp)).delta_up rfl
    (s.row (by rw [← g]; simp)) k h

def drop (F : Fabric R D) (K L : Set D) (a : D) (i : ℤ) :
    Path (stage F L i) (stage F K (i+1)) :=
  (if s : F.Pierce K L a then dropPlan s i else Plan.blank _ _ _).path

@[simp] theorem drop_fee (F : Fabric R D) (K L a i) :
    (drop F K L a i).fee = -a := rfl

theorem drop_exact (s : F.Pierce K L a) (h : e+a=d) (i) :
    Runs (drop F K L a i) d e (F.delta K L e d i (i+1)) := by
  rw [drop, dite_eq_left s]
  have f : d + -a = e := by rw [← h]; simp
  exact ⟨f.le, (dropPlan s i).map_exact f⟩

theorem cut_drop (s : F.Pierce K L a) (s' : F.Pierce K' L' a)
    (h : K ⊆ K') (k : L ⊆ L') (i) :
    cut F k i ≫ₛ drop F K' L' a i = drop F K L a i ≫ₛ cut F h (i+1) := by
  apply eq_of_tie (-a) (by simp) (by simp)
  intro d e f
  have g : e+a=d := by rw [← f]; simp
  exact ((cut_runs ..).seq (drop_exact s' g i)).tie ((drop_exact s g i).seq (cut_runs ..))
    (LinearMap.ext ((s.row g).delta_res rfl (s'.row g) h k))

theorem op_drop (s : F.Pierce K L a) (t : G.Pierce K L a)
    (o : F.Op G K r) (i) :
    op (o.cut s.sub) i ≫ₛ drop G K L a i =
    drop F K L a i ≫ₛ op o (i+1) := by
  apply eq_of_tie (r + -a) rfl (add_comm ..)
  intro d e f
  have g : e+a=d+r := by rw [← f]; abel
  have p : d-a+r ≤ e := by rw [← f]; apply le_of_eq; abel
  refine ((op_runs _ i le_rfl).seq (drop_exact t g i)).tie
    ((drop_exact s (sub_add_cancel ..) i).seq (op_runs _ _ p)) ?_
  exact (LinearMap.ext (o.map_delta (s.sub_row d) (t.row g) p le_rfl rfl)).symm

theorem sq_H {X Y Y' Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z}
    {f' : X ⟶d Y'} {g' : Y' ⟶d Z} {i : ℤ}
    (h : ∀ x, g.f (f.f x) = g'.f (f'.f x)) :
    (g.H i).comp (f.H i) = (g'.H i).comp (f'.H i) := by
  have e : g.comp f = g'.comp f' := Hom.ext (LinearMap.ext h)
  rw [← Hom.comp_H, ← Hom.comp_H, e]

def pushPlan (s : F.Div K L M a b) (i : ℤ) :
    Plan (stage F L i) (stage F M i) (b-a) where
  map f := (s.map f.le).H i
  nat f g h k := sq_H (s.up f.le g.le h k)

def push (F : Fabric R D) (K L M : Set D) (a b : D) (i : ℤ) :
    Path (stage F L i) (stage F M i) :=
  (if s : F.Div K L M a b then pushPlan s i else Plan.blank _ _ _).path

@[simp] theorem push_fee (F : Fabric R D) (K L M a b i) :
    (push F K L M a b i).fee = b-a := rfl

theorem push_exact (s : F.Div K L M a b) (f : d+(b-a)=e) (i) :
    Runs (push F K L M a b i) d e ((s.map f.le).H i) := by
  rw [push, dite_eq_left s]
  exact ⟨f.le, (pushPlan s i).map_exact f⟩

theorem push_drop (s : F.Div K L M a b) (i) :
    push F K L M a b i ≫ₛ drop F K M b i = drop F K L a i := by
  apply eq_of_tie (-a) (by rw [seq_fee, push_fee, drop_fee]; abel) rfl
  intro d e f
  have g : d=e+a := by rw [← f]; simp
  rw [g]
  have p : e+a+(b-a)=e+b := by abel
  exact ((push_exact s p i).seq (drop_exact s.pb rfl i)).tie (drop_exact s.pa rfl i)
    (LinearMap.ext (s.delta_push rfl))

theorem push_drop_cross (s : F.Div K L M a b) (s' : F.Div K' L' M' a b)
    (l : F.Pierce L L' c) (m : F.Pierce M M' c) (h : K ⊆ K') (i) :
    push F K' L' M' a b i ≫ₛ drop F M M' c i =
    drop F L L' c i ≫ₛ push F K L M a b (i+1) := by
  apply eq_of_tie (b-a + -c) rfl (add_comm ..)
  intro d e f
  have g : d+(b-a) = e+c := by rw [← f]; abel
  have p : d-c+(b-a) = e := by rw [← f]; abel
  refine ((push_exact s' g i).seq (drop_exact m rfl i)).tie
    ((drop_exact l (sub_add_cancel ..) i).seq (push_exact s p _)) ?_
  exact LinearMap.ext ((l.sub_row d).nat rfl (m.add e)
    (s.map p.le) (s.map g.le) (s'.map g.le)
    (fun x => (s.up p.le g.le _ _ x).symm)
    (fun x => (s.cut s' h l.sub m.sub g.le x).symm))

theorem push_op (s : F.Div K L M a b) (t : G.Div K L M a b)
    (o : F.Op G K r) (i) :
    push F K L M a b i ≫ₛ op (o.cut s.pb.sub) i =
    op (o.cut s.pa.sub) i ≫ₛ push G K L M a b i := by
  apply eq_of_tie (b-a+r) rfl (add_comm ..)
  intro d e f
  have g : d+r+(b-a)=e := by rw [← f]; abel
  have h : d+(b-a)+r ≤ e := by rw [add_assoc, f]
  exact ((push_exact s rfl i).seq (op_runs _ _ h)).tie
    ((op_runs _ _ le_rfl).seq (push_exact t g i))
    (sq_H (s.op_base t o le_rfl g.le le_rfl h)).symm

theorem push_op_thick (s : F.Div K L M a b)
    (o : F.Op F (insert (b+b) K) r) (i) :
    push F K L M a b i ≫ₛ op (o.restrict s.doubleM) i =
    op (o.restrict s.doubleL) i ≫ₛ push F K L M a b i := by
  apply eq_of_tie (b-a+r) rfl (add_comm ..)
  intro d e f
  have g : d+r+(b-a)=e := by rw [← f]; abel
  have h : d+(b-a)+r ≤ e := by rw [add_assoc, f]
  exact ((push_exact s rfl i).seq (op_runs _ _ h)).tie
    ((op_runs _ _ le_rfl).seq (push_exact s g i))
    (sq_H (s.op s o le_rfl g.le le_rfl h)).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
