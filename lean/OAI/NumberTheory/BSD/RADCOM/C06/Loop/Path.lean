module

public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Color
public import OAI.NumberTheory.BSD.RADCOM.QuaternionMk
import OAI.NumberTheory.BSD.RADCOM.C06.Loop.Core

@[expose] public noncomputable section

open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Loop

open Color

class Moves (α : Type*) where
  src : α → Color
  tgt : α → Color
  rv : α → α
  rv_rv (x) : rv (rv x) = x
  src_rv (x) : src (rv x) = tgt x
  tgt_rv (x) : tgt (rv x) = src x

attribute [simp] Moves.rv_rv Moves.src_rv Moves.tgt_rv

open Moves
variable {α : Type*} [Moves α]
variable {u v : List α} {a b c : Color}

/-- Reversed traversal. -/
def rev (w : List α) : List α := w.reverse.map rv

@[simp] theorem rev_rev (w : List α) : rev (rev w) = w := by simp [rev, ← List.map_reverse, Function.comp_def]
@[simp] theorem rev_nil : rev ([] : List α) = [] := rfl
@[simp] theorem rev_append (u v : List α) : rev (u ++ v) = rev v ++ rev u := by simp [rev]
@[simp] theorem rev_cons (x : α) (w : List α) : rev (x :: w) = rev w ++ [rv x] := by simp [rev]

/-- `Walk b w a` if w goes from a to b (last step first). -/
def Walk (b : Color) (w : List α) (a : Color) : Prop :=
  match w with
  | [] => b = a
  | x :: u => b = tgt x ∧ Walk (src x) u a

@[simp] theorem walk_nil : Walk b ([] : List α) a ↔ b = a := Iff.rfl
@[simp] theorem walk_cons {x : α} : Walk b (x :: u) a ↔ b = tgt x ∧ Walk (src x) u a := Iff.rfl

theorem Walk.nil (a : Color) : Walk a ([] : List α) a := rfl
theorem Walk.one (x : α) : Walk (tgt x) [x] (src x) := by simp

theorem walk_append : Walk c (u ++ v) a ↔ ∃ b, Walk c u b ∧ Walk b v a := by
  induction u generalizing c with
  | nil => simp
  | cons x u ih => simp only [List.cons_append, walk_cons, ih, and_assoc, ← exists_and_left]

theorem Walk.append (hu : Walk c u b) (hv : Walk b v a) : Walk c (u ++ v) a :=
  walk_append.mpr ⟨_, hu, hv⟩

theorem Walk.rev (hu : Walk b u a) : Walk a (rev u) b := by
  induction u generalizing b with
  | nil => exact (show b = a from hu).symm
  | cons x u ih =>
    obtain ⟨rfl,hv⟩ := walk_cons.mp hu
    rw [rev_cons]
    exact (ih hv).append (by simp)

structure IsTrace (t : List α → ℝ) : Prop where
  nil : t [] = 2
  cyc : ∀ {a b u v}, Walk b u a → Walk a v b → t (u ++ v) = t (v ++ u)
  skein : ∀ {a u v}, Walk a u a → Walk a v a →
    t (u ++ v) + t (u ++ rev v) = t u * t v

/-- Anchors including the M phase step. -/
structure Token (α : Type*) [Moves α] where
  i : α
  b : α
  x : α
  src_i : src i = M
  tgt_i : tgt i = M
  src_b : src b = M
  tgt_b : tgt b = M
  src_x : src x = E
  tgt_x : tgt x = M

attribute [simp] Token.src_i Token.tgt_i Token.src_b Token.tgt_b Token.src_x Token.tgt_x

namespace Token

def τ (S : Token α) (t : List α → ℝ) : ℝ := t [rv S.b, S.i, S.b, rv S.i]

structure Live (S : Token α) (t : List α → ℝ) : Prop extends IsTrace t where
  i_re : t [S.i] = 0
  i_back : t [rv S.i, S.i] = 2
  b_back : t [rv S.b, S.b] = 2
  x_back : t [rv S.x, S.x] = 2
  lt : S.τ t < 2

def d (S : Token α) (t : List α → ℝ) : ℝ := √(2 - S.τ t)

def hop (S : Token α) : Color → List α
  | E => [S.x]
  | M => []

def conj (S : Token α) : List α := [S.i, S.b, rv S.i]

def coords (S : Token α) (t : List α → ℝ) (w : List α) : ℍ :=
  qmk (t w / 2) (-t (w ++ [S.i]) / 2)
    (-(t (w ++ [S.b]) - t (w ++ S.conj)) / S.d t / 2)
    (-(t (w ++ [S.i, S.b]) - t (w ++ S.i :: S.conj)) / S.d t / 2)

def route (S : Token α) (b : Color) (w : List α) (a : Color) : List α :=
  S.hop b ++ w ++ rev (S.hop a)

def val (S : Token α) (t : List α → ℝ) (x : α) : ℍ :=
  S.coords t (S.route (tgt x) [x] (src x))

def eval (S : Token α) (t : List α → ℝ) (w : List α) : ℍ :=
  (w.map (S.val t)).prod

variable {t : List α → ℝ} {S : Token α}

@[simp] theorem eval_nil : S.eval t [] = 1 := rfl

@[simp] theorem eval_cons {x : α} : S.eval t (x :: u) = S.val t x * S.eval t u :=
  List.prod_cons

@[simp] theorem eval_append : S.eval t (u ++ v) = S.eval t u * S.eval t v := by simp [eval]

theorem Live.d_pos (h : S.Live t) : 0 < S.d t := Real.sqrt_pos.mpr (sub_pos.mpr h.lt)

theorem wi (S : Token α) : Walk M [S.i] M := by simp
theorem wb (S : Token α) : Walk M [S.b] M := by simp
theorem wx (S : Token α) : Walk M [S.x] E := by simp
theorem wh (S : Token α) (a : Color) : Walk M (S.hop a) a := by cases a <;> simp [hop]

theorem walk_route (S : Token α) (hu : Walk b u a) : Walk M (S.route b u a) M :=
  ((S.wh b).append hu).append (S.wh a).rev

end Token

end OAI.NumberTheory.BSD.RADCOM.Loop

end

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Loop.Token

open Color Moves
open scoped Quaternion RealInnerProductSpace

private structure Word (α : Type*) [Moves α] where
  w : List α
  path : Walk M w M

variable {α : Type*} [Moves α]

private theorem Word.ext {x y : Word α} (h : x.w = y.w) : x = y := by
  cases x; cases y; cases h; rfl

private instance : Monoid (Word α) where
  one := ⟨[], .nil M⟩
  mul x y := ⟨x.w ++ y.w, x.path.append y.path⟩
  one_mul _ := rfl
  mul_one x := Word.ext <| List.append_nil x.w
  mul_assoc x y z := Word.ext <| List.append_assoc x.w y.w z.w

private instance : StarMul (Word α) where
  star x := ⟨rev x.w, x.path.rev⟩
  star_involutive x := Word.ext <| rev_rev x.w
  star_mul x y := Word.ext <| rev_append x.w y.w

variable {t : List α → ℝ} {S : Token α}
variable {a b c : Color} {u v : List α}
variable (h : S.Live t)
include h

private theorem coords_laws :
    Core.Laws (fun x : Word α => S.coords t x.w) ⟨_, S.wi⟩ ⟨_, S.wb⟩ (S.d t) :=
  Core.result (t := fun x : Word α => t x.w) (i := ⟨_, S.wi⟩) (b := ⟨_, S.wb⟩) (d := S.d t) {
    one := h.nil
    cyc := fun x y => h.cyc x.path y.path
    skein := fun x y => h.skein x.path y.path
    i_re := h.i_re
    i_back := h.i_back
    b_back := h.b_back
    sq := Real.sq_sqrt (sub_nonneg.mpr h.lt.le)
    ne := h.d_pos.ne' }

private theorem unback {l : List α} (hl : Walk a l a) (hr : rev l = l)
    (ht : t l = 2) (hu : Walk b u a) (hv : Walk a v b) :
    t (u ++ l ++ v) = t (u ++ v) := by
  rw [h.cyc (hu.append hl) hv, ← List.append_assoc]
  have e := h.skein (hv.append hu) hl
  rw [hr, ht, h.cyc hv hu] at e
  linarith

private theorem coords_unback {l : List α} (hl : Walk a l a) (hr : rev l = l)
    (ht : t l = 2) (hu : Walk M u a) (hv : Walk a v M) :
    S.coords t (u ++ l ++ v) = S.coords t (u ++ v) := by
  have e (w) (p : Walk M w M) :
      t (u ++ l ++ v ++ w) = t (u ++ v ++ w) := by
    rw [List.append_assoc, List.append_assoc u v]
    exact unback h hl hr ht hu (hv.append p)
  unfold coords
  rw [unback h hl hr ht hu hv, e _ S.wi, e _ S.wb, e, e, e] <;> simp [conj]

private theorem hop_back (a : Color) : t (rev (S.hop a) ++ S.hop a) = 2 := by
  cases a
  · exact h.x_back
  · exact h.nil

private theorem coords_route_append (hu : Walk c u b) (hv : Walk b v a) :
    S.coords t (S.route c (u ++ v) a) =
    S.coords t (S.route c u b) * S.coords t (S.route b v a) := by
  have e : S.coords t (S.route c u b ++ S.route b v a) = _ :=
    (coords_laws h).mul ⟨_, S.walk_route hu⟩ ⟨_, S.walk_route hv⟩
  refine Eq.trans ?_ e
  have d := coords_unback h ((S.wh b).rev.append (S.wh b)) (by simp)
    (hop_back h b) ((S.wh c).append hu) (hv.append (S.wh a).rev)
  simpa only [route, List.append_assoc] using d.symm

private theorem coords_hop (a : Color) :
    S.coords t (S.hop a ++ rev (S.hop a)) = 1 := by
  have e : t (S.hop a ++ rev (S.hop a)) = 2 :=
    (h.cyc (S.wh a) (S.wh a).rev).trans (hop_back h a)
  have d := coords_unback h ((S.wh a).append (S.wh a).rev) (by simp) e (.nil M) (.nil M)
  simp only [List.nil_append, List.append_nil] at d
  exact d.trans (coords_laws h).one

namespace Live

public theorem eval_eq (hu : Walk b u a) : S.eval t u = S.coords t (S.route b u a) := by
  induction u generalizing b with
  | nil =>
    rw [walk_nil] at hu
    simp [hu, route, coords_hop h]
  | cons x u ih =>
    obtain ⟨rfl,hv⟩ := walk_cons.mp hu
    rw [eval_cons, ih hv]
    exact (coords_route_append h (Walk.one x) hv).symm

public theorem eval_re (hu : Walk a u a) : (S.eval t u).re = t u / 2 := by
  have e : t (S.route a u a) = t u := by
    unfold route
    rw [List.append_assoc, h.cyc (S.wh a) (hu.append (S.wh a).rev)]
    simpa only [List.append_nil, List.append_assoc] using
      (unback h ((S.wh a).rev.append (S.wh a)) (by simp) (hop_back h a) hu (.nil _))
  rw [h.eval_eq hu]
  simp [coords, e]

public theorem val_rv (x : α) : S.val t (rv x) = star (S.val t x) := by
  have e : S.coords t (rev (S.route (tgt x) [x] (src x))) = star (S.val t x) :=
    (coords_laws h).rev ⟨_, S.walk_route (.one x)⟩
  simpa [route, val] using e

public theorem eval_rev (w : List α) : S.eval t (rev w) = star (S.eval t w) := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih, h.val_rv]

public theorem val_i : S.val t S.i = qi := by
  unfold val
  rw [S.src_i, S.tgt_i]
  exact (coords_laws h).q_i

public theorem val_x : S.val t S.x = 1 := by
  unfold val
  rw [S.src_x, S.tgt_x]
  exact coords_hop h E

public theorem eval_hop (a : Color) : S.eval t (S.hop a) = 1 := by
  cases a <;> simp [hop, h.val_x]

public theorem diff : S.val t S.b - S.eval t S.conj = (S.d t) • qj := by
  unfold val
  rw [S.src_b, S.tgt_b, h.eval_eq (a := M) (b := M) (by simp [conj])]
  exact (coords_laws h).q_diff

public theorem b_normed : (S.val t S.b).imJ = S.d t / 2 ∧ (S.val t S.b).imK = 0 := by
  have e := h.diff
  simp [conj, h.val_rv, h.val_i] at e
  constructor
  · have u := congrArg (fun q : ℍ => q.imJ) e
    simp at u
    linarith
  · have u := congrArg (fun q : ℍ => q.imK) e
    simp at u
    linarith

public theorem b_pos : 0 < (S.val t S.b).imJ := by rw [h.b_normed.1]; exact half_pos h.d_pos

public theorem eval_inner (hu : Walk b u a) (hv : Walk b v a) :
    ⟪S.eval t u, S.eval t v⟫ = t (rev u ++ v) / 2 := by
  rw [← h.eval_re (hu.rev.append hv), eval_append, h.eval_rev, real_inner_quat_def']

public theorem val_norm_sq (x : α) :
    ‖S.val t x‖ ^ 2 = t [rv x,x] / 2 := by
  simpa [real_inner_self_eq_norm_sq] using
    (h.eval_inner (.one x) (.one x))

public theorem val_unit (x : α) (e : t [rv x,x] = 2) : ‖S.val t x‖ = 1 := by
  have d := h.val_norm_sq x
  rw [e] at d
  nlinarith [norm_nonneg (S.val t x)]

end Live
end OAI.NumberTheory.BSD.RADCOM.Loop.Token

end
