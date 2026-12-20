module
public import OAI.NumberTheory.EllipticRank.XTR.Stage.Core

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Stage
open Classical
variable {X Y : V.Flag} {s : Stage X Y}
variable {A B : V.Flag} {f g : Fn} {a b : V.Sub} {p q : Pred}

@[xderive_first] theorem Eval.y (s : Stage X Y) : s.Eval Y (fun _ y => y) :=
  ⟨s.y,fun _ => rfl⟩
@[xderive_first] theorem Eval.x (s : Stage X Y) : s.Eval X (fun x _ => x) :=
  ⟨s.x,fun _ => rfl⟩

@[xderive] theorem Eval.zero (s : Stage X Y) : s.Eval 0 (fun _ _ => 0) :=
  ⟨s.F.zero,fun _ => rfl⟩

@[xderive] theorem Eval.const (s : Stage X Y) (t m) : s.Eval (V.const t m) (fun _ _ => t) :=
  ⟨s.F.const t m,fun _ => rfl⟩

@[xderive] theorem Eval.add (h : s.Eval A f) (k : s.Eval B g) :
    s.Eval (A+B) (fun x y => f x y + g x y) := by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨u.add v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl

@[xderive] theorem Eval.sup (h : s.Eval A f) (k : s.Eval B g) :
    s.Eval (A ⊔ B) (fun x y => max (f x y) (g x y)) := by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨u.sup v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl

@[xderive] theorem Eval.inf (h : s.Eval A f) (k : s.Eval B g) :
    s.Eval (A ⊓ B) (fun x y => min (f x y) (g x y)) := by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨u.inf v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl

@[xderive] theorem Eval.scale (h : s.Eval A f) (t m) :
    s.Eval (A.scale t m) (fun x y => max t 0 * f x y) := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.scale t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl

@[xderive] theorem Eval.shift (h : s.Eval A f) (t m) :
    s.Eval (A.shift t m) (fun x y => f x y+t) := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.shift t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl

@[xderive] theorem Eval.clip (h : s.Eval A f) (t m) :
    s.Eval (A.clip t m) (fun x y => min (max (f x y) (-t)) t) := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.clip t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl

@[xderive] theorem Eval.clamp (h : s.Eval A f) (l hi m n) :
    s.Eval (A.clamp l hi m n) (fun x y => min (max (f x y) l) hi) := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.clamp l hi m n,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl

@[xderive] theorem Eval.rescore (h : s.Eval A f) (r m b l) :
    s.Eval (A.rescore r m b l) (fun x y => r (f x y)) := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.rescore r m b l,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl

@[xderive] theorem Eval.combine (h : s.Eval A f) (k : s.Eval B g) (r ok) :
    s.Eval (A.combine B r ok) (fun x y => r (f x y) (g x y)) := by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨u.combine v r ok,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl

@[xderive] theorem Eval.cut (h : s.Eval A f) (t) : s.Mark (A.cut t) (fun x y => t ≤ f x y) := by
  obtain ⟨u,e⟩ := h
  exact (u.marks t).congr (fun i => by rw [e]; rfl)

@[xderive] theorem Eval.pair (h : s.Eval A f) (k : s.Eval B g) :
    s.Val (A.pair B) (fun x y => f x y * g x y) := by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨fun i => u.res i * v.res i,by legal,u.pair v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e, ← d]
  exact ⟨(u.mod i).mul (v.mod i),(Scale.res_mul (u.mod i) (v.mod i)).symm⟩

@[xderive] theorem Eval.tr (h : s.Eval A f) : s.Val A.tr f := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.res,by legal,u.tr,fun i => ?_⟩
  rw [← e]
  exact ⟨u.mod i,rfl⟩

@[xderive] theorem Mark.inf (h : s.Mark a p) (k : s.Mark b q) :
    s.Mark (a ⊓ b) (fun x y => p x y ∧ q x y) :=
  Frame.Marks.inf h k

@[xderive] theorem Mark.sup (h : s.Mark a p) (k : s.Mark b q) :
    s.Mark (a ⊔ b) (fun x y => p x y ∨ q x y) :=
  Frame.Marks.sup h k

@[xderive] theorem Mark.top : s.Mark ⊤ (fun _ _ => True) := s.F.marks_top
@[xderive] theorem Mark.bot : s.Mark ⊥ (fun _ _ => False) := s.F.marks_bot

@[xderive] theorem Mark.dim (h : s.Mark a p) :
    s.Val a.dim (fun x y => if p x y then 1 else 0) := by
  have l := Frame.Marks.legal h
  refine ⟨fun i => if s.run p i then 1 else 0,by legal,?_,?_⟩
  · rw [Frame.Marks.dim h]
    congr 1; funext i; split <;> simp [*]
  · intro i
    dsimp only [run]
    split
    · exact ⟨G.mod_one,Scale.res_one.symm⟩
    · exact ⟨G.mod_zero,Scale.res_zero.symm⟩

theorem Val.congr {u : G.R} (h : s.Val u f) (g : Fn) (e : ∀ x y, f x y = g x y) :
    s.Val u g := funext (fun x => funext (e x)) ▸ h

@[xderive] theorem Mark.leak (h : s.Mark a p) (k : s.Mark b q) :
    s.Val (a.leak b) (fun x y => if p x y ∧ ¬q x y then 1 else 0) :=
  (h.dim.sub (h.inf k).dim).congr _ fun x y => by
    by_cases hp : p x y <;> by_cases hq : q x y <;> simp [hp,hq]

@[xderive] theorem dim : s.Val V.dim (fun _ _ => 1) := by
  rw [← Sub.dim_top]
  exact Mark.top.dim.congr _ (by simp)

def Two (s : Stage X Y) (a : Prop) (p : Pred) := a ↔ s.AE p
@[xderive] theorem Eval.within_iff (h : s.Eval A f) (u v) :
    s.Two (A.Within u v) (fun x y => u ≤ f x y ∧ f x y ≤ v) := by
  unfold Two
  obtain ⟨z,e⟩ := h
  simp only [z.within_iff,e]; rfl

@[xderive] theorem Eval.box_iff (h : s.Eval A f) (v) :
    s.Two (A.box v) (fun x y => |f x y| ≤ v) := by
  unfold Two
  obtain ⟨z,e⟩ := h
  simp only [z.box_iff,e]; rfl

@[xderive] theorem Eval.le_iff (h : s.Eval A f) (k : s.Eval B g) :
    s.Two (A ≤ B) (fun x y => f x y ≤ g x y) := by
  unfold Two
  obtain ⟨z,e⟩ := h
  obtain ⟨w,d⟩ := k
  simp only [z.le_iff w,e,d]; rfl

@[xderive] theorem Eval.eq_iff (h : s.Eval A f) (k : s.Eval B g) :
    s.Two (A=B) (fun x y => f x y = g x y) := by
  obtain ⟨z,e⟩ := h
  obtain ⟨w,d⟩ := k
  simp only [Two,z.eq_iff w,e,d]; rfl

@[xderive] theorem Mark.le_iff (h : s.Mark a p) (k : s.Mark b q) :
    s.Two (a ≤ b) (fun x y => p x y → q x y) :=
  Frame.Marks.le_iff h k

@[xderive] theorem Mark.eq_iff (h : s.Mark a p) (k : s.Mark b q) :
    s.Two (a=b) (fun x y => p x y ↔ q x y) := by
  simp only [Two, le_antisymm_iff, Frame.Marks.le_iff h k, Frame.Marks.le_iff k h, AE,
    run, iff_def, forall_and]

@[xderive] theorem Two.goal {u : Prop} (h : s.Two u p) : s.Goal u p := h.mpr
@[xderive] theorem Two.hyp {u : Prop} (h : s.Two u p) : s.Hyp u p := h.mp

end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
