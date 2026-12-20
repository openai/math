module
public import OAI.NumberTheory.EllipticRank.XTR.Stage.Attr
public import OAI.NumberTheory.RankCircuits.Flags.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Common frame and scores for evaluating expressions in X,Y. -/
structure Stage (X Y : V.Flag) where
  F : V.Frame
  x : F.Code X
  y : F.Code Y

def stageOf (X Y : V.Flag) : Stage X Y :=
  Classical.choice (by obtain ⟨F,x,y,_⟩ := X.frame Y; exact ⟨⟨F,x,y⟩⟩)

namespace Stage

abbrev Fn := ℝˢ → ℝˢ → ℝˢ
abbrev Pred := ℝˢ → ℝˢ → Prop

variable {X Y : V.Flag} (s : Stage X Y)

def run {α : Sort*} (f : ℝˢ → ℝˢ → α) (i) := f (s.x.val i) (s.y.val i)

def Eval (A : V.Flag) (f : Fn) : Prop :=
  ∃ z : s.F.Code A, ∀ i, z.val i = s.run f i

def Mark (a : V.Sub) (p : Pred) : Prop :=
  s.F.Marks a (s.run p)

/-- Integral of a residue representative. -/
def Val (a : G.R) (f : Fn) : Prop :=
  ∃ r : s.F.index → G.R, Legal r ∧
    a = Scale.sum (fun i => r i * s.F.mass i) ∧
    ∀ i, G.Mod (s.run f i) ∧ r i = G.res (s.run f i)

def AE (p : Pred) : Prop := ∀ i, 0 < s.F.mass i → s.run p i

/-- If we can prove `p` pointwise (on positive mass), we get the goal `a`. -/
def Goal (a : Prop) (p : Pred) : Prop := s.AE p → a

/-- The given hypothesis implies the pointwise hypothesis (on positive mass). -/
def Hyp (a : Prop) (p : Pred) : Prop := a → s.AE p

theorem finish {a : Prop} {p} (g : s.Goal a p)
    (h : ∀ x y, G.Mod x → G.Mod y → p x y) : a :=
  g (fun _ _ => h _ _ (s.x.mod _) (s.y.mod _))

theorem usingHyp {a b : Prop} {p q} (g : s.Goal b q) (h : s.Hyp a p) (ha : a) :
    s.Goal b (fun x y => p x y → q x y) :=
  fun k => g (fun i hi => k i hi (h ha i hi))

variable {s} {a b : G.R} {f g : Fn}

@[xderive] theorem le (h : s.Val a f) (k : s.Val b g) :
    s.Goal (a ≤ b) (fun x y => f x y ≤ g x y) := by
  rintro p
  obtain ⟨r,lr,rfl,e⟩ := h
  obtain ⟨t,lt,rfl,d⟩ := k
  focus_sum
  intro i
  rcases (s.F.mass_nonneg i).eq_or_lt with z | pos
  · simp [← z]
  rw [(e i).2, (d i).2]
  exact mul_le_mul_of_nonneg_right ((Scale.res_le_iff (e i).1 (d i).1).mpr
    (.of_le (p i pos))) pos.le

@[xderive] theorem eq (h : s.Val a f) (k : s.Val b g) :
    s.Goal (a = b) (fun x y => f x y = g x y) :=
  fun p => le_antisymm (le h k (fun i hi => le_of_eq (p i hi)))
    (le k h (fun i hi => ge_of_eq (p i hi)))

@[xderive] theorem zero (s : Stage X Y) : s.Val 0 (fun _ _ => 0) :=
  ⟨fun _ => 0, by legal, by focus_sum; simp, fun _ => ⟨G.mod_zero,Scale.res_zero.symm⟩⟩

@[xderive] theorem Val.add (h : s.Val a f) (k : s.Val b g) :
    s.Val (a+b) (fun x y => f x y + g x y) := by
  obtain ⟨r,lr,rfl,e⟩ := h
  obtain ⟨t,lt,rfl,d⟩ := k
  refine ⟨fun i => r i + t i, by legal, by focus_sum; intro; ring, ?_⟩
  intro i
  exact ⟨(e i).1.add (d i).1,
    ((congrArg₂ _ (e i).2 (d i).2).trans (Scale.res_add (e i).1 (d i).1).symm)⟩

def Scalar (a : G.R) (x : ℝˢ) := G.Mod x ∧ a = G.res x

@[xderive] theorem scalar_rep (x h) : Scalar (G.res' x h) x := ⟨h,rfl⟩
@[xderive] theorem scalar_default (a : G.R) : Scalar a a.val := ⟨a.mod,(Scale.res_val _).symm⟩

@[xderive] theorem Val.neg (h : s.Val a f) : s.Val (-a) (fun x y => -f x y) := by
  obtain ⟨r,lr,rfl,e⟩ := h
  refine ⟨fun i => -r i, by legal, by focus_sum; intro; ring, ?_⟩
  intro i
  exact ⟨(e i).1.neg,(congrArg _ (e i).2).trans (Scale.res_neg ..).symm⟩

@[xderive] theorem Val.sub (h : s.Val a f) (k : s.Val b g) :
    s.Val (a-b) (fun x y => f x y - g x y) := by simp only [sub_eq_add_neg]; exact h.add k.neg

@[xderive] theorem Val.mul_r {c} (h : s.Val a f) (k : Scalar b c) :
    s.Val (a*b) (fun x y => f x y * c) := by
  obtain ⟨r,lr,rfl,e⟩ := h
  refine ⟨fun i => r i * b, by legal, by focus_sum; intro; ring, ?_⟩
  intro i
  exact ⟨(e i).1.mul k.1,(congrArg₂ _ (e i).2 k.2).trans (Scale.res_mul (e i).1 k.1).symm⟩

@[xderive] theorem Val.mul_l {c} (h : s.Val a f) (k : Scalar b c) :
    s.Val (b*a) (fun x y => c * f x y) := by simp only [mul_comm b a,mul_comm c]; exact h.mul_r k

@[xderive] theorem Val.div (h : s.Val a f) :
    s.Val (a/b) (fun x y => f x y / b.val) := by
  simp only [div_eq_mul_inv]
  exact h.mul_r (scalar_default _)

@[xderive] theorem goal_abs (h : s.Val a f) (k : s.Val b g) :
    s.Goal (|a| ≤ b) (fun x y => |f x y| ≤ g x y) :=
  fun p => abs_le.mpr ⟨le k.neg h (fun i hi => (abs_le.mp (p i hi)).1),
    le h k (fun i hi => (abs_le.mp (p i hi)).2)⟩

end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
