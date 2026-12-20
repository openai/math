module
public import OAI.NumberTheory.EllipticRank.Engine.Regions

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}

@[internal] def Expr.row (x : Expr a) (k : Tag s) (t : ℝˢ) (i : Store s) : Coef k a :=
  ★(x ⟨k,t,i⟩)

@[internal] def Op.act (u : Op s) (x : Expr a) : Expr a := ★(u _ x)
scoped infixr:73 " ⋆ₑ " => Op.act

@[internal] def WireMap.mapCoef {k : Tag s} (w : WireMap a b) (v : Coef k a) : Coef k b :=
  ★(w _ v)

@[internal] def WireMap.map (w : WireMap a b) (x : Expr a) : Expr b :=
  ★(Alphabet.Expr.map w x)

/-- Rename by socket, with time shift. -/
@[internal] def post (f : Socket s) (d : ℝˢ) : Op s := ★(Alphabet.post f d)

/-- Extract the part in the given socket, undoing the socket embedding. -/
@[internal] def peek (f : Socket s) : Op s := ★(Alphabet.peek f)

/-- Retain only variables in this region. -/
@[internal] def cut (U : Region s) : Op s := ★(Alphabet.cut U)

instance : One (Op s) := ⟨★(fun _ => AddMonoidHom.id _)⟩
instance : Mul (Op s) := ⟨fun u v => ★(fun a => (u a).comp (v a))⟩

namespace Expr

variable (x y : Expr a) (k : Tag s) (t : ℝˢ) (i : Store s)
variable (w : WireMap a b) (f : Socket s) (d : ℝˢ)

@[ext] theorem ext (h : ∀ k t i, x.row k t i = y.row k t i) : x = y := by
  standardize with h; ext; apply h

@[simp] theorem row_zero : (0 : Expr a).row k t i = 0 := by standardize; rfl
@[simp] theorem row_add : (x + y).row k t i = x.row k t i + y.row k t i := by standardize; rfl
@[simp] theorem row_neg : (-x).row k t i = -(x.row k t i) := by standardize; rfl
@[simp] theorem row_sub : (x - y).row k t i = x.row k t i - y.row k t i := by standardize; rfl

@[simp] theorem row_map : (w.map x).row k t i = w.mapCoef (x.row k t i) := by standardize; rfl

theorem row_post_at : (post f d ⋆ₑ x).row k (t+d) (f i) = x.row k t i := by
  standardize; exact Alphabet.Expr.post_apply f d x ⟨k,t,i⟩

@[simp] theorem row_post : (post f d ⋆ₑ x).row k t (f i) = x.row k (t-d) i := by
  simpa using x.row_post_at k (t-d) i f d

theorem row_post_off (h : i ∉ f.range) : (post f d ⋆ₑ x).row k t i = 0 := by
  standardize with h; exact Alphabet.Expr.post_off f d x ⟨k,t,i⟩ h

@[simp] theorem row_peek : (peek f ⋆ₑ x).row k t i = x.row k t (f i) := by
  standardize; change x ⟨_, t + 0, _⟩ = _; rw [add_zero]

open Classical in
theorem row_cut (U : Region s) :
    (cut U ⋆ₑ x).row k t i = if i ∈ U then x.row k t i else 0 := by
  standardize; rfl

end Expr
namespace WireMap

variable (w : WireMap a b) {k : Tag s} (x y : Expr a) (i j : Coef k a)

@[simp] theorem mapCoef_zero : w.mapCoef (0 : Coef k a) = 0 := by standardize; simp
@[simp] theorem mapCoef_add : w.mapCoef (i + j) = w.mapCoef i + w.mapCoef j := by standardize; simp
@[simp] theorem mapCoef_neg : w.mapCoef (-i) = -(w.mapCoef i) := by standardize; simp
@[simp] theorem mapCoef_sub : w.mapCoef (i - j) = w.mapCoef i - w.mapCoef j := by standardize; simp

@[simp] theorem map_zero : w.map (0 : Expr a) = 0 := by standardize; simp
@[simp] theorem map_add : w.map (x + y) = w.map x + w.map y := by standardize; simp
@[simp] theorem map_neg : w.map (-x) = -(w.map x) := by standardize; simp
@[simp] theorem map_sub : w.map (x - y) = w.map x - w.map y := by standardize; simp

end WireMap
namespace Op

variable (u v : Op s) (x y : Expr a)

@[simp] theorem act_zero : u ⋆ₑ (0 : Expr a) = 0 := by standardize; simp
@[simp] theorem act_add : u ⋆ₑ (x + y) = u ⋆ₑ x + u ⋆ₑ y := by standardize; simp
@[simp] theorem act_neg : u ⋆ₑ (-x) = -(u ⋆ₑ x) := by standardize; simp
@[simp] theorem act_sub : u ⋆ₑ (x - y) = u ⋆ₑ x - u ⋆ₑ y := by standardize; simp

@[simp] theorem zero_act : (0 : Op s) ⋆ₑ x = 0 := by standardize; rfl
@[simp] theorem add_act : (u + v) ⋆ₑ x = u ⋆ₑ x + v ⋆ₑ x := by standardize; rfl
@[simp] theorem neg_act : (-u) ⋆ₑ x = -(u ⋆ₑ x) := by standardize; rfl
@[simp] theorem sub_act : (u - v) ⋆ₑ x = u ⋆ₑ x - v ⋆ₑ x := by standardize; rfl

@[simp] theorem one_act : (1 : Op s) ⋆ₑ x = x := by standardize; rfl
@[simp] theorem mul_act : (u * v) ⋆ₑ x = u ⋆ₑ v ⋆ₑ x := by standardize; rfl

theorem ext (h : ∀ a (x : Expr a), u ⋆ₑ x = v ⋆ₑ x) : u = v := by
  standardize with h; exact funext fun a => AddMonoidHom.ext (h a)

@[simp] theorem post_id : post (Socket.id s) 0 = 1 := by
  refine ext _ _ fun _ z => ?_
  ext k t i
  simpa only [Socket.id_apply,sub_zero,one_act] using z.row_post k t i (Socket.id s) 0

@[simp] theorem peek_post (f : Socket s) : peek f * post f 0 = 1 := by
  refine ext _ _ fun _ z => ?_
  ext
  simp

theorem post_mul_post (f g : Socket s) (d e : ℝˢ) :
    post f d * post g e = post (f.comp g) (d+e) := by
  refine ext _ _ fun _ z => ?_
  rw [mul_act]
  ext k t i
  by_cases h : i ∈ (f.comp g).range
  · obtain ⟨j,rfl⟩ := (f.comp g).mem_range.mp h
    rw [Expr.row_post z _ _ _ (f.comp g)]
    simp [sub_add_eq_sub_sub]
  rw [Expr.row_post_off _ _ _ _ _ _ h]
  by_cases hi : i ∈ f.range
  · obtain ⟨j,rfl⟩ := f.mem_range.mp hi
    rw [Expr.row_post]
    refine Expr.row_post_off _ _ _ _ _ _ (fun hj => h ?_)
    obtain ⟨k,rfl⟩ := g.mem_range.mp hj
    exact (f.comp g).mem_range.mpr ⟨k,Socket.comp_apply ..⟩
  exact Expr.row_post_off _ _ _ _ _ _ hi

theorem post_map (w : WireMap a b) (f : Socket s) (d : ℝˢ) :
    post f d ⋆ₑ w.map x = w.map (post f d ⋆ₑ x) := by
  ext k t i
  by_cases h : i ∈ f.range
  · obtain ⟨_,rfl⟩ := f.mem_range.mp h; simp
  rw [Expr.row_map,Expr.row_post_off _ _ _ _ _ _ h, Expr.row_post_off _ _ _ _ _ _ h,
    WireMap.mapCoef_zero]
