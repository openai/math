module
public import OAI.NumberTheory.EllipticRank.Engine.Rewrite
public import OAI.NumberTheory.EllipticRank.Engine.Splice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth Classical
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}

@[internal] def see (r : Sensor a) (d : ℝˢ) (x : Expr a) : Claim s := ★(⟨_,r,d,x⟩)

namespace Claim

variable (c : Claim s)

@[internal] def target : Target s := ★(c.target)
@[internal] def sensor : Sensor c.target := ★(c.sensor)
@[internal] def offset : ℝˢ := ★(c.offset)
@[internal] def expr : Expr c.target := ★(c.expr)

theorem eta : see c.sensor c.offset c.expr = c := by standardize; rfl

theorem form : ∃ a r d, ∃ x : Expr a, c = see r d x := ⟨_,_,_,_,c.eta.symm⟩

/-- Bundle a test on all components. -/
@[internal] def Has (P : (a : Target s) → Sensor a → ℝˢ → Expr a → Prop) (c : Claim s) :=
  P _ c.sensor c.offset c.expr

theorem injective {r t : Sensor a} {d e : ℝˢ} {x y}
    (h : see r d x = see t e y) : r = t ∧ d = e ∧ x = y := by
  standardize with h; simpa using h

@[simp] theorem target_see (r : Sensor a) (d) (x) : (see r d x).target = a := by standardize; rfl

@[simp] theorem has_see {P} {r : Sensor a} {d} {x} : Has P (see r d x) ↔ P a r d x := by
  generalize h : see r d x = c'
  obtain rfl : a = c'.target := by simp [← h]
  obtain ⟨rfl,rfl,rfl⟩ := injective (h.trans c'.eta.symm)
  rfl

end Claim

namespace Op

variable (u v : Op s)

@[internal] def run (c : Claim s) : Claim s := ★(Alphabet.Op.claim u c)

/-- Rewrite the expressions by the given `Op` (no shift in observation offsets). -/
@[internal] def load (g : Guard s) : Guard s := ★(Alphabet.Op.load u g)

@[simp] theorem run_see (r : Sensor a) (d) (x) :
    u.run (see r d x) = see r d (u ⋆ₑ x) := by standardize; rfl

end Op

scoped infixr:73 " ▷ " => Op.load

namespace Op

variable (u v : Op s)

theorem mem_load {c} {g} : c ∈ u ▷ g ↔ ∃ c' ∈ g, u.run c' = c := by
  standardize; exact Finset.mem_image

theorem run_mem {g} {c} (h : c ∈ g) : u.run c ∈ u ▷ g := u.mem_load.mpr ⟨_,h,rfl⟩

@[simp] theorem load_bot : u ▷ ⊥ = ⊥ := by standardize; exact Finset.image_empty ..

@[simp] theorem load_sup (g h) : u ▷ (g ⊔ h) = u ▷ g ⊔ u ▷ h := by
  standardize; exact Finset.image_union ..

@[simp] theorem load_only (c) : u ▷ {c} = {u.run c} := by standardize; exact Finset.image_singleton ..

@[simp] theorem mul_load (g) : (u * v) ▷ g = u ▷ v ▷ g := by
  standardize
  unfold Alphabet.Op.load; rw [Finset.image_image]; rfl

@[simp] theorem one_load (g : Guard s) : (1 : Op s) ▷ g = g := by
  standardize; exact Finset.image_id

end Op

namespace Op
variable {u v : Op s} {g h : Guard s}

theorem load_mono (l : g ≤ h) : u ▷ g ≤ u ▷ h := by
  apply sup_eq_right.mp
  rw [← load_sup, sup_eq_right.mpr l]

theorem load_congr (e : ∀ c ∈ g, u.run c = v.run c) : u ▷ g = v ▷ g := by
  standardize with e; exact Finset.image_congr e
end Op

@[internal] def Claim.shift (c : Claim s) (d : ℝˢ) : Claim s := ★(c.shift d)
@[internal] def Guard.shift (g : Guard s) (d : ℝˢ) : Guard s := ★(Alphabet.Guard.shift d g)

@[simp] theorem shift_see (r : Sensor a) (d x) (e : ℝˢ) :
    (see r d x).shift e = see r (d + e) x := by standardize; rfl

namespace Guard

variable (g h : Guard s) (d e : ℝˢ)

theorem mem_shift {c} : c ∈ g.shift d ↔ ∃ b ∈ g, Claim.shift b d = c := by
  standardize; exact Finset.mem_image

@[simp] theorem bot_shift : (⊥ : Guard s).shift d = ⊥ := by standardize; exact Finset.image_empty ..

@[simp] theorem sup_shift : (g ⊔ h).shift d = g.shift d ⊔ h.shift d := by
  standardize; exact Finset.image_union ..

@[simp] theorem only_shift (c : Claim s) : ({c} : Guard s).shift d = {c.shift d} := by
  standardize; exact Finset.image_singleton ..

@[simp] theorem shift_shift : (g.shift d).shift e = g.shift (d+e) := by
  standardize
  unfold Alphabet.Guard.shift
  rw [Finset.image_image]
  apply Finset.image_congr
  intro c _; simp [Alphabet.Claim.shift,add_assoc]

@[simp] theorem shift_zero : g.shift 0 = g := by
  standardize
  unfold Alphabet.Guard.shift Alphabet.Claim.shift
  simp

theorem load_shift (u : Op s) : u ▷ g.shift d = (u ▷ g).shift d := by
  standardize
  unfold Alphabet.Op.load Alphabet.Guard.shift
  rw [Finset.image_image,Finset.image_image]; rfl

/-- Plug into socket with time shift, also shifting all offsets. -/
@[internal] def move (g : Guard s) (f : Socket s) (d : ℝˢ) : Guard s :=
  (post f d ▷ g).shift d

theorem move_move (f i : Socket s) :
    (g.move f d).move i e = g.move (i.comp f) (e+d) := by
  simp only [move,load_shift,shift_shift, ← Op.mul_load, Op.post_mul_post, add_comm d]
