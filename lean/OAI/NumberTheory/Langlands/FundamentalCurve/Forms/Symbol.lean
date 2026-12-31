module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Budget

/-!
# Symbols
Paper 2, fc:fm:statement.

A symbol is given by its sequence in `Phi R`. This sequence lies in the image
from `Phi d.Pb` (recovering the sequence there uniquely, in the intended instance
by separatedness of E).
Use an epsilon criterion for the difference bill. This is equivalent to giving
bounded tolerances tending to zero: when constructing tolerances, the initial bound
at tolerance 1 is available anyways by subtracting the entry bills.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Filter

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}

/-- Billing certificates of a symbolic sequence. -/
structure IsSymbol (d : Deco R) (x : ℕ → Phi R) : Prop where
  pb (n : ℕ) : x n ∈ LinearMap.range (Phi.map d.inc)
  entry : ∃ b : Budget R, b.Valid d ∧ ∀ n, b.Pays (𝟙 R) d (x n) 1
  difference : ∃ b : Budget R, b.Valid d ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ nm : ℕ × ℕ in atTop, b.Pays (𝟙 R) d (x nm.1 - x nm.2) ε

namespace IsSymbol

variable {d : Deco R} {x y : ℕ → Phi R}

theorem constant {p : Phi R} (hp : p ∈ LinearMap.range (Phi.map d.inc))
    {b : Budget R} (hb : b.Valid d) (h : b.Pays (𝟙 R) d p 1) :
    IsSymbol d (fun _ => p) where
  pb _ := hp
  entry := ⟨_, hb, fun _ => h⟩
  difference := ⟨_, hb, fun _ hε => Eventually.of_forall fun _ => by
    rw [sub_self]; exact .zero hε.le⟩

theorem zero (d : Deco R) : IsSymbol d 0 :=
  constant (Submodule.zero_mem _) (Budget.valid_bot d) (.zero zero_le_one)

theorem add (hx : IsSymbol d x) (hy : IsSymbol d y) : IsSymbol d (x + y) where
  pb n := Submodule.add_mem _ (hx.pb n) (hy.pb n)
  entry := by
    obtain ⟨_, ha, hx⟩ := hx.entry
    obtain ⟨_, hb, hy⟩ := hy.entry
    exact ⟨_, ha.merge hb, fun n => (hx n).add (hy n)⟩
  difference := by
    obtain ⟨_, ha, hx⟩ := hx.difference
    obtain ⟨_, hb, hy⟩ := hy.difference
    refine ⟨_, ha.merge hb, fun ε hε => ?_⟩
    filter_upwards [hx ε hε, hy ε hε] with nm hx hy
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact hx.add hy

theorem smul (hx : IsSymbol d x) (q : ℚ) : IsSymbol d (q • x) where
  pb n := Submodule.smul_mem _ q (hx.pb n)
  entry := by
    obtain ⟨_, hb, hx⟩ := hx.entry
    refine ⟨_, hb.scale ‖algebraMap ℚ (LCQ R) q‖, fun n => ?_⟩
    rw [Pi.smul_apply, ← algebraMap_smul (LCQ R)]
    exact (hx n).scale _ le_rfl
  difference := by
    obtain ⟨_, hb, hx⟩ := hx.difference
    refine ⟨_, hb.scale ‖algebraMap ℚ (LCQ R) q‖, fun ε hε => ?_⟩
    filter_upwards [hx ε hε] with nm h
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, ← algebraMap_smul (LCQ R)]
    exact h.scale _ le_rfl

theorem turn (hx : IsSymbol d x) : IsSymbol d (fun n => Phi.i (x n)) where
  pb n := by
    obtain ⟨p, hp⟩ := hx.pb n
    exact ⟨Phi.i p, by rw [Phi.map_i, hp]⟩
  entry := by
    obtain ⟨_, hb, hx⟩ := hx.entry
    exact ⟨_, hb.turn, fun n => (hx n).turn⟩
  difference := by
    obtain ⟨_, hb, hx⟩ := hx.difference
    refine ⟨_, hb.turn, fun ε hε => ?_⟩
    filter_upwards [hx ε hε] with nm h
    rw [← map_sub]
    exact h.turn

theorem map (hx : IsSymbol d x) {d' : Deco S} {f : R ⟶ S} (hf : d.Hom d' f) :
    IsSymbol d' (fun n => Phi.map f (x n)) where
  pb n := by
    obtain ⟨p, hp⟩ := hx.pb n
    refine ⟨Phi.map hf.pbMap p, ?_⟩
    rw [← Phi.map_comp, hf.pbMap_inc, Phi.map_comp, hp]
  entry := by
    obtain ⟨_, hb, hx⟩ := hx.entry
    exact ⟨_, hb.map hf, fun n => (hx n).map rfl hf⟩
  difference := by
    obtain ⟨_, hb, hx⟩ := hx.difference
    refine ⟨_, hb.map hf, fun ε hε => ?_⟩
    filter_upwards [hx ε hε] with nm h
    rw [← map_sub]
    exact h.map rfl hf

end IsSymbol

/-- Symbol submodule. -/
def symbols (d : Deco R) : Submodule ℚ (ℕ → Phi R) where
  carrier := {x | IsSymbol d x}
  zero_mem' := .zero d
  add_mem' := IsSymbol.add
  smul_mem' q _ hx := IsSymbol.smul hx q

/-- Module of symbols. -/
def Symbol (d : Deco R) : Type := symbols d
deriving AddCommGroup, Module ℚ

namespace Symbol

variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

instance : CoeFun (Symbol d) (fun _ => ℕ → Phi R) := ⟨Subtype.val⟩

theorem isSymbol (x : Symbol d) : IsSymbol d x := x.2

/-- Make a symbol. -/
def mk (x : ℕ → Phi R) (h : IsSymbol d x) : Symbol d := ⟨x, h⟩

@[ext] theorem ext (x y : Symbol d) (h : ∀ n, x n = y n) : x = y := Subtype.ext (funext h)

/-- Evaluate a symbol. -/
def eval (n : ℕ) : Symbol d →ₗ[ℚ] Phi R where
  toFun x := x n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rotate a symbol. -/
def i : Symbol d →ₗ[ℚ] Symbol d where
  toFun x := mk _ x.isSymbol.turn
  map_add' _ _ := ext _ _ fun _ => map_add ..
  map_smul' _ _ := ext _ _ fun _ => map_smul ..

/-- Pull back symbols. -/
def map (hf : d.Hom d' f) : Symbol d →ₗ[ℚ] Symbol d' where
  toFun x := mk _ (x.isSymbol.map hf)
  map_add' _ _ := ext _ _ fun _ => map_add ..
  map_smul' _ _ := ext _ _ fun _ => map_smul ..

variable (x y : Symbol d) (n : ℕ)

@[simp] theorem mk_apply (x : ℕ → Phi R) (h : IsSymbol d x) : mk x h n = x n := rfl
@[simp] theorem eval_apply : eval n x = x n := rfl
@[simp] theorem zero_apply : (0 : Symbol d) n = 0 := rfl
@[simp] theorem add_apply : (x + y) n = x n + y n := rfl
@[simp] theorem sub_apply : (x - y) n = x n - y n := rfl
@[simp] theorem neg_apply : (-x) n = -x n := rfl
@[simp] theorem smul_apply (q : ℚ) : (q • x) n = q • x n := rfl
@[simp] theorem i_apply : i x n = Phi.i (x n) := rfl
@[simp] theorem i_i : i (i x) = -x := ext _ _ fun _ => Phi.i_i _
@[simp] theorem map_apply (hf : d.Hom d' f) : map hf x n = Phi.map f (x n) := rfl

@[simp] theorem map_id : map d.hom_id x = x := ext _ _ fun _ => Phi.map_id _

theorem map_comp (hf : d.Hom d' f) (hg : d'.Hom d'' g) :
    map (hf.comp hg) x = map hg (map hf x) := ext _ _ fun _ => Phi.map_comp ..

theorem map_i (hf : d.Hom d' f) : map hf (i x) = i (map hf x) :=
  ext _ _ fun _ => Phi.map_i ..

end Symbol
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
