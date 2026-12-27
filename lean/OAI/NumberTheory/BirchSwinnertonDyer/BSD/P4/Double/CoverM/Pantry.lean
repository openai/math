module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DoubleSharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stove

/-! Recipes, fillings and moves. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 BSD.Bound Log Real

structure Seed where
  θ : ℝ
  pos : 0 < θ
  small : θ ≤ 0.1

inductive Slice where
| tiny | a | b | c | d | e

inductive Filling where
| b | d | i | j

inductive Recipe where
| tiny | y | a | c | e

inductive Topping where
| dry | pair | i | j | ij
deriving Fintype

inductive Glide where
| y | i | j

variable {α I : Type} {bgt : Budget α} (σ : Seed)

namespace Slice

def size : Slice → ℝ
| .tiny => σ.θ
| .a => 0.8
| .b => 0.9
| .c => 1
| .d => 1.1
| .e => 1.2

lemma pos (v : Slice) : 0 < v.size σ := by
  cases v
  · exact σ.pos
  all_goals norm_num [size]

lemma cap (v : Slice) : v.size σ ≤ 1.2 := by
  cases v
  · exact σ.small.trans (by norm_num)
  all_goals norm_num [size]

def offset : Slice → ℝ → ℝ
| .tiny => fun s => s + log σ.θ
| .a => ca
| .b => cb
| .c => id
| .d => cd
| .e => ce

lemma offset_eq (v : Slice) (s) : v.offset σ s = s + log (v.size σ) := by
  cases v <;> first | rfl | simp [offset, size]

lemma exp_offset (v : Slice) (s) : exp (v.offset σ s) = v.size σ * exp s := by
  rw [offset_eq, exp_add, exp_log (v.pos σ), mul_comm]

lemma lin (v : Slice) {u s : α → ℝ} (h : Lin u s) : Lin u (fun i => v.offset σ (s i)) := by
  simp only [offset_eq]
  exact h.add (.const ..)

abbrev bun (v : Slice) (x : I) (s : ℝ) : Wrd I := .ins plus x (v.offset σ s)

end Slice

namespace Filling

def lo : Filling → Slice
| .b | .d => .tiny
| .i => .a
| .j => .c

def hi : Filling → Slice
| .b => .b
| .d => .d
| .i => .c
| .j => .e

def band (w : Filling) : Band where
  l := w.lo.size σ
  r := w.hi.size σ
  pos := Slice.pos ..
  wide := by
    cases w <;> norm_num [lo, hi, Slice.size] <;> linarith [σ.small]
  cap := Slice.cap ..

lemma le (w : Filling) (s) : w.lo.offset σ s ≤ w.hi.offset σ s := by
  rw [Slice.offset_eq, Slice.offset_eq]
  exact add_le_add_right (log_le_log (w.band σ).pos (w.band σ).lt.le) _

abbrev go (w : Filling) (x : I) (s : ℝ) :
    WOp (w.lo.bun σ x s) (w.hi.bun σ x s) := .cutoff _ _ _ _

abbrev leg {p : Nat.Primes} (w : Filling) (x : I) (s : ℝ) : Cut (STw p I) :=
  LegTwist.legCut x ⟨_, Leg.band_nonneg.mpr (w.le σ s)⟩

lemma sharp {p : Nat.Primes} (w : Filling) (x : I) (s : ℝ) :
    (w.go σ x s).Sharp .glob (w.leg (p:=p) σ x s) :=
  WOp.sharp_cutoff _ (w.le σ s)

end Filling

namespace Recipe

def bake {A : Type*} (f : Slice → A) (pair : A → A → A) : Recipe → A
| .tiny => pair (f .tiny) (f .tiny)
| .y => pair (f .b) (f .d)
| .a => f .a
| .c => f .c
| .e => f .e

abbrev word (r : Recipe) (x : I) (s : ℝ) : Wrd I :=
  bake (fun v => v.bun σ x s) (· * ·) r

def size (r : Recipe) : ℝ :=
  bake (Slice.size σ) (· + ·) r

lemma cap (r : Recipe) : r.size σ ≤ 2 := by
  cases r <;> norm_num [size, bake, Slice.size]
  linarith [σ.small]

lemma margin [DecidableEq I] (r : Recipe) (x : I) (s : ℝ) (k : Letter → ℝ) (i : I) :
    (r.word σ x s).margin k i =
      if x = i then k plus * r.size σ * exp s else 0 := by
  cases r <;>
    simp [size, word, bake, Slice.bun, Slice.exp_offset]
  all_goals split_ifs <;> ring

end Recipe

def Topping.bake {A : Type*} [Zero A] [Add A] (f : Filling → A) : Topping → A
| .dry => 0
| .pair => f .b + f .d
| .i => f .i
| .j => f .j
| .ij => f .i + f .j


namespace Topping

variable (τ : Taper)

def base (t : Topping) : Seam := t.bake fun w => (w.band σ).spread τ

lemma glaze (t : Topping) (τ : α → Taper) : Glaze (fun i => t.base σ (τ i)) := by
  cases t
  · exact .zero
  · exact (Glaze.spread (Filling.b.band σ) _).add (.spread (Filling.d.band σ) _)
  · exact Glaze.spread (Filling.i.band σ) _
  · exact Glaze.spread (Filling.j.band σ) _
  · exact (Glaze.spread (Filling.i.band σ) _).add (.spread (Filling.j.band σ) _)

lemma controlled (t : Topping) {u : α → ℝ} {τ : α → Taper}
    (h : ExpLin u fun i => (τ i).ε⁻¹) :
    Controlled u (fun i => t.base σ (τ i)) := by
  have s (w : Filling) := (w.band σ).controlled h
  cases t
  · exact Controlled.const ..
  · exact (s .b).add (s .d)
  · exact s .i
  · exact s .j
  · exact (s .i).add (s .j)

def width (t : Topping) := mass (rev (t.base σ τ))

lemma nonneg (t : Topping) : 0 ≤ t.width σ τ :=
  map_nonneg _ (map_nonneg _ ((t.glaze σ (fun _ : Unit => τ)).nonneg ()))

lemma dry_zero : dry.width σ τ = 0 := by simp [width, base, bake]

lemma pair_wide :
    2 - 2*σ.θ - 12*τ.ε ≤ pair.width σ τ ∧ pair.width σ τ ≤ 2 - 2*σ.θ := by
  obtain ⟨l,r⟩ := (Filling.b.band σ).spread_x τ
  obtain ⟨l',r'⟩ := (Filling.d.band σ).spread_x τ
  simp only [width, base, bake, map_add]
  refine ⟨le_trans ?_ (add_le_add l l'), le_trans (add_le_add r r') ?_⟩
  all_goals dsimp [Filling.band, Filling.lo, Filling.hi, Slice.size]; linarith

lemma i_wide : 0.2 - 6 * τ.ε ≤ i.width σ τ ∧ i.width σ τ ≤ 0.2 := by
  rw [show (0.2 : ℝ) = 1 - 0.8 by norm_num]
  exact (Filling.i.band σ).spread_x τ

lemma j_wide : 0.2 - 6 * τ.ε ≤ j.width σ τ ∧ j.width σ τ ≤ 0.2 := by
  rw [show (0.2 : ℝ) = 1.2 - 1 by norm_num]
  exact (Filling.j.band σ).spread_x τ

lemma ij_wide : 0.4 - 12 * τ.ε ≤ ij.width σ τ ∧ ij.width σ τ ≤ 0.4 := by
  rw [show ij.width σ τ = i.width σ τ + j.width σ τ by simp [width, base, bake]]
  constructor
  · linarith [(i_wide σ τ).1, (j_wide σ τ).1]
  · linarith [(i_wide σ τ).2, (j_wide σ τ).2]

lemma cap (t : Topping) : t.width σ τ ≤ 2 := by
  cases t
  · rw [dry_zero]; norm_num
  · linarith [(pair_wide σ τ).2, σ.pos]
  · linarith [(i_wide σ τ).2]
  · linarith [(j_wide σ τ).2]
  · linarith [(ij_wide σ τ).2]

end Topping

namespace Glide

def lo : Glide → Recipe
| .y => .tiny
| .i => .a
| .j => .c

def hi : Glide → Recipe
| .y => .y
| .i => .c
| .j => .e

def fee : Glide → Topping
| .y => .pair
| .i => .i
| .j => .j

def go (g : Glide) (x : I) (s : ℝ) :
    WOp (g.lo.word σ x s) (g.hi.word σ x s) :=
  match g with
  | .y => (Filling.b.go σ x s).tensor (Filling.d.go σ x s)
  | .i => Filling.i.go σ x s
  | .j => Filling.j.go σ x s

abbrev leg {p : Nat.Primes} (g : Glide) (x : I) (s : ℝ) : Cut (STw p I) :=
  g.fee.bake (fun w => w.leg σ x s)

lemma sharp {p : Nat.Primes} (g : Glide) (x : I) (s : ℝ) :
    (g.go σ x s).Sharp .glob (g.leg (p:=p) σ x s) := by
  cases g
  · exact (Filling.b.sharp σ x s).tensor (Filling.d.sharp σ x s)
  · exact Filling.i.sharp σ x s
  · exact Filling.j.sharp σ x s

end Glide

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial bgt I T}
variable (S : Station R B D)

section
variable {x y z w : α → Wrd I}
variable {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (z i) (w i)}
variable {k : Gate bgt I}

private def Back (k : Gate bgt I) (f : ∀ i, WOp (x i) (y i)) : Prop :=
  ∃ j : ∀ i, WOp (y i) (x i), S.Works k 0 j ∧
    ∀ i p l, (j i).mat p l * (f i).mat p l = 1 ∧ (f i).mat p l * (j i).mat p l = 1

variable {S} [S.Standard]

private lemma Back.tensor (hf : Back S k f) (hg : Back S k g) :
    Back S k (fun i => (f i).tensor (g i)) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,h'⟩ := hg
  refine ⟨_, (ha.tensor hb).relax (add_zero _).le, fun i p l => ⟨?_,?_⟩⟩ <;>
    rw [WOp.mat_tensor, WOp.mat_tensor, ← Matrix.mul_kronecker_mul] <;> simp [h, h']

private lemma Back.left (hf : Back S k f) (hz : S.Valid z) :
    Back S k (fun i => (f i).left (z i)) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨_, ha.left hz, fun i p l => ⟨?_,?_⟩⟩ <;>
    rw [WOp.mat_left, WOp.mat_left, ← Matrix.mul_kronecker_mul] <;> simp [h]

end

variable [S.Standard]
variable (x : I) (s : α → ℝ) (ok : ∀ v : Slice, S.Valid (fun i => v.bun σ x (s i)))
include ok

lemma Recipe.valid (r : Recipe) : S.Valid (fun i => r.word σ x (s i)) := by
  cases r
  · exact S.valid_mul (ok .tiny) (ok .tiny)
  · exact S.valid_mul (ok .b) (ok .d)
  · exact ok .a
  · exact ok .c
  · exact ok .e

variable [S.Ports]

omit [S.Standard] in
private lemma Filling.works (w : Filling) :
    S.Works .glob 0 (fun i => w.go σ x (s i)) :=
  Station.Ports.cutoff plus x _ _ (fun _ => w.le σ _) (ok w.lo) (ok w.hi)

lemma Glide.works (g : Glide) :
    S.Works .glob 0 (fun i => g.go σ x (s i)) := by
  cases g
  · exact ((Filling.b.works σ S x s ok).tensor (Filling.d.works σ S x s ok)).relax (add_zero _).le
  · exact Filling.i.works σ S x s ok
  · exact Filling.j.works σ S x s ok

variable (t : Cut (Ctrl bgt.u ℝ))
variable (poly : ∀ v : Slice, Poly bgt.u fun i => t.val i / exp (v.offset σ (s i)))
include poly

omit [S.Standard] in
private lemma Filling.back (w : Filling) :
    Back S (.arch x t) (fun i => w.go σ x (s i)) := by
  have u := Station.Ports.bettiOut plus x _ t (ok w.hi) (fun _ => poly _)
  have v := Station.Ports.bettiIn plus x _ t (ok w.lo) (fun _ => poly _)
  refine ⟨_, u.comp0 v, ?_⟩
  simp [go, ← smul_assoc]

private lemma Glide.back (g : Glide) :
    Back S (.arch x t) (fun i => g.go σ x (s i)) := by
  cases g
  · exact (Filling.b.back σ S x s ok t poly).tensor (Filling.d.back σ S x s ok t poly)
  · exact Filling.i.back σ S x s ok t poly
  · exact Filling.j.back σ S x s ok t poly

lemma Glide.iso (g : Glide) {z : α → Wrd I} (hz : S.Valid z) :
    IsIso (QSlot.map ((Gate.arch x t).cuts D)
      (S.evalX0 (fun i => (g.go σ x (s i)).left (z i)))) := by
  have h := (g.works σ S x s ok).left hz
  have h' := h.of_glob (Gate.wf_arch x t)
  obtain ⟨j,hj,hk⟩ := (g.back σ S x s ok t poly).left hz
  rw [h.has.evalX0_qslot h'.has.src h'.has.tgt]
  exact h'.isIso hj (fun i p l _ => (hk i p l).1) (fun i p l _ => (hk i p l).2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
