module

public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Shapes specify "good" cubes, closed under precomposition with certain polynomials.
This lets us work uniformly in ordinary and smooth singular theory and with subcomplexes
like small chains. On a space `space X` is the canonical continuous shape.

`S.path` is used for inductive treatment of cube combinatorics, by splitting off the
first coordinate. -/

open scoped unitInterval

/-- Standard topological cube. -/
abbrev Box (n : ℕ) := Fin n → I

variable {X Y Z : Type} {m n k : ℕ}

def Box.cons (t : I) (x : Box n) : Box (n+1) := Fin.cons t x

def Box.tail (x : Box (n+1)) : Box n := Fin.tail x

namespace Box

@[simp] theorem cons_zero (t : I) (x : Box n) : x.cons t 0 = t := Fin.cons_zero ..
@[simp] theorem cons_succ (t : I) (x : Box n) (i : Fin n) : x.cons t i.succ = x i := Fin.cons_succ ..
@[simp] theorem tail_cons (t : I) (x : Box n) : (x.cons t).tail = x := Fin.tail_cons ..
@[simp] theorem cons_tail (x : Box (n+1)) : x.tail.cons (x 0) = x := Fin.cons_self_tail x

end Box

/-- Expressions built up from projections, constants and convex combinations. -/
inductive Blend : (Box n → I) → Prop
  | proj (i : Fin n) : Blend (fun x => x i)
  | const (t : I) : Blend (fun _ => t)
  | comb {f g h : Box n → I} : Blend f → Blend g → Blend h →
      Blend (fun x => Set.Icc.convexComb (f x) (g x) (h x))

def Blends (p : Box m → Box n) : Prop := ∀ i, Blend fun x => p x i

theorem Blend.comp {f : Box n → I} (hf : Blend f)
    {p : Box m → Box n} (hp : Blends p) : Blend (f ∘ p) := by
  induction hf with
  | proj i => exact hp i
  | const _ => exact .const _
  | comb _ _ _ a b c => exact a.comb b c

theorem Blend.continuous {f : Box n → I} (hf : Blend f) : Continuous f := by
  induction hf with
  | proj _ => exact continuous_apply _
  | const _ => exact continuous_const
  | comb _ _ _ a b c =>
    exact Set.Icc.continuous_convexComb_prod.comp (a.prodMk (b.prodMk c))

namespace Blends

theorem continuous {p : Box m → Box n} (hp : Blends p) : Continuous p :=
  continuous_pi fun i => (hp i).continuous

protected theorem id : Blends (@id (Box n)) := fun i => .proj i

theorem const (x : Box n) : Blends (fun _ : Box m => x) := fun _ => .const _

theorem comp {p : Box n → Box k} {q : Box m → Box n}
    (hp : Blends p) (hq : Blends q) : Blends (p ∘ q) := fun i => (hp i).comp hq

theorem cons {p : Box m → Box n} {f : Box m → I}
    (hp : Blends p) (hf : Blend f) : Blends (fun x => (p x).cons (f x)) := by
  intro i
  induction i using Fin.cases with
  | zero => simpa using hf
  | succ i => simpa using hp i

theorem tail : Blends (@Box.tail n) := fun i => .proj i.succ

end Blends

/-- Cube ignores coordinate `i`. -/
def Skips (c : Box n → X) (i : Fin n) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → c x = c y

/-- Degenerate cube (one of the coordinates is completely ignored). -/
def Degen (c : Box n → X) : Prop := ∃ i, Skips c i

@[simp] theorem not_degen_zero (c : Box 0 → X) : ¬ Degen c := fun ⟨i, _⟩ => Fin.elim0 i

theorem Degen.const (x : X) : Degen (fun _ : Box (n+1) => x) := ⟨0, fun _ _ _ => rfl⟩

theorem Degen.comp {c : Box n → X} (hc : Degen c) (f : X → Y) : Degen (f ∘ c) :=
  let ⟨i,h⟩ := hc
  ⟨i, fun x y e => congrArg f (h x y e)⟩

theorem Degen.of_comp {c : Box n → X} {f : X → Y} (hc : Degen (f ∘ c))
    (hf : Function.Injective f) : Degen c :=
  let ⟨i,h⟩ := hc
  ⟨i, fun x y e => hf (h x y e)⟩

structure Shape (X : Type) where
  good {n : ℕ} : (Box n → X) → Prop
  pre : ∀ {n} {c : Box n → X}, good c →
    ∀ {m} {p : Box m → Box n}, Blends p → good (c ∘ p)

/-- Continuous singular cubes. -/
def space (X : Type) [TopologicalSpace X] : Shape X where
  good := Continuous
  pre hc _ _ hp := hc.comp hp.continuous

/-- Shape of a standard cube (only blend expressions allowed). -/
def model (n : ℕ) : Shape (Box n) where
  good := Blends
  pre hc _ _ hp := hc.comp hp

namespace Shape

/-- Map of shapes. -/
def Map (S : Shape X) (T : Shape Y) (f : X → Y) : Prop :=
  ∀ ⦃n⦄ ⦃c : Box n → X⦄, S.good c → T.good (f ∘ c)

structure Cube (S : Shape X) (n : ℕ) where
  fn : Box n → X
  good : S.good fn

variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y} {g : Y → Z}

protected theorem Map.id : S.Map S id := fun _ _ h => h

theorem Map.comp (hg : T.Map U g) (hf : S.Map T f) : S.Map U (g ∘ f) :=
  fun _ _ hc => hg (hf hc)

namespace Cube

instance : CoeFun (S.Cube n) (fun _ => Box n → X) := ⟨fn⟩

@[simp] theorem mk_fn (c : Box n → X) (hc : S.good c) :
    (⟨c,hc⟩ : S.Cube n).fn = c := rfl

@[ext] theorem ext {c d : S.Cube n} (h : ∀ x, c x = d x) : c = d := by
  cases c; cases d
  exact Cube.mk.injEq .. |>.mpr (funext h)

def map (hf : S.Map T f) (c : S.Cube n) : T.Cube n := ⟨f ∘ c, hf c.good⟩

@[simp] theorem fn_map (hf : S.Map T f) (c : S.Cube n) : (c.map hf).fn = f ∘ c := rfl

@[simp] theorem map_id (c : S.Cube n) : c.map .id = c := rfl

theorem map_map (hg : T.Map U g) (hf : S.Map T f) (c : S.Cube n) :
    (c.map hf).map hg = c.map (hg.comp hf) := rfl

def pre (c : S.Cube n) {p : Box m → Box n} (hp : Blends p) : S.Cube m :=
  ⟨c ∘ p, S.pre c.good hp⟩

@[simp] theorem fn_pre (c : S.Cube n) {p : Box m → Box n} (hp : Blends p) :
    (c.pre hp).fn = c ∘ p := rfl

theorem isMap (c : S.Cube n) : (model n).Map S c := fun _ _ => S.pre c.good

end Cube

/-- Path shape. Note not every underlying path gives a 0-cube. -/
def path (S : Shape X) : Shape (I → X) where
  good {n} c := S.good (fun x : Box (n+1) => c x.tail (x 0))
  pre {n c} hc {m p} hp := by
    simpa [Function.comp_def] using
      S.pre hc ((hp.comp (m := m+1) .tail).cons (.proj 0))

theorem Map.path (hf : S.Map T f) :
    S.path.Map T.path (fun p => f ∘ p) :=
  fun _ _ hc => hf hc

theorem Map.constPath :
    S.Map S.path (fun x _ => x) :=
  fun _ _ hc => S.pre hc .tail

theorem Map.eval (t : I) :
    S.path.Map S (fun p => p t) := by
  intro n c hc
  simpa [Function.comp_def] using
    S.pre hc (Blends.id.cons (.const t))

namespace Cube

/-- Prism coordinate first. -/
def prism (c : S.path.Cube n) : S.Cube (n+1) :=
  ⟨fun x => c x.tail (x 0), c.good⟩

def curry (c : S.Cube (n+1)) : S.path.Cube n :=
  ⟨fun x t => c (x.cons t), by
    change S.good (fun x : Box (n+1) => c (x.tail.cons (x 0)))
    simpa using c.good⟩

@[simp] theorem prism_apply (c : S.path.Cube n) (x) :
    c.prism x = c x.tail (x 0) := rfl

@[simp] theorem curry_apply (c : S.Cube (n+1)) (x t) :
    c.curry x t = c (x.cons t) := rfl

@[simp] theorem prism_curry (c : S.Cube (n+1)) : c.curry.prism = c := by
  ext; simp

@[simp] theorem curry_prism (c : S.path.Cube n) : c.prism.curry = c := by
  ext; simp

theorem map_prism (c : S.path.Cube n) (hf : S.Map T f) :
    c.prism.map hf = (c.map hf.path).prism := rfl

theorem curry_map (c : S.Cube (n+1)) (hf : S.Map T f) :
    (c.map hf).curry = c.curry.map hf.path := rfl

theorem degen_constPath_prism (c : S.Cube n) :
    Degen (c.map .constPath).prism := by
  refine ⟨0, fun x y e => congrArg c ?_⟩
  exact funext fun i => e _ (Fin.succ_ne_zero i)

theorem degen_prism_iff (c : S.path.Cube n) :
    Degen c.prism ↔ Degen c ∨ ∃ b : S.Cube n, c = b.map .constPath := by
  constructor
  · rintro ⟨i,h⟩
    induction i using Fin.cases with
    | zero =>
      refine Or.inr ⟨c.map (.eval 0), ?_⟩
      ext x t
      simpa using h (x.cons t) (x.cons 0) fun j => by
        induction j using Fin.cases <;> simp
    | succ i =>
      refine Or.inl ⟨i, fun x y e => funext fun t => ?_⟩
      simpa using h (x.cons t) (y.cons t) fun j => by
        induction j using Fin.cases with
        | zero => simp
        | succ j => simpa using e j
  · rintro (⟨i,h⟩ | ⟨b,rfl⟩)
    · refine ⟨i.succ, fun x y e => ?_⟩
      simp only [prism_apply, e 0 (Ne.symm (Fin.succ_ne_zero _)),
        h x.tail y.tail (fun j hj => e j.succ (by simpa using hj))]
    · exact b.degen_constPath_prism

end Cube
end Shape

/-- Every continuous map yields a map of continuous shapes. -/
theorem space_map [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) : (space X).Map (space Y) f :=
  fun _ _ hc => hf.comp hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
