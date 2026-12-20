module
public import OAI.NumberTheory.HeckeWeil.G.Copies
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Transfer

/-!
# Common limit-passage calculus

A `Passage U W z` allows us to reason about arbitrary points
in W by simulating them in source webs Uᵢ at scale zᵢ.
Simulations are total in this direction, but needn't be unique;
they give partial functions in the reverse direction.
Squared distances in the sources (normalized) can be "read" as
W squared distances; similarly for valuations. Readings respect
linear combinations and eventual inequalities.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {σ : Type*} {F : Frame} [Copies F]

/-- A passage from source webs to a target web.
`Rel f x` means that f represents x. -/
structure Passage (U : σ → Web F) [∀ i, Lat (U i)] [∀ i, Blocks (U i)]
    (W : Web F) [Lat W] [Blocks W] (z : σ → ℝ) where
  filter : Filter σ
  positive : ∀ᶠ i in filter, 0 < z i
  Read : (σ → ℝ) → ℝ → Prop
  const (c : ℝ) : Read (fun _ => c) c
  add' {f g a b} : Read f a → Read g b → Read (fun i => f i + g i) (a+b)
  mul' {f a} (c : ℝ) : Read f a → Read (fun i => c * f i) (c*a)
  le' {f g a b} : Read f a → Read g b → (∀ᶠ i in filter, f i ≤ g i) → a ≤ b
  Rel {A : F} : (∀ i, U i A) → W A → Prop
  total {A : F} (x : W A) : ∃ f, Rel f x
  cong {A : F} {x : W A} {f g} :
    Rel f x → (∀ᶠ i in filter, f i = g i) → Rel g x
  len' {A : F} {x : W A} {f} : Rel f x → Read (fun i => len (f i) / z i) (len x)
  dist' {A : F} {x y : W A} {f g} :
    Rel f x → Rel g y → Read (fun i => (dist (f i) (g i) / z i)^2) (dist x y ^ 2)
  zero {A : F} : Rel (fun _ => 0) (0 : W A)
  shift' {A : F} {x : W A} {f} (s : ℝ) :
    Rel f x → Rel (fun i => shift (f i) (z i * s)) (shift x s)
  act' {A B : F} {x : W A} {f} (g : A ⟶ᵍ B) :
    Rel f x → Rel (fun i => g ▷ᵍ f i) (g ▷ᵍ x)
  ten' {A B : F} {x : W A} {y : W B} {f g} :
    Rel f x → Rel g y → Rel (fun i => f i ⊗ᵍ g i) (x ⊗ᵍ y)
  inf' {A : F} {x y : W A} {f g} :
    Rel f x → Rel g y → Rel (fun i => f i ⊓ g i) (x ⊓ y)
  sup' {A : F} {x y : W A} {f g} :
    Rel f x → Rel g y → Rel (fun i => f i ⊔ g i) (x ⊔ y)
  stack (I : Slots) {A : F} {x : I → W A} {f : I → ∀ i, U i A} :
    (∀ j, Rel (f j) (x j)) → Rel (fun i => stack I (fun j => f j i)) (stack I x)
  mix' (I : Slots) {A : F} {x : W (F.copy I ▣ A)} {f} (g : I.GLQ) :
    Rel f x → Rel (fun i => mix I g (f i)) (mix I g x)

namespace Passage

variable {U : σ → Web F} [∀ i, Lat (U i)] [∀ i, Blocks (U i)]
variable {W : Web F} [Lat W] [Blocks W] {z : σ → ℝ}
variable {p : Passage U W z}

namespace Read
variable {f g : σ → ℝ} {a b : ℝ}

lemma add (hf : p.Read f a) (hg : p.Read g b) :
    p.Read (fun i => f i + g i) (a+b) := p.add' hf hg

lemma mul (hf : p.Read f a) (c : ℝ) :
    p.Read (fun i => c * f i) (c*a) := p.mul' c hf

lemma le (hf : p.Read f a) (hg : p.Read g b) (h : ∀ᶠ i in p.filter, f i ≤ g i) :
    a ≤ b := p.le' hf hg h

lemma eq (hf : p.Read f a) (hg : p.Read g b) (h : ∀ᶠ i in p.filter, f i = g i) :
    a = b := (hf.le hg (h.mono fun _ => Eq.le)).antisymm (hg.le hf (h.mono fun _ => Eq.ge))

end Read

instance (p : Passage U W z) : p.filter.NeBot := by
  refine ⟨fun h => not_le_of_gt zero_lt_one ((p.const 1).le (p.const 0) ?_)⟩
  simp [h]

variable {A B : F}

namespace Rel

variable {x y : W A} {f g : ∀ i, U i A}

lemma cong (hx : p.Rel f x) (h : ∀ᶠ i in p.filter, f i = g i) :
    p.Rel g x := p.cong hx h

lemma congr (hx : p.Rel f x) (h : ∀ i, f i = g i) :
    p.Rel g x := p.cong hx (.of_forall h)

lemma act (hx : p.Rel f x) (a : A ⟶ᵍ B) :
    p.Rel (fun i => a ▷ᵍ f i) (a ▷ᵍ x) := p.act' a hx

lemma ten {y : W B} {g} (hx : p.Rel f x) (hy : p.Rel g y) :
    p.Rel (fun i => f i ⊗ᵍ g i) (x ⊗ᵍ y) := p.ten' hx hy

lemma inf (hx : p.Rel f x) (hy : p.Rel g y) :
    p.Rel (fun i => f i ⊓ g i) (x ⊓ y) := p.inf' hx hy

lemma sup (hx : p.Rel f x) (hy : p.Rel g y) :
    p.Rel (fun i => f i ⊔ g i) (x ⊔ y) := p.sup' hx hy

lemma shift (hx : p.Rel f x) (s : ℝ) :
    p.Rel (fun i => shift (f i) (z i * s)) (shift x s) := p.shift' s hx

lemma mix (I : Slots) {x : W (F.copy I ▣ A)} {f} (hx : p.Rel f x) (a : I.GLQ) :
    p.Rel (fun i => mix I a (f i)) (mix I a x) := p.mix' I a hx

lemma len (hx : p.Rel f x) :
    p.Read (fun i => len (f i) / z i) (len x) := p.len' hx

lemma dist_sq (hx : p.Rel f x) (hy : p.Rel g y) :
    p.Read (fun i => (dist (f i) (g i) / z i)^2) (dist x y ^ 2) := p.dist' hx hy

lemma size_sq (hx : p.Rel f x) :
    p.Read (fun i => (size (f i) / z i)^2) (size x ^ 2) := p.dist' hx p.zero

lemma dist_le (hx : p.Rel f x) (hy : p.Rel g y) {r : ℝ}
    (h : ∀ᶠ i in p.filter, dist (f i) (g i) / z i ≤ r) :
    dist x y ≤ r := by
  obtain ⟨_, hh, hz⟩ := (h.and p.positive).exists
  refine le_of_sq_le_sq ((hx.dist_sq hy).le (p.const _) ?_)
    ((div_nonneg dist_nonneg hz.le).trans hh)
  filter_upwards [h, p.positive] with i h hz
  exact pow_le_pow_left₀ (div_nonneg dist_nonneg hz.le) h _

lemma le_dist (hx : p.Rel f x) (hy : p.Rel g y) {r : ℝ}
    (h : ∀ᶠ i in p.filter, r ≤ dist (f i) (g i) / z i) :
    r ≤ dist x y := by
  rcases le_total r 0 with h|hr
  · exact h.trans dist_nonneg
  refine le_of_sq_le_sq ((p.const _).le (hx.dist_sq hy) ?_) dist_nonneg
  exact h.mono fun _ h => pow_le_pow_left₀ hr h _


lemma eq (hx : p.Rel f x) (hy : p.Rel g y)
    (h : ∀ᶠ i in p.filter, f i = g i) : x = y := by
  refine dist_le_zero.mp (hx.dist_le hy ?_)
  filter_upwards [h] with i h
  simp [h]

lemma uniq (hx : p.Rel f x) (hy : p.Rel f y) : x = y :=
  hx.eq hy (.of_forall fun _ => rfl)

lemma le (hx : p.Rel f x) (hy : p.Rel g y)
    (h : ∀ᶠ i in p.filter, f i ≤ g i) : x ≤ y :=
  inf_eq_left.mp ((hx.inf hy).eq hx (h.mono fun _ => inf_eq_left.mpr))

lemma center (hx : p.Rel f x) (h : ∀ᶠ i in p.filter, Center (f i)) : Center x := by
  refine (hx.ten hx).size_sq.eq (hx.size_sq.mul 2) ?_
  filter_upwards [h] with i h
  rw [div_pow, div_pow, h, mul_div_assoc]

lemma pairStack (hx : p.Rel f x) (hy : p.Rel g y) :
    p.Rel (fun i => f i ⊕ᵍ g i) (x ⊕ᵍ y) :=
  p.stack .two (f := fun j i => match j with | false => f i | true => g i)
    (fun | false => hx | true => hy)

end Rel

variable (p)

lemma anchor (s : ℝ) :
    p.Rel (fun i => anchor (z i * s)) (anchor s : W A) := p.zero.shift s

include p in
lemma windows [Small.{1} σ] (h : ∀ i, (U i).Windows) : W.Windows := by
  intro A a b ab
  obtain ⟨f, hf⟩ := p.total a
  obtain ⟨g, hg⟩ := p.total b
  have hh := hf.sup hg
  rw [sup_eq_right.mpr ab] at hh
  exact Cell.Win.of_sim (fun i => h i (f i) (f i ⊔ g i) le_sup_left) {
    rel := fun x f => p.Rel f x
    total := fun x _ _ => p.total x
    uniq := fun h => h.uniq
    bot := fun I => p.stack I fun _ => hf
    top := fun I => p.stack I fun _ => hh
    inf := fun h => h.inf
    sup := fun h => h.sup
    stack := fun K I {_ _} h => (p.stack K h).act (F.rowsFuse A K I)
    perm := fun I J e {_ _} h => h.act (F.rowsPerm A I J e)
    mix := fun I g {_ _} h => h.mix I g
  }

end Passage

namespace Passage

variable {U : σ → Web F} [∀ i, Lat (U i)] [∀ i, Blocks (U i)]
variable {W : Web F} [Lat W] [Blocks W] (p : Passage U W (fun _ => 1))
variable {A : F}

/-- Full passage (unit scales): bounded families always give points. -/
def Full : Prop :=
  ∀ {A : F} (f : ∀ i, U i A), (∃ C, ∀ i, size (f i) ≤ C) → ∃ x, p.Rel f x

lemma scalar (s : ℝ) :
    p.Rel (fun _ => AR.anchor s) (AR.anchor s : W A) := by simpa using p.anchor (A := A) s

namespace Rel
variable {p} {x y : W A} {f g : ∀ i, U i A}

lemma len_one (hx : p.Rel f x) : p.Read (fun i => AR.len (f i)) (AR.len x) := by
  simpa using hx.len

lemma dist_one (hx : p.Rel f x) (hy : p.Rel g y) :
    p.Read (fun i => dist (f i) (g i) ^ 2) (dist x y ^ 2) := by simpa using hx.dist_sq hy

lemma size_one (hx : p.Rel f x) :
    p.Read (fun i => size (f i) ^ 2) (size x ^ 2) := hx.dist_one p.zero

lemma shift_one (hx : p.Rel f x) (s : ℝ) :
    p.Rel (fun i => AR.shift (f i) s) (AR.shift x s) := by simpa using hx.shift s

lemma clip (hx : p.Rel f x) (a b : ℝ) :
    p.Rel (fun i => clip (f i) a b) (clip x a b) :=
  (hx.inf (p.scalar b)).sup (p.scalar a)

end Rel
end Passage

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
