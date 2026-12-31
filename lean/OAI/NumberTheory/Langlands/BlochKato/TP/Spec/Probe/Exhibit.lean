module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Photo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Stone image of a tested palette: interface

Given a tested palette on A, we will obtain a ring of germs of elements
of A at a Point. Tests are now realized as actual entropies.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe

open Filter

structure Exhibit {T K A : Type} [CommRing A] (P : Palette T K A) where
  E : Point
  X : Type
  [ring : CommRing X]
  [mod : Module E.R X]
  I : Type
  env : Filter I
  pho : Photo env (fun _ => A) X
  atom : T → X
  atom_rep : ∀ t, pho.Rep (atom t) (fun _ => P.atom t)
  cut : ℝ → X → X
  cut_rep : ∀ b {x a}, pho.Rep x a → pho.Rep (cut b x) (fun i => P.cut b (a i))
  stone : E.Stone X
  one : ∀ m : E.M, m • (1 : X) = 1
  mul : ∀ (m : E.M) (x y : X), m • (x*y) = (m • x) * (m • y)
  cut_equivar : ∀ b, E.Equivar (cut b)
  atom_fixed : ∀ (m : E.M) t, m • atom t = atom t
  compact : ∀ S, E.Compact (pho.pull (fun _ => S))
  price : ∀ k, E.h (pho.pull fun _ => P.domain k) (pho.pull fun _ => {x | P.quiet x}) =
    ENNReal.ofReal (P.price k)

attribute [instance] Exhibit.ring Exhibit.mod

/-- Internal low-level target, to keep construction separate from use. -/
@[expose] def Museum : Prop :=
  ∀ {T K A : Type} [CommRing A] (P : Palette T K A), P.Tested → Nonempty (Exhibit P)

variable {T K A I : Type} [CommRing A] {E : Point}
  {X : Type} [MulAction E.M X] {env : Filter I}

@[expose] def binary (P : Palette T K A) (p : Term T Bool) (x y : A) : A :=
  p.eval P.cut P.atom (fun b => if b then y else x)

@[expose] def lifted (env : Filter I) (r : X → I → A) (S : Set A) : Set X :=
  {x | ∀ᶠ i in env, r x i ∈ S}

@[expose] def graph (env : Filter I) (r : X → I → A) (f : A → A → A) (x y z : X) : Prop :=
  ∀ᶠ i in env, r z i = f (r x i) (r y i)

structure Raw (P : Palette T K A) (E : Point) [MulAction E.M X]
    (env : Filter I) (r : X → I → A) : Prop where
  sep : ∀ x y, (∀ᶠ i in env, r x i = r y i) → x=y
  closed : ∀ p x y, ∃ z, graph env r (binary P p) x y z
  respect : ∀ p x y z, graph env r (binary P p) x y z → ∀ m : E.M,
    graph env r (binary P p) (m • x) (m • y) (m • z)
  stone : E.Stone X
  compact : ∀ S, E.Compact (lifted env r S)
  price : ∀ k, E.h (lifted env r (P.domain k)) (lifted env r {x | P.quiet x}) =
    ENNReal.ofReal (P.price k)

variable {P : Palette T K A} {r : X → I → A}

private def op (E : Point) [MulAction E.M X] (env : Filter I) (r : X → I → A)
    (f : A → A → A) : Prop :=
  (∀ x y, ∃ z, graph env r f x y z) ∧
    ∀ x y z, graph env r f x y z → ∀ m : E.M, graph env r f (m • x) (m • y) (m • z)

private theorem ops (h : Raw P E env r) (p) : op E env r (binary P p) :=
  ⟨h.closed p,h.respect p⟩

private theorem op0 (h : Raw P E env r) : op E env r (fun _ _ => 0) := by
  have e : binary P (.int 0) = fun _ _ => 0 := by ext; simp [binary]
  rw [← e]; exact ops h _

private theorem op1 (h : Raw P E env r) : op E env r (fun _ _ => 1) := by
  have e : binary P (.int 1) = fun _ _ => 1 := by ext; simp [binary]
  rw [← e]; exact ops h _

private theorem op_neg (h : Raw P E env r) : op E env r (fun x _ => -x) := by
  have e : binary P (.mul (.int (-1)) (.var false)) = fun x _ => -x := by ext; simp [binary]
  rw [← e]; exact ops h _

private theorem op_add (h : Raw P E env r) : op E env r (· + ·) :=
  ops h (.add (.var false) (.var true))

private theorem op_mul (h : Raw P E env r) : op E env r (· * ·) :=
  ops h (.mul (.var false) (.var true))

private theorem ring_exists (h : Raw P E env r) (x : X) :
    ∃ (_ : CommRing X) (s : Photo env (fun _ => A) X), ∀ y, s.Rep y (r y) := by
  let q := Limit.q env (fun _ => A)
  let g (x : X) := q (r x)
  have inj : Function.Injective g := fun _ _ e => h.sep _ _ ((Limit.eq ..).mp e)
  have m {a : I → A} (e : ∃ z, ∀ᶠ i in env, r z i = a i) : q a ∈ Set.range g :=
    let ⟨z,e⟩ := e
    ⟨z, (Limit.eq ..).mpr e⟩
  let S : Subring (Limit env fun _ => A) :=
    { carrier := Set.range g
      add_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        unfold g
        rw [← map_add]
        exact m ((op_add h).1 x y)
      mul_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        unfold g
        rw [← map_mul]
        exact m ((op_mul h).1 x y)
      neg_mem' := by
        rintro _ ⟨x,rfl⟩
        unfold g
        rw [← map_neg]
        exact m ((op_neg h).1 x x)
      zero_mem' := by rw [← map_zero q]; exact m ((op0 h).1 x x)
      one_mem' := by rw [← map_one q]; exact m ((op1 h).1 x x) }
  let e : X ≃ S := Equiv.ofInjective g inj
  let := e.commRing
  exact ⟨inferInstance, ⟨S.subtype.comp e.ringEquiv.toRingHom, inj⟩, fun _ => rfl⟩

theorem Raw.exhibit (h : Raw P E env r) (x₀ : X) : Nonempty (Exhibit P) := by
  obtain ⟨ring,s,rs⟩ := ring_exists h x₀
  have equiv {f : A → A → A} (hf : op E env r f)
      (g : X → X → X) (hg : ∀ x y, s.Rep (g x y) (fun i => f (r x i) (r y i)))
      (m : E.M) (x y) : m • g x y = g (m • x) (m • y) := by
    rw [(rs _).eq (hg _ _)]
    exact hf.2 _ _ _ (((rs _).eq (hg x y)).mp rfl) m
  have eq (S) : s.pull (fun _ => S) = lifted env r S :=
    Set.ext fun _ => (rs _).mem _
  choose atom ha using show ∀ t, ∃ x, s.Rep x (fun _ => P.atom t) from by
    intro t; obtain ⟨x,hx⟩ := h.closed (.atom t) 0 0
    exact ⟨x,(rs x).congr hx⟩
  choose cut hc using show ∀ b x, ∃ y, s.Rep y (fun i => P.cut b (r x i)) from by
    intro b x; obtain ⟨y,hy⟩ := h.closed (.cut b (.var false)) x x
    exact ⟨y,(rs y).congr hy⟩
  let : DistribMulAction E.M X :=
    { smul_zero m := equiv (op0 h) (fun _ _ => 0) (fun _ _ => s.zero) m 0 0
      smul_add := equiv (op_add h) (· + ·) (fun _ _ => (rs _).add (rs _)) }
  let := E.module X
  refine ⟨{
    E := E
    X := X
    I := I
    env := env
    pho := s
    atom := atom
    atom_rep := ha
    cut := cut
    cut_rep := ?_
    stone := h.stone
    one := fun m => equiv (op1 h) (fun _ _ => 1) (fun _ _ => s.one) m 0 0
    mul := equiv (op_mul h) (· * ·) (fun _ _ => (rs _).mul (rs _))
    cut_equivar := fun b m x => (equiv (ops h (.cut b (.var false))) (fun x _ => cut b x)
      (fun _ _ => hc _ _) m x x).symm
    atom_fixed := fun m t =>
      equiv (ops h (.atom t)) (fun _ _ => atom t) (fun _ _ => ha t) m 0 0
    compact := fun S => by rw [eq]; exact h.compact S
    price := fun k => by rw [eq,eq]; exact h.price k
  }⟩
  intro b x a he
  apply (hc b x).congr
  filter_upwards [((rs _).eq he).mp rfl] with _ e using congrArg (P.cut b) e

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe
