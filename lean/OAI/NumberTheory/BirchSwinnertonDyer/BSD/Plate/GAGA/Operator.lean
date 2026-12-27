module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cut.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Attach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BertiniOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolvent.Resolvent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# The vanishing argument for ratio actions and GAGA induction

We start with the last step of GAGA induction, abstracted to a countable-dimensional
space (the comparison defect) with linear operators for ratios of sections
with regular denominators. The only relation beyond normalization involves
a transverse pair of denominators, and only applies when the inner numerator
vanishes along the outer denominator.

Then we specialize the argument and give the inductive reduction of defect
vanishing. No cohomology here.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate


open BSD.Common Filter Function Module

namespace GAGA

variable {X : Sch ℂ} {L : LineBundle X} {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev cutOf (s : L.Section) : Cut X := ⟨L,s⟩

abbrev Regular (s : L.Section) : Prop := (cutOf s).Regular

abbrev Pair (c d : Cut X) : Prop := Cross (Cut.join c.single d.single)

/-- The required Bertini properties of a linear system. -/
structure Many {ι : Type} (f : ι → L.Section) : Prop where
  pencil (s : L.Section) (hs : Regular s) (t : L.Section) :
    ∀ᶠ a : ℂ in cofinite, Regular (t - a • s)
  avoid (c : Cut X) (hc : c.Regular) (d : Cut X) (hd : d.Regular) :
    ∃ s ∈ Submodule.span ℂ (Set.range f), Regular s ∧ Pair c (cutOf s) ∧ Pair d (cutOf s)
  through (ℓ : L.Section →ₗ[ℂ] ℂ) :
    ∃ s ∈ Submodule.span ℂ (Set.range f), Regular s ∧ ℓ s = 0


variable (X V)

/-- Normalized ratio operators satisfying the restricted product law. -/
structure RatioAction where
  op (c : Cut X) (hc : c.Regular) : c.L.Section →ₗ[ℂ] End ℂ V
  unit (c) (hc) (v) : op c hc c.s v = v
  law (c d) (hc : Cut.Regular c) (hd : Cut.Regular d) (h : Pair c d)
    {s : c.L.Section} {t u : d.L.Section} (e : c.Switch s t u) (v) :
    op c hc s (op d hd t v) = op d hd u v

variable {X V}

namespace RatioAction

variable (A : RatioAction X V)
variable {ι : Type} {f : ι → L.Section} {h k : L.Section}

def atReg (hh : Regular h) : L.Section →ₗ[ℂ] End ℂ V :=
  A.op (cutOf h) hh

lemma at_self (hh : Regular h) (v) : A.atReg hh h v = v :=
  A.unit _ _ _

lemma exchange (hh : Regular h) (hk : Regular k) (e : Pair (cutOf h) (cutOf k))
    (s : L.Section) (v) :
    A.atReg hh s (A.atReg hk h v) = A.atReg hk s v :=
  A.law _ _ hh hk e ((cutOf h).switch_section s) v

lemma bijective_pair (hh : Regular h) (hk : Regular k) (e : Pair (cutOf h) (cutOf k)) :
    Bijective (A.atReg hh k) :=
  ⟨LeftInverse.injective
    (show LeftInverse (A.atReg hk h) _ from
      fun v => (A.exchange hk hh e.swap h v).trans (A.at_self hh v)),
    fun v => ⟨_, (A.exchange hh hk e k v).trans (A.at_self hk v)⟩⟩

lemma bijective (many : Many f) (hh : Regular h) (hk : Regular k) :
    Bijective (A.atReg hh k) := by
  obtain ⟨a, -, ha, e, e'⟩ := many.avoid _ hh _ hk
  have eq : A.atReg hh k = (A.atReg ha k).comp (A.atReg hh a) :=
    LinearMap.ext fun v => (A.exchange ha hh e.swap k v).symm
  rw [eq]
  exact (A.bijective_pair ha hk e'.swap).comp (A.bijective_pair hh ha e)

lemma resolvent (many : Many f) (hh : Regular h) (s : L.Section) :
    ∀ᶠ a : ℂ in cofinite, Bijective (fun v => A.atReg hh s v - a • v) := by
  filter_upwards [many.pencil h hh s] with a ha
  have e : (fun v => A.atReg hh s v - a • v) = ⇑(A.atReg hh (s - a • h)) := by
    ext
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, A.at_self]
  rw [e]
  exact A.bijective many hh ha


abbrev squares (f : ι → L.Section) (i : ι × ι) : (L*L).Section :=
  (f i.1).mul (f i.2)

open scoped Cardinal

private theorem large : Uncountable ℂ := Complex.ofReal_injective.uncountable

attribute [local instance] large

variable (dim : Module.rank ℂ V ≤ ℵ₀)

include dim in
/-- Commutativity via the square system. -/
lemma commute (sq : Many (squares f)) (hh : Regular h) (s t : L.Section) (v : V) :
    A.atReg hh s (A.atReg hh t v) = A.atReg hh t (A.atReg hh s v) := by
  obtain ⟨d, mem, hd, e, -⟩ := sq.avoid _ hh _ hh
  have fst (p q : L.Section) (x) :
      A.atReg hh p (A.atReg hd (h.mul q) x) = A.atReg hd (p.mul q) x :=
    A.law _ _ hh hd e ((cutOf h).switch_mul p q) x
  have snd (p q : L.Section) (x) :
      A.atReg hh q (A.atReg hd (p.mul h) x) = A.atReg hd (p.mul q) x :=
    A.law _ _ hh hd e ((cutOf h).switch_mul' q p) x
  have inj : Injective (A.atReg hd (h.mul h)) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have kill : Submodule.span ℂ (Set.range (squares f)) ≤ ((A.atReg hd).flip x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      change A.atReg hd ((f i).mul (f j)) x = 0
      rw [← fst, ← snd h (f j), hx, map_zero, map_zero]
    rw [← A.at_self hd x]
    exact kill mem
  obtain ⟨x, rfl⟩ := Resolvent.surjective_of_injective dim _
    (A.resolvent sq hd _) inj v
  rw [snd h t, fst s t, fst s h, snd s t]

include dim A in
theorem subsingleton [Finite ι] (many : Many f) (sq : Many (squares f)) :
    Subsingleton V := by
  by_contra! hv
  obtain ⟨h, -, hh, -⟩ := many.through 0
  obtain ⟨v, hv, ℓ, he⟩ := Resolvent.exists_eigencharacter dim (A.atReg hh) f
    (fun i => A.resolvent many hh _) (A.commute dim sq hh)
  obtain ⟨s, mem, hs, hl⟩ := many.through ℓ
  exact hv ((A.bijective many hh hs).injective (by rw [map_zero, he s mem, hl, zero_smul]))

end RatioAction
end GAGA
end BSD.Plate
/-!
## Existence of suitable sections completes ratio vanishing
-/


namespace BSD.Plate

namespace GAGA

open BSD.Common

variable {X : QP ℂ} {n : ℕ}

private lemma many_of_separates (p : X.Proj) (d : X.Dim n) (pos : 0 < n)
    {L : LineBundle X.space} {ι : Type} [Finite ι] {f : ι → L.Section}
    (h : LineBundle.Separates f) :
    Many f where
  pencil _ hs := Bertini.cofinite_sub hs
  avoid _ hc _ hd := Bertini.simultaneous h.generated hc hd
  through := Bertini.kernel h (fun x => pos.trans_eq (d.rank x).symm)

open scoped Cardinal

theorem RatioAction.vanish {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : RatioAction X.space V)
    (dim : Module.rank ℂ V ≤ ℵ₀)
    (p : X.Proj) (d : X.Dim n) (pos : 0 < n) :
    Subsingleton V := by
  obtain ⟨L,h⟩ := X.qp.exists_veryAmple p
  obtain ⟨_,f,hf⟩ := h.exists_separates
  exact A.subsingleton dim (many_of_separates p d pos hf)
    (many_of_separates p d pos (hf.mul hf.generated))

end GAGA
end BSD.Plate
/-!
## GAGA induction in terms of defect spaces

This isolates the logic of descent in dimension and boundary size, and
the transport of ratio maps through isomorphisms of defects. The inputs
capture compatibilities we can check on the nose before deriving sections.
-/


namespace BSD.Plate

namespace GAGA

open BSD.Common CategoryTheory Function Boundary

structure Space where
  carrier : Type
  [add : AddCommGroup carrier]
  [mod : Module ℂ carrier]

instance : CoeSort Space Type := ⟨Space.carrier⟩
attribute [instance] Space.add Space.mod

/-- Write `V` for defect, depending on a log boundary `B`.
Enlarging the boundary gives maps on `V`. When we can add the cut
`c` to `B`, there is a kernel variant `K`. Ratios `s/c` induce
maps `mul` from `K` to `V` after adding `c`. Nest two ratios:
we can compose them when the inner numerator vanishes along the
outer denominator (`switch`). -/
structure Frame where
  V {X : QP ℂ} (B : Boundary X) : Space
  incl {X : QP ℂ} {B C : Boundary X} (h : C.MapsTo B (𝟙 X)) :
    V B →ₗ[ℂ] V C
  incl_id {X : QP ℂ} (B : Boundary X) (x) :
    incl (MapsTo.id B) x = x
  incl_comp {X : QP ℂ} {B C D : Boundary X}
    (h : C.MapsTo B (𝟙 X)) (i : D.MapsTo C (𝟙 X)) (x) :
    incl i (incl h x) = incl (i.comp h) x
  K {X : QP ℂ} {B : Boundary X} {c} (h : Attach c B) : Space
  k {X : QP ℂ} {B : Boundary X} {c} (h : Attach c B) : K h →ₗ[ℂ] V B
  mul {X : QP ℂ} {B : Boundary X} {c} (h : Attach c B) :
    c.L.Section →ₗ[ℂ] K h →ₗ[ℂ] V h.big
  enlarge {X : QP ℂ} {B : Boundary X} {c} (h : Attach c B) :
    Subsingleton (V h.trace) → Bijective (incl h.maps)
  kernel {X : QP ℂ} {B : Boundary X} {c} (h : Attach c B) :
    Subsingleton (V h.trace) → Bijective (k h)
  unit {X : QP ℂ} {B : Boundary X} {c} (h : Attach c B) (x) :
    mul h c.s x = incl h.maps (k h x)
  natural {X : QP ℂ} {B C : Boundary X} {c}
    (h : Attach c B) (i : Attach c C)
    (e : C.MapsTo B (𝟙 X)) (s x) :
    ∃ y, k i y = incl e (k h x) ∧ mul i s y = incl (i.maps_big h e) (mul h s x)
  switch {X : QP ℂ} {B : Boundary X} {c d}
    (i : Attach d B) (h : Attach c i.big)
    {s} {t u : d.L.Section} (e : c.Switch s t u) (x) :
    ∃ y, k h y = mul i t x ∧ mul h s y = incl h.maps (mul i u x)

namespace Frame

variable (F : Frame) {X : QP ℂ} {B C : Boundary X} {c d : Cut X.space}

/-- Hypothesis for induction step on ordinary forms:
GAGA holds on the traces of all cuts. -/
def Below (F : Frame) (X : QP ℂ) : Prop :=
  ∀ {B : Boundary X} {c} (h : Attach c B), Subsingleton (F.V h.trace)

section

variable (z : F.Below X)

/-- Operator on the base defect after transport. -/
def op (h : Attach c B) :
    c.L.Section →ₗ[ℂ] Module.End ℂ (F.V B) where
  toFun s :=
    (LinearEquiv.ofBijective _ (F.enlarge h (z h))).symm.toLinearMap.comp
      ((F.mul h s).comp
        (LinearEquiv.ofBijective _ (F.kernel h (z h))).symm.toLinearMap)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma op_eq (h : Attach c B) (s x) :
    F.incl h.maps (F.op z h s (F.k h x)) = F.mul h s x := by
  let l := LinearEquiv.ofBijective _ (F.kernel h (z h))
  let r := LinearEquiv.ofBijective _ (F.enlarge h (z h))
  change r (r.symm (F.mul h s (l.symm (l x)))) = _
  simp

lemma op_unit (h : Attach c B) (x) : F.op z h c.s x = x := by
  obtain ⟨x,rfl⟩ := (F.kernel h (z h)).surjective x
  apply (F.enlarge h (z h)).injective
  rw [op_eq, unit]

lemma op_natural (h : Attach c B) (i : Attach c C) (e : C.MapsTo B (𝟙 X)) (s x) :
    F.op z i s (F.incl e x) = F.incl e (F.op z h s x) := by
  obtain ⟨x,rfl⟩ := (F.kernel h (z h)).surjective x
  apply (F.enlarge i (z i)).injective
  obtain ⟨y,hy,hm⟩ := F.natural h i e s x
  rw [← hy,op_eq,hm,← F.op_eq z, incl_comp, incl_comp]

lemma op_switch (h : Attach c B) (i : Attach d B) (j : Attach c i.big)
    {s} {t u : d.L.Section} (e : c.Switch s t u) (x) :
    F.op z h s (F.op z i t x) = F.op z i u x := by
  obtain ⟨x,rfl⟩ := (F.kernel i (z i)).surjective x
  apply (F.enlarge i (z i)).injective
  rw [← F.op_natural z h j,op_eq,op_eq]
  obtain ⟨y,hy,hm⟩ := F.switch i j e x
  apply (F.enlarge j (z j)).injective
  rw [← hy, op_eq, hm]

abbrev bare (F : Frame) (X : QP ℂ) : Space := F.V (Boundary.none X)

def action : RatioAction X.space (F.bare X) where
  op _ hc := F.op z (Attach.bare hc)
  unit _ hc := F.op_unit z (Attach.bare hc)
  law _ _ hc hd h _ _ _ e :=
    F.op_switch z (Attach.bare hc) (Attach.bare hd) (Attach.pair h hd) e

end

lemma move (e : C.MapsTo B (𝟙 X)) (r : B.MapsTo C (𝟙 X))
    (s : Subsingleton (F.V B)) : Subsingleton (F.V C) :=
  ⟨fun x y => calc
    x = F.incl e (F.incl r x) := by rw [incl_comp]; exact (F.incl_id C _).symm
    _ = F.incl e (F.incl r y) := congrArg _ (s.elim _ _)
    _ = y := by rw [incl_comp]; exact F.incl_id C _⟩

/-- Add arbitrary boundaries once the bare case is known in a class stable
under cuts. -/
lemma extend (P : QP ℂ → Prop)
    (stable : ∀ {X : QP ℂ} {B : Boundary X} {c} (h : Attach c B), P X → P h.base)
    (bareOK : ∀ X, P X → Subsingleton (F.bare X))
    (B : Boundary X) (p : P X) : Subsingleton (F.V B) := by
  induction hn : Nat.card B.I using Nat.strong_induction_on generalizing X with
  | h n ih =>
    cases isEmpty_or_nonempty B.I with
    | inl hb =>
      exact F.move
        (MapsTo.iff.mpr fun _ _ => good_none _)
        (MapsTo.iff.mpr fun _ _ i => isEmptyElim i)
        (bareOK X p)
    | inr hb =>
      obtain ⟨D,h,l,r,lt⟩ := Attach.peel B hb.some
      rw [hn] at lt
      apply F.move l r
      have sd := ih _ lt D p rfl
      have st := ih _ lt h.trace (stable h p) rfl
      exact (F.enlarge h st).surjective.subsingleton

open scoped Cardinal

/-- Induction closes with just three inputs on the bare case:
countable dimension, comparison in dimension zero, and
descent of comparison from pure pieces. -/
theorem finish
    (rank : ∀ X : QP ℂ, X.Proj → Module.rank ℂ (F.bare X) ≤ ℵ₀)
    (zero : ∀ X : QP ℂ, X.Proj → X.Dim 0 → Subsingleton (F.bare X))
    (mix :
       (∀ X : QP ℂ, X.Proj → ∀ n, X.Dim n → Subsingleton (F.bare X)) →
       ∀ X : QP ℂ, X.Proj → Subsingleton (F.bare X))
    (p : X.Proj) (B : Boundary X) :
    Subsingleton (F.V B) := by
  refine F.extend QP.Proj (fun h => h.proj) (mix ?_) B p
  intro Y q n d
  induction n using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    by_cases z : n = 0
    · subst n; exact zero _ q d
    have below : F.Below Y := by
      intro C c h
      exact F.extend (fun X => X.Proj ∧ ∃ m < n, X.Dim m)
        (fun i ⟨proj,m,lt,dm⟩ => ⟨i.proj proj, m-1, by omega, i.dim dm⟩)
        (fun X ⟨proj,m,lt,dm⟩ => ih m lt X proj dm)
        h.trace ⟨h.proj q,n-1,by omega,h.dim d⟩
    exact (F.action below).vanish (rank Y q) q d (by omega)

end Frame
end GAGA
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
