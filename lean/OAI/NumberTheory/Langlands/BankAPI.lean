module

public import OAI.NumberTheory.Langlands.Probe.Net
public import OAI.NumberTheory.Langlands.Fock.Basic
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.Price.Integral

/-!
# API: simultaneous boundary of a probe net

For width in P4. A `Port U P C` represents the boundary:
a delayed price on C and a reading operation, real charges of P
to real charges of the BUP category.

`m.port U P s` is assigned to each net m, ultrafilter U,
base complete price P and set of lanes s. The API specifies
properties of these choices. It includes pair operations:
projection (adding a lane s → s+i) to a passive net,
and products over disjoint lane sets. For price behavior of
a **functor** at the boundary, we assume given a compatible
functor after BUP on (homotopy) categories; no higher coherence
needed.

Notation:
* `p.K`, `p.price`, `p.log`
* `p.anchor X : p.K.pre.Obj`, constant family
* `p.Valid`, `p.Begins`, `p.Projects q f`, `p.Tensors q r g F`
* `[BankAPI] [U.CI]`: `m.valid`, `m.begins`, `h.projects`, `h.tensors`
* separate general BUP properties: `[BUP.Law] [U.CI]` and `p.matchesSeries`.

These are internal specs for passage to the boundary, not specifying
all details (e.g. the numerical limits).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open Price DG CategoryTheory Fock

variable {α : Type}

section

lemma Step.first (i : α) : Step ∅ i {i} := ⟨by simp,fun _ => by simp⟩

lemma Step.first_eq {i : α} {t} (e : Step ∅ i t) : t = {i} :=
  Finset.ext fun j => (e.mem j).trans (by simp)

lemma Step.exchange {i j : α} {s t u} (p : Step s j t) (e : Step t i u) :
    ∃ v, Step s i v ∧ Step v j u := by
  have ne : i ≠ j := fun h => e.notMem (h.symm ▸ p.here)
  obtain ⟨v,q⟩ := Step.exists_of_mem (e.subset p.here)
  obtain ⟨_,r,k⟩ := e.square q ne
  obtain rfl := p.unique k
  exact ⟨_,r,q⟩

end

namespace Net

section Types

variable (C D E : Finset α → DGCat.{0})
  [∀ s, Stable (C s)] [∀ t, Stable (D t)] [∀ u, Stable (E u)]

abbrev AddFun (i : α) :=
  ∀ {s t}, Step s i t → ((C s).triCat ⥤ (D t).triCat)

abbrev MulFun :=
  ∀ {s t u}, Cut s t u → ((C s).triCat ⥤ (D t).triCat ⥤ (E u).triCat)

end Types

variable {L : α → Dial} {C D E : Finset α → DGCat.{0}}
  [∀ s, Stable (C s)] [∀ t, Stable (D t)] [∀ u, Stable (E u)]
  (m : Net L C) (n : Net L D) (o : Net L E)
  (P : Val (C ∅)) (Q : Val (D ∅)) (R : Val (E ∅))

/-- `m.Projector n P Q i f` says that f adds lane i as display. -/
structure Projector (i : α) (f : AddFun C D i) : Prop where
  enhances {s t} (e : Step s i t) : Enhances (f e)
  square {s s' t t' j} (e : Step s i t) (e' : Step s' i t')
      (p : Step s j s') (q : Step t j t') :
    (m.edge p).Square (n.edge q) (f e) (f e')
  base : P.1.Display ((n.edge (Step.first i)).run Q Complex.I).1 (f (Step.first i))

/-- `m.Tensor n o P Q R F` says F multiplies on disjoint lanes. -/
structure Tensor (F : MulFun C D E) : Prop where
  left {s t u} (e : Cut s t u) (Y) : Enhances ((F e).flip.obj Y)
  right {s t u} (e : Cut s t u) (X) : Enhances ((F e).obj X)
  left_square {s s' t u u' i} (e : Cut s t u) (e' : Cut s' t u')
      (p : Step s i s') (q : Step u i u') (Y) :
    (m.edge p).Square (o.edge q) ((F e).flip.obj Y) ((F e').flip.obj Y)
  right_square {s t t' u u' i} (e : Cut s t u) (e' : Cut s t' u')
      (p : Step t i t') (q : Step u i u') (X) :
    (n.edge p).Square (o.edge q) ((F e).obj X) ((F e').obj X)
  base : P.1.Product Q.1 R.1 (F (.lunit ∅))

end Net
end OAI.NumberTheory.Langlands.Probe


namespace OAI.NumberTheory.Langlands

open DG Price CategoryTheory

namespace Price

variable {A : TriCat}

/-- Price with real charge. -/
def Passive (P : Price A) : Prop := ∀ X, (P.Z X).im = 0

/-- A real reading with given bound. -/
structure Reading (P : Price A) (W : A → ℝ) (k : ℝ) : Prop where
  charge : IsCharge W
  nonneg : 0 ≤ k
  bound (X) : |W X| ≤ k * P.mass X

/-- The centered heart band. -/
def Center (P : Price A) (X : A) : Prop := P.Ioc (-(1/2)) (-(1/2)+1) X

/-- Readings multiply by real charge of first (typically passive) input. -/
def ScalesRight {B D : TriCat} (P : Price A) (F : A ⥤ B ⥤ D)
    (W : B → ℝ) (V : D → ℝ) : Prop :=
  ∀ X Y, V ((F.obj X).obj Y) = (P.Z X).re * W Y

end Price

namespace Probe

variable {I : Type}

def portSeries (U : UFrame I) {C : DGCat.{0}} [Stable C] (d : DelayedPrice C.triCat) :
    BUP.Series U (fun _ => C) :=
  ⟨fun _ => d,_,Filter.Eventually.of_forall (fun _ => le_refl d.K)⟩

/-- A boundary construction from P. -/
structure Port (U : UFrame I) {A : TriCat} (P : Price A)
    (C : DGCat.{0}) [Stable C] where
  delay : DelayedPrice C.triCat
  lift : (A → ℝ) →ₗ[ℝ] ((BUP.ofSeries (portSeries U delay)).cat.triCat → ℝ)

namespace Port

variable {U : UFrame I} {A B T : TriCat} {P : Price A} {Q : Price B} {R : Price T}
  {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]
  (p : Port U P C) (q : Port U Q D) (r : Port U R E)

def series := portSeries U p.delay

def K := BUP.ofSeries p.series

lemma matchesSeries : p.K.Matches p.series := BUP.matches_ofSeries _

abbrev price := p.K.price p.series

abbrev log : (A → ℝ) →ₗ[ℝ] (p.K.cat.triCat → ℝ) := p.lift

def anchor (X : C.triCat) : p.K.pre.Obj :=
  ⟨fun _ => X, by
    obtain ⟨a,b,h⟩ := p.delay.base.bounded X
    exact ⟨⟨a,b,Filter.Eventually.of_forall (fun _ => h)⟩,
      _,Filter.Eventually.of_forall (fun _ => le_refl (p.delay.mass X))⟩⟩

structure Valid : Prop where
  reading {W k} : P.Reading W k → p.price.Reading (p.log W) k
  passive : P.Passive → p.price.Passive
  integral : P.Passive → p.price.IsIntegral

/-- Constant-family image. -/
def IsDiag (F : C.triCat ⥤ p.K.cat.triCat) : Prop :=
  ∀ X, Nonempty (F.obj X ≅ p.K.ob (p.anchor X))

/-- On objects, image computed on representatives. -/
def IsMap (f : C.triCat ⥤ D.triCat) (F : p.K.cat.triCat ⥤ q.K.cat.triCat) : Prop :=
  ∀ (x : p.K.pre.Obj) (h : q.K.Bulk (fun i => f.obj (x.1 i))),
    Nonempty (F.obj (p.K.ob x) ≅ q.K.ob ⟨_,h⟩)

def IsMap₂ (f : C.triCat ⥤ D.triCat ⥤ E.triCat)
    (F : p.K.cat.triCat ⥤ q.K.cat.triCat ⥤ r.K.cat.triCat) : Prop :=
  ∀ (x : p.K.pre.Obj) (y : q.K.pre.Obj)
    (h : r.K.Bulk (fun i => (f.obj (x.1 i)).obj (y.1 i))),
    Nonempty ((F.obj (p.K.ob x)).obj (q.K.ob y) ≅ r.K.ob ⟨_,h⟩)

structure Begins {P : Price C.triCat} (p : Port U P C) : Prop where
  display {F} : p.IsDiag F → TriCat.Exact F → P.Display p.price F
  log_eq {W k} : P.Reading W k → ∀ X, p.log W (p.K.ob (p.anchor X)) = W X

structure Projects (f : C.triCat ⥤ D.triCat) : Prop where
  bulk {x} : p.K.Bulk x → q.K.Bulk (fun i => f.obj (x i))
  neg {x} : p.K.Bulk x → p.K.Neg x → q.K.Neg (fun i => f.obj (x i))
  real {F} : p.IsMap q f F → ∀ X, (q.price.Z (F.obj X)).re = (p.price.Z X).re
  center {F} : p.IsMap q f F → ∀ ⦃X⦄, p.price.Center X → q.price.Center (F.obj X)

structure Tensors (g : A ⥤ B ⥤ T) (f : C.triCat ⥤ D.triCat ⥤ E.triCat) : Prop where
  bulk {x y} : p.K.Bulk x → q.K.Bulk y →
    r.K.Bulk (fun i => (f.obj (x i)).obj (y i))
  neg {x y} : p.K.Bulk x → q.K.Bulk y → p.K.Neg x ∨ q.K.Neg y →
    r.K.Neg (fun i => (f.obj (x i)).obj (y i))
  product {F} : p.IsMap₂ q r f F → (∀ Y, TriCat.Exact (F.flip.obj Y)) →
    (∀ X, TriCat.Exact (F.obj X)) → p.price.Product q.price r.price F
  scales {F W V k k'} : P.Passive → p.IsMap₂ q r f F →
    Q.Reading W k → R.Reading V k' →
    P.ScalesRight g W V →
    p.price.ScalesRight F (q.log W) (r.log V)

end Port

open Fock

/-- Bank choice for fixed U and lane assignment. -/
structure Harbor (U : UFrame I) {α : Type} (L : α → Dial) where
  port {C} [∀ s, Stable (C s)] (m : Net L C) (P : Val (C ∅)) (s) : Port U P.1 (C s)

variable {α : Type} {L : α → Dial} {U : UFrame I}

structure Harbor.Law (H : Harbor U L) : Prop where
  valid {C} [∀ s, Stable (C s)] (m : Net L C) (P s) : (H.port m P s).Valid
  begins {C} [∀ s, Stable (C s)] (m : Net L C) (P) : (H.port m P ∅).Begins
  projects {C D} [∀ s, Stable (C s)] [∀ s, Stable (D s)]
    {m : Net L C} {n : Net L D} {P Q i f s t} :
    m.Projector n P Q i f → Q.1.Passive → ∀ e : Step s i t,
    (H.port m P s).Projects (H.port n Q t) (f e)
  tensors {C D E} [∀ s, Stable (C s)] [∀ s, Stable (D s)] [∀ s, Stable (E s)]
    {m : Net L C} {n : Net L D} {o : Net L E} {P Q R F s t u} :
    m.Tensor n o P Q R F → ∀ e : Cut s t u,
    (H.port m P s).Tensors (H.port n Q t) (H.port o R u) (F (.lunit ∅)) (F e)

class BankAPI : Prop where
  exists_harbor {I : Type} (U : UFrame I) [U.CI] {α : Type} (L : α → Dial) :
    ∃ H : Harbor U L, H.Law

instance Harbor.nonempty : Nonempty (Harbor U L) :=
  ⟨⟨fun m P s => ⟨(m.price P s (fun _ => Complex.I)).1.delay,0⟩⟩⟩

end Probe
end OAI.NumberTheory.Langlands

end
end

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open DG Fock

variable {I α : Type}

def harbor (U : UFrame I) (L : α → Dial) : Harbor U L :=
  Classical.epsilon Harbor.Law


lemma harbor_law [BankAPI] (U : UFrame I) [U.CI] (L : α → Dial) : (harbor U L).Law :=
  Classical.epsilon_spec (BankAPI.exists_harbor U L)

namespace Net

variable {L : α → Dial} {C D E : Finset α → DGCat.{0}}
  [∀ s, Stable (C s)] [∀ s, Stable (D s)] [∀ s, Stable (E s)]

abbrev port (m : Net L C) (U : UFrame I) (P : Val (C ∅)) (s) :=
  (harbor U L).port m P s

variable [BankAPI]

lemma valid (m : Net L C) (U : UFrame I) [U.CI] (P s) : (m.port U P s).Valid :=
  (harbor_law U L).valid ..

lemma begins (m : Net L C) (U : UFrame I) [U.CI] (P) : (m.port U P ∅).Begins :=
  (harbor_law U L).begins ..

variable {m : Net L C} {n : Net L D} {o : Net L E}

lemma Projector.projects {P Q i f s t} (h : m.Projector n P Q i f)
    (U : UFrame I) [U.CI] (ps : Q.1.Passive) (e : Step s i t) :
    (m.port U P s).Projects (n.port U Q t) (f e) :=
  (harbor_law U L).projects h ps e

lemma Tensor.tensors {P Q R F s t u} (h : m.Tensor n o P Q R F)
    (U : UFrame I) [U.CI] (e : Cut s t u) :
    (m.port U P s).Tensors (n.port U Q t) (o.port U R u) (F (.lunit ∅)) (F e) :=
  (harbor_law U L).tensors h e

end Net
end OAI.NumberTheory.Langlands.Probe
