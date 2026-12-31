module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Probe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Gather
public import OAI.Analysis.Langlands.WithBotToEReal
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic

/-!
# Probes in a directed pricing scene

Fix one supporting price sample (`Scene`), satisfying the rules of directed pricing.
We realize the abstract `ProbeData`: a raw family (`Trial`) has a common layout of ports,
small legs and scores, with one experiment per label. Price means directed price after
summing the entries across labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
variable {A B A' B' : Ports C} {I J L M : Type}

/-- One supporting price sample. -/
structure Scene (C : Ac.{0}) [Tensor C] (H : Type) [Zero H] (good : C → Prop)
    extends Price C H where
  law : toPrice.Law good

/-- Like `Allowed`, with external labels. -/
structure Legal (good : C → Prop) (A B : Ports C) {S : Type} (F : Format S I)
    (s : I → ℝ) (f : L → I → Mor A.obj B.obj) : Prop where
  source : A.Good good
  target : B.Good good
  scores : F.LocalSum s
  runs : ∀ l i, Runs A B (f l i)

namespace Legal

variable {S : Type} {F : Format S I} {G : Format S J} {s : I → ℝ} {t : J → ℝ}
variable {f : L → I → Mor A.obj B.obj}

theorem allowed (h : Legal good A B F s f) (l) : Allowed good A B F s (f l) :=
  ⟨h.source, h.target, h.scores, h.runs l⟩

theorem total [Finite L] (h : Legal good A B F s f) :
    Allowed good A B F s (fun i => ∑ᶠ l, f l i) :=
  ⟨h.source, h.target, h.scores, fun i => .finsum fun l => h.runs l i⟩

theorem pull (h : Legal good A B F s f) (g : M → L) :
    Legal good A B F s (fun l => f (g l)) :=
  ⟨h.source, h.target, h.scores, fun _ => h.runs _⟩

theorem push [Finite L] (h : Legal good A B F s f) (g : L → M) :
    Legal good A B F s (fun m i => gather g (fun l => f l i) m) :=
  ⟨h.source, h.target, h.scores, fun _ i => .finsum fun _ => h.runs _ i⟩

theorem tensor (h : Legal good A B F s f) {g} (k : Legal good A' B' G t g) :
    Legal good (A ⊗ₚ A') (B ⊗ₚ B') (F.prod G) (fun i => s i.1 + t i.2)
      (fun l i => f l i.1 ⊗ₐ g l i.2) :=
  ⟨h.source.pair k.source, h.target.pair k.target, h.scores.prod k.scores,
   fun _ _ => .tensor (h.runs ..) (k.runs ..)⟩

end Legal

/-- A trial is a labeled family of tensors for directed prices. -/
structure Trial (H : Type) (good : C → Prop) (L : Type) where
  A : Ports C
  B : Ports C
  {I : Type}
  [finite : Finite I]
  F : Format (H × ℝ) I
  s : I → ℝ
  f : L → I → Mor A.obj B.obj
  legal : Legal good A B F s f

attribute [instance] Trial.finite

namespace Trial

open CategoryTheory.Langlands

/-- Price after summing over labels. -/
def price [Zero H] (p : Scene C H good) (x : Trial H good L) : WithBot ℝ :=
  p.val x.A x.B x.F x.s (fun i => ∑ᶠ l, x.f l i)

abbrev pull (g : L → M) (x : Trial H good M) : Trial H good L :=
  ⟨_, _, _, _, _, x.legal.pull g⟩

abbrev push [Finite L] (g : L → M) (x : Trial H good L) : Trial H good M :=
  ⟨_, _, _, _, _, x.legal.push g⟩

abbrev mul (x y : Trial H good L) : Trial H good L :=
  ⟨_, _, _, _, _, x.legal.tensor y.legal⟩

abbrev one : Trial H good L where
  A := .one
  B := .one
  I := Unit
  F := .triv
  s := 0
  f := fun _ _ => aid _
  legal := ⟨fun i => i.elim, fun i => i.elim, .const 0, fun _ _ => .rewire (.refl _)⟩

/-- Isomorphism by rewiring and recoding. -/
structure Align (x y : Trial H good L) where
  a : IsoA x.A.obj y.A.obj
  b : IsoA x.B.obj y.B.obj
  input : Rewire x.A y.A a
  output : Rewire x.B y.B b
  e : x.I ≃ y.I
  eqAt : ∀ t i j, y.F.eqAt t (e i) (e j) ↔ x.F.eqAt t i j
  score : ∀ i, y.s (e i) = x.s i
  entry : ∀ l i, x.f l i ≫ₐ b.hom = a.hom ≫ₐ y.f l (e i)

namespace Align

variable {x y : Trial H good L}

theorem price_eq [Finite L] (h : Align x y) [Zero H] (p : Scene C H good) :
    price p x = price p y := by
  symm
  refine Eq.trans ?_ (p.law.rewire x.legal.total h.input.symm h.output)
  refine p.law.reindex (x.legal.total.rewire h.input.symm h.output) h.e h.eqAt h.score ?_
  intro i
  change _ = h.a.inv ≫ₐ _ ≫ₐ _
  simp [Mor.finsum_seq, Mor.seq_finsum, h.entry]

def refl (x : Trial H good L) : Align x x where
  a := .refl _
  b := .refl _
  input := .refl _
  output := .refl _
  e := .refl _
  eqAt _ _ _ := .rfl
  score _ := rfl
  entry _ _ := by simp [IsoA.refl]

def tensor {x' y'} (h : Align x y) (k : Align x' y') : Align (mul x x') (mul y y') where
  a := .tensor h.a k.a
  b := .tensor h.b k.b
  input := .tensor h.input k.input
  output := .tensor h.output k.output
  e := .prodCongr h.e k.e
  eqAt _ _ _ := and_congr (h.eqAt ..) (k.eqAt ..)
  score _ := congrArg₂ (· + ·) (h.score _) (k.score _)
  entry _ _ := by
    change _ ⊗ₐ _ ≫ₐ _ ⊗ₐ _ = _ ⊗ₐ _ ≫ₐ _ ⊗ₐ _
    rw [tMap_seq_tMap, tMap_seq_tMap, h.entry, k.entry]
    rfl

def unit (x : Trial H good L) : Align (mul one x) x where
  a := tLUnit _
  b := tLUnit _
  input := .lunit _
  output := .lunit _
  e := Equiv.uniqueProd x.I Unit
  eqAt _ _ _ := ⟨fun h => ⟨trivial, h⟩, And.right⟩
  score _ := (zero_add _).symm
  entry _ _ := tLUnit_nat _

def braid (x y : Trial H good L) : Align (mul x y) (mul y x) where
  a := tBraid _ _
  b := tBraid _ _
  input := .braid ..
  output := .braid ..
  e := Equiv.prodComm x.I y.I
  eqAt _ _ _ := and_comm
  score _ := add_comm ..
  entry _ _ := tBraid_nat ..

def assoc (x y z : Trial H good L) : Align (mul (mul x y) z) (mul x (mul y z)) where
  a := tAssoc ..
  b := tAssoc ..
  input := .assoc ..
  output := .assoc ..
  e := Equiv.prodAssoc x.I y.I z.I
  eqAt _ _ _ := and_assoc.symm
  score _ := (add_assoc ..).symm
  entry _ _ := tAssoc_nat ..

end Align

variable [Zero H] (p : Scene C H good)

private theorem adjoint [Finite L] [Finite M] (g : L → M) (x : Trial H good L)
    (y : Trial H good M) :
    price p (mul (push g x) y) = price p (mul x (pull g y)) := by
  unfold price
  apply congrArg (p.val _ _ _ _)
  funext i
  change (∑ᶠ m, gather g (fun l => x.f l i.1) m ⊗ₐ y.f m i.2) =
    ∑ᶠ l, x.f l i.1 ⊗ₐ y.f (g l) i.2
  simp_rw [gather, finsum_tMap]
  exact finsum_gather g (fun m l => x.f l i.1 ⊗ₐ y.f m i.2)

theorem unit_price (x : Trial H good Unit) :
    price p x = p.val x.A x.B x.F x.s (x.f ()) := by
  simp [price, finsum_eq_sum_of_fintype]


omit [Zero H] in
private theorem base_change [Finite I] [Finite J]
    {a : I → J} {b : I → L} {f : J → M} {g : L → M}
    (h : Cartesian a b f g) (x : Trial H good J) :
    pull g (push f x) = push b (pull a x) := by
  simp only [pull, push]
  congr 1
  funext l k
  symm
  let φ (i : {i // b i = l}) : {j // f j = g l} :=
    ⟨a i, (h.comm i).trans (congrArg g i.property)⟩
  unfold gather
  refine finsum_eq_of_bijective φ ?_ (fun _ => rfl)
  constructor
  · intro i i' hi
    obtain ⟨z, _, hz⟩ := h.lift _ _ (φ i).property
    exact Subtype.ext <| (hz _ ⟨rfl, i.property⟩).trans
      (hz _ ⟨congrArg Subtype.val hi.symm, i'.property⟩).symm
  · intro j
    obtain ⟨i, hi, _⟩ := h.lift _ _ j.property
    exact ⟨⟨i, hi.2⟩, Subtype.ext hi.1⟩

abbrev shift (x : Trial H good L) (c : ℝ) : Trial H good L :=
  ⟨x.A, x.B, x.F, fun i => x.s i + c, x.f,
   { x.legal with scores := x.legal.scores.add (.const c) }⟩

theorem price_shift [Finite L] (x : Trial H good L) (c : ℝ) :
    price p (x.shift c) = price p x + ↑c :=
  p.law.shift x.legal.total c

end Trial


namespace Scene

open Analysis.Langlands

variable [Zero H] (p : Scene C H good)

/-- Probe data from this pricing scene. -/
@[no_expose]
def data : ProbeData where
  Fam L _ := Trial H good L
  price x := wExtend (Trial.price p x)
  one := .one
  mul := Trial.mul
  pull := Trial.pull
  push := Trial.push
  price_one_mul x := congrArg _ ((Trial.Align.unit x).price_eq p)
  price_comm x y := congrArg _ ((Trial.Align.braid x y).price_eq p)
  price_assoc x y z := congrArg _ ((Trial.Align.assoc x y z).price_eq p)
  pair_comm x y z := congrArg _ (((Trial.Align.braid x y).tensor (.refl z)).price_eq p)
  pair_assoc x y z w :=
    congrArg _ (((Trial.Align.assoc x y z).tensor (.refl w)).price_eq p)
  adjoint f x y := congrArg _ (Trial.adjoint p f x y)
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_one _ := rfl
  pull_mul _ _ _ := rfl
  base_change := Trial.base_change
  price_empty x := by
    have : (fun i => ∑ᶠ l, x.f l i) = 0 := funext fun _ => finsum_of_isEmpty _
    rw [Trial.price, this, p.law.zero x.legal.source x.legal.target x.legal.scores,
      wExtend_bot]
  price_unit_one := congrArg wExtend ((Trial.unit_price p .one).trans p.law.unit)
  price_unit_mul x y := by
    rw [Trial.unit_price, Trial.unit_price, Trial.unit_price, ← wExtend_add]
    exact congrArg _ (p.law.tensor (x.legal.allowed ()) (y.legal.allowed ()))
  price_real r := by
    refine ⟨Trial.one.shift r, ?_⟩
    have h : Trial.price (L := Unit) p .one = 0 := (Trial.unit_price p .one).trans p.law.unit
    rw [Trial.price_shift, h, zero_add, wExtend_coe]

variable [Finite L] [Finite M]

/-- Interpret a trial as a probe. -/
@[no_expose]
def ofTrial (x : Trial H good L) : Probe p.data L := Probe.atom x

theorem price_ofTrial (x) : (p.ofTrial (L := L) x).price = wExtend (Trial.price p x) :=
  Probe.price_atom (D := p.data) x

theorem ofTrial_mul (x y : Trial H good L) :
    p.ofTrial (x.mul y) = p.ofTrial x * p.ofTrial y :=
  (Probe.atom_mul_atom (D := p.data) x y).symm

theorem ofTrial_one : p.ofTrial (L := L) .one = 1 :=
  Probe.atom_one (D := p.data)

theorem ofTrial_pull (f : L → M) (x) : p.ofTrial (.pull f x) = (p.ofTrial x).pull f :=
  (Probe.pull_atom (D := p.data) f x).symm

theorem ofTrial_push (f : L → M) (x) : p.ofTrial (.push f x) = (p.ofTrial x).push f :=
  (Probe.push_atom (D := p.data) f x).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem le_iff {x y : Probe p.data L} :
    x ≤ y ↔ ∀ z, (x * p.ofTrial z).price ≤ (y * p.ofTrial z).price := by
  simp only [ofTrial, Probe.price_mul_atom]
  exact Probe.le_iff

theorem probe_ext {x y : Probe p.data L}
    (h : ∀ z, (x * p.ofTrial z).price = (y * p.ofTrial z).price) : x = y :=
  le_antisymm ((p.le_iff).mpr fun z => (h z).le) ((p.le_iff).mpr fun z => (h z).ge)

theorem ofTrial_align {x y : Trial H good L} (h : Trial.Align x y) :
    p.ofTrial x = p.ofTrial y := by
  refine p.probe_ext fun z => ?_
  rw [← ofTrial_mul, ← ofTrial_mul, price_ofTrial, price_ofTrial,
    (h.tensor (.refl z)).price_eq p]

theorem iSup_trials (x : Probe p.data L) :
    (⨆ y : {y // p.ofTrial y ≤ x}, p.ofTrial y.val) = x :=
  Probe.iSup_atoms x

@[elab_as_elim]
theorem induction {motive : Probe p.data L → Prop} (x : Probe p.data L)
    (trial : ∀ y, motive (p.ofTrial y))
    (iSup : ∀ {ι : Type 1} (f : ι → Probe p.data L),
      (∀ i, motive (f i)) → motive (⨆ i, f i)) : motive x :=
  Probe.induction x trial iSup

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
