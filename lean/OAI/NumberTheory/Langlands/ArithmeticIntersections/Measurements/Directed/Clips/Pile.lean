module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Cipher
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# A wire with summands

Score = size shift *up* on the summand. Adds on input; subtracts on output.
Throughout use color 1 (effective flags on the nose).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}

variable {p : Price C H}

section
variable {I : Type} {X : I → C}

/-- Criterion on direct sums and scores to interoperate with pricing. -/
structure Fits (p : Price C H) (good : C → Prop) (P : BiproData X) (s : I → ℝ) : Prop where
  blocks : ∀ i, good (X i)
  obj : good P.obj
  incl : ∀ i, p.size 1 1 (P.incl i) ≤ ↑(-s i)
  proj : ∀ i, p.size 1 1 (P.proj i) ≤ ↑(s i)

variable (P Q : BiproData X)

/-- From summand i to summand i. -/
def select (i : I) : Mor P.obj Q.obj := P.proj i ≫ₐ Q.incl i

/-- Identify two direct sums, summand by summand. -/
def carry [Finite I] : IsoA P.obj Q.obj := P.iso.trans Q.iso.symm

variable [Finite I]

omit [Tensor C] in
theorem select_carry_inv (i : I) :
    select P Q i ≫ₐ (carry P Q).inv = select P P i := by
  have e : Q.incl i ≫ₐ (carry P Q).inv = P.incl i := by
    change _ ≫ₐ Q.iso.hom ≫ₐ P.iso.inv = _
    rw [← Mor.seq_assoc, Q.incl_iso_hom, P.incl_iso_inv]
  unfold select
  rw [Mor.seq_assoc,e]

omit [Tensor C] in
theorem carry_select (i : I) :
    (carry P Q).hom ≫ₐ select Q P i = select P P i := by
  have e : (carry P Q).hom ≫ₐ Q.proj i = P.proj i := by
    change (P.iso.hom ≫ₐ Q.iso.inv) ≫ₐ _ = _
    rw [Mor.seq_assoc, Q.iso_inv_proj, P.iso_hom_proj]
  unfold select
  rw [← Mor.seq_assoc,e]

-- standalone tiny consequence, to derive the block bounds
private theorem size_seq (hp : p.Law good) {x y z : C}
    (a : good x) (b : good y) (c : good z) (f : Mor x y) (g : Mor y z) :
    p.size 1 1 (f ≫ₐ g) ≤ p.size 1 1 f + p.size 1 1 g := by
  have hf := Allowed.trivial (H × ℝ)
    (.leaf (t := 0) (c := 1) a) (.leaf (c := 1) b) (Runs.instant .leaf .leaf f)
  have hg := Allowed.trivial (H × ℝ)
    (.leaf (t := 0) (c := 1) b) (.leaf (c := 1) c) (Runs.instant .leaf .leaf g)
  refine le_trans ?_ (hp.seq hf hg)
  exact (hp.reindex (hf.seq hg) (Equiv.punitProd Unit)
    (by simp) (by simp) (fun _ => rfl)).le

theorem block_signal (hp : p.Law good) {s}
    (h : Fits p good P 0) (k : Fits p good Q s) :
    Signal p good 1 1 s (select P Q) (select Q P) where
  source := h.obj
  target := k.obj
  read i :=
    (size_seq hp h.obj (h.blocks i) k.obj ..).trans
      ((add_le_add (h.proj i) (k.incl i)).trans (by simp))
  write i :=
    (size_seq hp k.obj (k.blocks i) h.obj ..).trans
      ((add_le_add (k.proj i) (h.incl i)).trans (by simp))
  total := by
    let := Fintype.ofFinite I
    rw [finsum_eq_sum_of_fintype]
    refine Eq.trans (Finset.sum_congr rfl ?_) Q.total
    intro i _
    unfold select
    rw [Mor.seq_assoc, ← Mor.seq_assoc (P.incl _), P.diag, Mor.aid_seq]

end

/-- Layout of a bank of wires and their tags. -/
structure Bank where
  shape : Shape
  tag : shape.pos → Type
  finite : ∀ i, Finite (tag i)

attribute [instance] Bank.finite

namespace Bank

variable (A : Bank)
abbrev pos := A.shape.pos
abbrev labels := ∀ i, A.tag i
abbrev Weights := ∀ i, A.tag i → ℝ
abbrev Cells (X : Type) := ∀ i, A.tag i → X
abbrev ports {X : Type} (x : A.pos → X) (r : A.pos → ℝ) : Ports X :=
  ⟨A.shape, x, r, 1⟩
abbrev sites {S : Type} (r : A.pos → S) : Format S A.labels := pins A.tag r
abbrev pinsAt (H : Type) [Zero H] (r : A.pos → ℝ) : Format (H × ℝ) A.labels :=
  A.sites fun i => (0,r i)
def score (s : A.Weights) (j : A.labels) : ℝ := ∑ i, s i (j i)
end Bank

variable {A B : Bank}

abbrev Mask (A : Bank) (x : A.pos → C) :=
  ∀ i, A.tag i → Mor (x i) (x i)

abbrev Piles (A : Bank) (X : A.Cells C) := ∀ i, BiproData (X i)

variable {X : A.Cells C} {Y : B.Cells C}

namespace Piles
variable (P Q : Piles A X)

abbrev wire (i) := (P i).obj
abbrev ports := A.ports P.wire
abbrev obj := A.shape.eval P.wire
def base : Mask A P.wire := fun i => select (P i) (P i)

abbrev moving (j : A.labels) : Mor P.obj Q.obj :=
  A.shape.map fun i => select (P i) (Q i) (j i)
abbrev iso : IsoA P.obj Q.obj := A.shape.iso fun i => carry (P i) (Q i)

abbrev Fitting (p : Price C H) (good : C → Prop) (P : Piles A X) (s : A.Weights) :=
  ∀ i, Fits p good (P i) (s i)

theorem cipher (hp : p.Law good) {s} (h : Fitting p good P 0) (k : Fitting p good Q s)
    (r : A.pos → ℝ) :
    Cipher p good (P.ports r) (Q.ports r) (A.pinsAt H r) (A.score s) (P.moving Q) (Q.moving P) :=
  signals hp r fun i => block_signal (P i) (Q i) hp (h i) (k i)

theorem into (j) : P.moving Q j ≫ₐ (P.iso Q).inv = P.moving P j := by
  simp only [moving, iso, Shape.iso, ← Shape.map_seq, select_carry_inv]

theorem out (j) : (P.iso Q).hom ≫ₐ Q.moving P j = P.moving P j := by
  simp only [moving, iso, Shape.iso, ← Shape.map_seq, carry_select]

theorem forward (r : A.pos → ℝ) :
    Runs (P.ports r) (Q.ports r) (P.iso Q).hom :=
  Runs.shape _ _ _ le_rfl

theorem reverse (r : A.pos → ℝ) :
    Runs (Q.ports r) (P.ports r) (P.iso Q).inv :=
  Runs.shape _ _ _ le_rfl
end Piles

variable {L : Type} {x : A.pos → C} {y : B.pos → C}

namespace Bank

abbrev Rows (A B : Bank) (L : Type) := A.labels × L × B.labels

def charge (A B : Bank) (u : A.Weights) (v : B.Weights) (s : L → ℝ)
    (i : Rows A B L) : ℝ :=
  A.score u i.1 + (s i.2.1 + -B.score v i.2.2)

end Bank

def stamp (a : Mask A x) (b : Mask B y)
    (f : L → Mor (A.shape.eval x) (B.shape.eval y)) (i : Bank.Rows A B L) :
    Mor (A.shape.eval x) (B.shape.eval y) :=
  A.shape.map (fun j => a j (i.1 j)) ≫ₐ f i.2.1 ≫ₐ B.shape.map (fun j => b j (i.2.2 j))

/-- Price with additional summand scores using labels and projectors. -/
def boosted (p : Price C H) (a : Mask A x) (b : Mask B y)
    (r : A.pos → ℝ) (t : B.pos → ℝ) (u : A.Weights) (v : B.Weights)
    [Finite L] (F : Format (H × ℝ) L) (s : L → ℝ)
    (f : L → Mor (A.shape.eval x) (B.shape.eval y)) : WithBot ℝ :=
  p.val (A.ports x r) (B.ports y t)
    ((A.pinsAt H r).prod (F.prod (B.pinsAt H t)))
    (A.charge B u v s) (stamp a b f)

variable (P : Piles A X) (Q : Piles B Y) (R : Piles A X) (T : Piles B Y)

def switch (f : L → Mor P.obj Q.obj) (l : L) : Mor R.obj T.obj :=
  (P.iso R).inv ≫ₐ f l ≫ₐ (Q.iso T).hom

variable {r : A.pos → ℝ} {t : B.pos → ℝ} {f : L → Mor P.obj Q.obj}

theorem switch_runs (i) :
    Runs (R.ports r) (T.ports t) (switch P Q R T f i) ↔
      Runs (P.ports r) (Q.ports t) (f i) := by
  refine ⟨fun h => ?_, fun h => (P.reverse R r).seq (h.seq (Q.forward T t))⟩
  have e := (P.forward R r).seq (h.seq (Q.reverse T t))
  simpa [switch] using e

variable {F : Format (H × ℝ) L} {s : L → ℝ} {u : A.Weights} {v : B.Weights}

omit [Zero H] in
theorem allowed_switch
    (i : R.Fitting p good u) (j : T.Fitting p good v)
    (hf : Allowed good (P.ports r) (Q.ports t) F s f) :
    Allowed good (R.ports r) (T.ports t) F s (switch P Q R T f) :=
  ⟨fun a => (i a).obj, fun b => (j b).obj, hf.scores,
    fun l => (switch_runs ..).2 (hf.runs l)⟩

/-- Equivalence of summand scores with literal change of wire data.
`P,Q` unshifted piles on the input/output summands; `R,T` with scores `u,v`
(shift *up*, i.e. the "additional score" at an output is minus the shift). -/
theorem boosted_eq [Finite L] (hp : p.Law good)
    (h : P.Fitting p good 0) (k : Q.Fitting p good 0)
    (i : R.Fitting p good u) (j : T.Fitting p good v)
    (hf : Allowed good (P.ports r) (Q.ports t) F s f) :
    boosted p P.base Q.base r t u v F s f =
      p.val (R.ports r) (T.ports t) F s (switch P Q R T f) := by
  unfold boosted
  have expand : stamp P.base Q.base f = fun z =>
      P.moving R z.1 ≫ₐ switch P Q R T f z.2.1 ≫ₐ T.moving Q z.2.2 := by
    funext z
    rw [switch, Mor.seq_assoc, Mor.seq_assoc, Q.out, ← Mor.seq_assoc, P.into]
    rfl
  rw [expand]
  exact Cipher.dictionary hp (P.cipher R hp h i _) (Q.cipher T hp k j _)
    (allowed_switch _ _ _ _ i j hf)

theorem boosted_zero [Finite L] (hp : p.Law good)
    (h : P.Fitting p good 0) (k : Q.Fitting p good 0)
    (hf : Allowed good (P.ports r) (Q.ports t) F s f) :
    boosted p P.base Q.base r t 0 0 F s f =
      p.val (P.ports r) (Q.ports t) F s f :=
  Cipher.dictionary hp (P.cipher P hp h h _) (Q.cipher Q hp k k _) hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips
