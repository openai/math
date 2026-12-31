module

public import OAI.NumberTheory.Langlands.Ctx.Context
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
public import OAI.NumberTheory.Langlands.Profile.Rectangle
public import OAI.NumberTheory.Langlands.Degree.Capacity

/-!
# Intersections of diagonal conditions

Statements of `transfer:volume` and placement calculus. `VolumeTheorem` is the whole
proposition. `vol A f g` is rank with edge profiles f and prior profiles g on the
tapes provided by A (widths must be nonnegative). `vol A f 0` has no priors.
All volumes here are normalized by product of tape multipliers. The manuscript's
formula V = H(K ∩ M, w) follows by using `capacity` and `unrestricted`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume

open Ctx Classical Finset
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
variable {x y : Ctx R.Bundle} {ι : Type}

/-- One choice of tape and width. -/
structure Slot (s : Sample P G) (m : ℝ) where
  k : KernelSource R G
  good : k.Good s m
  w : ℝ
  nonneg : 0 ≤ w

abbrev Slot.leaf (a : Slot s m) : Ctx R.Bundle :=
  .leaf (a.k.T a.w)

/-- A slot placed in the tensor context. -/
structure Seat (s : Sample P G) (m : ℝ) (x : Ctx R.Bundle) where
  a : Slot s m
  e : a.leaf.Emb x

def Seat.pos (p : Seat s m x) : x.pos := p.e ()

lemma Seat.lab (p : Seat s m x) : x.lab p.pos = p.a.k.T p.a.w :=
  p.e.lab ()

lemma Seat.ext {p q : Seat s m x} (ha : p.a = q.a) (he : p.pos = q.pos) : p = q := by
  cases p; cases q; cases ha
  congr
  exact Emb.ext (by rintro ⟨⟩; exact he)

/-- A placement matching the slot assignment on the nose, bijective on positions. -/
structure Whole (p : ι → Seat s m x) (A : ι → Slot s m) : Prop where
  slot : ∀ i, (p i).a = A i
  bij : Function.Bijective fun i => (p i).pos

lemma place_on (A : ι → Slot s m) (e : ι ≃ x.pos)
    (he : ∀ i, x.lab (e i) = (A i).k.T (A i).w) :
    ∃ p : ι → Seat s m x, Whole p A ∧ ∀ i, (p i).pos = e i :=
  ⟨fun i => ⟨A i, ⟨fun _ => e i, fun _ _ _ => rfl, fun _ => he i⟩⟩,
    ⟨fun _ => rfl, e.bijective⟩, fun _ => rfl⟩

private lemma exists_shape (n : ℕ) : ∃ s : Shape, Fintype.card s.pos = n := by
  induction n with
  | zero => exact ⟨.one, Fintype.card_eq_zero_iff.mpr ⟨fun i => i.elim⟩⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s.pair .leaf, ?_⟩
    rw [← hs]
    convert Fintype.card_sum (α := s.pos) (β := Unit) using 1
    simp

lemma place [Fintype ι] (A : ι → Slot s m) :
    ∃ x : Ctx R.Bundle, ∃ p : ι → Seat s m x, Whole p A := by
  obtain ⟨t,h⟩ := exists_shape (Fintype.card ι)
  let e := Fintype.equivOfCardEq h.symm
  let y : Ctx R.Bundle := ⟨t, fun j => (A (e.symm j)).k.T (A (e.symm j)).w⟩
  obtain ⟨p,hp,_⟩ := place_on (x := y) A e (by simp [y])
  exact ⟨_,p,hp⟩

def Seat.map (p : Seat s m x) (e : x.Emb y) : Seat s m y := ⟨p.a,p.e.trans e⟩

lemma Whole.iso {A : ι → Slot s m} {p : ι → Seat s m x} (hp : Whole p A)
    {q : ι → Seat s m y} (hq : Whole q A) :
    ∃ e : x.Iso y, ∀ i, (p i).map e.emb = q i := by
  let i := Equiv.ofBijective _ hp.bij
  let j := Equiv.ofBijective _ hq.bij
  let e := i.symm.trans j
  have he : ∀ k, e (p k).pos = (q k).pos :=
    fun k => congrArg j (i.symm_apply_apply k)
  have hl : ∀ l, y.lab (e l) = x.lab l := by
    intro l
    obtain ⟨k,rfl⟩ := hp.bij.2 l
    rw [he,Seat.lab,Seat.lab,hp.slot,hq.slot]
  exact ⟨⟨e,hl⟩,fun k => Seat.ext ((hp.slot k).trans (hq.slot k).symm) (he k)⟩

def test (p : Seat s m x) (g : Profile G) : x.space.Cut :=
  p.e.insertA (fun B => B) (p.a.k.ker p.a.w g)

/-- D_{pq}(f), orientation as in `transfer:volume` (kernel on q, sections on p). -/
def edge (p q : Seat s m x) (f : Profile G) : x.space.Cut :=
  if h : q.e.Disjoint p.e then
    (q.e.join p.e h).insertA (fun B => B) (q.a.k.diagonal p.a.k s q.a.w p.a.w f)
  else ⊤

lemma Whole.disjoint {A : ι → Slot s m} {p : ι → Seat s m x} (hp : Whole p A)
    {i j : ι} (h : i ≠ j) : (p i).e.Disjoint (p j).e :=
  fun _ _ he => h (hp.bij.1 he)

lemma edge_self (p : Seat s m x) (f : Profile G) : edge p p f = ⊤ := by
  have : ¬ p.e.Disjoint p.e := fun h => h () () rfl
  exact dite_eq_right this

lemma insert_test (e : x.Emb y) (p : Seat s m x) (g : Profile G) :
    e.insertA (fun B => B) (test p g) = test (p.map e) g :=
  (Emb.insertA_trans _ p.e e _).symm

lemma insert_edge (e : x.Emb y) (p q : Seat s m x) (f : Profile G) :
    e.insertA (fun B => B) (edge p q f) = edge (p.map e) (q.map e) f := by
  simp only [edge, Seat.map]
  by_cases h : q.e.Disjoint p.e
  · have h' := h.trans e
    have hj : (q.e.join p.e h).trans e = (q.e.trans e).join (p.e.trans e) h' :=
      Emb.ext (by rintro (_|_) <;> rfl)
    erw [dite_eq_left h, dite_eq_left h', ← Emb.insertA_trans, hj]
  · have h' : ¬ (q.e.trans e).Disjoint (p.e.trans e) :=
      fun he => h fun _ _ h₁ => he _ _ (congrArg e h₁)
    erw [dite_eq_right h,dite_eq_right h',Emb.insertA_top]

structure Paired (f : ι → ι → Profile G) : Prop where
  lower : ∀ i j, i ≠ j → LowerSemicontinuous (f i j)
  symm : ∀ i j, i ≠ j → (f i j).dual = f j i

variable [Fintype ι] (p : ι → Seat s m x) (A : ι → Slot s m)
  (f : ι → ι → Profile G) (g : ι → Profile G)

def tests : x.space.Cut := univ.inf fun i => test (p i) (g i)

def diag : x.space.Cut :=
  univ.inf fun i => univ.inf fun j => edge (p i) (p j) (f i j)

def mult : ℝ := ∏ i, (A i).k.mult

/-- Normalized rank of `diag` intersected with priors. See `Whole.vol_eq`. -/
def vol : ℝ :=
  let q := (place A).choose_spec.choose
  rk (diag q f ⊓ tests q g) / mult A

variable {p A}

theorem Whole.vol_eq (hp : Whole p A) :
    vol A f g = rk (diag p f ⊓ tests p g) / mult A := by
  let q := (place A).choose_spec.choose
  have hq : Whole q A := (place A).choose_spec.choose_spec
  obtain ⟨e,he⟩ := hq.iso hp
  have tr : e.emb.insertA (fun B => B) (diag q f ⊓ tests q g) = diag p f ⊓ tests p g := by
    simp only [diag, tests, Emb.insertA_inf, Emb.insertA_finset_inf, insert_edge, insert_test, he]
  rw [← tr, Emb.insertA_iso, Sb.rk_eq, Length.sb_push_monic _ (IsoA.hom_monic _), ← Sb.rk_eq]
  rfl

abbrev Rest (i : ι) := {j // j ≠ i}

variable {f g}

/-- K ∩ M in `transfer:volume`. -/
def rowCut (f : ι → ι → Profile G) (i : ι) (r : Rest i → Seat s m x) : x.space.Cut :=
  tests r (fun j => f i j) ⊓ diag r (fun j l => f j l)

/-- Conclusions at a given list of slots and profiles. -/
structure Conclusions [Arith.Coherent R] (A : ι → Slot s m) (f : ι → ι → Profile G) : Prop where
  clear {x : Ctx R.Bundle} {p : ι → Seat s m x} (hp : Whole p A) :
    x.space.Clear (diag p f)
  unrestricted {x : Ctx R.Bundle} {p : ι → Seat s m x} (hp : Whole p A) :
    vol A f 0 = rk (diag p f) / mult A
  capacity (i : ι) {x : Ctx R.Bundle} {r : Rest i → Seat s m x}
      (hr : Whole r (fun j => A j)) :
    vol A f 0 = x.space.degree.capacity (rowCut f i r) (A i).w / mult (fun j : Rest i => A j)
  prior (g : ι → Profile G) (B : ι → Slot s m)
      (hw : ∀ i, (A i).w - (g i).mass = (B i).w) :
    vol A f g = vol B f 0
  zero (g : ι → Profile G) (i : ι) (hw : (A i).w - (g i).mass ≤ 0) :
    vol A f g = 0
  lip (B : ι → Slot s m) (i : ι) (hw : ∀ j, j ≠ i → (A j).w = (B j).w) :
    |vol A f 0 - vol B f 0| ≤ (∏ j : Rest i, (A j).w) * |(A i).w - (B i).w|

/-- Full diagonal volume theorem (P1, `transfer:volume`). `s.Valid m` is automatic
if ι is nonempty (see `(A i).good.sample`). -/
def VolumeTheorem : Prop :=
  ∀ {R : Arith} [Arith.Ambient R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    (_ : s.Valid m) {ι : Type} [Fintype ι] (A : ι → Slot s m) {f : ι → ι → Profile G}
    (_ : Paired f), Conclusions A f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume
