module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Program
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Group
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Integral
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Cell
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Variance

-- Desk on words and adaptive attachment data.
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
namespace ProdStep
open Sheet OAI.NumberTheory.HeckeWeil.AR

open Word
variable {C : Sheet} [C.Tensor] [C.Linear KB]

structure Deck where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  start : I
attribute [instance] Deck.fin Deck.dec
instance (J : Deck) : Nonempty J.I := ⟨J.start⟩

def group (D : Desk C) (J : Deck) : Desk C where
  W := D.W.word J.I
  σ := J.I × D.σ
  J := J.I × D.J
  I := J.I × D.I
  Λ := J.I → D.Λ
  r := D.r.group J.I
  grid := D.grid.group J.I
  sel := D.sel.word J.I
  spare := (J.start, D.spare)

variable {D : Desk C} {J : Deck} (p : Ticket (group D J))

def run (x : Axis) : J.I → QCol D.σ := separate (p.X x)

def vertical (x : Axis) : Deg (group D J).W.Lat ℝ :=
  (D.r.words.chart (run p x)).single

def horizontal (v : HV D.W D.σ) (x : Axis) : EReal :=
  v.word (run p x) p.c

lemma e_eq (x y) : p.e x y = ∑ i, D.r.e (run p x i).cov (run p y i).cov :=
  D.r.e.word_combine (run p x) (run p y)

variable [C.Rectangle]

section
variable [C.Length] [C.Complete] {β : Beta} {G : Guard C} (hD : D.Valid β G)
include hD

lemma desk [C.ProductLength] (hv : G.Valid β) (J : Deck) :
    (group D J).Valid β G where
  raw := hD.raw.group J.I
  guard := hv.group hD.raw hD.guard J.I
  grid := hD.grid.group J.I
  spare := hD.spare.word J.start
  integral := by
    change (D.grid.group J.I).Integral (D.r.toQuat.group J.I).words
    rw [Quat.group_words]
    exact (hD.integral.group hD.grid hD.raw.law J.I).pull _

private lemma same (x) : (p.h x).Same (vertical p x) :=
  (hD.raw.group_letter (run p x) _).comap _

lemma h_chain (x) : (p.h x).ChainReg p.c ↔ (vertical p x).ChainReg p.c := by
  have h := (same p hD x).iff
  exact ⟨fun r => ⟨fun i => (h _).mp (r.lo i), fun i => (h _).mp (r.hi i)⟩,
    fun r => ⟨fun i => (h _).mpr (r.lo i), fun i => (h _).mpr (r.hi i)⟩⟩

lemma h_label (x) (r : (p.h x).ChainReg p.c) (i) :
    p.lot.g false x i = (vertical p x).means p.c i := by
  change (p.h x).means p.c i = _
  rw [Deg.means_def, Deg.means_def, (same p hD x).eq (r.hi i), (same p hD x).eq (r.lo i)]

lemma vh_le (hp : p.Valid) {v : HV D.W D.σ} (hv : v.Valid D.r β) (x) :
    p.vh x ≤ horizontal p v x := by
  rw [Ticket.vh, (same p hD x).withinV (hp.h x)]
  exact hv.word_le _ _ ((h_chain p hD x).mp (hp.h x))

end

def Deck.snoc (J : Deck) : Deck where
  I := J.I ⊕ Unit
  start := .inl J.start

def Deck.e (J : Deck) : J.I ⊕ Unit ≃ J.snoc.I := .refl _

structure Step (P : Program C) (J : Deck) where
  p : Ticket (group P.D J)
  m : Mode
  b : p.c.ι → Bool
  q : ℚ

namespace Step
variable {P : Program C} (s : Step P J)

def spot (i : s.p.c.ι) : Spot := (s.m,s.b i)
abbrev letter (i) := P.p (s.spot i)
abbrev ref := P.p (s.m,false)
abbrev z (x : Axis) := (s.q:ℝ) • x
abbrev chains (i : s.p.c.ι) := (s.letter i).c

def X : Axis →ₗ[ℝ] QCol (J.snoc.I × P.D.σ) where
  toFun x := combine (appendFn (run s.p x) (s.ref.X (s.z x)) J.e)
  map_add' x y := by
    simp only [run, z, map_add, smul_add]
    ext ⟨j,k⟩ t : 1
    cases j <;> rfl
  map_smul' a x := by
    rw [show s.z (a • x) = a • s.z x from smul_comm ..]
    simp only [run, map_smul]
    ext ⟨j,k⟩ t : 1
    cases j <;> rfl

def Y : Axis →ₗ[ℝ] (J.snoc.I × P.D.I → ℝ) where
  toFun y := Sum.elim (s.p.Y y) (s.ref.Y (s.z y)) ∘ (appendCoord J.e _).symm
  map_add' x y := by
    simp only [z, map_add, smul_add]
    funext i
    simp only [Function.comp_apply, Pi.add_apply]
    cases (appendCoord J.e _).symm i <;> rfl
  map_smul' a x := by
    rw [show s.z (a • x) = a • s.z x from smul_comm .., map_smul, map_smul]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply]
    cases (appendCoord J.e _).symm i <;> rfl

def next : Ticket (group P.D J.snoc) where
  c := s.p.c.wordAppend s.chains J.e
  X := s.X
  Y := s.Y
  atlas := s.p.atlas.prod s.ref.atlas (appendCoord J.e _) (appendLabel J.e _)

lemma run_next (x) : run s.next x =
    appendFn (run s.p x) (s.ref.X (s.z x)) J.e := rfl

lemma Y₁ (y i) : s.next.Y y (appendCoord J.e _ (.inl i)) = s.p.Y y i := rfl

lemma Y₂ (y i) : s.next.Y y (appendCoord J.e _ (.inr i)) = s.ref.Y (s.z y) i := rfl

variable [C.Length] [C.Complete]
variable {β : Beta} {G : Guard C} (hP : P.Valid β G) (hp : s.p.Valid)
include hP

lemma X_eq (i) : s.ref.X = (s.letter i).X := hP.X _ _ _
lemma Y_eq (i) : s.ref.Y = (s.letter i).Y := hP.Y _ _ _
lemma atlas_eq (i) : s.ref.atlas = (s.letter i).atlas := hP.atlas _ _ _

variable [C.PureRects] [C.ProductLength]

include hp in
lemma strict : s.next.c.Strict :=
  strict_append s.p.c s.chains J.e hp.strict fun i => (hP.valid (s.spot i)).strict

omit hP in
lemma mass (i j) : s.next.c.mass ⟨i,j⟩ = s.p.c.mass i * (s.letter i).c.mass j :=
  mass_append s.p.c s.chains J.e i j

end Step

end ProdStep
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
