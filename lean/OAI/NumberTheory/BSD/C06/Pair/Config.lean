module

public import OAI.NumberTheory.BSD.C06.Pair.Source
public import OAI.NumberTheory.BSD.C06.Pair.Coords
public import OAI.NumberTheory.BSD.C06.Pair.Normalize
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coupled

/-!
# Coupled configuration of a paired-module trial
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Pair

open RankCircuits.EC (Geo)
open C07
variable {c : Color} {ι : Type} {δ s : ℚ}

lemma Row.view_wt (r : Row c ι) (a) : r.view.wt a = r.diag a :=
  (r.diag_eq_diagW a).symm

lemma Row.view_fit (r : Row c ι) {a} (ha : ∀ i, 0 < a i) : r.view.Fit a :=
  View.fit_all _ ha

lemma Span.parts (A : Span c ι) : FParts₂ A.y.scope A.z.scope A.scope :=
  FParts₂.of_disjoint A.sep

variable [RFClosed] {S : ArithSys} {E : Geo} [Finite ι]

namespace Source
variable (D : Source S E c ι) (A : Span c ι) (x : Single δ s)

def marks : Marks D.pkt E c :=
  Marks.ofFull _ D.marker

def coupled : Coupled S E auxCurve c .M ι ι A.y.scope A.z.scope A.scope where
  pkt := D.pkt
  marks := D.marks
  B := x.B
  w := x.B.m
  view := A.y.view
  z := A.z.equiv

lemma Valid.full {D : Source S E c ι} (h : D.Valid) : D.marks.IsFull :=
  Marks.isFull_ofFull h.marker

lemma Valid.coupled {D : Source S E c ι} (h : D.Valid) :
    (D.coupled A x).Valid where
  packet := ⟨_, _, h.packet⟩
  marker := h.full.valid
  view := A.y.view_valid
  geo := rfl
  uni := A.z.uniform
  parts := A.parts

lemma wt (a b) : (D.coupled A x).wt a b = A.diag a b := by
  rw [Span.diag, Row.diag_eq_diagW, Row.diag_eq_diagW]
  rfl

lemma pulled (a b) : pullW (normalizer A x) (A.diag a b) =
    (D.coupled A x).wt (s • a) ((x.r * s) • b) :=
  (pullW_diag ..).trans (D.wt ..).symm

lemma visible (i) : i ∈ Set.range (D.coupled A x).view.e :=
  ⟨_, A.y.view_e i⟩

lemma fit {a b} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (D.coupled A x).Fit a b :=
  ⟨A.y.view_fit ha, hb⟩

lemma fit_ready {a b M} (h : Ready δ M a b) :
    (D.coupled A x).Fit (s • a) ((x.r * s) • b) := by
  have hs : 0 < s := by exact_mod_cast x.s_pos
  have hr : 0 < x.r := by exact_mod_cast x.r_pos
  exact D.fit A x (fun i => mul_pos hs (h.left i)) (fun i => mul_pos (mul_pos hr hs) (h.right i))

end Source
end OAI.NumberTheory.BSD.C06.Pair
