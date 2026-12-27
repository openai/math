module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Jars
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Input to the finite pivot

Slot differential (augmented) in nonnegative degrees. Positive
integral model close to reference lattices at polynomial cost in degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Probe SharedCat P3 Vol _root_.CochainComplex CochainComplex
open scoped ENNReal

variable {P : Probe}
variable (p : ℕ)

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

/-- Polynomial-weight summability. -/
def Speed (X : ℤ → P.RAb) : Prop :=
  ∀ b : ℤ → ℕ, Bound.Poly (fun n : ℤ => (n : ℝ)) (fun n => (b n : ℝ)) →
    ∑' n, (b n : ℝ≥0∞) * (cokernel (p • 𝟙 (X n))).entropy < ⊤

/-- Family of lattice charts with summable ranks even with any
polynomial weight. -/
structure Rapid {R : ℤ → P.RAb} (B : ∀ n, Subobject (R n)) : Prop where
  rational (n : ℤ) : Frac.IsLocal (some p) (R n)
  compact (n : ℤ) : LCCompact (B n : P.RAb)
  span (n : ℤ) : IsIso ((F p).map (B n).arrow)
  speed : Speed p (fun n => (B n : P.RAb))

variable {R : ℤ → P.RAb} (s : Paired.Sums R)

/-- Slots of reference lattices, blanking degree zero. -/
def hollow (B : ∀ n, Subobject (R n)) : Jars s :=
  Function.update (fun n => (s n).subobj (B (n-1)) (B n)) 0 ⊥

abbrev Diff := ∀ n, (s n).pt ⟶ (s (n+1)).pt
abbrev Into (V : CochainComplex P.RAb ℤ) := ∀ n, V.X n ⟶ (s n).pt

variable {W : P.RAb}

/-- Positive model, close to a rapid chart. The degree-zero wire `W`
need not be close to the chart at zero! -/
structure Dials (d : Diff s) (B : ∀ n, Subobject (R n)) (L : Jars s)
    (w : W ⟶ (s 0).pt) (V : CochainComplex P.RAb ℤ) (k : Into s V) : Prop where
  sq (n) : d n ≫ d (n+1) = 0
  nonneg (n) : n < 0 → IsZero (s n).pt
  rapid : Rapid p B
  blank : L 0 = ⊥
  close : Adic.Close p (fun n : ℤ => (n : ℝ)) L (hollow s B)
  adm : Adm p W
  mono_w : Mono w
  span_w : IsIso ((F p).map w)
  mono (n) : Mono (k n)
  range (n) : imageSubobject (k n) = L n
  comm (n) : k n ≫ d n = V.d n (n+1) ≫ k (n+1)

variable {s} in
/-- Degree-zero arrow with target slot index syntactically one. -/
def Diff.column (d : Diff s) : (s 0).pt ⟶ (s 1).pt := d 0

/-- Focused class, via the degree-zero column. -/
def Focus (d : Diff s) (w : W ⟶ (s 0).pt) (V : CochainComplex P.RAb ℤ) (k : Into s V)
    (b : Q p W ⟶ Q p (V.homology 1)) : Prop :=
  ∃ x : Q p W ⟶ Q p (V.X 1), V.IsRep (F p) 1 x b ∧
    x ≫ (F p).map (k 1) = (F p).map (w ≫ d.column)

section span

lemma invert_scale (X : P.RAb) (k : ℕ) : IsIso ((F p).map (p^k • 𝟙 X)) := by
  rw [Functor.map_nsmul, (F p).map_id]
  have : IsIso (p • 𝟙 (Q p X)) := Frac.isLocal_obj (some p) X 0
  induction k with
  | zero => simp; infer_instance
  | succ k ih =>
    rw [pow_succ, mul_smul, ← Category.id_comp (p • _), ← Preadditive.nsmul_comp]
    infer_instance

variable {p}

lemma span_le {X : P.RAb} {U V : Subobject X} {k : ℕ}
    (h : Adic.scale p k U ≤ V) (u : IsIso ((F p).map U.arrow)) :
    IsIso ((F p).map V.arrow) := by
  rw [Adic.scale_nat] at h
  change Subobject.MapsTo _ _ _ at h
  have := invert_scale p X k
  have : Epi ((F p).map h.restrict ≫ (F p).map V.arrow) := by
    rw [← Functor.map_comp, h.restrict_arrow, Functor.map_comp]
    infer_instance
  have := epi_of_epi ((F p).map h.restrict) ((F p).map V.arrow)
  exact isIso_of_mono_of_epi _

lemma cancel_meets {X Y Z : P.RAb} {U : Subobject X} {V : Subobject Y} {f : X ⟶ Y}
    (m : Subobject.MapsTo f U V) (u : IsIso ((F p).map U.arrow))
    {a b : Q p Y ⟶ Z} (e : (F p).map V.arrow ≫ a = (F p).map V.arrow ≫ b) :
    (F p).map f ≫ a = (F p).map f ≫ b := by
  rw [← cancel_epi ((F p).map U.arrow), ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← m.restrict_arrow, Functor.map_comp, Category.assoc, e, Category.assoc]

lemma span_pair {X Y : P.RAb} (t : BinSum X Y) {U : Subobject X} {V : Subobject Y}
    (u : IsIso ((F p).map U.arrow)) (v : IsIso ((F p).map V.arrow)) :
    IsIso ((F p).map (t.subobj U V).arrow) := by
  have : Epi ((F p).map (t.subobj U V).arrow) := by
    constructor
    intro Z a b e
    exact (t.image (F p)).hom_ext'
      (cancel_meets (t.mapsTo_inl ..) u e)
      (cancel_meets (t.mapsTo_inr ..) v e)
  exact isIso_of_mono_of_epi _

lemma span_image {X Y : P.RAb} (f : X ⟶ Y) [Mono f]
    (h : IsIso ((F p).map (imageSubobject f).arrow)) :
    IsIso ((F p).map f) := by
  rw [imageSubobject_mono] at h
  have : f = (Subobject.underlyingIso f).inv ≫ (Subobject.mk f).arrow := by simp
  rw [this, Functor.map_comp]
  infer_instance

end span

variable {p s} {d : Diff s} {B : ∀ n, Subobject (R n)} {L : Jars s} {w : W ⟶ (s 0).pt}
  {V : CochainComplex P.RAb ℤ} {k : Into s V}
  (H : Dials p s d B L w V k)
include H

namespace Dials

lemma span (n : ℤ) (hn : n ≠ 0) : IsIso ((F p).map (k n)) := by
  have := H.mono n
  apply span_image
  rw [H.range]
  obtain ⟨a, _, ha⟩ := H.close.2.big.choose_poly
  apply span_le (ha n)
  rw [hollow, Function.update_of_ne hn]
  exact span_pair _ (H.rapid.span _) (H.rapid.span _)

lemma exists_focus : ∃ b, Focus p s d w V k b := by
  have := H.span 1 (by decide)
  let x := (F p).map (w ≫ d.column) ≫ inv ((F p).map (k 1))
  have e : x ≫ (F p).map (k 1) = (F p).map (w ≫ d.column) := by simp [x]
  have z : x ≫ (F p).map (V.d 1 (1+1)) = 0 := by
    have := H.span (1+1) (by decide)
    rw [← cancel_mono ((F p).map (k (1+1))), Category.assoc, ← Functor.map_comp, ← H.comm,
      Functor.map_comp, ← Category.assoc, e, ← Functor.map_comp, Category.assoc]
    rw [show d.column ≫ d 1 = 0 from H.sq 0, comp_zero, Functor.map_zero, zero_comp]
  obtain ⟨_, hx⟩ := exists_isRep z
  exact ⟨_, x, hx, e⟩

end Dials

lemma Focus.rep {b} (h : Focus p s d w V k b) {A : P.RAb}
    {x : A ⟶ Q p (V.X 1)} {u : A ⟶ Q p W}
    (he : x ≫ (F p).map (k 1) = u ≫ (F p).map (w ≫ d.column)) :
    V.IsRep (F p) 1 x (u ≫ b) := by
  have := H.mono 1
  obtain ⟨y, hy, ey⟩ := h
  rw [show x = u ≫ y by rw [← cancel_mono ((F p).map (k 1)), he, Category.assoc, ey]]
  exact hy.comp u

lemma Focus.unique {b c} (h : Focus p s d w V k b) (g : Focus p s d w V k c) :
    b = c := by
  obtain ⟨x, hx, ex⟩ := h
  simpa using hx.unique (g.rep H (u:=𝟙 _) (by simpa using ex))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
