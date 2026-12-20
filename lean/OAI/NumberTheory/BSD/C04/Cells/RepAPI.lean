module

public import OAI.NumberTheory.BSD.C04.Cells.API
public import OAI.NumberTheory.BSD.C04.Cells.OutDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

namespace OAI.NumberTheory.BSD.C02.Hub

open Filter Matrix MeasureTheory ShaFiniteness HeckeWeil.AR

class RepAPI : Prop where
  represents_cell {C s K} (H : Hub C s K) (X) {w} {B : Box} {c : Tint}
      (hc : c.F ≤ K) (hw : B.m ≤ w) :
    H.Represents B c (H.cell X w B c) (fun _ _ x => x = 0)
  represents_bot {C s K} (H : Hub C s K) (X) {w} {B : Box} {c : Tint}
      (hc : c.F ≤ K) (hw : B.m ≤ w) :
    H.Represents B c (⊥ : (H.T X w).Cut) (fun _ _ _ => True)
  represents_strip {C s K} (H : Hub C s K) {X w} {B : Box} {c : Tint}
      (hc : c.F ≤ K) (hw : B.m ≤ w)
      {f : Set.Ioo 0 B.h → (H.T X w).Cut} {P : ℝ → Ann X}
      (hn : ∀ u ∈ Set.Ioo 0 B.h, ∀ v ∈ Set.Ioo 0 B.h, u ≤ v →
        ∀ᶠ n in divF, ∀ x, P u n x → P v n x)
      (hf : ∀ u : Set.Ioo 0 B.h, H.Represents ⟨B.band, u, u.2.1⟩ c (f u) (fun _ => P u)) :
    H.Represents B c (⨆ u, f u) P
  congr {C s K} {H : Hub C s K} {X w B c}
      {U : (H.T X w).Cut} {P Q : ℝ → Ann X}
      (r : H.Represents B c U P)
      (h : ∀ u ∈ Set.Ioo 0 B.h, ∀ᶠ n in divF, ∀ x, P u n x ↔ Q u n x) :
    H.Represents B c U Q
  le_cell {C s K} {H : Hub C s K} {X w B c}
      {U : (H.T X w).Cut} {P}
      (r : H.Represents B c U P) :
    U ≤ H.cell X w B c
  le_of {C s K} {H : Hub C s K} {X w B B' c c'}
      {U V : (H.T X w).Cut} {P Q}
      (r : H.Represents B c U P) (r' : H.Represents B' c' V Q)
      (hb : B ≤ B') (hc : c.colors r.field ⊆ c'.colors r'.field)
      (h : ∀ u ∈ Set.Ioo 0 B.h, ∀ᶠ n in divF, ∀ x, Q u n x → P u n x) :
    U ≤ V
  le {C s K} {H : Hub C s K} {X w B c}
      {U V : (H.T X w).Cut} {P Q}
      (r : H.Represents B c U P) (r' : H.Represents B c V Q)
      (h : ∀ u ∈ Set.Ioo 0 B.h, ∀ᶠ n in divF, ∀ x, Q u n x → P u n x) :
    U ≤ V
  eq {C s K} {H : Hub C s K} {X w B c}
      {U V : (H.T X w).Cut} {P}
      (r : H.Represents B c U P) (r' : H.Represents B c V P) :
    U = V
  sup {C s K} {H : Hub C s K} {X w B c}
      {U V : (H.T X w).Cut} {P Q}
      (r : H.Represents B c U P) (r' : H.Represents B c V Q) :
    H.Represents B c (U ⊔ V) (fun u n x => P u n x ∧ Q u n x)
  map {C s K} {H : Hub C s K} {X Y w w' B c}
      {U : (H.T X w).Cut} {P} {a : Tbl X Y ℂ}
      (r : H.Represents B c U P) (hw : B.m ≤ w') (ha : a.Price K (w - w')) :
    H.Represents B c ((H.act w w' a).map U) (fun u n x => P u n (a n *ᵥ x))
  ident {C s K} {H : Hub C s K} {X w w' B c}
      {U : (H.T X w).Cut} {P}
      (r : H.Represents B c U P) (hw : B.m ≤ w') (hle : w' ≤ w) :
    H.Represents B c ((H.act w w' (Tbl.ident X ℂ)).map U) P
  rad {C s K} {H : Hub C s K} {X w w' B c}
      {U : (H.T X w).Cut} {P}
      (r : H.Represents B c U P) (p) (hw : B.m ≤ w') (hle : w' ≤ w) :
    H.Represents B c ((H.rad X w w' p).map U) P
  extend {C s K} {H : Hub C s K} {X w B c}
      {U : (H.T X w).Cut} {P}
      (r : H.Represents B c U P)
      {B' : Box} (hb : B.band = B'.band) (hh : B.h ≤ B'.h) (hw : B'.m ≤ w) :
    H.Represents B' c U (fun u n x => u < B.h → P u n x)
  split {C s K} {H : Hub C s K} {X w B c}
      {U : (H.T X w).Cut} {P}
      (r : H.Represents B c U P)
      {F : NF} (hc : c.F ≤ F) {V : F.Gal → (H.T X w).Cut}
      (h : ∀ g ∈ c.colors hc, H.Represents B ⟨F, g⟩ (V g) P) :
    U = ⨆ g ∈ c.colors hc, V g
  parts {C s K} {H : Hub C s K} {X w B c}
      {U : (H.T X w).Cut} {P}
      (r : H.Represents B c U P)
      {t} (ht : Band.Parts t B.band.lo B.band.hi)
      {V : Band → (H.T X w).Cut}
      (h : ∀ I ∈ t, H.Represents ⟨I, B.h, B.pos⟩ c (V I) P) :
    U = ⨆ I ∈ t, V I
  len_eq {C s K} {H : Hub C s K} {X w B c}
      {U : (H.T X w).Cut} {P}
      (r : H.Represents B c U P) :
    len U = (K.deg : ℝ) / c.F.deg * B.band.ell *
      ∫ u in Set.Ioo 0 B.h, X.outDim (P u)

export RepAPI (represents_cell represents_bot represents_strip)

namespace Represents
export RepAPI (congr le_cell le_of le eq sup map ident rad extend split parts len_eq)
end Represents

variable [RepAPI] {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)

lemma represents_biSup {X w} {B : Box} {c : Tint}
    (hc : c.F ≤ K) (hw : B.m ≤ w)
    {ι : Type*} (t : Finset ι) {U : ι → (H.T X w).Cut} {P : ι → ℝ → Ann X}
    (h : ∀ i ∈ t, H.Represents B c (U i) (P i)) :
    H.Represents B c (⨆ i ∈ t, U i) (fun u n x => ∀ i ∈ t, P i u n x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.represents_bot X hc hw
  | @insert i t hi ih =>
    rw [Finset.iSup_insert]
    simpa using (h i (by simp)).sup (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma represents_iSup {X w} {B : Box} {c : Tint}
    (hc : c.F ≤ K) (hw : B.m ≤ w)
    {ι : Type*} [Finite ι] {U : ι → (H.T X w).Cut} {P : ι → ℝ → Ann X}
    (h : ∀ i, H.Represents B c (U i) (P i)) :
    H.Represents B c (⨆ i, U i) (fun u n x => ∀ i, P i u n x) := by
  let := Fintype.ofFinite ι
  simpa using H.represents_biSup hc hw Finset.univ (fun i _ => h i)

end OAI.NumberTheory.BSD.C02.Hub
