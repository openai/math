module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Runway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.MaskRect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Padding with auxiliary pieces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {ι κ : Type}

lemma add_selvedge (fresh : ∀ p, 0 ≤ p → ∃ a, Room A p a)
    [Fintype ι] {p : ι → P} (hp : Fan p) {t : ℝ} (ht : A.width (∑ i, p i) ≤ t) :
    ∃ (q : Option ι → P) (a : P), Fan q ∧ (∀ i, q (some i) = p i) ∧
      A.width (∑ i, q i) = t ∧ Room A (∑ i, q i) a := by
  obtain ⟨b, hb⟩ := fresh _ hp.nn
  obtain ⟨u, hu, hw⟩ := hb.fit (sub_nonneg.mpr ht)
  have ha (i) := hu.symm.mono (hp.nonneg i) (hp.le i)
  let q : Option ι → P := (Option.elim · u p)
  have hq : Fan q := by
    constructor
    · rintro (_|i)
      · exact hu.snd
      · exact hp.nonneg i
    · rintro (_|i) (_|j) ne
      · exact (ne rfl).elim
      · exact ha j
      · exact (ha i).symm
      · exact hp.2 (fun e => ne (congrArg _ e))
  obtain ⟨a, ha⟩ := fresh _ hq.nn
  refine ⟨q, a, hq, fun _ => rfl, ?_, ha⟩
  rw [Fintype.sum_option, map_add, show q none = u from rfl, hw]
  exact sub_add_cancel ..

open ED
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R]
variable {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.Scalar] [Label.Stage E B.Trunc] [Color.Safe E B.quiet]
variable [Quartic] [Package]
variable {M : ℕ} {H r : ℝ}

lemma rug (mask : MaskRect A w B E M) (hc : B.Closed) (fresh : ∀ p, 0 ≤ p → ∃ a, Room A p a)
    {x y : ℕ} (hne : x ≠ y) {d : Cost P} [Fintype ι] [Fintype κ]
    {p : ι → P} {q : κ → P} (hp : Fan p) (hq : Fan q)
    (wx : A.width (∑ i, p i) ≤ A.wide w (.inl x) d)
    (wy : A.width (∑ i, q i) ≤ A.wide w (.inl y) d)
    (hH : 1 < H) (hr : 0 < r)
    (z : ι → κ → Pulse B (J M)) (hz : ∀ i j, B.Gauge d r (z i j)) :
    ∃ out ∈ B.pulse (J M) d,
      (∀ i j, out - z i j ∈ twin (B.pulse (J M)) d (poi x (p i)) (poi y (q j))) ∧
      E.Force (1000 * A.vol w d / H)
        (fun g => B.Gauge d ((100 * H)^3 * (r / 2)) (g • out)) := by
  obtain ⟨u, a, fu, pu, wu, ha⟩ := add_selvedge fresh hp wx
  obtain ⟨v, b, fv, qv, wv, hb⟩ := add_selvedge fresh hq wy
  let z' (i : Option ι) (j : Option κ) := i.elim 0 (fun i => j.elim 0 (z i))
  have hg : ∀ i j, B.Gauge d r (z' i j) := by
    rintro (_|i) j
    · exact Budget.Gauge.zero hc hr.le
    cases j with
    | none => exact Budget.Gauge.zero hc hr.le
    | some j => exact hz i j
  obtain ⟨out, hout, fit, hf⟩ := mask x y d hne u v a b
    fu.nonneg fu.2 fv.nonneg fv.2 wu wv
    ha.apart.snd ha.width ha.apart hb.apart.snd hb.width hb.apart hH hr z' hg
  refine ⟨out, hout, fun i j => ?_, hf⟩
  rw [← pu, ← qv]
  exact fit (some i) (some j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
