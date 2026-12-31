module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Aerial
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Taper

/-!
# Reducing erasure to a finite-level squeeze

For a negative projection of radius r, compare with the projection of
small radius δ, at some common large depth (allowed to depend on δ).
Use a uniform finite-level p-power loss detected by finitely many legs,
together with tap metering: the small projection has tiny cost, and
the target r-projection does not suffer any p-power kernel.

The only cables used as probes will come from erasure itself, so
they test zero on the signal we are bounding.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  {X Y : Warp E.R (Paint K)} {x : ℕ}
  {U : Finset ℕ} {k : Set (Paint K)}
  {S : Finset (Place ℚ)}


def Squeeze (T : Zoom E) {X Y Z : ℕ → DC E.R} (p : ℕ) (w : Wire T X)
    (g : Cable X Y) (a : Cable X Z) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (U : ι → ℕ → DC E.R)
    (b : ∀ i, Cable X (U i)) (k : ℕ),
    (∀ i, send T (b i) w = 0) ∧
    ∀ᶠ n in uf.f, ∀ z, (a n).H 1 z = 0 → (∀ i, (b i n).H 1 z = 0) →
      p ^ k • ((g n).H 1 z) = 0


theorem Hall.erase [Fabric.ForestTheorem] (T : Zoom E)
    (hp : (rat p).toPlace ∈ S) (tr : Tree U k) (hx : x ∈ U)
    (cl : Climate p X U) (loaf : Loaf (X.F 1))
    (hs : ℝ → Hall p X x)
    (hh : ∀ r, 0 < r → (hs r).Lit)
    (ha : ∀ r, 0 < r → ∃ a, (hs r).Drop a)
    (hrent : ∃ c, ∀ r, 0 < r → (hs r).rent 1 ≤ c * r)
    {w : Wire T (Mouth p X S x k)}
    (hw : ∀ d e, 0 < d → 0 < e → send T (caulk p X S x k d e) w = 0)
    {r : ℝ} (hr : 0 < r)
    (test : ∀ e, 0 < e → ∀ δ ∈ Ioo 0 r, ∀ᶠ d in atTop,
      Squeeze T p w ((hs r).drape S k d e) ((hs δ).drape S k d e)) (d₀ e₀) :
    send T ((hs r).drape S k d₀ e₀) w = 0 := by
  obtain ⟨e,he₀,he⟩ := ((eventually_gt_atTop e₀).and (eventually_gt_atTop 0)).exists
  obtain ⟨C,hc,hb⟩ := loaf.slice tr hx
  obtain ⟨a,hg⟩ := ha r hr
  let targets := hg.meter T (hh r hr) hp tr hx cl hc hb e
  have mem {r} (hr : 0 < r) {a} (hg : (hs r).Drop a) {d} (hd : 0 < d) :
      send T ((hs r).drape S k d e) w ∈ (send T (tap p a S x k d e)).ker :=
    (hg.tap_drape T (hh r hr) (cl.silent tr) hp d e w).trans (hw d e hd he)

  obtain ⟨d,met,hd₀,hd⟩ := (targets.and
    ((eventually_ge_atTop d₀).and (eventually_gt_atTop 0))).exists
  obtain ⟨f,hf⟩ := (hh r hr).ease T hp hd₀ he₀.le k
  rw [← hf]
  suffices send T ((hs r).drape S k d e) w = 0 by rw [this,map_zero]
  apply met.erase (mem hr hg hd)
  obtain ⟨c,hc'⟩ := hrent
  apply cheap hr (C := kilo * C * ENNReal.ofReal (c * Real.log p))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top kilo_finite hc) ENNReal.ofReal_ne_top)
  intro δ hδ
  obtain ⟨z,hz⟩ := ha δ hδ.1
  obtain ⟨d',met',mt,le,ι,inst,U,b,j,bw,sq⟩ := (targets.and
    ((hz.meter T (hh δ hδ.1) hp tr hx cl hc hb e).and
      ((eventually_ge_atTop d).and (test e he δ hδ)))).exists
  obtain ⟨l,hl⟩ := (hh r hr).ease T hp le (le_refl e) k
  have hd' := hd.trans_le le
  refine le_trans ?_ (((damp T j sq met' (mem hr hg hd') bw).trans
    (mt.load_bound (mem hδ.1 hz hd'))).trans ?_)
  · apply load_le
    intro r' h
    rw [← hl, ← map_smul, h, map_zero]
  · rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul' hδ.1.le, mul_right_comm c]
    have : 0 ≤ Real.log p := timer_pos.le
    gcongr
    exact hc' _ hδ.1


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
