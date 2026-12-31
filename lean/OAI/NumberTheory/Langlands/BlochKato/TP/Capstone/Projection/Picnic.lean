module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.ProjectionReport
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Catalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Jubilee

/-!
Visiting with a catalog, courtesy of the picnic.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Crown Palace CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {tr : Routes c S} {h : A.Sound R}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]

lemma at_later (P : ℝ≥0 → ∀ u v : ℝ≥0, u ≤ v → Prop)
    (h : ∀ᶠ i in depths, P i.1 i.2.1 (max i.2.1 i.2.2) (le_max_left ..)) :
    ∀ᶠ d in atTop, ∀ᶠ u in atTop, ∀ᶠ v in atTop, ∀ le, P d u v le := by
  rw [depths, eventually_curry_iff] at h
  filter_upwards [h] with d hd
  rw [eventually_curry_iff] at hd
  filter_upwards [hd] with u hu
  filter_upwards [hu] with v hv le
  have all : ∀ h, P d u (max u v) h := fun _ => hv
  rw [max_eq_right le] at all
  exact all le

namespace Visit
variable {a : Axes A.b} {f : Orb h c.q S} {d₀ : Dress e tr}
    {b : Board} {m : Mooring A.Z (Seam K) X} (t : Visit a f d₀ b m)

lemma catalog {q r w : ℕ} (hw : w = 2 * q)
    (compare :
      let G := d₀.display A a
      ∀ v, ∀ᶠ i in depths,
        Accord (gaze a f) Δ (G.display b v i) G.exam w r ∧
        LinkAt (gaze a f) (v := G.vial b i.1) (t.α i.1) (G.test b v i)) :
    Catalog A.T (yard a d₀ b) q r t.output := by
  intro v hv ne
  refine at_later (fun D => Card A.T (yard a d₀ b) D q r (t.output D) v) ?_
  filter_upwards [compare ⟨v,hv,ne⟩] with i hi
  -- First the payout in the gallery; then read as a card.
  let G := d₀.display A a
  have pay : Payout (G.vial b i.1).q (G.test b ⟨v,hv,ne⟩ i) q r (t.output i.1) :=
    payout (v := G.vial b i.1) (p := t.α i.1) t.listen t.floats.iso hw hi.1 hi.2
  exact pay

end Visit

lemma visits {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {q r : ℕ} {mode : I → Mode c J} {z : Zenith R c.χ A e}
    {a : Axes A.b} {f : Orb z.sound c.q S} {d₀ : Dress e tr}
    {m : Mooring A.Z (Seam K) X}
    (picnic : Picnic r mode z tr a f d₀) (hw : total mode = 2 * q)
    (ferry : Ferry a f c.R m) :
    ∀ᶠ b in boards, ∃ t : Visit a f d₀ b m, Catalog A.T (yard a d₀ b) q r t.output := by
  obtain ⟨seat,listen,floats⟩ := ferry
  filter_upwards [picnic.compare] with b hb
  obtain ⟨α,gift⟩ := hb.1.get
  let t : Visit a f d₀ b m := ⟨α,gift,seat,listen,floats⟩
  exact ⟨t,t.catalog hw (hb.2 α gift)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
