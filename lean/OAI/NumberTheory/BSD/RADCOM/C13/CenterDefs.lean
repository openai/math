module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.PlaceDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.CostDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Center

open Sheet

variable {T : Tower} {W : Coh} {d : ℕ}
variable (Y : Fin d → ℕ) (l : ℕ)

abbrev dom : Set (HMat ℕ) :=
  mixedDom (Finset.univ.image Y) {l} 0

/-- Center width with vertical auxiliary twist. -/
abbrev width (a t : Fin d → ℚ) (r : ℚ) : HMat ℕ :=
  centerWidth Y (fun _ => l) a t + r • (QMat.unitRow l).sq

/-- Input: bundle pencil module on full vertical mixed domain with
rank and degree laws at unmixed widths. -/
structure Vertical (F : Pen T W.C) (ρ D c : ℝ) : Prop extends F.Ex where
  inj : Function.Injective Y
  ne (i) : Y i ≠ l
  color_y (i) : color (Y i) = .E
  color_l : color l = .E
  supp : F.supp = Finset.univ.image Y ∪ {l}
  dom_eq : F.dom = dom Y l
  bun : F.Bun
  rank {a} : (∀ i, 0 < a i) → W.r (F.obj (diagWidth Y a)) = (∏ i, (a i : ℝ)) * ρ
  deg {a} : (∀ i, 0 < a i) → ∀ r : ℚ,
    W.d (F.obj (diagWidth Y a + r • (QMat.unitRow l).sq)) =
      (∏ i, (a i : ℝ)) * (D + c * r)

/-- The S isomorphisms simultaneously on a given small family
of vertical modules, between values at two (center) widths.
Naturality is with respect to a chosen parameter set. -/
structure Straight {α I : Type} (v : α → W.Place) (p : W.IsoSatParams)
    (F : I → Pen T W.C) (u w : HMat ℕ) (S : I → W.C.Arr) : Prop where
  on (i) : S i :ₒ (F i).obj u ⟶ (F i).obj w
  iso (i) : (S i).Iso
  natural (i j : I) {f} : (F i).gen.Hom (F j).gen f →
    f u ∈ p.ga → f w ∈ p.ga →
    W.η.arr (S j) ⊚ f u = f w ⊚ W.η.arr (S i)
  natural_red (i j : I) (k : α) {h f} : 0 ≤ h →
    ((F i).red (v k) h).Hom ((F j).red (v k) h) f →
    f u ∈ p.ca → f w ∈ p.ca →
    (v k).redArr h (S j) ⊚ f u = f w ⊚ (v k).redArr h (S i)

class Service : Prop where
  degree {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.Metric]
      {d : ℕ} {Y : Fin d → ℕ} {l : ℕ} {F : Pen T W.C} {ρ D c} :
      Vertical Y l F ρ D c →
      ∀ {a}, (∀ i, 0 < a i) → ∀ t r,
      W.d (F.obj (width Y l a t r)) = (∏ i, (a i : ℝ)) * (D + c * r)
  straight {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.Metric]
      {d : ℕ} (Y : Fin d → ℕ) (l : ℕ)
      {α : Type} {v : α → W.Place} :
      (∀ k, (v k).Extended) → W.IsoSat v →
      ∀ (p : W.IsoSatParams) {I : Type} (F : I → Pen T W.C),
        (∀ i, ∃ ρ D c, Vertical Y l (F i) ρ D c) →
        ∀ {a}, (∀ i, 0 < a i) → ∀ t,
        ∃ S, Straight v p F (diagWidth Y a) (centerWidth Y (fun _ => l) a t) S

  cost {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.Metric]
      {d : ℕ} {Y : Fin d → ℕ} {l : ℕ} {F : Pen T W.C} {ρ D c} :
      Vertical Y l F ρ D c →
      ∀ {X}, F.RegCut X → F.gen.LexCut X →
      ∀ {a}, (∀ i, 0 < a i) →
      (W.slope (F.obj (diagWidth Y (fun i => 2 * a i)))).put 0 = 0 →
      ∀ t, F.qdeg X (centerWidth Y (fun _ => l) a t) ≤
        F.qdeg X (diagWidth Y (fun i => 2 * a i)) +
          (∏ i, 2 * (a i : ℝ)) * c * (∑ i, 2 * (a i : ℝ) * (t i : ℝ)^2)

end OAI.NumberTheory.BSD.RADCOM.C13.Center
