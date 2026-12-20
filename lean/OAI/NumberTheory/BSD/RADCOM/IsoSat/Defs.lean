module
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import Mathlib.Logic.Small.Set

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh)

/-- Small parameter sets requested in an iso saturation. -/
structure IsoSatParams where
  ga : Set W.G.Arr := ∅
  ca : Set W.C.Arr := ∅
  gc : Set W.G.Cut := ∅
  [ga_small : Small.{0} ga]
  [ca_small : Small.{0} ca]
  [gc_small : Small.{0} gc]

attribute [instance] IsoSatParams.ga_small IsoSatParams.ca_small IsoSatParams.gc_small

/-! `vs` will index all places of interest. -/

variable {α : Type} (vs : α → W.Place)

/-- Approximation to a graph of a spec iso. -/
structure ApproxSpecIso (A B : W.C.Ob) (R : ℕ → W.G.Cut) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  rk : W.r A = W.r B
  host : ∀ᶠ n in atTop, W.Host (A ⊞ B) (R n)
  length : Tendsto (fun n => len (R n)) atTop (𝓝 (W.r A))
  fst : Tendsto (fun n => len (((W.η.ob A).fst (W.η.ob B)).map (R n))) atTop (𝓝 (W.r A))
  snd : Tendsto (fun n => len (((W.η.ob A).snd (W.η.ob B)).map (R n))) atTop (𝓝 (W.r B))
  red_fst (i : α) {h} : 0 ≤ h →
    Tendsto (fun n => W.charge ((((vs i).red h A).fst ((vs i).red h B)).map
      ((vs i).spec h (A ⊞ B) (R n)))) atTop (𝓝 (W.d ((vs i).red h A)))
  red_snd (i : α) {h} : 0 ≤ h →
    Tendsto (fun n => W.charge ((((vs i).red h A).snd ((vs i).red h B)).map
      ((vs i).spec h (A ⊞ B) (R n)))) atTop (𝓝 (W.d ((vs i).red h B)))

/-- Conclusion of iso saturation. -/
structure IsoSatOut (p : W.IsoSatParams) {I : Type}
    (A B : I → W.C.Ob) (R : I → ℕ → W.G.Cut) (e : I → W.G.Arr) : Prop where
  specIso (i : I) : W.SpecIso vs (A i) (B i) (e i)
  natural (i j : I) {f g} : f ∈ p.ga → g ∈ p.ga →
    (f :ₒ W.η.ob (A i) ⟶ W.η.ob (A j)) →
    (g :ₒ W.η.ob (B i) ⟶ W.η.ob (B j)) →
    (∀ᶠ n in atTop, (f ⊞ g).map (R i n) ≤ R j n) →
    e j ⊚ f = g ⊚ e i
  shadow_natural (i j : I) (k : α) {h} {f g} : 0 ≤ h → f ∈ p.ca → g ∈ p.ca →
    (f :ₒ (vs k).red h (A i) ⟶ (vs k).red h (A j)) →
    (g :ₒ (vs k).red h (B i) ⟶ (vs k).red h (B j)) →
    (∀ᶠ n in atTop, (f ⊞ g).map ((vs k).spec h (A i ⊞ B i) (R i n)) ≤
      (vs k).spec h (A j ⊞ B j) (R j n)) →
    (vs k).shadow h (A j) (B j) (e j) ⊚ f = g ⊚ (vs k).shadow h (A i) (B i) (e i)
  map (i : I) {X Y} : X ∈ p.gc → Y ∈ p.gc →
    W.Host (A i) X → W.Host (B i) Y → len X = len Y →
    (∀ c < len X, ∀ᶠ n in atTop, c ≤ len
      (R i n ⊓ (W.η.ob (A i)).box (W.η.ob (B i)) X Y)) →
    (e i).map X = Y
  integral (i : I) : W.d (A i) = W.d (B i) →
    (∀ᶠ n in atTop, W.Reg (A i ⊞ B i) (R i n)) →
    (∀ c < W.d (A i), ∀ᶠ n in atTop, c ≤ W.deg (A i ⊞ B i) (R i n)) →
    W.Integral (A i) (B i) (e i) ∧ (W.lift (A i) (B i) (e i)).Iso

/-- Iso saturation. -/
structure IsoSat : Prop where
  realize (p : W.IsoSatParams) {I : Type} (A B : I → W.C.Ob) (R : I → ℕ → W.G.Cut) :
    (∀ i, W.ApproxSpecIso vs (A i) (B i) (R i)) → ∃ e, W.IsoSatOut vs p A B R e

end OAI.NumberTheory.BSD.RADCOM.Coh
