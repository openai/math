module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TLink
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} (L : Ultra U W V)

/-- Derived bundle laws. -/
class BundleLaws : Prop where
  d (a : L.BLink) : Tendsto (fun i => (W i).d (a.src i)) U (𝓝 (V.d a.tgt))
  slope (a : L.BLink) : Tendsto (fun i => (W i).slope (a.src i)) U (𝓝 (V.slope a.tgt))
  recover_iff {a : L.BLink} {X Y} :
    a.Recover X Y ↔
      a.g.Cut X Y ∧ (∀ᶠ i in U, (W i).Reg (a.src i) (X i)) ∧
        Adm U W (fun i => (W i).pre (a.src i) (X i)) ∧
        Adm U W (fun i => (W i).post (a.src i) (X i))
  arr (a b : L.BLink) {f : ∀ i, (W i).C.Arr} :
    (∀ᶠ i in U, f i :ₒ a.src i ⟶ b.src i) → a.Arr b f (a.arr b f)
  short {a b c : L.BLink} {f g f' g'} :
    a.Arr b f f' → b.Arr c g g' →
    (∀ᶠ i in U, ShortExact (f i) (g i)) → ShortExact f' g'
  unique {A A' l B B'} :
    L.Pass A l B → L.Pass A' l B' → (∀ᶠ i in U, A i = A' i) → B = B'

/-- Derived torsion-cut laws. -/
class CutLaws [L.FractionLaws] : Prop where
  total (x : L.TLink) {F : ∀ i, (W i).C.Cut} :
    (∀ᶠ i in U, F i ≤ (x.src i).full) → ∃ G, x.Cut F G
  mono {x : L.TLink} {F F' G G'} :
    x.Cut F G → x.Cut F' G' → (∀ᶠ i in U, F i ≤ F' i) → G ≤ G'
  charge {x : L.TLink} {F G} : x.Cut F G →
    Tendsto (fun i => (W i).charge (F i)) U (𝓝 (V.charge G))
  bot (x : L.TLink) : x.Cut ⊥ ⊥
  full (x : L.TLink) : x.Cut (fun i => (x.src i).full) x.tgt.full
  sup {x : L.TLink} {F F' G G'} :
    x.Cut F G → x.Cut F' G' → x.Cut (F ⊔ F') (G ⊔ G')
  inf {x : L.TLink} {F F' G G'} :
    x.Cut F G → x.Cut F' G' → x.Cut (F ⊓ F') (G ⊓ G')
  box {x y : L.TLink} {F F' G G'} :
    x.Cut F G → y.Cut F' G' →
    (x.plus y).Cut
      (fun i => (x.src i).box (y.src i) (F i) (F' i)) (x.tgt.box y.tgt G G')
  mul {x y : L.TLink} {F F' G G'} :
    x.Cut F G → y.Cut F' G' → (x * y).Cut (F * F') (G * G')
  mul_left (a : L.BLink) {x : L.TLink} {F G} :
    x.Cut F G →
    (x.mulLeft a).Cut (fun i => (a.src i).full * F i) (a.tgt.full * G)
  mul_right (a : L.BLink) {x : L.TLink} {F G} :
    x.Cut F G →
    (x.mulRight a).Cut (fun i => F i * (a.src i).full) (G * a.tgt.full)
  square {x y : L.TLink} {f f' g g'} :
    x.num.Arr y.num f f' →
    (∀ᶠ i in U, (g i :ₒ x.src i ⟶ y.src i) ∧ g i ⊚ x.p i = y.p i ⊚ f i) →
    (g' :ₒ x.tgt ⟶ y.tgt) → g' ⊚ x.q = y.q ⊚ f' →
    x.Arr y g g'

/-- Derived torsion-arrow laws. -/
class ArrowLaws [L.FractionLaws] : Prop where
  total (x y : L.TLink) {f : ∀ i, (W i).C.Arr} :
    (∀ᶠ i in U, f i :ₒ x.src i ⟶ y.src i) → ∃ g, x.Arr y f g
  map {x y : L.TLink} {f g F G} :
    x.Arr y f g → x.Cut F G → y.Cut (fun i => (f i).map (F i)) (g.map G)
  comap {x y : L.TLink} {f g F G} :
    x.Arr y f g → y.Cut F G → x.Cut (fun i => (f i).comap (F i)) (g.comap G)
  plus {x y x' y' : L.TLink} {f g f' g'} :
    x.Arr y f g → x'.Arr y' f' g' →
    (x.plus x').Arr (y.plus y') (fun i => f i ⊞ f' i) (g ⊞ g')
  comp {x y z : L.TLink} {f g f' g'} :
    y.Arr z g g' → x.Arr y f f' → x.Arr z (fun i => g i ⊚ f i) (g' ⊚ f')
  mul {x y x' y' : L.TLink} {f g f' g'} :
    x.Arr y f g → x'.Arr y' f' g' →
    (x * x').Arr (y * y') (f * f') (g * g')
  mul_left {a b : L.BLink} {x y : L.TLink} {f g f' g'} :
    a.Arr b f g → x.Arr y f' g' →
    (x.mulLeft a).Arr (y.mulLeft b) (f * f') (g * g')
  mul_right {a b : L.BLink} {x y : L.TLink} {f g f' g'} :
    x.Arr y f g → a.Arr b f' g' →
    (x.mulRight a).Arr (y.mulRight b) (f * f') (g * g')
  incl {x : L.TLink} {F G} (h : x.Cut F G) :
    h.sub.Arr x (fun i => (x.src i).incl (F i)) (x.tgt.incl G)
  proj {x : L.TLink} {F G} (h : x.Cut F G) :
    x.Arr h.quot (fun i => (x.src i).proj (F i)) (x.tgt.proj G)

/-- Derived place laws. -/
class PlaceLaws [L.FractionLaws] : Prop where
  exists_lines (v : ∀ i, (W i).Place) (r : ℝ) :
    (∀ᶠ i in U, (v i).weight = r) → ∃ w, L.Lines v w
  coprime {v v' w w'} :
    L.Lines v w → L.Lines v' w' →
    (∀ᶠ i in U, (v i).Coprime (v' i)) → w.Coprime w'
  red_surj {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {G} :
    G ≤ (w.red h a.tgt).full → ∃ F, (p.red hh a).Cut F G
  spec_reg {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {X Y} :
    a.g.Cut X Y →
    (∀ᶠ i in U, (v i).Dom (a.src i) (X i)) → V.Reg a.tgt Y →
    (p.red hh a).Cut (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y)
  exists_specializes (v : ∀ i, (W i).Place) (r : ℝ) :
    (∀ᶠ i in U, (v i).weight = r) → (∀ᶠ i in U, (v i).Extended) →
    ∃ w, L.Specializes v w

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

variable {ι : Type u} [Small.{1} ι] [UPTheory]

/-- A witness for V as unrestricted ultraproduct of the W i.
See `Ultra` for the primitive data; includes derived laws. -/
structure Limit (U : Ultrafilter ι) (W : ι → Coh) (V : Coh)
    extends Ultra U W V where
  [bundleLaws : toUltra.BundleLaws]
  [fractionLaws : toUltra.FractionLaws]
  [cutLaws : toUltra.CutLaws]
  [arrowLaws : toUltra.ArrowLaws]
  [placeLaws : toUltra.PlaceLaws]
  formComplete : V.FormComplete
  torComplete : V.TorComplete

namespace Limit
attribute [instance] bundleLaws fractionLaws cutLaws arrowLaws placeLaws

/-- Upgrade conclusion packed as a Prop, preserving definitional
equalities in the upgrade constructor below. -/
structure Complete {U : Ultrafilter ι} {W : ι → Coh} {V} (L : Ultra U W V) : Prop where
  [bundleLaws : L.BundleLaws]
  [fractionLaws : L.FractionLaws]
  [cutLaws : L.CutLaws]
  [arrowLaws : L.ArrowLaws]
  [placeLaws : L.PlaceLaws]
  formComplete : V.FormComplete
  torComplete : V.TorComplete

/-- Limit construction service. -/
class Theory : Prop where
  complete {ι : Type u} [Small.{1} ι] [UPTheory]
    {U : Ultrafilter ι} [FreeUl U] {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) :
    Complete L
  exists_over {ι : Type u} [Small.{1} ι] [UPTheory]
    (U : Ultrafilter ι) [FreeUl U] (W : ι → Coh) [∀ i, (W i).Core]
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
      [G.Tag] [G.Length] [G.Ranked] [G.ProductLength] [G.FreeShape]
    (g : (UP U (fun i => (W i).G)).Map G)
      [g.Total] [g.PP] [g.Sym] [g.IsEquiv] [g.LengthPreserving] :
    ∃ O : Coh.Over G, ∃ _ : O.coh.Core,
      ∃ P, Ultra.PassLaw U W O.coh g P
  exists_limit {ι : Type u} [Small.{1} ι] [UPTheory]
    (U : Ultrafilter ι) [FreeUl U] (W : ι → Coh) [∀ i, (W i).Core] :
    ∃ V : Coh, ∃ _ : V.Core, Nonempty (Limit U W V)

/-- Constructor from primitive data. -/
def ofUltra [Theory.{u}] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Ultra U W V) : Limit U W V :=
  { Theory.complete L with toUltra := L }

end Limit
end OAI.NumberTheory.BSD.RADCOM.Coh
