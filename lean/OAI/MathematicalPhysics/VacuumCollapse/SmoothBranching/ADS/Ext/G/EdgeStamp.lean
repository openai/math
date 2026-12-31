module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.EdgeLetter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FactorsAt

/-!
# Variations through the stamps

Passage of variations through the finite-jet formulas, including
complexification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section
open scoped Extensions.Matrix

open ZoomCalc Set
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

namespace Letter

/-! ## Factorizations -/

section

variable [ArcTheory]

theorem bundle_affine {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {x : KV 4} {f g : KV 4 → Y} (hf : HolAt f x) (hg : HolAt g x) (t : K) :
    HolAt (f + t • g) x ∧
      bundle x (f + t • g) = bundle x f + t • bundle x g := by
  have ht : HolAt (t • g) x := (HolAt.const t).smul hg
  exact ⟨hf.add ht, by rw [bundle_add hf ht, bundle_smul hg]⟩

theorem bundleOpt_affine {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    (s : Stage) {x : TS K} {f g : OptFields Y} (hf : HolAt f.2 x) (hg : HolAt g.2 x) (t : K) :
    HolAt (f + t • g).2 x ∧
      bundleOpt s x (f + t • g) = bundleOpt s x f + t • bundleOpt s x g := by
  have ht : HolAt (t • g).2 x := (HolAt.const t).smul hg
  exact ⟨hf.add ht, by rw [bundleOpt_add s hf ht, bundleOpt_smul s hg]⟩

theorem ein_factorsAt {x : KV 4} {g : KV 4 → Sq 4 K} (hg : HolAt g x) :
    FactorsAt (fun g => WAction.B omega g x) g {h | HolAt h x} (ein x) (bundle x) :=
  .global hg (fun _ hf _ hv => bundle_affine hf hv) fun _ hf => ein_eq hf

theorem fabric_factorsAt (s : Stage) {x : KV 4} {y : KV 4 → Paint K} (hy : HolAt y x) :
    FactorsAt (fun y => s.seed.drum.fabric y x) y {v | HolAt v x}
      (fabric s x) (bundle x) :=
  .global hy (fun _ hf _ hv => bundle_affine hf hv) fun _ _ => rfl

theorem opt_factorsAt (s : Stage) (loft : TS K → K) {x : TS K}
    {y : OptFields K} (hy : HolAt y.2 x) :
    FactorsAt (fun v => s.booth.kl v.1 v.2 (clean loft) x) y {v | HolAt v.2 x}
      (opt s loft x) (bundleOpt s x) :=
  .global hy (fun _ hf _ hv => bundleOpt_affine s hf hv) fun _ _ => rfl

theorem Stamps.yy_factorsAt {d : Day} (h : Stamps d) {x : KV 4} (hx : x ∈ Yard)
    {y : KV 4 → Paint K} (hy : HolAt y x) (hd : bundle x y ∈ disc 1000 (yJet d x)) :
    FactorsAt (fun y => d.seed.drum.wave d.seed.ink y x) y {v | HolAt v x}
      (Letter.yy d.toStage x) (bundle x) :=
  .localize hy (fun _ hf _ hv => bundle_affine hf hv)
    fun _ hv hdv => h.yy_eq hx hv (disc_subset hd hdv)

end
end Letter

/-! ## Variations -/

namespace FactorsAt

open Letter
open Tint (re im)
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B]

section

variable {X Y A C : Type} [AddCommGroup X] [Module K X] [Hue X A] [Tint A X]
  [AddCommGroup Y] [Module K Y] [Hue Y C] [Tint C Y]
  {f : X → B} {y : X} {V : Set X} {g : Y → B} {j : X → Y}

theorem coin [PriceGroup B] (h : FactorsAt f y V g j) {u : A}
    (hu : re u ∈ V ∧ im u ∈ V) :
    Letter.coin f y u = Letter.coin g (j y) (tint j u) := by
  rw [Letter.coin, Letter.coin, tint, Tint.re_pack, Tint.im_pack]
  exact congrArg₂ _ (h.difZ₂ hu.1 hu.1) (h.difZ₂ hu.2 hu.2)

theorem prepaid [Arcs B] [Cart B] (h : FactorsAt f y V g j)
    {μ : MeasureZ (Label K)} {u : Label K → Bool → A}
    (hu : ∀ l ∈ μ.set, ∀ i, re (u l i) ∈ V ∧ im (u l i) ∈ V) :
    G.prepaid μ f y u = G.prepaid μ g (j y) (fun l i => tint j (u l i)) :=
  congrArg₂ _ h.value <| integralZ_congr fun l hl =>
    Finset.sum_congr rfl fun i _ => h.coin (hu l hl i)

end

variable [ArcTheory] {Y Z W : Type}
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Tint Z Y] [Tint.Plus Z Y] [Tint.Via K Z Y] [Hue Y Z]

section

variable {x : KV 4} {y : KV 4 → Y}
  {f : (KV 4 → Y) → B} {g : Bundle Y → B} {u v w : KV 4 → Z}

omit [ArcTheory] [Hue Y Z] in
private theorem parts_bundle (hv : HolAt v x) :
    re v ∈ {v | HolAt v x} ∧ im v ∈ {v | HolAt v x} :=
  ⟨hv.linear ((LinearMap.fst ..).comp (Tint.axes K Z).toLinearMap),
    hv.linear ((LinearMap.snd ..).comp (Tint.axes K Z).toLinearMap)⟩

variable (h : FactorsAt f y {v | HolAt v x} g (bundle x))
include h

theorem coin_bundle [PriceGroup B] (hu : HolAt u x) :
    Letter.coin f y u = Letter.coin g (bundle x y) (bundle x u) := by
  rw [h.coin (parts_bundle hu), tint_bundle hu]

theorem prepaid_bundle [Arcs B] [Cart B]
    {μ : MeasureZ (Label K)} {U : Label K → Bool → KV 4 → Z}
    (hu : ∀ l ∈ μ.set, ∀ i, HolAt (U l i) x) :
    G.prepaid μ f y U = G.prepaid μ g (bundle x y) (fun l i => bundle x (U l i)) :=
  congrArg₂ _ h.value <| integralZ_congr fun l hl =>
    Finset.sum_congr rfl fun i _ => h.coin_bundle (hu l hl i)

variable [PriceGroup B] [Hue B W] [Tint W B]

theorem var1_bundle (hu : HolAt u x) :
    G.var1 f y u = G.var1 g (bundle x y) (bundle x u) := by
  rw [h.var1 (parts_bundle hu), tint_bundle hu]

theorem var2_bundle (hu : HolAt u x) (hv : HolAt v x) :
    G.var2 f y u v = G.var2 g (bundle x y) (bundle x u) (bundle x v) := by
  rw [h.var2 (parts_bundle hu) (parts_bundle hv),
    tint_bundle hu, tint_bundle hv]

theorem var3_bundle (hu : HolAt u x) (hv : HolAt v x) (hw : HolAt w x) :
    G.var3 f y u v w = G.var3 g (bundle x y) (bundle x u) (bundle x v) (bundle x w) := by
  rw [h.var3 (parts_bundle hu) (parts_bundle hv) (parts_bundle hw),
    tint_bundle hu, tint_bundle hv, tint_bundle hw]

end

section

variable {s : Stage} {x : TS K} {y : OptFields Y}
  {f : OptFields Y → B} {g : BundleOpt Y → B} {u v w : OptFields Z}

omit [ArcTheory] [Hue Y Z] in
private theorem parts_bundleOpt (hv : HolAt v.2 x) :
    re v ∈ {v | HolAt v.2 x} ∧ im v ∈ {v | HolAt v.2 x} :=
  ⟨hv.linear ((LinearMap.fst ..).comp (Tint.axes K Z).toLinearMap),
    hv.linear ((LinearMap.snd ..).comp (Tint.axes K Z).toLinearMap)⟩

variable (h : FactorsAt f y {v | HolAt v.2 x} g (bundleOpt s x))
include h

theorem coin_bundleOpt [PriceGroup B] (hu : HolAt u.2 x) :
    Letter.coin f y u = Letter.coin g (bundleOpt s x y) (bundleOpt s x u) := by
  rw [h.coin (parts_bundleOpt hu), tint_bundleOpt s hu]

theorem prepaid_bundleOpt [Arcs B] [Cart B]
    {μ : MeasureZ (Label K)} {U : Label K → Bool → OptFields Z}
    (hu : ∀ l ∈ μ.set, ∀ i, HolAt (U l i).2 x) :
    G.prepaid μ f y U = G.prepaid μ g (bundleOpt s x y) (fun l i => bundleOpt s x (U l i)) :=
  congrArg₂ _ h.value <| integralZ_congr fun l hl =>
    Finset.sum_congr rfl fun i _ => h.coin_bundleOpt (hu l hl i)

variable [PriceGroup B] [Hue B W] [Tint W B]

theorem var1_bundleOpt (hu : HolAt u.2 x) :
    G.var1 f y u = G.var1 g (bundleOpt s x y) (bundleOpt s x u) := by
  rw [h.var1 (parts_bundleOpt hu), tint_bundleOpt s hu]

theorem var2_bundleOpt (hu : HolAt u.2 x) (hv : HolAt v.2 x) :
    G.var2 f y u v = G.var2 g (bundleOpt s x y) (bundleOpt s x u) (bundleOpt s x v) := by
  rw [h.var2 (parts_bundleOpt hu) (parts_bundleOpt hv),
    tint_bundleOpt s hu, tint_bundleOpt s hv]

theorem var3_bundleOpt (hu : HolAt u.2 x) (hv : HolAt v.2 x) (hw : HolAt w.2 x) :
    G.var3 f y u v w =
      G.var3 g (bundleOpt s x y) (bundleOpt s x u) (bundleOpt s x v) (bundleOpt s x w) := by
  rw [h.var3 (parts_bundleOpt hu) (parts_bundleOpt hv) (parts_bundleOpt hw),
    tint_bundleOpt s hu, tint_bundleOpt s hv, tint_bundleOpt s hw]

end

end FactorsAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
