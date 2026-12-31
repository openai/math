module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Compact supports and change of variables

We will want to integrate in local coordinates in the box frequency
calculus (ADS qecho). Here are tools and contract:

* `PackedZ f S`: nonzero set fits within `S` compactly;
* `LiftsOn.unpack`: liftability through a cutoff;
* `ChangeTheory`: change of variables for a regular local equivalence,
  with the absolute determinant as usual.

In the proof we don't lift to genuine local equivalences; the idea
is to examine a mollified double integral and specialize the small
scale to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ## Detection against compacta -/

section

variable {X A R S : Type} [Reps X R] [Reps A S] {U : Set X} {s : Set A}

namespace DetectOn

theorem packed_forall {P : X × A → Prop} (h : DetectOn (U ×ˢ s) P) (hs : CompactZ s) :
    DetectOn U (fun x => ∀ a ∈ s, P (x, a)) :=
  let ⟨_, m⟩ := hs
  h.forall_compact _ (fun _ hx => m.sound hx) (fun _ ha => (m.complete ha).imp fun _ => And.symm)

theorem packed_exists {P : X × A → Prop} (h : DetectOn (U ×ˢ s) P) (hs : CompactZ s) :
    DetectOn U (fun x => ∃ a ∈ s, P (x, a)) :=
  let ⟨_, m⟩ := hs
  h.exists_compact _ (fun _ hx => m.sound hx) (fun _ ha => (m.complete ha).imp fun _ => And.symm)

variable [Zoom] [KClose A] [model : KModel A] {f g : X → A}

theorem kModel_ne (hf : LiftsOn f U) (hg : LiftsOn g U) : DetectOn U (fun x => f x ≠ g x) :=
  let ⟨_, hd, hd0, _⟩ := model.dist
  (neK (hd.comp (hf.pair hg) (Set.mapsTo_univ ..)) (.const 0)).congr fun _ _ =>
    (hd0 ..).not

theorem kModel_kBall (hf : LiftsOn f U) (hg : LiftsOn g U) (p : ℝ) :
    DetectOn U (fun x => f x ∈ kBall p (g x)) :=
  let ⟨_, hd, _, hdc⟩ := model.dist
  (highK (hd.comp (hf.pair hg) (Set.mapsTo_univ ..)) p).congr fun _ _ =>
    exists_congr fun _ => and_congr_right fun _ => hdc ..

theorem packed_notMem (hf : LiftsOn f U) (hs : CompactZ s) :
    DetectOn U (fun x => f x ∉ s) := by
  have h : DetectOn (U ×ˢ s) (fun z => f z.1 ≠ z.2) :=
    kModel_ne (hf.comp (.fst .id) (fun _ h => h.1)) (.snd .id)
  exact (h.packed_forall hs).congr fun _ _ =>
    ⟨fun h hx => h _ hx rfl, fun h _ ha e => h (e.symm ▸ ha)⟩

theorem packed_kThick (hf : LiftsOn f U) (hs : CompactZ s) (p : ℝ) :
    DetectOn U (fun x => f x ∈ kThick p s) :=
  packed_exists (kModel_kBall (hf.comp (.fst .id) (fun _ h => h.1)) (.snd .id) p) hs

end DetectOn
end

/-! ## Packaged compact support -/

section

variable {X Y R S : Type} [Reps X R] [Zero Y]

/-- The support is compactly contained. Nonzero values **globally**,
not just within the specified set, must be contained. -/
def PackedZ (f : X → Y) (U : Set X) : Prop :=
  ∃ s, CompactZ s ∧ s ⊆ U ∧ ∀ x, f x ≠ 0 → x ∈ s

namespace PackedZ

variable {f : X → Y} {U : Set X}

theorem mem (h : PackedZ f U) {x} (hn : f x ≠ 0) : x ∈ U :=
  let ⟨_, _, hs, h⟩ := h
  hs (h x hn)

theorem eq_zero (h : PackedZ f U) {x} (hx : x ∉ U) : f x = 0 :=
  not_ne_iff.mp fun hn => hx (h.mem hn)

theorem mono (h : PackedZ f U) {V} (hs : U ⊆ V) : PackedZ f V :=
  let ⟨_, hc, hu, h⟩ := h
  ⟨_, hc, hu.trans hs, h⟩

theorem support (h : PackedZ f U) : SupportZ f U :=
  let ⟨_, hc, hu, h⟩ := h
  ⟨_, hc, hu, fun _ _ => h _⟩

theorem compact (h : PackedZ f U) : HasCompactSupportZ f :=
  (h.mono (Set.subset_univ _)).support

theorem of_support {B : Type} [Zero B] (h : PackedZ f U) {g : X → B}
    (hg : ∀ x, f x = 0 → g x = 0) :
    PackedZ g U :=
  let ⟨_, hc, hu, h⟩ := h
  ⟨_, hc, hu, fun x hx => h x fun e => hx (hg x e)⟩

theorem transport [GenericTheory] {A B : Type} [Reps A S] [Zero B] (h : PackedZ f U)
    {g : A → B} {i : X → A} {V : Set A} (hi : LiftsOn i U) (hm : Set.MapsTo i U V)
    (hg : ∀ a, g a ≠ 0 → ∃ x, f x ≠ 0 ∧ i x = a) :
    PackedZ g V :=
  let ⟨_, hc, hu, h⟩ := h
  ⟨_, hc.image (hi.mono hu), Set.image_subset_iff.mpr (fun _ hx => hm (hu hx)), fun a ha =>
    let ⟨_, hx, e⟩ := hg a ha
    ⟨_, h _ hx, e⟩⟩

end PackedZ

theorem SupportZ.indicator_packed {f : X → Y} {U} (h : SupportZ f U) :
    PackedZ (U.indicator f) U := by
  obtain ⟨_, hc, hu, h⟩ := h
  refine ⟨_, hc, hu, fun x hx => ?_⟩
  by_cases hx' : x ∈ U
  · rw [Set.indicator_of_mem hx'] at hx
    exact h x hx' hx
  · exact (hx (Set.indicator_of_notMem hx' f)).elim

variable [Zoom] [Reps Y S]

/-- Liftability stays true off the region because there's buffer to the compactum. -/
theorem LiftsOn.unpack {A T : Type} [Reps A T] [KClose A] [KModel A] {g : X → A}
    {U : Set X} {V s : Set A} {f : X → Y}
    (hg : LiftsOn g U) (hf : LiftsOn f {x | x ∈ U ∧ g x ∈ V})
    (hw : ∃ p, kThick p V ⊆ V)
    (hs : CompactZ s) (hv : s ⊆ V) (h : ∀ x ∈ U, f x ≠ 0 → g x ∈ s) :
    LiftsOn f U := by
  obtain ⟨p, hw⟩ := hw
  apply glue₂ (.packed_kThick hg hs p) (.packed_notMem hg hs)
  · intro x _
    exact (em _).imp_left (fun hx => subset_kThick hx)
  · exact hf.mono fun _ hx => ⟨hx.1, hw (kThick_mono hv hx.2)⟩
  · exact (const 0).congr fun x hx =>
      (not_ne_iff.mp fun hn => hx.2 (h x hx.1 hn)).symm

theorem PackedZ.lifts [KClose X] [KModel X] {U} {f : X → Y}
    (h : PackedZ f U) (hw : ∃ p, kThick p U ⊆ U) (hf : LiftsOn f U) :
    Lifts f :=
  let ⟨_, hs, hv, h⟩ := h
  LiftsOn.id.unpack (hf.mono fun _ hx => hx.2) hw hs hv (fun _ _ => h _)

end

/-! ## Cartesian change of variables -/

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

section

variable [Zoom] {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]

/-- Matrix of the derivative using Cart coordinates; determinant. -/
def jacZ [Cart A] (f : A → A) (x : A) : K :=
  open Classical in
  letI := Fintype.ofFinite (Cart.Index A)
  Matrix.det (Matrix.of fun i j => Cart.coord (difZ f x (Cart.unit j)) i)

variable [Cart A] [Reps A R]

/-- Regular equivalence on wide sets. -/
structure ChangeZ (f g : A → A) (U V : Set A) : Prop where
  wide : WideZ U
  wide' : WideZ V
  maps : Set.MapsTo f U V
  maps' : Set.MapsTo g V U
  left : Set.LeftInvOn g f U
  right : Set.LeftInvOn f g V
  smooth : SmoothZ f U
  smooth' : SmoothZ g V

theorem ChangeZ.symm {f g : A → A} {U V} (h : ChangeZ f g U V) :
    ChangeZ g f V U :=
  ⟨h.wide', h.wide, h.maps', h.maps, h.right, h.left, h.smooth', h.smooth⟩

end

local macro "∀shape " A:ident R:ident ", " e:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
     [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $e)

local macro "∀chg " A:ident R:ident F:ident G:ident U:ident V:ident ", " e:term : term =>
  `(∀ [Zoom], ∀shape $A $R, ∀ {$F $G : $A → $A} {$U $V}, ChangeZ $F $G $U $V → $e)

class ChangeTheory : Prop where
  cov : ∀chg A R F G U V, ∀shape B S, ∀ {f : A → B},
    LiftsOn f V → PackedZ f V →
    integralZ volumeZ f = integralZ volumeZ (U.indicator fun x => |jacZ F x| • f (F x))

  mul_jac : ∀chg A R F G U V, ∀ {x}, x ∈ U → jacZ G (F x) * jacZ F x = 1

  lifts_jac : ∀chg A R F G U V, LiftsOn (jacZ F) U

  hol_abs_jac : ∀chg A R F G U V,
    Hol F U → Hol G V → Hol (fun x => |jacZ F x|) U

namespace ChangeZ

export ChangeTheory (cov mul_jac lifts_jac hol_abs_jac)

end ChangeZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
