module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Arbitrary intersections of cuts on one object (when they exist)
agree with intersections on elements. -/
class HonestMeets (D : Sheet) : Prop where
  le_intersection (X : D.Ob) (s : Set (Set.Iic X.full)) (v : Set.Iic X.full)
    (hv : IsGLB s v) (x : D.El) (hx : x ∈ X.full)
    (hs : ∀ y ∈ s, x ∈ y.val) :
    x ∈ v.val

namespace UP

variable {ι : Type*}
variable (U : Ultrafilter ι) {C : ι → Sheet} [∀ i, (C i).Length]


/-- Bounded rank along the ultrafilter. -/
def Fits (X : ∀ i, (C i).Ob) : Prop :=
  ∃ b : ℝ, ∀ᶠ i in (U : Filter ι), (X i).rk ≤ b

/-- Arrow between objects of bounded rank. -/
structure FitsArr (f : ∀ i, (C i).Arr) : Prop where
  src : Fits U (fun i => (f i).src)
  tgt : Fits U (fun i => (f i).tgt)

/-- Cut supported in a standard finite union of bounded-rank fibers. -/
inductive FitsCut : (∀ i, (C i).Cut) → Prop
  | full {X : ∀ i, (C i).Ob} : Fits U X → FitsCut (fun i => (X i).full)
  | sup {A B} : FitsCut A → FitsCut B → FitsCut (fun i => A i ⊔ B i)
  | mono {A B} : FitsCut B → (∀ᶠ i in (U : Filter ι), A i ≤ B i) → FitsCut A

variable (C)

/-- Data presenting a rank ultraproduct `D`. -/
structure Data (D : Sheet) [D.Length] where
  ob : (∀ i, (C i).Ob) → D.Ob
  cut : (∀ i, (C i).Cut) → D.Cut
  arr : (∀ i, (C i).Arr) → D.Arr

  ob_congr {X Y} : (∀ᶠ i in (U : Filter ι), X i = Y i) → ob X = ob Y
  cut_congr {A B} : (∀ᶠ i in (U : Filter ι), A i = B i) → cut A = cut B
  arr_congr {f g} : (∀ᶠ i in (U : Filter ι), f i = g i) → arr f = arr g


  ob_reflect {X Y} : Fits U X → Fits U Y → ob X = ob Y →
    ∀ᶠ i in (U : Filter ι), X i = Y i

  ob_lift (X : D.Ob) : ∃ Y, Fits U Y ∧ ob Y = X
  cut_lift (A : D.Cut) : ∃ B, FitsCut U B ∧ cut B = A

  cut_len {A} : FitsCut U A → Tendsto (fun i => len (A i)) U (𝓝 (len (cut A)))

  cut_bot : cut (fun _ => ⊥) = ⊥
  cut_inf {A B} : FitsCut U A → FitsCut U B →
    cut (fun i => A i ⊓ B i) = cut A ⊓ cut B
  cut_sup {A B} : FitsCut U A → FitsCut U B →
    cut (fun i => A i ⊔ B i) = cut A ⊔ cut B
  cut_full {X} : Fits U X → cut (fun i => (X i).full) = (ob X).full

  src_arr (f) : (arr f).src = ob (fun i => (f i).src)
  tgt_arr (f) : (arr f).tgt = ob (fun i => (f i).tgt)

  ob_zero : ob (fun _ => 0) = 0
  arr_id {X} : Fits U X → arr (fun i => (X i).id) = (ob X).id
  arr_fst {X Y} : Fits U X → Fits U Y →
    arr (fun i => (X i).fst (Y i)) = (ob X).fst (ob Y)
  arr_snd {X Y} : Fits U X → Fits U Y →
    arr (fun i => (X i).snd (Y i)) = (ob X).snd (ob Y)


  arr_comp {g f} : FitsArr U g → FitsArr U f →
    arr (fun i => g i ⊚ f i) = arr g ⊚ arr f
  arr_add {f g} : FitsArr U f → FitsArr U g →
    arr (fun i => f i + g i) = arr f + arr g

  cut_map {f A} : FitsArr U f → FitsCut U A →
    cut (fun i => (f i).map (A i)) = (arr f).map (cut A)
  cut_comap {f A} : FitsArr U f → FitsCut U A →
    cut (fun i => (f i).comap (A i)) = (arr f).comap (cut A)

/-- A concrete realization. -/
structure Model where
  D : Sheet
  [length : D.Length]
  [ranked : D.Ranked]
  [honestMeets : D.HonestMeets]
  data : Data U C D

attribute [instance] Model.length Model.ranked Model.honestMeets

end UP

/-- Existence interface (implemented separately). -/
class UPTheory : Prop where
  exists_model {ι : Type 1} (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : Nonempty (UP.Model U C)

end OAI.NumberTheory.BSD.RADCOM.Sheet
