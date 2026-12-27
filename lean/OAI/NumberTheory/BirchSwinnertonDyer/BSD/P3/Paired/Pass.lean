module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Passing subobjects along paired operators

Subobjects lane by lane. `Stable` gives the restriction to a paired
subcomplex.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type*} [AddCommGroup I] [One I] {R S : I → C}

/-- The operator passes each subobject into the indicated target
subobjects. -/
def Pass (x : Blocks R) (U V : ∀ i, Subobject (R i)) : Prop :=
  ∀ (t : Tag) i, MapsTo (x.get t i) (U i) (V (t.dst i))

/-- The corresponding subobject on a paired term. -/
abbrev Sums.total (s : Sums R) (U : ∀ i, Subobject (R i)) (j : I) :=
  (s j).subobj (U (j-1)) (U j)

section
variable {x x' : Blocks R} {y : Blocks S}
  {U U' V V' : ∀ i, Subobject (R i)}

namespace Pass

lemma get (h : Pass x U V) (t : Tag) (i : I) : MapsTo (x.get t i) (U i) (V (t.dst i)) := h t i
lemma a (h : Pass x U V) (i : I) : MapsTo (x.a i) (U i) (V (i+1)) := h .a i
lemma b (h : Pass x U V) (i : I) : MapsTo (x.b i) (U i) (V (i+1+1)) := h .b i
lemma c (h : Pass x U V) (i : I) : MapsTo (x.c i) (U i) (V (i+1)) := h .c i
lemma p (h : Pass x U V) (i : I) : MapsTo (x.p i) (U i) (V i) := h .p i

lemma mono_left (h : Pass x U V) (hu : U' ≤ U) : Pass x U' V :=
  fun t i => (h t i).mono_left (hu _)

lemma mono_right (h : Pass x U V) (hv : V ≤ V') : Pass x U V' :=
  fun t i => (h t i).mono_right (hv _)

lemma mono (h : Pass x U V) (hu : U' ≤ U) (hv : V ≤ V') : Pass x U' V' :=
  (h.mono_left hu).mono_right hv

lemma zero (U V : ∀ i, Subobject (R i)) : Pass 0 U V := by
  intro t i; rw [Blocks.zero_get]; exact MapsTo.zero ..

lemma basic (h : U ≤ V) : Pass (Blocks.basic R) U V := by
  intro t i; cases t
  · exact MapsTo.zero ..
  · exact MapsTo.zero ..
  · exact MapsTo.zero ..
  · exact MapsTo.of_le (h i)

lemma add (h : Pass x U V) (k : Pass x' U V) : Pass (x+x') U V := by
  intro t i; rw [Blocks.add_get]; exact (h t i).add (k t i)

lemma neg (h : Pass x U V) : Pass (-x) U V := by
  intro t i; rw [Blocks.neg_get]; exact (h t i).neg

lemma sub (h : Pass x U V) (k : Pass x' U V) : Pass (x-x') U V := by
  intro t i; rw [Blocks.sub_get]; exact (h t i).sub (k t i)

lemma of_sub_basic (h : Pass (x - Blocks.basic R) U V) (le : U ≤ V) : Pass x U V := by
  simpa using h.add (basic le)

lemma push {f : ∀ i, R i ⟶ S i} (h : Pass x U V) (g : Inter x y f) :
    Pass y (fun i => (U i).push (f i)) (fun i => (V i).push (f i)) :=
  fun t i => (h t i).sq_push (g.get t i).symm

lemma pull {f : ∀ i, S i ⟶ R i} (h : Pass x U V) (g : Inter y x f) :
    Pass y (fun i => (U i).pull (f i)) (fun i => (V i).pull (f i)) :=
  fun t i => (h t i).sq_pull (g.get t i)

lemma top (x : Blocks R) (U : ∀ i, Subobject (R i)) : Pass x U ⊤ :=
  fun _ _ => MapsTo.top ..

lemma bot (x : Blocks R) (U : ∀ i, Subobject (R i)) : Pass x ⊥ U :=
  fun _ _ => MapsTo.bot ..

lemma sup (h : Pass x U V) (k : Pass x U' V') : Pass x (U ⊔ U') (V ⊔ V') :=
  fun t i => (h t i).sup (k t i)

lemma inf (h : Pass x U V) (k : Pass x U' V') : Pass x (U ⊓ U') (V ⊓ V') :=
  fun t i => (h t i).inf (k t i)

section
variable [SharedCat.SubobjectComplete C] {ι : Sort*} {u v : ι → ∀ i, Subobject (R i)}

lemma iSup (h : ∀ a, Pass x (u a) (v a)) : Pass x (⨆ a, u a) (⨆ a, v a) := by
  intro t i
  rw [iSup_apply, iSup_apply]
  exact MapsTo.iSup fun a => h a t i

lemma iInf (h : ∀ a, Pass x (u a) (v a)) : Pass x (⨅ a, u a) (⨅ a, v a) := by
  intro t i
  rw [iInf_apply, iInf_apply]
  exact MapsTo.iInf fun a => h a t i
end

lemma mapsTo_block'_iff {i j j' k : I} (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k)) :
    MapsTo (x.block' h e h' s t) (s.subobj (U i) (U j)) (t.subobj (V j') (V k)) ↔
    MapsTo (x.a i) (U i) (V (i+1)) ∧ MapsTo (x.p j) (U j) (V j) ∧
    MapsTo (x.b i) (U i) (V (i+1+1)) ∧ MapsTo (x.c j) (U j) (V (j+1)) := by
  subst j' k j
  rw [Blocks.block'_rfl, Blocks.block, BinSum.mapsTo_mat]

lemma d (h : Pass x U V) (s : Sums R) (j : I) :
    MapsTo (x.d s j) (s.total U j) (s.total V (j+1)) :=
  (mapsTo_block'_iff ..).mpr ⟨h.a _, h.p _, h.b _, h.c _⟩

end Pass

lemma pass_iff (s : Sums R) :
    Pass x U V ↔ ∀ j, MapsTo (x.d s j) (s.total U j) (s.total V (j+1)) := by
  refine ⟨fun h => h.d s, fun h => ?_⟩
  simp only [Sums.total, Blocks.d, Pass.mapsTo_block'_iff] at h
  intro t i
  cases t
  · rw [← add_sub_cancel_right i 1]; exact (h (i+1)).1
  · rw [← add_sub_cancel_right i 1]; exact (h (i+1)).2.2.1
  · exact (h i).2.2.2
  · exact (h i).2.1

end

/-- A stable family of subobjects. -/
def Stable (X : Pair C I) (U : ∀ i, Subobject (X.R i)) : Prop :=
  Pass X.blocks U U

variable {X Y : Pair C I} {U : ∀ i, Subobject (X.R i)}

namespace Stable
variable (h : Stable X U)

lemma pass (h : Stable X U) : Pass X.blocks U U := h

lemma pull (h : Stable X U) (f : Y ⟶ X) :
    Stable Y (fun i => (U i).pull (f.f i)) :=
  h.pass.pull f.comm

lemma push (h : Stable X U) (f : X ⟶ Y) :
    Stable Y (fun i => (U i).push (f.f i)) :=
  h.pass.push f.comm

def blocks (h : Stable X U) : Blocks (fun i => (U i : C)) :=
  Blocks.of fun t i => (h.pass.get t i).restrict

lemma inter : Inter h.blocks X.blocks (fun i => (U i).arrow) :=
  .of_get (by intro t i; rw [blocks, Blocks.of_apply, MapsTo.restrict_arrow])

/-- Restriction to the stable family. -/
@[instance_reducible]
def restrict : Pair C I :=
  ⟨_, h.blocks, X.isDiff.of_mono h.inter⟩

/-- Inclusion of the restriction. -/
def arrow : h.restrict ⟶ X := ⟨_, h.inter⟩

@[simp] lemma arrow_f (i : I) : h.arrow.f i = (U i).arrow := rfl

instance : Mono h.arrow :=
  ⟨fun _ _ e => Pair.hom_ext fun i => (cancel_mono (U i).arrow).mp ((Pair.eval C i).congr_map e)⟩

def lift (f : Y ⟶ X) (hf : ∀ i, (U i).Factors (f.f i)) : Y ⟶ h.restrict :=
  ⟨fun i => (U i).factorThru _ (hf i), Inter.of_get fun t i => by
    rw [← cancel_mono (U (t.dst i)).arrow, assoc, ← h.arrow_f, ← h.arrow.comm.get,
      h.arrow_f, h.arrow_f, assoc, factorThru_arrow, factorThru_arrow_assoc, f.comm.get]⟩

@[simp]
lemma lift_f (f : Y ⟶ X) (hf : ∀ i, (U i).Factors (f.f i)) (i : I) :
    (h.lift f hf).f i = (U i).factorThru _ (hf i) := rfl

@[reassoc (attr := simp)]
lemma lift_arrow (f : Y ⟶ X) (hf : ∀ i, (U i).Factors (f.f i)) :
    h.lift f hf ≫ h.arrow = f :=
  Pair.hom_ext fun i => factorThru_arrow _ _ (hf i)

variable {V : ∀ i, Subobject (Y.R i)} (k : Stable Y V)

def map (f : X ⟶ Y) (hf : ∀ i, MapsTo (f.f i) (U i) (V i)) :
    h.restrict ⟶ k.restrict :=
  k.lift (h.arrow ≫ f) (fun i => (hf i).factors)

@[simp]
lemma map_f (f : X ⟶ Y) (hf : ∀ i, MapsTo (f.f i) (U i) (V i)) (i : I) :
    (h.map k f hf).f i = (hf i).restrict := rfl

@[reassoc (attr := simp)]
lemma map_arrow (f : X ⟶ Y) (hf : ∀ i, MapsTo (f.f i) (U i) (V i)) :
    h.map k f hf ≫ k.arrow = h.arrow ≫ f := k.lift_arrow ..

end Stable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired
