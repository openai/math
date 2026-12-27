module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Statement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cylinder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2
open SharedCat Colors

structure SensorAtlas where
  u : Factorial
  J : Joint u
  b : ℝ
  pos : 0 < b

namespace SensorAtlas

variable (A : SensorAtlas)

abbrev ref := A.b • Pole.H

section Local

variable {ι : Type} [Finite ι] (D : ι → Pole)

abbrev L := Subobject (A.J.W.boxObj D)

abbrev readings := A.J.W.onRect A.J.j D

abbrev Sensor (x : A.L D) := IsSensor (A.readings D) x

/-- A local sensor. -/
structure Eye where
  val : A.L D
  sensor : A.Sensor D val

theorem Eye.ext {x y : A.Eye D} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : Small.{0} (A.Eye D) := by
  let e := equivShrink.{0} (ι × (Cell ⊕ JetIndex))
  let v := A.readings D ∘ e.symm
  have hv i : Readable v (A.readings D i) := by
    simpa [v] using Readable.atom v (e i)
  choose f hf using fun x : A.Eye D => (x.sensor.transfer hv).seq
  refine small_of_injective (f := f) (fun x y h => Eye.ext _ _ ?_)
  exact tendsto_nhds_unique (hf x) (by rw [h]; exact hf y)

end Local

theorem size_top {ι : Type} [Fintype ι] (D : ι → Pole) :
    size (⊤ : A.L D) = ∏ i, (D i).width⁺ := by
  rw [SharedCat.size_top, Wire.boxObj, len_tensorPi]
  exact Finset.prod_congr rfl (fun _ _ => A.J.standard _)

theorem width_ref : A.ref.width = A.b := by simp [ref]

theorem size_ref {ι : Type} [Unique ι] :
    size (⊤ : A.L (fun _ : ι => A.ref)) = A.b := by
  rw [size_top]
  simp [posPart_eq_self.mpr A.pos.le]

/-- A presentation of a block type. -/
structure Spec (n : ℕ) where
  pole : Fin (n+1) → Pole
  eye : A.Eye pole
  pos : 0 < size eye.val

namespace Spec

variable {A} {n : ℕ} {s t u : A.Spec n}

instance : Small.{0} (A.Spec n) := by
  let f : A.Spec n → Σ D : Fin (n+1) → Pole, A.Eye D := fun s => ⟨s.pole,s.eye⟩
  refine small_of_injective (f := f) ?_
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
  cases e
  rfl

attribute [local instance 2000] Preorder.smallCategory

def widen (s : A.Spec n) {D} (h : s.pole ≤ D) : A.L D :=
  s.eye.val.push ((A.J.W.rect _).incl h)

def Like (s t : A.Spec n) : Prop :=
  ∃ D, ∃ h : s.pole ≤ D, ∃ k : t.pole ≤ D, s.widen h = t.widen k

theorem enlarge {D E} {h : s.pole ≤ D} {k : t.pole ≤ D}
    (e : s.widen h = t.widen k) (p : D ≤ E) :
    s.widen (h.trans p) = t.widen (k.trans p) := by
  have a := congrArg (Subobject.push ((A.J.W.rect _).incl p)) e
  rwa [widen,widen,← Subobject.push_comp,← Subobject.push_comp,
    Sheet.incl_trans, Sheet.incl_trans] at a

theorem Like.trans (p : Like s t) (q : Like t u) : Like s u := by
  obtain ⟨D,h,_,e⟩ := p
  obtain ⟨E,_,k,f⟩ := q
  exact ⟨D ⊔ E,h.trans le_sup_left,k.trans le_sup_right,
    (enlarge e le_sup_left).trans (enlarge f le_sup_right)⟩

instance setoid : Setoid (A.Spec n) where
  r := Like
  iseqv :=
    ⟨fun _ => ⟨_,le_rfl,le_rfl,rfl⟩,
      fun ⟨_,h,k,e⟩ => ⟨_,k,h,e.symm⟩, Like.trans⟩

end Spec

/-- Block types. -/
abbrev Palette := (n : ℕ) × Quotient (Spec.setoid (A := A) (n := n))

def Spec.color {A : SensorAtlas} {n} (s : A.Spec n) : A.Palette := ⟨n,⟦s⟧⟩

def refSpec : A.Spec 0 :=
  ⟨fun _ => A.ref, ⟨⊤, IsSensor.top _⟩, lt_of_lt_of_eq A.pos (A.size_ref (ι := Fin 1)).symm⟩

def Code := Shrink.{0} {c // c ≠ A.refSpec.color}
abbrev Hue := Option A.Code

open scoped Classical in
def palette : A.Hue ≃ A.Palette :=
  (Equiv.optionCongr (equivShrink _).symm).trans (Equiv.optionSubtypeNe _)

/-- Chosen presentations, one per type. -/
def spec : A.Hue → (n : ℕ) × A.Spec n
  | none => ⟨0,A.refSpec⟩
  | some c => ⟨_, (A.palette (some c)).2.out⟩

theorem spec_color (c) : (A.spec c).2.color = A.palette c := by
  cases c with
  | none => rfl
  | some c => exact congrArg (Sigma.mk _) (A.palette (some c)).2.out_eq

def weight (c : A.Hue) := size (A.spec c).2.eye.val

theorem weight_pos (c) : 0 < A.weight c := (A.spec c).2.pos

theorem weight_none : A.weight none = A.b := A.size_ref (ι := Fin 1)

def C : Colors where
  Hue := A.Hue
  Arity c := Fin ((A.spec c).1+1)

abbrev Block := A.C.Block
abbrev Axis := A.C.Axis
abbrev Patch := A.C.Patch

def mass (X : A.Patch) := ∏ b ∈ X, A.weight b.1

theorem mass_pos (X) : 0 < A.mass X := Finset.prod_pos fun _ _ => A.weight_pos _

@[simp] theorem mass_empty : A.mass ∅ = 1 := Finset.prod_empty
@[simp] theorem mass_singleton (b) : A.mass {b} = A.weight b.1 := Finset.prod_singleton _ _

open scoped Classical

theorem mass_union {X Y} (d : Disjoint X Y) : A.mass (X ∪ Y) = A.mass X * A.mass Y :=
  Finset.prod_union d

theorem mass_sdiff {X Y : A.Patch} (h : X ⊆ Y) : A.mass (Y \ X) * A.mass X = A.mass Y :=
  Finset.prod_sdiff h

structure Plan (ι : Type) where
  X : A.Patch
  pos : ι ↪ A.Axis
  range : Set.range pos = axes X

structure Frame where
  I : Type
  [finite : Finite I]
  plan : A.Plan I
  pole : I → Pole

attribute [instance] Frame.finite

variable {A} {ι κ : Type}

namespace Plan

variable (m : A.Plan ι)

abbrev frame [Finite ι] (D : ι → Pole) : A.Frame := ⟨ι,m,D⟩

theorem hit (i) : (m.pos i).1 ∈ m.X := by
  rw [← mem_axes,← m.range]
  exact ⟨_,rfl⟩

theorem covers {j : A.Axis} (h : j.1 ∈ m.X) : ∃ i, m.pos i = j :=
  show j ∈ Set.range _ from m.range.symm ▸ mem_axes.mpr h

theorem covers_block {b} (h : b ∈ m.X) : ∃ i, (m.pos i).1 = b := by
  obtain ⟨i,e⟩ := m.covers (j := ⟨b,Classical.ofNonempty⟩) h
  exact ⟨i,by rw [e]⟩

theorem subset {n : A.Plan κ} (h : ∀ i, ∃ j, n.pos j = m.pos i) : m.X ⊆ n.X := by
  intro b hb
  obtain ⟨i,rfl⟩ := m.covers_block hb
  obtain ⟨j,e⟩ := h i
  rw [← e]
  exact n.hit j

theorem ext {m n : A.Plan ι} (h : ∀ i, m.pos i = n.pos i) : m = n := by
  have eq := Finset.Subset.antisymm (m.subset (n := n) (fun i => ⟨i,(h i).symm⟩))
    (n.subset fun i => ⟨_,h i⟩)
  cases m; cases n; congr
  exact DFunLike.ext _ _ h

theorem place {T : Set A.Block} (hT : Room T) (n : A.Plan ι)
    (hm : Away m.X T) (hn : Away n.X T) :
    ∃ g ∈ allowed T, Good g.val m.X n.X ∧ ∀ i, g.val (m.pos i) = n.pos i := by
  let e (m : A.Plan ι) := (Equiv.ofInjective m.pos m.pos.injective).trans (Set.equivOfEq m.range)
  have ee (m : A.Plan ι) (i) : (e m i).val = m.pos i := rfl
  obtain ⟨g,hg,p,eq⟩ := Colors.extend hT hm hn ((e m).symm.trans (e n))
  exact ⟨g,hg,p,fun i => by rw [← ee,eq,Equiv.trans_apply,Equiv.symm_apply_apply,ee]⟩

def reindex (e : κ ≃ ι) : A.Plan κ where
  X := m.X
  pos := e.toEmbedding.trans m.pos
  range := by
    change Set.range (m.pos ∘ e) = _
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,m.range]

end Plan

variable (A)

def blockPlan (b : A.Block) : A.Plan (A.C.Arity b.1) where
  X := {b}
  pos := ⟨fun i => ⟨b,i⟩, by intro _ _ h; cases h; rfl⟩
  range := by
    ext ⟨b',i⟩
    rw [mem_axes, Finset.mem_singleton]
    constructor
    · rintro ⟨_,e⟩; exact congrArg Sigma.fst e.symm
    · rintro (h : b' = b)
      subst b'; exact ⟨_,rfl⟩

/-- The reference frame on one block. -/
def block (b : A.Block) : A.Frame :=
  (A.blockPlan b).frame (A.spec b.1).2.pole

def empty : A.Frame where
  I := Empty
  plan := ⟨∅,⟨Empty.elim,fun {x} => x.elim⟩,by ext; simp⟩
  pole := Empty.elim

def onPatch (X : A.Patch) (d : A.Axis → Pole) : A.Frame where
  I := axes X
  finite := (axes_finite X).to_subtype
  plan := ⟨X,Function.Embedding.subtype _,Subtype.range_val⟩
  pole i := d i

variable {A}

namespace Frame

variable (F : A.Frame)

abbrev X := F.plan.X
abbrev pos := F.plan.pos
abbrev L := A.L F.pole
abbrev Sensor := A.Sensor F.pole
abbrev Eye := A.Eye F.pole
abbrev readings := A.readings F.pole

theorem nonempty (h : F.X.Nonempty) : Nonempty F.I :=
  let ⟨_,hb⟩ := h
  let ⟨i,_⟩ := F.plan.covers_block hb
  ⟨i⟩

def Fits (E : A.Frame) : Prop :=
  ∃ f : F.I ↪ E.I, (∀ i, E.pos (f i) = F.pos i) ∧ (F.pole ≤ fun i => E.pole (f i))

variable {F} {E K : A.Frame}

namespace Fits

def emb (h : F.Fits E) := h.choose

theorem pos (h : F.Fits E) (i) : E.pos (h.emb i) = F.pos i := h.choose_spec.1 i

theorem le (h : F.Fits E) : F.pole ≤ fun i => E.pole (h.emb i) := h.choose_spec.2

theorem subset (h : F.Fits E) : F.X ⊆ E.X := F.plan.subset fun i => ⟨_,h.pos i⟩

theorem unique (h : F.Fits E) {f : F.I ↪ E.I} (hf : ∀ i, E.pos (f i) = F.pos i) :
    h.emb = f :=
  DFunLike.ext _ _ fun i => E.pos.injective ((h.pos i).trans (hf i).symm)

theorem covers (h : F.Fits E) {j} (hj : (E.pos j).1 ∈ F.X) : ∃ i, h.emb i = j := by
  obtain ⟨i,hi⟩ := F.plan.covers hj
  exact ⟨i,E.pos.injective ((h.pos i).trans hi)⟩

theorem refl (F : A.Frame) : F.Fits F := ⟨.refl _, fun _ => rfl, le_rfl⟩

theorem trans (h : F.Fits E) (k : E.Fits K) : F.Fits K :=
  ⟨h.emb.trans k.emb, fun i => (k.pos _).trans (h.pos i), fun i => (h.le i).trans (k.le _)⟩

theorem empty (F : A.Frame) : A.empty.Fits F :=
  ⟨⟨Empty.elim,fun {x} => Empty.elim x⟩, fun i => Empty.elim i, fun i => Empty.elim i⟩

end Fits

structure Enlarges (F E : A.Frame) : Prop where
  fits : F.Fits E
  extra {b : A.Block} : b ∈ E.X → b ∉ F.X → (A.block b).Fits E

instance : Preorder A.Frame where
  le := Enlarges
  le_refl F := ⟨Fits.refl F,fun hb hn => (hn hb).elim⟩
  le_trans F E K p q := by
    refine ⟨p.fits.trans q.fits,?_⟩
    intro b hb hn
    by_cases h : b ∈ E.X
    · exact (p.extra h hn).trans q.fits
    · exact q.extra hb h

theorem Fits.le_of_same (h : F.Fits E) (he : F.X = E.X) : F ≤ E :=
  ⟨h,fun hb hn => (hn (he.symm ▸ hb)).elim⟩

theorem empty_le_iff : A.empty ≤ F ↔ ∀ b ∈ F.X, (A.block b).Fits F :=
  ⟨fun h _ hb => h.extra hb (Finset.notMem_empty _),fun h => ⟨Fits.empty _, fun hb _ => h _ hb⟩⟩

theorem empty_le_block (b : A.Block) : A.empty ≤ A.block b := by
  rw [empty_le_iff]
  intro c hc
  cases Finset.mem_singleton.mp hc
  exact Fits.refl _

theorem fits_onPatch {X : A.Patch} {d : A.Axis → Pole} (h : F.X ⊆ X)
    (le : ∀ i, F.pole i ≤ d (F.pos i)) :
    F.Fits (A.onPatch X d) :=
  ⟨⟨fun i => (⟨F.pos i,h (F.plan.hit i)⟩ : axes X),
    fun _ _ e => F.pos.injective (congrArg Subtype.val e)⟩,fun _ => rfl,le⟩

abbrev basePole (A : SensorAtlas) (j : A.Axis) : Pole := (A.spec j.1.1).2.pole j.2

theorem empty_le (h : ∀ i, basePole A (F.pos i) ≤ F.pole i) : A.empty ≤ F := by
  rw [empty_le_iff]
  intro b hb
  choose f hf using fun (i : (A.block b).I) =>
    F.plan.covers (j := (A.block b).pos i) hb
  refine ⟨⟨f, fun i j e => (A.block b).pos.injective (by rw [← hf, ← hf, e])⟩,hf, ?_⟩
  intro i
  have le := h (f i)
  rw [hf] at le
  exact le

theorem enlarge₂ {X : A.Patch} (hF : F.X ⊆ X) (hE : E.X ⊆ X) :
    ∃ K : A.Frame, F ≤ K ∧ E ≤ K ∧ A.empty ≤ K ∧ K.X = X := by
  let d := basePole A ⊔
    (Function.extend F.pos F.pole 0 ⊔ Function.extend E.pos E.pole 0)
  have k : A.empty ≤ A.onPatch X d := empty_le fun _ => le_sup_left
  refine ⟨A.onPatch X d,⟨?_,fun hb _ => empty_le_iff.mp k _ hb⟩,
    ⟨?_,fun hb _ => empty_le_iff.mp k _ hb⟩, k, rfl⟩
  · exact fits_onPatch hF fun i => le_sup_of_le_right
      (le_sup_of_le_left (F.pos.injective.extend_apply F.pole 0 i).ge)
  · exact fits_onPatch hE fun i => le_sup_of_le_right
      (le_sup_of_le_right (E.pos.injective.extend_apply E.pole 0 i).ge)

theorem common (F E : A.Frame) : ∃ K : A.Frame, F ≤ K ∧ E ≤ K ∧ K.X = F.X ∪ E.X :=
  (enlarge₂ Finset.subset_union_left Finset.subset_union_right).imp
    (fun _ ⟨p,q,_,e⟩ => ⟨p,q,e⟩)

instance : Nonempty A.Frame := ⟨A.empty⟩

instance : IsDirectedOrder A.Frame :=
  ⟨fun F E => (common F E).imp (fun _ ⟨p,q,_⟩ => ⟨p,q⟩)⟩

theorem enlarge {X : A.Patch} (hF : F.X ⊆ X) :
    ∃ K : A.Frame, F ≤ K ∧ A.empty ≤ K ∧ K.X = X :=
  (enlarge₂ hF hF).imp (fun _ ⟨p,_,q,e⟩ => ⟨p,q,e⟩)

theorem away_nonempty (F : A.Frame) {T} (hT : Room T) (hF : Away F.X T) :
    ∃ E : A.Frame, F ≤ E ∧ A.empty ≤ E ∧ Away E.X T ∧ Nonempty E.I := by
  obtain ⟨x,hx⟩ := fresh hT (none : A.Hue)
  let b : A.Block := (none,x)
  obtain ⟨K,hk,he,e⟩ := enlarge (Finset.subset_insert b F.X)
  refine ⟨K,hk,he,?_,K.nonempty (by rw [e]; exact Finset.insert_nonempty ..)⟩
  rw [e]
  intro b' hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact hx
  · exact hF hb

theorem to_nonempty (F : A.Frame) : ∃ E : A.Frame, F ≤ E ∧ Nonempty E.I :=
  (F.away_nonempty room_empty (fun _ _ => id)).imp
    (fun _ ⟨p,_,_,c⟩ => ⟨p,c⟩)

end Frame
end SensorAtlas
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
