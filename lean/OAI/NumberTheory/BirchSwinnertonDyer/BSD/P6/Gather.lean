module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reindex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Assembling pointwise families into PCat arrows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open CategoryTheory SharedCat P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I J : Type*} {W : C} {b : PBase W I}

namespace PBase

variable (b : PBase W I)

abbrev sub (r : J → I) : PBase W J :=
  b.pull r (fun j => b.u (r j)) (.refl _)

lemma can_sub (r : J → I) : b.CanReindex (b.sub r) r := b.can_pull ..

end PBase

namespace PMatrix

variable {x y : I → RList} {a : ℝ}
variable {F : PMatrix (End (Formal.of W)) y x} {d : PCoord y x → ℝ}

/-- Decay on a subfamily. -/
def DecayOn (b : PBase W I) (a : ℝ) (d : PCoord y x → ℝ)
    (F : PMatrix (End (Formal.of W)) y x) (s : Set I) : Prop :=
  let r : s → I := Subtype.val
  (F.reindex r).Decay (b.sub r) a (fun e => d (e.reindex r))

namespace DecayOn

variable {s t : Set I}

lemma mono (ht : F.DecayOn b a d t) (hd : ∀ e, 0 ≤ d e) (h : s ⊆ t) :
    F.DecayOn b a d s :=
  by
    have := Decay.reindex ht (fun _ => hd _) (PBase.can_sub _ (Set.inclusion h))
    exact this

lemma univ (h : F.DecayOn b a d Set.univ) (hd : ∀ e, 0 ≤ d e) : F.Decay b a d :=
  by
    have := Decay.reindex h (fun _ => hd _) (PBase.can_sub _ (fun i => ⟨i,trivial⟩))
    exact this

lemma union (hd : ∀ e, 0 ≤ d e)
    (hs : F.DecayOn b a d s) (ht : F.DecayOn b a d t) :
    F.DecayOn b a d (s ∪ t) := by
  obtain ⟨K,hK,_,hs⟩ := hs
  obtain ⟨L,hL,_,ht⟩ := ht
  refine Bound.decay (K := max K L) ?_ (fun _ => hd _) (by positivity)
  let r : ↥(s ∪ t) → I := Subtype.val
  let inside (e : PCoord (fun i => y (r i)) (fun i => x (r i))) := e.i.val ∈ s
  refine PMWeight.cases (fun e => e.i.val ∈ s) ?_ ?_
  · exact (hs.mono (fun _ => hd _) (by positivity) (le_max_left K L)).pm.reindex
      (fun e : Subtype inside => ⟨⟨e.val.i.val,e.property⟩,e.val.row,e.val.col⟩)
  · exact (ht.mono (fun _ => hd _) (by positivity) (le_max_right K L)).pm.reindex
      (fun e : {e // ¬ inside e} => ⟨⟨e.val.i.val, e.val.i.property.resolve_left e.property⟩,e.val.row,e.val.col⟩)

lemma empty : F.DecayOn b a d ∅ :=
  ⟨_,le_max_left ..,le_max_right ..,PMWeight.zero.congr fun e => e.i.property.elim⟩

lemma iUnion [Finite J] (hd : ∀ e, 0 ≤ d e)
    (s : J → Set I) (hs : ∀ j, F.DecayOn b a d (s j)) :
    F.DecayOn b a d (⋃ j, s j) := by
  classical
  cases nonempty_fintype J
  suffices ∀ z : Finset J, F.DecayOn b a d (⋃ j ∈ z, s j) by simpa using this Finset.univ
  intro z
  induction z using Finset.induction_on with
  | empty => simpa using (empty : F.DecayOn b a d ∅)
  | @insert j z _ ih => simpa using union hd (hs j) ih

lemma of_cover [Finite J] (hd : ∀ e, 0 ≤ d e)
    (s : J → Set I) (hc : ∀ i, ∃ j, i ∈ s j) (hs : ∀ j, F.DecayOn b a d (s j)) :
    F.Decay b a d :=
  ((iUnion hd s hs).mono hd (fun i _ => Set.mem_iUnion.mpr (hc i))).univ hd

end DecayOn
end PMatrix

namespace PCat

variable [CostLinear ℝ C]

/-- A pointwise family of arrows. -/
abbrev Family (X Y : PCat b) :=
  ∀ i, (point b i).obj X ⟶ (point b i).obj Y

variable {X Y Z : PCat b} {a a' : ℝ}

abbrev Family.mat (f : Family X Y) :
    PMatrix (End (Formal.of W)) Y.l X.l :=
  fun i => (f i).mat ()

abbrev Hom.family (f : X ⟶ Y) : Family X Y := fun i => (point b i).map f

/-- The pointwise family assembles to an arrow with delay at least a. -/
def HasDel (X Y : PCat b) (a : ℝ) (f : Family X Y) : Prop :=
  f.mat.Delay b a

namespace HasDel

variable {f f' : Family X Y}

@[instance_reducible] def gather (hf : HasDel X Y a f) : X ⟶ Y where
  mat := f.mat
  supported i := (f i).supported ()
  bounded := ⟨a,hf⟩
  mat_e := funext fun i => congrFun (f i).mat_e ()
  e_mat := funext fun i => congrFun (f i).e_mat ()

lemma del_gather (hf : HasDel X Y a f) : Del a hf.gather := hf

lemma point_gather (hf : HasDel X Y a f) (i : I) :
    (point b i).map hf.gather = f i := rfl

lemma delay (hf : HasDel X Y a f) : f.mat.Delay b a := hf

lemma mono (hf : HasDel X Y a f) (h : a' ≤ a) : HasDel X Y a' f :=
  hf.delay.mono h

lemma congr (hf : HasDel X Y a f) (e : ∀ i, f i = f' i) : HasDel X Y a f' :=
  (funext e : f = f') ▸ hf

lemma of_arrow (g : X ⟶ Y) (hg : Del a g) (e : ∀ i, (point b i).map g = f i) :
    HasDel X Y a f :=
  congr (f := g.family) hg e

lemma comp (hf : HasDel X Y a f) {g : Family Y Z} (hg : HasDel Y Z a' g) :
    HasDel X Z (a+a') (fun i => f i ≫ g i) :=
  of_arrow _ (hf.del_gather.comp hg.del_gather) (fun i => by
    rw [Functor.map_comp, point_gather, point_gather])

lemma zero : HasDel X Y a (fun _ => 0) := PMatrix.Delay.zero

protected lemma id (X : PCat b) : HasDel X X 0 (fun _ => 𝟙 _) :=
  Del.id X

lemma comp_zero (hf : HasDel X Y a f) {g : Family Y Z} (hg : HasDel Y Z 0 g) :
    HasDel X Z a (fun i => f i ≫ g i) :=
  (hf.comp hg).mono (add_zero _).ge

lemma zero_comp (hf : HasDel X Y 0 f) {g : Family Y Z} (hg : HasDel Y Z a g) :
    HasDel X Z a (fun i => f i ≫ g i) :=
  (hf.comp hg).mono (zero_add _).ge

lemma sub (hf : HasDel X Y a f) (r : J → I) :
    HasDel ((reindex (b.can_sub r)).obj X) ((reindex (b.can_sub r)).obj Y)
      a (fun j => f (r j)) :=
  of_arrow _ (hf.del_gather.map (reindex (b.can_sub r))) (fun _ => hf.point_gather _)

abbrev On (X Y : PCat b) (a : ℝ) (f : Family X Y) (s : Set I) : Prop :=
  let F := reindex (b.can_sub (Subtype.val : s → I))
  HasDel (F.obj X) (F.obj Y) a (fun i => f i.val)

lemma cases (p : I → Prop) (hp : On X Y a f {i | p i}) (hn : On X Y a f {i | ¬ p i}) :
    HasDel X Y a f := by
  refine PMatrix.DecayOn.univ ?_ (PMatrix.drop_nonneg _)
  rw [← Set.union_compl_self {i | p i}]
  exact PMatrix.DecayOn.union (PMatrix.drop_nonneg _) hp hn

lemma cover [Finite J] (s : J → Set I) (hc : ∀ i, ∃ j, i ∈ s j)
    (hs : ∀ j, On X Y a f (s j)) :
    HasDel X Y a f :=
  PMatrix.DecayOn.of_cover (PMatrix.drop_nonneg _) s hc hs

end HasDel

/-- Forward version. -/
def HasForward (X Y : PCat b) (f : Family X Y) : Prop :=
  f.mat.Decay b 0 PMatrix.dropF

namespace HasForward

variable {f f' : Family X Y}

lemma hasDel (hf : HasForward X Y f) : HasDel X Y 0 f :=
  PMatrix.Decay.delay_of_dropF hf

abbrev gather (hf : HasForward X Y f) : X ⟶ Y := hf.hasDel.gather

lemma forward (hf : HasForward X Y f) : Forward hf.gather := hf

lemma point_gather (hf : HasForward X Y f) (i : I) :
    (point b i).map hf.gather = f i := rfl

lemma congr (hf : HasForward X Y f) (e : ∀ i, f i = f' i) : HasForward X Y f' :=
  (funext e : f = f') ▸ hf

lemma of_arrow (g : X ⟶ Y) (hg : Forward g) (e : ∀ i, (point b i).map g = f i) :
    HasForward X Y f :=
  congr (f := g.family) hg e

end HasForward

abbrev FamilyIso (X Y : PCat b) :=
  ∀ i, (point b i).obj X ≅ (point b i).obj Y

/-- Families of isos, with forward bounds. -/
structure HasIso (X Y : PCat b) (f : FamilyIso X Y) : Prop where
  hom : HasForward X Y (fun i => (f i).hom)
  inv : HasForward Y X (fun i => (f i).inv)

namespace HasIso

variable {f f' : FamilyIso X Y}

@[instance_reducible]
def gather (hf : HasIso X Y f) : X ≅ Y where
  hom := hf.hom.gather
  inv := hf.inv.gather
  hom_inv_id := point_ext fun i => by
    rw [Functor.map_comp, HasForward.point_gather, HasForward.point_gather,
      CategoryTheory.Functor.map_id, Iso.hom_inv_id]

  inv_hom_id := point_ext fun i => by
    rw [Functor.map_comp, HasForward.point_gather, HasForward.point_gather,
      CategoryTheory.Functor.map_id, Iso.inv_hom_id]

lemma point_gather (hf : HasIso X Y f) (i : I) :
    (point b i).mapIso hf.gather = f i := rfl

lemma forward_hom (hf : HasIso X Y f) : Forward hf.gather.hom := hf.hom.forward

lemma forward_inv (hf : HasIso X Y f) : Forward hf.gather.inv := hf.inv.forward

lemma congr (hf : HasIso X Y f) (e : ∀ i, f i = f' i) : HasIso X Y f' :=
  (funext e : f = f') ▸ hf

lemma of_iso (g : X ≅ Y) (h : Forward g.hom) (k : Forward g.inv)
    (e : ∀ i, (point b i).mapIso g = f i) :
    HasIso X Y f where
  hom := .of_arrow _ h (fun i => congrArg Iso.hom (e i))
  inv := .of_arrow _ k (fun i => congrArg Iso.inv (e i))

end HasIso
end PCat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
