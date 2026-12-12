import OAI.Geometry.ExoticSphere.Holonomy.DiskIsotopies
import OAI.Geometry.ExoticSphere.Holonomy.ReflectedContexts

/-!
For a diagram invariant under reparametrization, disk operations with the same slot data induce the
same map.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Skein.FramedFamily Skein.Cylinder OAI.CategoryTheory.DG Skein.PhasedTangle
open Set Function _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

/-! ## Connectedness of disk operations -/

variable {P : Topology.Prism} {F G : ProductChart}

def SmoothFamilyOn.embeddingFamily {f : P → DirectEmbedding F G} (h : SmoothFamilyOn (vec P.E) f) :
    EmbeddingFamily P F G where
  embedding t := (f t).toFiberEmbedding
  smooth := by
    obtain ⟨r, k⟩ := exists_retract P.cell.nonempty
    refine plotFilter_iff.mpr (.of_forall fun _ p test => ?_)
    have w : PlacementFamily (vec P.E) P.s (fun x => (f (r x)).place) := h r k
    have e := w.reparam (r := fun x => (p.r x).val) ⟨fun x _ => (p.r x).prop, test.smooth⟩
    simp_rw [k _] at e
    exact e
  bit t := (f t).direct

open OAI.Topology.Prism (interval unit point const)

private abbrev diskFamily (ι : Type) : ι → ProductChart := fun _ => disk

private lemma diskEmbeddings_disjointFamily {ι : Type} [Finite ι]
    (s t : DisjointFamily P false (diskFamily ι) disk)
    (same : ∀ i, i ∈ s.support ↔ i ∈ t.support)
    (p : P) :
    ∃ h : DisjointFamily interval false (diskFamily ι) disk, (∀ i, i ∈ h.support ↔ i ∈ s.support) ∧
      h.pull (const unit 0) = s.pull (const _ p) ∧
      h.pull (const unit 1) = t.pull (const _ p) := by
  obtain ⟨f, left, right, d, flown⟩ := DiskEmbeddings.smoothFamilyOn
    (fun i : s.support => (s.atVar _ i.prop).directEmbedding (s.ok _ _ rfl) p)
    (fun i => (t.atVar i ((same i).mp i.prop)).directEmbedding (t.ok _ _ rfl) p)
    (fun i j ne => s.disjointImages (fun h => ne (Subtype.ext h)) i.prop j.prop p)
    (fun i j ne => t.disjointImages (fun h => ne (Subtype.ext h)) _ _ p)
  let h : DisjointFamily interval false (diskFamily ι) disk := {
    support := s.support
    atVar i hi := SmoothFamilyOn.embeddingFamily (P := interval) (flown ⟨i, hi⟩)
    disjointImages := fun n _ _ t => d t (fun e => n (congrArg Subtype.val e))
    ok := fun _ _ _ => rfl }
  exact ⟨h, fun _ => Iff.rfl,
    DisjointFamily.ext (fun _ => Iff.rfl) fun i hi _ => EmbeddingFamily.ext fun _ =>
      congrArg DirectEmbedding.toFiberEmbedding (left ⟨i, hi⟩),
    DisjointFamily.ext same fun i hi _ => EmbeddingFamily.ext fun _ =>
      congrArg DirectEmbedding.toFiberEmbedding (right ⟨i, hi⟩)⟩

universe u v
variable {C : Type u} [Category.{v} C]

namespace AtlasContexts
section Any
variable {A : Atlas} {g : Bool}

abbrev changeParameter (x : ActiveCat (AtlasContexts A g)) (P : Topology.Prism) :
    ActiveCat (AtlasContexts A g) :=
  ⟨x.underlying.atP P⟩

abbrev reparametrize (x : ActiveCat (AtlasContexts A g)) (r : P ⟶ x.underlying.prism) :
    x ⟶ changeParameter x P :=
  ⟨x.underlying.step r, active_step _ _⟩

def Stable (X : ActiveCat (AtlasContexts A g) ⥤ C) : Prop :=
  ∀ (x : ActiveCat (AtlasContexts A g)) {P : Topology.Prism} (r : P ⟶ x.underlying.prism),
    IsIso (X.map (reparametrize x r))

lemma Stable.uniform {X : ActiveCat (AtlasContexts A g) ⥤ C} (h : Stable X)
    (x : ActiveCat (AtlasContexts A g)) (r s : P ⟶ x.underlying.prism) :
    X.map (reparametrize x r) = X.map (reparametrize x s) := by
  let z := changeParameter x unit
  let t := Topology.Prism.const x.underlying.prism (point unit)
  let := h z t
  apply (cancel_epi (X.map (reparametrize z t))).mp
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg
  apply ActiveCat.Hom.ext
  exact (step_step z.underlying t r).trans (step_step z.underlying t s).symm

end Any

variable {x y : ActiveCat (AtlasContexts diskAtlas)}

theorem map_same (X : ActiveCat (AtlasContexts diskAtlas) ⥤ C) (st : Stable X)
    (f g : x ⟶ y) (e : slotMap f.underlying = slotMap g.underlying) :
    X.map f = X.map g := by
  let p := point y.underlying.prism
  choose h support left right using fun (j : y.underlying.Pos) =>
    diskEmbeddings_disjointFamily (ι := x.underlying.Pos) (disjointFamily f.underlying j) (disjointFamily g.underlying j)
      (fun i => show hits _ _ _ ↔ hits _ _ _ by rw [← wire_eq_some_iff_hits, ← wire_eq_some_iff_hits, e]) p
  let x0 := changeParameter x unit
  let yI := changeParameter y interval
  let op : x0.underlying ⟶ yI.underlying :=
    morphism (const _ (point unit)) h
      (fun j j' i a b => clear_of_atlasMap f.underlying ((support j i).mp a) ((support j' i).mp b))
  have act : Active op := by
    refine (active_iff _).mpr fun i => ?_
    obtain ⟨j, a⟩ := (active_iff _).mp f.active i
    exact ⟨j, (support j i).mpr a⟩
  let k : x0 ⟶ yI := ⟨op, act⟩
  let r := Topology.Prism.const x.underlying.prism (point unit)
  let s := Topology.Prism.const unit p
  let := st x0 r
  let := st y s
  apply (cancel_epi (X.map (reparametrize x0 r))).mp
  apply (cancel_mono (X.map (reparametrize y s))).mp
  have square (a : x ⟶ y) (t : interval)
      (ha : ∀ j, (h j).pull (const unit t) = (disjointFamily a.underlying j).pull s) :
      (X.map (reparametrize x0 r) ≫ X.map a) ≫ X.map (reparametrize y s) =
        X.map k ≫ X.map (reparametrize yI (const _ t)) := by
    rw [assoc, ← X.map_comp a, ← X.map_comp, ← X.map_comp]
    apply congrArg
    refine ActiveCat.Hom.ext (AtlasContexts.ext rfl fun j => ?_)
    exact (disjointFamily_step_comp x0.underlying r (a.underlying ≫ y.underlying.step s) j).trans
      ((disjointFamily_comp_step a.underlying s j).trans ((disjointFamily_comp_step op (const unit t) j).trans (ha j)).symm)
  rw [square f 0 left, square g 1 right,
      st.uniform yI (const unit 0) (const unit 1)]

private def composeFamilies : ℕ → DirectEmbedding disk disk
  | 0 => diskPair.l
  | n+1 => (composeFamilies n).comp diskPair.r

private lemma composeFamilies_apart {i j : ℕ} (h : i ≠ j) :
    Disjoint (range (composeFamilies i).base) (range (composeFamilies j).base) := by
  have d n : Disjoint (range (composeFamilies 0).base) (range (composeFamilies (n+1)).base) :=
    diskPair.disjointImages.mono_right (by rintro _ ⟨x, rfl⟩; exact ⟨(composeFamilies n).base x, rfl⟩)
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact (h rfl).elim
    | succ => exact d _
  | succ i ih =>
    cases j with
    | zero => exact (d _).symm
    | succ j =>
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, e⟩
      exact Set.disjoint_left.mp (ih (j := j) fun e => h (congrArg _ e))
        ⟨x, rfl⟩ ⟨y, diskPair.r.inj e⟩

theorem routes_exist (d : x.underlying.Pos → y.underlying.Pos) :
    ∃ f : x ⟶ y, ∀ i, slotMap f.underlying i = some (d i) := by
  let column (j : y.underlying.Pos) :
      DisjointFamily y.underlying.prism false x.underlying.productChart
        (y.underlying.productChart j) := {
    support := {i | d i = j}
    atVar i _ := .fix _ (composeFamilies i.val)
    disjointImages := fun n _ _ _ => composeFamilies_apart (fun e => n (Fin.ext e))
    ok := fun i _ _ => (composeFamilies i.val).direct }
  let f : x.underlying ⟶ y.underlying := morphism (const _ (point _)) column
    (fun _ _ _ h k => Eq.trans (Eq.symm h) k)
  have w (i) : slotMap f i = some (d i) := (wire_eq_some_iff_hits ..).mpr rfl
  exact ⟨⟨f, fun i => ⟨_, w i⟩⟩, w⟩

end AtlasContexts

namespace ReflectionContexts
variable {x y : ActiveCat (ReflectionContexts diskReflections)}

abbrev forgetObject (x : ActiveCat (ReflectionContexts diskReflections)) :
    ActiveCat (AtlasContexts diskAtlas) :=
  ⟨x.underlying.fiber⟩

abbrev forgetArrow (f : x ⟶ y) : forgetObject x ⟶ forgetObject y :=
  ⟨arrow f.underlying, f.active⟩

abbrev reflectionSystemMap (x : ActiveCat (ReflectionContexts diskReflections)) (τ : Bool) :
    x ⟶ x :=
  ⟨⟨τ, 𝟙 x.underlying.fiber⟩, .id x.underlying.fiber⟩

abbrev includeDirectPart :=
  (includeDirectTrim diskReflections).preservesSlots.toPreservesCuts.activeCat

theorem map_same (X : ActiveCat (ReflectionContexts diskReflections) ⥤ C)
    (st : AtlasContexts.Stable (includeDirectPart ⋙ X))
    (f g : x ⟶ y) (b : flip f.underlying = flip g.underlying) (e : slotMap f.underlying =
        slotMap g.underlying) :
    X.map f = X.map g := by
  have split (a : x ⟶ y) :
      X.map a = X.map (reflectionSystemMap x (flip a.underlying)) ≫ (includeDirectPart ⋙ X).map (forgetArrow a) := by
    change _ = _ ≫ X.map _
    rw [← X.map_comp]
    exact congrArg _ (ActiveCat.Hom.ext (Grothendieck.factor _ a.underlying).symm)
  rw [split f, split g, b, AtlasContexts.map_same _ st (forgetArrow f) (forgetArrow g) e]

theorem routes_exist (τ : Bool) (d : Slot x.underlying → Slot y.underlying) :
    ∃ f : x ⟶ y, flip f.underlying = τ ∧ ∀ i, slotMap f.underlying i = some (d i) := by
  obtain ⟨a, h⟩ := AtlasContexts.routes_exist (x := forgetObject x) (y := forgetObject y) d
  exact ⟨⟨⟨τ, a.underlying⟩, a.active⟩, rfl, h⟩

end ReflectionContexts

end Holonomy

end

end OAI.Geometry.ExoticSphere
