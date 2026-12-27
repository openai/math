module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum

/-!
# Stacking pins and punctual matrices

More permanence properties for `Pinned`, `PinnedPlus` and `Punctual`. In
particular the injections and projections for literal disjoint unions
are `PinnedPlus`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P5.Windows
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {X Y : EntCat C} {f g : X ⟶ Y} {a K : ℝ} {κ : Type*}

namespace Punctual

lemma zero (hK : 0 < K) : Punctual a K (0 : X ⟶ Y) :=
  ⟨.single a K hK, le_rfl, le_rfl, DBound.zero⟩

lemma add (hf : Punctual a K f) (hg : Punctual a K g) :
    Punctual a K (f + g) := by
  simpa using hf.sub ((zero hf.pos).sub hg)

lemma smul [Linear ℂ C] [CostLinear ℂ C] (hf : Punctual a K f) (z : ℂ) :
    Punctual a K (z • f) :=
  let ⟨l, hl, hl', h⟩ := hf
  ⟨l, hl, hl', h.smul z⟩

lemma sum (hK : 0 < K) {f : κ → (X ⟶ Y)} {s : Finset κ}
    (h : ∀ i ∈ s, Punctual a K (f i)) : Punctual a K (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) (zero hK) h

/-- Bounded backwards displacement suffices for any budget. -/
lemma of_step (hK : 0 < K) (s : ℤ)
    (h : ∀ y x, f.mat y x ≠ 0 → X.seq.d x ≤ Y.seq.d y + s) :
    Punctual 0 K f := by
  obtain ⟨_, hf⟩ := f.ebound
  refine ⟨.single 0 K hK, le_rfl, le_rfl, hf.source, hf.target, .const .., ?_⟩
  apply WSys.Good.glue (fun e => f.mat e.y e.x = 0)
  · exact WSys.Good.zero.congr (fun e => e.property.symm)
  refine (hf.entries_weak.reindex Subtype.val).of_le_add (.const _ (max (s:ℝ) 0 / K)) ?_
  intro e
  simp [Label.phi]
  apply div_le_div_of_nonneg_right _ hK.le
  exact max_le_max_right _ (by exact_mod_cast sub_le_iff_le_add'.mpr (h _ _ e.property))

end Punctual

namespace Pinned

lemma zero : Pinned (0 : X ⟶ Y) where
  delayed := .zero
  back := by rw [Functor.map_zero, Functor.map_zero]

lemma add (hf : Pinned f) (hg : Pinned g) : Pinned (f + g) := by
  simpa using hf.sub (zero.sub hg)

lemma smul [Linear ℂ C] [CostLinear ℂ C] (hf : Pinned f) (z : ℂ) : Pinned (z • f) where
  delayed := hf.delayed.smul z
  back := by rw [Functor.map_smul, Functor.map_smul, hf.back]

lemma sum {f : κ → (X ⟶ Y)} {s : Finset κ} (h : ∀ i ∈ s, Pinned (f i)) :
    Pinned (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

end Pinned

namespace PinnedPlus

lemma zero : PinnedPlus (0 : X ⟶ Y) where
  toPinned := .zero
  timely _ := .zero

lemma add (hf : PinnedPlus f) (hg : PinnedPlus g) : PinnedPlus (f + g) := by
  simpa using hf.sub (zero.sub hg)

lemma smul [Linear ℂ C] [CostLinear ℂ C] (hf : PinnedPlus f) (z : ℂ) : PinnedPlus (z • f) where
  toPinned := hf.toPinned.smul z
  timely _ h := (hf.timely _ h).smul z

lemma sum {f : κ → (X ⟶ Y)} {s : Finset κ} (h : ∀ i ∈ s, PinnedPlus (f i)) :
    PinnedPlus (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

lemma of_time (h : ∀ K, 0 < K → Punctual 0 K f)
    (hb : (EntCat.static C).map ((EntCat.head C).map f) = f) :
    PinnedPlus f :=
  ⟨⟨(h 1 zero_lt_one).delayed, hb⟩, h⟩

lemma of_step {X Y : PropCat C} {f : X ⟶ Y} (s : ℤ)
    (h : ∀ y x, f.mat y x ≠ 0 → X.seq.d x ≤ Y.seq.d y + s) :
    PinnedPlus ((EntCat.static C).map f) := by
  refine of_time (fun K hK => Punctual.of_step hK s fun y x e => h y x ?_) rfl
  exact fun hx => e (by rw [EntCat.static_map_mat, Mat.formal_apply, hx, Formal.const_zero])

lemma levelId (h : f.mat.LevelId) : PinnedPlus f := by
  apply of_time
  · intro K hK
    refine Punctual.of_step hK 0 ?_
    intro y x e
    rw [((h _ _).resolve_left e).1, add_zero]
  ext y x : 2
  change (Formal.embed C).map ((Formal.head C).map (f.mat y x)) = f.mat y x
  rcases h y x with h0|⟨-, e, he⟩
  · rw [h0, Functor.map_zero, Functor.map_zero]
  · rw [he, eqToHom_map, eqToHom_map]

variable {I : Type} [Finite I]

lemma ι (W : I → EntCat C) (i : I) : PinnedPlus ((DCat.sum W).ι i) :=
  levelId (Mat.levelId_inj (fun j => (W j).seq) i)

lemma π (W : I → EntCat C) (i : I) : PinnedPlus ((DCat.sum W).π i) :=
  levelId (Mat.levelId_proj (fun j => (W j).seq) i)

end PinnedPlus

lemma Punctual.of_entries (hK : 0 < K) (ha : 0 ≤ a) {I J : Type} [Finite I] [Finite J]
    {X : I → EntCat C} {Y : J → EntCat C}
    {f : (DCat.sum X).obj ⟶ (DCat.sum Y).obj}
    (h : ∀ i j, Punctual a K ((DCat.sum X).ι i ≫ f ≫ (DCat.sum Y).π j)) :
    Punctual a K f := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [← Category.id_comp f, ← Category.comp_id f, ← (DCat.sum X).total, ← (DCat.sum Y).total,
    Preadditive.sum_comp]
  refine Punctual.sum hK ?_
  intro i _
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Punctual.sum hK ?_
  intro j _
  rw [Category.assoc]
  apply (PinnedPlus.π X i).pre
  simpa only [Category.assoc] using (PinnedPlus.ι Y j).post (h i j) ha

/-! ### Static version -/

section
variable {X Y Z : PropCat C} {f g : X ⟶ Y} {k : Y ⟶ Z} {I : Type} [Finite I]

/-- Static version of `PinnedPlus`. -/
def Still (f : X ⟶ Y) : Prop :=
  PinnedPlus ((EntCat.static C).map f)

lemma PinnedPlus.head {X Y : EntCat C} {f : X ⟶ Y} (hf : PinnedPlus f) :
    Still ((EntCat.head C).map f) := by
  rw [Still,hf.back]
  exact hf

lemma Pinned.eval_eq_head {X Y : EntCat C} {f : X ⟶ Y} [Linear ℂ C] [CostLinear ℂ C]
    (hf : Pinned f) (z : ℂ) :
    (EntCat.eval z).map f = (EntCat.head C).map f :=
  calc
    _ = (EntCat.eval z).map ((EntCat.static C).map ((EntCat.head C).map f)) := by rw [hf.back]
    _ = _ := EntCat.eval_static ..

namespace Still

lemma static (hf : Still f) : PinnedPlus ((EntCat.static C).map f) := hf

lemma zero : Still (0 : X ⟶ Y) := by
  rw [Still,Functor.map_zero]; exact .zero

lemma id : Still (𝟙 X) := by
  rw [Still,CategoryTheory.Functor.map_id]; exact .id _

lemma add (hf : Still f) (hg : Still g) : Still (f + g) := by
  rw [Still,Functor.map_add]; exact PinnedPlus.add hf hg

lemma sub (hf : Still f) (hg : Still g) : Still (f - g) := by
  rw [Still,Functor.map_sub]; exact PinnedPlus.sub hf hg

lemma comp (hf : Still f) (hk : Still k) : Still (f ≫ k) := by
  rw [Still,Functor.map_comp]; exact PinnedPlus.comp hf hk

lemma sum {f : κ → (X ⟶ Y)} {s : Finset κ} (h : ∀ i ∈ s, Still (f i)) :
    Still (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

lemma levelId (h : f.mat.LevelId) : Still f :=
  PinnedPlus.of_step 0 fun y x e => by rw [((h _ _).resolve_left e).1,add_zero]

lemma ι (W : I → PropCat C) (i : I) : Still ((DCat.sum W).ι i) :=
  levelId (Mat.levelId_inj (fun j => (W j).seq) i)

lemma π (W : I → PropCat C) (i : I) : Still ((DCat.sum W).π i) :=
  levelId (Mat.levelId_proj (fun j => (W j).seq) i)

lemma lift {W : I → PropCat C} {f : ∀ i, X ⟶ W i} (h : ∀ i, Still (f i)) :
    Still ((DCat.sum W).lift f) := by
  let := Fintype.ofFinite I
  rw [← Category.comp_id ((DCat.sum W).lift f), ← (DCat.sum W).total,Preadditive.comp_sum]
  exact sum (fun i _ => by rw [SharedCat.FastSum.lift_π_assoc]; exact (h i).comp (ι W i))

lemma desc {W : I → PropCat C} {f : ∀ i, W i ⟶ X} (h : ∀ i, Still (f i)) :
    Still ((DCat.sum W).desc f) := by
  let := Fintype.ofFinite I
  rw [← Category.id_comp ((DCat.sum W).desc f), ← (DCat.sum W).total,Preadditive.sum_comp]
  exact sum (fun i _ => by rw [Category.assoc,SharedCat.FastSum.ι_desc]; exact (π W i).comp (h i))

end Still

end
end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
