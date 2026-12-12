import OAI.Geometry.Skein.Cylinder.Generation
import OAI.Geometry.Skein.PairedProjections

/-!
Doubling places an operation next to its reflection. The two projections recover the original and
reflected slots, compatibly with forgetting heights.
-/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}
variable {n : ℕ} {p : Topology.Prismᵒᵖ} {x y : BoundaryIndex h Y m}

def firstHalf : {n : ℕ} → Fin n → Fin (n+n)
  | 1 => fun _ => 0
  | 0 => Fin.castAdd 0
  | n+2 => Fin.castAdd (n+2)

def secondHalf : {n : ℕ} → Fin n → Fin (n+n)
  | 1 => fun _ => 1
  | 0 => Fin.natAdd 0
  | n+2 => Fin.natAdd (n+2)

lemma firstHalf_cast (i : Fin n) : firstHalf i = Fin.castAdd n i := by
  match n with
  | 0 => rfl
  | 1 => cases Subsingleton.elim i 0; rfl
  | _+2 => rfl

lemma secondHalf_add (i : Fin n) : secondHalf i = Fin.natAdd n i := by
  match n with
  | 0 => rfl
  | 1 => cases Subsingleton.elim i 0; rfl
  | _+2 => rfl

lemma firstHalf_strict : StrictMono (@firstHalf n) := by
  intro i j lt; rw [firstHalf_cast, firstHalf_cast]; exact lt

lemma secondHalf_strict : StrictMono (@secondHalf n) := by
  intro i j lt; rw [secondHalf_add, secondHalf_add]; exact Nat.add_lt_add_left lt n

lemma firstHalf_lt_secondHalf (i j : Fin n) : firstHalf i < secondHalf j := by
  rw [firstHalf_cast, secondHalf_add]
  exact show i.val < n+j.val from by omega

lemma firstHalf_rev (i : Fin n) : firstHalf i.rev = (secondHalf i).rev := by
  rw [firstHalf_cast, secondHalf_add]; apply Fin.ext
  change n-(i.val+1) = n+n-(n+i.val+1)
  omega

lemma secondHalf_rev (i : Fin n) : secondHalf i.rev = (firstHalf i).rev := by
  simpa using congrArg Fin.rev (firstHalf_rev i.rev).symm

@[elab_as_elim]
lemma slot_cases {Q : Fin (n+n) → Prop} (k)
    (purple : ∀ i, Q (firstHalf i)) (amber : ∀ i, Q (secondHalf i)) :
    Q k :=
  Fin.addCases (fun i => by rw [← firstHalf_cast]; exact purple i)
    (fun i => by rw [← secondHalf_add]; exact amber i) k

abbrev invert (a : IndexedBoundary h m Y p) : IndexedBoundary h m Y p :=
  ⟨a.i, a.x.rev⟩

private def doubledLabels :
    {n : ℕ} → (Fin n → IndexedBoundary h .spaced Y p) → Fin (n+n) → IndexedBoundary h .spaced Y p
  | 0, _ => Fin.elim0
  | 1, a => fun k => ⟨(a 0).i,couple (a 0).x.rev (a 0).x k⟩
  | _+2, a => Fin.append (fun i => invert (a i.rev)) a

private lemma row_firstHalf (a : Fin n → IndexedBoundary h .spaced Y p) (i) :
    doubledLabels a (firstHalf i) = invert (a i.rev) := by
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => cases Subsingleton.elim i 0; rfl
  | _+2 => rw [doubledLabels,firstHalf_cast,Fin.append_left]

private lemma row_secondHalf (a : Fin n → IndexedBoundary h .spaced Y p) (i) :
    doubledLabels a (secondHalf i) = a i := by
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => cases Subsingleton.elim i 0; rfl
  | _+2 => rw [doubledLabels,secondHalf_add,Fin.append_right]

private abbrev swapMode (m' : Mode) (a : IndexedBoundary h m Y p) :
    IndexedBoundary h m' Y p := ⟨a.i, a.x⟩

def double (x : BoundaryIndex h Y m) : BoundaryIndex h Y m :=
  ⟨x.base, ⟨⟨len x + len x,
    swapMode m ∘ doubledLabels (swapMode .spaced ∘ color x)⟩, trivial⟩⟩

lemma color_firstHalf (x : BoundaryIndex h Y m) (i : Pos x) :
    color (double x) (firstHalf i) = invert (color x i.rev) :=
  congrArg (swapMode m) (row_firstHalf _ i)

lemma color_secondHalf (x : BoundaryIndex h Y m) (i : Pos x) :
    color (double x) (secondHalf i) = color x i :=
  congrArg (swapMode m) (row_secondHalf _ i)

def projectReversed (x : BoundaryIndex h Y m) : double x ⟶ (reflectBoundaries h Y m).obj x :=
  select (u := (double x).fiber) (v := ((reflectBoundaries h Y m).obj x).fiber) firstHalf
    firstHalf_strict (color_firstHalf x)

def projectOriginal (x : BoundaryIndex h Y m) : double x ⟶ x :=
  select (u := (double x).fiber) (v := x.fiber) secondHalf secondHalf_strict (color_secondHalf x)

lemma wire_projectReversed {k i} : slotMap (projectReversed x) k = some i ↔ k = firstHalf i :=
  wire_select (u := (double x).fiber) (v := ((reflectBoundaries h Y m).obj x).fiber) firstHalf
    firstHalf_strict (color_firstHalf x) k i

lemma wire_projectOriginal {k i} : slotMap (projectOriginal x) k = some i ↔ k = secondHalf i :=
  wire_select (u := (double x).fiber) (v := x.fiber) secondHalf secondHalf_strict
    (color_secondHalf x) k i

lemma orderedCut_double (x : BoundaryIndex h Y m) :
    OrderedCut (projectReversed x) (projectOriginal x) where
  fst := projects_select (u := (double x).fiber) (v := ((reflectBoundaries h Y m).obj x).fiber) firstHalf firstHalf_strict (color_firstHalf x)
  snd := projects_select (u := (double x).fiber) (v := x.fiber) secondHalf secondHalf_strict (color_secondHalf x)
  before := by
    rintro k ⟨i, wi⟩ l ⟨j, wj⟩
    rw [wire_projectReversed.mp wi, wire_projectOriginal.mp wj]
    exact firstHalf_lt_secondHalf i j
  compl := by
    ext k
    refine ⟨fun ⟨i, wi⟩ ⟨j, wj⟩ => (firstHalf_lt_secondHalf j i).ne
      ((wire_projectReversed.mp wj).symm.trans (wire_projectOriginal.mp wi)), ?_⟩
    induction k using slot_cases with
    | purple i => exact fun h => (h ⟨_,wire_projectReversed.mpr rfl⟩).elim
    | amber i => exact fun _ => ⟨_,wire_projectOriginal.mpr rfl⟩

lemma OrderedCut.before_pull {x y z a b : BoundaryIndex h Y m}
    {p : x ⟶ a} {q : x ⟶ b} (c : OrderedCut p q) (f : a ⟶ y) (g : b ⟶ z) :
    Before (live (p ≫ f)) (live (q ≫ g)) :=
  fun _ l _ r => c.before _ (live_comp_le p f l) _ (live_comp_le q g r)

private lemma map_exists (f : x ⟶ y) :
    ∃ g,
      ((⟨f.base, g⟩ : double x ⟶ double y) ≫ projectReversed y = projectReversed x ≫
          (reflectBoundaries h Y m).map f) ∧
      ((⟨f.base, g⟩ : double x ⟶ double y) ≫ projectOriginal y = projectOriginal x ≫ f) := by
  obtain ⟨⟨r, g⟩, e, h⟩ := (orderedCut_double y).split (x := double x) f.base
    (projectReversed x ≫ (reflectBoundaries h Y m).map f) (projectOriginal x ≫ f) rfl rfl
    ((orderedCut_double x).before_pull ((reflectBoundaries h Y m).map f) f)
  cases e; exact ⟨_, h⟩

def onDouble (f : x ⟶ y) : double x ⟶ double y :=
  ⟨f.base, (map_exists f).choose⟩

lemma onDouble_projectReversed (f : x ⟶ y) :
    onDouble f ≫ projectReversed y = projectReversed x ≫ (reflectBoundaries h Y m).map f :=
  (map_exists f).choose_spec.1

lemma onDouble_projectOriginal (f : x ⟶ y) :
    onDouble f ≫ projectOriginal y = projectOriginal x ≫ f :=
  (map_exists f).choose_spec.2

variable (h Y m) in
def doubleFunctor : BoundaryIndex h Y m ⥤ BoundaryIndex h Y m where
  obj := double
  map := onDouble
  map_id x := by
    apply cut_ext (orderedCut_double x).toCuts
    · rw [onDouble_projectReversed, (reflectBoundaries h Y m).map_id, Category.comp_id,
          Category.id_comp]
    · rw [onDouble_projectOriginal, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply cut_ext (orderedCut_double _).toCuts
    · rw [onDouble_projectReversed, Functor.map_comp, Category.assoc, onDouble_projectReversed,
        ← Category.assoc (onDouble f), onDouble_projectReversed, Category.assoc]
    · rw [onDouble_projectOriginal, Category.assoc, onDouble_projectOriginal,
          ← Category.assoc (onDouble f),
        onDouble_projectOriginal, Category.assoc]

def positiveProjection : doubleFunctor h Y m ⟶ 𝟭 _ where
  app := projectOriginal
  naturality _ _ f := onDouble_projectOriginal f

def negativeProjection : doubleFunctor h Y m ⟶ reflectBoundaries h Y m where
  app := projectReversed
  naturality _ _ f := onDouble_projectReversed f

lemma parts (x : BoundaryIndex h Y m) :
    OrderedCut (negativeProjection.app x) (positiveProjection.app x) := orderedCut_double x

lemma sides (x : BoundaryIndex h Y m) :
    Cuts (positiveProjection.app x) (negativeProjection.app x) :=
  (parts x).toCuts.flip

lemma wire_positiveProjection (f : x ⟶ y) (k : Pos (double x)) (i : Pos y) :
    slotMap ((doubleFunctor h Y m).map f) k = some (secondHalf i) ↔
      ∃ j, k = secondHalf j ∧ slotMap f j = some i := by
  have := congrArg (fun g => slotMap g k = some i) (onDouble_projectOriginal f)
  simp only [slotMap_comp, Option.bind_eq_some_iff, wire_projectOriginal] at this
  refine Iff.trans ?_ this.to_iff
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩

lemma wire_negativeProjection (f : x ⟶ y) (k : Pos (double x)) (i : Pos y) :
    slotMap ((doubleFunctor h Y m).map f) k = some (firstHalf i) ↔
      ∃ j, k = firstHalf j ∧ slotMap ((reflectBoundaries h Y m).map f) j = some i := by
  have := congrArg (fun g => slotMap g k = some i) (onDouble_projectReversed f)
  simp only [slotMap_comp, Option.bind_eq_some_iff, wire_projectReversed] at this
  refine Iff.trans ?_ this.to_iff
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩

lemma wire_doubleFunctor_firstHalf (f : x ⟶ y) (i : Pos x) :
    slotMap ((doubleFunctor h Y m).map f) (firstHalf i) =
      (slotMap ((reflectBoundaries h Y m).map f) i).map firstHalf := by
  ext k
  rw [Option.map_eq_some_iff]
  induction k using slot_cases with
  | purple j =>
    rw [wire_negativeProjection]
    simp only [firstHalf_strict.injective.eq_iff]
    simp
  | amber j =>
    rw [wire_positiveProjection]
    exact iff_of_false
      (fun ⟨_, h, _⟩ => (firstHalf_lt_secondHalf ..).ne h)
      (fun ⟨_, _, h⟩ => (firstHalf_lt_secondHalf ..).ne h)

lemma wire_doubleFunctor_secondHalf (f : x ⟶ y) (i : Pos x) :
    slotMap ((doubleFunctor h Y m).map f) (secondHalf i) = (slotMap f i).map secondHalf := by
  ext k
  rw [Option.map_eq_some_iff]
  induction k using slot_cases with
  | amber j =>
    rw [wire_positiveProjection]
    simp only [secondHalf_strict.injective.eq_iff]
    simp
  | purple j =>
    rw [wire_negativeProjection]
    exact iff_of_false
      (fun ⟨_, h, _⟩ => (firstHalf_lt_secondHalf ..).ne h.symm)
      (fun ⟨_, _, h⟩ => (firstHalf_lt_secondHalf ..).ne h.symm)

lemma live_doubleFunctor_firstHalf (f : x ⟶ y) (i : Pos x) :
    firstHalf i ∈ live ((doubleFunctor h Y m).map f) ↔ i ∈
      live ((reflectBoundaries h Y m).map f) := by
  rw [mem_live, mem_live]
  simp_rw [wire_doubleFunctor_firstHalf]
  cases slotMap ((reflectBoundaries h Y m).map f) i <;> simp

lemma live_doubleFunctor_secondHalf (f : x ⟶ y) (i : Pos x) :
    secondHalf i ∈ live ((doubleFunctor h Y m).map f) ↔ i ∈ live f := by
  rw [mem_live, mem_live]
  simp_rw [wire_doubleFunctor_secondHalf]
  cases slotMap f i <;> simp

lemma projects_doubleFunctor {p : x ⟶ y} (hp : Projects p) :
    Projects ((doubleFunctor h Y m).map p) := by
  apply cut_projects (parts y).toCuts
  · rw [negativeProjection.naturality]
    exact proj_comp (parts x).fst ((leadRS h Y m).projects hp)
  · rw [positiveProjection.naturality]
    exact proj_comp (parts x).snd hp

variable (h Y m) in
lemma doubleFunctor_preservesSlots : PreservesCuts (doubleFunctor h Y m) where
  blank x bx := ⟨fun k => by
    induction k using slot_cases with
    | amber i | purple i => exact bx.false i⟩
  active hf k := by
    induction k using slot_cases with
    | purple i => exact (live_doubleFunctor_firstHalf _ _).mpr ((leadRS h Y m).active hf i)
    | amber i => exact (live_doubleFunctor_secondHalf _ _).mpr (hf i)
  projects hp := projects_doubleFunctor hp
  cuts c := ⟨projects_doubleFunctor c.fst, projects_doubleFunctor c.snd, by
    ext k
    induction k using slot_cases with
    | purple i =>
      rw [live_doubleFunctor_firstHalf, Set.mem_compl_iff, live_doubleFunctor_firstHalf, ((leadRS h Y m).cuts c).compl]; rfl
    | amber i =>
      rw [live_doubleFunctor_secondHalf, Set.mem_compl_iff, live_doubleFunctor_secondHalf, c.compl]; rfl⟩

lemma forgetHeights_live {x y : SpacedBoundaries h Y} (p : x ⟶ y) :
    live ((eraseSpacing h Y).map p) = live p :=
  Set.ext fun i => ((IndexedBoundary.forgetHeights h .spaced Y).orderedStrictOnSlots _).live_eq p i

lemma forgetHeights_positiveProjection (x : SpacedBoundaries h Y) :
    (eraseSpacing h Y).map (positiveProjection.app x) = positiveProjection.app
      ((eraseSpacing h Y).obj x) := by
  apply projects_ext ((eraseSpacingS h Y).projects (parts x).snd) (parts _).snd
  rw [forgetHeights_live]
  change live (projectOriginal x) = live (projectOriginal ((eraseSpacing h Y).obj x))
  ext i; simp only [mem_live, wire_projectOriginal]; rfl

lemma forgetHeights_negativeProjection (x : SpacedBoundaries h Y) :
    (eraseSpacing h Y).map (negativeProjection.app x) = negativeProjection.app
      ((eraseSpacing h Y).obj x) := by
  apply projects_ext ((eraseSpacingS h Y).projects (parts x).fst) (parts _).fst
  rw [forgetHeights_live]
  change live (projectReversed x) = live (projectReversed ((eraseSpacing h Y).obj x))
  ext i; simp only [mem_live, wire_projectReversed]; rfl

lemma forgetHeights_doubleFunctor_map {x y : SpacedBoundaries h Y} (f : x ⟶ y) :
    (eraseSpacing h Y).map ((doubleFunctor h Y .spaced).map f) =
      (doubleFunctor h Y .unspaced).map ((eraseSpacing h Y).map f) := by
  have w := cast_map (eraseSpacingR h Y) f
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp,
    Functor.comp_map, Functor.comp_map] at w
  apply cut_ext (parts ((eraseSpacing h Y).obj y)).toCuts
  · rw [negativeProjection.naturality, ← forgetHeights_negativeProjection, ← Functor.map_comp,
      negativeProjection.naturality, Functor.map_comp, w, forgetHeights_negativeProjection]
  · rw [positiveProjection.naturality, ← forgetHeights_positiveProjection, ← Functor.map_comp,
      positiveProjection.naturality, Functor.map_comp, forgetHeights_positiveProjection]
    rfl

variable (h Y) in
lemma forgetHeightsDoubleFunctor :
    doubleFunctor h Y .spaced ⋙ eraseSpacing h Y = eraseSpacing h Y ⋙ doubleFunctor h
      Y .unspaced := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact forgetHeights_doubleFunctor_map f

end

end OAI.Geometry.Skein.ReflectedComposition
