import OAI.CategoryTheory.DG.FixedSlots
import OAI.Geometry.Skein.ReflectedComposition.Doubling

/-!
Reversal acts on labeled rectangles and their projections. The double of an operation is fixed by
reversal and determines a diagram of fixed objects.
-/

/-! ## Reading rectangles by slot labels -/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}
variable {p : Topology.Prismᵒᵖ} {P : Topology.Prism} {x y z : BoundaryIndex h Y m}

abbrev input (x : BoundaryIndex h Y m) : Pos x → I := fun i => (color x i).i

structure RectLabel (Y : I → Manifold.Collars.OrientedManifold 2) where
  P : Topology.Prism
  i : I
  j : I
  box : RectPrism P (Y i) (Y j)

def RectLabel.rev (τ : RectLabel Y) : RectLabel Y := ⟨τ.P, τ.i, τ.j, τ.box.rev⟩

lemma RectLabel.rev_rev (τ : RectLabel Y) : τ.rev.rev = τ := by
  cases τ; simp only [rev, RectPrism.rev_rev]

def RectLabel.unit (P : Topology.Prism) (i : I) : RectLabel Y := ⟨P, i, i, .refl ..⟩

lemma RectLabel.rev_unit (P : Topology.Prism) (i : I) :
    (RectLabel.unit (Y := Y) P i).rev = RectLabel.unit P i :=
  congrArg (RectLabel.mk P i i) RectPrism.rev_refl

def RectLabel.At {ι : Type} {a : ι → I} {b : I}
    (l : List (InputRect P (Y ∘ a) (Y b))) (i : ι) (τ : RectLabel Y) : Prop :=
  ∃ d, ⟨i, d⟩ ∈ l ∧ τ = ⟨P, a i, b, d⟩

section
variable {ι κ : Type} {a : ι → I} {b : I} {c : κ → I}
  {l : List (InputRect P (Y ∘ a) (Y b))}

lemma rectLabel_used (i : ι) :
    i ∈ InputRect.used l ↔ ∃ τ, RectLabel.At l i τ := by
  rw [InputRect.mem_used]
  exact ⟨fun ⟨⟨_, d⟩, h, rfl⟩ => ⟨_, d, h, rfl⟩, fun ⟨_, _, h, _⟩ => ⟨_, h, rfl⟩⟩

lemma rectLabel_unique (nd : (InputRect.order l).Nodup) {i} {τ τ'}
    (h : RectLabel.At l i τ) (g : RectLabel.At l i τ') : τ = τ' := by
  obtain ⟨_, hd, rfl⟩ := h
  obtain ⟨_, he, rfl⟩ := g
  have eq := List.inj_on_of_nodup_map (f := InputRect.i) nd hd he rfl
  cases eq; rfl

lemma rectLabel_mem (i : ι) (d) :
    RectLabel.At l i ⟨P, a i, b, d⟩ ↔ ⟨i, d⟩ ∈ l := by
  exact ⟨fun ⟨_, h, e⟩ => by cases e; exact h, fun h => ⟨_, h, rfl⟩⟩

lemma rectLabel_reverse (i : ι) (τ : RectLabel Y) :
    RectLabel.At (InputRect.turn l) i τ ↔ RectLabel.At l i τ.rev := by
  have fw {l : List (InputRect P (Y ∘ a) (Y b))} {τ} :
      RectLabel.At l i τ → RectLabel.At (InputRect.turn l) i τ.rev := by
    rintro ⟨_, h, rfl⟩
    exact ⟨_, List.mem_map_of_mem (f := InputRect.rev) (List.mem_reverse.mpr h), rfl⟩
  constructor
  · intro h; simpa only [InputRect.turn_turn] using fw h
  · intro h; simpa only [RectLabel.rev_rev] using fw h

lemma right_unit {i j k : I} (d : RectPrism P (Y i) (Y j)) {e : RectPrism P (Y j) (Y k)}
    (he : RectLabel.mk (Y := Y) P j k e = RectLabel.unit P j) :
    RectLabel.mk (Y := Y) P i k (d.seq e) = RectLabel.mk P i j d := by
  cases he; rw [RectPrism.seq_refl]

lemma left_unit {i j k : I} {d : RectPrism P (Y i) (Y j)} (e : RectPrism P (Y j) (Y k))
    (hd : RectLabel.mk (Y := Y) P i j d = RectLabel.unit P i) :
    RectLabel.mk (Y := Y) P i k (d.seq e) = RectLabel.mk P j k e := by
  cases hd; rw [RectPrism.refl_seq]

def IdentityPlacementTags (l : List (InputRect P (Y ∘ a) (Y b))) :=
  ∀ i τ, RectLabel.At l i τ → τ = RectLabel.unit P (a i)

variable (s : ∀ j : ι, List (InputRect P (Y ∘ c) (Y (a j))))

lemma rectLabel_sub (i : κ) (τ : RectLabel Y) :
    RectLabel.At (InputRect.sub l s) i τ ↔
      ∃ j d e, ⟨j, e⟩ ∈ l ∧ ⟨i, d⟩ ∈ s j ∧ τ = ⟨P, c i, b, d.seq e⟩ := by
  constructor
  · rintro ⟨d, h, rfl⟩
    obtain ⟨⟨j, e⟩, hj, m⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨i, _⟩, hi, eq⟩ := List.mem_map.mp m
    cases eq
    exact ⟨j, _, _, hj, hi, rfl⟩
  · rintro ⟨j, d, e, hj, hi, rfl⟩
    exact ⟨_, List.mem_flatMap.mpr ⟨_, hj, List.mem_map.mpr ⟨_, hi, rfl⟩⟩, rfl⟩

lemma rectLabel_sub_left (h : ∀ j, IdentityPlacementTags (s j)) (i : κ) (τ : RectLabel Y) :
    RectLabel.At (InputRect.sub l s) i τ ↔
      ∃ j, i ∈ InputRect.used (s j) ∧ RectLabel.At l j τ := by
  rw [rectLabel_sub]
  constructor
  · rintro ⟨j, d, e, hj, hi, rfl⟩
    exact ⟨j, (InputRect.mem_used ..).mpr ⟨_, hi, rfl⟩, e, hj, left_unit e (h j _ _ ⟨_, hi, rfl⟩)⟩
  · rintro ⟨j, m, e, hj, rfl⟩
    obtain ⟨_, d, hi, _⟩ := (rectLabel_used ..).mp m
    exact ⟨j, d, e, hj, hi, (left_unit e (h j _ _ ⟨_, hi, rfl⟩)).symm⟩

lemma rectLabel_sub_right (h : IdentityPlacementTags l) (i : κ) (τ : RectLabel Y) :
    RectLabel.At (InputRect.sub l s) i τ ↔
      ∃ j ∈ InputRect.used l, RectLabel.At (s j) i τ := by
  rw [rectLabel_sub]
  constructor
  · rintro ⟨j, d, e, hj, hi, rfl⟩
    exact ⟨j, (InputRect.mem_used ..).mpr ⟨_, hj, rfl⟩, d, hi, right_unit d (h _ _ ⟨_, hj, rfl⟩)⟩
  · rintro ⟨j, m, d, hi, rfl⟩
    obtain ⟨_, e, hj, _⟩ := (rectLabel_used ..).mp m
    exact ⟨j, d, e, hj, hi, (right_unit d (h _ _ ⟨_, hj, rfl⟩)).symm⟩

lemma rectLabel_ext [LinearOrder ι] (hl : (InputRect.order l).Pairwise (· < ·))
    {l'} (hl' : (InputRect.order (P := P) (X := Y ∘ a) (Y := Y b) l').Pairwise (· < ·))
    (e : ∀ i τ, RectLabel.At l i τ ↔ RectLabel.At l' i τ) :
    l = l' := by
  exact List.Perm.eq_of_pairwise (le := fun s t => InputRect.i s < InputRect.i t)
    (fun _ _ _ _ h k => (h.not_gt k).elim) (List.pairwise_map.mp hl) (List.pairwise_map.mp hl')
    (List.perm_ext_iff_of_nodup
      (List.Nodup.of_map InputRect.i (hl.imp (fun h => h.ne)))
      (List.Nodup.of_map InputRect.i (hl'.imp (fun h => h.ne))) |>.mpr
      (fun ⟨i,d⟩ => by rw [← rectLabel_mem,← rectLabel_mem,e]))

end

def Passes (f : x ⟶ y) (i : Pos x) (j : Pos y) (τ : RectLabel Y) :=
  RectLabel.At (a := input x) (b := input y j) (word f j).tiles i τ

def IdentityPlacementAt (f : x ⟶ y) (j : Pos y) :=
  IdentityPlacementTags (a := input x) (b := input y j) (word f j).tiles

structure PhaseDataRectLabel (Y : I → Manifold.Collars.OrientedManifold 2) where
  P : Topology.Prism
  j : I
  K : P → LogField (Y j)

def phaseData (f : x ⟶ y) (j : Pos y) : PhaseDataRectLabel Y :=
  ⟨_, input y j, (word f j).phaseLog⟩

lemma passes_ext {f g : x ⟶ y} (b : f.base = g.base)
    (e : ∀ i j τ, Passes f i j τ ↔ Passes g i j τ)
    (c : ∀ j, phaseData f j = phaseData g j) :
    f = g := by
  apply arrow_ext b (fun j => rectLabel_ext (a := input x) (word_ordered f j) (word_ordered g j)
    (fun i => e i j))
  intro j; specialize c j
  injection c

lemma passes_wire (f : x ⟶ y) (i : Pos x) (j : Pos y) :
    slotMap f i = some j ↔ ∃ τ, Passes f i j τ :=
  (wire_word ..).trans (rectLabel_used (a := input x) _)

lemma Passes.wire {f : x ⟶ y} {i j τ} (h : Passes f i j τ) :
    slotMap f i = some j :=
  (passes_wire ..).mpr ⟨_, h⟩

lemma Passes.unique {f : x ⟶ y} {i j τ τ'} (h : Passes f i j τ) (g : Passes f i j τ') :
    τ = τ' :=
  rectLabel_unique (word f j).fit.distinct h g

lemma arrow_eq_iff {x' y' : BoundaryIndex h Y m} (hx : x = x') (hy : y = y')
    (f : x ⟶ y) (g : x' ⟶ y') :
    eqToHom hx ≫ g = f ≫ eqToHom hy ↔
      (eqToHom (congrArg OAI.CategoryTheory.DG.Grothendieck.base hx) ≫ g.base = f.base ≫
          eqToHom (congrArg OAI.CategoryTheory.DG.Grothendieck.base hy)) ∧
      (∀ i j τ, Passes f i j τ ↔ Passes g (cast (congrArg Pos hx) i)
        (cast (congrArg Pos hy) j) τ) ∧
      ∀ j, phaseData f j = phaseData g (cast (congrArg Pos hy) j) := by
  subst x' y'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, cast_eq]
  exact ⟨fun e => by subst g; simp, fun ⟨b, w, c⟩ => (passes_ext b.symm w c).symm⟩

section
variable {u v : TermContext (IndexedBoundary h m Y p)} {b : IndexedBoundary h m Y p}

abbrev inputs (u : TermContext (IndexedBoundary h m Y p)) : u.Pos → I :=
  fun i => (u.color i).i

lemma identityPlacement_var (i : u.Pos) (c : u.color i = b) :
    IdentityPlacementTags (a := inputs u) (b := b.i) (IndexedBoundary.read (u.asVar i b c)).tiles ∧
      (IndexedBoundary.read (u.asVar i b c)).phaseLog = 0 := by
  subst b
  refine ⟨?_, rfl⟩
  rintro j τ ⟨d, m, rfl⟩
  cases List.mem_singleton.mp m
  rfl

def shuffle (t : SubstitutionSystem.Term v b) (r : v.Pos → u.Pos)
    (hr : Function.Injective r) (hc : ∀ i, u.color (r i) = v.color i) :
    SubstitutionSystem.Term u b :=
  SubstitutionSystem.sub t _ (u.select v r hr hc).apart

lemma rectLabel_shuffle (t : SubstitutionSystem.Term v b) (r : v.Pos → u.Pos) (hr hc i τ) :
    RectLabel.At (a := inputs u) (b := b.i) (IndexedBoundary.read (shuffle t r hr hc)).tiles i τ ↔
      ∃ j, i = r j ∧ RectLabel.At (a := inputs v) (b := b.i) (IndexedBoundary.read t).tiles j
        τ := by
  refine (rectLabel_sub_left (a := inputs v)
    (fun j => (IndexedBoundary.read (u.asVar (r j) _ (hc j))).tiles)
    (fun j => (identityPlacement_var _ _).1) i τ).trans ?_
  refine exists_congr (fun j => and_congr ?_ Iff.rfl)
  change i ∈ SubstitutionSystem.used _ ↔ _
  rw [TermContext.used_asVar]
  rfl

lemma phaseLog_shuffle (t : SubstitutionSystem.Term v b) (r : v.Pos → u.Pos) (hr hc) :
    (IndexedBoundary.read (shuffle t r hr hc)).phaseLog = (IndexedBoundary.read t).phaseLog := by
  change (IndexedBoundary.read t).phaseLog + InputRect.sumLogs (IndexedBoundary.read t).tiles
    (fun j => (IndexedBoundary.read (u.asVar (r j) _ (hc j))).phaseLog) = _
  rw [funext (fun j => (identityPlacement_var _ (hc j)).2), InputRect.sumLogs_zero, add_zero]

lemma mirror_rectLabel (g : u ⟶ v) (i : u.Pos) (j : v.Pos) (τ : RectLabel Y) :
    RectLabel.At (a := inputs u.reverse) (b := inputs v j.rev)
      (IndexedBoundary.read ((TermContext.mirror.map g).term j)).tiles i τ ↔
    RectLabel.At (a := inputs u) (b := inputs v j.rev)
      (IndexedBoundary.read (g.term j.rev)).tiles i.rev τ := by
  rw [TermContext.mirror_term]
  refine (rectLabel_shuffle (u := u.reverse) (g.term j.rev) Fin.rev Fin.rev_injective
    (fun k => congrArg u.color k.rev_rev) i τ).trans ?_
  constructor
  · rintro ⟨k, rfl, h⟩; rw [Fin.rev_rev]; exact h
  · exact fun h => ⟨_, i.rev_rev.symm, h⟩

lemma mirror_phaseLog (g : u ⟶ v) (j : v.Pos) :
    (IndexedBoundary.read ((TermContext.mirror.map g).term j)).phaseLog =
      (IndexedBoundary.read (g.term j.rev)).phaseLog := by
  rw [TermContext.mirror_term]
  exact phaseLog_shuffle (u := u.reverse) (g.term j.rev) Fin.rev Fin.rev_injective
    (fun k => congrArg u.color k.rev_rev)

end

private abbrev reverseFiber (f : x ⟶ y) :=
  (((IndexedBoundary.mirror h m Y).map y.base).raw.map f.fiber.hom)

lemma passes_reversal (f : x ⟶ y) (i : Pos x) (j : Pos y) (τ : RectLabel Y) :
    Passes ((reflectBoundaries h Y m).map f) i j τ ↔ Passes f i.rev j.rev τ.rev := by
  exact (mirror_rectLabel (reverseFiber f) i j τ).trans
    (rectLabel_reverse (a := input x) (l := (word f j.rev).tiles) i.rev τ)

def PhaseDataRectLabel.rev (t : PhaseDataRectLabel Y) : PhaseDataRectLabel Y :=
  ⟨_, t.j, reverseLog t.K⟩

lemma PhaseDataRectLabel.rev_rev (t : PhaseDataRectLabel Y) : t.rev.rev = t :=
  congrArg (mk t.P t.j) (funext fun _ => LogField.rev_rev _)

lemma phaseData_reversal (f : x ⟶ y) (j : Pos y) :
    phaseData ((reflectBoundaries h Y m).map f) j = (phaseData f j.rev).rev := by
  exact congrArg (PhaseDataRectLabel.mk _ (input y j.rev)) (mirror_phaseLog (reverseFiber f) j)

lemma fixed_obj (x : BoundaryIndex h Y m) :
    (reflectBoundaries h Y m).obj x = x ↔ ∀ i : Pos x, invert (color x i.rev) = color x i := by
  obtain ⟨b, ⟨n, c⟩, _⟩ := x
  constructor
  · intro e; injection e with _ e; injection e with e; injection e with _ e; exact congrFun e
  · exact fun h => congrArg (fun d => (⟨b, ⟨⟨n, d⟩, trivial⟩⟩ : BoundaryIndex _ _ _)) (funext h)

lemma reverse_twice (x : BoundaryIndex h Y m) :
    (reflectBoundaries h Y m).obj ((reflectBoundaries h Y m).obj x) = x := by
  obtain ⟨b, ⟨n, c⟩, _⟩ := x
  exact congrArg (fun d => (⟨b, ⟨⟨n, d⟩, trivial⟩⟩ : BoundaryIndex h Y m))
    (show (fun i => c i.rev.rev) = c from funext fun i => congrArg c i.rev_rev)

lemma reverse_twice_map (f : x ⟶ y) :
    eqToHom (reverse_twice x) ≫ f =
      (reflectBoundaries h Y m).map ((reflectBoundaries h Y m).map f) ≫
        eqToHom (reverse_twice y) := by
  rw [arrow_eq_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro i j τ
    rw [passes_reversal, passes_reversal, Fin.rev_rev, Fin.rev_rev, RectLabel.rev_rev]
    rfl
  · intro j; rw [phaseData_reversal, phaseData_reversal, Fin.rev_rev, PhaseDataRectLabel.rev_rev]; rfl

end

end OAI.Geometry.Skein.ReflectedComposition

/-! ## Center -/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}
variable {x y : BoundaryIndex h Y m}

lemma reversal_tight (h) (Y : I → Manifold.Collars.OrientedManifold 2) (m) :
    PreservesSlots (reflectBoundaries h Y m) :=
  (IndexedBoundary.mirror h m Y).reversePreservesSlots _

lemma wire_reversal (f : x ⟶ y) (i : Pos x) :
    slotMap ((reflectBoundaries h Y m).map f) i.rev = (slotMap f i).map Fin.rev :=
  (IndexedBoundary.mirror h m Y).slotMap_reverseTotalMap _ f i

lemma live_reversal (f : x ⟶ y) (i : Pos x) :
    i.rev ∈ live ((reflectBoundaries h Y m).map f) ↔ i ∈ live f := by
  rw [mem_live, mem_live]
  simp_rw [wire_reversal]
  cases slotMap f i <;> simp

lemma projects_cast (e : x = y) : Projects (eqToHom e) := by subst y; exact proj_id _

lemma double_fixed (x : BoundaryIndex h Y m) :
    (reflectBoundaries h Y m).obj (double x) = double x := by
  rw [fixed_obj]
  intro k
  induction k using slot_cases with
  | amber i => rw [← firstHalf_rev,color_firstHalf,color_secondHalf,Fin.rev_rev]; rfl
  | purple i => rw [← secondHalf_rev,color_secondHalf,color_firstHalf]

lemma reverse_projectOriginal (x : BoundaryIndex h Y m) :
    (reflectBoundaries h Y m).map (projectOriginal x) = eqToHom (double_fixed x) ≫
      projectReversed x := by
  apply projects_ext ((leadRS h Y m).projects (orderedCut_double x).snd)
    (proj_comp (projects_cast _) (orderedCut_double x).fst)
  ext k
  obtain ⟨k, rfl⟩ := Fin.rev_surjective (n := len (double x)) k
  rw [live_reversal, mem_live_comp (slotMap_eqToHom _ _)]
  change k ∈ live (projectOriginal x) ↔ k.rev ∈ live (projectReversed x)
  rw [mem_live, mem_live]; simp only [wire_projectOriginal, wire_projectReversed]
  exact ⟨fun ⟨i, h⟩ => ⟨_, by rw [h, firstHalf_rev i]⟩, fun ⟨j, h⟩ =>
    ⟨_,by rw [secondHalf_rev j,← h,Fin.rev_rev]⟩⟩

lemma reverse_projectReversed (x : BoundaryIndex h Y m) :
    (reflectBoundaries h Y m).map (projectReversed x) ≫ eqToHom (reverse_twice x) =
      eqToHom (double_fixed x) ≫ projectOriginal x := by
  have := reverse_twice_map (projectOriginal x)
  rw [reverse_projectOriginal, Functor.map_comp, eqToHom_map, Category.assoc] at this
  apply (cancel_epi (eqToHom (congrArg (reflectBoundaries h Y m).obj (double_fixed x)))).mp
  rw [← this, ← Category.assoc, eqToHom_trans]

lemma onDouble_fixed (f : x ⟶ y) :
    eqToHom (double_fixed x) ≫ onDouble f =
      (reflectBoundaries h Y m).map (onDouble f) ≫ eqToHom (double_fixed y) := by
  apply cut_ext (orderedCut_double y).toCuts
  · rw [Category.assoc, onDouble_projectReversed, ← Category.assoc, ← reverse_projectOriginal,
        Category.assoc, ← reverse_projectOriginal, ← Functor.map_comp, ← Functor.map_comp, onDouble_projectOriginal]
  · rw [Category.assoc, onDouble_projectOriginal, ← Category.assoc, ← reverse_projectReversed,
        Category.assoc,
        reverse_twice_map, Category.assoc ((reflectBoundaries h Y m).map (onDouble f)), ← reverse_projectReversed,
        ← Category.assoc, ← Functor.map_comp,
        ← Category.assoc ((reflectBoundaries h Y m).map (onDouble f)), ← Functor.map_comp, onDouble_projectReversed]

variable (h Y) in
abbrev FixedDiagrams := FixedSubcategory (reversal_tight h Y .unspaced)

variable (h Y) in
def doubleToFixed : UnspacedBoundaries h Y ⥤ FixedDiagrams h Y where
  obj x := ⟨(doubleFunctor h Y .unspaced).obj x, double_fixed x⟩
  map f := ⟨(doubleFunctor h Y .unspaced).map f, onDouble_fixed f⟩
  map_id x := FixedSubcategory.Hom.ext ((doubleFunctor h Y .unspaced).map_id x)
  map_comp f g := FixedSubcategory.Hom.ext ((doubleFunctor h Y .unspaced).map_comp f g)

variable (h Y) in
lemma doubleToFixedS : PreservesCuts (doubleToFixed h Y) :=
  FixedSubcategory.from_preservesCuts (doubleFunctor_preservesSlots h Y .unspaced)

lemma perm (x : FixedDiagrams h Y) (i : Pos x.val) : x.perm i = i.rev := by
  suffices (FixedSubcategory.slotEquiv (reversal_tight h Y .unspaced) x.val) i = i.rev from this
  let T := reversal_tight h Y .unspaced
  have := T.mem_live_map (slice x.val i) i |>.mpr (by rw [live_slice]; exact rfl)
  let j : Pos x.val := (FixedSubcategory.slotEquiv T x.val) i
  have e : j.rev ∈ live (slice x.val i) :=
    (live_reversal _ _).mp (by rw [Fin.rev_rev]; exact this)
  rw [live_slice, Set.mem_singleton_iff] at e
  change j = _; rw [← e, Fin.rev_rev]

lemma pack_eq (x : FixedDiagrams h Y) (i j : Pos x.val) :
    x.orbitClass i = x.orbitClass j ↔ i = j ∨ i = j.rev := by
  constructor
  · intro e
    let t : x.Orbit → Prop :=
      Quot.lift (fun k : Pos x.val => i = k ∨ i = k.rev) (by
        intro a b h
        subst b
        rw [perm, Fin.rev_rev, or_comm])
    exact show t (x.orbitClass j) from e ▸ (show t (x.orbitClass i) from Or.inl rfl)
  · rintro (rfl|rfl)
    · rfl
    · rw [← perm, x.orbitClass_perm]

lemma fixed_iff {x y : FixedDiagrams h Y} (f : x.val ⟶ y.val) :
    eqToHom x.fixed ≫ f = (reflectBoundaries h Y .unspaced).map f ≫ eqToHom y.fixed ↔
      (∀ (i : Pos x.val) (j : Pos y.val) τ, Passes f i.rev j.rev τ.rev ↔ Passes f i j τ) ∧
      ∀ j : Pos y.val, (phaseData f j.rev).rev = phaseData f j := by
  rw [arrow_eq_iff]
  have b : (eqToHom (congrArg OAI.CategoryTheory.DG.Grothendieck.base x.fixed)) ≫ f.base =
      ((reflectBoundaries h Y .unspaced).map f).base ≫ eqToHom (congrArg OAI.CategoryTheory.DG.Grothendieck.base y.fixed) := rfl
  rw [and_iff_right b]
  simp only [passes_reversal, phaseData_reversal]; rfl

lemma fixedDiagrams_wire {x y : FixedDiagrams h Y} (f : x ⟶ y) (i : Pos x.val) :
    slotMap f.val i.rev = (slotMap f.val i).map Fin.rev := by
  rw [← perm, FixedSubcategory.slotMap_perm]
  cases slotMap f.val i
  · rfl
  · simp only [Option.map_some, perm]

end

end OAI.Geometry.Skein.ReflectedComposition
