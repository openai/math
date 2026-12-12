import OAI.Geometry.Skein.Lee.DiagramExchange
import OAI.Geometry.Skein.SignedMovie.Homology

/-!
The Seifert circle count, mirror writhe and color weights determine the scalar converting a closed
movie map to the ordinary normalization.
-/

/-! ## Gauge on closed words -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

namespace Gauge
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.Complexes Lee.Complexes.Matching

abbrev sqrtTwo : ℂ := leeRoot true

theorem sqrtTwo_ne_zero : sqrtTwo ≠ 0 := leeRoot_ne_zero _

/- Intrinsic product even though the index type of circles is arbitrary. -/
section intrinsic
variable {V W : Type} {M : Matching EmptyEndpoints EmptyEndpoints}
  (v : Components M (Equiv.refl EmptyEndpoints) V) (w : Components M (Equiv.refl EmptyEndpoints) W)

/-- Yoneda transport of loop indices. -/
def circleMap := w.loop (v.coloringEquiv V (emptyColoring, id))

theorem labels_circleMap {U : Type} (s : M.Coloring U) :
    v.loop s ∘ circleMap v w = w.loop s := by
  let t := v.coloringEquiv V (emptyColoring, id)
  have hs : t.recolor (v.loop s) = s := by
    unfold t; rw [v.natural]
    exact Eq.trans (congrArg (fun f => v.coloringEquiv _ (f, v.loop s))
      (Subsingleton.elim (v.loop s ∘ emptyColoring) s.L)) (v.extend_restrict s)
  have k := w.natural (v.loop s) t.L (circleMap v w)
  have a : w.coloringEquiv _ (t.L, circleMap v w) = t := w.extend_restrict t
  rw [a, hs] at k
  exact (congrArg (fun z => z.2) ((w.coloringEquiv U).symm_apply_apply _)).symm.trans
    (congrArg w.loop k.symm)

theorem leftInverse_circleMap : Function.LeftInverse (circleMap w v) (circleMap v w) :=
  fun z => congrFun ((labels_circleMap v w (w.coloringEquiv W (emptyColoring, id))).trans
    (congrArg Prod.snd ((w.coloringEquiv W).symm_apply_apply _))) z

def circleEquiv : W ≃ V := ⟨_, _, leftInverse_circleMap v w, leftInverse_circleMap w v⟩

theorem weight_independent [Fintype V] [Fintype W] (s : M.State) :
    (∏ i, leeRoot (w.loop s i)) = ∏ i, leeRoot (v.loop s i) :=
  Fintype.prod_equiv (circleEquiv v w) _ _ fun i => by rw [←labels_circleMap v w s]; rfl

end intrinsic

abbrev seifertState (x : ClosedWord) : x.State := x.basedComplex.baseState.val

abbrev seifertVertex (x : ClosedWord) := (seifertState x).1

abbrev seifertResolution (x : ClosedWord) :=
  x.basedComplex.complex.gradedSum.resolution (seifertVertex x)

def circleCount (x : ClosedWord) : ℕ :=
  Fintype.card ((CircleDecompositions.arbitrary x.basedComplex.complex).circles (seifertVertex x))

def mirrorWrithe (x : ClosedWord) : ℤ := - x.basedComplex.complex.gradedSum.q (seifertVertex x)

def circleWeight (x : ClosedWord) : ℂ :=
  let w := (CircleDecompositions.arbitrary x.basedComplex.complex).components (seifertVertex x)
  ∏ i, leeRoot (w.loop (seifertState x).2 i)

def objectFactor (x : ClosedWord) := sqrtTwo ^ (mirrorWrithe x + circleCount x) / circleWeight x

theorem circleCount_eq_card {x : ClosedWord} {V : Type} [Fintype V]
    (v : (seifertResolution x).Components (Equiv.refl EmptyEndpoints) V) :
    circleCount x = Fintype.card V :=
  Fintype.card_congr (circleEquiv v ((CircleDecompositions.arbitrary _).components
        (seifertVertex x)))

theorem circleWeight_eq_prod {x : ClosedWord} {V : Type} [Fintype V]
    (v : (seifertResolution x).Components (Equiv.refl EmptyEndpoints) V) :
    circleWeight x = ∏ i, leeRoot (v.loop (seifertState x).2 i) :=
  weight_independent v _ _

theorem circleWeight_ne_zero (x : ClosedWord) : circleWeight x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => leeRoot_ne_zero _

theorem objectFactor_ne_zero (x : ClosedWord) : objectFactor x ≠ 0 :=
  div_ne_zero (zpow_ne_zero _ sqrtTwo_ne_zero) (circleWeight_ne_zero x)

def scalar (x y : ClosedWord) (q : ℤ) := sqrtTwo ^ q * objectFactor y / objectFactor x

theorem scalar_ne_zero (x y q) : scalar x y q ≠ 0 :=
  div_ne_zero (mul_ne_zero (zpow_ne_zero _ sqrtTwo_ne_zero) (objectFactor_ne_zero _))
    (objectFactor_ne_zero _)

@[simp] theorem scalar_self (x) : scalar x x 0 = 1 := by
  rw [scalar, zpow_zero, one_mul, div_self (objectFactor_ne_zero x)]

theorem scalar_comp (x y z) (p q) :
    scalar x z (p+q) = scalar x y p * scalar y z q := by
  unfold scalar
  rw [zpow_add₀ sqrtTwo_ne_zero]; field_simp [objectFactor_ne_zero]

theorem objectFactor_empty : objectFactor emptyWord = 1 := by
  have i : ThroughMatching (seifertResolution emptyWord) (Equiv.refl EmptyEndpoints) :=
    vacuumMatching
  have h : mirrorWrithe emptyWord = 0 := neg_zero
  simp only [objectFactor, h, circleCount_eq_card i, circleWeight_eq_prod i, Fintype.card_empty,
    Fintype.prod_empty, div_one, Int.ofNat_zero, add_zero, zpow_zero]

variable {W X Y Z : FilteredComplex} (x y z : ClosedWord)

/-- Apply normalization from x to y. -/
def normalize (a : FilteredMap W X) := a.scale (scalar x y a.shift)

@[simp] theorem normalize_id : normalize x x (FilteredMap.id W) = FilteredMap.id W := by
  simp [normalize, show (FilteredMap.id W).shift = 0 from rfl]

theorem normalize_comp (a : FilteredMap W X) (b : FilteredMap X Y) :
    normalize x z (a.thenMap b) = (normalize x y a).thenMap (normalize y z b) := by
  unfold normalize
  rw [FilteredMap.thenMap_scale, FilteredMap.thenMap_shift, scalar_comp]

theorem normalize_homotopic {a b : FilteredMap W X} (p : a ≈ b) :
    normalize x y a ≈ normalize x y b := by
  unfold normalize; rw [FilteredMap.shift_eq p]
  exact FilteredMap.homotopic_scale _ p

end Gauge

end

end OAI.Geometry.Skein.SignedMovie

/-! ## Gauge is multiplicative -/

namespace OAI.Geometry.Skein.SignedMovie.Gauge

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Lee.Complexes Lee.Complexes.Matching Lee.Tangle
  Lee.Tangle.Boundary
open Lee.BasedTangle Lee.Diagram

section named
variable {A B C : Boundary} {x : Boundary.Resolution A B} {y z : Boundary.Resolution B C}
  {I J : Type}

private def mapRight (x : Boundary.Resolution A B) (m : y.ColoringEquiv z) (u : (x◆y).Coloring I) :=
  glueColorings (Boundary.components u).1 (m.key.equiv _ (Boundary.components u).2)
    ((compatible u).trans ((sameEnds_iff ..).mp (m.align _)).1)

private lemma split_mapRight (m : y.ColoringEquiv z) (u : (x◆y).Coloring I) :
    Boundary.components (mapRight x m u) = ((Boundary.components u).1,
        m.key.equiv _ (Boundary.components u).2) := components_glue ..

def coloringEquivRight (x : Boundary.Resolution A B) (m : y.ColoringEquiv z) :
    (x◆y).ColoringEquiv (x◆z) where
  key :=
    { equiv := fun _ => {
                        toFun := mapRight x m
                        invFun := mapRight x m.symm
                        left_inv := by
                          intro a
                          apply Tangle.state_ext
                          erw [split_mapRight, split_mapRight]
                          exact Prod.ext rfl ((m.key.equiv _).symm_apply_apply _)
                        right_inv := by
                          intro a
                          apply Tangle.state_ext
                          erw [split_mapRight, split_mapRight]
                          exact Prod.ext rfl ((m.key.equiv _).apply_symm_apply _) }
      natural := by
        intro _ _ p a
        change mapRight x m (a.recolor p) = (mapRight x m a).recolor p
        apply Tangle.state_ext
        erw [split_mapRight, components_recolor, components_recolor, split_mapRight]
        exact Prod.ext rfl (m.key.natural ..) }
  align := by
    intro _ a
    change SameEnds a (mapRight x m a)
    rw [sameEnds_iff, (colors_components a).1, (colors_components a).2,
        (colors_components (mapRight ..)).1, (colors_components (mapRight ..)).2, split_mapRight]
    exact ⟨rfl, ((sameEnds_iff ..).mp (m.align _)).2⟩

end named

namespace Seifert
variable {A B C D : BasedBoundary}

abbrev resolution (r : BasedComplex A B) :=
  r.complex.gradedSum.resolution r.baseState.val.1

abbrev coloring (r : BasedComplex A B) := r.baseState.val.2

abbrev quantumDegree (r : BasedComplex A B) := r.complex.gradedSum.q r.baseState.val.1

structure Identification (r s : BasedComplex A B) extends ColoringEquiv (resolution r)
    (resolution s) where
  coloring_eq : key.equiv _ (coloring r) = coloring s
  degree_eq : quantumDegree r = quantumDegree s

def trans {r s t : BasedComplex A B} (i : Identification r s) (j : Identification s t) :
    Identification r t where
  toColoringEquiv := i.toColoringEquiv.trans j.toColoringEquiv
  coloring_eq := (congrArg _ i.coloring_eq).trans j.coloring_eq
  degree_eq := i.degree_eq.trans j.degree_eq

theorem coloring_comp (r : BasedComplex A B) (s : BasedComplex B C) :
    Boundary.components (x := resolution r) (y := resolution s) (coloring (r ⋆ s)) =
      (coloring r, coloring s) :=
  components_glue ..

theorem quantumDegree_comp (r : BasedComplex A B) (s : BasedComplex B C) :
    quantumDegree (r ⋆ s) = quantumDegree r + quantumDegree s := rfl

def append (r : BasedComplex A B) {s t : BasedComplex B C} (i : Identification s t) :
    Identification (r ⋆ s) (r ⋆ t) where
  toColoringEquiv := coloringEquivRight _ i.toColoringEquiv
  coloring_eq := by
    apply Tangle.state_ext (x := resolution r) (y := resolution t)
    erw [split_mapRight i.toColoringEquiv (coloring (r ⋆ s)), coloring_comp, coloring_comp]
    exact Prod.ext rfl i.coloring_eq
  degree_eq := by rw [quantumDegree_comp, quantumDegree_comp, i.degree_eq]

def assoc (r : BasedComplex A B) (s : BasedComplex B C) (t : BasedComplex C D) :
    Identification ((r ⋆ s) ⋆ t) (r ⋆ (s ⋆ t)) where
  toColoringEquiv := resolutionAssoc
  coloring_eq := by
    have h :=
      resolutionAssoc_apply (x := resolution r) (y := resolution s) (z := resolution t) _
        (coloring ((r ⋆ s) ⋆ t))
    unfold splitLeft splitRight at h
    erw [coloring_comp (r ⋆ s) t] at h
    dsimp only [Prod.fst, Prod.snd] at h
    erw [coloring_comp r s] at h
    apply Tangle.state_ext (x := resolution r) (y := resolution s ◆ resolution t)
    erw [coloring_comp r (s ⋆ t)]
    exact Prod.ext (Prod.mk.inj h).1
      (Tangle.state_ext ((Prod.mk.inj h).2.trans (coloring_comp ..).symm))
  degree_eq := add_assoc ..

def id_comp (r : BasedComplex A B) :
    Identification (BasedTangle.unit A ⋆ r) r where
  toColoringEquiv := resolutionRightUnitor
  coloring_eq := congrArg Prod.snd (coloring_comp ..)
  degree_eq := zero_add _

def path_append {E F G : OrientedBoundary} : (x : Word E F) → (y : Word F G) →
    Identification (x.basedComplex ⋆ y.basedComplex) (x.cat y).basedComplex
  | .nil _, y => id_comp _
  | .cons a b, y => trans (assoc a.basedComplex b.basedComplex y.basedComplex) (append _ (path_append b y))

end Seifert

section ware

variable {V W I : Type}
         {M N : Boundary.Resolution emptyBoundary.basedBoundary.toBoundary
             emptyBoundary.basedBoundary.toBoundary}
         (x : Components M (Equiv.refl EmptyEndpoints) V) (y : Components N
             (Equiv.refl EmptyEndpoints) W)

private def combineLabels (p : V ⊕ W → I) : (M ◆ N).Coloring I :=
  glueColorings (x.coloringEquiv _ (emptyColoring, p ∘ Sum.inl))
       (y.coloringEquiv _ (emptyColoring, p ∘ Sum.inr)) (Subsingleton.elim ..)

private def splitLabels (c : (M ◆ N).Coloring I) : (V ⊕ W → I) :=
  Sum.elim (x.loop (Boundary.components c).1) (y.loop (Boundary.components c).2)

private def labelsEquiv (I : Type) :
    ((EmptyEndpoints → I) × ((V ⊕ W) → I)) ≃ (M ◆ N).Coloring I where
  toFun p := combineLabels x y p.2
  invFun c := (emptyColoring, splitLabels x y c)
  left_inv := by
    intro p
    refine Prod.ext (Subsingleton.elim ..) ?_
    simp only [combineLabels, splitLabels, components_glue, Components.loop, Equiv.symm_apply_apply]
    ext (_|_) <;> rfl
  right_inv := by
    intro c
    apply Tangle.state_ext
    change Boundary.components (combineLabels x y (splitLabels x y c)) = Boundary.components c
    rw [combineLabels, components_glue]
    exact Prod.ext
      ((congrArg (fun f => x.coloringEquiv _ (f, x.loop (Boundary.components c).1)) (Subsingleton.elim ..)).trans
        (x.extend_restrict _))
      ((congrArg (fun f => y.coloringEquiv _ (f, y.loop (Boundary.components c).2)) (Subsingleton.elim ..)).trans
        (y.extend_restrict _))

def unionLabels : Components (M ◆ N) (Equiv.refl EmptyEndpoints) (V ⊕ W) where
  coloringEquiv := labelsEquiv x y
  left_extend _ _ := Subsingleton.elim ..
  right_eq _ := Subsingleton.elim ..
  natural := by
    intro A B f p z
    change (combineLabels x y z).recolor f = combineLabels x y (f ∘ z)
    apply Tangle.state_ext
    rw [components_recolor, combineLabels, combineLabels, components_glue, components_glue]
    simp only [x.natural, y.natural]
    erw [show f ∘ (emptyColoring : EmptyEndpoints → A) = emptyColoring from Subsingleton.elim ..]
    rfl

theorem unionLabels_apply (c : (M ◆ N).Coloring I) :
    (unionLabels x y).loop c = Sum.elim (x.loop (Boundary.components c).1)
      (y.loop (Boundary.components c).2) := rfl

end ware

def concatenatedLabels {x y : ClosedWord} {V W}
    (v : Components (seifertResolution x) (Equiv.refl EmptyEndpoints) V)
    (w : Components (seifertResolution y) (Equiv.refl EmptyEndpoints) W) :
    Components (seifertResolution (x.cat y)) (Equiv.refl EmptyEndpoints) (V ⊕ W) :=
  Components.copy (Seifert.path_append x y).toColoringEquiv (unionLabels v w)

private lemma labels_transport {A B V I} {M N : Matching A B} {e : A ≃ B} (m : M.ColoringEquiv N)
    (d : Components M e V) (c : M.Coloring I) :
    (Components.copy m d).loop (m.key.equiv _ c) = d.loop c := by
  change ((d.coloringEquiv _).symm ((m.key.equiv _).symm (m.key.equiv _ c))).2 = _
  erw [Equiv.symm_apply_apply]

theorem concatenatedLabels_apply {x y : ClosedWord} {V W}
    (v : Components (seifertResolution x) (Equiv.refl EmptyEndpoints) V)
    (w : Components (seifertResolution y) (Equiv.refl EmptyEndpoints) W) :
    (concatenatedLabels v w).loop (seifertState (x.cat y)).2 =
    Sum.elim (v.loop (seifertState x).2) (w.loop (seifertState y).2) := by
  change (concatenatedLabels ..).loop (Seifert.coloring _) = _
  rw [concatenatedLabels, ←(Seifert.path_append x y).coloring_eq]
  erw [labels_transport, unionLabels_apply]
  erw [Seifert.coloring_comp x.basedComplex y.basedComplex]
  rfl

def circleLabels (x : ClosedWord) :=
  (CircleDecompositions.arbitrary x.basedComplex.complex).components (seifertVertex x)

@[simp] theorem mirrorWrithe_append (x y : ClosedWord) :
    mirrorWrithe (x.cat y) = mirrorWrithe x + mirrorWrithe y :=
  (congrArg Neg.neg (Seifert.path_append x y).degree_eq.symm).trans (by rw [Seifert.quantumDegree_comp]; exact neg_add ..)

@[simp] theorem circleCount_append (x y : ClosedWord) :
    circleCount (x.cat y) = circleCount x + circleCount y :=
  (circleCount_eq_card (concatenatedLabels (circleLabels x) (circleLabels y))).trans
    Fintype.card_sum

@[simp] theorem circleWeight_append (x y : ClosedWord) :
    circleWeight (x.cat y) = circleWeight x * circleWeight y := by
  rw [circleWeight_eq_prod (concatenatedLabels (circleLabels x) (circleLabels y)),
      concatenatedLabels_apply, Fintype.prod_sum_type]
  rfl

theorem objectFactor_append (x y : ClosedWord) :
    objectFactor (x.cat y) = objectFactor x * objectFactor y := by
  simp only [objectFactor, mirrorWrithe_append, circleCount_append, circleWeight_append,
      Nat.cast_add, zpow_add₀ sqrtTwo_ne_zero]
  ring

theorem scalar_tensor (x y z t : ClosedWord) (q p : ℤ) :
    scalar (x.cat y) (z.cat t) (q+p) =
      scalar x z q * scalar y t p := by
  simp only [scalar, objectFactor_append, zpow_add₀ sqrtTwo_ne_zero]
  ring

theorem normalize_tensor {W X Y Z : FilteredComplex} (x y z t : ClosedWord)
    (a : FilteredMap W X) (b : FilteredMap Y Z) :
    normalize (x.cat y) (z.cat t) (a.tensor b) = (normalize x z a).tensor (normalize y t b) := by
  rw [normalize, normalize, normalize, FilteredMap.tensor_scale, FilteredMap.tensor_shift,
      scalar_tensor]

end

end OAI.Geometry.Skein.SignedMovie.Gauge

/-! ## Calibration on literal closed movie readings -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open Lee.BasedTangle Lee.Diagram

variable {X Y Z : FilteredComplex}

def Realizes (s : ClosedTangles.RealizedComplex X) (t : ClosedTangles.RealizedComplex Y)
    (p : MovieMap emptyBoundary emptyBoundary) (a : FilteredMap X Y) : Prop :=
  ∃ l, ClosedTangles.Realizes s t l p ∧ a = Gauge.normalize s.word t.word (FilteredMap.evaluate l)

namespace Realizes
variable {s : ClosedTangles.RealizedComplex X} {t : ClosedTangles.RealizedComplex Y}
  {u : ClosedTangles.RealizedComplex Z}
  {p : MovieMap emptyBoundary emptyBoundary} {a : FilteredMap X Y}

/-- Literal matrix formula for particularly constructing a `SignedMovie.Realizes`. -/
def conjugateMap (s : ClosedTangles.RealizedComplex X) (t : ClosedTangles.RealizedComplex Y)
    (q : ℤ) (f : s.word.basedComplex.complex.Matrices t.word.basedComplex.complex)
    (hf : f ∈ s.word.basedComplex.complex.Hom t.word.basedComplex.complex 0 q) : FilteredMap X Y :=
  Gauge.normalize s.word t.word
    ⟨s.realization.shift + q - t.realization.shift, s.realization.inBasis t.realization.toBasisMaps
        f, s.realization.isChainMap_inBasis _ hf⟩

theorem realizes_conjugateMap (s : ClosedTangles.RealizedComplex X)
    (t : ClosedTangles.RealizedComplex Y)
    (q : ℤ) (f : s.word.basedComplex.complex.Matrices t.word.basedComplex.complex)
    (hf : f ∈ s.word.basedComplex.complex.Hom t.word.basedComplex.complex 0 q) :
    SignedMovie.Realizes s t ⟨_, _, q, f, hf⟩ (conjugateMap s t q f hf) :=
  ⟨.direct _ _ (s.realization.isChainMap_inBasis t.realization hf), .def_ _ _ _ _ rfl
      (fun _ => rfl), rfl⟩

theorem exists_filteredMap (s : ClosedTangles.RealizedComplex X)
    (t : ClosedTangles.RealizedComplex Y)
    (l : p.source = s.word) (r : p.target = t.word) :
    ∃ a, SignedMovie.Realizes s t p a := by
  obtain ⟨m, i⟩ := Realizes.exists_realization s t l r
  exact ⟨_, m, i, rfl⟩

theorem shift_eq (h : SignedMovie.Realizes s t p a) :
    a.shift = s.realization.shift + p.q - t.realization.shift := by
  obtain ⟨l, y, rfl⟩ := h
  exact y.degree

theorem id (s : ClosedTangles.RealizedComplex X) :
    SignedMovie.Realizes s s (.identity s.word) (FilteredMap.id X) :=
  ⟨_, Realizes.unit s, by rw [FilteredMap.evaluate_id, Gauge.normalize_id]⟩

theorem comp {b i} (h : SignedMovie.Realizes s t p a) (g : SignedMovie.Realizes t u i b) :
    SignedMovie.Realizes s u (p.vcomp i) (a.thenMap b) := by
  obtain ⟨m, r, rfl⟩ := h
  obtain ⟨l, y, rfl⟩ := g
  exact ⟨_, r.comp y, by rw [FilteredMap.evaluate_thenMap, Gauge.normalize_comp _ t.word]⟩

theorem homotopic {i b} (h : SignedMovie.Realizes s t p a) (g : SignedMovie.Realizes s t i b)
    (r : p.Homotopic i) : a ≈ b := by
  obtain ⟨m, x, rfl⟩ := h; obtain ⟨l, y, rfl⟩ := g
  exact Gauge.normalize_homotopic _ _ (FilteredMap.evaluate_homotopic (x.homotopic y r))

end Realizes

end

end OAI.Geometry.Skein.SignedMovie
