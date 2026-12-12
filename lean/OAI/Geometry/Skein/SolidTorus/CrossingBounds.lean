import OAI.Geometry.ExoticSphere.Annulus.SimpleObjects
import OAI.Geometry.Skein.WritheShift

/-!
A single crossing in a layered torus gives exchange data and bounds on degrees of morphisms.
-/

/-! Single-crossing exchange package for tube estimates. -/

namespace OAI.Geometry.Skein.SolidTorus.AnnularOperations

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function
open EnhancedSewing ExoticSphere.AnnularWords ExoticSphere.Annulus.SimpleObjects
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

abbrev Tag := HighestWeight .bare

abbrev more (i : Tag) : Tag := (i.symmetricDegree+1, i.detExponent)

abbrev raiseBy (r : ℤ) (i : Tag) : Tag := (i.symmetricDegree, i.detExponent+r)

abbrev SlopePair := ℤ × ℤ

abbrev longitude : SlopePair := (1, 0)

abbrev meridian : SlopePair := (0, 1)

abbrev plus : SlopePair := (1, 1)

abbrev minus : SlopePair := (1, -1)

abbrev double : SlopePair := (2, 1)

abbrev triple : SlopePair := (3, 1)

abbrev longitudes (n : ℕ) := List.replicate n longitude

def SkeinRelation (l p q r : SlopePair) :=
  (p.1 * q.2 - p.2 * q.1 = 1 ∧ l = p+q ∧ (r = p-q ∨ r = q-p)) ∨
  (p.1 * q.2 - p.2 * q.1 = -1 ∧ r = p+q ∧ (l = p-q ∨ l = q-p))

variable {S : Morita.BundledCategory}

def TransportsSlopes (price : ℤ → List SlopePair → Set S) (G : S ⥤ₕ S) (n : ℤ)
    (r : List SlopePair) :=
  ∀ {w l x}, x ∈ price w l → G.obj x ∈ price (w+n) (l ++ r)

def HomLowerBound (S : Morita.BundledCategory) (x y : S) :=
  Morita.VanishesBelow (S.homComplex x y) (-1) ∧ Morita.VanishesBelow (S.homComplex y x) (-1)

structure SlopeFunctors (S : Morita.BundledCategory) where
  words : Word .bare → S
  v : SimpleDecomposition words
  lines : S.PositiveGenerators v.simple
  peaks : S.ShiftSupport v.simple
  addLongitude : S ⥤ₕ S
  addDiagonal : S ⥤ₕ S
  addMeridian : S ⥤ₕ S
  addDouble : S ⥤ₕ S
  addTriple : S ⥤ₕ S
  shiftCharge : ℤ → S ⥤ₕ S
  longitude i : S.Isomorphic (addLongitude.obj (v.power i)) (v.power (more i))
  raise r i : S.Isomorphic ((shiftCharge r).obj (v.power i)) (v.power (raiseBy r i))
  slopeValues : ℤ → List SlopePair → Set S
  mem_longitudeValues i : v.power i ∈ slopeValues i.charge (longitudes i.symmetricDegree)
  ratio {w l x y} :
    x ∈ slopeValues w l → y ∈ slopeValues w l →
      ∃ d, totalDegree d = 0 ∧ Nonempty (S.ShiftedIso x y d)
  skeinRelation (w ps) {l p q r} : SkeinRelation l p q r →
    ResolutionCube.FormsTriangles (slopeValues w (ps ++ [l])) (slopeValues w (ps ++ [p, q])) (slopeValues w (ps ++ [r]))
  diagonalShift {w x y} : x ∈ slopeValues w [AnnularOperations.longitude] → y ∈ slopeValues w [plus] →
    ∃ d, totalDegree d = -1 ∧ Nonempty (S.ShiftedIso x y d)
  meridianReduction {w x} : x ∈ slopeValues w [meridian] →
    S.GeneratedInDegrees id (fun y _ => y ∈ slopeValues w []) x
  adjoinLongitude : TransportsSlopes slopeValues addLongitude 1 [AnnularOperations.longitude]
  adjoinDiagonal : TransportsSlopes slopeValues addDiagonal 1 [plus]
  adjoinMeridian : TransportsSlopes slopeValues addMeridian 0 [meridian]
  adjoinDouble : TransportsSlopes slopeValues addDouble 2 [double]
  adjoinTriple : TransportsSlopes slopeValues addTriple 3 [triple]
  changeCharge r : TransportsSlopes slopeValues (shiftCharge r) (2*r) []

  bend (i j : Tag) (alt :
      (i.charge = 0 ∧ j.charge = 1) ∨ (i.charge = 1 ∧ j.charge = 0)) :
    (∀ x ∈ slopeValues i.charge (longitudes j.symmetricDegree ++ [plus]), HomLowerBound S x (v.power i)) →
    (∀ x ∈ slopeValues j.charge (longitudes i.symmetricDegree ++ [plus]), HomLowerBound S x (v.power j))

lemma totalDegree_add (d e) : totalDegree (d+e) = totalDegree d + totalDegree e := by
  change d.1 + e.1 + (d.2 + e.2) = (d.1 + d.2) + (e.1 + e.2)
  omega

lemma totalDegree_neg (d) : totalDegree (-d) = -(totalDegree d) := by
  change -d.1 + -d.2 = -(d.1 + d.2)
  omega

lemma n_more (i : Tag) : (more i).symmetricDegree = i.symmetricDegree + 1 := rfl

lemma more_charge (i : Tag) : (more i).charge = i.charge + 1 := by
  rw [HighestWeight.charge_eq, HighestWeight.charge_eq, n_more]
  change (↑(_+1 : ℕ) + 2*i.detExponent : ℤ) = _
  omega

lemma raise_charge (r : ℤ) (i : Tag) : (raiseBy r i).charge = i.charge + 2*r := by
  rw [HighestWeight.charge_eq, HighestWeight.charge_eq]
  change (i.symmetricDegree : ℤ) + 2*(i.detExponent+r) = _
  omega

lemma longitudes_succ (n : ℕ) : longitudes (n+1) = longitudes n ++ [AnnularOperations.longitude] := by
  unfold longitudes
  rw [List.replicate_add]
  rfl

namespace SlopeFunctors

abbrev shift (T : SlopeFunctors S) : S.Shift := T.v.isComplete.shift.some

def GeneratedBy (_ : SlopeFunctors S) {I : Type} (f : I → S) (p : I → ℤ → Prop) (x : S) :=
  S.GeneratedInDegrees f (fun i d => p i (totalDegree d)) x

namespace GeneratedBy

variable {T : SlopeFunctors S} {I J : Type} {f : I → S} {g : J → S} {x y z : S}
  {p q : I → ℤ → Prop} {r : J → ℤ → Prop}

lemma cell {d} (i) (ok : p i (totalDegree d)) (c : S.ShiftedIso (f i) x d) : T.GeneratedBy f p x :=
  Morita.BundledCategory.GeneratedInDegrees.cell i d ok x c

lemma self (i) (ok : p i 0) : T.GeneratedBy f p (f i) :=
  Morita.BundledCategory.GeneratedInDegrees.self i ok

lemma ret (a : S.Retract x y) (b : T.GeneratedBy f p y) : T.GeneratedBy f p x :=
  Morita.BundledCategory.GeneratedInDegrees.retract a b

lemma like (b : T.GeneratedBy f p x) (e : S.Isomorphic x y) : T.GeneratedBy f p y :=
  Morita.BundledCategory.GeneratedInDegrees.isomorphic b e

lemma ext (t : S.FormsTriangle x y z) (a : T.GeneratedBy f p x) (c : T.GeneratedBy f p z) :
    T.GeneratedBy f p y :=
  Morita.BundledCategory.GeneratedInDegrees.ext t a c

lemma mono (b : T.GeneratedBy f p x) (h : ∀ i t, p i t → q i t) : T.GeneratedBy f q x :=
  Morita.BundledCategory.GeneratedInDegrees.monotone b fun _ _ => h _ _

lemma change {d} (b : T.GeneratedBy f p x) (c : S.ShiftedIso x y d)
    (h : ∀ i t, p i t → q i (totalDegree d + t)) : T.GeneratedBy f q y :=
  Morita.BundledCategory.GeneratedInDegrees.shift T.shift b (by intro i e; rw [AnnularOperations.totalDegree_add]; exact h _ _) c

lemma per {w l} (hx : x ∈ T.slopeValues w l) (hy : y ∈ T.slopeValues w l)
    (b : T.GeneratedBy f p x) :
    T.GeneratedBy f p y := by
  obtain ⟨d, cost, ⟨c⟩⟩ := T.ratio hx hy
  exact b.change c fun i t h => by rwa [cost,zero_add]

lemma left (t : S.FormsTriangle x y z) (a : T.GeneratedBy f p y)
    (b : T.GeneratedBy f (fun i n => p i (1+n)) z) : T.GeneratedBy f p x :=
  ext (t.unrotate (T.shift.iso step z).symm)
    (b.change (T.shift.iso ..) fun _ _ h => h) a

lemma bind (b : T.GeneratedBy f p x) (h : ∀ i t, p i t →
    T.GeneratedBy g (fun j u => r j (t+u)) (f i)) : T.GeneratedBy g r x :=
  Morita.BundledCategory.GeneratedInDegrees.of_generators T.shift b fun i d a =>
    Morita.BundledCategory.GeneratedInDegrees.monotone (h _ _ a) fun j e cost => by rwa [AnnularOperations.totalDegree_add]

lemma push (G : S ⥤ₕ S) (b : T.GeneratedBy f p x) :
    T.GeneratedBy (G.obj ∘ f) p (G.obj x) :=
  Morita.BundledCategory.GeneratedInDegrees.push G b

end GeneratedBy

variable (T : SlopeFunctors S)

abbrev GeneratedByPeaks := T.GeneratedBy T.v.simple

lemma generatedByPeaks_iff {p x} :
    T.GeneratedByPeaks p x ↔ ∀ i d, T.peaks.occurs x i d → p i (totalDegree d) :=
  T.peaks.builds ..

lemma wordObject (i : Tag) :
    T.GeneratedByPeaks (fun j t => j.symmetricDegree ≤ i.symmetricDegree ∧ j.charge = i.charge ∧ t =
        0) (T.v.power i) := by
  refine (T.v.build i).monotone ?_
  rintro _ _ ⟨n, w, rfl⟩
  exact ⟨n, w, rfl⟩

variable {T} {x y z : S}

lemma via {p q} (G : S ⥤ₕ S) (h : Tag → Tag)
    (e : ∀ i, S.Isomorphic (G.obj (T.v.power i)) (T.v.power (h i)))
    (b : T.GeneratedByPeaks p x)
    (ok : ∀ i t, p i t → ∀ j : Tag, j.symmetricDegree ≤ (h i).symmetricDegree →
      j.charge = (h i).charge → q j t) :
    T.GeneratedByPeaks q (G.obj x) := by
  refine (b.push G).bind ?_
  intro i t hit
  refine GeneratedBy.ret ((T.v.retract i).some.map G) ?_
  refine GeneratedBy.like ?_ (e i).symm
  refine (T.wordObject _).mono ?_
  rintro j _ ⟨n, w, rfl⟩
  rw [add_zero]
  exact ok _ _ hit _ n w

/-! ## Width -/

abbrev LengthBound (T : SlopeFunctors S) (w k : ℤ) :=
  T.GeneratedByPeaks (fun i _ => i.charge = w ∧ i.symmetricDegree ≤ k)

lemma lengthBound_change {w k d} (b : T.LengthBound w k x) (c : S.ShiftedIso x y d) :
    T.LengthBound w k y :=
  b.change c fun _ _ h => h

lemma lengthBound_long {w k} (b : T.LengthBound w k x) :
    T.LengthBound (w+1) (k+1) (T.addLongitude.obj x) := by
  refine via _ _ T.longitude b ?_
  rintro i _ ⟨w', n⟩ j m e
  rw [n_more] at m
  rw [more_charge] at e
  exact ⟨by omega, by omega⟩

lemma peel (T : SlopeFunctors S) (i : Tag) :
    ∃ z, S.FormsTriangle (T.v.simple i) (T.v.power i) z ∧
      T.LengthBound i.charge (i.symmetricDegree-2) z := by
  obtain ⟨z, t, b⟩ := T.v.exists_triangle_lower_length i
  refine ⟨z, t, b.monotone ?_⟩
  rintro j _ ⟨n, w, _⟩
  have := j.n_mod
  have := i.n_mod
  exact ⟨w, by omega⟩

def ShiftedTriangle (T : SlopeFunctors S) (i : Tag) (x : S) :=
  ∃ d a z, totalDegree d = -1 ∧ Nonempty (S.ShiftedIso (T.v.power i) a d) ∧
    S.FormsTriangle a x z ∧ T.LengthBound i.charge (i.symmetricDegree-2) z

namespace ShiftedTriangle
variable {i : Tag}

lemma per {w l} (hx : x ∈ T.slopeValues w l) (hy : y ∈ T.slopeValues w l)
    (s : T.ShiftedTriangle i x) :
    T.ShiftedTriangle i y := by
  obtain ⟨d, a, z, cost, ⟨c⟩, t, b⟩ := s
  obtain ⟨e, free, ⟨f⟩⟩ := T.ratio hx hy
  exact ⟨_,_,_,by rw [AnnularOperations.totalDegree_add,free,cost]; decide,⟨c.trans (T.shift.iso e a)⟩,
    t.shift (T.shift.iso ..) f (T.shift.iso ..), lengthBound_change b (T.shift.iso ..)⟩

lemma long (s : T.ShiftedTriangle i x) :
    T.ShiftedTriangle (more i) (T.addLongitude.obj x) := by
  obtain ⟨d, a, z, cost, ⟨c⟩, t, b⟩ := s
  obtain ⟨f⟩ := (T.longitude i).symm
  refine ⟨_, _,
      _, by rw [add_zero, cost], ⟨f.change.trans (c.map T.addLongitude)⟩, t.map T.addLongitude, ?_⟩
  rw [more_charge, n_more, show (↑(i.symmetricDegree+1 : ℕ) : ℤ) - 2 = i.symmetricDegree - 2 +
      1 by omega]
  exact lengthBound_long b

lemma of_triangle (s : T.ShiftedTriangle i x) (u : S.FormsTriangle x y z)
    (h : T.LengthBound i.charge (i.symmetricDegree-2) z) :
    T.ShiftedTriangle i y := by
  obtain ⟨d, a, l, cost, c, t, b⟩ := s
  obtain ⟨_, v, w⟩ := t.octahedron T.v.isComplete u
  exact ⟨_, _, _, cost, c, v, GeneratedBy.ext w b h⟩

lemma head (s : T.ShiftedTriangle i x) :
    ∃ d z, totalDegree d = -1 ∧ S.FormsTriangle (T.shift.obj d (T.v.simple i)) x z ∧
      T.LengthBound i.charge (i.symmetricDegree-2) z := by
  obtain ⟨d, a, z, cost, ⟨c⟩, t, b⟩ := s
  obtain ⟨_, p, h⟩ := T.peel i
  obtain ⟨_, u, v⟩ := (p.shift (T.shift.iso ..) c (T.shift.iso ..)).octahedron T.v.isComplete t
  exact ⟨_, _, cost, u, GeneratedBy.ext v (lengthBound_change h (T.shift.iso ..)) b⟩

lemma sizes (s : T.ShiftedTriangle i x) :
    T.GeneratedByPeaks (fun j t => j.charge = i.charge ∧
      ((j = i ∧ t = -1) ∨ (j.symmetricDegree : ℤ) ≤ i.symmetricDegree - 2)) x := by
  obtain ⟨d, z, cost, u, h⟩ := s.head
  exact GeneratedBy.ext u (GeneratedBy.cell i ⟨rfl, .inl ⟨rfl, cost⟩⟩ (T.shift.iso ..))
    (h.mono fun _ _ a => ⟨a.1, .inr a.2⟩)

lemma lengthBound (s : T.ShiftedTriangle i x) : T.LengthBound i.charge i.symmetricDegree x := by
  refine s.sizes.mono ?_
  rintro j t ⟨w,⟨rfl,_⟩ | n⟩
  · exact ⟨w, le_rfl⟩
  · exact ⟨w, by omega⟩

end ShiftedTriangle

/-! ## Crossing induction -/

lemma LZ : SkeinRelation double AnnularOperations.longitude plus meridian :=
  .inl ⟨rfl, rfl, .inr rfl⟩

lemma ZL : SkeinRelation meridian plus AnnularOperations.longitude double :=
  .inr ⟨rfl, rfl, .inl rfl⟩

lemma LM : SkeinRelation plus AnnularOperations.longitude meridian minus :=
  .inl ⟨rfl, rfl, .inl rfl⟩

lemma ML : SkeinRelation minus meridian AnnularOperations.longitude plus :=
  .inr ⟨rfl, rfl, .inr rfl⟩

/-- Longitude outside a layer. -/
lemma outside (T : SlopeFunctors S) {w l p} (hx : x ∈ T.slopeValues w (l ++ [p])) :
    T.addLongitude.obj x ∈ T.slopeValues (w+1) (l ++ [p, AnnularOperations.longitude]) := by
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using T.adjoinLongitude hx

structure SlopeBound (T : SlopeFunctors S) (n : ℕ) : Prop where
  circle (i : Tag) : i.symmetricDegree = n → ∀ x ∈ T.slopeValues i.charge (longitudes n ++ [meridian]), T.LengthBound i.charge n x
  turn (i : Tag) : i.symmetricDegree = n → ∀ x ∈ T.slopeValues (i.charge+1) (longitudes n ++ [plus]), T.ShiftedTriangle (more i) x

lemma slopeBound_zero (T : SlopeFunctors S) : T.SlopeBound 0 where
  circle i ni x hx := by
    refine (T.meridianReduction hx).of_generators T.shift ?_
    intro y _ hy
    change T.LengthBound i.charge (0 : ℕ) y
    refine GeneratedBy.per (T.mem_longitudeValues i) (by rwa [ni]) ((T.wordObject i).mono ?_)
    rintro j _ ⟨n, w, _⟩
    exact ⟨w, by omega⟩
  turn i ni x hx := by
    have h := T.mem_longitudeValues (more i)
    rw [more_charge, n_more, ni] at h
    obtain ⟨d, cost, ⟨c⟩⟩ := T.diagonalShift h hx
    obtain ⟨z, u, b⟩ := T.peel (more i)
    obtain ⟨f⟩ := (T.v.like_small (more i) (by rw [n_more, ni])).symm
    exact ⟨_,_,_,by rw [add_zero,cost],⟨f.change.trans (T.shift.iso d _)⟩,
      u.shift (T.shift.iso ..) c (T.shift.iso ..), lengthBound_change b (T.shift.iso ..)⟩

namespace SlopeBound

lemma gap (i : Tag) (D : T.SlopeBound i.symmetricDegree) (hx : x ∈ T.slopeValues (i.charge+2)
      (longitudes i.symmetricDegree ++ [meridian])) :
    T.LengthBound (more (more i)).charge ((more (more i)).symmetricDegree-2) x := by
  have h := D.circle (raiseBy 1 i) rfl x
  rw [raise_charge, mul_one] at h
  rw [more_charge, more_charge, n_more, n_more]
  convert h hx using 1 <;> omega

lemma half (i : Tag) (D : T.SlopeBound i.symmetricDegree)
    (hx : x ∈ T.slopeValues (i.charge+2) (longitudes i.symmetricDegree ++ [double])) :
    T.ShiftedTriangle (more (more i)) x := by
  obtain ⟨a, b, ha, hb, t⟩ := (T.skeinRelation _ _ ZL).right hx
  have kz := T.adjoinDiagonal (T.mem_longitudeValues i)
  have ko := T.outside kz
  rw [show i.charge + 1 + 1 = i.charge + 2 by omega] at ko
  exact ((D.turn i rfl _ kz).long.per ko hb).of_triangle (t.rotate (T.shift.iso ..))
    (lengthBound_change (D.gap i ha) (T.shift.iso ..))

lemma next_turn (i : Tag) (D : T.SlopeBound i.symmetricDegree)
    (hx : x ∈ T.slopeValues ((more i).charge+1) (longitudes (i.symmetricDegree+1) ++ [plus])) :
    T.ShiftedTriangle (more (more i)) x := by
  rw [more_charge, add_assoc, longitudes_succ, List.append_assoc] at hx
  obtain ⟨a, c, ha, hc, t⟩ := (T.skeinRelation _ _ LZ).middle hx
  exact (D.half i ha).of_triangle t (D.gap i hc)

lemma next_circle (i : Tag) (D : T.SlopeBound i.symmetricDegree)
    (hx : x ∈ T.slopeValues (more i).charge (longitudes (i.symmetricDegree+1) ++ [meridian])) :
    T.LengthBound (more i).charge (i.symmetricDegree+1 : ℕ) x := by
  have plus' (z) (h : z ∈ T.slopeValues (more i).charge (longitudes i.symmetricDegree ++ [plus])) :
      T.LengthBound (more i).charge (i.symmetricDegree+1 : ℕ) z :=
    (D.turn i rfl z (by rwa [← more_charge])).lengthBound
  rw [longitudes_succ, List.append_assoc] at hx
  obtain ⟨a, c, ha, hc, t⟩ := (T.skeinRelation _ _ LM).middle hx
  refine GeneratedBy.ext t (plus' _ ha) ?_
  obtain ⟨b, d, hb, hd, u⟩ := (T.skeinRelation _ _ ML).left hc
  refine GeneratedBy.left u ?_ (plus' _ hd)
  have km := T.adjoinMeridian (T.mem_longitudeValues i)
  rw [add_zero] at km
  have ko := T.outside km
  rw [← more_charge] at ko
  refine GeneratedBy.per ko hb ?_
  rw [more_charge, Nat.cast_add, Nat.cast_one]
  exact lengthBound_long (D.circle i rfl _ km)

end SlopeBound

lemma slopeBound (T : SlopeFunctors S) (n : ℕ) : T.SlopeBound n := by
  induction n with
  | zero => exact T.slopeBound_zero
  | succ n D =>
    constructor
    · rintro ⟨m, r⟩ (e : m = n+1) x hx
      subst m
      exact SlopeBound.next_circle (T := T) (n, r) D hx
    · rintro ⟨m, r⟩ (e : m = n+1) x hx
      subst m
      exact SlopeBound.next_turn (T := T) (n, r) D hx

theorem shiftedTriangleZ (T : SlopeFunctors S) (i : Tag)
    (hx : x ∈ T.slopeValues (i.charge+1) (longitudes i.symmetricDegree ++ [plus])) :
    T.ShiftedTriangle (more i) x :=
  (T.slopeBound _).turn i rfl x hx

theorem shiftedTriangleX (T : SlopeFunctors S) (i : Tag)
    (hx : x ∈ T.slopeValues (i.charge+2) (longitudes i.symmetricDegree ++ [double])) :
    T.ShiftedTriangle (more (more i)) x :=
  SlopeBound.half i (T.slopeBound _) hx

end SlopeFunctors

/-! ## Low-degree Hom tests -/

namespace HomLowerBound

variable {x y z w : S}

lemma symm (c : HomLowerBound S x y) : HomLowerBound S y x := ⟨c.2, c.1⟩

lemma split {n d} (p : Morita.VanishesBelow (S.homComplex x y) n)
    (q : Morita.VanishesBelow (S.homComplex y x) n)
    {a : S.cohomology x z} {b : S.cohomology z x} (ha : Morita.Homogeneous d a)
      (hb : Morita.Homogeneous (-d) b)
    (k : a ⋄ b = S.one z) (s : totalDegree d ≤ n+1) (t : -(totalDegree d) ≤ n+1) :
    HomLowerBound S z y := by
  constructor
  · intro e h f g
    have u := p (by rw [AnnularOperations.totalDegree_add]; omega) (g.mul ha)
    have := congrArg (· ⋄ b) u
    simpa [Morita.cohomComp_assoc, k, Morita.BundledCategory.one] using this
  · intro e h f g
    have u := q (by rw [AnnularOperations.totalDegree_add, totalDegree_neg]; omega) (hb.mul g)
    have := congrArg (a ⋄ ·) u
    simpa [← Morita.cohomComp_assoc, k, Morita.BundledCategory.one] using this

lemma ret (c : HomLowerBound S x y) (r : S.Retract z x) : HomLowerBound S z y :=
  split c.1 c.2 r.deg_out r.deg_inl r.id (by decide) (by decide)

lemma change (c : HomLowerBound S x y) {d} (a : S.ShiftedIso x z d) (free : totalDegree d = 0) :
    HomLowerBound S z y :=
  split c.1 c.2 a.gr a.grInv a.cancel.1 (by omega) (by omega)

lemma zero (h : S.one x = 0) : HomLowerBound S x y := by
  constructor
  · intro _ _ f _
    simpa [Morita.BundledCategory.one] using congrArg (f ⋄ ·) h
  · intro _ _ f _
    simpa [Morita.BundledCategory.one] using congrArg (· ⋄ f) h

private lemma viaExact {X Y Z : Cochain} {f : Morita.Cohomology X → Morita.Cohomology Y}
    {g : Morita.Cohomology Y → Morita.Cohomology Z} {h : Morita.Cohomology Z → Morita.Cohomology X}
    (e : Morita.GradedExactTriangle 0 0 step f g h)
    (p : Morita.VanishesBelow X (-1)) (q : Morita.VanishesBelow Z (-1)) : Morita.VanishesBelow Y
      (-1) := by
  intro d nd y gy
  obtain ⟨x, gx, rfl⟩ := e.fg.graded_zero gy (q (by rwa [add_zero]) (e.gh.degree gy))
  obtain ⟨F, rfl⟩ := e.fg.linear
  rw [p nd gx, map_zero]

lemma ext (t : S.FormsTriangle x y z) (c : HomLowerBound S x w) (b : HomLowerBound S z w) :
    HomLowerBound S y w := by
  obtain ⟨_, _, _, u⟩ := t.perfectTriangle
  exact ⟨viaExact (u.pre w).rotate.rotate b.1 c.1, viaExact (u.post w) c.2 b.2⟩

lemma depth_iff {X Y : Cochain} {n} (f : Morita.CohomologyMap X Y) (e : Bijective f) :
    Morita.VanishesBelow X n ↔ Morita.VanishesBelow Y n := by
  constructor
  · intro p d h y gy
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [p h (f.reflects_degree e.injective gy), map_zero]
  · intro p d h x gx
    apply e.injective
    rw [map_zero, p h (f.map_degree gx)]

lemma iff_map {R : Morita.BundledCategory} (F : S ⥤ₕ R) (e : F.underlying.FullyFaithful) :
    HomLowerBound S x y ↔ HomLowerBound R (F.obj x) (F.obj y) :=
  and_congr (depth_iff F.underlying.mapCohomology (e ..)) (depth_iff F.underlying.mapCohomology
      (e ..))

end HomLowerBound

end

end OAI.Geometry.Skein.SolidTorus.AnnularOperations
