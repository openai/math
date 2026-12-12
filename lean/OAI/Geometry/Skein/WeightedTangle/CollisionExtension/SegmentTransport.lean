import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.RelativeHomotopy

/-!
Perturbation in general position extends transport along parameter segments across collisions. The
extension agrees with regular transport and respects comparison maps.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

variable {s : Time → WeightedTangle.Site M} {x y z x₀ y₀ x₁ y₁ : ∀ p, ClosedTerm X False (s p)}
    (gp : GeneralPositionPrinciple) (f : CrossingTransport D)

lemma genericEndpoints_regular {a : Endpoints X M} (i : a.Regular) :
    GenericEndpoints (fun _ : P => a) :=
  ⟨genericFamily (plot (.const _)) (fun _ => i.1), genericFamily (plot (.const _)) (fun _ => i.2)⟩

lemma genericRelation_locked {a : P → Endpoints X M} (j : Q ⟶ P)
    (h : GenericEndpoints a) {b : Endpoints X M} (i : b.Regular) (e : ∀ q, a (j q) = b) (l r) :
    genericRelation f a (j l) (j r) = identityRelation C (a (j l)) := by
  have w : a ∘ j = (fun _ => b) := funext e
  have g : GenericEndpoints (a ∘ j) := by rw [w]; exact genericEndpoints_regular i
  rw [genericRelation_pull _ _ h g, w, e]
  exact genericRelation_const f (genericEndpoints_regular i) ..

lemma genericRelation_face {a : P → Endpoints X M} (j : Q ⟶ P)
    (h : GenericEndpoints a) {b : Q → Endpoints X M}
    (e : ∀ q, a (j q) = b q) (g : GenericEndpoints b) (l r) :
    genericRelation f a (j l) (j r) = genericRelation f b l r := by
  cases show a ∘ j = b from funext e
  exact genericRelation_pull _ _ h g ..

lemma perturbedGenericTransport_relation (h : PerturbsRelEndpoints x x₀) (k : PerturbsRelEndpoints y y₀) :
    TransportRelation (endpointsFamily x y 0) (endpointsFamily x y 1)
      (genericTransport f x₀ y₀ 0 1) := by
  have g := (genericTransport_transportSystem f h.2 k.2).transportRelation 0 1
  unfold endpointsFamily at g
  rwa [h.1.equal zero_tip, h.1.equal one_tip, k.1.equal zero_tip, k.1.equal one_tip] at g

include gp in
lemma genericTransport_independent_of_perturbation (h : PerturbsRelEndpoints x x₀) (h' : PerturbsRelEndpoints x x₁)
    (k : PerturbsRelEndpoints y y₀) (k' : PerturbsRelEndpoints y y₁) :
    genericTransport f x₀ y₀ 0 1 = genericTransport f x₁ y₁ 0 1 := by
  apply (perturbedGenericTransport_relation f h k).ifRegular (perturbedGenericTransport_relation f h' k')
  intro i j
  obtain ⟨u, a, l, r, c⟩ := h.link gp (tips_regularLocus i.1 j.1) h'
  obtain ⟨v, b, m, n, d⟩ := k.link gp (tips_regularLocus i.2 j.2) k'
  have t := genericFamily_inverseChart a b
  have e p (g : p ∈ tips) s :
      endpointsFamily u v (rising p s) = endpointsFamily x y p :=
    congrArg₂ endpointsOf (c p g s) (d p g s)
  unfold genericTransport
  rw [← genericRelation_face f (timeSlice Time 0) t (b := endpointsFamily x₀ y₀)
      (fun p => congrArg₂ endpointsOf (l p) (m p)) (genericFamily_inverseChart h.2 k.2),
    ← genericRelation_face f (timeSlice Time 1) t (b := endpointsFamily x₁ y₁)
      (fun p => congrArg₂ endpointsOf (r p) (n p)) (genericFamily_inverseChart h'.2 k'.2)]
  exact (t.genericRelation_bounds f).toTransportSystem.lock _ _ _ _
    ((e _ zero_tip 0).trans (e _ zero_tip 1).symm)
    ((e _ one_tip 0).trans (e _ one_tip 1).symm)
    (genericRelation_locked f (rising 0) t i (e _ zero_tip) 0 1)
    (genericRelation_locked f (rising 1) t j (e _ one_tip) 0 1)

def perturbationRelation (f : CrossingTransport D) (a : Time → Endpoints X M) : ArrowRelation C M :=
  fun u v => ∃ x y, PerturbsRelEndpoints (lhs a) x ∧ PerturbsRelEndpoints (rhs a) y ∧
    genericTransport f x y 0 1 u v

abbrev perturbedTransport (x y : ∀ p, ClosedTerm X False (s p)) :=
  perturbationRelation f (endpointsFamily x y)

include gp

lemma transport_eq_generic (h : PerturbsRelEndpoints x x₀) (k : PerturbsRelEndpoints y y₀) :
    perturbedTransport f x y = genericTransport f x₀ y₀ 0 1 := by
  ext u v
  exact ⟨fun ⟨_, _, g, l, r⟩ => (genericTransport_independent_of_perturbation gp f g h l k) ▸ r,
    fun r => ⟨_, _, h, k, r⟩⟩

lemma relation_eq_generic {a : Time → Endpoints X M} (h : GenericEndpoints a) :
    perturbationRelation f a = genericRelation f a 0 1 :=
  transport_eq_generic gp f (.self h.1) (.self h.2)

lemma perturbed_isTransport {a : Time → Endpoints X M} (h : Plotted a) :
    TransportRelation (a 0) (a 1) (perturbationRelation f a) where
  start := fun ⟨_, _, g, l, r⟩ => (perturbedGenericTransport_relation f g l).start r
  finish := fun ⟨_, _, g, l, r⟩ => (perturbedGenericTransport_relation f g l).finish r
  unique := fun ⟨_, _, g, l, r⟩ ⟨_, _, g', l', r'⟩ =>
    (perturbedGenericTransport_relation f g l).unique r ((genericTransport_independent_of_perturbation gp f g' g l' l) ▸ r')
  map i j := by
    obtain ⟨_, g⟩ := perturbsRelEndpoints gp h.1 (tips_regularLocus i.1 j.1)
    obtain ⟨_, l⟩ := perturbsRelEndpoints gp h.2 (tips_regularLocus i.2 j.2)
    obtain ⟨v, z⟩ := (perturbedGenericTransport_relation f g l).map i j
    exact ⟨v, fun _ => ⟨_, _, g, l, z _⟩⟩

omit gp in
lemma plotted_const (a : Endpoints X M) : Plotted (fun _ : P => a) :=
  ⟨plot (.const _), plot (.const _)⟩

lemma perturbationRelation_const (a : Endpoints X M) :
    perturbationRelation f (fun _ => a) = identityRelation C a := by
  apply (perturbed_isTransport gp f (plotted_const a)).ifRegular
    (identityRelation_transportRelation ..)
  intro i _
  exact (relation_eq_generic gp f (genericEndpoints_regular i)).trans
    (genericRelation_const f (genericEndpoints_regular i) ..)

lemma perturbedTransport_point (h : Plot x) (i : DisjointWeights (x 0).profile)
    (j : DisjointWeights (x 1).profile) :
    relates (perturbedTransport f x x) (C.idArrow ((x 0).valid i)) (C.idArrow ((x 1).valid j)) := by
  obtain ⟨y, g⟩ := perturbsRelEndpoints gp h (tips_regularLocus i j)
  have p := genericTransport_point f g.2 0 1
  rw [g.1.equal zero_tip, g.1.equal one_tip] at p
  rw [transport_eq_generic gp f g g]
  exact p i j

lemma perturbedTransport_comp (x y z : ∀ p, ClosedTerm X False (s p)) :
    RespectsComposition (s 0) (s 1) (perturbedTransport f y z) (perturbedTransport f x y)
      (perturbedTransport f x z) := by
  rintro _ _ _ _ ⟨_, _, b, c, h⟩ ⟨_, _, a, d, k⟩
  have e := genericTransport_independent_of_perturbation gp f a a d (show PerturbsRelEndpoints y _ from b)
  exact ⟨_, _, a, c, genericTransport_comp f a.2 b.2 c.2 0 1 h (e ▸ k)⟩

lemma perturbedTransport_acts {t : Time → WeightedTangle.Site N}
    {A : ∀ p, Context X False (s p) (t p)}
    (h : Plot A) (i : DisjointWeights (A 0).profile) (j : DisjointWeights (A 1).profile)
    (x y : ∀ p, ClosedTerm X False (s p)) :
    Acts W ((A 0).valid i) ((A 1).valid j)
      (perturbedTransport f x y) (perturbedTransport f (fillFamily A x) (fillFamily A y)) := by
  obtain ⟨_, c⟩ := perturbsRelEndpoints gp h (tips_regularLocus i j)
  rintro _ _ _ ⟨_, _, a, b, k⟩ g
  have t := genericTransport_acts f a.2 b.2 c.2 0 1
  rw [c.1.equal zero_tip, c.1.equal one_tip] at t
  exact ⟨_, _, c.into (show PerturbsRelEndpoints x _ from a),
      c.into (show PerturbsRelEndpoints y _ from b), t i j k g⟩

omit gp in
lemma CompatibleReweighting.perturbedTransport_mapsRelation {f : CrossingTransport D}
    {f' : CrossingTransport D'} (J : CompatibleReweighting f f')
    (x y : ∀ p, ClosedTerm X False (s p)) :
    MapsRelation J.map.toInterpretationMap (s 0) (s 1)
      (perturbedTransport f x y) (perturbedTransport f' (J.imageOf x) (J.imageOf y)) :=
  fun ⟨_, _, a, b, k⟩ => ⟨_, _, J.imagePerturbsRelEndpoints (show PerturbsRelEndpoints x _ from a),
    J.imagePerturbsRelEndpoints (show PerturbsRelEndpoints y _ from b), J.genericTransport_mapsRelation a.2 b.2 0 1 k⟩

omit gp in
lemma perturbedTransport_para {x y : ∀ p, ClosedTerm X True (s p)} {u v}
    (h : Parallel D x y 0 1 u v) :
    relates (perturbedTransport f (fun p => (x p).allowCollisions) (fun p => (y p).allowCollisions))
      u v :=
  let ⟨a, b, _⟩ := id h
  ⟨_, _, PerturbsRelEndpoints.self (genericFamily_reg a), PerturbsRelEndpoints.self
      (genericFamily_reg b), genericRelation_para f h⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Homotopy invariance and motion on all prisms. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

variable (gp : GeneralPositionPrinciple) (f : CrossingTransport D)

include gp in
lemma tilt {s : Square → WeightedTangle.Site M} {x : ∀ q, ClosedTerm X False (s q)}
    (p : Plot x)
    (J : Set (Time ⟶ Square)) (e : J.Finite) {B : Set Square}
    (c : IsClosed B) (b : B ⊆ regularLocus x)
    (m : ∀ j ∈ J, MapsTo j tips B) :
    ∃ y : (q : Square) → ClosedTerm X False (s q), GenericFamily y ∧ B ⊆ regularLocus y ∧
      ∀ j ∈ J, PerturbsRelEndpoints (fun t => x (j t)) (fun t => y (j t)) := by
  obtain ⟨S, z, d⟩ := TopologicalSpace.exists_countable_dense Time
  obtain ⟨y, h, a, l⟩ := exists_generic_of_regular gp square_forgetWeights c p b
    (G:=⋃ j ∈ J, j '' S) (e.countable.biUnion (fun _ _ => z.image _))
  refine ⟨y, a, fun q u => show DisjointWeights (y q).profile by rw [h.equal u]; exact b u, ?_⟩
  intro j g
  exact ⟨h.pull j (m _ g), a.plot.reindex j, fun t => a.transverseDoublePoints _,
    d.mono (fun t r => l (mem_iUnion₂.mpr ⟨_, g, t, r, rfl⟩))⟩

abbrev corners : Set Square := baseProjection ⁻¹' tips ∩ timeProjection ⁻¹' tips

abbrev edges : Set (Time ⟶ Square) :=
  timeSlice Time '' tips ∪ rising '' tips

include gp in
lemma perturbationRelation_square {a : Square → Endpoints X M} (h : Plotted a)
    (g : ∀ q ∈ corners, (a q).Regular) :
    composeRelation (perturbationRelation f (a ∘ timeSlice Time 0))
      (perturbationRelation f (a ∘ rising 1)) =
      composeRelation (perturbationRelation f (a ∘ rising 0)) (perturbationRelation f
          (a ∘ timeSlice Time 1)) := by
  have c : IsClosed corners :=
    (tips_closed.preimage (continuous_iff_continuousAt.mpr (tendsto_prismMap baseProjection))).inter
      (tips_closed.preimage (continuous_iff_continuousAt.mpr (tendsto_prismMap timeProjection)))
  have fin : tips.Finite := (finite_singleton _).insert _
  have e : edges.Finite := (fin.image _).union (fin.image _)
  have edges' : ∀ j ∈ edges, MapsTo j tips corners := by
    rintro _ (⟨_,m,rfl⟩|⟨_,m,rfl⟩) t n
    · exact ⟨n, m⟩
    · exact ⟨m, n⟩
  obtain ⟨x, px, bx, kx⟩ := tilt gp h.1 edges e c (fun q m => (g q m).1) edges'
  obtain ⟨y, py, by', ky⟩ := tilt gp h.2 edges e c (fun q m => (g q m).2) edges'
  have eq j (m : j ∈ edges) : perturbationRelation f (a ∘ j) = genericTransport f x y (j 0) (j 1) :=
    (transport_eq_generic gp f (kx j m) (ky j m)).trans
      (genericRelation_pull f j (genericFamily_inverseChart px py) ⟨(kx j m).2, (ky j m).2⟩ 0 1).symm
  rw [eq (timeSlice Time 0) (.inl ⟨_, zero_tip, rfl⟩),
    eq (timeSlice Time 1) (.inl ⟨_, one_tip, rfl⟩),
    eq (rising 0) (.inr ⟨_, zero_tip, rfl⟩),
    eq (rising 1) (.inr ⟨_, one_tip, rfl⟩)]
  have s q (m : q ∈ corners) :=
    (genericTransport_transportSystem f px py).split (pointAt 0 0) q (pointAt 1 1) ⟨bx m, by' m⟩
  exact (s (pointAt 1 0) ⟨one_tip, zero_tip⟩).trans
    (s (pointAt 0 1) ⟨zero_tip, one_tip⟩).symm

variable {a : P → Endpoints X M} {p q r : P}

def arc (p q : P) : Time ⟶ P :=
  Topology.Prism.interpolationMap (Topology.Prism.const _ p) (Topology.Prism.const _ q) (𝟙 _)

lemma arc_lo (p q : P) : arc p q 0 = p := Topology.Prism.interpolation_zero p q

lemma arc_hi (p q : P) : arc p q 1 = q := Topology.Prism.interpolation_one p q

def segmentRelation (f : CrossingTransport D) (a : P → Endpoints X M) (p q : P) :=
  perturbationRelation f (a ∘ arc p q)

include gp

lemma segmentRelation_transportRelation (h : Plotted a) (p q) :
    TransportRelation (a p) (a q) (segmentRelation f a p q) := by
  have t := perturbed_isTransport gp f (h.reindex (arc p q))
  rw [comp_apply, comp_apply, arc_lo, arc_hi] at t
  exact t

lemma segmentRelation_self (a : P → Endpoints X M) (p) :
    segmentRelation f a p p = identityRelation C (a p) :=
  (congrArg (perturbationRelation f)
    (show a ∘ arc p p = (fun _ => a p) from
      funext fun _ => congrArg a (Topology.Prism.interpolation_fixed ..))).trans (perturbationRelation_const gp f _)

lemma perturbationRelation_triangle (h : Plotted a) (u v : Time ⟶ P)
    (e : u 0 = v 0) (m : (a (u 1)).Regular) :
    composeRelation (perturbationRelation f (a ∘ u)) (segmentRelation f a (u 1) (v 1)) =
      perturbationRelation f (a ∘ v) := by
  have l :=
    (perturbed_isTransport gp f (h.reindex u)).compose (segmentRelation_transportRelation gp f h _
        (v 1)) m
  rw [comp_apply, e] at l
  have r := perturbed_isTransport gp f (h.reindex v)
  apply l.ifRegular r
  intro i j
  let H := Topology.Prism.interpolationMap (baseProjection ≫ u) (baseProjection ≫ v) timeProjection
  have d : (a ∘ H) ∘ timeSlice Time 0 = a ∘ u :=
    funext fun _ => congrArg a (Topology.Prism.interpolation_zero ..)
  have b : (a ∘ H) ∘ timeSlice Time 1 = a ∘ v :=
    funext fun _ => congrArg a (Topology.Prism.interpolation_one ..)
  have k : (a ∘ H) ∘ rising 0 = (fun _ => a (v 0)) :=
    funext fun t => congrArg a
      (show Topology.Prism.interpolation (u 0) (v 0) t = v 0 by rw [e, Topology.Prism.interpolation_fixed])
  have sq := perturbationRelation_square gp f (h.reindex H) (by
    rintro q ⟨(x : baseProjection q ∈ tips), (y : timeProjection q ∈ tips)⟩
    change (a (Topology.Prism.interpolation (u (baseProjection q)) (v (baseProjection q))
          (timeProjection q))).Regular
    simp only [tips, mem_insert_iff, mem_singleton_iff] at x y
    rcases y with y|y
    · rw [y, Topology.Prism.interpolation_zero]
      exact x.elim (fun x => by rw [x, e]; exact i) (fun x => by rw [x]; exact m)
    rw [y, Topology.Prism.interpolation_one]
    exact x.elim (fun x => by rw [x]; exact i) (fun x => by rw [x]; exact j))
  rw [d, b, k, perturbationRelation_const gp] at sq
  exact sq.trans r.left

lemma segmentRelation_transportSystem (h : Plotted a) :
    TransportSystem a (segmentRelation f a) where
  transportRelation := segmentRelation_transportRelation gp f h
  self := segmentRelation_self gp f a
  split p q r m := by
    have t := perturbationRelation_triangle gp f h (arc p q) (arc p r)
      (by rw [arc_lo, arc_lo]) (by rwa [arc_hi])
    rw [arc_hi, arc_hi] at t
    exact t

lemma segment_eq_reparam (h : Plotted a) (v : Time ⟶ P) :
    segmentRelation f a (v 0) (v 1) = perturbationRelation f (a ∘ v) := by
  have l := segmentRelation_transportRelation gp f h (v 0) (v 1)
  apply l.ifRegular (perturbed_isTransport gp f (h.reindex v))
  intro i _
  have t :
      composeRelation (perturbationRelation f (fun _ => a (v 0))) (segmentRelation f a (v 0)
          (v 1)) =
      perturbationRelation f (a ∘ v) :=
    perturbationRelation_triangle gp f h (Topology.Prism.const Time (v 0)) v rfl i
  rw [perturbationRelation_const gp, l.left] at t
  exact t

lemma segmentRelation_pull (h : Plotted a) (j : Q ⟶ P) (x y) :
    segmentRelation f (a ∘ j) x y = segmentRelation f a (j x) (j y) := by
  have t : segmentRelation f (a ∘ j) x y =
      segmentRelation f a (j (arc x y 0)) (j (arc x y 1)) :=
    (segment_eq_reparam gp f h (arc x y ≫ j)).symm
  rwa [arc_lo, arc_hi] at t

variable {s : P → WeightedTangle.Site M} {t : P → WeightedTangle.Site N}
    {x : ∀ p, ClosedTerm X False (s p)}

abbrev segmentTransport (f : CrossingTransport D) (x y : ∀ p, ClosedTerm X False (s p)) :=
  segmentRelation f (endpointsFamily x y)

lemma segmentTransport_transportSystem {y} (hx : Plot x) (hy : Plot y) :
    TransportSystem (endpointsFamily x y) (segmentTransport f x y) :=
  segmentRelation_transportSystem gp f ⟨hx, hy⟩

lemma segmentTransport_point (h : Plot x) (p q) :
    ∀ i j, relates (segmentTransport f x x p q)
      (C.idArrow ((x p).valid i)) (C.idArrow ((x q).valid j)) := by
  unfold segmentTransport segmentRelation
  have hp := arc_lo p q
  have hq := arc_hi p q
  generalize arc p q = j at hp hq ⊢
  subst p q
  exact perturbedTransport_point gp f (h.reindex j)

lemma segmentTransport_comp (x y z : ∀ p, ClosedTerm X False (s p)) (p q) :
    RespectsComposition (s p) (s q) (segmentTransport f y z p q) (segmentTransport f x y p q)
      (segmentTransport f x z p q) := by
  unfold segmentTransport segmentRelation
  have hp := arc_lo p q
  have hq := arc_hi p q
  generalize arc p q = j at hp hq ⊢
  subst p q
  intro _ _ _ _ i k
  exact perturbedTransport_comp gp f (fun p => x (j p)) (fun p => y (j p)) (fun p => z (j p)) i k

lemma segmentTransport_acts {A : ∀ p, Context X False (s p) (t p)}
    (h : Plot A) (x y : ∀ p, ClosedTerm X False (s p)) (p q) :
    ∀ i k, Acts W ((A p).valid i) ((A q).valid k)
      (segmentTransport f x y p q) (segmentTransport f (fillFamily A x) (fillFamily A y) p q) := by
  unfold segmentTransport segmentRelation
  have hp := arc_lo p q
  have hq := arc_hi p q
  generalize arc p q = j at hp hq ⊢
  subst p q
  exact fun i k => perturbedTransport_acts gp f (h.reindex j) i k
    (fun p => x (j p)) (fun p => y (j p))

omit gp in
lemma CompatibleReweighting.segmentTransport_mapsRelation {f : CrossingTransport D}
    {f' : CrossingTransport D'} (J : CompatibleReweighting f f')
    (x y : ∀ p, ClosedTerm X False (s p)) (p q) :
    MapsRelation J.map.toInterpretationMap (s p) (s q)
      (segmentTransport f x y p q) (segmentTransport f' (J.imageOf x) (J.imageOf y) p q) := by
  unfold segmentTransport segmentRelation
  have hp := arc_lo p q
  have hq := arc_hi p q
  generalize arc p q = j at hp hq ⊢
  subst p q
  intro _ _ i
  exact J.perturbedTransport_mapsRelation (fun p => x (j p)) (fun p => y (j p)) i

omit gp in
lemma segmentTransport_para {x y : ∀ p, ClosedTerm X True (s p)} {u v}
    (h : Parallel D x y p q u v) :
    relates (segmentTransport f (fun p => (x p).allowCollisions) (fun p => (y p).allowCollisions) p
        q) u v := by
  unfold segmentTransport segmentRelation
  have hp := arc_lo p q
  have hq := arc_hi p q
  generalize arc p q = j at hp hq ⊢
  subst p q
  exact perturbedTransport_para f (h.pull (j := j) (l := 0) (r := 1))

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

variable {s : P → WeightedTangle.Site M} {p q : P}
variable (gp : GeneralPositionPrinciple) (f : CrossingTransport D) (x y : ClosedPath X False s p q)

def transportMap (gp : GeneralPositionPrinciple) (f : CrossingTransport D)
    (x y : ClosedPath X False s p q) :
    Morita.CohomologyMap (C.complex x.lo y.lo) (C.complex x.hi y.hi) :=
  ((segmentTransport_transportSystem gp f (plot x.plot) (plot y.plot)).transportRelation p q).send
    ⟨x.start, y.start⟩ ⟨x.finish, y.finish⟩

lemma transportMap_spec (u) :
    relates (segmentTransport f x.atP y.atP p q)
      (C.arrow x.lo y.lo u) (C.arrow x.hi y.hi (transportMap gp f x y u)) :=
  ((segmentTransport_transportSystem gp f (plot x.plot) (plot y.plot)).transportRelation p q).sent
    ⟨x.start, y.start⟩ ⟨x.finish, y.finish⟩ u

lemma transportMap_eq {u v} (h : relates (segmentTransport f x.atP y.atP p q)
      (C.arrow x.lo y.lo u) (C.arrow x.hi y.hi v)) :
    transportMap gp f x y u = v :=
  ((segmentTransport_transportSystem gp f (plot x.plot) (plot y.plot)).transportRelation p q).tracks
    ⟨x.start, y.start⟩ ⟨x.finish, y.finish⟩ h

def extendTransport (gp : GeneralPositionPrinciple) (f : CrossingTransport D) :
    Transport W False where
  move := transportMap gp f
  move_one x := transportMap_eq gp f x x
    (segmentTransport_point gp f (plot x.plot) _ _ x.start x.finish)
  move_mul x y z u v := by
    apply transportMap_eq
    rw [Interpretation.arrow_mul, Interpretation.arrow_mul]
    exact segmentTransport_comp gp f x.atP y.atP z.atP _ _
      (transportMap_spec gp f y z u) (transportMap_spec gp f x y v)
  move_act m x y u := by
    induction u using (C.complex x.lo y.lo).coh.cx.toGrading.induction with
    | A _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
    | H _ _ g =>
      apply transportMap_eq
      exact segmentTransport_acts gp f (plot m.plot) x.atP y.atP _ _ m.start m.finish
        (transportMap_spec gp f x y _) g
  move_self x y u := by
    apply transportMap_eq
    rw [(segmentTransport_transportSystem gp f (plot x.plot) (plot y.plot)).self]
    exact ⟨⟨⟨x.start, y.start⟩, u, rfl⟩, rfl⟩
  move_split x y r i j u := by
    symm
    apply transportMap_eq
    rw [← (segmentTransport_transportSystem gp f (plot x.plot) (plot y.plot)).split _ r _ ⟨i, j⟩]
    exact ⟨_, transportMap_spec gp f (x.front r i) (y.front r j) u,
      transportMap_spec gp f (x.back r i) (y.back r j) _⟩
  move_pull j _ _ x y u := by
    symm
    apply transportMap_eq
    unfold segmentTransport
    rw [← segmentRelation_pull gp f (show Plotted (endpointsFamily x.atP y.atP) from ⟨plot x.plot,
            plot y.plot⟩) j]
    exact transportMap_spec gp f (x.pull j) (y.pull j) u

lemma equal_moves {D D' : Transport W g} (h : @Transport.move _ _ _ _ D =
      @Transport.move _ _ _ _ D') :
    D = D' := by
  cases D; cases D'; cases h; rfl

lemma extendTransport_regular : (extendTransport gp f).regular = D := by
  apply equal_moves
  funext M P s p q x y
  refine DFunLike.ext _ _ (fun u => ?_)
  exact transportMap_eq gp f x.loosen y.loosen
    (segmentTransport_para f (Parallel.line (p := p) (q := q) x.plot y.plot u))

lemma preserves_extension {f : CrossingTransport D} {f' : CrossingTransport D'}
    (J : CompatibleReweighting f f') :
    PreservesTransport (regularInterpretationMap J.map.toInterpretationMap) (extendTransport gp f)
      (extendTransport gp f') :=
  fun x y u =>
    (transportMap_eq gp f' (J.action.termMap.closedPath x) (J.action.termMap.closedPath y)
      (J.segmentTransport_mapsRelation x.atP y.atP _ _ (transportMap_spec gp f x y u))).symm

def extensionPrinciple (gp : GeneralPositionPrinciple) : ExtensionPrinciple where
  extend := extendTransport gp
  regular := extendTransport_regular gp
  preserves _ _ F i R r s h := preserves_extension gp ⟨F, i, R, r, s, h⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
