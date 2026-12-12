import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.GenericTransport

/-!
Perturbations relative to the endpoints can be compared through homotopies. Reweighting preserves
the relative endpoint conditions.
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

section
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x y z : ∀ p, Term X False (t p) (s p)} {B : Set P}

lemma Homotopy.self (h : Plot x) : CollisionExtension.Homotopy B x x :=
  ⟨_, h.reindex baseProjection, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

lemma Homotopy.equal (h : CollisionExtension.Homotopy B x y) {p} (m : p ∈ B) : y p = x p :=
  let ⟨_, _, _, e, j⟩ := h
  (e p).symm.trans (j _ m 1)

lemma Homotopy.pull (h : CollisionExtension.Homotopy B x y) (j : Q ⟶ P) {A : Set Q}
    (m : MapsTo j A B) :
    CollisionExtension.Homotopy A (fun p => x (j p)) (fun p => y (j p)) :=
  let ⟨_, g, b, w, n⟩ := h
  ⟨_, g.reindex (Topology.Prism.prodMap j (𝟙 _)), fun p => b (j p), fun p => w (j p),
    fun _ u => n _ (m u)⟩

lemma Plot.unite {U V : Set P} (u : IsOpen U) (v : IsOpen V) (c : ∀ p, p ∈ U ∨ p ∈ V)
    (a : Plot x) (b : Plot y) (e : ∀ p ∈ U ∩ V, x p = y p) :
    ∃ z : ∀ p, Term X False (t p) (s p), Plot z ∧ (∀ p ∈ U, z p = x p) ∧
      (∀ p ∈ V, z p = y p) := by
  classical
  let z p := if p ∈ U then x p else y p
  have l p (m : p ∈ U) : z p = x p := ite_eq_left m
  have r p (m : p ∈ V) : z p = y p := by
    by_cases h : p ∈ U
    · exact (l _ h).trans (e p ⟨h, m⟩)
    exact ite_eq_right h
  refine ⟨z, fun p => ?_, l, r⟩
  rcases c p with m|m
  · filter_upwards [a p, LocalReparam.soon (u.eventually_mem m)] with k f g
    rwa [funext fun p => l _ (g p)]
  filter_upwards [b p, LocalReparam.soon (v.eventually_mem m)] with k f g
  rwa [funext fun p => r _ (g p)]

open OAI.Topology.AffinePlot in
lemma Homotopy.trans_symm (h : CollisionExtension.Homotopy B x y)
    (k : CollisionExtension.Homotopy B x z) :
    CollisionExtension.Homotopy B y z := by
  have e p (m : p ∈ B) := h.equal m
  obtain ⟨y', a, a₀, a₁, g⟩ := h
  obtain ⟨z', b, b₀, b₁, j⟩ := k
  have lin : IsPL (fun p : Time => p.val * (3 : ℝ)) :=
    (Topology.Prism.piecewiseLinear (𝟙 Time)).mul _
  let l : Time ⟶ Time :=
    ⟨fun p => ⟨max 0 ((1 : ℝ) - p.val * 3), le_max_left ..,
      max_le zero_le_one (by linarith [show (0:ℝ) ≤ p.val from p.prop.1])⟩,
      (isPL_const Time.cell (0 : ℝ)).max ((isPL_const Time.cell (1 : ℝ)).sub lin)⟩
  let r : Time ⟶ Time :=
    ⟨fun p => ⟨max 0 (p.val * 3 - 2), le_max_left ..,
      max_le zero_le_one (by linarith [show p.val ≤ (1:ℝ) from p.prop.2])⟩,
      (isPL_const Time.cell (0 : ℝ)).max (lin.sub (isPL_const Time.cell (2 : ℝ)))⟩
  have lo : l 0 = 1 := Subtype.ext (by change max (0 : ℝ) (1-0*3) = 1; norm_num)
  have hi : r 1 = 1 := Subtype.ext (by change max (0 : ℝ) (1*3-2) = 1; norm_num)
  have ct : Continuous (timeValue (P := P)) := PlotVal.continuous axialProjection_plot
  have c (q : CollisionExtension.cylinder P) : timeValue q < 2/3 ∨ 1/3 < timeValue q :=
    (lt_or_ge (timeValue q) (2/3)).imp id fun u => by linarith
  let Y (p : P) (u : Time) : Term X False (t p) (s p) := y' (pointAt p u)
  let Z (p : P) (u : Time) : Term X False (t p) (s p) := z' (pointAt p u)
  obtain ⟨w, d, i, u⟩ := Plot.unite (isOpen_lt ct continuous_const)
    (isOpen_lt continuous_const ct) c
    (a.reindex (Topology.Prism.prodMap (𝟙 P) l)) (b.reindex (Topology.Prism.prodMap (𝟙 P) r))
    (by
      rintro q ⟨(m : timeValue q < _), (n : _ < timeValue q)⟩
      have L : l (timeProjection q) = 0 :=
        Subtype.ext (max_eq_left (show 1 - timeValue q * 3 ≤ 0 by linarith))
      have R : r (timeProjection q) = 0 :=
        Subtype.ext (max_eq_left (show timeValue q * 3 - 2 ≤ 0 by linarith))
      exact (congrArg (Y (baseProjection q)) L).trans ((a₀ _).trans
        ((congrArg (Z (baseProjection q)) R).trans (b₀ _)).symm))
  refine ⟨w, d, fun p => (i _ (show (0 : ℝ) < 2/3 by norm_num)).trans
    ((congrArg (Y p) lo).trans (a₁ p)),
    fun p => (u _ (show 1/3 < (1 : ℝ) by norm_num)).trans
      ((congrArg (Z p) hi).trans (b₁ p)), ?_⟩
  intro p m t
  rw [e p m]
  exact (c _).elim (fun v => (i _ v).trans (g p m _)) (fun v => (u _ v).trans (j p m _))

end

lemma exists_generic_perturbation (gp : GeneralPositionPrinciple) {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X False (t p) (s p)} {B G : Set P}
    (dim : Module.finrank ℝ P.E ≤ 2)
    (cl : IsClosed B) (px : Plot x)
    (sx : ∀ p ∈ B, TransverseDoublePoints (x p).profile)
    (dense : B ⊆ closure (B ∩ regularLocus x))
    (g : G.Countable) (gx : B ∩ G ⊆ regularLocus x) :
    ∃ y, CollisionExtension.Homotopy B x y ∧ GenericFamily y ∧ G ⊆ regularLocus y := by
  obtain ⟨S, c, d⟩ := TopologicalSpace.exists_countable_dense P
  obtain ⟨y, i, j⟩ := gp dim cl (g.union (c.mono (sdiff_subset (t := B)))) px sx
    (by
      rintro p ⟨m,h|h⟩
      · exact gx ⟨m, h⟩
      · exact (h.2 m).elim)
  refine ⟨y, j, ⟨i.plot, i.transverseDoublePoints, ?_⟩, fun p m => i.disjointWeights p (.inl m)⟩
  have r : B ∩ regularLocus x ⊆ regularLocus y := fun p ⟨m, h⟩ =>
    show DisjointWeights (y p).profile by rw [j.equal m]; exact h
  have e : S ⊆ closure (regularLocus y) := by
    intro p m
    by_cases b : p ∈ B
    · exact closure_mono r (dense b)
    exact subset_closure (i.disjointWeights p (.inr ⟨m, b⟩))
  exact fun p => closure_minimal e isClosed_closure (d p)

abbrev tips : Set Time := {0, 1}

abbrev Square := CollisionExtension.cylinder Time

lemma zero_tip : 0 ∈ tips := .inl rfl

lemma one_tip : 1 ∈ tips := .inr rfl

lemma time_forgetWeights : Module.finrank ℝ Time.E ≤ 2 := by
  change Module.finrank ℝ ℝ ≤ _
  simp

lemma square_forgetWeights : Module.finrank ℝ Square.E ≤ 2 := by
  change Module.finrank ℝ (ℝ × ℝ) ≤ _
  simp

lemma tips_closed : IsClosed tips := (finite_singleton _).insert _ |>.isClosed

lemma exists_generic_of_regular (gp : GeneralPositionPrinciple) {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X False (t p) (s p)} {B G : Set P}
    (dim : Module.finrank ℝ P.E ≤ 2) (cl : IsClosed B)
    (px : Plot x) (b : B ⊆ regularLocus x) (g : G.Countable) :
    ∃ y, CollisionExtension.Homotopy B x y ∧ GenericFamily y ∧ G ⊆ regularLocus y :=
  exists_generic_perturbation gp dim cl px (fun _ m => transverseDoublePoints (b m))
    (fun _ m => subset_closure ⟨m, b m⟩) g (fun _ n => b n.1)

variable {s : Time → WeightedTangle.Site M} {t : Time → ∀ i, WeightedTangle.Site (L i)}
    {x y z : ∀ p, Term X False (t p) (s p)}

def PerturbsRelEndpoints (x y : ∀ p, Term X False (t p) (s p)) :=
  CollisionExtension.Homotopy tips x y ∧ GenericFamily y

lemma perturbsRelEndpoints (gp : GeneralPositionPrinciple) (h : Plot x)
    (b : tips ⊆ regularLocus x) :
    ∃ y, PerturbsRelEndpoints x y :=
  let ⟨y, i, g, _⟩ :=
    exists_generic_of_regular gp time_forgetWeights tips_closed h b countable_empty
  ⟨y, i, g⟩

lemma tips_regularLocus {x : ∀ p, Term X False (t p) (s p)}
    (l : DisjointWeights (x 0).profile) (r : DisjointWeights (x 1).profile) : tips ⊆
      regularLocus x := by
  intro p m
  simp only [tips, mem_insert_iff, mem_singleton_iff] at m
  rcases m with rfl|rfl
  · exact l
  · exact r

lemma PerturbsRelEndpoints.self (h : GenericFamily x) : PerturbsRelEndpoints x x :=
  ⟨.self h.plot, h⟩

lemma PerturbsRelEndpoints.link (gp : GeneralPositionPrinciple) (b : tips ⊆ regularLocus x)
    (g : PerturbsRelEndpoints x y) (h : PerturbsRelEndpoints x z) :
    ∃ w : (q : Square) → Term X False (t (baseProjection q)) (s (baseProjection q)),
      GenericFamily w ∧
      (∀ p, w (pointAt p 0) = y p) ∧
      (∀ p, w (pointAt p 1) = z p) ∧
      (∀ p ∈ tips, ∀ t, w (pointAt p t) = x p) := by
  obtain ⟨w, a, l, r, j⟩ := g.1.trans_symm h.1
  have e p m t := (j p m t).trans (g.1.equal m)
  let B : Set Square := (timeProjection ⁻¹' tips) ∪ (baseProjection ⁻¹' tips)
  have cl : IsClosed B :=
    (tips_closed.preimage (continuous_iff_continuousAt.mpr (tendsto_prismMap timeProjection))).union
      (tips_closed.preimage (continuous_iff_continuousAt.mpr (tendsto_prismMap baseProjection)))
  have hor (t : Time) (m : t ∈ tips) :
      GenericFamily (fun p => w (pointAt p t)) := by
    simp only [tips, mem_insert_iff, mem_singleton_iff] at m
    rcases m with rfl|rfl
    · rw [funext l]; exact g.2
    · rw [funext r]; exact h.2
  have ver (q : Square) (m : baseProjection q ∈ tips) : DisjointWeights (w q).profile := by
    change DisjointWeights (w (pointAt (baseProjection q) (timeProjection q))).profile
    rw [e _ m]
    exact b m
  have s q (m : q ∈ B) : TransverseDoublePoints (w q).profile :=
    m.elim (fun i => (hor _ i).transverseDoublePoints (baseProjection q)) (fun i => transverseDoublePoints (ver _ i))
  have d : B ⊆ closure (B ∩ regularLocus w) := by
    rintro q (i|i)
    · have u := (hor (timeProjection q) i).dense (baseProjection q)
      let f := timeSlice Time (timeProjection q)
      exact (closure_mono
        (show f '' regularLocus (fun p => w (pointAt p (timeProjection q))) ⊆ B ∩ regularLocus w by
          rintro _ ⟨p, m, rfl⟩; exact ⟨.inl i, m⟩))
        (mem_closure_image (tendsto_prismMap f (baseProjection q)) u)
    · exact subset_closure ⟨.inr i, ver _ i⟩
  obtain ⟨z', p, f, _⟩ :=
    exists_generic_perturbation gp square_forgetWeights cl a s d countable_empty
    (fun _ m => m.2.elim)
  exact ⟨z', f,
    fun t => (p.equal (.inl zero_tip)).trans (l t),
    fun t => (p.equal (.inl one_tip)).trans (r t),
    fun t i v => (p.equal (.inr i)).trans (e t i v)⟩

lemma PerturbsRelEndpoints.into {t : Time → WeightedTangle.Site N}
    {A A' : ∀ p, Context X False (s p) (t p)}
    {x x' : ∀ p, ClosedTerm X False (s p)}
    (g : PerturbsRelEndpoints A A') (h : PerturbsRelEndpoints x x') :
    PerturbsRelEndpoints (fillFamily A x) (fillFamily A' x') := by
  obtain ⟨_, pa, l, r, j⟩ := g.1
  obtain ⟨_, px, l', r', j'⟩ := h.1
  exact ⟨⟨_, pa.fill px,
    fun p => congrArg₂ Context.fill (l p) (l' p),
    fun p => congrArg₂ Context.fill (r p) (r' p),
    fun p m t => congrArg₂ Context.fill (j p m t) (j' p m t)⟩,
    g.2.into h.2⟩

lemma CompatibleReweighting.imagePerturbsRelEndpoints {f : CrossingTransport D}
    {f' : CrossingTransport D'} (J : CompatibleReweighting f f')
    {x y : ∀ p, ClosedTerm X False (s p)} (h : PerturbsRelEndpoints x y) :
    PerturbsRelEndpoints (J.imageOf x) (J.imageOf y) := by
  obtain ⟨_, g, l, r, j⟩ := h.1
  exact ⟨⟨_, J.imagePlot g, fun p => congrArg J.mark (l p),
    fun p => congrArg J.mark (r p), fun p m t => congrArg J.mark (j p m t)⟩,
    J.imageGenericFamily h.2⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
