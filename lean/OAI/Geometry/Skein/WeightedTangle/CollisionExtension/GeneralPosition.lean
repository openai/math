import OAI.Geometry.Skein.WeightedTangle.LabelMaps

/-!
General position for a tangle plot allows transverse double points. A relative perturbation keeps
the plot fixed outside the prescribed region.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {x : ∀ p, Term X g (t p) (s p)}

def Plot (x : ∀ p, Term X g (t p) (s p)) :=
  ∀ p, ∀ᶠ l in LocalReparam.net p, TermPlot (fun q => x (l.map q))

lemma plot (h : TermPlot x) : Plot x :=
  fun _ => .of_forall fun l => h.reindex l.map

namespace Plot

lemma reindex (h : Plot x) (j : Q ⟶ P) : Plot (fun p => x (j p)) := by
  intro q
  obtain ⟨k, a⟩ := (h (j q)).exists
  filter_upwards [k.installed j] with l e
  change TermPlot (fun p => x ((l.map ≫ j) p))
  rw [← e]
  exact a.reindex _

lemma reweight {x : ∀ p, ClosedTerm X g (s p)}
    (h : Plot x) (f : TermMap X Y g) : Plot (fun p => f.closedTerm (x p)) :=
  fun p => (h p).mono fun _ a => f.plot a

lemma fill {r : P → WeightedTangle.Site N} {a : ∀ p, Context X g (r p) (s p)}
    {x : ∀ p, ClosedTerm X g (r p)} (h : Plot a) (b : Plot x) :
    Plot (fun p => (a p).fill (x p)) :=
  fun p => ((h p).and (b p)).mono fun _ m => m.1.fill m.2

lemma uniformlyFiniteWeights (h : Plot x) : UniformlyFiniteWeights (fun p => (x p).profile) := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  choose l a using fun p => (h p).exists
  have ft (p) : UniformlyFiniteWeights (fun q => (x ((l p).map q)).profile) := by
    obtain ⟨_, A, g, m⟩ := a p
    rw [← funext fun q => (m q).profile]
    exact g.uniformlyFiniteWeights
  obtain ⟨S, _, c⟩ := (isCompact_univ (X := P)).elim_nhds_subcover
    (fun p => {q | (l p).map q = q}) (fun p _ => (l p).fix)
  apply (S.finite_toSet.biUnion (fun p _ => ft p)).subset
  intro d hd
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hd
  obtain ⟨p, hp, e⟩ := mem_iUnion₂.mp (c (mem_univ q))
  change (l p).map q = q at e
  refine mem_iUnion₂.mpr ⟨p, hp, Function.ne_iff.mpr ⟨q, ?_⟩⟩
  dsimp only
  rw [e]
  exact hq

end Plot

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

def Collision (w : Profile M) (x : M.inside.X) : Prop :=
  ∃ c d, c ≠ d ∧ w c x ≠ 0 ∧ w d x ≠ 0

structure TransverseDoublePoints (w : Profile M) : Prop where
  uniformlyFiniteWeights {x : M.inside.X} {c d e} :
    c ≠ d → w c x ≠ 0 → w d x ≠ 0 → w e x ≠ 0 → e = c ∨ e = d
  indep {x : M.inside.X} {c d} :
    c ≠ d → w c x ≠ 0 → w d x ≠ 0 →
    ∀ {v}, w c x v = 0 → w d x v = 0 → v = 0

variable {w : Profile M}

lemma disjointWeights_iff : DisjointWeights w ↔ ∀ x, ¬ Collision w x :=
  ⟨fun h _ ⟨_, _, n, a, b⟩ => n (h _ _ _ a b),
   fun h c d x a b => by_contra fun n => h x ⟨c, d, n, a, b⟩⟩

lemma transverseDoublePoints (h : DisjointWeights w) : TransverseDoublePoints w where
  uniformlyFiniteWeights n a b := (n (h _ _ _ a b)).elim
  indep n a b := (n (h _ _ _ a b)).elim

lemma TransverseDoublePoints.recolor (h : TransverseDoublePoints w) {u : Profile M} (r : ℝ ≃ ℝ)
    (rh : ∀ c, u (r c) = w c) : TransverseDoublePoints u where
  uniformlyFiniteWeights {x c d e} := by
    obtain ⟨c, rfl⟩ := r.surjective c
    obtain ⟨d, rfl⟩ := r.surjective d
    obtain ⟨e, rfl⟩ := r.surjective e
    rw [rh, rh, rh, Ne, r.injective.eq_iff, r.injective.eq_iff, r.injective.eq_iff]
    exact h.uniformlyFiniteWeights
  indep {x c d} := by
    obtain ⟨c, rfl⟩ := r.surjective c
    obtain ⟨d, rfl⟩ := r.surjective d
    rw [rh, rh, Ne, r.injective.eq_iff]
    exact h.indep

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

lemma TransverseDoublePoints.paste {x : Term X g t s} {w : ∀ i, Profile (L i)}
    (h : TransverseDoublePoints x.profile) (b : ∀ i, TransverseDoublePoints (w i)) :
      TransverseDoublePoints (x.paste w) where
  uniformlyFiniteWeights {z c d e} := by
    rcases x.orOuter z with r|⟨i,p,rfl⟩
    · rw [x.pasted_out _ _ r, x.pasted_out _ _ r, x.pasted_out _ _ r]
      exact h.uniformlyFiniteWeights
    · rw [x.pasted_supp, x.pasted_supp, x.pasted_supp]
      exact (b _).uniformlyFiniteWeights
  indep {z c d} := by
    rcases x.orOuter z with r|⟨i,p,rfl⟩
    · rw [x.pasted_out _ _ r, x.pasted_out _ _ r]
      exact h.indep
    · rw [x.pasted_supp, x.pasted_supp]
      intro n hc hd v
      obtain ⟨v, rfl⟩ := (place_here (x.placements i) p).bij.2 v
      change (pullFrame (Inner (L i)) (x.placements i).f (x.paste w c) p v = 0) →
        (pullFrame (Inner (L i)) (x.placements i).f (x.paste w d) p v = 0) → _
      rw [x.pasted_read, x.pasted_read]
      intro u t
      rw [(b _).indep n hc hd u t, map_zero]

lemma TransverseDoublePoints.fill {r : WeightedTangle.Site N} {a : Context X g r s}
    {x : ClosedTerm X g r}
    (h : TransverseDoublePoints a.profile) (b : TransverseDoublePoints x.profile) :
      TransverseDoublePoints (a.fill x).profile :=
  h.paste fun _ => b

/-- Total exterior, also excluding mark slots. -/
def outside (x : Term X g t s) (z : M.inside.X) : Prop :=
  z ∈ Exterior x.placements ∧ ∀ m ∈ x.marks, z ∉ range m.placement.f

lemma outside_represents {d : LabelFamily X} {A : Presentation d t s} {x : Term X g t s}
    (a : Represents A x) (z) : outside x z ↔ z ∈ Exterior A.placements := by
  simp only [outside, Exterior, mem_compl_iff, mem_iUnion, ← a.marks]
  simp only [not_exists, Sum.forall, a.placements]
  apply and_congr Iff.rfl
  exact forall_mem_range

lemma coloredOp_free {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, ColoredOp (t p) (s p)} {p : P} (h : MatchedPorts A p)
    {z : M.inside.X} (hit : Collision (A p).profile z) : free A p z := by
  have key (c d : ℝ) (n : c ≠ d) (g : c ≠ 0)
      (a : (A p).profile c z ≠ 0) (b : (A p).profile d z ≠ 0) : free A p z := by
    rcases h.free_or_seam _ _ g a with h|⟨f,u,e⟩
    · exact h
    subst z
    have r := u.through.self_of_nhds u.cut.self_of_nhds d
    rw [weightedAxis, ite_eq_right n] at r
    exact (b ((u.localDiffeoAt.cancel (b' := 0)).mp r)).elim
  obtain ⟨c, d, n, a, b⟩ := hit
  by_cases e : c = 0
  · subst c
    exact key d _ n.symm n.symm b a
  · exact key c d n e a b

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}

def field (x : ∀ p, Term X g (t p) (s p)) : Set (P × M.inside.X) :=
  interior {y | outside (x y.1) y.2}

lemma Plot.collision_field (h : Plot x) {p z} (hit : Collision (x p).profile z) :
    (p, z) ∈ field x := by
  obtain ⟨l, d, A, f, a⟩ := (h p).exists
  have hz : Collision (A p).profile z := by
    rw [(a p).profile]
    change Collision (x (l.map p)).profile z
    rwa [l.fix.self_of_nhds]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [coloredOp_free (f.clear p) hz,
    (continuous_fst.continuousAt (x := (p, z))).eventually l.fix] with y r e
  rw [← e]
  exact (outside_represents (a y.1) _).mpr r

def AgreesOutside (x : ∀ p, Term X g (t p) (s p)) (a : ∀ p, ColoredTangle (s p)) :=
  ∀ p z,
    (outside (x p) z → ∀ c, (a p).profile c z = (x p).profile c z) ∧
    (Collision (a p).profile z ↔ Collision (x p).profile z)

lemma agreesOutside (h : TermPlot x) :
    ∃ a, ColoredTanglePlot a ∧ AgreesOutside x a := by
  obtain ⟨d, A, b, r⟩ := h
  have := (x P.point).finite
  choose v m using fun i => (b.dom i).realizable
  let a p i := (v i p).toColoredTangle
  refine ⟨_, b.regularOp (a := a) m, fun p z => ?_⟩
  rw [outside_represents (r p), ← (r p).profile]
  refine ⟨fun h c => (A p).exterior _ c h, ?_⟩
  change Collision ((A p).fill (a p)) z ↔ Collision (A p).profile z
  rcases (A p).orOuter z with e|⟨i,y,rfl⟩
  · simp only [Collision, (A p).exterior _ _ e]
  apply iff_of_false
  · simp only [Collision, (A p).inside]
    exact disjointWeights_iff.mp (v i p).disjointWeights y
  · exact fun ⟨_, _, _, j, _⟩ => j ((A p).erased _ ((A p).occupy _ _))

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Collision sets are compact. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

lemma far {s : P → WeightedTangle.Boundary M} {a b : ∀ p, DecoratedTangle (s p)}
    (ha : DecoratedTanglePlot a) (hb : DecoratedTanglePlot b) :
    ∀ᶠ z in cocompact M.inside.X, ∀ p, frame (a p) z = frame (b p) z := by
  obtain ⟨U, fin, r, u⟩ := Topology.AffinePlot.cover_finite P.cell (ha.and hb)
  have : ∀ᶠ z in cocompact M.inside.X, ∀ t ∈ U, ∀ p : P, p.val ∈ t.v →
      frame (a p) z = frame (b p) z := by
    apply (eventually_all_finite fin).mpr
    intro t ht
    obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
    obtain ⟨ca, cb⟩ := r t ht
    filter_upwards [(ca ρ e).agree (cb ρ e)] with z hz p hp
    rw [← fixPiece t e p hp]
    exact congrArg Fiber.frame (hz _ hp)
  filter_upwards [this] with z hz p
  obtain ⟨t, h, k⟩ := mem_iUnion₂.mp ((Set.ext_iff.mp u _).mpr p.prop)
  exact hz t h p k

lemma closed_wire {s : P → WeightedTangle.Boundary M} {a : ∀ p, DecoratedTangle (s p)}
    (h : DecoratedTanglePlot a) :
    IsClosed {z : P × M.inside.X | frame (a z.1) z.2 ≠ 0} :=
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun _ hz =>
    (absent_act h (not_not.mp hz)).mono fun _ => not_not.mpr)

lemma compact_coloredTangle {s : P → WeightedTangle.Site M} {a : ∀ p, ColoredTangle (s p)}
    (b : SitePlot s) (h : ColoredTanglePlot a) :
    IsCompact {z : P × M.inside.X | Collision (a z.1).profile z.2} := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  let S (c : ℝ) := {z : P × M.inside.X | (a z.1).profile c z.2 ≠ 0}
  have cl c : IsClosed (S c) := closed_wire (h.1 c)
  obtain ⟨v, hv⟩ := b.realizable
  have cp c d (n : c ≠ d) : IsCompact (S c ∩ S d) := by
    obtain ⟨K, k, r⟩ := mem_cocompact.mp
      ((far (h.1 c) (hv.1 c)).and (far (h.1 d) (hv.1 d)))
    apply (isCompact_univ.prod k).of_isClosed_subset ((cl c).inter (cl d))
    rintro ⟨p, z⟩ ⟨u, t⟩
    refine ⟨trivial, by_contra fun g => n ((v p).disjointWeights _ _ z ?_ ?_)⟩
    · change frame _ z ≠ 0
      rw [← (r g).1 p]
      exact u
    · change frame _ z ≠ 0
      rw [← (r g).2 p]
      exact t
  let C := Function.support fun c p => (a p).profile c
  have fin : C.Finite := h.2
  have mem (c : ℝ) (z) (m : z ∈ S c) : c ∈ C :=
    fun e => m (congrFun (congrFun e z.1) z.2)
  rw [show {z : P × M.inside.X | Collision (a z.1).profile z.2} =
      ⋃ c ∈ C, ⋃ d ∈ C \ {c}, S c ∩ S d from by
    ext z
    simp only [mem_ofPred, mem_iUnion]
    exact ⟨fun ⟨c, d, n, u, t⟩ => ⟨c, mem _ _ u, d, ⟨mem _ _ t, n.symm⟩, u, t⟩,
      fun ⟨c, _, d, n, u, t⟩ => ⟨c, d, Ne.symm n.2, u, t⟩⟩]
  exact fin.isCompact_biUnion fun _ _ => fin.sdiff.isCompact_biUnion fun _ n => cp _ _ (Ne.symm n.2)

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {x : ∀ p, Term X g (t p) (s p)}

lemma compact_term (h : TermPlot x) :
    IsCompact {z : P × M.inside.X | Collision (x z.1).profile z.2} := by
  obtain ⟨a, hg, k⟩ := agreesOutside h
  exact (show {z : P × M.inside.X | Collision (a z.1).profile z.2} =
      {z : P × M.inside.X | Collision (x z.1).profile z.2} from Set.ext fun z => (k _ _).2)
      ▸ compact_coloredTangle h.cod hg

lemma Plot.compact_collision (h : Plot x) :
    IsCompact {z : P × M.inside.X | Collision (x z.1).profile z.2} := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  choose l a using fun p => (h p).exists
  obtain ⟨S, _, c⟩ := (isCompact_univ (X := P)).elim_nhds_subcover
    (fun p => {q | (l p).map q = q}) (fun p _ => (l p).fix)
  let C p := {z : P × M.inside.X | Collision (x ((l p).map z.1)).profile z.2}
  rw [show {z : P × M.inside.X | Collision (x z.1).profile z.2} =
      ⋃ p ∈ S, C p ∩ {z | (l p).map z.1 = z.1} from by
    ext z
    simp only [mem_ofPred, mem_iUnion, C, mem_inter_iff]
    constructor
    · intro h
      obtain ⟨p, m, g⟩ := mem_iUnion₂.mp (c (mem_univ z.1))
      change (l p).map z.1 = z.1 at g
      exact ⟨p, m, by rwa [g], g⟩
    · rintro ⟨p, m, h, g⟩
      rwa [g] at h]
  exact S.finite_toSet.isCompact_biUnion fun p _ =>
    (compact_term (a p)).inter_right <| isClosed_eq
      ((continuous_iff_continuousAt.mpr (tendsto_prismMap (l p).map)).comp continuous_fst)
      continuous_fst

lemma Plot.eventually_on_collisions {p : P} (h : Plot x) (R : P × M.inside.X → Prop)
    (b : ∀ z, Collision (x p).profile z → ∀ᶠ y in 𝓝 (p, z), R y) :
    ∀ᶠ q in 𝓝 p, ∀ z, Collision (x q).profile z → R (q, z) := by
  have c := ((h.compact_collision.inter_right (isOpen_interior (s := {z | R z})).isClosed_compl).image
    continuous_fst).isClosed
  have g := c.isOpen_compl
  filter_upwards [g.eventually_mem (x := p) (by
    rintro ⟨⟨q, z⟩, ⟨m, e⟩, rfl⟩
    exact e (mem_interior_iff_mem_nhds.mpr (b z m)))]
    with q n z hz
  exact interior_subset (not_not.mp fun e => n ⟨(q, z), ⟨hz, e⟩, rfl⟩)

lemma Plot.disjointWeights_near {p : P} (h : Plot x) (b : DisjointWeights (x p).profile) :
    ∀ᶠ q in 𝓝 p, DisjointWeights (x q).profile := by
  simp only [disjointWeights_iff] at *
  exact h.eventually_on_collisions (fun _ => False) fun z m => (b z m).elim

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Topology.Prism

/-- Homotopy of `Plot` terms, rel B, fixed sites (pointwise). -/
def Homotopy {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    (B : Set P) (x y : ∀ p, Term X g (t p) (s p)) :=
  ∃ z : (q : P.prod Topology.Prism.interval) → Term X g (t (left q)) (s (left q)), Plot z ∧
    (∀ p, z (pair p 0) = x p) ∧ (∀ p, z (pair p 1) = y p) ∧
    (∀ p ∈ B, ∀ t, z (pair p t) = x p)

structure GeneralPosition {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    (G : Set P)
    (x : ∀ p, Term X g (t p) (s p)) : Prop where
  plot : Plot x
  transverseDoublePoints : ∀ p, TransverseDoublePoints (x p).profile
  disjointWeights : ∀ p ∈ G, DisjointWeights (x p).profile

/-- Relative general position through dimension two, for piecewise smooth families. -/
def GeneralPositionPrinciple : Prop :=
  ∀ {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {X : Labels}
    {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Site M}
      {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X False (t p) (s p)} {B G : Set P},
    Module.finrank ℝ P.E ≤ 2 → IsClosed B → G.Countable →
    Plot x → (∀ p ∈ B, TransverseDoublePoints (x p).profile) → (∀ p ∈ B ∩ G,
        DisjointWeights (x p).profile) →
    ∃ y, GeneralPosition G y ∧ Homotopy B x y

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
