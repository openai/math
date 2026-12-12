import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.CommonCuts

/-!
Comparisons across overlapping neighborhoods connect local systems of arc cuts by refinement.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision
open Subdivision
open Cylinder (PlacementPiecewiseSmooth)
open PortAction _root_.CategoryTheory

variable {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {p : P}
  {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ q, RegularOp (t q) (s q)}
  {k g : SeamChart P M}

variable (A) in abbrev ArcCuts := Subdivision.CutFamily arcModels A

variable {X : Manifold.Collars.OrientedManifold 3}

section
open OAI.Topology.Prism OAI.Topology.Prism.WeightInterpolation

private theorem weight_small (x L : ℝ) (l : 0 < L) (t : Topology.Prism.interval)
    (pos : 0 < (t.val : ℝ)) :
    ∀ᶠ y in 𝓝 x, weight L x y t = y := by
  filter_upwards [Icc_mem_nhds (sub_lt_self x (mul_pos pos l))
    (lt_add_of_pos_right x (mul_pos pos l))] with y h
  rw [weight, min_eq_left h.2, max_eq_right h.1]

private lemma blend_eventually_eq (p : P) (t : Topology.Prism.interval) (pos : 0 < (t.val : ℝ)) :
    ∀ᶠ q in 𝓝 p, interpolation p q t = q := by
  induction P with
  | seg a b h =>
    rcases h.lt_or_eq with h|rfl
    · exact (continuous_subtype_val.tendsto p).eventually
        (weight_small _ _ (sub_pos.mpr h) t pos) |>.mono (fun _ e => Subtype.ext e)
    exact .of_forall fun q => Subtype.ext ((le_antisymm (interpolation p q t).prop.2
      (interpolation p q t).prop.1).trans (le_antisymm q.prop.1 q.prop.2))
  | prod P Q i j =>
    filter_upwards [(tendsto_prismMap (fst P Q) p).eventually (i (left p)),
      (tendsto_prismMap (snd P Q) p).eventually (j (right p))] with q h k
    exact congrArg₂ pair h k
  | simplex n =>
    have near (i : ℕ) : ∀ᶠ q in 𝓝 p, cumulative p q t i = sum q i := by
      have ct : Continuous (fun q : simplex n => sum q i) :=
        continuous_finsetSum _ (fun j _ =>
          (continuous_apply j).comp continuous_subtype_val)
      exact (ct.tendsto p).eventually (weight_small _ _ (by norm_num) t pos)
    filter_upwards [eventually_all.mpr
      (fun i : Fin (n.len+1) => (near (i.val+1)).and (near i.val))] with q h
    exact Subtype.ext (funext fun i =>
      (congrArg₂ (· - ·) (h i).1 (h i).2).trans (sum_diff q i))

end

lemma pair_continuous : Continuous (fun z : P × Q => Topology.Prism.pair z.1 z.2) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) _

/-- Localize a prism while remaining the identity on a neighborhood. -/
lemma exists_local_reparam {U : Set P} (u : U ∈ 𝓝 p) :
    ∃ f : P ⟶ P, (∀ q, f q ∈ U) ∧ ∀ᶠ q in 𝓝 p, f q = q := by
  have := isCompact_iff_compactSpace.mp P.cell.compact
  let g :=
    Topology.Prism.interpolationMap (Topology.Prism.const _ p)
      (Topology.Prism.snd Topology.Prism.interval P) (Topology.Prism.fst Topology.Prism.interval P)
  have w :
      ∀ᶠ t in 𝓝 (0 : Topology.Prism.interval), ∀ q ∈ (univ : Set P),
        Topology.Prism.interpolation p q t ∈ U :=
    ArcLocus.ArcPartition.uniform isCompact_univ fun q _ => by
      have z : g (Topology.Prism.pair 0 q) = p := Topology.Prism.interpolation_zero _ _
      exact (pair_continuous.continuousAt (x := (0, q)))
        ((tendsto_prismMap g (Topology.Prism.pair 0 q)) (z.symm ▸ u))
  obtain ⟨r, h, d⟩ := Metric.mem_nhds_iff.mp w
  obtain ⟨t, n, m⟩ := exists_between (lt_min h zero_lt_one)
  let y : Topology.Prism.interval := ⟨t, n.le, (lt_min_iff.mp m).2.le⟩
  have b : y ∈ Metric.ball 0 r := by
    change dist t (0 : ℝ) < r
    rw [Real.dist_0_eq_abs, abs_of_pos n]
    exact (lt_min_iff.mp m).1
  exact ⟨Topology.Prism.onRight y _ ≫ g, fun q => d b q trivial, blend_eventually_eq p y n⟩

abbrev RefinementConnected (D E : ArcCuts A) := Relation.EqvGen Finer D E

abbrev ConnectedCuts (D E : ArcCuts A) := Relation.EqvGen CutFamilyStep D E

variable [Finite I] {D E : ArcCuts A}

lemma connectedCuts_refinementConnected (h : RefinementConnected D E) : ConnectedCuts D E := by
  induction h
  case rel h => exact .rel _ _ (.finer h.grows)
  case refl => exact .refl _
  case symm h => exact .symm _ _ h
  case trans h j => exact .trans _ _ _ h j

def Loc (p : P) (F : ∀ {Q : Topology.Prism}, (Q ⟶ P) → Prop) :=
  ∃ U ∈ 𝓝 p, ∀ {Q} (r : Q ⟶ P), (∀ q, r q ∈ U) → F r

lemma Loc.trim {F : ∀ {Q : Topology.Prism}, (Q ⟶ P) → Prop}
    (g : P ⟶ P) (e : ∀ᶠ q in 𝓝 p, g q = q)
    (h : Loc p (fun r => F (r ≫ g))) :
    Loc p F := by
  obtain ⟨U, u, k⟩ := h
  exact ⟨_, inter_mem u e, fun r m =>
    (show r ≫ g = r from Topology.Prism.ext fun q => (m q).2) ▸ k r (fun q => (m q).1)⟩

lemma agree_refinementConnected (B : DoubledChamber M X) (a : RegularOpPlot A) (h : Agree p D E) :
    Loc p (fun r => RefinementConnected (D.res r) (E.res r)) := by
  obtain ⟨U, u, G⟩ := common_localPlot B a h finite_empty
  refine ⟨U, u, ?_⟩
  intro Q r m
  obtain ⟨F, n, l, -⟩ := G r m
  exact .trans _ _ _ (.rel _ _ n) (.symm _ _ (.rel _ _ l))

lemma line_refinementConnected (B : DoubledChamber M X) (a : RegularOpPlot A) (p : P)
    (e : seamSystem D = seamSystem E) :
    Loc p (fun r => RefinementConnected (D.res r) (E.res r)) := by
  obtain ⟨U, u, H⟩ :=
    fresh_localPlot B a p (seamSystem D) ((marks_finite D p).union (marks_finite E p))
  obtain ⟨r, m, h⟩ := exists_local_reparam u
  obtain ⟨F, l, n⟩ := H r m
  have w := n p h.self_of_nhds
  have eq := h.self_of_nhds
  have d : Agree p F (D.res r) := by
    refine .of_intersection_subset (by rw [l, seamSystem_res]) ?_
    intro x hx
    change x ∈ anchors (down A (r p))
    rw [eq]
    exact w ⟨hx.1, .inl (eq ▸ (hx.2 : x ∈ marks D (r p)))⟩
  have j : Agree p F (E.res r) := by
    refine .of_intersection_subset (by rw [l, seamSystem_res, e]) ?_
    intro x hx
    change x ∈ anchors (down A (r p))
    rw [eq]
    exact w ⟨hx.1, .inr (eq ▸ (hx.2 : x ∈ marks E (r p)))⟩
  obtain ⟨_, v, g⟩ := agree_refinementConnected B (a.reindex r) d.symm
  obtain ⟨_, z, k⟩ := agree_refinementConnected B (a.reindex r) j
  exact Loc.trim r h ⟨_, inter_mem v z, fun s f =>
    .trans _ _ _ (g s (fun q => (f q).1)) (k s (fun q => (f q).2))⟩

variable (A) in
abbrev CompatibleSeams := SeamSystem (down A)

open OAI.Topology.Prism

variable {U V W : CompatibleSeams A}

/-- Locally joined. -/
def LocallyConnected (p : P) (U V : CompatibleSeams A) :=
  ∀ {Q : Topology.Prism} (r : Q ⟶ P) (q), r q = p →
    ∀ D E : ArcCuts (fun x => A (r x)), seamSystem D = U.res r → seamSystem E = V.res r →
      Loc q (fun g => ConnectedCuts (D.res g) (E.res g))

lemma LocallyConnected.trans (B : DoubledChamber M X) (a : RegularOpPlot A)
    (h : LocallyConnected p U V) (j : LocallyConnected p V W) : LocallyConnected p U W := by
  intro Q r q eq D E d e
  obtain ⟨_, u, G⟩ := fresh_localPlot B (a.reindex r) q (V.res r) finite_empty
  obtain ⟨s, m, n⟩ := exists_local_reparam u
  obtain ⟨F, f, -⟩ := G s m
  have atp : r (s q) = p := by rw [n.self_of_nhds,eq]
  rw [SeamSystem.res_res] at f
  obtain ⟨_, v, Y⟩ := h (s ≫ r) q atp (D.res s) F (by rw [seamSystem_res, d, SeamSystem.res_res]) f
  obtain ⟨_, w, Z⟩ := j (s ≫ r) q atp F (E.res s) f (by rw [seamSystem_res, e, SeamSystem.res_res])
  exact Loc.trim s n ⟨_, inter_mem v w, fun g l =>
    .trans _ _ _ (Y g (fun x => (l x).1)) (Z g (fun x => (l x).2))⟩

lemma LocallyConnected.symm (h : LocallyConnected p U V) : LocallyConnected p V U := by
  intro _ r q eq D E d e
  obtain ⟨_, u, G⟩ := h r q eq E D e d
  exact ⟨_, u, fun g m => .symm _ _ (G g m)⟩

/- A thread on P × wind, over the stationary extension of A. -/
variable (A) in
abbrev SeamHomotopy := CompatibleSeams (fun z : P.prod Topology.Prism.interval => A (left z))

lemma seamHomotopy_near (B : DoubledChamber M X) (a : RegularOpPlot A) (p : P) (F : SeamHomotopy A)
    (x : Topology.Prism.interval) :
    ∀ᶠ y in 𝓝 x, LocallyConnected p (F.res (onLeft P x)) (F.res (onLeft P y)) := by
  obtain ⟨_, u, G⟩ := fresh_localPlot B (a.reindex (fst _ _)) (pair p x) F finite_empty
  obtain ⟨_, v, _, w, h⟩ := mem_nhds_prod_iff.mp (pair_continuous.continuousAt (x := (p, x)) u)
  obtain ⟨t, n, k⟩ := exists_local_reparam w
  filter_upwards [k] with y ty
  rintro Q r q rfl D E d e
  obtain ⟨s, m, o⟩ := exists_local_reparam ((tendsto_prismMap r q) v)
  obtain ⟨H, f, -⟩ := G (prodMap (s ≫ r) t)
    (fun z => h (a := (r (s (left z)), t (right z))) ⟨m _, n _⟩)
  let fv (z : Topology.Prism.interval) : CompatibleSeams (fun q => A (r (s q))) :=
    F.res ((s ≫ r) ≫ onLeft P z)
  have d' : seamSystem (D.res s) = seamSystem (H.res (onLeft Q x)) := by
    rw [seamSystem_res, seamSystem_res, d, f, SeamSystem.res_res, SeamSystem.res_res,
        SeamSystem.res_res]
    exact congrArg fv k.self_of_nhds.symm

  have e' : seamSystem (H.res (onLeft Q y)) = seamSystem (E.res s) := by
    rw [seamSystem_res, seamSystem_res, e, f, SeamSystem.res_res, SeamSystem.res_res,
        SeamSystem.res_res]
    exact congrArg fv ty
  obtain ⟨_, z, Y⟩ := line_refinementConnected B (a.reindex (s ≫ r)) q d'
  obtain ⟨_, l, Z⟩ := line_refinementConnected B (a.reindex (s ≫ r)) q e'
  refine Loc.trim s o ⟨_, inter_mem z l, ?_⟩
  intro R g b
  exact .trans _ _ _ (connectedCuts_refinementConnected (Y g (fun _ => (b _).1)))
    (.trans _ _ _
      (.rel _ _ (.move (A := fun x => A (r (s (g x)))) (H.res (prodMap g (𝟙 Topology.Prism.interval))) x y))
      (connectedCuts_refinementConnected (Z g (fun _ => (b _).2))))

/-- Local propagation on a prism. -/
lemma propagate {R : P → P → Prop} (n : ∀ x : P, ∀ᶠ y in 𝓝 x, R x y)
    (sym : ∀ x y, R x y → R y x)
    (trans : ∀ x y z, R x y → R y z → R x z) (x y : P) : R x y := by
  have := isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected
  have c : IsClopen {z | R x z} := by
    constructor
    · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z h =>
        (n z).mono fun t e f => h (trans _ _ _ f (sym _ _ e)))
    · exact isOpen_iff_mem_nhds.mpr fun z h => (n z).mono fun _ e => trans _ _ _ h e
  exact (eq_univ_iff_forall.mp (c.eq_univ ⟨x, (n x).self_of_nhds⟩)) y

lemma band_seamHomotopy (B : DoubledChamber M X) (a : RegularOpPlot A) (p : P) (F : SeamHomotopy A)
    (x y : Topology.Prism.interval) :
    LocallyConnected p (F.res (onLeft P x)) (F.res (onLeft P y)) :=
  propagate (seamHomotopy_near B a p F) (fun _ _ => LocallyConnected.symm)
    (fun _ _ _ => LocallyConnected.trans B a) x y

lemma unitParameter : UnitParameter (fun x : Topology.Prism.interval => (x.val : ℝ)) :=
  ⟨fun p => (plotVal_coord (P := Topology.Prism.interval) p).then_smoothGerm (smoothAt_id (A := R)),
      fun x => x.prop⟩

def bridge (a : RegularOpPlot A) (U V : CompatibleSeams A) : SeamHomotopy A :=
  (U.res (fst P Topology.Prism.interval)).interpolate (V.res (fst P Topology.Prism.interval))
    (a.reindex _) (unitParameter.res (snd _ _))

lemma bridge_lo (a : RegularOpPlot A) (U V : CompatibleSeams A) :
    (bridge a U V).res (onLeft P (0 : Topology.Prism.interval)) = U := by
  rw [bridge, SeamSystem.interpolate_res, SeamSystem.interpolate_zero _ _ _ _ rfl,
      SeamSystem.res_res]
  exact U.res_id

lemma bridge_hi (a : RegularOpPlot A) (U V : CompatibleSeams A) :
    (bridge a U V).res (onLeft P (1 : Topology.Prism.interval)) = V := by
  rw [bridge, SeamSystem.interpolate_res, SeamSystem.interpolate_one _ _ _ _ rfl,
      SeamSystem.res_res]
  exact V.res_id

lemma bridge_res (a : RegularOpPlot A) (U V : CompatibleSeams A) (r : Q ⟶ P) :
    (bridge a U V).res (prodMap r (𝟙 Topology.Prism.interval)) =
      bridge (a.reindex r) (U.res r) (V.res r) := by
  rw [bridge, SeamSystem.interpolate_res, bridge, SeamSystem.res_res, SeamSystem.res_res,
    SeamSystem.res_res, SeamSystem.res_res]
  rfl

lemma band (B : DoubledChamber M X) (a : RegularOpPlot A) (p : P) (U V : CompatibleSeams A) :
    LocallyConnected p U V := by
  intro Q
  have h := band_seamHomotopy B a p (bridge a U V) 0 1 (Q := Q)
  rw [bridge_lo, bridge_hi] at h
  exact h

theorem local_ok (B : DoubledChamber M X) (a : RegularOpPlot A) : LocallyCuttable arcModels A where
  exists_cutFamily p :=
    let ⟨U, u, F⟩ := local_localPlot B a p
    ⟨U, u, fun g h => F g (fun q => h (mem_range_self q))⟩
  compare d e p :=
    let ⟨U, u, F⟩ := band B a p (seamSystem d) (seamSystem e) (𝟙 _) p rfl d e
      (seamSystem d).res_id.symm (seamSystem e).res_id.symm
    ⟨U, u, fun g h => F g (fun q => h (mem_range_self q))⟩

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
