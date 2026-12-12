import OAI.Geometry.ExoticSphere.SlotActions.LayerEvaluation
import OAI.Geometry.ExoticSphere.SlotActions.OuterActions
import OAI.Geometry.ExoticSphere.VertexCharge.ChargeBalance
import OAI.Geometry.ExoticSphere.VertexCharge.ProductFraming

/-!
Compatibility with localization transfers the actions of the individual boundary collars to vertex
blocks.
-/

/-! ## Raw slot/`NormalForm` geometry to `VertexBounds` -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.Offset.VertexAction

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
  Skein.TorusSlopes
open Skein.PhasedTangle hiding Fiber LocalPhases
open Manifold.Gluing
open OAI.Algebra.BigradedComplex Incidence
open Collar SlotActions Annulus.MixedDiagrams
open scoped VertexCharge.CohomologyCharts

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable (T : VertexCharge.SeamModel P i)
variable {F : Skein.TangleOperad}

abbrev vertexSite (P : SeamDecomposition r) (i : Seam) :=
  Skein.TangleOperad.Color.empty .bare (VertexCharge.piece P i)

abbrev slot := Skein.TangleOperad.Color.empty .bare SlideInvariance.torusPiece

structure LegInsertions (P : SeamDecomposition r) (i : Seam) where
  placement (j : IncidentSlots i) : BinaryOp (nil .bare (VertexCharge.piece P i)) (nil .bare SlideInvariance.torusPiece)
    (nil .bare (VertexCharge.piece P i))
  preserves_vacuum (j) : (placement j).Supported
  short (j) : VertexCharge.SeamModel.SupportedInCollar j (placement j).leftEmbedding
  pipe (j) : VertexCharge.SeamModel.CollarFactorization j (placement j).rightEmbedding VertexCharge.SeamModel.shallow

namespace LegInsertions

open VertexCharge.SeamModel
variable (L : LegInsertions P i)

def insertAll (F : Skein.TangleOperad) (x : F.category (vertexSite P i))
    (z : IncidentSlots i → F.category slot) :=
  (Collar.incidentSlots i).foldl (fun y j => F.insertTwo (L.placement j) y (z j)) x

include T in
lemma weight_l (j w) : pushCharge (L.placement j).leftEmbedding w = w :=
  T.supportedInCollar_push (L.short j) w

lemma weight_r (j b) :
    pushCharge (L.placement j).rightEmbedding (SlideInvariance.chargeOfTorusLabel b) = T.chargeMap j b := by
  have e : (L.placement j).rightEmbedding.f = leg P j shallow := funext fun _ => (L.pipe j).2 ..
  exact DFunLike.congr_fun (Topology.HermitianLine.Hc.push_congr e) _

private def select (s : IncidentSlots i → OrderedSlopes) (xs : List (IncidentSlots i))
    (j : IncidentSlots i) : OrderedSlopes :=
  if j ∈ xs then s j else OrderedSlopes.nil

variable {flag : Bool} {u : flag = true → VertexCharge.cable i = true}

abbrev unionDiagram (j : IncidentSlots i) (a b) :=
  (Ribbon.place a (L.placement j).leftEmbedding).union (Ribbon.place b
      (L.placement j).rightEmbedding)
    ((L.placement j).disjoint_placedLinks ..)

private lemma lay_move (s : IncidentSlots i → OrderedSlopes) (xs) (j) (n : j ∉ xs) :
    Ribbon.Isotopic (L.unionDiagram j (T.assembledRibbons flag u (LegInsertions.select s xs))
        (s j).link)
      (T.assembledRibbons flag u (LegInsertions.select s (xs ++ [j]))) := by
  have nil : (LegInsertions.select s xs j).slopes = [] := by rw [LegInsertions.select,ite_eq_right n]; rfl
  have same (j') (h : j' ≠ j) :
      (LegInsertions.select s (xs ++ [j]) j').slopes = (LegInsertions.select s xs j').slopes := by simp [LegInsertions.select,h]
  obtain ⟨d, m⟩ := T.assembledRibbons_collarFactorization (u := u) j nil (L.pipe j) same
  have fix := T.fixed j (T.assembledRibbons_clear (u := u) j nil) _
    (show (3 : ℝ)/4 < 1 by norm_num) (L.short j)
  refine (congrArg (fun x => Ribbon.Isotopic x _) (show L.unionDiagram .. = _ from ?_)).mpr m
  unfold unionDiagram
  congr 1
  rw [show LegInsertions.select s (xs ++ [j]) j = s j by simp [LegInsertions.select]]

private lemma insertAll_induction
    (R : ChargeGroup P i → Ribbon (VertexCharge.piece P i).inside.toOpenManifold →
        F.category (vertexSite P i) → Prop)
    (b : IncidentLabels i) (s : IncidentSlots i → OrderedSlopes) (x : F.category (vertexSite P i))
      (z : IncidentSlots i → F.category slot)
    (start : R (T.centralCharge flag) (T.tail flag u) x)
    (step : ∀ j w a y, R w a y → ∀ a', Ribbon.Isotopic (L.unionDiagram j a (s j).link) a' →
      R (w + T.chargeMap j (b j)) a' (F.insertTwo (L.placement j) y (z j))) :
    R (T.centralCharge flag + T.totalCharge b) (T.assembledRibbons flag u s)
      (L.insertAll F x z) := by
  have aux (xs : List (IncidentSlots i)) (h : xs.Nodup) :
      R (T.centralCharge flag + ∑ j ∈ xs.toFinset, T.chargeMap j (b j))
        (T.assembledRibbons flag u (LegInsertions.select s xs))
        (xs.foldl (fun y j => F.insertTwo (L.placement j) y (z j)) x) := by
    induction xs using List.reverseRecOn with
    | nil =>
      rw [assembledRibbons_empty (fun j => by rw [LegInsertions.select, ite_eq_right (by simp)]; rfl)]
      simpa using start
    | append_singleton xs j ih =>
      obtain ⟨n,d⟩ : j ∉ xs ∧ xs.Nodup := by simpa using List.nodup_reverse.mpr h
      have eq : (xs ++ [j]).toFinset = insert j xs.toFinset := by ext; simp
      rw [eq, Finset.sum_insert (by simpa using n), add_comm (T.chargeMap j (b j)), ← add_assoc,
          List.foldl_append]
      exact step _ _ _ _ (ih d) _ (lay_move T L s xs j n)
  have m := aux (Collar.incidentSlots i) Finset.univ.nodup_toList
  have e : LegInsertions.select s (Collar.incidentSlots i) = s := by funext; simp [LegInsertions.select, Collar.incidentSlots]
  rwa [e, Collar.incidentSlots, Finset.toList_toFinset] at m

variable (g : MixedEvaluation F)
variable {s : IncidentSlots i → OrderedSlopes} {b : IncidentLabels i}
  {x : F.category (vertexSite P i)} {z : IncidentSlots i → F.category slot}

lemma val_run (hx : x ∈ g.val (vertexSite P i) (T.centralCharge flag) (T.tail flag u))
    (hz : ∀ j, (SlideInvariance.chargeLabels g .bare).HasLabel (b j) (s j).slopes (z j)) :
    L.insertAll F x z ∈ g.val (vertexSite P i) (T.centralCharge flag + T.totalCharge b)
      (T.assembledRibbons flag u s) := by
  refine insertAll_induction T L (fun w a y => y ∈ g.val (vertexSite P i) w a) b s x z hx ?_
  intro j w a y hy a' m
  rw [← g.val_move _ _ m]
  have p := g.val_two _ (L.preserves_vacuum j) hy ((SlideInvariance.hasLabel_iff _ _).mp (hz j))
  rwa [weight_l T, weight_r T] at p

lemma val_run_zero (hx : x ∈ g.val (vertexSite P i) (T.centralCharge flag) (T.tail flag u))
    (hz : ∀ j, (SlideInvariance.chargeLabels g .bare).HasLabel (b j) (s j).slopes (z j))
    (hb : T.Balanced flag b) :
    L.insertAll F x z ∈ g.val (vertexSite P i) 0 (T.assembledRibbons flag u s) := by
  rw [← hb]
  exact val_run T L g hx hz

abbrev no : false = true → VertexCharge.cable i = true := by simp

abbrev vac (F : Skein.TangleOperad) (P : SeamDecomposition r) (i : Seam) :
    F.category (vertexSite P i) :=
  F.objectOfBasedTangle emptyTangle

lemma vacuum_mem_eval :
    vac F P i ∈ g.normalizedValues (vertexSite P i) (T.centralCharge false)
      (T.tail false no) 0 := by
  have t :=
    g.normalizedValues_actual (vertexSite P i) (decoratedTangle emptyTangle) rfl
      Ribbon.compatibleFrame_empty
  change vac F P i ∈ g.normalizedValues _ (cohomologyClass (Inner (VertexCharge.piece P i)) 0) _
      (-g.writhe _ (ColoredLink.empty _)) at t
  rwa [cohomologyClass_zero, g.writhe_empty, neg_zero] at t

lemma insertion_mem_eval
    (hz : ∀ j, (SlideInvariance.chargeLabels g .bare).NeutralLabel (s j).slopes (z j)) :
    L.insertAll F (vac F P i) z ∈ g.normalizedValues (vertexSite P i) 0
      (T.assembledRibbons false no s) 0 := by
  refine insertAll_induction T L (fun _ a y => y ∈ g.normalizedValues (vertexSite P i) 0 a 0) 0 s _
    z
    (vacuum_mem_eval T g) ?_
  intro j w a y hy a' m
  rw [← g.move _ _ m]
  exact g.normalizedValues_two _ (L.preserves_vacuum j) hy
    ((SlideInvariance.neutralLabel_iff _ _).mp (hz j))

include g in
lemma even_weights (Y : Manifold.Collars.OrientedManifold 3) (a : Ribbon Y.toOpenManifold) (k l)
    (h : a.AdmitsFraming k) (h' : a.AdmitsFraming l) :
    ∃ v, k = l + (v+v) := by
  obtain ⟨w, t, f⟩ := g.orient Y a
  obtain ⟨v, p⟩ := g.parity Y h t f.1
  obtain ⟨v', p'⟩ := g.parity Y h' t f.1
  exact ⟨v-v', by rw [p, p']; abel⟩

private lemma any_slot (t : OrderedSlopes) {b : ℤ × ℤ}
    (a : t.link.AdmitsFraming (SlideInvariance.chargeOfTorusLabel b)) :
    ∃ z, (SlideInvariance.chargeLabels g .bare).HasLabel b t.slopes z := by
  simp only [SlideInvariance.hasLabel_iff]
  exact g.val_ne.mpr ⟨g.live_bare (i := slot.background) rfl _, a⟩

include L in
lemma balance
    (hx : x ∈ g.val (vertexSite P i) (T.centralCharge flag) (T.tail flag u))
    (h : (T.assembledRibbons flag u s).AdmitsFraming 0) :
    ∃ (b : IncidentLabels i) (z : IncidentSlots i → F.category slot),
      T.Balanced flag b ∧ ∀ j, (SlideInvariance.chargeLabels g .bare).HasLabel (b j) (s j).slopes
        (z j) := by
  let b : IncidentLabels i := fun j => (s j).slopes.sum
  have a (j) : (s j).link.AdmitsFraming (SlideInvariance.chargeOfTorusLabel (b j)) := (s j).accept
  choose z hz using fun j => any_slot g _ (a j)
  have p := even_weights g _ _ _ _ (g.val_accept (val_run T L g hx hz)) h
  simp only [zero_add] at p
  obtain ⟨c, hc⟩ := T.balanced_adjust _ _ p
  have a' (j) : (s j).link.AdmitsFraming (SlideInvariance.chargeOfTorusLabel (b j + (c j + c j))) := by
    rw [map_add, map_add]
    exact (a j).even _
  choose z' hz' using fun j => any_slot g _ (a' j)
  exact ⟨_, z', hc, hz'⟩

lemma balance_of_elementary {y ink}
    (widget : T.NormalForm flag ink)
    (hy : y ∈ g.val (vertexSite P i) 0 ink)
    (hx : x ∈ g.val (vertexSite P i) (T.centralCharge flag) (T.tail flag u)) :
    ∃ (b : IncidentLabels i) (z : IncidentSlots i → F.category slot), T.Balanced flag b ∧
      (∀ j, ∃ ps, (SlideInvariance.chargeLabels g .bare).HasLabel (b j) ps (z j)) ∧
      ∃ d : ℤ, Nonempty
        ((F.category (vertexSite P i)).ShiftedIso y (L.insertAll F x z)
            (AnnularWords.writheShift d)) := by
  obtain ⟨_, s, m⟩ := assembledRibbons_of widget
  rw [g.val_move _ _ m] at hy
  obtain ⟨b, z, hb, hz⟩ := balance T L g hx (g.val_accept hy)
  exact ⟨_, _, hb, fun j => ⟨_, hz j⟩,
    g.val_bare T.toVertexModel.twiceFree hy (val_run_zero T L g hx hz hb)⟩

end LegInsertions
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory VertexCharge.SeamModel

def marks : BalanceRules i where
  Balanced flag b := (flag = true → VertexCharge.cable i = true) ∧ T.Balanced flag b
  common h := T.balanced_common h.1 h.2
  zero := ⟨LegInsertions.no, T.balanced_zero⟩
  four := by
    obtain ⟨b, hb, h⟩ := T.balanced_double
    rw [two_smul] at hb
    exact ⟨b, ⟨LegInsertions.no, hb⟩, h⟩

/-- Raw→localized leg compatibility. -/
structure ActionComparison (P : SeamDecomposition r) (i : Seam) (F : Skein.TangleOperad)
    (p : SlotSystem) extends LegInsertions P i where
  vertexMap : F.category (vertexSite P i) ⥤ₕ p.vertices i
  slotMap : F.category slot ⥤ₕ p.slots
  vac : (p.vertices i).Isomorphic (vertexMap.obj (LegInsertions.vac F P i)) (p.vertexVacuum i)
  leg (j) (x : F.category (vertexSite P i)) (z : F.category slot) :
    (p.vertices i).Isomorphic (vertexMap.obj (F.insertTwo (placement j) x z)) ((p.leg j).obj₂ (vertexMap.obj x) (slotMap.obj z))

def BoundedAbove (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (x y : S) : Prop :=
  ∃ m : ℤ, ∀ r : Degree, S.SupportsHom x y r → r.1 ≤ m

lemma BoundedAbove.like {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {x y x' y'}
    (h : BoundedAbove S x y)
    (a : S.Isomorphic x x') (b : S.Isomorphic y y') : BoundedAbove S x' y' := by
  refine ⟨h.choose, fun r s => h.choose_spec r ?_⟩
  simpa using a.symm.retractOfCopies.supportsHom b.symm.retractOfCopies s

namespace ActionComparison
variable {p : SlotSystem} (B : ActionComparison P i F p)
variable {T}
variable (g : MixedEvaluation F)

abbrev slotPictures : ChargeLabels p.slots :=
  (SlideInvariance.chargeLabels g .bare).sent B.slotMap (F.shift slot)

lemma carry {x x' z z'} (a : (p.vertices i).Isomorphic (B.vertexMap.obj x) x')
    (b : ∀ j, p.slots.Isomorphic (B.slotMap.obj (z j)) (z' j)) :
    (p.vertices i).Isomorphic (B.vertexMap.obj (B.insertAll F x z)) (p.actAtAllPorts x' z') := by
  unfold LegInsertions.insertAll SlotOperations.actAtAllPorts
  induction Collar.incidentSlots i generalizing x x' with
  | nil => exact a
  | cons j l ih => exact ih ((B.leg j x (z j)).trans ((p.leg j).isomorphic a (b j)))

private lemma unpack {b ps x} (h : (B.slotPictures g).HasLabel b ps x) :
    ∃ y, (SlideInvariance.chargeLabels g .bare).HasLabel b ps y ∧ p.slots.Isomorphic
      (B.slotMap.obj y) x := by
  obtain ⟨_, _, t, e⟩ := h
  exact ⟨_, ⟨_, t⟩, e⟩

private lemma exists_parallel_stack {d x} (h : (B.slotPictures g).Parallel d x) :
    ∃ (s : OrderedSlopes) (y : F.category slot), (∀ u ∈ s.slopes, EqualUpToSign u d) ∧
      (SlideInvariance.chargeLabels g .bare).NeutralLabel s.slopes y ∧ p.slots.Isomorphic
        (B.slotMap.obj y) x := by
  obtain ⟨_, a, _, _, t, e⟩ := h
  obtain ⟨s, rfl⟩ := ((SlideInvariance.chargeLabels g .bare).valid t).orderedSlopes
  exact ⟨s, _, a, t, e⟩

private lemma vert {s : OrderedSlopes} (h : ∀ u ∈ s.slopes, EqualUpToSign u firstSlope) :
    VertexCharge.vertical s :=
  fun _ m => h _ (List.mem_map.mpr ⟨_, m, rfl⟩)

private lemma exists_vertical_stack {d x} (h : (B.slotPictures g).AxialLabel d x) :
    ∃ (s : OrderedSlopes) (y : F.category slot), VertexCharge.vertical s ∧
      (SlideInvariance.chargeLabels g .bare).HasLabel d s.slopes y ∧ p.slots.Isomorphic
        (B.slotMap.obj y) x := by
  obtain ⟨_, a, t⟩ := h
  obtain ⟨y, u, e⟩ := B.unpack g t
  obtain ⟨s, rfl⟩ := u.valid.orderedSlopes
  exact ⟨s, _, vert a, u, e⟩

variable (T)

def RegularGeneration : Prop :=
  ∀ (R : VertexCharge.VertexModel.PointConfiguration) {k x},
    x ∈ g.normalizedValues (vertexSite P i) 0 (R.ribbon.place T.base) k →
      (p.vertices i).DiagonalRetract (B.vertexMap.obj x) (p.vertexVacuum i) ∧
      (k = 0 → (p.vertices i).RetractOfCopies (B.vertexMap.obj x) (p.vertexVacuum i) 0)

/-- Pants page cut finite bound input. -/
abbrev TransverseStack (x : F.category (vertexSite P i)) :=
  ∃ s, (∀ j, ∀ u ∈ (s j).slopes, EqualUpToSign u (T.transverseSlope j)) ∧
    x ∈ g.val (vertexSite P i) 0 (T.assembledRibbons false LegInsertions.no s)

def TransverseBound : Prop :=
  VertexCharge.cable i = false → ∀ x y, TransverseStack T g x → TransverseStack T g y →
    BoundedAbove _ (B.vertexMap.obj x) (B.vertexMap.obj y)

private lemma exists_transverse_stack {z}
    (h : ∀ j, (B.slotPictures g).Parallel (T.transverseSlope j) (z j)) :
    ∃ x, TransverseStack T g x ∧ (p.vertices i).Isomorphic (B.vertexMap.obj x)
      (p.actOnVacuum z) := by
  choose s y a w e using fun j => B.exists_parallel_stack g (h j)
  exact ⟨_, ⟨s, a, g.normalizedValues_val (B.insertion_mem_eval T g w)⟩, B.carry B.vac e⟩

private lemma vacuum_generated {b z}
    (w : T.Balanced false b)
    (h : ∀ j, (B.slotPictures g).HasLabel (b j) [] (z j)) :
    (p.vertices i).DiagonalRetract (p.vertexVacuum i) (p.actOnVacuum z) := by
  choose y a e using fun j => B.unpack g (h j)
  have v := g.normalizedValues_val (LegInsertions.vacuum_mem_eval T g)
  have t := B.val_run_zero (s := fun _ => OrderedSlopes.nil) T g v a w
  rw [assembledRibbons_empty (fun _ => rfl)] at t
  obtain ⟨d, ⟨c⟩⟩ := g.val_bare T.toVertexModel.twiceFree v t
  exact (B.vac.symm.diagonalRetract.trans ((c.map B.vertexMap).diagonalRetract
        (add_neg_cancel d))).trans
    (B.carry B.vac e).diagonalRetract

def chargeAction (gold : B.RegularGeneration T g) (roof : B.TransverseBound T g) :
    VertexBounds p (B.slotPictures g) i where
  toBalanceRules := marks T
  vertical z hb h := by
    choose s y v a e using fun j => B.exists_vertical_stack g (h j)
    have t := B.val_run_zero T g (g.normalizedValues_val (LegInsertions.vacuum_mem_eval T g)) a hb.2
    obtain ⟨R, eq⟩ := assembledRibbons_vertical (T := T) (no := LegInsertions.no) v
    rw [eq] at t
    obtain ⟨k, f⟩ := t
    exact (B.carry B.vac e).symm.diagonalRetract.trans (gold R f).1
  of_parallel_horizontal z h := by
    choose s y v a e using fun j => B.exists_parallel_stack g (h j)
    have t := B.insertion_mem_eval T g a
    obtain ⟨R, eq⟩ :=
      assembledRibbons_vertical (T := T) (no := LegInsertions.no) (fun j => vert (v j))
    rw [eq] at t
    exact (B.carry B.vac e).symm.retractOfCopies.transL ((gold R t).2 rfl)
  pure_charge_bound z hb := B.vacuum_generated T g hb.2
  across := T.transverseSlope
  transverse := T.transverseSlope_snd
  low hp z z' h h' := by
    obtain ⟨x, a, e⟩ := B.exists_transverse_stack T g h
    obtain ⟨y, b, f⟩ := B.exists_transverse_stack T g h'
    obtain ⟨m, k⟩ := (roof hp x y a b).like e f
    exact ⟨m, fun r u h n => k r ⟨u, h, n⟩⟩

variable (t : TranslationAction p)

/-- Axis eigenvalue input. -/
def ScalarAxis : Prop :=
  ∀ h : true = true → VertexCharge.cable i = true,
    ∃ x, x ∈ g.val (vertexSite P i) (T.centralCharge true) (T.tail true h) ∧
      ∃ a : ℂ, (t.vertex i).cls (B.vertexMap.obj x) = a • (p.vertices i).one (B.vertexMap.obj x)

private lemma exists_core_object (ax : B.ScalarAxis T g t) {flag}
    (u : flag = true → VertexCharge.cable i = true) :
    ∃ x, x ∈ g.val (vertexSite P i) (T.centralCharge flag) (T.tail flag u) ∧
      ∃ y, (p.vertices i).Isomorphic (B.vertexMap.obj x) y ∧ t.Inner flag y := by
  cases flag
  · exact ⟨_, g.normalizedValues_val (LegInsertions.vacuum_mem_eval T g), _, B.vac, t.inner_vac⟩
  · obtain ⟨x, h, a, e⟩ := ax u
    exact ⟨_, h, _, .refl .., t.inner_pos _ _ e⟩

lemma chargeTest (ax : B.ScalarAxis T g t) {flag a x x'}
    (w : T.NormalForm flag a) (h : x ∈ g.val (vertexSite P i) 0 a)
    (k : (p.vertices i).DiagonalRetract x' (B.vertexMap.obj x)) :
    (marks T).BalancedPresentation t (B.slotPictures g) flag x' := by
  obtain ⟨u, _⟩ := assembledRibbons_of w
  obtain ⟨_, seed, y, e, j⟩ := B.exists_core_object T g t ax u
  obtain ⟨b, z, hb, hz, d, ⟨c⟩⟩ := B.balance_of_elementary T g w h seed
  refine ⟨b, ⟨u, hb⟩, y, j, B.slotMap.obj ∘ z, ?_, ?_⟩
  · intro i
    obtain ⟨_, _, g⟩ := hz i
    exact ⟨_, _, _, g, .refl ..⟩
  exact (k.trans ((c.map B.vertexMap).diagonalRetract (add_neg_cancel d))).trans
    (B.carry e fun _ => .refl ..).diagonalRetract

abbrev markedSite (P : SeamDecomposition r) (i : Seam) :=
  Skein.TangleOperad.Color.empty .lifted (VertexCharge.piece P i)

/-- Raw `NormalForm` generation. -/
def ElementaryGeneration : Prop :=
  ∀ y, (F.category (markedSite P i)).BuiltFrom
    (fun x => ∃ flag a, T.NormalForm flag a ∧ x ∈ g.val (markedSite P i) 0 a) y

end ActionComparison
end Charge.Offset.VertexAction

end

end OAI.Geometry.ExoticSphere
