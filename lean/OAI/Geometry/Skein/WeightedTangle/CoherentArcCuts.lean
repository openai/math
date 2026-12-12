import OAI.Geometry.Skein.SeamAction.CollarRescaling
import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.MovingCuts

/-!
Local comparisons along moving seams yield a global trivialization of the subdivision diagram and
coherent models for arc cuts.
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

open OAI.Topology.Prism

variable {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
  {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
  {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {A : RegularOp t s}
  {X : Manifold.Collars.OrientedManifold 3} (B : DoubledChamber M X)
  {C : Type} [Category.{0} C] (S : Subdivision.Diagram arcModels A C)

variable {B S} {Y : C} {T : MovingSeams A P}
  {h k : P → Trivialization B S Y}
  {p : P} {D : MovingCuts P arcModels A}

def Parallel (T : MovingSeams A P) (h : P → Trivialization B S Y) :=
  ∀ ⦃Q : Topology.Prism⦄ (f : Q ⟶ P) (D : MovingCuts Q arcModels A),
    seamSystem D = T.res f → CompatibleThroughout D (fun q => h (f q))

def LocallyParallel (T : MovingSeams A P) (h : P → Trivialization B S Y) (p : P) :=
  Loc p (fun f => Parallel (T.res f) (fun q => h (f q)))

lemma Parallel.res (u : Parallel T h) (f : Q ⟶ P) :
    Parallel (T.res f) (fun q => h (f q)) := by
  intro _ g D e
  rw [SeamSystem.res_res] at e
  exact u (g ≫ f) D e

lemma CompatibleThroughout.parallel (u : CompatibleThroughout D h) : Parallel (seamSystem D) h := by
  intro _ g E e
  exact (u.res g).switch ((seamSystem_res D g).trans e.symm)

lemma Parallel.lift (u : Parallel T h) (e : seamSystem D = T) : CompatibleThroughout D h :=
  u (𝟙 P) D (e.trans T.res_id.symm)

lemma Parallel.locally_constant (u : Parallel T h) (p : P) : LocallyParallel T h p :=
  ⟨_, univ_mem, fun g _ => u.res g⟩

lemma LocallyParallel.res (f : Q ⟶ P) {q} (u : LocallyParallel T h (f q)) :
    LocallyParallel (T.res f) (fun x => h (f x)) q := by
  obtain ⟨_, v, U⟩ := u
  refine ⟨_, (tendsto_prismMap f q) v, ?_⟩
  intro _ g m
  rw [SeamSystem.res_res]
  exact U (g ≫ f) m

lemma parallel_of (u : ∀ p, LocallyParallel T h p) : Parallel T h := by
  intro _ f D e
  apply CompatibleThroughout.of_local
  intro q
  obtain ⟨_, v, G⟩ := LocallyParallel.res f (q := q) (u _)
  exact ⟨_, v, fun g m => (G g m).lift (by rw [seamSystem_res, e])⟩

lemma LocallyParallel.near (u : LocallyParallel T h p) :
    ∀ᶠ q in 𝓝 p, LocallyParallel T h q :=
  let ⟨_, v, G⟩ := u
  (eventually_eventually_nhds.mpr (eventually_mem_set.mpr v)).mono fun _ b => ⟨_, b, G⟩

lemma LocallyParallel.congr (u : LocallyParallel T h p) (e : h =ᶠ[𝓝 p] k) :
    LocallyParallel T k p := by
  obtain ⟨_, v, G⟩ := u
  exact ⟨_, inter_mem v e, fun g m =>
    show Parallel _ (fun x => k (g x)) from
    (show (fun x => h (g x)) = fun x => k (g x) from funext fun x => (m x).2) ▸
      G g (fun x => (m x).1)⟩

variable (B) in
include B in
lemma lift_local (T : MovingSeams A P) (p : P) :
    Loc p (fun f => ∃ D : MovingCuts _ arcModels A, seamSystem D = T.res f) :=
  let ⟨_, u, F⟩ := fresh_localPlot B (RegularOpPlot.const A) p T finite_empty
  ⟨_, u, fun f m => (F f m).imp fun _ e => e.1⟩

omit [Finite I] in
lemma movingSeamsPt_res (T : MovingSeams A P) (f : Q ⟶ P) (q : Q) :
    movingSeamsPt (T.res f) q = movingSeamsPt T (f q) :=
  T.res_res ..

lemma LocallyParallel.base (u : LocallyParallel T h p) : (h p).base = movingSeamsPt T p := by
  obtain ⟨_, v, V⟩ := lift_local B T p
  obtain ⟨_, w, W⟩ := u
  let f := OAI.Topology.Prism.const P p
  obtain ⟨D, e⟩ := V f fun _ => mem_of_mem_nhds v
  exact (((W f (fun _ => mem_of_mem_nhds w)).lift e).base p).trans
    (by rw [e, movingSeamsPt_res]; rfl)

lemma LocallyParallel.locally_constant_eq (u : LocallyParallel T h p) (v : LocallyParallel T k p) :
    ∀ᶠ q in 𝓝 p, (h p = k p ↔ h q = k q) := by
  obtain ⟨_, a, F⟩ := u
  obtain ⟨_, b, G⟩ := v
  obtain ⟨_, c, H⟩ := lift_local B T p
  obtain ⟨f, m, n⟩ := exists_local_reparam (inter_mem a (inter_mem b c))
  obtain ⟨D, e⟩ := H f fun _ => (m _).2.2
  have r := (F f (fun _ => (m _).1)).lift e
  have s := (G f (fun _ => (m _).2.1)).lift e
  filter_upwards [n] with q t
  rw [← n.self_of_nhds, ← t]
  exact ⟨(r p q).unique (s p q), (r q p).unique (s q p)⟩

lemma LocallyParallel.unique (u : LocallyParallel T h p) (v : LocallyParallel T k p)
    (e : h p = k p) : h =ᶠ[𝓝 p] k :=
  (u.locally_constant_eq v).mono fun _ a => a.mp e

lemma Parallel.unique (u : Parallel T h) (v : Parallel T k)
    (e : h p = k p) : h = k :=
  funext fun q =>
    (propagate (fun x => (u.locally_constant x).locally_constant_eq (v.locally_constant x))
      (fun _ _ => Iff.symm) (fun _ _ _ => Iff.trans) p q).mp e

lemma local_trivialization (T : MovingSeams A P) (p : P) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ o : Trivialization B S Y, movingSeamsPt T x = o.base →
      ∃ h, (∀ q ∈ U, LocallyParallel T h q) ∧ h x = o := by
  obtain ⟨_, u, V⟩ := lift_local B T p
  obtain ⟨f, m, n⟩ := exists_local_reparam u
  obtain ⟨D, e⟩ := V f m
  refine ⟨_, eventually_eventually_nhds.mpr n, ?_⟩
  intro x (g : ∀ᶠ q in 𝓝 x, f q = q) o r
  obtain ⟨h, a, d⟩ :=
    compatibleThroughout_exists D o x (by rw [e, movingSeamsPt_res, g.self_of_nhds, r])
  refine ⟨h, ?_, d⟩
  intro q (t : ∀ᶠ z in 𝓝 q, f z = z)
  refine ⟨_, t, ?_⟩
  intro _ j z
  have w := a.parallel.res j
  rwa [e, SeamSystem.res_res, (show j ≫ f = j from ext z)] at w

lemma through (T : MovingSeams A P) (o : Trivialization B S Y) (e : movingSeamsPt T p = o.base) :
    ∃ h, LocallyParallel T h p ∧ h p = o :=
  let ⟨_, u, W⟩ := local_trivialization (B := B) (S := S) (Y := Y) T p
  let m := mem_of_mem_nhds u
  let ⟨h, a, d⟩ := W p m o e
  ⟨h, a p m, d⟩

lemma lay_interval (T : MovingSeams A Topology.Prism.interval) (o : Trivialization B S Y)
    (e : movingSeamsPt T 0 = o.base) :
    ∃ h, Parallel T h ∧ h 0 = o := by
  choose U n V using local_trivialization (B := B) (S := S) (Y := Y) T
  obtain ⟨t, t0, mono, ⟨m, d⟩, c⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (a := 0) (b := 1) zero_le_one
      (fun x => isOpen_interior (s := U x))
      (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (n x)⟩)
  have step (i : ℕ) :
      ∃ h, (∀ q : Topology.Prism.interval, q ≤ t i → LocallyParallel T h q) ∧ h 0 = o := by
    induction i with
    | zero =>
      obtain ⟨h, a, r⟩ := through T o e
      have z : t 0 = (0 : Topology.Prism.interval) := Subtype.ext t0
      exact ⟨h, fun q l => (show q = (0 : Topology.Prism.interval) from le_antisymm
            (l.trans_eq z) q.prop.1) ▸ a, r⟩
    | succ i ih =>
      obtain ⟨h, a, r⟩ := ih
      have b := mono (Nat.le_succ i)
      have j := a (t i) le_rfl
      obtain ⟨x, l⟩ := c i
      obtain ⟨k, w, g⟩ := V x (t i)
        (interior_subset (l ⟨le_rfl, b⟩)) (h (t i)) j.base.symm
      refine ⟨fun q => if q ≤ t i then h q else k q, ?_,
          (ite_eq_left (show (0 : Topology.Prism.interval) ≤ t i from
        (t i).prop.1)).trans r⟩

      intro q z
      rcases lt_trichotomy q (t i) with p|rfl|p
      · exact (a q p.le).congr ((gt_mem_nhds p).mono (fun _ u => (ite_eq_left u.le).symm))
      · apply j.congr
        filter_upwards [j.unique (w _ (interior_subset (l ⟨le_rfl, b⟩))) g.symm] with y eq
        split <;> [rfl; exact eq]
      · exact (w q (interior_subset (l ⟨p.le, z⟩))).congr
          ((lt_mem_nhds p).mono fun _ u => (ite_eq_right u.not_ge).symm)
  obtain ⟨h, w, r⟩ := step m
  exact ⟨h, parallel_of fun q => w q (show q.val ≤ (t m).val from
    q.prop.2.trans_eq (d m le_rfl).symm), r⟩

section
variable (T : MovingSeams A (P.prod Q))
    (h : P.prod Q → Trivialization B S Y)
    (vert : ∀ p, Parallel (T.res (onRight p Q)) (fun y => h (pair p y)))

def horizontal (p : P) (x : Q) :=
  LocallyParallel (T.res (onLeft P x)) (fun q => h (pair q x)) p

include vert

lemma crosswise (p : P) (x : Q) :
    ∀ᶠ y in 𝓝 x, horizontal T h p x ↔ horizontal T h p y := by
  have e := ((vert p).locally_constant x).base
  rw [movingSeamsPt_res] at e
  obtain ⟨j, k, jx⟩ := through T (h (pair p x)) (p := pair p x) e.symm
  obtain ⟨v, nv, w, nw, sub⟩ := mem_nhds_prod_iff.mp
    ((pair_continuous.continuousAt (x := (p, x))).eventually k.near)
  obtain ⟨t, m, n⟩ := exists_local_reparam nw
  have exch (q) (r : q ∈ v) (u y) :
      j (pair q (t u)) = h (pair q (t u)) → j (pair q (t y)) = h (pair q (t y)) := by
    have l : Parallel ((T.res (onRight q Q)).res t) (fun z => j (pair q (t z))) :=
      parallel_of (fun z =>
        (((show LocallyParallel T j (pair q (t z)) from sub (a := (q, t z)) ⟨r, m z⟩).res (onRight q Q)).res t))
    exact fun a => congrFun (l.unique (p := u) ((vert q).res t) a) y
  have vp := mem_of_mem_nhds nv
  have next (u y) : horizontal T h p (t u) → horizontal T h p (t y) := by
    intro d
    have start (y) : LocallyParallel T j (pair p (t y)) :=
      sub (a := (p, t y)) ⟨vp, m y⟩
    have near := ((start u).res (onLeft P (t u))).unique d
      (exch p vp x u (n.self_of_nhds.symm ▸ jx))
    apply ((start y).res (onLeft P (t y))).congr
    filter_upwards [nv, near] with q vq e
    exact exch q vq u y e
  filter_upwards [n] with y e
  rw [← n.self_of_nhds, ← e]
  exact ⟨next x y, next y x⟩

lemma across (x y : Q)
    (row : Parallel (T.res (onLeft P x)) (fun p => h (pair p x))) :
    Parallel (T.res (onLeft P y)) (fun p => h (pair p y)) :=
  parallel_of fun p =>
    (propagate (crosswise T h vert p)
      (fun _ _ => Iff.symm) (fun _ _ _ => Iff.trans) x y).mp (row.locally_constant p)

end

section
variable (F : Cutting arcModels A)

def interpolationFamily (T : MovingSeams A P) : MovingSeams A (P.prod Topology.Prism.interval) :=
  bridge (RegularOpPlot.const A) (seamSystem (F.const P)) T

def basePath (U : MovingSeams A unit) : MovingSeams A interval :=
  (interpolationFamily F U).res (onRight unit.point Topology.Prism.interval)

lemma basePath_eq (T : MovingSeams A P) (p : P) :
    (interpolationFamily F T).res (onRight p Topology.Prism.interval) =
      basePath F (movingSeamsPt T p) := by
  have e : (seamSystem (F.const P)).res (const unit p) = seamSystem (F.const unit) :=
    (seamSystem_res (F.const P) (const unit p)).symm
  calc
    _ = ((interpolationFamily F T).res (prodMap (const unit p) (𝟙 Topology.Prism.interval))).res
        (onRight unit.point Topology.Prism.interval) := by rw [SeamSystem.res_res]; rfl
    _ = _ := by rw [interpolationFamily,bridge_res,e]; rfl

lemma basePath_zero (U : MovingSeams A unit) : movingSeamsPt (basePath F U) 0 = movingSeams F := by
  have e :
      movingSeamsPt ((interpolationFamily F U).res (onLeft unit (0 : Topology.Prism.interval)))
        unit.point = movingSeams F := by
    rw [interpolationFamily, bridge_lo, movingSeams_unit]; rfl
  rw [basePath, movingSeamsPt_res]
  rw [movingSeamsPt_res] at e
  exact e

end

lemma global_states (F : Cutting arcModels A) (i : S.val F ≅ Y) :
    ∃ g : MovingSeams A unit → Trivialization B S Y, ∀ (P : Topology.Prism) (T : MovingSeams A P),
      Parallel T (fun p => g (movingSeamsPt T p)) := by
  let o := trivializeOfIso B S F i
  choose j lift start using fun U => lay_interval (basePath F U) o (basePath_zero F U)
  refine ⟨fun U => j U 1, ?_⟩
  intro P T
  let h (z : P.prod Topology.Prism.interval) := j (movingSeamsPt T (left z)) (right z)
  have v (p) :
      Parallel ((interpolationFamily F T).res (onRight p Topology.Prism.interval))
        (fun y => h (pair p y)) := by
    rw [basePath_eq]
    exact lift _
  have row :
      Parallel ((interpolationFamily F T).res (onLeft P (0 : Topology.Prism.interval)))
        (fun p => h (pair p 0)) := by
    rw [interpolationFamily, bridge_lo,
      show (fun p => h (pair p 0)) = fun _ => o from funext fun _ => start _]
    exact (compatibleThroughout_const F o P rfl).parallel
  have w := across (interpolationFamily F T) h v 0 1 row
  rw [interpolationFamily, bridge_hi] at w
  exact w

lemma exists_global_trivialization (F : Cutting arcModels A) (i : S.val F ≅ Y)
    (B : DoubledChamber M X) :
    ∃ f : ∀ D, S.val D ≅ Y,
      (∀ (D E) (l : Refine D E), S.finer l ≪≫ f E = f D) ∧
      ∀ (P : Topology.Prism) (D : MovingCuts P arcModels A) (p q : P),
        S.move D p q ≪≫ f (D.pt q) = f (D.pt p) := by
  obtain ⟨g, l⟩ := global_states (B := B) F i
  have e (U) : U = (g U).base := by
    have h := ((l unit U).locally_constant unit.point).base
    rwa [movingSeams_unit, eq_comm] at h
  let f (D) := (g (movingSeams D)).iso D (e _)
  have agrees (D U) (t : movingSeams D = U) :
      f D = (g U).iso D (t.trans (e _)) := by cases t; rfl
  refine ⟨f, fun D E j => ?_, fun P D p q => ?_⟩
  · rw [agrees D _ (movingSeams_eq j)]
    exact Trivialization.finer _ _ _ _
  · rw [agrees _ _ (movingSeams_pt D q), agrees _ _ (movingSeams_pt D p)]
    exact ((Parallel.lift (D := D) (l P (seamSystem D)) rfl) p q).eq _ _

theorem regular (B : DoubledChamber M X) (S : Subdivision.Diagram arcModels A C) :
    Nonempty (Coherence S) := by
  obtain ⟨_, u, H⟩ := local_localPlot B (RegularOpPlot.const A) unit.point
  obtain ⟨R⟩ := H (const unit unit.point) (fun _ => mem_of_mem_nhds u)

  obtain ⟨f, l, m⟩ := exists_global_trivialization (S := S) (R.pt unit.point) (Iso.refl _) B
  exact ⟨{
    cmp := fun D E => f D ≪≫ (f E).symm
    trans := fun D E F => by
      apply iso_cancel (f F)
      rw [Iso.trans_assoc, bridge_iso, bridge_iso, bridge_iso]
    finer := fun {D E} r => iso_cancel (f E) ((l D E r).trans (bridge_iso ..).symm)
    move := fun D p q => iso_cancel _ ((m _ D p q).trans (bridge_iso ..).symm)
  }⟩

theorem coherent_arcModels (h : ∀ M : Manifold.Collars.CollaredPiece 2, ∃ X,
      Nonempty (DoubledChamber M X)) :
    Coherent arcModels where
  coherence {M} _ _ _ _ _ _ _ _ S :=
    let ⟨_, ⟨B⟩⟩ := h M
    regular B S
  locallyCuttable {M} _ _ _ _ _ _ _ a :=
    let ⟨_, ⟨B⟩⟩ := h M
    local_ok B a

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.TangentOrientation

lemma ArcSubdivision.doubledChamber (M : Manifold.Collars.CollaredPiece 2) :
    ∃ X, Nonempty (DoubledChamber M X) :=
  let P : SeamAction.BoundaryPiece M.orientedBoundary.neg :=
    .ofEast M.cell (AtlasOrientation.neg_neg M.orientedBoundary.orientation).symm
  ⟨_, ⟨(SeamAction.Cutting.standard P P).split⟩⟩

namespace Subdivision

theorem arcModels_coherent : Coherent arcModels :=
  ArcSubdivision.coherent_arcModels ArcSubdivision.doubledChamber

end Subdivision

end

end OAI.Geometry.Skein.WeightedTangle
