import OAI.Geometry.ExoticSphere.Decomposition.HandleLoops
import OAI.Geometry.ExoticSphere.Width.EasternBaseChange
import OAI.Geometry.ExoticSphere.Width.PolarizedTrace
import OAI.Geometry.Manifold.Collars.DisjointUnions

/-!
Three disjoint handle strips supply loop generators and their sweep series on each page.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
namespace Width.PageSeries
open Sweep Skein.SweepTrace Skein.EnhancedSewing Skein.TangleCategory Decomposition
  OAI.Algebra.BigradedComplex MvPolynomial
open Manifold.Gluing

/-- Two loops compared up to change of basepoint. -/
def FreelyHomotopic {X : Type} [TopologicalSpace X] {x y : X}
    (g : PathClass x x) (h : PathClass y y) : Prop :=
  ∃ u : PathClass x y, g = (u.trans h).trans u.symm

lemma read_free {P : TangleCategories} (F : Skein.SweepTrace.Sweep P)
    {s U} (c : CircleFamily s U) (a : s.obj)
    {x y : U.X} {g : PathClass x x} {h : PathClass y y}
    (e : FreelyHomotopic g h) :
    F.trace c a g = F.trace c a h := by
  obtain ⟨u, rfl⟩ := e
  exact F.based ..

def Annular {U : OpenManifold 2} {x : U.X} (g : PathClass x x) : Prop :=
  ∃ r : C(AnnularWords.annulusModel.X, U.X), AnnularWords.annulusModel.atlas.LocalDiffeo U.atlas r ∧
    Function.Injective r ∧
    ∃ (y : AnnularWords.annulusModel.X) (h : PathClass y y), FreelyHomotopic g (h.map r)

structure LoopGenerators where
  U : OpenManifold 2
  x : U.X
  g : Bool → PathClass x x
  annular (r : LoopPattern) : Annular (Skein.SweepTrace.evaluate g r.word)

structure StripFamily (seed : LoopGenerators) (s : PhasedSite .lifted) where
  strip : Handle → CircleFamily s.site seed.U
  disjoint : Pairwise fun i j => Disjoint (Set.range (strip i).f) (Set.range (strip j).f)
  vented : NoCompactInteriorComponent s.piece

structure SweepHypotheses {P : TangleCategories} (L : PhaseLift P) where
  bareSweep : Skein.SweepTrace.Sweep P
  liftsProducts : LiftsBalancedProducts L bareSweep
  commutesLocally : NearbyCoefficients bareSweep

variable {P : TangleCategories} {L : PhaseLift P}

lemma commutesLocally_annular {F : Skein.SweepTrace.Sweep P} (q : NearbyCoefficients F)
    {s U} (c : CircleFamily s U)
    {x : U.X} {g : PathClass x x} (t : Annular g)
    (a b j) :
    (P.C s).LocallyNilpotentCommutator (F.trace c a g j).val (F.trace c b g j).val := by
  obtain ⟨r, reg, inj, y, h, e⟩ := t
  have eq (a) : F.trace c a g = F.trace (c.pull reg inj) a h :=
    (read_free F c a e).trans (F.restrict _ _ r (fun _ _ => rfl) _ _).symm
  rw [eq, eq]
  exact q _ _ _ _ _

lemma signalSeries_pair {A B : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]
    (U : Subalgebra ℂ (A × B)) {v : LoopPattern → Algebra.LaurentSeriesAtInfinity A}
      {w : LoopPattern → Algebra.LaurentSeriesAtInfinity B}
    (mem : ∀ r j, (v r j, w r j) ∈ U) (l : TraceVariable) (n) :
    (signalSeries v l n, signalSeries w l n) ∈ U := by
  let k (r : LoopPattern) : Algebra.LaurentSeriesAtInfinity (A × B) := ⟨fun j => (v r j, w r j), by
    obtain ⟨i, h⟩ := (v r).bound
    obtain ⟨p, q⟩ := (w r).bound
    exact ⟨max i p, fun j hj => Prod.ext (h (by omega)) (q (by omega))⟩⟩
  have e :
      Algebra.LaurentSeriesAtInfinity.mapAlg (AlgHom.fst ..) (signalSeries k l) =
        signalSeries v l :=
    map_signalSeries _ (fun _ => Algebra.LaurentSeriesAtInfinity.ext fun _ => rfl) _
  have f :
      Algebra.LaurentSeriesAtInfinity.mapAlg (AlgHom.snd ..) (signalSeries k l) =
        signalSeries w l :=
    map_signalSeries _ (fun _ => Algebra.LaurentSeriesAtInfinity.ext fun _ => rfl) _
  rw [← e, ← f]
  exact signalSeries_mem U (v := k) mem l n

namespace StripFamily
variable {seed : LoopGenerators} {s t : PhasedSite .lifted} (G : StripFamily seed s)
  (D : SweepHypotheses L)

def bareLoopSeries (a : PhasedTangle s) (i : Handle) (r : LoopPattern) :=
  D.bareSweep.trace (G.strip i) a.tangle (Skein.SweepTrace.evaluate seed.g r.word)

lemma bareLoopSeries_comm (a : PhasedTangle s) (i j : Handle) (r u : LoopPattern) (n m) :
    Commute (G.bareLoopSeries D a i r n) (G.bareLoopSeries D a j u m) := by
  by_cases e : i = j
  · subst j; exact D.bareSweep.comm ..
  exact D.bareSweep.commute_of_disjoint _ _ (G.disjoint e) ..

/-- Signals before lifting. -/
def bareSignal (a : PhasedTangle s) (i : Handle) :=
  signalSeries (G.bareLoopSeries D a i)

open scoped IsMulCommutative in
lemma bareSignal_comm (a : PhasedTangle s) (i j : Handle) (l k : TraceVariable) (m n) :
    Commute (G.bareSignal D a i l m) (G.bareSignal D a j k n) := by
  let S := Algebra.adjoin ℂ (Set.range
    (fun p : Handle × LoopPattern × ℤ => G.bareLoopSeries D a p.1 p.2.1 p.2.2))
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _; exact G.bareLoopSeries_comm ..)
  have h (i l m) : G.bareSignal D a i l m ∈ S :=
    signalSeries_mem S (fun r t => Algebra.subset_adjoin ⟨(i, r, t), rfl⟩) _ _
  exact (Commute.all (⟨_, h i l m⟩ : S) (⟨_, h j k n⟩ : S)).map S.val

lemma bareSignal_commutesLocally (a b : PhasedTangle s) (i : Handle) (l : TraceVariable) (n) :
    (P.C s.site).LocallyNilpotentCommutator (G.bareSignal D a i l n).val
      (G.bareSignal D b i l n).val := by
  let z (p : LoopPattern × ℤ) := (G.bareLoopSeries D a i p.1 p.2, G.bareLoopSeries D b i p.1 p.2)
  apply CategoryTheory.BigradedDG.Morita.LocalNilpotence.locallyNilpotentCommutator_adjoin
    (s := Set.range z) _ _ (G.bareSignal D a i l n, G.bareSignal D b i l n)
  · exact signalSeries_pair (Algebra.adjoin ℂ (Set.range z)) (fun r j => Algebra.subset_adjoin
        ⟨(r, j), rfl⟩) l n
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact Prod.ext (G.bareLoopSeries_comm ..) (G.bareLoopSeries_comm ..)
  · rintro _ ⟨x, rfl⟩
    exact commutesLocally_annular D.commutesLocally _ (seed.annular x.1) a.tangle b.tangle x.2

lemma liftable (a : PhasedTangle s) (i : Handle) (l : TraceVariable) :
    G.bareSignal D a i l ∈ (Algebra.LaurentSeriesAtInfinity.mapAlg ((L.drop s).onEnd a)).range :=
  (Algebra.LaurentSeriesAtInfinity.mem_range_mapAlg ..).mpr (signalSeries_balanced
    (fun w => D.bareSweep.trace (G.strip i) a.tangle (Skein.SweepTrace.evaluate seed.g w)) _
    (D.liftsProducts _ a seed.g) l)

/-- Signals after lifting. -/
def liftedCoefficient (a : PhasedTangle s) (i : Handle) (l : TraceVariable) :=
  (G.liftable D a i l).choose

lemma forget (a : PhasedTangle s) (i : Handle) (l : TraceVariable) :
    Algebra.LaurentSeriesAtInfinity.mapAlg ((L.drop s).onEnd a) (G.liftedCoefficient D a i l) =
      G.bareSignal D a i l :=
  (G.liftable D a i l).choose_spec

lemma forget_coeff (a : PhasedTangle s) (i : Handle) (l : TraceVariable) (m) :
    (L.drop s).onEnd a (G.liftedCoefficient D a i l m) = G.bareSignal D a i l m :=
  congrArg (Algebra.LaurentSeriesAtInfinity.coeff m) (G.forget D a i l)

lemma liftedCoefficient_cubic (a : PhasedTangle s) (i : Handle) :
    CubicIdentities (G.liftedCoefficient D a i) :=
  (CubicIdentities.iff ((L.drop s).onEnd a) (L.inj G.vented a a) (G.forget D a i)).mpr
    (bareSweep_cubic D.bareSweep (G.strip i) a.tangle seed.g)

include G in
lemma onEnd_inj (a : PhasedTangle s) :
    Function.Injective ((L.drop s).onEnd a) :=
  L.inj G.vented a a

def evalRow (a : PhasedTangle s) :
    CoefficientMap (CategoryTheory.BigradedDG.Morita.CohomologyEnd (L.phased.C s) a) :=
  CategoryTheory.BigradedDG.Morita.CentralFractions.eval
    (fun g => G.liftedCoefficient D a g.1 g.2.1 g.2.2)
    (fun g h => by
      apply G.onEnd_inj a
      rw [map_mul, map_mul, forget_coeff, forget_coeff]
      exact G.bareSignal_comm ..)

lemma evalRow_X (a : PhasedTangle s) (i : Handle) (l : TraceVariable) (n) :
    G.evalRow D a (X (i, l, n)) = G.liftedCoefficient D a i l n :=
  CategoryTheory.BigradedDG.Morita.CentralFractions.eval_X ..

lemma forget_X (a : PhasedTangle s) (i : Handle) (l : TraceVariable) (n) :
    (L.drop s).mapCohomology (G.evalRow D a (X (i, l, n))).val = (G.bareSignal D a i l n).val := by
  rw [evalRow_X]
  exact G.forget_coeff ..

def gradedRows : GradedRows (L.phased.C s) where
  row := G.evalRow D
  graded := by
    rintro a ⟨i, l, n⟩
    have g :
        CategoryTheory.BigradedDG.Morita.Homogeneous
          (CategoryTheory.BigradedDG.Morita.denominatorDegree n) ((L.drop s).mapCohomology
            (G.evalRow D a (X (i, l, n))).val) := by
      rw [forget_X]
      exact signalSeries_graded (fun _ _ => D.bareSweep.homogeneous ..) _ _
    obtain ⟨x, h, e⟩ := CategoryTheory.BigradedDG.Morita.CentralFractions.numerator _ g
    exact L.inj G.vented a a e ▸ h
  variable_commutesLocally := by
    rintro ⟨i, l, n⟩ a b
    apply CategoryTheory.BigradedDG.Morita.LocalNilpotence.locallyNilpotentCommutator_pullback _
      (L.inj G.vented a b)
    rw [forget_X, forget_X]
    exact G.bareSignal_commutesLocally D _ _ _ _ _

def signalRow : PageDenominators (L.phased.C s) where
  data := G.evalRow D
  cubic a i := by
    simp only [evalRow_X]
    exact (G.liftedCoefficient_cubic D a i).to_cubic
  locallyNilpotent := (G.gradedRows D).commutesLocally
  ore := (G.gradedRows D).ore

lemma zeroCoeffRules (a : PhasedTangle s) (vac : ∀ x, a.tangle.w x = 0) :
    ZeroCoeffRules ((G.signalRow D).data a) := by
  change ZeroCoeffRules (G.evalRow D a)
  have b (i r) : (G.bareLoopSeries D a i r).Bound 0 :=
    D.bareSweep.integral _ _ (fun _ => vac _) _
  constructor
  · rintro ⟨i, l, n⟩ h
    rw [evalRow_X]
    apply G.onEnd_inj a
    rw [forget_coeff, map_zero]
    exact bounded_evaluate (b i) (signalExpr l) h
  · intro i
    unfold tauX tau
    rw [evalRow_X, evalRow_X]
    apply G.onEnd_inj a
    rw [forget_coeff, forget_coeff]
    exact signalSeries_a _ (G.bareLoopSeries_comm D a i i) (b i)
  · intro i
    unfold tauX tau
    rw [evalRow_X, evalRow_X]
    apply G.onEnd_inj a
    rw [forget_coeff, forget_coeff]
    exact signalSeries_b _ (G.bareLoopSeries_comm D a i i) (b i)

lemma tie (a : PhasedTangle s) (i : Handle) (l : Loop) (n : ℤ) :
    (L.drop s).mapCohomology ((G.signalRow D).data a (tauX (i, l) n)).val =
      ((G.bareLoopSeries D a i (.once l) * G.bareLoopSeries D a i (.once l false)) n).val :=
  G.forget_X ..

variable (H : StripFamily seed t) (p : UnaryOp s t)

attribute [local irreducible] evalRow

/-- Placement preserving strip readings transports signal action. -/
lemma transport (a : PhasedTangle s)
    (h : ∀ i r,
      Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one p.underlying).onEnd a.tangle)
        (G.bareLoopSeries D a i r) =
        H.bareLoopSeries D (p.obj a) i r) (x : PolynomialRing) :
    (L.phased.one p).mapCohomology ((G.signalRow D).data a x).val =
      ((H.signalRow D).data (p.obj a) x).val := by
  suffices e : ((L.phased.one p).onEnd a).comp (G.evalRow D a) =
      H.evalRow D (p.obj a) from DFunLike.congr_fun e x
  apply MvPolynomial.algHom_ext
  rintro ⟨i, l, n⟩
  change (L.phased.one p).mapCohomology (G.evalRow D a (X (i, l, n))).val =
      (H.evalRow D (p.obj a) (X (i, l, n))).val
  have e := (L.forget_unary p).map (G.evalRow D a (X (i, l, n))).val
  rw [CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose_h,
      CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose_h, forget_X] at e
  apply L.inj H.vented _ _
  rw [e, forget_X]
  have w :
      Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one p.underlying).onEnd a.tangle)
        (G.bareSignal D a i l) =
      H.bareSignal D (p.obj a) i l :=
    map_signalSeries _ (h i) _
  exact congrArg (Algebra.LaurentSeriesAtInfinity.coeff n) w

end StripFamily

end Width.PageSeries

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.PageSeries
open Sweep Skein.SweepTrace Skein.EnhancedSewing Skein.TangleCategory Decomposition
  OAI.Algebra.BigradedComplex
open Manifold.Gluing Manifold.Cutting

/-! ## Handle chart loops realize all needed words -/

section
open Path.Homotopic.Quotient
variable {X : Type} [TopologicalSpace X]
variable {x y : X} {g : PathClass x x} {h : PathClass y y}

lemma freelyHomotopic_iff : FreelyHomotopic g h ↔ ∃ u : PathClass x y, g.trans u = u.trans h := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, by rw [trans_assoc, symm_trans, trans_refl]⟩
  · rintro ⟨u, e⟩
    exact ⟨u, by rw [← e, trans_assoc, trans_symm, trans_refl]⟩

lemma FreelyHomotopic.symm (e : FreelyHomotopic g h) : FreelyHomotopic h g := by
  obtain ⟨u, rfl⟩ := e
  exact freelyHomotopic_iff.mpr ⟨u.symm, by
    rw [← trans_assoc, ← trans_assoc, symm_trans, refl_trans]⟩

lemma FreelyHomotopic.inverse (e : FreelyHomotopic g h) : FreelyHomotopic g.symm h.symm := by
  obtain ⟨u, rfl⟩ := e
  exact ⟨u, by simp [trans_assoc]⟩

lemma FreelyHomotopic.twice (e : FreelyHomotopic g h) :
    FreelyHomotopic (g.trans g) (h.trans h) := by
  rw [freelyHomotopic_iff] at e ⊢
  obtain ⟨u, s⟩ := e
  exact ⟨u, by rw [trans_assoc, s, ← trans_assoc, s, trans_assoc]⟩

lemma Annular.inv {U : OpenManifold 2} {x : U.X} {g : PathClass x x} (t : Annular g) :
    Annular g.symm := by
  obtain ⟨r, reg, inj, y, h, e⟩ := t
  have k : h.symm.map r = (h.map r).symm := by
    clear e; induction h using Quotient.inductionOn; rfl
  exact ⟨r, reg, inj, y, h.symm, by rw [k]; exact e.inverse⟩

lemma Annular.sq {U : OpenManifold 2} {x : U.X} {g : PathClass x x} (t : Annular g) :
    Annular (g.trans g) := by
  obtain ⟨r, reg, inj, y, h, e⟩ := t
  exact ⟨r, reg, inj, y, h.trans h, by simpa using e.twice⟩

end

abbrev loops : Loop → PathClass Bars.basepoint Bars.basepoint
  | .a => Bars.loopA
  | .b => Bars.loopB
  | .d => Bars.loopD

def annulus : Loop → Bars.AnnulusEmbedding
  | .a => Bars.generatorAnnulus false
  | .b => Bars.generatorAnnulus true
  | .d => Bars.peripheralAnnulus

lemma threads (l) : Bars.RepresentsLoop (annulus l) (loops l) := by
  cases l
  · exact Bars.representsLoop_a
  · exact Bars.representsLoop_b
  · exact Bars.representsLoop_d

lemma thread_free (l) (w : Band) :
    FreelyHomotopic (loops l) ((Bars.annularLoop w).map (annulus l).f) :=
  (freelyHomotopic_iff.mpr (threads l w)).symm

lemma loops_annular (l) : Annular (U := Bars.surfaceInterior) (loops l) :=
  ⟨(annulus l).f, (annulus l).pos.regular, (annulus l).inj, _, _,
    thread_free l 0⟩

lemma once_pos (l) :
    Skein.SweepTrace.evaluate Bars.PuncturedTorus.generator (LoopPattern.once l).word =
      loops l := by
  rw [realizeWord_loopMonomial]
  cases l <;> rfl

lemma once_neg (l) :
    Skein.SweepTrace.evaluate Bars.PuncturedTorus.generator (LoopPattern.once l false).word =
      (loops l).symm := by
  rw [realizeWord_loopMonomial]
  cases l
  · rfl
  · rfl
  · let a : BasedLoopGroup Bars.basepoint := Bars.loopA
    let b : BasedLoopGroup Bars.basepoint := Bars.loopB
    change b*a*b⁻¹*a⁻¹ = (a*b*a⁻¹*b⁻¹)⁻¹
    group

lemma once_annular (l s) :
    Annular (U := Bars.surfaceInterior) (Skein.SweepTrace.evaluate Bars.PuncturedTorus.generator
        (LoopPattern.once l s).word) := by
  cases s
  · rw [once_neg]; exact (loops_annular _).inv
  · rw [once_pos]; exact loops_annular _

abbrev loopPair : LoopGenerators where
  U := Bars.surfaceInterior
  x := Bars.basepoint
  g := Bars.PuncturedTorus.generator
  annular
    | .once l s => once_annular l s
    | .twice i s => by
      have h := (once_annular (generatorLoop i) s).sq
      rw [realizeWord_loopMonomial] at h ⊢
      cases i <;> exact h
    | .together => by
      rw [realizeWord_loopMonomial]
      exact ⟨Bars.diagonalAnnulus.f, Bars.diagonalAnnulus.pos.regular, Bars.diagonalAnnulus.inj,
        _, _, (freelyHomotopic_iff.mpr (Bars.representsLoop_c 0)).symm⟩

structure DisjointPages (M : Manifold.Collars.CollaredPiece 2) where
  embeddings : Handle → Manifold.Collars.OrientedEmbedding Bars.handlePage.toCollaredPiece.inside M.inside
  disjoint : Pairwise fun i j => Disjoint (Set.range (embeddings i).f) (Set.range (embeddings j).f)
  noncompactComponents : NoCompactInteriorComponent M

def DisjointPages.stripFamily {s : PhasedSite .lifted} (O : DisjointPages s.piece) :
    StripFamily loopPair s where
  strip i := ⟨(O.embeddings i).f, (O.embeddings i).preservesOrientation.regular, (O.embeddings i).inj⟩
  disjoint := O.disjoint
  vented := O.noncompactComponents

namespace StripFamily

variable {P : TangleCategories} {L : PhaseLift P} {s : PhasedSite .lifted}
  (G : StripFamily loopPair s) (D : SweepHypotheses L)

lemma tie_loop (a : PhasedTangle s) (i : Handle) (l : Loop) (n : ℤ) :
    (L.drop s).mapCohomology ((G.signalRow D).data a (tauX (i, l) n)).val =
      ((D.bareSweep.trace (G.strip i) a.tangle (loops l) *
        D.bareSweep.trace (G.strip i) a.tangle (loops l).symm) n).val := by
  rw [tie, bareLoopSeries, bareLoopSeries]
  change CategoryTheory.BigradedDG.Morita.CohomologyEnd.val
    ((D.bareSweep.trace (G.strip i) a.tangle (Skein.SweepTrace.evaluate
          Bars.PuncturedTorus.generator (LoopPattern.once l).word) *
    D.bareSweep.trace (G.strip i) a.tangle (Skein.SweepTrace.evaluate Bars.PuncturedTorus.generator (LoopPattern.once l false).word)) n) = _
  rw [once_pos, once_neg]

end StripFamily

section
variable {I J : Type} (e : I ≃ J)
variable {X : J → Type} {A : Type}

def reindex (s : Manifold.Collars.Decomposition (X ∘ e) A) :
    Manifold.Collars.Decomposition X A where
  inclusion := e.piCongrLeft (fun j => X j → A) s.inclusion
  union := by
    rw [← (e.sigmaCongrLeft (β := X)).bijective.of_comp_iff]
    convert s.union using 1
    · rfl
    funext ⟨i, x⟩
    change e.piCongrLeft (fun j => X j → A) s.inclusion (e i) x = _
    rw [Equiv.piCongrLeft_apply_apply]

lemma reindex_put (s : Manifold.Collars.Decomposition (X ∘ e) A) (i) :
    (reindex e s).inclusion (e i) = s.inclusion i :=
  Equiv.piCongrLeft_apply_apply ..

variable {Q : J → Manifold.Collars.CollaredPiece 2} {M : Manifold.Collars.CollaredPiece 2}

def reindex_G (s : Manifold.Collars.CollaredDecomposition (Q ∘ e) M) :
    Manifold.Collars.CollaredDecomposition Q M where
  whole := reindex e s.whole
  boundaryMap := e.piCongrLeft _ s.boundaryMap
  componentInteriorMap := e.piCongrLeft _ s.componentInteriorMap
  localDiffeo j := by
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [Equiv.piCongrLeft_apply_apply]
    exact s.localDiffeo i
  pos j := by
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [Equiv.piCongrLeft_apply_apply]
    exact s.pos i
  collar j := by
    obtain ⟨i, rfl⟩ := e.surjective j
    intro y d
    rw [Equiv.piCongrLeft_apply_apply, reindex_put]
    exact s.collar i ..
  interior_eq j := by
    obtain ⟨i, rfl⟩ := e.surjective j
    intro z
    rw [Equiv.piCongrLeft_apply_apply, reindex_put]
    exact s.interior_eq i z

lemma reindex_point (s : Manifold.Collars.CollaredDecomposition (Q ∘ e) M) (i) :
    (reindex_G e s).point (e i) = s.point i :=
  reindex_put ..

def restrictPage (s : Manifold.Collars.CollaredDecomposition Q M) (j) :
    Manifold.Collars.OrientedEmbedding (Q j).inside M.inside :=
  (s.level j).inside

lemma restrictPage_disjoint (s : Manifold.Collars.CollaredDecomposition Q M) :
    Pairwise fun i j => Disjoint (Set.range (restrictPage s i).f)
      (Set.range (restrictPage s j).f) := by
  intro i j ne
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  exact ne (s.core.tag h.symm)

lemma restrictPage_vented (s : Manifold.Collars.CollaredDecomposition Q M)
    (h : ∀ j, NoCompactInteriorComponent (Q j)) :
    NoCompactInteriorComponent M :=
  NoCompactInteriorComponent.via_cover (restrictPage s) (restrictPage_disjoint s)
    (fun x => s.core.cover x) h

end

abbrev pageInterior (j : Bars.BarIndex) : Manifold.Collars.CollaredPiece 2 :=
  (Bars.prisms j).page.toCollaredPiece

lemma noncompactComponents_handle : NoCompactInteriorComponent Bars.handlePage.toCollaredPiece := by
  have : PathConnectedSpace Bars.handlePage.toCollaredPiece.X :=
    inferInstanceAs (PathConnectedSpace Bars.Handle.PageSpace)
  exact NoCompactInteriorComponent.connected (1, (), 1)

lemma noncompactComponents_pageInterior (j) : NoCompactInteriorComponent (pageInterior j) := by
  rcases j with i|⟨⟩
  · exact noncompactComponents_handle
  have : PathConnectedSpace (pageInterior (.inr ())).X := Seams.vertex_conn 6
  exact NoCompactInteriorComponent.connected ((Seams.boundaryCharts 6).chart
      (Bars.leftCableLeg (0 : Fin 2)) (1, 1))

def disjointPageFamily {M} (s : Manifold.Collars.CollaredDecomposition pageInterior M) :
    DisjointPages M where
  embeddings i := restrictPage s (.inl i)
  disjoint := fun _ _ ne => restrictPage_disjoint s (fun h => ne (Sum.inl.inj h))
  noncompactComponents := restrictPage_vented s noncompactComponents_pageInterior

end Width.PageSeries

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.PageSeries
open Sweep Decomposition Skein.EnhancedSewing Skein.SweepTrace Manifold.Gluing Manifold.Cutting
  OAI.Algebra.BigradedComplex

variable {P : TangleCategories} {L : PhaseLift P} {b : OpenManifold 2}
  {E : Manifold.Collars.OrientedBody b}
    (sits : Manifold.Collars.CollaredDecomposition pageInterior ⟨_, E⟩) (D : SweepHypotheses L)

abbrev PageRowsAtEnds (R : PhasedCategories) (E : Manifold.Collars.OrientedBody b) :=
  ∀ p : PhasedPoints .lifted b, PageDenominators (R.C (endAt E p))

def pageRowsOfStrips (D : SweepHypotheses L) (G : ∀ p : PhasedPoints .lifted b,
      StripFamily loopPair (endAt E p)) :
    PageRowsAtEnds L.phased E := fun p => (G p).signalRow D

def stripFamilies (sits : Manifold.Collars.CollaredDecomposition pageInterior ⟨_, E⟩) :
    ∀ p : PhasedPoints .lifted b, StripFamily loopPair (endAt E p) :=
  fun _ => (disjointPageFamily sits).stripFamily

abbrev pageRows : PageRowsAtEnds L.phased E :=
  pageRowsOfStrips D (stripFamilies sits)

end Width.PageSeries

end

end OAI.Geometry.ExoticSphere
