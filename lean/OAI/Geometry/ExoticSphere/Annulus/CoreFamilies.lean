import OAI.Geometry.ExoticSphere.PageResolution.AnnularGenerators
import OAI.Geometry.Skein.EnhancedSewing.SupportedOperations
import OAI.Geometry.Skein.SolidTorus.ParallelWords

/-!
Specialize the matrix evaluation of framed configurations to straight cores and identify stacking
with binary disk placement.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.ParallelCores.CoreFamily
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Manifold.Gluing
open Holonomy.DiskModelReader (forgetPhase realizesWord_forget)
open Set Function Decomposition Skein.EnhancedSewing AnnularWords Holonomy Pages.PlanarCurves
  MixedDiagrams

variable {R : PhasedCategories} {h : PhaseMode}

def marks (n : ℕ) (i : Fin n) : Band :=
  ⟨(i.val : ℝ) / n, by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    constructor
    · exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity)
    · rw [div_lt_one hn]
      exact_mod_cast i.isLt⟩

lemma rising (n : ℕ) : StrictMono (marks n) := by
  intro i j ij
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact (div_lt_div_iff_of_pos_right hn).mpr (by exact_mod_cast (Fin.mk_lt_mk.mp ij))

variable (g : FramedDiagrams)

def family (h : PhaseMode) : WordRealization h models.annulus :=
  ⟨fun x => (Skein.SolidTorus.rows_exist g x _ (rising _)).choose⟩

lemma rows (x : Word h) :
    ParallelCircles x.toSigns (marks x.n) ((family g h).obj x).tangle.w := by
  unfold WordRealization.obj
  split
  · rename_i e
    have bot (i : Fin x.n) : False := (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) e
    refine ⟨rising _, ?_, fun i => (bot i).elim⟩
    ext p
    exact ⟨fun hp => (hp rfl).elim, fun ⟨i, _⟩ => (bot i).elim⟩
  · exact (Skein.SolidTorus.rows_exist g x _ (rising _)).choose_spec

lemma straight (h : PhaseMode) : HasStraightRows models (family g h) :=
  (straight_iff _).mpr fun x => ⟨_, rows g x⟩

lemma family_forget (x : Word .lifted) :
    ((family g .lifted).obj x).forget = (family g .bare).obj x.erase :=
  PhasedTangle.ext (Skein.SolidTorus.rows_unique (rows g x) (rows g x.erase))
    (((family g .bare).obj x.erase).compatiblePhase.bare_eq_one rfl).symm

def spots (x : Word h) (i : Fin x.n) : disk.surface.X :=
  (0, marks x.n i)

lemma seed (x : Word h) : RealizesWord disk x (spots x) ((family g h).obj x) :=
  Skein.SolidTorus.rows_pearls (rows g x)

def doubled (x y : Word h) : Fin (x.append y).n → disk.surface.X :=
  Fin.append (below ∘ spots x) (above ∘ spots y)

lemma stack (R : PhasedCategories) (b : CylinderOps) (x y : Word h) :
    RealizesWord disk (x.append y) (doubled x y)
      ((stackingOperation b models.annulus h).obj ((family g h).obj x) ((family g h).obj y)) := by
  rw [pair_disk R]
  exact (seed g x).join (seed g y) diskPair R

section
variable {A : ProductChart} {r : StrandRepresentation A R h}

lemma tensorCompatible_unary (ir : r.TensorCompatible) (e : DirectEmbedding A A) {op}
    (eq : op = e.unaryOperation R h)
    (a b : FramedWord h A) (f)
    (pa : RealizesWord A a.word (e.base ∘ a.points) (op.obj a.boundaryLabel))
    (pb : RealizesWord A b.word (e.base ∘ b.points) (op.obj b.boundaryLabel)) :
    r.matrix pa pb ((R.one op).mapCohomology f) = r.matrix a.realizesWord b.realizesWord f := by
  subst op
  exact ir.unary e a b f pa pb

lemma tensorCompatible_binary (ir : r.TensorCompatible) (e : SplitDirectEmbedding A A A) {op} (eq : op = e.two R h)
    (a b l n : FramedWord h A) (f g)
    (pa : RealizesWord A (a.word.append l.word) (Fin.append (e.l.base ∘ a.points)
          (e.r.base ∘ l.points))
      (op.obj a.boundaryLabel l.boundaryLabel))
    (pb : RealizesWord A (b.word.append n.word) (Fin.append (e.l.base ∘ b.points)
          (e.r.base ∘ n.points))
      (op.obj b.boundaryLabel n.boundaryLabel)) (i j k d) :
    r.matrix pa pb ((R.binaryOp op).mapCohomology₂ f g) (Fin.append i k) (Fin.append j d) =
      r.matrix a.realizesWord b.realizesWord f i j * r.matrix l.realizesWord n.realizesWord g k
        d := by
  subst op
  exact ir.binary e a b l n f g pa pb i j k d

end

section
variable (r : StrandRepresentation disk R h)

def matrixReadout : Representation id (S := SurfaceCategory R h models.annulus) (family g h).obj :=
  r.reindex (fun x => (seed g x).framedWord)

variable {x : Word h} {p q : Fin x.n → disk.surface.X} {a b : PhasedTangle (nil h disk.cylinder)}

lemma wrap_left (P : RealizesWord disk x p a) (Q : RealizesWord disk x q b)
    {u : (disk.SurfaceCategory R h).cohomology a b} {v : (disk.SurfaceCategory R h).cohomology b a}
    (gu : Morita.Homogeneous 0 u) (gv : Morita.Homogeneous 0 v)
    (eu : r.matrix P Q u = 1) (ev : r.matrix Q P v = 1) :
    v ⋄ u = (disk.SurfaceCategory R h).one a := by
  have m0 : Morita.Homogeneous 0 (v ⋄ u) := by simpa only [add_zero] using gv.mul gu
  refine r.ext_elem (i := P.framedWord) (j := P.framedWord) m0
    (Morita.IndexedCategory.one_degree _ _) ?_
  change r.matrix P P _ = r.matrix P P _
  rw [r.zoom_mul P Q P, eu, ev, Matrix.one_mul, r.zoom_one]

lemma wrap (P : RealizesWord disk x p a) (Q : RealizesWord disk x q b) :
    ∃ i : (disk.SurfaceCategory R h).Iso a b,
      r.matrix P Q i.val = 1 ∧ r.matrix Q P i.inv = 1 := by
  have i : Intertwines x x 1 := fun _ => by rw [Matrix.one_mul, Matrix.mul_one]
  obtain ⟨u, gu, eu⟩ := (r.range P.framedWord Q.framedWord _).mp i
  obtain ⟨v, gv, ev⟩ := (r.range Q.framedWord P.framedWord _).mp i
  exact ⟨⟨u, gu, v, gv, wrap_left r Q P gv gu ev eu, wrap_left r P Q gu gv eu ev⟩, eu, ev⟩

end

section
variable (b : CylinderOps) (r : StrandRepresentation disk R h)

def fuse : TensorIso R b (family g h) where
  app x y := (wrap r (stack g R b x y) (seed g (x.append y))).choose

lemma fuse_read (x y : Word h) :
    r.matrix (stack g R b x y) (seed g (x.append y)) ((fuse g b r).app x y).val = 1 :=
  (wrap r (stack g R b x y) (seed g (x.append y))).choose_spec.1

lemma fuse_read_inv (x y : Word h) :
    r.matrix (seed g (x.append y)) (stack g R b x y) ((fuse g b r).app x y).inv = 1 :=
  (wrap r (stack g R b x y) (seed g (x.append y))).choose_spec.2

lemma together (ir : r.TensorCompatible) :
    (matrixReadout g r).TensorCompatible (fuse g b r) := by
  intro x x' y y' u v i j k l
  change r.matrix (seed g (x.append y)) (seed g (x'.append y')) ((fuse g b r).tensorHom u v) _ _ = _
  unfold TensorIso.tensorHom
  erw [r.zoom_mul _ (stack g R b x' y'), r.zoom_mul _ (stack g R b x y),
    fuse_read, fuse_read_inv, Matrix.one_mul, Matrix.mul_one]
  exact tensorCompatible_binary ir diskPair (pair_disk R b h)
    (seed g x).framedWord (seed g x').framedWord (seed g y).framedWord (seed g y').framedWord u v
    (stack g R b x y) (stack g R b x' y') i j k l

end

section
variable {H : Morita.PerfectHulls} {F : Skein.TangleOperad.PerfectAction H R} {b : CylinderOps}
  {d : PhaseErasure R}
variable (w : PageResolution.AnnularGeneration F d b)

include w
lemma generate (r : StrandRepresentation disk R h) :
    (SurfaceCategory R h models.annulus).Generates (family g h).obj := by
  cases h
  · exact w.bare _ (straight g _) (fuse g b r) (matrixReadout g r)
  · exact w.lit _ (straight g _)

omit w
variable {m : WireTransport R h} (z : RespectsMotion disk m)
  (ir : z.toStrandRepresentation.TensorCompatible)

def core : AnnularModelAt R b models h :=
  (matrixReadout g z.toStrandRepresentation).annularModel (fuse g b z.toStrandRepresentation)
    (straight g _)
    (together g b z.toStrandRepresentation ir) (generate g w z.toStrandRepresentation)

def read : DiskModelReader m (core g w z ir) where
  toRespectsMotion := z
  tensorCompatible := ir
  points := spots
  middle _ _ := rfl
  rises _ := rising _
  realizesWord := seed g
  seed_zoom _ _ _ := rfl
  stack := stack g R b
  fuse := fuse_read g b z.toStrandRepresentation

end

section
variable {A : ProductChart}
variable {x y : Word .lifted} {p : Fin x.n → A.surface.X} {q : Fin y.n → A.surface.X}
variable {a b : PhasedTangle (nil .lifted A.cylinder)}

section
variable (d : PhaseErasure R) (ff : (d.forgetPhase (nil .lifted A.cylinder)).FullyFaithful)
    (r : StrandRepresentation A R .bare)

def liftReadout : StrandRepresentation A R .lifted where
  toRepresentation := Representation.color <|
    Representation.ofOp FramedWord.boundaryLabel (d.erase (nil .lifted A.cylinder)) (fun _ _ => ff _ _)
      (r.reindex forgetPhase)

lemma liftReadout_zoom (P : RealizesWord A x p a) (Q : RealizesWord A y q b) (f) :
    (liftReadout d ff r).matrix P Q f = r.matrix (realizesWord_forget P) (realizesWord_forget Q)
      ((d.forgetPhase (nil .lifted A.cylinder)).mapCohomology (i := a) (i' := b) f) :=
  rfl

variable {m : ∀ h, WireTransport R h}

def liftCompatibility (dr : TransportErasure m d) (z : RespectsMotion A (m .bare)) :
    RespectsMotion A (m .lifted) where
  toStrandRepresentation := liftReadout d ff z.toStrandRepresentation
  motion P cp hx := by
    rw [liftReadout_zoom, dr _ hx hx.forget]
    exact z.motion (fun i => realizesWord_forget (P i)) cp hx.forget
  permutation P Q e pq i j := by
    rw [liftReadout_zoom, Morita.QuasiFunctor.mapCohomology_one]
    exact z.permutation (realizesWord_forget P) (realizesWord_forget Q) e pq i j

end

lemma forget_uno (R : PhasedCategories) (e : DirectEmbedding A A) :
    (e.unaryOperation R .lifted).forget = e.unaryOperation R .bare := by
  obtain ⟨l, ld⟩ := R.emptyBoundaryOps.unary_supported .lifted _ _ e.toCylinderPlacement
  obtain ⟨b, bd⟩ := R.emptyBoundaryOps.unary_supported .bare _ _ e.toCylinderPlacement
  exact UnaryOp.forget_eq ld bd (congrArg Manifold.Collars.OrientedEmbedding.f (l.trans b.symm))

lemma forget_two (R : PhasedCategories) (e : SplitDirectEmbedding A A A) :
    (e.two R .lifted).forget = e.two R .bare := by
  obtain ⟨ll, lr, ld⟩ := R.emptyBoundaryOps.binary_supported .lifted _ _ _ e.toCylinderPlacement
  obtain ⟨bl, br, bd⟩ := R.emptyBoundaryOps.binary_supported .bare _ _ _ e.toCylinderPlacement
  exact BinaryOp.forget_eq ld bd (congrArg Manifold.Collars.OrientedEmbedding.f (ll.trans bl.symm))
    (congrArg Manifold.Collars.OrientedEmbedding.f (lr.trans br.symm))

variable {T : TangleCategories} {L : PhaseLift T} {d : PhaseErasure L.phased}
    (ff : (d.forgetPhase (nil .lifted A.cylinder)).FullyFaithful)

lemma tensorCompatible_liftReadout (tr : d.Traces L) {r : StrandRepresentation A L.phased .bare}
    (ir : r.TensorCompatible) :
    (liftReadout d ff r).TensorCompatible where
  unary e x y f pa pb := by
    rw [liftReadout_zoom, liftReadout_zoom, tr.erase_one]
    exact tensorCompatible_unary ir e (forget_uno _ _) (forgetPhase x) (forgetPhase y) _ (realizesWord_forget pa)
      (realizesWord_forget pb)
  binary e x y l n f g pa pb i j k z := by
    rw [liftReadout_zoom, liftReadout_zoom, liftReadout_zoom, Morita.QuasiFunctor.mapCohomology₂]
    erw [tr.erase_binaryOp (e.two L.phased .lifted) f g]
    exact tensorCompatible_binary ir e (forget_two _ _) (forgetPhase x) (forgetPhase y) (forgetPhase l)
      (forgetPhase n)
      _ _ (realizesWord_forget pa) (realizesWord_forget pb) i j k z

variable {m : ∀ h, WireTransport L.phased h}

def compatibleReadout (tr : d.Traces L) (dr : TransportErasure m d)
    (rg : {z : RespectsMotion A (m .bare) // z.toStrandRepresentation.TensorCompatible})
      (h : PhaseMode) :
    {z : RespectsMotion A (m h) // z.toStrandRepresentation.TensorCompatible} :=
  match h with
  | .bare => rg
  | .lifted => ⟨liftCompatibility d ff dr rg.val, tensorCompatible_liftReadout ff tr rg.property⟩

end

variable {T : TangleCategories} {L : PhaseLift T} {d : PhaseErasure L.phased}
    {m : ∀ h, WireTransport L.phased h}

variable {b : CylinderOps} {H : Morita.PerfectHulls}
  {F : Skein.TangleOperad.PerfectAction H L.phased}
    (w : PageResolution.AnnularGeneration F d b)
    (tr : d.Traces L) (dr : TransportErasure m d)
    (rg : {z : RespectsMotion disk (m .bare) // z.toStrandRepresentation.TensorCompatible})

def cores (h : PhaseMode) : AnnularModelAt L.phased b models h :=
  let z := compatibleReadout w.erase_fullyFaithful tr dr rg h
  core g w z.val z.property

def readings (h : PhaseMode) : DiskModelReader (m h) (cores g w tr dr rg h) :=
  let z := compatibleReadout w.erase_fullyFaithful tr dr rg h
  read g w z.val z.property

theorem compatibleWithErasure : DiskModelReader.CompatibleErasure d (readings g w tr dr rg) where
  ff := w.erase_fullyFaithful
  forget_labels := family_forget g
  pts _ := rfl
  forget_matrix P Q f := liftReadout_zoom d w.erase_fullyFaithful rg.val.toStrandRepresentation P Q f

end Annulus.ParallelCores.CoreFamily

end

end OAI.Geometry.ExoticSphere
