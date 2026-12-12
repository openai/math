import OAI.Geometry.Skein.Lee.DiagramExchange
import OAI.Geometry.Skein.MovieEvaluation
import OAI.Geometry.Skein.Projection.PuncturedSurface

/-!
Choose representatives for rim links and verify the grading, permutation, substitution and
reparametrization laws for ball evaluation.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

lemma ReparametrizationMap.ends {A B : ParametrizedCone} {p : ClosedMap}
    (h : ReparametrizationMap A B p) :
  p.source = closedWord A.link.curve ∧ p.target = closedWord B.link.curve := by
 have m := h.2.ends
 simpa only [List.map_cons, List.map_nil, concatenatedWord, Word.cat_nil] using m

namespace BallEvaluation
open InputBall

abbrev inputWord (l : List InputBall) : ClosedWord := concatenatedWord (l.map genericLink)

lemma inputWord_append(l r) : inputWord (l++r) = (inputWord l).cat (inputWord r) := by
 rw[inputWord, List.map_append, concatenatedWord_append]

inductive InputChanges : List InputBall→List InputBall→ClosedMap→Prop
 | nil: InputChanges [] [] (.identity (inputWord []))
 | cons {i j x y l r}:
    InputChange x y i → InputChanges l r j → InputChanges (x::l) (y::r) (i.horizontalComp j)

namespace InputChanges
variable {l r t : List InputBall} {i j : ClosedMap} {d : ConePresentation} {S : FramedSheet}

lemma ends(h : InputChanges l r i) : i.source = inputWord r ∧ i.target = inputWord l := by
 induction h with
 | nil=>exact ⟨rfl,rfl⟩
 | cons w _ ih=> exact ⟨congrArg₂ Word.cat w.reparametrizationMap.ends.1 ih.1,
     congrArg₂ Word.cat w.reparametrizationMap.ends.2 ih.2⟩

theorem pref(h : InputChanges l r i) (m : ValidSheet d (t++l) S) (q : RepresentsMap d (t++l) S j) :
   ValidSheet d (t++r) S ∧ RepresentsMap d (t++r) S
     (((MovieMap.identity (inputWord t)).horizontalComp i).vcomp j) := by
 induction h generalizing t j with
 | nil=>
    refine ⟨m, ?_⟩;rw [MovieMap.horizontal_identity, ←inputWord_append,
       show inputWord (t++[]) = j.source from q.ends.1.symm, MovieMap.identity_comp];exact q
 | @cons a b x y l r u h ih=>
   obtain ⟨v, w⟩ := RepresentsMap.inputChange m q u
   have e(s) : t++y::s=t++[y]++s:=by simp
   obtain ⟨i, k⟩ := ih (t := t++[y]) ((e l) ▸ v) (show RepresentsMap _ _ _ _ from (e l) ▸ w)
   rw[←e r] at i k
   unfold insertMap at k
   rw [inputWord_append, ←MovieMap.horizontal_identity, MovieMap.horizontal_assoc] at k
   have t0 : inputWord [y] = a.source := (Word.cat_nil ..).trans u.reparametrizationMap.ends.1.symm
   rw[t0] at k
   change RepresentsMap _ _ _ (((MovieMap.identity _).horizontalComp
         ((MovieMap.identity a.source).horizontalComp b)).vcomp
      (((MovieMap.identity (inputWord t)).horizontalComp (a.horizontalComp (.identity (inputWord l)))).vcomp j)) at k

   rw [←MovieMap.assoc] at k
   · rw [←h.ends.2, MovieMap.interchange rfl (rfl : a.source.cat b.target = _),
       MovieMap.interchange rfl (rfl : b.target = _), MovieMap.identity_comp a, MovieMap.identity_comp (.identity (inputWord t)), MovieMap.comp_identity] at k
     exact ⟨i, k⟩
   · exact congrArg₂ Word.cat rfl (congrArg₂ Word.cat rfl h.ends.2)
   exact (congrArg₂ Word.cat (rfl : inputWord t = _)
       (congrArg₂ Word.cat u.reparametrizationMap.ends.2 (rfl : inputWord l = _))).trans
          ((inputWord_append t (x::l)).symm.trans q.ends.1.symm)

theorem earns(h : InputChanges l r i) (m : ValidSheet d l S) (q : RepresentsMap d l S j) :
  ValidSheet d r S ∧ RepresentsMap d r S (i.vcomp j) := by
 have w := pref (t := []) h m q
 erw[MovieMap.left] at w
 exact w

end InputChanges

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open InputBall

open ExteriorCone
variable {t : List Projection.EmbeddedBall} {B Y : ParametrizedCone} {W : FramedSurface}
  {j i : ClosedMap}

lemma BallPresentation.change_output (a : Projection.BallPresentation t B W)
    (e : B.surface = Y.surface) :
    Projection.BallPresentation t Y W :=
  {a with outputCone := e ▸ a.outputCone}

lemma ExteriorCone.postcompose (a : Projection.BallPresentation t B W) (h : Hidden t B W)
    (m : SurfaceMap (t.map EmbeddedBall.coneChart) B.toConeChart W j)(u :
        ReparametrizationMap B Y i) :
    SurfaceMap (t.map EmbeddedBall.coneChart) Y.toConeChart W (j.vcomp i) := by

 let g := standardBall B
 have z :
     (t.map EmbeddedBall.coneChart).map (ConeChart.pushforward g.smoothInvertible) =
       t.map EmbeddedBall.coneChart := by
    have e : ConeChart.pushforward g.smoothInvertible = id := by
       funext x; cases x; dsimp [g, standardBall, ConeChart.pushforward, id];simp
    rw [e, List.map_id]
 let n := standardBall_presentation _ _ u.1
 have k := (BallPresentation.change_output a u.1).conicalSurface
 have r := substitute (l := []) (G := g) (r := []) n (i := i) (j := j)
    (by simpa only [g, List.nil_append, List.map_cons, List.map_nil, standardBall_chart] using u.2) h m
    (W := W) (by simpa only [List.map_nil, List.nil_append, z, List.append_nil]) (fun _ _ => PullsBackAt.refl ..)
    (fun x b => (u.1 ▸ ((h.tops _ b).self_of_nhds.symm)))
 simp only [List.map_nil, List.nil_append, z, List.append_nil, insertMap] at r
 erw [MovieMap.left, MovieMap.right] at r;exact r

lemma RepresentsMap.postcompose {d b : ConePresentation} {l S} (a : ValidSheet d l S)
    (h : RepresentsMap d l S i)
    (u : ReparametrizationMap d.toParametrizedCone b.toParametrizedCone j) :
    RepresentsMap b l S (i.vcomp j) := by
 obtain ⟨_, x, n⟩ := h
 exact ⟨_, x, ExteriorCone.postcompose (a.ballPresentation x).1 (a.ballPresentation x).2 n u⟩

lemma reparametrization_comp {A} (h : ReparametrizationMap A B j) (u : ReparametrizationMap B Y i) :
    ReparametrizationMap A Y (j.vcomp i) := by
 have p := standardBall_presentation _ _ h.1
 have z : Hidden [standardBall A] B B.surface :=
   ⟨fun _ _ => Eventually.of_forall fun _ => FramedSurface.AgreeAt.refl ..,
   fun g v => (List.mem_singleton.mp v).symm ▸
       (show euclideanRadius (standardBall A).center ≤ 1 from euclideanRadius.zero.le.trans zero_le_one)⟩
 refine ⟨h.1.trans u.1, ?_⟩
 rw [←u.1]
 have w := ExteriorCone.postcompose p z (j := j) (by simpa [standardBall_chart] using h.2) u
 simpa [standardBall_chart] using w

def HasRightInverse(j : ClosedMap) : Prop :=
  ∃i : ClosedMap, i.source = j.target ∧ i.target = j.source ∧ (i.vcomp j).Homotopic
    (MovieMap.identity j.target)

lemma hasRightInverse(h : ReparametrizationMap B Y j) : HasRightInverse j := by
 obtain ⟨i, k⟩ := exists_reparametrizationMap _ _ h.1.symm
 refine ⟨i, k.ends.1.trans h.ends.2.symm, k.ends.2.trans h.ends.1.symm, ?_⟩
 rw[h.ends.2]
 exact (reparametrization_comp k h).2.unique (identity_surfaceMap _)

lemma HasRightInverse.id(a : Projection.ClosedWord) : HasRightInverse (.identity a) := by
 exact ⟨.identity a, rfl, rfl, by rw [MovieMap.identity_comp (.identity a)]⟩

lemma HasRightInverse.row(h : HasRightInverse i) (k : HasRightInverse j) :
    HasRightInverse (i.horizontalComp j) := by
 obtain ⟨x, a, m, p⟩ := h; obtain ⟨y, b, n, q⟩ := k
 refine ⟨x.horizontalComp y, congrArg₂ Word.cat a b, congrArg₂ Word.cat m n, ?_⟩
 rw [MovieMap.interchange m n]
 exact MovieMap.horizontal_identity .. ▸ MovieMap.congr p q

lemma HasRightInverse.comp(e : i.target = j.source) (h : HasRightInverse i)
    (k : HasRightInverse j) :
  HasRightInverse (i.vcomp j) := by
 obtain ⟨x, a, b, p⟩ := h;obtain ⟨y, m, n, q⟩ := k
 have r := n.trans e.symm
 refine ⟨y.vcomp x, m, b, ?_⟩

 rw[MovieMap.assoc _ _ _ (r.trans a.symm) (show x.target = (i.vcomp j).source from b),
     ←MovieMap.assoc _ _ _ b e]
 have c := p.vertical (.refl j) e
 rw[e, MovieMap.identity_comp] at c
 exact ((MovieMap.Homotopic.refl y).vertical c (r.trans a.symm)).trans q

lemma InputChanges.hasRightInverse {l r} (h : InputChanges l r i) : HasRightInverse i := by
 induction h with
 | nil=>exact .id _
 | cons v _ h=>exact (BallEvaluation.hasRightInverse v.reparametrizationMap).row h

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open MovieEvaluation
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open InputBall

structure PresentsLink(K : FramedLink) extends ParametrizedCone where
  surface_eq : surface = coordinateSurface K.cone

def PresentsLink.conePresentation{K} (p : PresentsLink K) : ConePresentation :=
  ⟨p.toParametrizedCone, K, p.surface_eq⟩

/-- On every framed `FramedLink`, choose normalization/diagram and actual circle/dot chain basis. -/
structure EvaluationData where
 presentation : ∀K : FramedLink, PresentsLink K
 linkHomology : ComplexFamily
 representative : ∀K, ClosedTangles.RealizedComplex (chainFamily linkHomology K)
 word_eq : ∀K, (representative K).word = closedWord (presentation K).link.curve
 framing_eq : ∀K, (representative K).realization.shift = (presentation K).link.curve.framingNumber

namespace EvaluationData

def canonical(K : FramedLink) : PresentsLink K :=
 let d := (exists_conePresentation K).choose
 ⟨d.toParametrizedCone, d.surface_eq.trans
     (by rw[show d.rimLink = K from (exists_conePresentation K).choose_spec])⟩

variable (k : EvaluationData)

def conePresentation (K : FramedLink) : ConePresentation := (k.presentation K).conePresentation

def inputBall (K : FramedLink) (p : Port) : InputBall := ⟨p, k.conePresentation K⟩

def inputBalls(l : List FramedLink) (p : List Port) : List InputBall := List.zipWith k.inputBall l p

lemma inputBalls_ofFn {n : ℕ} (b : Fin n→FramedLink) (v : Fin n→Port) :
 k.inputBalls (List.ofFn b) (List.ofFn v) = List.ofFn fun i => k.inputBall (b i) (v i) := by
 induction n with
 | zero=> simp [inputBalls]
 | succ n ih=>
   simp only[List.ofFn_succ]
   exact congrArg (List.cons _) (ih ..)

variable {l r : List FramedLink} {a b : List Port}

theorem inputBalls_append (h : a.length = l.length) (b : List Port) (r : List FramedLink) :
 k.inputBalls (l++r) (a++b) = k.inputBalls l a++k.inputBalls r b := by
 induction l generalizing a with
 | nil=>cases a;exact rfl; simp at h
 | cons i l ih=>
    cases a
    · simp at h
    exact congrArg (List.cons _) (ih (by simpa using h))

@[simp]lemma inputBalls_cons (i t):
 k.inputBalls (i::l) (t::a) = (k.inputBall i t)::k.inputBalls l a := rfl

def inputRepresentatives(l : List FramedLink) :
    ClosedTangles.RealizedComplex (tensorList (chainFamily k.linkHomology) l) :=
  realizeList _ k.representative l

lemma inputRepresentatives_spec (h : a.length = l.length) :
 (k.inputRepresentatives l).word = inputWord (k.inputBalls l a) ∧
 (k.inputRepresentatives l).realization.shift = totalFraming
   ((k.inputBalls l a).map InputBall.genericLink) ∧
 (k.inputBalls l a).map port = a := by
 induction l generalizing a with
 | nil=> cases a;exact ⟨rfl,rfl,rfl⟩; simp at h
 | cons i l ih=>
   cases a with
   | nil=>simp at h
   | cons p r =>
     obtain ⟨u, v, w⟩ := ih (a := r) (by simpa using h)

     refine ⟨congrArg₂ Word.cat (k.word_eq i) u, ?_, congrArg (List.cons _) w⟩
     simp only [inputBalls_cons, List.map_cons, totalFraming, List.sum_cons]
     exact congrArg₂ HAdd.hAdd (k.framing_eq i) v

variable {K L : FramedLink}

theorem length (c : MovieEvaluation.OrderedDiagram K l) : c.balls.length = l.length := by
 obtain ⟨p, s, _, _, _, rfl, rfl, rfl⟩ := c
 simp

open EulerShift

lemma interiors_eq (c : MovieEvaluation.OrderedDiagram K l) :
    interiors (k.inputBalls l c.balls)=⋃u ∈ c.balls, u.inside := by
 conv_rhs => rw [←(k.inputRepresentatives_spec (length c)).2.2]
 ext; simp[interiors]

lemma puncturedSheet_eq {n : ℕ} {l : Fin n→FramedLink} (D : BallDiagram l K) :
  puncturedSheet (k.inputBalls (List.ofFn l) (List.ofFn D.ball)) D.surface = ballSurface D := by

 unfold puncturedSheet
 rw [show interiors (k.inputBalls _ _) = D.ballInteriors from ?_]
 · rfl
 refine (k.interiors_eq (toDiagram D)).trans ?_
 change (⋃u ∈ List.ofFn D.ball, u.inside) = _
 ext; simp[PuncturedSurface.ballInteriors]

lemma validSheet(c : MovieEvaluation.OrderedDiagram K l) :
 ValidSheet (k.conePresentation K) (k.inputBalls l c.balls) c.surface := by
 obtain ⟨p, s, _, _, D, rfl, rfl, rfl⟩ := c
 dsimp only
 apply ValidSheet.holds
 · rw[k.inputBalls_ofFn]; intro x m; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
   exact Collar.ok (D.center_not_mem _) (D.collar _)
 · rw[k.inputBalls_ofFn]; intro x m; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
   exact D.interior _
 · rw[k.inputBalls_ofFn]
   exact List.pairwise_ofFn.mpr (fun _ _ z => D.disjoint_balls z.ne)
 · exact D.outer_collar
 exact Eq.mpr (congrArg IsCompact (k.puncturedSheet_eq D)) D.compact_exterior

end EvaluationData

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open MovieEvaluation
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open InputBall

namespace EvaluationData
variable (k : EvaluationData) {K L : FramedLink} {l : List FramedLink}

def RepresentsSheetMap(c : MovieEvaluation.OrderedDiagram K l)
  (m : Khovanov.Operation (tensorList (chainFamily k.linkHomology) l)
      (chainFamily k.linkHomology K)) : Prop :=
  ∃j, RepresentsMap (k.conePresentation K) (k.inputBalls l c.balls) c.surface j ∧
    Realizes (k.inputRepresentatives l) (k.representative K) m j

lemma exists_sheetMap(c : MovieEvaluation.OrderedDiagram K l) : ∃m, k.RepresentsSheetMap c m := by
 obtain ⟨_, y⟩ := (k.validSheet c).exists_map
 obtain ⟨_, u⟩ :=
   Realizes.exists_realization _ _ (y.ends.1.trans (k.inputRepresentatives_spec (length c)).1.symm)
    (y.ends.2.trans (k.word_eq _).symm)
 exact ⟨_, _, y, u⟩

lemma extendsPositively {f : LinkEquiv K L} (The : MovieEvaluation.RealizableReparam f) :
    BallEvaluation.ExtendsPositively f := by
  obtain ⟨_, _, u⟩ := The;exact extends_radial_lift u

def RepresentsRimMap(f : LinkEquiv K L) (u : BallEvaluation.ExtendsPositively f)
    (m : Khovanov.Operation (chainFamily k.linkHomology K) (chainFamily k.linkHomology L)) : Prop :=
 ∃j, ReparametrizationMap (transportCone (k.conePresentation K) f u).toParametrizedCone
   (k.conePresentation L).toParametrizedCone j ∧
   Realizes (k.representative K) (k.representative L) m j

lemma exists_rimMap(f : LinkEquiv K L) (u : BallEvaluation.ExtendsPositively f) :
    ∃m, k.RepresentsRimMap f u m := by
 obtain ⟨_, y⟩ :=
   exists_reparametrizationMap (transportCone (k.conePresentation K) f u).toParametrizedCone
     (k.conePresentation L).toParametrizedCone
     (k.conePresentation L).surface_eq.symm
 obtain ⟨_, s⟩ := Realizes.exists_realization _ _ (y.ends.1.trans (k.word_eq _).symm)
      (y.ends.2.trans (k.word_eq _).symm)
 exact ⟨_, _, y, s⟩

def evaluation : MovieMaps k.linkHomology where
 ball c := (k.exists_sheetMap c).choose
 reparam f u := (k.exists_rimMap f (extendsPositively u)).choose

theorem sheetMap_spec(c : MovieEvaluation.OrderedDiagram K l) :
 k.RepresentsSheetMap c (k.evaluation.ball c) := (k.exists_sheetMap c).choose_spec

theorem rimMap_spec(f : LinkEquiv K L) (h : MovieEvaluation.RealizableReparam f) :
 k.RepresentsRimMap f (extendsPositively h) (k.evaluation.reparam f h) :=
   (k.exists_rimMap f (extendsPositively h)).choose_spec

variable {k}
open EulerShift

lemma RepresentsSheetMap.merge{c : MovieEvaluation.OrderedDiagram K l} {m n}
    (h : k.RepresentsSheetMap c m) (i : k.RepresentsSheetMap c n) :
    Operation.Homotopic m n := by
 obtain ⟨_, a, b⟩ := h;obtain ⟨_, u, v⟩ := i
 exact b.homotopic v (a.unique (k.validSheet c) u)

lemma RepresentsSheetMap.degree_eq_neg_euler {c : MovieEvaluation.OrderedDiagram K l} {m}
    (h : k.RepresentsSheetMap c m) :
 m.deg = - Topology.AlexanderSpanier.χ (puncturedSheet (k.inputBalls l c.balls) c.surface) := by
 obtain ⟨_, u, n⟩ := h
 have e :
     totalFraming ((k.inputBalls l c.balls).map InputBall.genericLink) =
       (k.presentation K).link.curve.framingNumber := by
   obtain ⟨_, i, v⟩ := u
   exact (congrArg totalFraming i.keys.symm).trans v.framing_sum
 rw[n.degree, k.framing_eq K, (k.inputRepresentatives_spec (length c)).2.1, e,
     (u.eulerCount (k.validSheet c)).euler_eq]
 abel

lemma RepresentsRimMap.merge {f : LinkEquiv K L} {u m n} (r : k.RepresentsRimMap f u m)
    (s : k.RepresentsRimMap f u n) :
   m.Homotopic n := by
 obtain ⟨_, a, b⟩ := r;obtain ⟨_, u, v⟩ := s
 exact b.homotopic v (a.2.unique u.2)

lemma RepresentsRimMap.degree_eq_zero {f : LinkEquiv K L} {u m} (r : k.RepresentsRimMap f u m) :
    m.deg = 0 := by
 obtain ⟨_, a, b⟩ := r
 have e :
     (k.presentation K).link.curve.framingNumber = (k.presentation L).link.curve.framingNumber := by
    have v := a.2.framing_sum
    simp only [totalFraming, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at v;exact v
 rw[b.degree, k.framing_eq, k.framing_eq, a.quantumDegree_eq_zero, e];abel

variable (k)

lemma representsRimMap_refl(K) {u} : k.RepresentsRimMap (.refl K) u (.unit _) := by
 refine ⟨.identity (k.representative K).word, ⟨(k.conePresentation K).surface_eq.symm, ?_⟩,
     Realizes.unit _⟩
 have i : RadialLift.ambientMap (LinkEquiv.refl K).map = 1 := by
   ext1 y
   rw [(RadialLift.ambientMap_spec _).1]
   unfold RadialLift.coordinateMap RadialLift.euclideanMap
   change euclideanEquiv.symm (‖euclideanEquiv y‖ • (RadialCoordinates.direction _ :
         AmbientSpace)) = y
   by_cases i : (euclideanEquiv y) = 0
   · exact euclideanEquiv.injective (by simp [i])
   rw [RadialCoordinates.direction_val i, smul_inv_smul₀ (norm_ne_zero_iff.mpr i),
       euclideanEquiv.symm_apply_apply]

 have t:∀(g h:ConeChart),g.link=h.link→g.chart=h.chart→g=h:=by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ a b;cases a;cases b;rfl
 rw[k.word_eq, t (transportCone (k.conePresentation K) (.refl K) u).toConeChart
     (k.conePresentation K).toConeChart rfl (show RadialLift.ambientMap _*
       (k.conePresentation K).chart = (k.conePresentation K).chart from by rw [i, one_mul])]
 exact identity_surfaceMap _

theorem identity_sheet {x : ℝ} (c : MovieEvaluation.OrderedDiagram K [K])
   (p : c.balls=[DiskReading.roundPort x])(q : c.surface = K.cone) :
  k.RepresentsSheetMap c (.layout (.right (MovieEvaluation.chainFamily k.linkHomology K))) := by
 have n := Realizes.right (k.representative K)
 refine ⟨_, ?_, n.1⟩
 rw[p, q]
 dsimp only [RealizedComplex.pair]
 change RepresentsMap _ _ _ (.identity ((k.representative K).word.cat ClosedTangles.emptyWord))
 rw[Word.cat_nil, k.word_eq]
 exact identity_map

end EvaluationData

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open MovieEvaluation
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open InputBall

namespace EvaluationData
open DiskReading
variable (k : EvaluationData) {l p s : List FramedLink} {K L R : FramedLink}

lemma swap_inputs {a : MovieEvaluation.OrderedDiagram K (l++L::R::s)}
    {b : MovieEvaluation.OrderedDiagram K (l++R::L::s)}
      {u v : List (Skein.EmbeddedBall ℬ)} {x y}
      (j : a.balls = u++x::y::v) (m : b.balls = u++y::x::v) (h : u.length = l.length)
      (q : a.surface = b.surface) :
      (k.evaluation.ball a).Homotopic
        ((Operation.prependIdentities _ l (Operation.rotate _ L R s)).comp
            (k.evaluation.ball b)) := by

 refine (k.sheetMap_spec a).merge ?_
 obtain ⟨_, n, e⟩ := k.sheetMap_spec b
 have t := k.validSheet b
 have w : v.length = s.length := by
    have := length b;rw[m, List.length_append, h, List.length_append] at this;simpa using this
 rw[m, k.inputBalls_append h, inputBalls_cons, inputBalls_cons] at n t
 obtain ⟨z, i, r⟩ := RepresentsMap.swap t n
 have c : SwapsFactors (k.representative L).word (k.representative R).word z := by
   rw[k.word_eq, k.word_eq]; exact i

 have d :
     Realizes ((k.representative L).pair (k.representative R)) ((k.representative R).pair
         (k.representative L))
     (.layout (.exchange _ _)) z := by
    obtain ⟨_, _, rfl, d, w⟩ := c
    exact ClosedTangles.RealizedComplex.realizes_exchange _ _ _ _ d w

 refine ⟨_, ?_, (d.swapped k.representative l s).comp e⟩
 rw [q, j, k.inputBalls_append h, inputBalls_cons, inputBalls_cons,
    ←inputRepresentatives, ←inputRepresentatives, (k.inputRepresentatives_spec h).1, (k.inputRepresentatives_spec w).1]
 exact r

theorem represents_input_changes {u v}
  {z : Khovanov.Operation (tensorList (MovieEvaluation.chainFamily k.linkHomology) l)
      (tensorList (MovieEvaluation.chainFamily k.linkHomology) s)}
  (h : InputReparam k.evaluation u v z) :
  ∃q i, List.Forall₂ EquivalentInputs (k.inputBalls l u) q ∧ InputChanges (k.inputBalls s v) q i ∧
         Realizes (k.inputRepresentatives l) (k.inputRepresentatives s) z i := by
 induction h with
 | nil=>exact ⟨_,_,.nil,.nil,.unit _⟩
 | @cons K L l s a b w x y f e _ ih=>
   obtain ⟨_, _, t, u, v⟩ := ih
   obtain ⟨_, p, q⟩ := k.rimMap_spec f ⟨_, _, e⟩
   obtain ⟨j, n⟩ := compatible_transport (k.inputBall K x) (k.inputBall L y) f e p
   exact ⟨_, _, .cons n t, .cons j u, q.tensor v⟩

theorem reparametrize  {a : MovieEvaluation.OrderedDiagram K l}
    {b : MovieEvaluation.OrderedDiagram K s}
      {z} (h : InputReparam k.evaluation (l := l) (l' := s) a.balls b.balls z)
      (p : Set.EqOn a.surface.frame b.surface.frame (⋃ t ∈ a.balls, t.inside)ᶜ) :
      (k.evaluation.ball a).Homotopic (z.comp (k.evaluation.ball b)) := by
 obtain ⟨_, _, e, t, m⟩ := k.represents_input_changes h
 obtain ⟨_, x, y⟩ := k.sheetMap_spec b
 obtain ⟨_, u, v⟩ := k.sheetMap_spec a
 obtain ⟨w, s⟩ := t.earns (k.validSheet b) x
 exact v.homotopic (m.comp y) ((u.shift (k.validSheet _) w e (by rw [k.interiors_eq];exact p)).unique w s)

end EvaluationData

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open MovieEvaluation
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open InputBall

namespace EvaluationData
open DiskReading
variable (k : EvaluationData) {l p s : List FramedLink} {K L R : FramedLink}

lemma forall₂_inputBalls {u v : List Port} {p : Port→Port→Prop} {q : InputBall→InputBall→Prop}
   (i : ∀K x y, p x y→q (k.inputBall K x) (k.inputBall K y))
   (h : List.Forall₂ p u v) :
   List.Forall₂ q (k.inputBalls l u) (k.inputBalls l v) := by
 induction h generalizing l with
 | nil=>cases l <;> exact .nil
 | cons f _ ih=>
    cases l
    · exact .nil
    exact .cons (i _ _ _ f) ih

theorem congr_evaluation {a b : MovieEvaluation.OrderedDiagram K l}
      (e : DiskReading.Filling.DiskDiffeomorph) (p : ℬ.PreservesOrientation ℬ
          e.toPartialDiffeomorph)
      (move : Isotopy e)
      (m : ∀ x : AmbientSpace, x ∉ disk 4→ ∀ᶠ y in 𝓝 x, ∀ t, move.step t y = y)
      (v : List.Forall₂ EmbeddedBall.SameGerm (a.balls.map (MovieEvaluation.pushBall e p)) b.balls)
      (d : a.surface.pushforward e.toPartialDiffeomorph = b.surface) :
      (k.evaluation.ball a).Homotopic (k.evaluation.ball b) := by
 obtain ⟨_, t, u⟩ := k.sheetMap_spec a
 refine RepresentsSheetMap.merge (c := b) ⟨_, ?_, u⟩ (k.sheetMap_spec b)
 rw[←d]
 refine t.moved e p ?_ (k.validSheet a)
   (forall₂_inputBalls k (fun _ _ _ w => ⟨rfl, fun x b => (w x b).symm⟩) (List.forall₂_map_left_iff.mp v))
 exact Eventually.mono (p := fun x : AmbientSpace => x ∉ closedDisk 4)
   ((isCompact_closedBall (0 : AmbientSpace) 1).compl_mem_cocompact) fun x n => by
    rw [show e x = move.step 1 x by rw [move.ends]]
    exact (m x (fun h => n (Metric.ball_subset_closedBall h))).self_of_nhds _

variable {n : ℕ} {b : Fin n→FramedLink}

lemma forall₂_ofFn {α} {n : ℕ} {f g : Fin n→α} {R : α→α→Prop}
 (i : ∀j, R (f j) (g j)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
 induction n with
 | zero=>simp
 | succ n h=>rw[List.ofFn_succ,List.ofFn_succ]; exact .cons (i _) (h (fun _=>i _))

lemma transports_inputs (d : BallDiagram b L) (t : Port) :
  List.Forall₂ (TransportsInput t.chart)
   (k.inputBalls (List.ofFn b) (toDiagram d).balls)
   (k.inputBalls (List.ofFn b) (MovieEvaluation.children d t)) := by
 unfold children
 erw [inputBalls_ofFn k b d.ball, inputBalls_ofFn]
 apply forall₂_ofFn
 intro i
 exact ⟨rfl, fun _ _ => Eventually.of_forall fun _ => rfl⟩

lemma split_forall₂ {α} {p q r : List α} {P : α→α→Prop}
   (h : List.Forall₂ P (p++q) r) : ∃x y, List.Forall₂ P p x ∧ List.Forall₂ P q y ∧ r = x++y := by
 induction p generalizing r with
 | nil=> exact ⟨_,_,.nil,h,rfl⟩
 | cons a _ ih=>
   cases h
   rename_i t l _ s u
   obtain ⟨_, _, i, j, rfl⟩ := ih u
   exact ⟨_, _, .cons s i, j, rfl⟩

theorem compatible_substitution (d : BallDiagram b L)
  {a : MovieEvaluation.OrderedDiagram K (l++L::s)} {c : MovieEvaluation.OrderedDiagram K
      (l++(List.ofFn b ++ s))}
  (x : Port) {u v}
  (p : a.balls = u++x::v) (z : u.length = l.length)
  (h : List.Forall₂ EmbeddedBall.SameGerm (u++(children d x ++v)) c.balls)
  (S : EqOn a.surface.frame c.surface.frame x.insideᶜ)
  (T : EqOn (d.surface.pushforward x.chart).frame c.surface.frame x.inside) :
    (k.evaluation.ball c).Homotopic
     ((Operation.plug _ l s (k.evaluation.ball (toDiagram d))).comp (k.evaluation.ball a)) := by

 refine (k.sheetMap_spec c).merge ?_
 obtain ⟨_, r, i⟩ := k.sheetMap_spec (toDiagram d)
 obtain ⟨_, t, j⟩ := k.sheetMap_spec a
 have m := k.validSheet a;have g := k.validSheet c
 rw[p, k.inputBalls_append z, inputBalls_cons] at m t
 let y := k.inputBall L x
 have zz : v.length = s.length := by
    have := length a;rw[p, List.length_append, z, List.length_append] at this;simpa using this
 have e := forall₂_inputBalls k (l := l++(List.ofFn b ++ s)) (q := SamePresentation)
    (fun _ _ _ w => ⟨rfl, w⟩) h
 rw [k.inputBalls_append z, k.inputBalls_append (a := children d x) (l := List.ofFn b)
     (by simp [children])] at e

 refine ⟨_, ?_, (i.plug k.representative l s).comp j⟩
 rw [←inputRepresentatives, ←inputRepresentatives, (k.inputRepresentatives_spec z).1,
     (k.inputRepresentatives_spec zz).1]
 obtain ⟨_, _, ll, rr, e⟩ := split_forall₂ e
 obtain ⟨_, _, pp, ss, f⟩ := split_forall₂ rr
 rw[e, f, ←List.append_assoc] at g ⊢

 refine RepresentsMap.substitute (B := d.surface) (x := y) m (k.validSheet (toDiagram d)) g ll ss
    (forall₂_mono ?_ (k.transports_inputs d x) pp) S T t r
 intro _ _ _ e s
 exact ⟨s.1.symm.trans e.color, fun j w => ((s.2 j w).symm.and (e.near j w)).mono
      fun z n => n.1.trans n.2⟩

open EulerShift

theorem degree_eq_ballShift (D : BallDiagram b K) :
    (k.evaluation.ball (toDiagram D)).deg = ballShift D :=
 (k.sheetMap_spec (toDiagram D)).degree_eq_neg_euler.trans
   (congrArg (fun q : Set AmbientSpace => -Topology.AlexanderSpanier.χ q) (k.puncturedSheet_eq D))

theorem satisfies_laws : MovieLaws k.evaluation where
  ball_degree := k.degree_eq_ballShift
  reparam_degree f u := (k.rimMap_spec f u).degree_eq_zero
  reparam_refl K := (k.rimMap_spec _ _).merge (k.representsRimMap_refl K)
  reparametrize := k.reparametrize
  swap := k.swap_inputs
  substitute := k.compatible_substitution
  isotopy := k.congr_evaluation
  cylinder {_ _ a} x y _ := (k.sheetMap_spec a).merge (k.identity_sheet _ x y)

end EvaluationData

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open MovieEvaluation
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open InputBall

lemma splits {X Y} {u : ClosedTangles.RealizedComplex X} {v : ClosedTangles.RealizedComplex Y}
   {m}{i : ClosedMap}(p : Realizes u v m i)(r : HasRightInverse i) :
   m.SurjectiveOnHomology := by
 obtain ⟨j, a, b, e⟩ := r
 obtain ⟨n, f⟩ := Realizes.exists_realization v u (a.trans p.ends.2) (b.trans p.ends.1)
 have h := (f.comp p).homotopic (Realizes.unit v) ((p.ends.2) ▸ e)
 intro E g k z y
 obtain ⟨q, t, rfl⟩ := Y.mem_homology_iff.mp y
 refine ⟨n.homologyMap E g (Y.cls q), ?_, ?_⟩
 · have d : n.deg+m.deg = 0 := (h.valid E g).1
   rw[sub_eq_add_neg, ←quantumShift_neg, ← show n.deg = - m.deg from by omega]
   exact n.map_mem_homology _ g y
 erw [Operation.map_cls E g, Operation.map_cls E g, ←Operation.comp_take _ g,
     h.eq_homologyClass _ g _ t.2, Operation.unit_take]

lemma HasRightInverse.resp{i j : ClosedMap} (h : HasRightInverse i) (e : i.Homotopic j) :
 HasRightInverse j := by
 have bb:i.source=j.source:=by cases e;rfl
 have cc:i.target=j.target:=by cases e;rfl
 obtain ⟨n, a, b, p⟩ := h
 exact ⟨n, a.trans cc, b.trans bb, (.trans ((MovieMap.Homotopic.refl _).vertical e b).symm (by rw[←cc];exact p))⟩

namespace EvaluationData
variable {K} {n : ℕ} {b : Fin n→FramedLink}

def HasSplitEvaluation(D : BallDiagram b K) : Prop :=
 ∃P : ConePresentation, P.rimLink = K ∧
   ∃r : List InputBall, r.map link = List.ofFn b ∧ r.map port = List.ofFn D.ball ∧
   ∃i, RepresentsMap P r D.surface i ∧ HasRightInverse i

lemma inputChanges_exists {r s : List InputBall}
   (k : r.map link = s.map link)(h : r.map port = s.map port) :
    ∃i, InputChanges r s i := by
 induction r generalizing s with
 | nil=> cases s;exact ⟨_,.nil⟩; simp at h
 | cons x r ih=>
    cases s
    · simp at h
    rename_i y s
    obtain ⟨a, b⟩ := List.cons.inj k
    obtain ⟨i, j⟩ := List.cons.inj h
    obtain ⟨_, c⟩ := ih b j
    obtain ⟨_, u⟩ :=
      exists_reparametrizationMap y.presentation.toParametrizedCone
        x.presentation.toParametrizedCone
       (by rw[y.presentation.surface_eq, x.presentation.surface_eq];congr 2;exact a.symm)

    exact ⟨_, .cons ⟨i, a, u⟩ c⟩

variable (k : EvaluationData)

theorem evaluation_splits{D : BallDiagram b K} (h : HasSplitEvaluation D) :
   (k.evaluation.ball (toDiagram D)).SurjectiveOnHomology := by
 obtain ⟨P, p, r, w, x, i, j, v⟩ := h
 let t := k.inputBalls (List.ofFn b) (List.ofFn D.ball)
 have l : t.map link = List.ofFn b := by
    unfold t;rw [inputBalls_ofFn, List.map_ofFn];rfl
 have z : t.map InputBall.port = List.ofFn D.ball :=
   (k.inputRepresentatives_spec (length (toDiagram D))).2.2

 obtain ⟨_, m⟩ := inputChanges_exists (w.trans l.symm) (x.trans z.symm)
 obtain ⟨_, f⟩ :=
   exists_reparametrizationMap P.toParametrizedCone (k.conePresentation K).toParametrizedCone
     (by rw[P.surface_eq, (k.conePresentation K).surface_eq, p];rfl)

 have e : ValidSheet P t D.surface :=
    let c := (k.validSheet (toDiagram D))
    { c with outerCollar := by rw[p]; exact c.outerCollar }

 have y : ValidSheet P r D.surface := e.set (by
     have Q(s : List InputBall) : List.map (fun x => (x.port, x.link)) s =
              (s.map InputBall.port).zip (s.map link):=by induction s <;>simp [*]
     rw[Q, Q, z, l, w, x])
 obtain ⟨a, g⟩ := m.earns y j
 have R := g.postcompose a f
 obtain ⟨_, n, h⟩ := k.sheetMap_spec (toDiagram D)
 apply splits h
 exact HasRightInverse.resp (.comp (g.ends.2.trans f.ends.1.symm)
    (.comp (m.ends.2.trans j.ends.1.symm) m.hasRightInverse v) (hasRightInverse f)) (R.unique (k.validSheet (toDiagram D)) n)

end EvaluationData

end BallEvaluation

end

end OAI.Geometry.Skein.Projection
