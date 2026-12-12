import OAI.Geometry.Skein.WeightedTangle.Realization.MovingSubstitution
import OAI.Geometry.Skein.WeightedTangle.Realization.UnaryEvaluation

/-!
Moving presentations of an evaluation define restricted transport on term paths, compatible with
representatives of the input operations.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X} {K : Cochain}

namespace TermEvaluation

variable (E : TermEvaluation S X)

lemma fold_chooseOpposite (r : Bool) (x y x' y' : ClosedTerm X True s)
    (l : x = x') (r' : y = y')
    (f : Morita.CohomologyMap K ((E.chooseOpposite r).complex x y))
    (g : Morita.CohomologyMap K ((E.chooseOpposite r).complex x' y'))
    (h : ∀ a, E.chooseOppositeBundledHom r x y (GrassmannH.map f a) =
        E.chooseOppositeBundledHom r x' y' (GrassmannH.map g a))
    (u : Morita.Cohomology K) :
    (E.chooseOpposite r).arrow x y (f u) = (E.chooseOpposite r).arrow x' y' (g u) := by
  subst x' y'
  rw [GrassmannH.map_faithful (fun a => E.chooseOpposite_inj x y r (h a))]

lemma fold_line (x y x' y' : ClosedTerm X True s)
    (l : x = x') (r : y = y')
    (f : Morita.CohomologyMap K (E.interpretation.complex x y))
    (g : Morita.CohomologyMap K (E.interpretation.complex x' y'))
    (h : ∀ a, E.bundledHom x y (GrassmannH.map f a) = E.bundledHom x' y' (GrassmannH.map g a))
    (u : Morita.Cohomology K) :
    E.interpretation.arrow x y (f u) = E.interpretation.arrow x' y' (g u) :=
  E.fold_chooseOpposite false x y x' y' l r f g h u

end TermEvaluation

open scoped symmDiff

def HasRepresentative (tag : Grassmann.Support) (u : WeightedTangle.Arrow E.interpretation s)
    (a : BundledGrassmannHom (categoryAt S s)) :
    Prop :=
  ∃ z, a = E.bundledHom u.src u.tgt z ∧ GrassmannH.IsMonomial tag z u.val

section

variable {i j : Grassmann.Support} {u v : WeightedTangle.Arrow E.interpretation s}
  {a b : BundledGrassmannHom (categoryAt S s)}

lemma HasRepresentative.signed (h : HasRepresentative i u a) (k : HasRepresentative j v b)
    (m : u.src = v.tgt) :
    HasRepresentative (i ∆ j) (Grassmann.wedgeSign i j • (u * v)) (b.compTotal a) := by
  obtain ⟨z, rfl, g⟩ := h
  obtain ⟨w, rfl, g'⟩ := k
  obtain ⟨y, t, p⟩ := u
  obtain ⟨x, _, q⟩ := v
  cases m
  change HasRepresentative _ (_ • (E.interpretation.arrow y t p * E.interpretation.arrow x y q)) _
  rw [← Interpretation.arrow_mul]
  exact ⟨_, (E.bundledHom_mul x y t z w).symm, g.signed g' _⟩

lemma HasRepresentative.unsigned (h : HasRepresentative i u a) (k : HasRepresentative j v b)
    (m : u.src = v.tgt) (e : Grassmann.wedgeSign i j = 1) :
    HasRepresentative (i ∆ j) (u * v) (b.compTotal a) := by
  have w := h.signed k m
  rw [e] at w
  have eye (t : WeightedTangle.Arrow E.interpretation s) : (1 : ℂ) • t = t :=
    congrArg (E.interpretation.arrow t.src t.tgt) (one_smul ℂ t.val)
  rwa [eye] at w

lemma HasRepresentative.unique (h : HasRepresentative i u a) (k : HasRepresentative i v b)
    (src : u.src = v.src) (dst : u.tgt = v.tgt) (e : a = b) :
    u = v := by
  obtain ⟨z, rfl, g⟩ := h
  obtain ⟨w, rfl, g'⟩ := k
  obtain ⟨x, y, p⟩ := u
  obtain ⟨_, _, q⟩ := v
  cases src
  cases dst
  exact congrArg (E.interpretation.arrow x y) (g.monomial_eq g' (E.bundledHom_inj x y e))

end

namespace OperationEvaluation.Captures

variable {q : OperationEvaluation E True} {W : ContextAction E.interpretation} (p : q.Captures W)
    {t : Site N}

include p

lemma applyContext_idArrow (A : Context X True t s) (x : ClosedTerm X True t)
    (h : A.HasFiniteFibers True) (hx : x.HasFiniteFibers True) :
    W.applyContext A (E.interpretation.idArrow x) = E.interpretation.idArrow (A.fill x) := by
  refine congrArg (E.interpretation.arrow _ _) (fold_one E.interpretation E.interpretation x
      (A.fill x)
    (W.act A) (E.bundledHom_inj _ _ ?_))
  rw [p h hx hx, E.bundledHom_one, q.unaryAction_one h hx, E.bundledHom_one]

lemma act_mul (A : Context X True t s) {x y z : ClosedTerm X True t}
    (h : A.HasFiniteFibers True) (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
      (hz : z.HasFiniteFibers True) :
    ∀ (u : E.interpretation.homology y z) (v : E.interpretation.homology x y),
      W.act (x := x) (y := z) A (u ⋄ v) =
        W.act (x := y) (y := z) A u ⋄ W.act (x := x) (y := y) A v := by

  refine fold_mul E.interpretation E.interpretation x y z (A.fill x) (A.fill y) (A.fill z)
    (W.act (x := y) (y := z) A) (W.act (x := x) (y := y) A) (W.act (x := x) (y := z) A) ?_
  intro a b
  apply E.bundledHom_inj (A.fill x) (A.fill z)
  rw [p h hx hz, E.bundledHom_mul, E.bundledHom_mul, p h hx hy, p h hy hz]
  exact q.unaryAction_link h (E.spans hx hy b) (E.spans hy hz a)

lemma applyContext_mul (A : Context X True t s)
    (u v : WeightedTangle.Arrow E.interpretation t) (eq : u.src = v.tgt)
    (h : A.HasFiniteFibers True) (hu : u.HasFiniteFibers True) (hv : v.HasFiniteFibers True) :
    W.applyContext A (u * v) = W.applyContext A u * W.applyContext A v := by
  obtain ⟨y, z, a⟩ := u
  obtain ⟨x, _, b⟩ := v
  cases eq
  change W.applyContext A (E.interpretation.arrow y z a * E.interpretation.arrow x y b) = _
  rw [← Interpretation.arrow_mul]
  exact (congrArg (E.interpretation.arrow _ _) (p.act_mul A h hv.1 hu.1 hu.2 a b)).trans
    (Interpretation.arrow_mul ..)

lemma applyContext_id (u : WeightedTangle.Arrow E.interpretation s) (h : u.HasFiniteFibers True) :
    W.applyContext (Context.id X s) u = u := by
  refine E.fold_line _ _ u.src u.tgt
    (Context.fill_id u.src) (Context.fill_id u.tgt)
    (W.act (x := u.src) (y := u.tgt) _) (.id _) ?_ u.val
  intro a
  rw [p Term.HasFiniteFibers.id h.1 h.2, GrassmannH.map_id, q.unaryAction_id (E.spans h.1 h.2 a)]

lemma applyContext_pre {R : Manifold.Collars.CollaredPiece 2} {v : Site R}
    (A : Context X True t s) (B : Context X True v t) (u : WeightedTangle.Arrow E.interpretation v)
    (f : A.HasFiniteFibers True) (g : B.HasFiniteFibers True) (h : u.HasFiniteFibers True) :
    W.applyContext (A.pre B) u = W.applyContext A (W.applyContext B u) := by
  refine E.fold_line _ _ _ _ (A.fill_pre B u.src) (A.fill_pre B u.tgt)
    (W.act (x := u.src) (y := u.tgt) (A.pre B))
    ((W.act (x := B.fill u.src) (y := B.fill u.tgt) A).comp
      (W.act (x := u.src) (y := u.tgt) B))
    ?_ u.val
  intro a
  rw [p (f.pre g) h.1 h.2, GrassmannH.map_comp,
    p f (g.fill h.1) (g.fill h.2), p g h.1 h.2, q.unaryAction_pre f g (E.spans h.1 h.2 a)]

lemma hasRepresentative {A : Context X True t s} {u : WeightedTangle.Arrow E.interpretation t}
    {i : Grassmann.Support} {a : GrassmannH (E.interpretation.complex u.src u.tgt)}
    (h : A.HasFiniteFibers True) (hx : u.src.HasFiniteFibers True) (hy : u.tgt.HasFiniteFibers True)
    (g : GrassmannH.IsMonomial i a u.val) :
    HasRepresentative i (W.applyContext A u) (q.unaryAction A u.src u.tgt
        (E.bundledHom u.src u.tgt a)) :=
  ⟨_, (p h hx hy a).symm, g.map (W.act (x := u.src) (y := u.tgt) A)⟩

lemma swap {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, Site (L i)} (A : Term X True t s)
    (x y : ∀ i, ClosedTerm X True (t i)) {i j : I} (ne : i ≠ j)
    (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (u : WeightedTangle.Arrow E.interpretation (t i)) (v : WeightedTangle.Arrow E.interpretation
        (t j))
    (sx : u.src = x i) (sy : u.tgt = y i) (tx : v.src = x j) (ty : v.tgt = y j)
    {d e} (gu : u.grade d) (gv : v.grade e)
    (h : A.HasFiniteFibers True) (hx : ∀ i, (x i).HasFiniteFibers True) (hy : ∀ i,
        (y i).HasFiniteFibers True) :
    W.applyContext (A.partialSubstitution y i) u * W.applyContext (A.partialSubstitution x j) v =
      koszulSign d e • (W.applyContext (A.partialSubstitution y j) v * W.applyContext
          (A.partialSubstitution x i) u) := by
  obtain ⟨_, _, m⟩ := u
  obtain ⟨_, _, n⟩ := v
  cases sx; cases sy; cases tx; cases ty
  let u := E.interpretation.arrow (x i) (y i) m
  let v := E.interpretation.arrow (x j) (y j) n
  obtain ⟨r, b, w, z, l, k, pos, sgn⟩ := GrassmannH.wedgeSign_monomial gu gv

  have right :=
    (p.hasRepresentative (u := v) (h.partialSubstitution hy j) (hx j) (hy j) k).signed
      (p.hasRepresentative (u := u) (h.partialSubstitution hx i) (hx i) (hy i) l)
      (W.applyContext_join A x y ne.symm (fun i a b => rest i b a) v u rfl rfl)
  rw [sgn, symmDiff_comm b r] at right
  exact ((p.hasRepresentative (u := u) (h.partialSubstitution hy i) (hx i) (hy i) l).unsigned
    (p.hasRepresentative (u := v) (h.partialSubstitution hx j) (hx j) (hy j) k)
    (W.applyContext_join A x y ne rest u v rfl rfl) pos).unique right
    ((A.fill_partialSubstitution x j).trans (A.fill_partialSubstitution x i).symm)
    ((A.fill_partialSubstitution y i).trans (A.fill_partialSubstitution y j).symm)
    (q.unaryAction_swap h ne hx rest
      (E.spans (hx i) (hy i) w) (E.spans (hx j) (hy j) z))

end OperationEvaluation.Captures

end

end OAI.Geometry.Skein.WeightedTangle.Realization

/-! `EvaluationTransport` is multiplicative, composes and respects pullback. -/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {q : OperationEvaluation E True}
  {s : SiteFamily P} {x y z : TermFamily X s}

abbrev pullbackAction (S : SectionSystem.{w} SiteContexts) (s : SiteFamily P) (j : Q ⟶ P) :
    S.dgFiber (Families.oneSite s) ⟶ S.dgFiber (Families.oneSite (s.pull j)) :=
  S.activeMap (Families.step_active _ j)

lemma activeMap_congr {x y : SiteContexts} {f g : x ⟶ y} (h : Active f) (k : Active g)
    (e : f = g) :
    S.activeMap h = S.activeMap k := by cases e; rfl

lemma pullbackAction_face (S : SectionSystem.{w} SiteContexts) (s : SiteFamily P) (j : Q ⟶ P) (p : Q) :
    pullbackAction S s j ≫ face S _ p = face S s (j p) :=
  (S.activeMap_comp ..).symm.trans (activeMap_congr _ _ (Families.step_here _ j p))

def MovingPresentation.pull (a : MovingPresentation E s x) (j : Q ⟶ P) :
    MovingPresentation E (s.pull j) (fun p => x (j p)) :=
  { a with
    op := a.op.pull j
    shape p := a.shape (j p) }

lemma MovingPresentation.contextMap_pull (a : MovingPresentation E s x) (j : Q ⟶ P) :
    (a.pull j).contextMap = a.contextMap ≫ Families.step _ j := by
  symm
  rw [contextMap, Category.assoc, ← Families.step_operationArrow, ← Category.assoc,
      Families.into_step]
  rfl

lemma MovingPresentation.value_pull (a : MovingPresentation E s x) (j : Q ⟶ P) :
    (a.pull j).value = (pullbackAction S s j).obj a.value := by
  rw [value, contextMap_pull, S.push_comp]
  exact S.push_objectVal _ (Families.step_active _ j)

lemma SpecializesTo.pull (j : Q ⟶ P) (p : Q) {a : MovingPresentation E s x}
    {b : MovingPresentation E s y}
    {w u} (h : SpecializesTo q a b w (j p) u) :
    SpecializesTo q (a.pull j) (b.pull j) (w.map (pullbackAction S s j)) p u where
  src := by rw [BundledGrassmannHom.map_src,h.src,a.value_pull]
  dst := by rw [BundledGrassmannHom.map_dst,h.dst,b.value_pull]
  sq := by rw [← BundledGrassmannHom.map_comp,pullbackAction_face]; exact h.sq

lemma fold {J K : Cochain} (f g : Morita.CohomologyMap J K)
    (h : ∀ z, GrassmannH.map f z = GrassmannH.map g z) (u : Morita.Cohomology J) :
    f u = g u :=
  congrArg (· u) (GrassmannH.map_faithful h)

namespace EvaluationTransport

variable (G : EvaluationTransport q)

lemma parallel_one (a : MovingPresentation E s x) (p r : P) :
    G.parallel x x p r (E.interpretation.one (x p)) = E.interpretation.one (x r) := by
  refine fold_one E.interpretation E.interpretation (x p) (x r) (G.parallel x x p r)
    (E.bundledHom_inj _ _ ?_)
  exact (G.compatible (v := starOne E.interpretation (x p)) (SpecializesTo.one q a p) r).single
    (SpecializesTo.one q a r)

variable (ff : FullyFaithfulFaces S)

include ff

lemma parallel_mul (a : MovingPresentation E s x) (b : MovingPresentation E s y)
    (c : MovingPresentation E s z) (p r : P) :
    ∀ (u : E.interpretation.homology (y p) (z p)) (v : E.interpretation.homology (x p) (y p)),
    G.parallel x z p r (u ⋄ v) = G.parallel y z p r u ⋄ G.parallel x y p r v := by
  refine fold_mul E.interpretation E.interpretation (x p) (y p) (z p) (x r) (y r) (z r)
    (G.parallel y z p r) (G.parallel x y p r) (G.parallel x z p r) ?_
  intro u v
  apply E.bundledHom_inj (x r) (z r)
  obtain ⟨w, m⟩ := SpecializesTo.enter q b c p ff u
  obtain ⟨l, n⟩ := SpecializesTo.enter q a b p ff v
  have h := n.link m
  rw [← E.bundledHom_mul] at h
  rw [E.bundledHom_mul]
  exact (G.compatible h r).single ((G.compatible n r).link (G.compatible m r))

lemma parallel_self (a : MovingPresentation E s x) (b : MovingPresentation E s y) (p : P) :
    ∀ u, G.parallel x y p p u = u := by
  refine fold (G.parallel x y p p) (.id _) ?_
  intro v
  rw [GrassmannH.map_id]
  obtain ⟨_, h⟩ := SpecializesTo.enter q a b p ff v
  exact E.bundledHom_inj _ _ ((G.compatible h p).single h)

lemma parallel_split (a : MovingPresentation E s x) (b : MovingPresentation E s y) (p r m : P) :
    ∀ u, G.parallel x y m r (G.parallel x y p m u) = G.parallel x y p r u := by

  refine fold ((G.parallel x y m r).comp (G.parallel x y p m)) (G.parallel x y p r) ?_
  intro v
  rw [GrassmannH.map_comp]
  obtain ⟨_, h⟩ := SpecializesTo.enter q a b p ff v
  exact E.bundledHom_inj _ _ ((G.compatible (G.compatible h m) r).single (G.compatible h r))

lemma parallel_pull (a : MovingPresentation E s x) (b : MovingPresentation E s y) (j : Q ⟶ P)
    (p r : Q) :
    ∀ u, G.parallel (s := s.pull j) (fun i => x (j i)) (fun i => y (j i)) p r u =
      G.parallel x y (j p) (j r) u := by
  refine fold (G.parallel (s := s.pull j) (fun i => x (j i)) (fun i => y (j i)) p r)
    (G.parallel x y (j p) (j r)) ?_
  intro v
  obtain ⟨_, h⟩ := SpecializesTo.enter q a b (j p) ff v
  exact E.bundledHom_inj _ _
    ((G.compatible (a := a.pull j) (b := b.pull j) (v := v) (h.pull j p) r).single ((G.compatible h (j r)).pull j r))

end EvaluationTransport

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {q : OperationEvaluation E True}
    {W : ContextAction E.interpretation} {p r : P}

section
variable {s t : SiteFamily P}

lemma ParallelEvaluation.unaryAction (ff : FullyFaithfulFaces S)
    {C : ∀ p, Context X True (t.s p) (s.s p)}
    (pp : TermPlot C) (g : ∀ p, (C p).HasFiniteFibers True)
    {x y : TermFamily X t} {u v} (h : ParallelEvaluation q p r x y u v) :
    ParallelEvaluation q (s := s) p r (fun p => (C p).fill (x p)) (fun p => (C p).fill (y p))
      (q.unaryAction (C p) (x p) (y p) u)
      (q.unaryAction (C r) (x r) (y r) v) := by
  obtain ⟨d, A, a, n⟩ := exists_movingOp_of_context (s := s) (t := t) pp g
  rw [q.unaryAction_first d (A.spot p) (a 0) (n p (x p)).2 h.spans.1,
    q.unaryAction_first d (A.spot r) (a 0) (n r (x r)).2 h.spans.2]
  let deck := addSiteFamily t (fun i => .const (d.site i))
  let slots (x : TermFamily X t) : InputFamilies X deck :=
    fun p => addLine (x p) d.line

  have hit (x : TermFamily X t) :
      A.hit (slots x) = (fun p => (C p).fill (x p)) :=
    funext fun p => (n p (x p)).1
  rw [← hit, ← hit]
  refine ParallelEvaluation.outputArrow ff A
    (u := prependArrow u (identityInputs E d.line)) (v := prependArrow v (identityInputs E d.line)) ?_
  intro i
  cases i using Fin.cases
  · exact h
  · rename_i i
    let D : SiteFamily P := .const (d.site i)
    obtain ⟨b⟩ := has_movingPresentation E D (.const (d.line i)) (fun _ => d.line_hasFiniteFibers i)
    exact ParallelEvaluation.one b

lemma EvaluationTransport.parallel_act (G : EvaluationTransport q) (ff : FullyFaithfulFaces S)
    (k : q.Captures W)
    {C : ∀ p, Context X True (t.s p) (s.s p)}
    (pp : TermPlot C) (g : ∀ p, (C p).HasFiniteFibers True)
    {x y : TermFamily X t} (a : MovingPresentation E t x) (b : MovingPresentation E t y)
    (p r : P) (u : E.interpretation.homology (x p) (y p)) :
    G.parallel (s := s) (fun p => (C p).fill (x p)) (fun p => (C p).fill (y p)) p r
        (W.act (x := x p) (y := y p) (C p) u) =
      W.act (x := x r) (y := y r) (C r) (G.parallel x y p r u) := by

  refine fold ((G.parallel (s := s) (fun p => (C p).fill (x p)) (fun p => (C p).fill (y p)) p
        r).comp
      (W.act (x := x p) (y := y p) (C p)))
    ((W.act (x := x r) (y := y r) (C r)).comp (G.parallel x y p r)) ?_ u
  intro v
  rw [GrassmannH.map_comp, GrassmannH.map_comp]
  have h :=
    ParallelEvaluation.unaryAction (s := s) (t := t) ff pp g
      (ParallelEvaluation.along ff G a b p r v)
  rw [← k (g p) (a.hasFiniteFibers p) (b.hasFiniteFibers p), ← k (g r) (a.hasFiniteFibers r)
      (b.hasFiniteFibers r)] at h
  exact E.bundledHom_inj _ _ (h.determines G)

end

abbrev siteOver {s : P → Site M} (x : ClosedPath X True s p r) : SiteFamily P :=
  ⟨_, s, x.plot.cod⟩

def chosenPresentation (E : TermEvaluation S X) {s : P → Site M}
    (x : ClosedPath X True s p r) (hx : x.HasFiniteFibers True) :
    MovingPresentation E (siteOver x) x.atP :=
  (has_movingPresentation E (siteOver x) x.plot hx).some

namespace EvaluationTransport
variable (G : EvaluationTransport q) (ff : FullyFaithfulFaces S) (k : q.Captures W)

def restrictedTransport : RestrictedTransport E.interpretation True where
  toContextAction := W
  applyContext_idArrow := k.applyContext_idArrow
  applyContext_mul := k.applyContext_mul
  applyContext_id := k.applyContext_id
  applyContext_pre := k.applyContext_pre
  swap := k.swap
  move x y := G.parallel (s := siteOver x) x.atP y.atP _ _

  move_one x hx := G.parallel_one (chosenPresentation E x hx) _ _
  move_mul x y z u v hx hy hz :=
    G.parallel_mul ff (chosenPresentation E x hx) (chosenPresentation E y hy) (chosenPresentation E z hz) _ _ u v
  move_act m x y u hm hx hy :=
    G.parallel_act ff k (s := siteOver (m.fill x)) (t := siteOver x) m.plot hm
      (chosenPresentation E x hx) (chosenPresentation E y hy) _ _ u
  move_self x y u hx hy :=
    G.parallel_self ff (chosenPresentation E x hx) (chosenPresentation E y hy) _ u
  move_split x y r _ _ u hx hy :=
    G.parallel_split ff (chosenPresentation E x hx) (chosenPresentation E y hy) _ _ r u
  move_pull j _ _ x y u hx hy :=
    G.parallel_pull ff (chosenPresentation E x hx) (chosenPresentation E y hy) j _ _ u

lemma apt : q.Apt (G.restrictedTransport ff k) where
  valid := k.valid
  evaluationTransport _ _ a b _ l r v h :=
    (G.compatible (a := a) (b := b) (v := v) ⟨l, r, h⟩ _).sq

end EvaluationTransport

lemma OperationEvaluation.has_restrictedTransport (q : OperationEvaluation E True)
    (ff : FullyFaithfulFaces S) :
    ∃ D, q.Apt D := by
  obtain ⟨W, k⟩ := q.captured
  obtain ⟨G⟩ := has_evaluationTransport q ff
  exact ⟨_, G.apt ff k⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization
