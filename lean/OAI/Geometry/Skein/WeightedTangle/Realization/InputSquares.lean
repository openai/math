import OAI.Geometry.Skein.WeightedTangle.Realization.Transformations

/-!
Compatible isomorphisms and commuting squares on the inputs determine the output arrow of an
operation.
-/

/-! Transport of an isomorphism through the thin groupoid of entries decorated for a fixed tuple
of values. -/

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

abbrev InputObjects (S : SectionSystem.{w} SiteContexts) (t : ∀ i, Site (L i)) :=
  ∀ i, (categoryAt S (t i)).Obj

abbrev InputArrows (S : SectionSystem.{w} SiteContexts) (t : ∀ i, Site (L i)) :=
  ∀ i, BundledGrassmannHom (categoryAt S (t i))

variable (S : SectionSystem.{w} SiteContexts)

abbrev leg {x y : SiteContexts} (b : S.LiftedArrow x) (f : x ⟶ y) :=
  S.arrowVal (S.send b f)

abbrev InputIsos (θ : InputObjects S t) (e : S.LiftedObject (inputContext t))
    (u : InputArrows S t) :
    Prop :=
  ∀ i, IsoFromTo (u i) (slotVal S e i) (θ i)

structure CompatibleIsos (e : S.LiftedObject (inputContext t)) (u : InputArrows S t)
    (e' : S.LiftedObject (inputContext t)) (u' : InputArrows S t)
      (b : S.LiftedArrow (inputContext t)) : Prop where
  src : S.src b = e
  dst : S.dst b = e'
  placementMap (i) : CommutesAtSource (slotHom S b i) (u i) (u' i)

lemma has_inputIsos (θ : InputObjects S t) :
    ∃ e u, InputIsos S θ e u := by
  obtain ⟨e, k⟩ := enter S t θ
  exact ⟨e, fun i => .one (θ i), fun i => by rw [k]; exact IsoFromTo.one _⟩

variable {S} {θ : InputObjects S t}
  {e e' e'' : S.LiftedObject (inputContext t)} {u u' u'' : InputArrows S t}
    {b b' : S.LiftedArrow (inputContext t)}

lemma compare_inputIsos (h : InputIsos S θ e u) (k : InputIsos S θ e' u') :
    ∃ b, CompatibleIsos S e u e' u' b := by
  choose w p using (fun i => CommutesAtSource.fill (k i).invertible
    ((h i).dst.trans (k i).dst.symm))
  obtain ⟨b, l, r, n⟩ := lift_inputs S t e e' w
    (fun i => (p i).topLeft.symm.trans (h i).src)
    (fun i => (p i).topRight.symm.trans (k i).src)
  exact ⟨b, l, r, fun i => n i ▸ p i⟩

namespace CompatibleIsos

lemma isoFromTo (p : CompatibleIsos S e u e' u' b)
    (h : InputIsos S θ e u) (k : InputIsos S θ e' u')
    {y : SiteContexts} (f : inputContext t ⟶ y) :
    IsoFromTo (leg S b f) (S.objectVal (S.push e f)) (S.objectVal (S.push e' f)) where
  src := by rw [← p.src]; exact S.leg_src ..
  dst := by rw [← p.dst]; exact S.leg_dst ..
  invertible := invertible_of_inputs S b
    (fun i => (p.placementMap i).invertible (h i).invertible (k i).invertible) f

lemma unique (p : CompatibleIsos S e u e' u' b) (q : CompatibleIsos S e u e' u' b')
    (k : InputIsos S θ e' u') :
    b = b' :=
  morphism_ext S (p.src.trans q.src.symm) (p.dst.trans q.dst.symm)
    (fun i => (p.placementMap i).eq_top (q.placementMap i) (k i).invertible)

lemma join (p : CompatibleIsos S e u e' u' b) (q : CompatibleIsos S e' u' e'' u'' b') :
    ∃ d, CompatibleIsos S e u e'' u'' d ∧
      ∀ {y : SiteContexts} (f : inputContext t ⟶ y), leg S d f = (leg S b f).compTotal
        (leg S b' f) := by
  obtain ⟨d, l, r, h⟩ := S.compose_exists b b' (p.dst.trans q.src.symm)
  refine ⟨d, ⟨l.trans p.src, r.trans q.dst, fun i => ?_⟩, h⟩
  rw [slotHom, h]
  exact (p.placementMap i).trans (q.placementMap i)

end CompatibleIsos

structure OperationValue (S : SectionSystem.{w} SiteContexts) (θ : InputObjects S t)
    (A : StationaryOp t s)
    (z : (categoryAt S s).Obj) where
  eval : S.LiftedObject (inputContext t) → InputArrows S t → BundledGrassmannHom (categoryAt S s)
  isoFromTo {e : _} {u : _} (h : InputIsos S θ e u) :
    IsoFromTo (eval e u) (S.objectVal (S.push e A.arrow)) z
  placementMap {e : _} {u : _} {e' : _} {u' : _} {b : _}
    (h : InputIsos S θ e u) (k : InputIsos S θ e' u') (p : CompatibleIsos S e u e' u' b) :
    CommutesAtSource (leg S b A.arrow) (eval e u) (eval e' u')

lemma diskEquivalence {A : StationaryOp t s} {z : (categoryAt S s).Obj}
    {e₀ : S.LiftedObject (inputContext t)} {u₀ : InputArrows S t} (h : InputIsos S θ e₀ u₀)
    {a} (w : IsoFromTo a (S.objectVal (S.push e₀ A.arrow)) z) :
    ∃ r : OperationValue S θ A z, r.eval e₀ u₀ = a := by
  have make (e u) :
      ∃ g, InputIsos S θ e u → ∀ b, CompatibleIsos S e u e₀ u₀ b → g = (leg S b A.arrow).compTotal a := by
    by_cases k : InputIsos S θ e u
    · obtain ⟨b, p⟩ := compare_inputIsos k h
      exact ⟨(leg S b A.arrow).compTotal a, fun _ b' q => by rw [p.unique q h]⟩
    exact ⟨a, fun l => (k l).elim⟩
  choose g hg using make
  have good {e u} (k : InputIsos S θ e u) :
      IsoFromTo (g e u) (S.objectVal (S.push e A.arrow)) z := by
    obtain ⟨b, p⟩ := compare_inputIsos k h
    rw [hg _ _ k b p]
    exact (p.isoFromTo k h A.arrow).link w
  refine ⟨⟨g, good, ?_⟩, ?_⟩
  · intro e u e' u' b k l p
    obtain ⟨b', q⟩ := compare_inputIsos l h
    obtain ⟨d, pq, n⟩ := p.join q
    rw [hg _ _ k d pq, n, BundledGrassmannHom.assoc
      ((p.isoFromTo k l _).meet (q.isoFromTo l h _))
      ((q.isoFromTo l h _).meet w), ← hg _ _ l b' q]
    exact CommutesAtSource.of_link ((p.isoFromTo k l _).meet (good l))
  · obtain ⟨b, l, r, n⟩ := S.refl_exists e₀
    have p : CompatibleIsos S e₀ u₀ e₀ u₀ b := by
      refine ⟨l, r, fun i => ?_⟩
      rw [slotHom, n]
      change CommutesAtSource (.one (slotVal S e₀ i)) (u₀ i) (u₀ i)
      exact (h i).src ▸ CommutesAtSource.one _
    change g e₀ u₀ = _
    rw [hg _ _ h b p, leg, n, ← w.src, BundledGrassmannHom.one_compTotal]

lemma OperationEvaluation.placementMap {E : TermEvaluation S X} (q : OperationEvaluation E d)
    (A : StationaryOp t s)
    {x} (h : E.Up d x e u) (k : E.Up d x e' u')
    (p : CompatibleIsos S e u e' u' b) :
    CommutesAtSource (leg S b A.arrow) (q.opIso A x e u) (q.opIso A x e' u') := by
  rcases p with ⟨rfl, rfl, w⟩
  exact q.stable A b h k w

lemma compare_up {E : TermEvaluation S X} {x}
    (h : E.Up d x e u) (k : E.Up d x e' u') :
    ∃ b, CompatibleIsos S e u e' u' b :=
  compare_inputIsos (θ := fun i => E.eval (x i)) h.leg k.leg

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

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}

structure InputSquares (a : InputArrows S t)
    (e : S.LiftedObject (inputContext t)) (u : InputArrows S t)
    (f : S.LiftedObject (inputContext t)) (v : InputArrows S t)
    (b : S.LiftedArrow (inputContext t)) : Prop where
  src : S.src b = e
  dst : S.dst b = f
  slot (i) : CommSquare (slotHom S b i) (a i) (u i) (v i)

abbrev inputTerms (X : Labels) (t : ∀ i, Site (L i)) :=
  ∀ i, ClosedTerm X True (t i)

structure Spans (E : TermEvaluation S X) (d : Prop) (x y : ClosedTerm X True s)
    (a : BundledGrassmannHom (categoryAt S s)) : Prop where
  left : x.HasFiniteFibers d
  right : y.HasFiniteFibers d
  src : a.src = E.eval x
  dst : a.dst = E.eval y

namespace InputSquares

variable {a : InputArrows S t}
  {e f : S.LiftedObject (inputContext t)} {u v : InputArrows S t}
  {b : S.LiftedArrow (inputContext t)} {x y : inputTerms X t}

lemma spans (p : InputSquares a e u f v b)
    (h : E.Up d x e u) (k : E.Up d y f v) (i) :
    Spans E d (x i) (y i) (a i) :=
  ⟨h.hasFiniteFibers i, k.hasFiniteFibers i, (p.slot i).bottomLeft.symm.trans (h.leg i).dst,
    (p.slot i).bottomRight.symm.trans (k.leg i).dst⟩

lemma lift (h : E.Up d x e u) (k : E.Up d y f v)
    (w : ∀ i, Spans E d (x i) (y i) (a i)) :
    ∃ b, InputSquares a e u f v b := by
  choose m g using (fun i => CommSquare.fill_top (k.leg i).invertible
    ((h.leg i).dst.trans (w i).src.symm) ((k.leg i).dst.trans (w i).dst.symm))
  obtain ⟨b, l, r, j⟩ := lift_inputs S t e f m
    (fun i => (g i).topLeft.symm.trans (h.leg i).src)
    (fun i => (g i).topRight.symm.trans (k.leg i).src)
  exact ⟨b, l, r, fun i => j i ▸ g i⟩

lemma has (w : ∀ i, Spans E d (x i) (y i) (a i)) :
    ∃ e u f v b, E.Up d x e u ∧ E.Up d y f v ∧ InputSquares a e u f v b := by
  obtain ⟨e, u, h⟩ := exists_up E x (fun i => (w i).left)
  obtain ⟨f, v, k⟩ := exists_up E y (fun i => (w i).right)
  obtain ⟨b, g⟩ := lift h k w
  exact ⟨e, u, f, v, b, h, k, g⟩

lemma unique {b' : S.LiftedArrow (inputContext t)} (p : InputSquares a e u f v b)
    (p' : InputSquares a e u f v b') (k : E.Up d y f v) :
    b = b' :=
  morphism_ext S (p.src.trans p'.src.symm) (p.dst.trans p'.dst.symm)
    (fun i => (p.slot i).unique_top (p'.slot i) (k.leg i).invertible)

lemma link {b' : S.LiftedArrow (inputContext t)} {g} {w a'}
    (p : InputSquares a e u f v b) (q : InputSquares a' f v g w b') :
    ∃ c, InputSquares (fun i => (a i).compTotal (a' i)) e u g w c ∧
      ∀ {y : SiteContexts} (k : inputContext t ⟶ y), leg S c k = (leg S b k).compTotal
        (leg S b' k) := by
  obtain ⟨c, l, r, z⟩ := S.compose_exists b b' (p.dst.trans q.src.symm)
  refine ⟨c, ⟨l.trans p.src, r.trans q.dst, fun i => ?_⟩, z⟩
  rw [slotHom, z]
  exact (p.slot i).chain (q.slot i)

end InputSquares

lemma placementMap_potentialIso {A : DGCat} {a d b c u v u' v' : BundledGrassmannHom A}
    (l : CommutesAtSource a u' u) (r : CommutesAtSource d v v') (m : CommSquare b c u v) :
    CommSquare ((a.compTotal b).compTotal d) c u' v' := by
  have g := (l.chain m).chain r
  rw [l.eq_dst, m.bottomLeft, BundledGrassmannHom.one_compTotal, m.bottomRight,
      BundledGrassmannHom.compTotal_one] at g
  exact g

namespace OperationEvaluation

variable (q : OperationEvaluation E d) (A : StationaryOp t s)

abbrev Communicates (x y : inputTerms X t) (a : InputArrows S t)
    (z : BundledGrassmannHom (categoryAt S s)) : Prop :=
  ∀ {e u f v b}, E.Up d x e u → E.Up d y f v →
    InputSquares a e u f v b →
    CommSquare (leg S b A.arrow) z (q.opIso A x e u) (q.opIso A y f v)

lemma has_outputArrow (x y : inputTerms X t) (a : InputArrows S t) :
    ∃ z, q.Communicates A x y a z := by
  by_cases g : ∀ i, Spans E d (x i) (y i) (a i)
  swap
  · exact ⟨.one (E.eval (A.join x)), fun h k p => (g (p.spans h k)).elim⟩
  obtain ⟨e, u, f, v, b, h, k, p⟩ := InputSquares.has g
  obtain ⟨z, w⟩ := CommSquare.fill_bottom (q.isoFromTo A h).invertible
    ((q.isoFromTo A h).src.trans (p.src ▸ (S.leg_src b _).symm))
    ((q.isoFromTo A k).src.trans (p.dst ▸ (S.leg_dst b _).symm))
  refine ⟨z, ?_⟩
  intro e' u' f' v' b' h' k' p'
  obtain ⟨i, L⟩ := compare_up h' h
  obtain ⟨j, R⟩ := compare_up k k'
  obtain ⟨c, l, r, t⟩ := S.compose_exists i b (L.dst.trans p.src.symm)
  obtain ⟨m, n, o, t'⟩ := S.compose_exists c j ((r.trans p.dst).trans R.src.symm)
  have eq : m = b' := by
    refine InputSquares.unique ⟨(n.trans l).trans L.src, o.trans R.dst, fun i => ?_⟩ p' k'
    rw [slotHom, t', t]
    exact placementMap_potentialIso (L.placementMap i) (R.placementMap i) (p.slot i)
  rw [← eq, leg, t', t]
  exact placementMap_potentialIso (q.placementMap A h' h L) (q.placementMap A k k' R) w

def outputArrow (x y : inputTerms X t) (a : InputArrows S t) :=
  (q.has_outputArrow A x y a).choose

variable {x y z : inputTerms X t} {a a' : InputArrows S t}

lemma outputArrow_spec :
    q.Communicates A x y a (q.outputArrow A x y a) :=
  (q.has_outputArrow A x y a).choose_spec

lemma outputArrow_spans (w : ∀ i, Spans E d (x i) (y i) (a i)) :
    Spans E d (A.join x) (A.join y) (q.outputArrow A x y a) := by
  obtain ⟨_, _, _, _, _, h, k, p⟩ := InputSquares.has w
  have g := q.outputArrow_spec A h k p
  exact ⟨A.join_hasFiniteFibers h.hasFiniteFibers, A.join_hasFiniteFibers k.hasFiniteFibers,
    g.bottomLeft.symm.trans (q.isoFromTo A h).dst, g.bottomRight.symm.trans (q.isoFromTo A k).dst⟩

lemma outputArrow_var (w : ∀ i, Spans E d (x i) (y i) (a i)) (i) :
    q.outputArrow (.var t i) x y a = a i := by
  obtain ⟨_, _, _, _, _, h, k, p⟩ := InputSquares.has w
  apply (q.outputArrow_spec _ h k p).unique_bottom _ (q.isoFromTo _ h).invertible
  rw [q.var _ h, q.var _ k]
  exact p.slot i

lemma outputArrow_sub (B : ∀ i, StationaryOp v (t i)) (sep)
    {x y : inputTerms X v} {a : InputArrows S v}
    (w : ∀ i, Spans E d (x i) (y i) (a i)) :
    q.outputArrow (A.sub B sep) x y a =
      q.outputArrow A (fun i => (B i).join x) (fun i => (B i).join y)
        (fun i => q.outputArrow (B i) x y a) := by

  obtain ⟨e, u, f, v', b, h, k, p⟩ := InputSquares.has w
  apply (q.outputArrow_spec _ h k p).unique_bottom _ (q.isoFromTo _ h).invertible
  rw [q.sub _ _ _ h, q.sub _ _ _ k, ← StationaryOp.cast_arrow, leg, S.send_comp]
  refine q.outputArrow_spec A (q.up B sep h) (q.up B sep k)
    (b := S.send b _) ⟨by rw [S.send_src, p.src], by rw [S.send_dst, p.dst], fun i => ?_⟩
  rw [slotHom_castList]
  exact q.outputArrow_spec _ h k p

lemma outputArrow_one (hx : ∀ i, (x i).HasFiniteFibers d) :
    q.outputArrow A x x (fun i => .one (E.eval (x i))) =
      .one (E.eval (A.join x)) := by
  obtain ⟨_, _, _, _, _, h, k, p⟩ := InputSquares.has (fun i =>
    show Spans E d (x i) (x i) (.one (E.eval (x i))) from
      ⟨hx i, hx i, rfl, rfl⟩)
  apply (q.outputArrow_spec A h k p).unique_bottom _ (q.isoFromTo _ h).invertible
  rw [← (q.isoFromTo A h).dst]
  refine q.placementMap A h k ⟨p.src, p.dst, fun i => ?_⟩
  rw [CommutesAtSource, (h.leg i).dst]
  exact p.slot i

lemma outputArrow_link (w : ∀ i, Spans E d (x i) (y i) (a i))
    (w' : ∀ i, Spans E d (y i) (z i) (a' i)) :
    q.outputArrow A x z (fun i => (a i).compTotal (a' i)) =
      (q.outputArrow A x y a).compTotal (q.outputArrow A y z a') := by

  obtain ⟨_, _, _, _, _, h, k, p⟩ := InputSquares.has w
  obtain ⟨_, _, r⟩ := exists_up E z (fun i => (w' i).right)
  obtain ⟨_, p'⟩ := InputSquares.lift k r w'
  obtain ⟨_, s, j⟩ := p.link p'
  apply (q.outputArrow_spec A h r s).unique_bottom _ (q.isoFromTo _ h).invertible
  rw [j]
  exact (q.outputArrow_spec A h k p).chain (q.outputArrow_spec A k r p')

end OperationEvaluation

end

end OAI.Geometry.Skein.WeightedTangle.Realization
