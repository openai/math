import OAI.CategoryTheory.DG.CoherentSections.Existence
import OAI.Geometry.Skein.WeightedTangle.Realization.MovingPresentations

/-!
Pasting commuting squares gives naturality and substitution laws for arrows transported by a partial
evaluation.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.BarGluing
  OAI.CategoryTheory.DG.CoherentSections
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita

variable {A B : DGCat} {x y z : A.Obj} {u v a b : BundledGrassmannHom A}

namespace Geometry.Skein.WeightedTangle.Realization.IsoFromTo

lemma one (x : A.Obj) : IsoFromTo (.one x) x x :=
  ⟨rfl, rfl, (inversePair_one x).invertible⟩

lemma meet (p : IsoFromTo u x y) (q : IsoFromTo v y z) : u.dst = v.src :=
  p.dst.trans q.src.symm

lemma link (p : IsoFromTo u x y) (q : IsoFromTo v y z) :
    IsoFromTo (u.compTotal v) x z :=
  ⟨p.src, q.dst, p.invertible.compose q.invertible (p.meet q)⟩

lemma symm (p : IsoFromTo u x y) : IsoFromTo (inverseOrSelf u) y x :=
  ⟨p.invertible.partner.at_dst.symm.trans p.dst,
    p.invertible.partner.at_src.trans p.src, p.invertible.of_inverseOrSelf⟩

lemma run (p : IsoFromTo u x y) (f : A ⟶ B) :
    IsoFromTo (u.map f) (f.obj x) (f.obj y) :=
  ⟨congrArg f.obj p.src, congrArg f.obj p.dst, p.invertible.pushforward f⟩

lemma lit {r : Bool} {u : BundledGrassmannHom ((variance r).obj A)} {x y}
    (p : IsoFromTo u x y) :
    IsoFromTo (orientIso r u) (orientObj r x) (orientObj r y) :=
  ⟨by rw [orientIso_src _ p.invertible,p.src],
    by rw [orientIso_dst _ p.invertible,p.dst],p.invertible.orient r⟩

lemma mono (p : IsoFromTo u x y) : u.Homogeneous 0 :=
  p.invertible.partner.homogeneous

abbrev val (p : IsoFromTo u x y) : A.bundled.cohomology x y :=
  u.coeff p.src p.dst

lemma gr (p : IsoFromTo u x y) : Morita.Homogeneous 0 p.val :=
  p.mono.coeff _ _

lemma plain_val (p : IsoFromTo u x y) : BundledGrassmannHom.plain p.val = u :=
  p.mono.plain _ _

lemma cancel (p : IsoFromTo u x y) (q : IsoFromTo v y x) (h : u.compTotal v = .one x) :
    q.val ⋄ p.val = A.bundled.one x := by
  apply (BundledGrassmannHom.plain_inj (q.gr.mul p.gr)
      ((Morita.IndexedCategory.ofCategory A).one_degree x) rfl rfl).mp
  rw [← BundledGrassmannHom.plain_compTotal p.gr q.gr rfl rfl, p.plain_val, q.plain_val, h]
  rfl

def iso (p : IsoFromTo u x y) : A.bundled.Iso x y where
  val := p.val
  inv := p.symm.val
  degree := p.gr
  inv_degree := p.symm.gr
  inverse_laws :=
    ⟨p.symm.cancel p (by rw [p.invertible.partner.right_inv, p.symm.src]),
     p.cancel p.symm (by rw [p.invertible.partner.left_inv,p.src])⟩

lemma of_iso (i : A.bundled.Iso x y) : IsoFromTo (BundledGrassmannHom.plain i.val) x y :=
  ⟨rfl, rfl, (inversePair_iso i).invertible⟩

end Geometry.Skein.WeightedTangle.Realization.IsoFromTo

open OAI.Geometry.Skein.WeightedTangle.Realization

namespace CategoryTheory.DG.CoherentSections.CommSquare

-- Square u a b v.

lemma transpose (p : CommSquare u v a b) : CommSquare a b u v :=
  ⟨p.topLeft.symm, p.topRight.symm, p.bottomLeft.symm, p.bottomRight.symm, p.w.symm⟩

lemma stack {v' a' b' : BundledGrassmannHom A} (p : CommSquare u v a b)
    (q : CommSquare v v' a' b') :
    CommSquare u v' (a.compTotal a') (b.compTotal b') :=
  (p.transpose.chain q.transpose).transpose

lemma verticalId (u : BundledGrassmannHom A) : CommSquare u u (.one u.src) (.one u.dst) :=
  (CommSquare.identity u).transpose

lemma reverseVertical (p : CommSquare u v a b) (ha : Invertible a) (hb : Invertible b) :
    CommSquare v u (inverseOrSelf a) (inverseOrSelf b) :=
  (p.transpose.reverseHorizontal ha hb).transpose

lemma unique_top {w : BundledGrassmannHom A} (p : CommSquare u v a b) (q : CommSquare w v a b)
    (h : Invertible b) :
    u = w :=
  p.transpose.unique q.transpose h

lemma unique_bottom {w : BundledGrassmannHom A} (p : CommSquare u v a b) (q : CommSquare u w a b)
    (h : Invertible a) :
    v = w :=
  h.solve_left v w p.bottomLeft q.bottomLeft (p.w.trans q.w.symm)

lemma fill_top (h : Invertible b) (l : a.dst = v.src) (r : b.dst = v.dst) :
    ∃ u, CommSquare u v a b := by
  obtain ⟨w, p⟩ := CommSquare.fill h l.symm r.symm
  exact ⟨w, p.transpose⟩

lemma fill_bottom (h : Invertible a) (l : a.src = u.src) (r : b.src = u.dst) :
    ∃ v, CommSquare u v a b :=
  ⟨(inverseOrSelf a).compTotal (u.compTotal b), l, h.partner.at_dst, r, rfl, h.partner.cancel _
    (h.partner.at_src.trans l)⟩

lemma top_formula (p : CommSquare u v a b) (h : Invertible b) :
    u = (a.compTotal v).compTotal (inverseOrSelf b) := by
  rw [p.w, h.partner.cancel' _ p.topRight.symm]

lemma bottom_formula (p : CommSquare u v a b) (h : Invertible a) :
    v = (inverseOrSelf a).compTotal (u.compTotal b) := by
  rw [← p.w, h.partner.flip.cancel _ p.bottomLeft]

lemma invertible_top (p : CommSquare u v a b)
    (ha : Invertible a) (hb : Invertible b) (hv : Invertible v) :
    Invertible u := by
  rw [p.top_formula hb]
  exact (ha.compose hv p.bottomLeft).compose hb.of_inverseOrSelf
    (p.bottomRight.symm.trans hb.partner.at_dst)

end CategoryTheory.DG.CoherentSections.CommSquare

namespace Geometry.Skein.WeightedTangle.Realization.CommutesAtSource

lemma one (a : BundledGrassmannHom A) : CommutesAtSource (.one a.src) a a :=
  CommSquare.identity a

lemma eq_dst (p : CommutesAtSource u a b) : a.dst = b.dst :=
  p.bottomRight.symm

lemma eq_left (p : CommutesAtSource u a b) : u.compTotal b = a :=
  p.w.symm.trans (BundledGrassmannHom.compTotal_one _)

lemma of_link (e : u.dst = b.src) : CommutesAtSource u (u.compTotal b) b :=
  ⟨rfl, rfl, e.symm, rfl, BundledGrassmannHom.compTotal_one _⟩

lemma trans {c : BundledGrassmannHom A} (p : CommutesAtSource u a b) (q : CommutesAtSource v b c) :
    CommutesAtSource (u.compTotal v) a c := by
  have k := p.chain q
  erw [← p.eq_dst, BundledGrassmannHom.compTotal_one (.one a.dst)] at k
  exact k

lemma extend (p : CommutesAtSource u a b) {c : BundledGrassmannHom A} (e : a.dst = c.src) :
    CommutesAtSource u (a.compTotal c) (b.compTotal c) :=
  p.stack (by rw [e]; exact CommSquare.identity c)

lemma invertible (p : CommutesAtSource u a b) (ha : Invertible a) (hb : Invertible b) :
    Invertible u :=
  p.invertible_top ha hb (inversePair_one _).invertible

lemma fill (h : Invertible b) (e : a.dst = b.dst) :
    ∃ u, CommutesAtSource u a b :=
  CommSquare.fill_top h rfl e.symm

lemma eq_top {v : BundledGrassmannHom A} (p : CommutesAtSource u a b) (q : CommutesAtSource v a b)
    (h : Invertible b) :
    u = v :=
  p.unique_top q h

lemma eq_ini {c : BundledGrassmannHom A} (p : CommutesAtSource u a b) (q : CommutesAtSource u c b) :
    a = c :=
  p.eq_left.symm.trans q.eq_left

end Geometry.Skein.WeightedTangle.Realization.CommutesAtSource

end

end OAI

namespace OAI.Geometry.Skein.WeightedTangle.Realization.ExtendEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
  OAI.CategoryTheory.DG.CoherentSections
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita

universe w
variable {S : SectionSystem.{w} SiteContexts} {X : Labels} {E : TermEvaluation S X}
variable {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {a : Site N}
    {t : ∀ i, Site (L i)} {v : ∀ i, Site (R i)}

structure At (E : TermEvaluation S X) (b : BundledGrassmannHom (categoryAt S s))
    (x y : ClosedTerm X True s) :
    Prop where
  src : b.src = E.eval x
  dst : b.dst = E.eval y

namespace At
variable {b c : BundledGrassmannHom (categoryAt S s)} {x y z : ClosedTerm X True s}

lemma link (p : At E b x y) (q : At E c y z) : At E (b.compTotal c) x z :=
  ⟨p.src, q.dst⟩

def coefficient (p : At E b x y) (i : Grassmann.Support) : Arrow E.interpretation s :=
  E.interpretation.arrow x y (Grassmann.coeff i (b.asHom p.src p.dst))

lemma ext (p : At E b x y) (q : At E c x y) (h : ∀ i, p.coefficient i = q.coefficient i) :
    b = c := by
  have e : b.asHom p.src p.dst = c.asHom q.src q.dst :=
    Grassmann.ext (fun i => Interpretation.arrow_injective (C := E.interpretation) x y (h i))
  exact (b.put_asHom p.src p.dst).symm.trans
    ((congrArg BundledGrassmannHom.put e).trans (c.put_asHom q.src q.dst))

lemma ticks {x' y'} (p : At E b x y) (q : At E c x' y')
    (hx : x = x') (hy : y = y') (h : ∀ i, p.coefficient i = q.coefficient i) : b = c := by
  cases hx; cases hy
  exact p.ext q h

lemma extract_put (p : At E b x y)
    {u : GrassmannHomH (categoryAt S s) (E.eval x) (E.eval y)} (h : b = BundledGrassmannHom.put u) :
    b.asHom p.src p.dst = u := by cases h; rfl

lemma coefficient_link_l (p : At E b x y) (q : At E c y z) (m : c.Homogeneous 0) (i) :
    (p.link q).coefficient i = q.coefficient ∅ * p.coefficient i := by
  unfold coefficient
  rw [← Interpretation.arrow_mul]
  refine congrArg (E.interpretation.arrow x z) ?_
  rw [(p.link q).extract_put ((congrArg₂ BundledGrassmannHom.compTotal
          (b.put_asHom p.src p.dst).symm
    (m.plain q.src q.dst).symm).trans (BundledGrassmannHom.put_compTotal ..))]
  rw [GrassmannH.mul, GrassmannH.post_pure_left _ (m.coeff q.src q.dst)]
  rfl

lemma coefficient_link_r (p : At E b x y) (q : At E c y z) (m : b.Homogeneous 0) (i) :
    (p.link q).coefficient i = q.coefficient i * p.coefficient ∅ := by
  unfold coefficient
  rw [← Interpretation.arrow_mul]
  refine congrArg (E.interpretation.arrow x z) ?_
  rw [(p.link q).extract_put ((congrArg₂ BundledGrassmannHom.compTotal (m.plain p.src p.dst).symm
    (c.put_asHom q.src q.dst).symm).trans (BundledGrassmannHom.put_compTotal ..))]
  rw [GrassmannH.mul, GrassmannH.post_pure_right _ _ (m.coeff p.src p.dst)]
  rfl

lemma coefficient_congr {x' y'} (p : At E b x y) (q : At E b x' y')
    (hx : x = x') (hy : y = y') (i) : p.coefficient i = q.coefficient i := by cases hx; cases hy; rfl

lemma adjust {x' y'} (p : At E b x y) (hx : x = x') (hy : y = y') : At E b x' y' := by
  cases hx; cases hy; exact p

end At

lemma at_of {x y} {b : BundledGrassmannHom (categoryAt S s)}
    (p : IsoFromTo b (E.eval x) (E.eval y)) : At E b x y :=
  ⟨p.src, p.dst⟩

variable (W : FunctorialAction E.interpretation)
section
variable (A : Context X True s a)

open scoped Classical in
def mapBundled (x y : ClosedTerm X True s) (b : BundledGrassmannHom (categoryAt S s)) :
    BundledGrassmannHom (categoryAt S a) :=
  BundledGrassmannHom.put (GrassmannH.map (W.act (x := x) (y := y) A)
    (if p : At E b x y then b.asHom p.src p.dst else 0))

lemma mapBundled_at (x y b) : At E (mapBundled W A x y b) (A.fill x) (A.fill y) := ⟨rfl, rfl⟩

variable {b c : BundledGrassmannHom (categoryAt S s)} {x y z : ClosedTerm X True s}

lemma mapBundled_eq (p : At E b x y) :
    mapBundled W A x y b = BundledGrassmannHom.put (GrassmannH.map (W.act (x := x) (y := y) A)
        (b.asHom p.src p.dst)) := by
  rw [mapBundled, dite_eq_left p]

lemma mapBundled_put (x y) (u : GrassmannHomH (categoryAt S s) (E.eval x) (E.eval y)) :
    mapBundled W A x y (.put u) = BundledGrassmannHom.put (GrassmannH.map
        (W.act (x := x) (y := y) A) u) :=
  mapBundled_eq W A ⟨rfl, rfl⟩

lemma mapBundled_mono (p : At E b x y) (m : b.Homogeneous 0) :
    (mapBundled W A x y b).Homogeneous 0 := by
  rw [← m.plain p.src p.dst, BundledGrassmannHom.plain, mapBundled_put, GrassmannH.map_pure]
  exact BundledGrassmannHom.plain_homogeneous ((W.act _).map_degree (m.coeff ..))

lemma mapBundled_one (x : ClosedTerm X True s) :
    mapBundled W A x x (.one (E.eval x)) = .one (E.eval (A.fill x)) := by
  rw [BundledGrassmannHom.one, mapBundled_put, GrassmannH.ident, GrassmannH.one,
      GrassmannH.map_pure, W.act_one]
  rfl

lemma mapBundled_link (p : At E b x y) (q : At E c y z) :
    mapBundled W A x z (b.compTotal c) = (mapBundled W A x y b).compTotal
      (mapBundled W A y z c) := by
  rw [← b.put_asHom p.src p.dst, ← c.put_asHom q.src q.dst, BundledGrassmannHom.put_compTotal,
      mapBundled_put, mapBundled_put, mapBundled_put, BundledGrassmannHom.put_compTotal]
  exact congrArg BundledGrassmannHom.put (GrassmannH.post_nat (W.act_mul A) _ _)

lemma mapBundled_isoFromTo (p : IsoFromTo b (E.eval x) (E.eval y)) :
    IsoFromTo (mapBundled W A x y b) (E.eval (A.fill x)) (E.eval (A.fill y)) := by
  have r := at_of p
  have s := at_of p.symm
  have m : InversePair (mapBundled W A x y b) (mapBundled W A y x (inverseOrSelf b)) :=
    ⟨mapBundled_mono W A r p.mono, mapBundled_mono W A s p.symm.mono, rfl, rfl,
     by rw [← mapBundled_link W A r s,p.invertible.partner.left_inv,p.src,mapBundled_one]; rfl,
     by rw [← mapBundled_link W A s r,p.invertible.partner.right_inv,p.symm.src,mapBundled_one]; rfl⟩
  exact ⟨rfl, rfl, m.invertible⟩

lemma mapBundled_coefficient (p : At E b x y) (i) :
    (mapBundled_at W A x y b).coefficient i = W.applyContext A (p.coefficient i) := by
  unfold At.coefficient
  rw [(mapBundled_at ..).extract_put (mapBundled_eq W A p)]
  rfl

lemma mapBundled_id (p : At E b x y) :
    mapBundled W (.id X s) x y b = b := by
  apply (mapBundled_at ..).ticks p (Context.fill_id _) (Context.fill_id _)
  intro i; rw [mapBundled_coefficient W _ p, W.applyContext_id]

lemma mapBundled_pre {T : Manifold.Collars.CollaredPiece 2} {z : Site T} (B : Context X True a z)
    (p : At E b x y) :
    mapBundled W (B.pre A) x y b = mapBundled W B (A.fill x) (A.fill y) (mapBundled W A x y b) := by
  apply (mapBundled_at ..).ticks (mapBundled_at ..) (Context.fill_pre ..) (Context.fill_pre ..)
  intro i; rw [mapBundled_coefficient W _ p, mapBundled_coefficient W _ (mapBundled_at ..), mapBundled_coefficient W _ p, W.applyContext_pre]

variable {C : Interpretation X}
local notation "Str" => Arrow

private inductive ComposableTriple {t : Site N} : Str C t → Str C t → Str C t → Prop
| sum (x y : ClosedTerm X True t) (u v : C.homology x y) :
    ComposableTriple (C.arrow x y u) (C.arrow x y v) (C.arrow x y (u+v))

private lemma ComposableTriple.applyContext {u v w : Str C s} (A : Context X True s a)
    (V : ContextAction C)
    (p : ComposableTriple u v w) : ComposableTriple (V.applyContext A u) (V.applyContext A v)
      (V.applyContext A w) := by
  obtain ⟨x, y, o, p⟩ := p
  unfold ContextAction.applyContext
  change ComposableTriple _ _ (C.arrow _ _ (V.act (x := x) (y := y) A (o+p)))
  rw [map_add]
  exact .sum ..

private lemma ComposableTriple.post {u v w : Str C s} (a : Str C s) (p : ComposableTriple u v w) :
    ComposableTriple (a * u) (a * v) (a * w) := by
  obtain ⟨x, y, o, p⟩ := p
  simp only [HMul.hMul, Mul.mul, Interpretation.arrow]
  rw [map_add, map_add]
  exact .sum ..

private lemma ComposableTriple.before {u v w : Str C s} (a : Str C s) (p : ComposableTriple u v w) :
    ComposableTriple (u * a) (v * a) (w * a) := by
  obtain ⟨x, y, o, p⟩ := p
  simp only [HMul.hMul, Mul.mul, Interpretation.arrow]
  rw [map_add, LinearMap.add_apply]
  exact .sum ..

private lemma ComposableTriple.eq {u v w u' v' w' : Str C s} (p : ComposableTriple u v w)
    (q : ComposableTriple u' v' w')
    (hu : u = u') (hv : v = v') : w = w' := by
  cases p; cases q; cases hu; cases hv; rfl

lemma actions_commute (B : StationaryOp t s) (x y : ∀ k, ClosedTerm X True (t k)) (i j : B.dom)
    (ne : i.val ≠ j.val)
    (rest : ∀ k, k ≠ i.val → k ≠ j.val → x k = y k)
    (u : Str E.interpretation (t i)) (v : Str E.interpretation (t j))
    (sx : u.src = x i) (sy : u.tgt = y i) (tx : v.src = x j) (ty : v.tgt = y j)
    (g : v.grade 0) :
    W.applyContext (B.partialContext y i) u * W.applyContext (B.partialContext x j) v =
      W.applyContext (B.partialContext y j) v * W.applyContext (B.partialContext x i) u := by
  obtain ⟨x', y', a⟩ := u
  change x' = _ at sx; subst x'
  change y' = _ at sy; subst y'
  induction a using (E.interpretation.complex (x i) (y i)).coh.cx.toGrading.induction with
  | H _ a p =>
    rw [W.swap (B.term X) (fun k => x k) (fun k => y k)
      (i := i) (j := j) (Subtype.val_injective.ne_iff.mp ne)
      (fun k ki kj => rest k (Subtype.val_injective.ne ki) (Subtype.val_injective.ne kj))
      (E.interpretation.arrow _ _ a) v rfl rfl tx ty p g, koszulSign_zero]
    change E.interpretation.arrow _ _ ((1 : ℂ) • _) = _
    rw [one_smul]
  | A a b ha hb =>
    have r := ComposableTriple.sum (C := E.interpretation) (x i) (y i) a b
    exact ((r.applyContext _ _).before _).eq ((r.applyContext _ _).post _) ha hb

end

abbrev InputTerms (X : Labels) (t : ∀ i, Site (L i)) :=
  ∀ i, ClosedTerm X True (t i)

abbrev EqualExcept (i : Fin n) (x y : InputTerms X t) : Prop :=
  ∀ k, k ≠ i → x k = y k

variable (B : StationaryOp t s) (i : B.dom)

lemma partialContext_equalExcept {x y : InputTerms X t} (r : EqualExcept i x y) :
    B.partialContext x i = B.partialContext y i :=
  (B.term X).partialSubstitution_eq _ i _ (fun k h => (r k.val (Subtype.val_injective.ne h)).symm)

def transportHom (x y : InputTerms X t) (b : BundledGrassmannHom (categoryAt S (t i))) :=
  mapBundled W (B.partialContext x i) (x i) (y i) b

variable {x y : InputTerms X t}

lemma transportHom_at (r : EqualExcept i x y) (b) :
    At E (transportHom W B i x y b) (B.join x) (B.join y) :=
  (mapBundled_at ..).adjust (B.partialContext_fill_self x i) (B.partialContext_fill x y i r)

lemma transportHom_isoFromTo (r : EqualExcept i x y) {b}
    (p : IsoFromTo b (E.eval (x i)) (E.eval (y i))) :
    IsoFromTo (transportHom W B i x y b) (E.eval (B.join x)) (E.eval (B.join y)) := by
  rw [← B.partialContext_fill_self x i, ← B.partialContext_fill x y i r]
  exact mapBundled_isoFromTo W _ p

lemma transportHom_coefficient' (r : EqualExcept i x y) {b} (p : At E b (x i) (y i)) (k) :
    (transportHom_at W B i r b).coefficient k = W.applyContext (B.partialContext x i)
      (p.coefficient k) :=
  ((mapBundled_at ..).coefficient_congr (transportHom_at W B i r b)
    (B.partialContext_fill_self x i) (B.partialContext_fill x y i r) k).symm.trans (mapBundled_coefficient W _ p k)

lemma transportHom_coefficient (r : EqualExcept i x y) {b a d} (p : At E b a d)
    (hx : a = x i) (hy : d = y i) (k) :
    (transportHom_at W B i r b).coefficient k = W.applyContext (B.partialContext x i)
      (p.coefficient k) := by
  subst a d; exact transportHom_coefficient' W B i r p k

lemma transportHom_naturality (j : B.dom) (ne : i.val ≠ j.val)
    {z d : InputTerms X t}
    (t : EqualExcept i x y) (b : EqualExcept i z d) (l : EqualExcept j x z) (r : EqualExcept j y d)
    {u v} (hu : At E u (x i) (y i)) (hv : At E v (x j) (z j)) (m : v.Homogeneous 0) :
    CommSquare (transportHom W B i x y u) (transportHom W B i z d u)
      (transportHom W B j x z v) (transportHom W B j y d v) := by
  have T := transportHom_at W B i t u
  have L := transportHom_at W B j l v
  have R := transportHom_at W B j r v
  have D := transportHom_at W B i b u
  refine ⟨L.src.trans T.src.symm, L.dst.trans D.src.symm, R.src.trans T.dst.symm,
    R.dst.trans D.dst.symm, (L.link D).ext (T.link R) (fun k => ?_)⟩

  rw [L.coefficient_link_r D (mapBundled_mono W _ hv m), T.coefficient_link_l R
      (mapBundled_mono W _ (hv.adjust (t j ne.symm) (b j ne.symm)) m),
      transportHom_coefficient' W B i t hu, transportHom_coefficient' W B j l hv,
      transportHom_coefficient W B i b hu (l i ne) (r i ne), transportHom_coefficient W B j r hv (t j ne.symm) (b j ne.symm),
      partialContext_equalExcept B i b, partialContext_equalExcept B j r]
  exact actions_commute W B x d i j ne (fun k ki kj => (t k ki).trans (r k kj))
    _ _ rfl (r i ne) rfl (b j ne.symm) (m.coeff ..)

lemma transportHom_parallel {z d : InputTerms X t}
    (t : EqualExcept i x y) (_b : EqualExcept i z d) (l : EqualExcept i x z)
      (_r : EqualExcept i y d)
    {u v m n} (g : CommSquare u v m n) (p : At E m (x i) (z i)) (q : At E n (y i) (d i)) :
    CommSquare (transportHom W B i x y u) (transportHom W B i z d v)
      (transportHom W B i x z m) (transportHom W B i y d n) := by
  rw [transportHom, transportHom, transportHom, transportHom, ← partialContext_equalExcept B i t,
      ← partialContext_equalExcept B i l]
  have a : At E u (x i) (y i) := ⟨g.topLeft.symm.trans p.src, g.topRight.symm.trans q.src⟩
  have b : At E v (z i) (d i) := ⟨g.bottomLeft.symm.trans p.dst, g.bottomRight.symm.trans q.dst⟩
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [← mapBundled_link W _ p b, ← mapBundled_link W _ a q, g.w]

lemma transportHom_one (x : InputTerms X t) :
    transportHom W B i x x (.one (E.eval (x i))) = .one (E.eval (B.join x)) := by
  rw [transportHom, mapBundled_one, B.partialContext_fill_self]

lemma transportHom_congr {z d : InputTerms X t}
    (r : ∀ j : B.dom, x j = z j) (h : y i = d i) (u) :
    transportHom W B i x y u = transportHom W B i z d u := by
  have e : B.partialContext x i = B.partialContext z i :=
    (B.term X).partialSubstitution_eq _ i _ (fun j _ => (r j).symm)
  rw [transportHom, transportHom, r i, h, e]

lemma join_congr (r : ∀ j : B.dom, x j = y j) :
    B.join x = B.join y := congrArg (B.term X).plug (funext r)

lemma transportHom_var (k) {u} (p : At E u (x k) (y k)) :
    transportHom W (.var t k) ⟨k, rfl⟩ x y u = u := by
  have e : Context.id X (t k) = (StationaryOp.var t k).partialContext x ⟨k, rfl⟩ :=
    Term.test_partialSubstitution ((StationaryOp.var t k).term X) (fun j => x j) ⟨k, rfl⟩ _ ((Context.id_e ..).trans (StationaryOp.inputPlacement_var k).symm)
      ((Context.fill_id _).trans (StationaryOp.var_join k x).symm)
  rw [transportHom, ← e]
  exact mapBundled_id W p

variable (C : ∀ i, StationaryOp v (t i)) (h : DisjointSupports fun i => (C i).dom) (j : (C i).dom)

lemma partialContext_sub (x : InputTerms X v) :
    (B.sub C h).partialContext x (B.inc C h i j) =
    (B.partialContext (fun k => (C k).join x) i).pre ((C i).partialContext x j) := by
  apply Context.test (x j) (x j)
  · unfold StationaryOp.partialContext
    rw [Term.partialSubstitution_placements, Context.pre_e, Term.partialSubstitution_placements,
        Term.partialSubstitution_placements, B.term_sub, Term.splice_placements]
  · rw [Context.fill_pre, (C i).partialContext_fill_self]
    exact ((B.sub C h).partialContext_fill_self ..).trans
      ((B.sub_join C h x).trans (B.partialContext_fill_self ..).symm)

lemma transportHom_sub {x y : InputTerms X v} (r : EqualExcept j x y) {u}
    (p : At E u (x j) (y j)) :
    transportHom W (B.sub C h) (B.inc C h i j) x y u =
    transportHom W B i (fun k => (C k).join x) (fun k => (C k).join y)
      (transportHom W (C i) j x y u) := by
  rw [transportHom, partialContext_sub]
  change mapBundled W _ (x j) (y j) _ = _
  rw [mapBundled_pre W _ _ p, (C i).partialContext_fill_self, (C i).partialContext_fill x y j r]
  rfl

end

end OAI.Geometry.Skein.WeightedTangle.Realization.ExtendEvaluation
