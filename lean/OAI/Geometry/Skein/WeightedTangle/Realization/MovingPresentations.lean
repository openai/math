import OAI.CategoryTheory.DG.CoherentSections.SectionSystem
import OAI.Geometry.Skein.WeightedTangle.Realization.StationaryOperations

/-!
Finite input lists present operations varying over a prism. Their evaluations carry comparison
isomorphisms on the fibers.
-/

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

structure IsoFromTo {A : DGCat} (m : BundledGrassmannHom A) (x y : A.Obj) : Prop where
  src : m.src = x
  dst : m.dst = y
  invertible : Invertible m

abbrev categoryAt (S : SectionSystem.{w} SiteContexts) (s : Site M) :=
  S.dgFiber (oneSite s)

structure TermEvaluation (S : SectionSystem.{w} SiteContexts) (X : Labels) where
  eval {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) : (categoryAt S s).Obj

variable {S : SectionSystem.{w} SiteContexts}

abbrev TermEvaluation.interpretation (E : TermEvaluation S X) : Interpretation X where
  category s := (categoryAt S s).bundled
  eval := E.eval

abbrev slotVal (S : SectionSystem.{w} SiteContexts) (e : S.LiftedObject (inputContext t)) (i) :
    (categoryAt S (t i)).Obj :=
  S.objectVal (S.push e (slotAt t i))

abbrev slotHom (S : SectionSystem.{w} SiteContexts) (s : S.LiftedArrow (inputContext t)) (i) :
    BundledGrassmannHom (categoryAt S (t i)) :=
  S.arrowVal (S.send s (slotAt t i))

structure TermEvaluation.Up (E : TermEvaluation S X) (d : Prop) (x : ∀ i, ClosedTerm X True (t i))
    (e : S.LiftedObject (inputContext t)) (u : ∀ i, BundledGrassmannHom (categoryAt S (t i))) :
      Prop where
  hasFiniteFibers (i) : (x i).HasFiniteFibers d
  leg (i) : IsoFromTo (u i) (slotVal S e i) (E.eval (x i))

abbrev CommutesAtSource {A : DGCat} (b u v : BundledGrassmannHom A) : Prop :=
  CommSquare b (.one u.dst) u v

/-- Coherent substitution of leg isomorphisms. -/
structure OperationEvaluation (E : TermEvaluation S X) (d : Prop) where
  opIso {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    (A : StationaryOp t s) (x : ∀ i, ClosedTerm X True (t i)) (e : S.LiftedObject (inputContext t))
    (u : ∀ i, BundledGrassmannHom (categoryAt S (t i))) :
    BundledGrassmannHom (categoryAt S s)

  isoFromTo {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {s : Site M} {t : ∀ i, Site (L i)} (A : StationaryOp t s) {x e u}
    (h : E.Up d x e u) :
    IsoFromTo (opIso A x e u) (S.objectVal (S.push e A.arrow)) (E.eval (A.join x))

  var {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)} (i) {x e u}
    (h : E.Up d x e u) :
    opIso (.var t i) x e u = u i

  sub {M : Manifold.Collars.CollaredPiece 2} {n m : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {R : Fin m → Manifold.Collars.CollaredPiece 2}
    {s : Site M} {t : ∀ i, Site (L i)} {v : ∀ i, Site (R i)}
    (A : StationaryOp t s) (B : ∀ i, StationaryOp v (t i)) (h) {x e u}
    (k : E.Up d x e u) :
    opIso (A.sub B h) x e u =
      opIso A (fun i => (B i).join x) (S.push e (castList B h)) (fun i => opIso (B i) x e u)

  stable {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {s : Site M} {t : ∀ i, Site (L i)}
    (A : StationaryOp t s) {x} (b : S.LiftedArrow (inputContext t)) {u v}
    (h : E.Up d x (S.src b) u) (k : E.Up d x (S.dst b) v)
    (g : ∀ i, CommutesAtSource (slotHom S b i) (u i) (v i)) :
    CommutesAtSource (S.arrowVal (S.send b A.arrow))
      (opIso A x (S.src b) u) (opIso A x (S.dst b) v)

abbrev StationaryOp.partialContext (A : StationaryOp t s) (x : ∀ i, ClosedTerm X True (t i))
    (i : A.dom) :
    Context X True (t i) s :=
  (A.term X).partialSubstitution (fun j => x j) i

variable {E : TermEvaluation S X}

/-- `OperationEvaluation` computes whiskering. -/
def OperationEvaluation.Valid (Q : OperationEvaluation E d) (W : ContextAction E.interpretation) :
    Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {s : Site M} {t : ∀ i, Site (L i)} (A : StationaryOp t s)
    {x y : ∀ j, ClosedTerm X True (t j)} (i : A.dom) (_r : ∀ j, j ≠ i.val → x j = y j)
    (b : S.LiftedArrow (inputContext t)) {u v}
    (_h : E.Up d x (S.src b) u) (_k : E.Up d y (S.dst b) v)
    (_fixed : ∀ j, j ≠ i.val → CommutesAtSource (slotHom S b j) (u j) (v j))
    (z : GrassmannH (E.interpretation.complex (x i) (y i)))
    (_leg : CommSquare (slotHom S b i)
      (BundledGrassmannHom.put (x := E.eval (x i)) (y := E.eval (y i)) z) (u i) (v i)),
    CommSquare (S.arrowVal (S.send b A.arrow))
      (BundledGrassmannHom.put (x := E.eval ((A.partialContext x i).fill (x i)))
          (y := E.eval ((A.partialContext x i).fill (y i)))
        (GrassmannH.map (W.act (x := x i) (y := y i) (A.partialContext x i)) z))
      (Q.opIso A x (S.src b) u) (Q.opIso A y (S.dst b) v)

lemma StationaryOp.partialContext_fill (A : StationaryOp t s) (x y : ∀ j, ClosedTerm X True (t j))
    (i : A.dom) (h : ∀ j, j ≠ i.val → x j = y j) :
    (A.partialContext x i).fill (y i) = A.join y :=
  (A.term X).fill_partialSubstitution_at _ i _ fun j ne =>
    (h j (fun e => ne (Subtype.ext e))).symm

lemma StationaryOp.partialContext_fill_self (A : StationaryOp t s)
    (x : ∀ j, ClosedTerm X True (t j)) (i : A.dom) :
    (A.partialContext x i).fill (x i) = A.join x :=
  A.partialContext_fill _ _ _ fun _ _ => rfl

lemma StationaryOp.partialContext_hasFiniteFibers (A : StationaryOp t s)
    {x : ∀ j, ClosedTerm X True (t j)}
    (h : ∀ j, (x j).HasFiniteFibers d) (i : A.dom) :
    (A.partialContext x i).HasFiniteFibers d :=
  (A.term_hasFiniteFibers X d).partialSubstitution (fun j => h j) i

lemma slotVal_castList
    (B : ∀ i, StationaryOp v (t i)) (h)
    (e : S.LiftedObject (inputContext v)) (i) :
    slotVal S (S.push e (castList B h)) i = S.objectVal (S.push e (B i).arrow) := by
  rw [slotVal, ← S.push_comp, StationaryOp.cast_slotAt]

lemma slotHom_castList
    (B : ∀ i, StationaryOp v (t i)) (h)
    (b : S.LiftedArrow (inputContext v)) (i) :
    slotHom S (S.send b (castList B h)) i = S.arrowVal (S.send b (B i).arrow) := by
  rw [slotHom, ← S.send_comp, StationaryOp.cast_slotAt]

lemma OperationEvaluation.up (Q : OperationEvaluation E d)
    (B : ∀ i, StationaryOp v (t i)) (h)
    {x e u} (hx : E.Up d x e u) :
    E.Up d (fun i => (B i).join x) (S.push e (castList B h)) (fun i => Q.opIso (B i) x e u) where
  hasFiniteFibers i := (B i).join_hasFiniteFibers hx.hasFiniteFibers
  leg i := by rw [slotVal_castList]; exact Q.isoFromTo (B i) hx

structure LabelAssignment (S : SectionSystem.{w} SiteContexts) (X : Labels) where
  admitLabel {M : Manifold.Collars.CollaredPiece 2} {s : Site M} : X s → (categoryAt S s).Obj

structure FiniteLabels (X : Labels) where
  arity : ℕ
  chamber : Fin arity → Manifold.Collars.CollaredPiece 2
  site : ∀ i, Site (chamber i)
  name : ∀ i, X (site i)

abbrev FiniteLabels.line (d : FiniteLabels X) (i) : ClosedTerm X True (d.site i) :=
  ClosedTerm.atom X (d.name i)

structure EvaluationCertificate (p : LabelAssignment S X) (y : ClosedTerm X True s)
    (z : (categoryAt S s).Obj) where
  finiteLabels : FiniteLabels X
  op : StationaryOp finiteLabels.site s
  shape : op.join finiteLabels.line = y
  entry : S.LiftedObject (inputContext finiteLabels.site)
  inputArrows : ∀ i, BundledGrassmannHom (categoryAt S (finiteLabels.site i))
  seated (i) : IsoFromTo (inputArrows i) (slotVal S entry i) (p.admitLabel (finiteLabels.name i))
  outputIso : BundledGrassmannHom (categoryAt S s)
  output_iso : IsoFromTo outputIso (S.objectVal (S.push entry op.arrow)) z

structure LabelCompatibility (p : LabelAssignment S X) (E : TermEvaluation S X) where
  evalLabel {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : X s) : BundledGrassmannHom (categoryAt S s)
  isoFromTo {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : X s) :
    IsoFromTo (evalLabel b) (p.admitLabel b) (E.eval (.atom X b))

def OperationEvaluation.Recovers (Q : OperationEvaluation E True)
    {p : LabelAssignment S X} (o : LabelCompatibility p E) {y : ClosedTerm X True s}
    (e : EvaluationCertificate p y (E.eval y)) : Prop :=
  Q.opIso e.op e.finiteLabels.line e.entry
      (fun i => (e.inputArrows i).compTotal (o.evalLabel (e.finiteLabels.name i))) = e.outputIso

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

variable {I J : Type}

section Say
variable {N : I → Manifold.Collars.CollaredPiece 2} {a : ∀ i, Site (N i)} [Finite I]
  {d : LabelFamily X}

lemma parse_join
    (A : RegularOp (d.site a) s) (x : Term X True a s) (hx : Represents A.toAdmissibleOp x)
    (z : ∀ j, ClosedTerm X True (d.site a j))
    (dressed : ∀ j, z (.inr j) = .atom X (d.labelAtSite j).name) :
    (Term.pure X A).plug z = x.plug (fun i => z (.inl i)) := by
  apply ClosedTerm.ext
  · rw [Term.plug_profile, Term.plug_profile]
    exact hx.paste _ _ (fun _ => rfl) (fun j => congrArg Term.profile (dressed j))
  rw [Term.plug_marks, Term.plug_marks,
    show (Term.pure X (g := True) A).marks = ∅ from rfl, empty_union, ← hx.marks]
  ext m
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨i|j,u,h,rfl⟩
    · right; exact ⟨i, u, h, by rw [← hx.placements i];rfl⟩
    · left; rw [dressed] at h; cases h; exact ⟨j, rfl⟩
  · rintro (⟨j,rfl⟩|⟨i,u,h,rfl⟩)
    · use Sum.inr j;rw [dressed]
      exact ⟨_, mem_singleton _, rfl⟩
    · exact ⟨.inl i, u, h, by rw [← hx.placements];rfl⟩

end Say

section Plant
variable {t : Fin n → SiteFamily P} {s : SiteFamily P} {x : I → SiteFamily P}

abbrev usedUnion (B : ∀ i, MovingOp t (x i)) : Set (Fin n) := {j | ∃ i, j ∈ (B i).dom}

abbrev intoUsedUnion (B : ∀ i, MovingOp t (x i)) (i) : (B i).dom → usedUnion B :=
  fun j => ⟨j, i, j.prop⟩

lemma usedUnion_split (B : ∀ i, MovingOp t (x i)) (h : DisjointSupports fun i => (B i).dom) :
    InputPartition (intoUsedUnion B) := by
  constructor
  · rintro ⟨i, j⟩ ⟨k, l⟩ e
    have m : j.val = l.val := congrArg Subtype.val e
    obtain rfl := h j.prop (m.symm ▸ l.prop)
    cases Subtype.ext m
    rfl
  · rintro ⟨j, i, h⟩; exact ⟨⟨i, j, h⟩, rfl⟩

variable [Finite I] (A : ∀ p, RegularOp (fun i => (x i).s p) (s.s p))
  (pp : RegularOpPlot A) (dry : ∀ p, WeightedTangle.FiniteNonzeroFibers (A p).profile)
  (B : ∀ i, MovingOp t (x i)) (h : DisjointSupports fun i => (B i).dom)

def graftFamily : MovingOp t s where
  dom := usedUnion B
  admissibleOp p := (A p).graft _ (usedUnion_split B h) (fun i => (B i).admissibleOp p)
  plot := pp.graft _ (fun i => (B i).plot)
  finiteNonzeroFibers p := FiniteNonzeroFibers.graft (A := (A p).toColoredOp) _ (dry p) (fun i => (B i).finiteNonzeroFibers p)

lemma term_graftFamily (p : P) :
    ((graftFamily A pp dry B h).spot p).term X =
    (Term.pure X (A p)).splice _ (usedUnion_split B h)
      (fun i => ((B i).spot p).term X) := by
  refine Term.ext rfl ?_ (fun k => ?_)
  · rw [Term.splice_marks,
      show (Term.pure X (g := True) (A p)).marks = ∅ from rfl]
    simp [StationaryOp.term_marks]
  · obtain ⟨⟨i, j⟩, rfl⟩ := (usedUnion_split B h).2 k
    rw [Term.splice_placements]
    exact Manifold.Collars.OrientedEmbedding.ext_fun (funext ((A p).toColoredOp.nested
      (fun k : usedUnion B => (t k).s p) (usedUnion_split B h)
      (fun i => ((B i).admissibleOp p).toColoredOp) i j))

lemma graftFamily_join (p : P) (y : ∀ i, ClosedTerm X True ((t i).s p)) :
    ((graftFamily A pp dry B h).spot p).join y =
    (Term.pure X (A p)).plug (fun i => ((B i).spot p).join y) := by
  unfold StationaryOp.join
  rw [term_graftFamily, Term.plug_splice]
  rfl

end Plant

abbrev FiniteLabels.labelAtSite (d : FiniteLabels X) (i : Fin d.arity) : LabelAtSite X :=
  WeightedTangle.labelAtSite (d.name i)

private lemma clone (P : Topology.Prism) (d : FiniteLabels X) (k) (b : LabelAtSite X)
    (eq : d.labelAtSite k = b) :
    ∃ A : MovingOp (P := P) (fun i => .const (d.site i)) (.const b.site),
      A.dom = {k} ∧ ∀ p, (A.spot p).join d.line = .atom X b.name := by
  cases eq
  exact ⟨PartialOp.var _ k, rfl, fun _ => StationaryOp.var_join _ _⟩

lemma shared_finiteLabels {x : I → SiteFamily P} [Finite I]
    (y : ∀ i p, ClosedTerm X True ((x i).s p))
    (pp : ∀ i, TermPlot (y i)) (hy : ∀ i p, (y i p).HasFiniteFibers True) :
    ∃ (d : FiniteLabels X) (A : ∀ i, MovingOp (fun j => .const (d.site j)) (x i)),
      DisjointSupports (fun i => (A i).dom) ∧
      (∀ k, ∃ i, k ∈ (A i).dom) ∧
      ∀ i p, ((A i).spot p).join d.line = y i p := by

  choose c A ha sa using pp
  let J := fun i => Empty ⊕ (c i).slot
  let t := fun i => (c i).site noSites
  let label : ∀ i j, X (t i j)
    | _, .inl a => a.elim
    | i, .inr b => ((c i).labelAtSite b).name
  let b := fun u : Σ i, J i => labelAtSite (label u.fst u.snd)
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, J i)
  let d : FiniteLabels X :=
    ⟨k, _, fun a => (b (e.symm a)).site, fun a => (b (e.symm a)).name⟩
  have label_eq (i j) : d.labelAtSite (e ⟨i, j⟩) = labelAtSite (label i j) :=
    congrArg b (e.symm_apply_apply ⟨i, j⟩)
  choose B dom fill using (fun i j => clone P d _ _ (label_eq i j))
  have sep (i) : DisjointSupports fun j => (B i j).dom := by
    simp only [DisjointSupports, dom, mem_singleton_iff]
    intro j l _ hj hl
    have a := e.injective (hj.symm.trans hl)
    cases a
    rfl
  let A' : ∀ i p, RegularOp (t i) ((x i).s p) :=
    fun i p => ⟨A i p, (sa i p).profile.symm ▸ (y i p).disjointWeights⟩
  have dry (i p) : WeightedTangle.FiniteNonzeroFibers (A' i p).profile :=
    (sa i p).profile.symm ▸ hy i p trivial
  refine ⟨d, fun i => graftFamily (x := fun j => .const (t i j))
    (A' i) (ha i) (dry i) (B i) (sep i), ?_, ?_, ?_⟩
  · rintro i i' _ ⟨j, h⟩ ⟨j', h'⟩
    rw [dom, mem_singleton_iff] at h h'
    exact congrArg Sigma.fst (e.injective (h.symm.trans h'))
  · intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    exact ⟨i, j, by rw [dom]; rfl⟩
  · intro i p
    rw [graftFamily_join]
    exact (parse_join (A' i p) _ (sa i p) _ (fun j => fill i (.inr j) p)).trans
      (Term.plug_empty (y i p) _)

lemma exists_presentation {s : SiteFamily P} {x : ∀ p, ClosedTerm X True (s.s p)}
    (pp : TermPlot x) (h : ∀ p, (x p).HasFiniteFibers True) :
    ∃ (d : FiniteLabels X) (A : MovingOp (fun i => .const (d.site i)) s),
      (∀ i, i ∈ A.dom) ∧
      ∀ p, (A.spot p).join d.line = x p := by
  obtain ⟨d, A, _, k, t⟩ := shared_finiteLabels (x := fun _ : Unit => s) (fun _ => x)
    (fun _ => pp) (fun _ => h)
  exact ⟨d, A (), fun i => (k i).choose_spec, t ()⟩

lemma cast_finiteLabels {x : ∀ i, ClosedTerm X True (t i)}
    (h : ∀ i, (x i).HasFiniteFibers True) :
    ∃ (d : FiniteLabels X) (A : ∀ i, StationaryOp d.site (t i)),
      DisjointSupports (fun i => (A i).dom) ∧
      (∀ k, ∃ i, k ∈ (A i).dom) ∧
      ∀ i, (A i).join d.line = x i := by
  obtain ⟨d, A, p, k, u⟩ :=
    shared_finiteLabels (x := fun i => SiteFamily.const (t i)) (P := Topology.Prism.unit)
    (fun i _ => x i) (fun i => .const _) (fun i _ => h i)
  exact ⟨d, fun i => (A i).spot Topology.Prism.unit.point, p, k, fun i => u i _⟩

lemma spell {x : ClosedTerm X True s} (h : x.HasFiniteFibers True) :
    ∃ (d : FiniteLabels X) (A : StationaryOp d.site s), (∀ i, i ∈ A.dom) ∧ A.join d.line = x := by
  obtain ⟨d, A, k, u⟩ := exists_presentation (P := Topology.Prism.unit) (s := SiteFamily.const s)
    (.const x) (fun _ => h)
  exact ⟨d, A.spot Topology.Prism.unit.point, k, u _⟩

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

variable {r : Fin m → Fin n} (inj : Function.Injective r)

lemma separate_var (t : ∀ i, Site (L i)) (inj : Function.Injective r) :
    DisjointSupports fun i => (StationaryOp.var t (r i)).dom :=
  fun _ _ _ h k => inj (Eq.trans (Eq.symm h) k)

abbrev StationaryOp.send (A : StationaryOp (fun j => t (r j)) s) (inj : Function.Injective r) :
    StationaryOp t s :=
  A.sub _ (separate_var t inj)

lemma StationaryOp.focus (A : StationaryOp t s) (h : A.dom ⊆ range r) :
    ∃! B : StationaryOp (fun j => t (r j)) s, B.send inj = A :=
  PartialOp.focus inj A h

abbrev projection (t : ∀ i, Site (L i)) (inj : Function.Injective r) :
    inputContext t ⟶ inputContext (fun j => t (r j)) :=
  castList _ (separate_var t inj)

lemma projection_slotAt (t : ∀ i, Site (L i)) (i) :
    projection t inj ≫ slotAt _ i = slotAt t (r i) :=
  StationaryOp.cast_slotAt _ (separate_var t inj) i

lemma StationaryOp.projection_arrow (A : StationaryOp (fun j => t (r j)) s) :
    projection t inj ≫ A.arrow = (A.send inj).arrow :=
  A.cast_arrow _ (separate_var t inj)

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}

lemma TermEvaluation.Up.pick {x e u} (h : E.Up d (t := t) x e u) :
    E.Up d (t := fun j => t (r j)) (fun j => x (r j))
      (S.push e (projection t inj)) (fun j => u (r j)) where
  hasFiniteFibers i := h.hasFiniteFibers (r i)
  leg i := by
    rw [slotVal, ← S.push_comp, projection_slotAt]
    exact h.leg (r i)

namespace OperationEvaluation

variable (q : OperationEvaluation E d)

lemma opIso_send (A : StationaryOp (fun j => t (r j)) s)
    {x e u} (h : E.Up d x e u) :
    q.opIso (A.send inj) x e u =
      q.opIso A (fun i => x (r i)) (S.push e (projection t inj)) (fun i => u (r i)) := by
  rw [StationaryOp.send, q.sub _ _ _ h,
    funext (fun i => q.var (r i) h), funext (fun i => StationaryOp.var_join (r i) x)]

lemma unused (A : StationaryOp t s) {x y e u v}
    (h : E.Up d x e u) (k : E.Up d y e v)
    (p : ∀ i ∈ A.dom, x i = y i)
    (w : ∀ i ∈ A.dom, u i = v i) :
    q.opIso A x e u = q.opIso A y e v := by
  obtain ⟨n, ⟨l⟩⟩ := Finite.exists_equiv_fin A.dom
  let r := Subtype.val ∘ l.symm
  have hr : Function.Injective r := Subtype.val_injective.comp l.symm.injective

  obtain ⟨B,g⟩ := (A.focus hr (fun i hi => ⟨l ⟨i,hi⟩,
    congrArg Subtype.val (l.symm_apply_apply _)⟩)).exists
  rw [← g, q.opIso_send _ _ h, q.opIso_send _ _ k,
    funext (fun i => p (r i) (l.symm i).prop),
    funext (fun i => w (r i) (l.symm i).prop)]

end OperationEvaluation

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

namespace Families

lemma step_id (t : Fin n → SiteFamily P) : step t (𝟙 P) = 𝟙 _ := rfl

lemma step_comp (t : Fin n → SiteFamily P) {K : Topology.Prism} (j : Q ⟶ P) (k : K ⟶ Q) :
    step t (k ≫ j) = step t j ≫ step _ k := by
  refine Grothendieck.ext rfl ?_
  let id := 𝟙 (bundleSites (fun i => (t i).pull (k ≫ j)))
  change id = id ≫ id ≫ id
  simp [id]

abbrev restrictAt (t : Fin n → SiteFamily P) (p : P) :
    Families.inputContext t ⟶ Realization.inputContext (fun i => (t i).s p) :=
  step t (Topology.Prism.const Topology.Prism.unit p)

lemma active_here (t : Fin n → SiteFamily P) (p : P) : Active (restrictAt t p) :=
  step_active _ _

abbrev into (t : ∀ i, Site (L i)) (P : Topology.Prism) :
    Realization.inputContext t ⟶ Families.inputContext (P := P) (fun i => .const (t i)) :=
  step _ (Topology.Prism.const P Topology.Prism.unit.point)

lemma into_here (t : ∀ i, Site (L i)) (p : P) :
    into t P ≫ restrictAt _ p = 𝟙 _ :=
  (step_comp _ _ _).symm.trans <|
  (congrArg
    (show (Topology.Prism.unit ⟶ Topology.Prism.unit) → (Realization.inputContext t ⟶
          Realization.inputContext t)
      from fun j => step (P := Topology.Prism.unit) (fun i => .const (t i)) j)
    (show _ = 𝟙 Topology.Prism.unit from Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..)).trans (step_id _)

lemma step_here (t : Fin n → SiteFamily P) (j : Q ⟶ P) (p : Q) :
    step t j ≫ restrictAt _ p = restrictAt t (j p) :=
  (step_comp t j _).symm

lemma into_step (t : ∀ i, Site (L i)) (j : Q ⟶ P) :
    into t P ≫ step _ j = into t Q :=
  (step_comp _ _ j).symm

end Families

abbrev face (S : SectionSystem.{w} SiteContexts) (s : SiteFamily P) (p : P) :
    S.dgFiber (Families.oneSite s) ⟶ categoryAt S (s.s p) :=
  S.activeMap (Families.active_here _ p)

def FullyFaithfulFaces (S : SectionSystem.{w} SiteContexts) : Prop :=
  ∀ {P : Topology.Prism} (s : SiteFamily P) (p : P), DGCat.QuasiFullyFaithful (face S s p)

/-- Presentation of the path by ground action on fixed labels. -/
structure MovingPresentation (E : TermEvaluation S X) (s : SiteFamily P)
    (x : ∀ p, ClosedTerm X True (s.s p)) where
  finiteLabels : FiniteLabels X
  op : MovingOp (fun i => .const (finiteLabels.site i)) s
  shape (p) : (op.spot p).join finiteLabels.line = x p
  entry : S.LiftedObject (inputContext finiteLabels.site)
  inputs : ∀ i, BundledGrassmannHom (categoryAt S (finiteLabels.site i))
  up : E.Up True finiteLabels.line entry inputs

variable {s : SiteFamily P} {x y : ∀ p, ClosedTerm X True (s.s p)}

namespace MovingPresentation

abbrev contextMap (a : MovingPresentation E s x) :
    inputContext a.finiteLabels.site ⟶ Families.oneSite s :=
  Families.into a.finiteLabels.site P ≫ Families.operationArrow a.op

lemma contextMap_here (a : MovingPresentation E s x) (p : P) :
    a.contextMap ≫ Families.restrictAt _ p = (a.op.spot p).arrow := by
  unfold contextMap Families.restrictAt
  rw [Category.assoc, ← Families.step_operationArrow, ← Category.assoc]
  erw [Families.into_here, Category.id_comp]

abbrev value (a : MovingPresentation E s x) : (S.dgFiber (Families.oneSite s)).Obj :=
  S.objectVal (S.push a.entry a.contextMap)

abbrev atFace (a : MovingPresentation E s x) (q : OperationEvaluation E True) (p : P) :
    BundledGrassmannHom (categoryAt S (s.s p)) :=
  q.opIso (a.op.spot p) a.finiteLabels.line a.entry a.inputs

lemma isoFromTo (a : MovingPresentation E s x) (q : OperationEvaluation E True) (p : P) :
    IsoFromTo (a.atFace q p) ((face S s p).obj a.value) (E.eval (x p)) := by
  rw [face, value, ← S.push_objectVal, ← S.push_comp, contextMap_here, ← a.shape]
  exact q.isoFromTo (a.op.spot p) a.up

end MovingPresentation

abbrev TermEvaluation.bundledHom (E : TermEvaluation S X) {s : Site M}
    (x y : ClosedTerm X True s) (v : GrassmannH (E.interpretation.complex x y)) :
      BundledGrassmannHom (categoryAt S s) :=
  BundledGrassmannHom.put (x := E.eval x) (y := E.eval y) v

structure OperationEvaluation.Apt (q : OperationEvaluation E True)
    (D : RestrictedTransport E.interpretation True) :
    Prop where
  valid : q.Valid D.toContextAction
  evaluationTransport {P : Topology.Prism} {s : SiteFamily P} {p r : P} (x y : ClosedPath X True s.s p r)
    (a : MovingPresentation E s x.atP) (b : MovingPresentation E s y.atP)
    (w : BundledGrassmannHom (S.dgFiber (Families.oneSite s))) (sw : w.src = a.value) (tw : w.dst = b.value)
    (v : GrassmannH (E.interpretation.complex x.lo y.lo))
    (h : CommSquare (w.map (face S s p)) (E.bundledHom x.lo y.lo v) (a.atFace q p) (b.atFace q p)) :
    CommSquare (w.map (face S s r)) (E.bundledHom x.hi y.hi (GrassmannH.map (D.move x y) v)) (a.atFace q r) (b.atFace q r)

end

end OAI.Geometry.Skein.WeightedTangle.Realization
