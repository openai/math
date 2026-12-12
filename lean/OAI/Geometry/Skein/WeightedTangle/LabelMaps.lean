import OAI.Geometry.Skein.WeightedTangle.Interpretation

/-!
Maps of profiles and labels act on terms and one-hole contexts. Forgetting weights commutes with
substitution.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {g : Prop} {X Y Z : Labels} {s : WeightedTangle.Site M}
  {t : ∀ i, WeightedTangle.Site (L i)}

structure ProfileMap (g : Prop) where
  site {M : Manifold.Collars.CollaredPiece 2} : WeightedTangle.Site M → WeightedTangle.Site M
  profile {M : Manifold.Collars.CollaredPiece 2} : Profile M → Profile M
  zero {M : Manifold.Collars.CollaredPiece 2} : profile (0 : Profile M) = 0
  disjointWeights {M : Manifold.Collars.CollaredPiece 2} {w : Profile M} : DisjointWeights w → DisjointWeights (profile w)
  works {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2} {P : Topology.Prism}
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, AdmissibleOp (t p) (s p)}
    (a : AdmissibleOpPlot A) (r : ∀ p, g → DisjointWeights (A p).profile) :
    ∃ B : ∀ p, AdmissibleOp (fun i => site (t p i)) (site (s p)),
      AdmissibleOpPlot B ∧ ∀ p, (B p).profile = profile (A p).profile ∧ (B p).placements = (A p).placements

namespace ProfileMap

def id (g : Prop) : ProfileMap g where
  site s := s
  profile w := w
  zero := rfl
  disjointWeights h := h
  works a _ := ⟨_, a, fun _ => ⟨rfl, rfl⟩⟩

def regular (F : ProfileMap g) : ProfileMap True where
  site := F.site
  profile := F.profile
  zero := F.zero
  disjointWeights := F.disjointWeights
  works a r := F.works a fun p _ => r p trivial

variable (F : ProfileMap g)

structure LabelLift (X Y : Labels) where
  labelAtSite {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) : X s → Y (F.site s)

namespace LabelLift

variable {F} (k : F.LabelLift X Y)

abbrev label (z : LabelAtSite X) : LabelAtSite Y :=
  WeightedTangle.labelAtSite (k.labelAtSite z.site z.name)

abbrev chain (d : LabelFamily X) : LabelFamily Y := ⟨_, k.label ∘ d.labelAtSite, d.fin⟩

def mark (z : Mark X M) : Mark Y M := ⟨k.label z.labelAtSite, z.placement⟩

lemma at_plot
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)} {x : ∀ p,
        Term X g (t p) (s p)}
    (h : TermPlot x)
    (u : P → ∀ i, WeightedTangle.Site (L i)) (e : ∀ p i, u p i = F.site (t p i)) :
    ∃ y : ∀ p, Term Y g (u p) (F.site (s p)), TermPlot y ∧ ∀ p,
      (y p).profile = F.profile (x p).profile ∧ (y p).marks = k.mark '' (x p).marks ∧
        (y p).placements = (x p).placements := by
  obtain ⟨d, A, a, b⟩ := h
  let := (x P.point).finite
  obtain ⟨B, f, tells⟩ := F.works a (by intro p; rw [(b p).profile]; exact (x p).guarded)
  have q (p : P) (i) : (F.site (d.site (t p) i)).bundledSite =
      ((k.chain d).site (u p) i).bundledSite := by
    cases i with
    | inl i => exact congrArg Site.bundledSite (e p i).symm
    | inr => rfl
  let C p := (B p).shift _ (q p)
  have ee (p) (i) : (C p).placements i = (A p).placements i :=
    (InputPlacement.same (AdmissibleOp.shift_inputPlacement ..)).trans (congrFun (tells p).2 i)
  have w (p) : (C p).profile = F.profile (x p).profile := by
    simp only [C, AdmissibleOp.shift_w, (tells p).1, (b p).profile]
  have m (p) (h : g) : DisjointWeights (C p).profile := w p ▸ F.disjointWeights ((x p).guarded h)
  refine ⟨_, .write (f.shift _ q) m, fun p => ⟨w p, ?_, funext fun i =>
    (ee p _).trans ((b p).placements i)⟩⟩
  change range (Presentation.mark (C p)) = _
  rw [← (b p).marks, ← range_comp]
  exact congrArg range <| funext fun i => congrArg (Mark.mk _) (ee p (.inr i))

def liftTerm (x : Term X g t s)
    (u : ∀ i, WeightedTangle.Site (L i)) (e : ∀ i, u i = F.site (t i)) : Term Y g u (F.site s) where
  profile := F.profile x.profile
  marks := k.mark '' x.marks
  placements := x.placements
  guarded h := F.disjointWeights (x.guarded h)
  finite := x.finite
  writes := by
    obtain ⟨y, _, h⟩ := k.at_plot (P := Topology.Prism.unit) (.const x) (fun _ => u) (fun _ => e)
    obtain ⟨w, m, r⟩ := h Topology.Prism.unit.point
    rw [← w, ← m, ← r]
    exact (y _).writes

lemma plot_liftTerm
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)} {x : ∀ p,
        Term X g (t p) (s p)}
    (h : TermPlot x) (u : P → ∀ i, WeightedTangle.Site (L i)) (e : ∀ p i, u p i = F.site (t p i)) :
    TermPlot (fun p => k.liftTerm (x p) _ (e p)) := by
  obtain ⟨y, a, b⟩ := k.at_plot h u e
  have : y = fun p => k.liftTerm (x p) _ (e p) := funext fun p =>
    Term.ext (b p).1 (b p).2.1 (congrFun (b p).2.2)
  rwa [← this]

abbrev term (x : Term X g t s) : Term Y g (fun i => F.site (t i)) (F.site s) :=
  k.liftTerm x _ fun _ => rfl

lemma plot_term
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)} {x : ∀ p,
        Term X g (t p) (s p)}
    (h : TermPlot x) : TermPlot (fun p => k.term (x p)) :=
  k.plot_liftTerm h _ _

abbrev closedTerm (x : ClosedTerm X g s) : ClosedTerm Y g (F.site s) :=
  k.liftTerm x noSites fun i => i.elim

lemma atom (x : X s) :
    k.closedTerm (ClosedTerm.atom X x) = ClosedTerm.atom Y (k.labelAtSite _ x) :=
  ClosedTerm.ext F.zero (image_singleton.trans rfl)

def regular : F.regular.LabelLift X Y := ⟨k.labelAtSite⟩

def termMap : TermMap X Y g where
  chamber M := M
  site := F.site
  closedTerm := k.closedTerm
  disjointWeights _ := F.disjointWeights
  plot h := k.plot_liftTerm h _ _
  context := k.regular.term

lemma plug_marks (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) :
    (k.closedTerm (x.plug y)).marks = ((k.term x).plug (fun i => k.closedTerm (y i))).marks := by
  rw [Term.plug_marks]
  change k.mark '' (x.plug y).marks =
    k.mark '' x.marks ∪ ⋃ i, (fun z => z.post (x.placements i)) '' (k.mark '' (y i).marks)
  simp only [Term.plug_marks, image_union, image_iUnion, image_image]
  rfl

end LabelLift
end ProfileMap

structure LabelMap (X Y : Labels) where
  send {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} : X s → Y s

namespace LabelMap
variable (k : LabelMap X Y)

abbrev action (g : Prop) : (ProfileMap.id g).LabelLift X Y := ⟨fun _ => k.send⟩

abbrev mark : Mark X M → Mark Y M := (k.action True).mark

def apply (x : Term X g t s) : Term Y g t s := (k.action g).term x

lemma plot {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}
    (h : TermPlot x) : TermPlot (fun p => k.apply (x p)) :=
  (k.action g).plot_term h

abbrev relabel (g : Prop) : TermMap X Y g :=
  (k.action g).termMap

lemma relabel_apply (x : ClosedTerm X True s) :
    (k.relabel g).mapRegular x = k.apply x := rfl

lemma apply_marks (x : Term X g t s) : (k.apply x).marks = k.mark '' x.marks := rfl

lemma ofAdmissibleOp [Finite I] (A : AdmissibleOp t s) (h : g → DisjointWeights A.profile) :
    k.apply (Term.ofAdmissibleOp X A h) = Term.ofAdmissibleOp Y A h :=
  Term.ext rfl (image_empty _) (fun _ => rfl)

lemma of (x : RegularTangle s) :
    k.apply (ClosedTerm.of (g := g) X x) = ClosedTerm.of Y x :=
  k.ofAdmissibleOp ..

lemma atom (x : X s) :
    k.apply (ClosedTerm.atom X (g := g) x) = ClosedTerm.atom Y (k.send x) :=
  (k.action g).atom x

lemma plug (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) :
    k.apply (x.plug y) = (k.apply x).plug (fun i => k.apply (y i)) :=
  ClosedTerm.ext rfl ((k.action g).plug_marks x y)

lemma fill {t : WeightedTangle.Site N} (A : Context X g t s) (x : ClosedTerm X g t) :
    k.apply (A.fill x) = Context.fill (k.apply A) (k.apply x) :=
  k.plug ..

lemma partialSubstitution (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) (i : I) :
    k.apply (x.partialSubstitution y i) = (k.apply x).partialSubstitution
      (fun j => k.apply (y j)) i := by
  refine Term.test_partialSubstitution _ _ _ _ (x.partialSubstitution_placements ..) ?_
  rw [← fill, Term.fill_partialSubstitution, plug]

lemma cancel (g' : LabelMap Y Z) (h : LabelMap X Z)
    (eq : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : X s),
        g'.send (k.send x) = h.send x)
    (x : Term X g t s) :
    g'.apply (k.apply x) = h.apply x := by
  refine Term.ext rfl ?_ (fun _ => rfl)
  rw [apply_marks, apply_marks, apply_marks, image_image]
  congr 1
  funext z
  change (⟨labelAtSite (g'.send (k.send z.labelAtSite.name)), z.placement⟩ : Mark Z M) = _
  rw [eq]
  rfl

def id (X : Labels) : LabelMap X X := ⟨_root_.id⟩

lemma apply_id (x : Term X g t s) :
    (LabelMap.id X).apply x = x :=
  Term.ext rfl (image_id x.marks) (fun _ => rfl)

end LabelMap

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {X Y Z : Labels}

def forgetWeight (w : Profile M) : Profile M := fun c => if c = 0 then gather w else 0

lemma forgetWeight_center (w : Profile M) : forgetWeight w 0 = gather w := ite_eq_left rfl

lemma forgetWeight_weightZero (w : Profile M) : SupportedAt 0 (forgetWeight w) :=
  fun _ c => ite_eq_right c

lemma forgetWeight_eq {v w : Profile M} (h : WeightZero v) (e : v 0 = gather w) :
    forgetWeight w = v := by
  funext c
  rcases eq_or_ne c 0 with rfl|n
  · exact (forgetWeight_center _).trans e.symm
  rw [forgetWeight_weightZero _ c n, h c n]

lemma forgetWeight_fixed {v : Profile M} (h : WeightZero v) : forgetWeight v = v :=
  forgetWeight_eq h (SupportedAt.gather_eq h).symm

lemma RegularOp.forgetWeight_w [Finite I] (A : RegularOp t s) :
    forgetWeight A.profile = A.forgetWeights.profile :=
  forgetWeight_eq A.forgetWeights_weightZero A.forgetWeights_w

lemma RegularTangle.forgetWeight_w (a : RegularTangle s) :
    forgetWeight a.profile = a.forgetWeights.profile :=
  forgetWeight_eq (RegularTangle.weightZero_weightZero _)
    ((RegularTangle.weightZero_w a.all).trans a.mergesWeights.eq)

def ProfileMap.forgetWeights : ProfileMap True where
  site := Site.forgetWeights
  profile := forgetWeight
  zero := forgetWeight_fixed (fun _ _ => rfl)
  disjointWeights _ := (forgetWeight_weightZero _).disjointWeights
  works {_ _} [_] {_ _ s t A} a r :=
    let B p : RegularOp (t p) (s p) := ⟨A p, r p trivial⟩
    ⟨_, RegularOpPlot.forgetWeights (A := B) a, fun p => ⟨(B p).forgetWeight_w.symm, rfl⟩⟩

abbrev ForgetfulLabels (X Y : Labels) := ProfileMap.forgetWeights.LabelLift X Y

namespace ForgetfulLabels
variable (k : ForgetfulLabels X Y)

lemma pure [Finite I] (A : RegularOp t s) :
    k.term (Term.pure X A) = Term.pure Y A.forgetWeights :=
  Term.ext A.forgetWeight_w (image_empty _) (fun _ => rfl)

lemma of (x : RegularTangle s) :
    k.closedTerm (ClosedTerm.of X x) = ClosedTerm.of Y x.forgetWeights :=
  ClosedTerm.ext x.forgetWeight_w (image_empty _)

lemma plug (x : Term X True t s) (y : ∀ i, ClosedTerm X True (t i)) :
    k.closedTerm (x.plug y) = (k.term x).plug (fun i => k.closedTerm (y i)) := by
  refine ClosedTerm.ext ?_ (k.plug_marks x y)
  rw [Term.plug_profile]
  apply Term.paste_unique
  · intro c p h
    change forgetWeight (x.plug y).profile c p = forgetWeight x.profile c p
    rcases eq_or_ne c 0 with rfl|n
    · rw [forgetWeight_center, forgetWeight_center]
      exact (x.plug y).disjointWeights.mergesWeights.point x.disjointWeights.mergesWeights
        (fun d => x.pasted_out _ d h)
    rw [forgetWeight_weightZero _ c n, forgetWeight_weightZero _ c n]
  · intro i c
    change pullFrame (Inner (L i)) (x.placements i).f (forgetWeight (x.plug y).profile c) =
      forgetWeight (y i).profile c
    rcases eq_or_ne c 0 with rfl|n
    · rw [forgetWeight_center, forgetWeight_center]
      funext z
      exact ((x.plug y).disjointWeights.mergesWeights.back' _).point
        (y i).disjointWeights.mergesWeights
        (fun d => congrFun (x.pasted_read _ i d) z)
    rw [forgetWeight_weightZero _ c n, forgetWeight_weightZero _ c n, pullFrame_zero]

lemma fill {t : WeightedTangle.Site N} (A : Context X True t s) (x : ClosedTerm X True t) :
    k.closedTerm (A.fill x) = Context.fill (k.term A) (k.closedTerm x) :=
  k.plug ..

lemma partialSubstitution (x : Term X True t s) (y : ∀ i, ClosedTerm X True (t i)) (i : I) :
    k.term (x.partialSubstitution y i) = (k.term x).partialSubstitution
      (fun j => k.closedTerm (y j)) i := by
  refine (k.term x).test_partialSubstitution (fun j => k.closedTerm (y j)) i
    (k.term (x.partialSubstitution y i)) ?_ ?_
  · exact x.partialSubstitution_placements y i
  rw [← fill, Term.fill_partialSubstitution, plug]

end ForgetfulLabels

end

end OAI.Geometry.Skein.WeightedTangle
