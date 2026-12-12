import OAI.Geometry.Skein.SpatialAlgebra.OperadicEnvelope
import OAI.Geometry.Skein.WeightedTangle.PortAction.Boundaries
import OAI.Geometry.Skein.WeightedTangle.PortAction.Insertion

/-!
Decorated operations on families of sites admit pullback along a change of chambers and substitution
at their marked inputs.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open PortShape OAI.CategoryTheory.DG

variable {K : ChamberFamily}

abbrev UnderlyingOp (x : I → ExtendedSite K P) (c : ExtendedSite K P) :=
  PartialOp (fun i => (x i).interior) c.interior

abbrev shapes (x : I → ExtendedSite K P) : I → PortShape := fun i => (x i).shape

structure DecoratedOp [Finite I] (x : I → ExtendedSite K P) (c : ExtendedSite K P) where
  underlyingOp : UnderlyingOp x c
  special : ∀ h : c = ExtendedSite.strand, underlyingOp = h.symm ▸
    (ThroughStrand.unit (fun i => (x i).interior) : UnderlyingOp x ExtendedSite.strand)
  wiring : Wiring I
  valid : wiring.Valid (shapes x) c.shape
  underlyingWiring : underlyingOp.outline = wiring.erase (shapes x)

namespace DecoratedOp

variable {J H : Type} [Finite I] [Finite J] [Finite H]
  {x : I → ExtendedSite K P} {c : ExtendedSite K P}
  {y : J → ExtendedSite K P} {z : H → ExtendedSite K P}

abbrev used (W : DecoratedOp x c) := W.wiring.used

theorem ext {W W' : DecoratedOp x c} (e : W.underlyingOp = W'.underlyingOp)
    (f : W.wiring = W'.wiring) :
    W = W' := by
  cases W; cases W'; cases e; cases f; rfl

theorem mem_dom (W : DecoratedOp x c) {i} :
    i ∈ W.underlyingOp.dom ↔ i ∈ W.used ∧ (x i).shape ≠ strand := by
  change i ∈ W.underlyingOp.outline.used ↔ _
  rw [W.underlyingWiring]
  exact Wiring.used_erase

theorem strand_eq_unit (W : DecoratedOp x ExtendedSite.strand) :
    W.underlyingOp = ThroughStrand.unit _ :=
  W.special rfl

theorem underlyingOp_unique (W W' : DecoratedOp x c) (h : c.shape = PortShape.strand) :
    W.underlyingOp = W'.underlyingOp := by
  obtain rfl := ExtendedSite.strand_iff.mp h
  rw [strand_eq_unit, strand_eq_unit]

def strand (x : I → ExtendedSite K P) (F : Wiring I) (v : F.Valid (shapes x) PortShape.strand) :
    DecoratedOp x ExtendedSite.strand where
  underlyingOp := ThroughStrand.unit _
  special := fun _ => rfl
  wiring := F
  valid := v
  underlyingWiring := (PartialOp.valid_outline _ |>.eq_blank rfl).trans (v.erase_blank rfl).symm

theorem pure (h : c.shape = PortShape.strand) (F : Wiring I) (v : F.Valid (shapes x) c.shape) :
    ∃! W : DecoratedOp x c, W.wiring = F := by
  obtain rfl := ExtendedSite.strand_iff.mp h
  exact ⟨DecoratedOp.strand x F v, rfl, fun _ f => ext (underlyingOp_unique _ _ h) f⟩

omit [Finite I] in
private theorem var_site (x : I → ExtendedSite K P) (i : I) (h : (x i).shape ≠ PortShape.strand) :
    Wiring.var (shapes x) i = Wiring.var (fun j => (x j).interior.shape) i := by
  refine Wiring.ext rfl (funext fun n => ?_) rfl
  simp only [Wiring.var, shapes, (x i).on_site h]

private theorem var_exists (x : I → ExtendedSite K P) (i : I) :
    ∃ W : DecoratedOp x (x i), W.wiring = Wiring.var (shapes x) i ∧
      ((x i).shape ≠ PortShape.strand → W.underlyingOp = PartialOp.var _ i) := by
  by_cases h : (x i).shape = PortShape.strand
  · obtain ⟨W, f⟩ := (pure h _ (Wiring.valid_var _ i)).exists
    exact ⟨W, f, fun n => (n h).elim⟩
  · exact ⟨{
      underlyingOp := PartialOp.var _ i
      special := fun e => (h (ExtendedSite.strand_iff.mpr e)).elim
      wiring := Wiring.var (shapes x) i
      valid := Wiring.valid_var _ i
      underlyingWiring := by
        rw [PartialOp.outline_var, Wiring.erase_var]
        exact (var_site x i h).symm.trans (ite_eq_right h).symm
    }, rfl, fun _ => rfl⟩

def var (x : I → ExtendedSite K P) (i : I) : DecoratedOp x (x i) where
  underlyingOp := (var_exists x i).choose.underlyingOp
  special := (var_exists x i).choose.special
  wiring := Wiring.var (shapes x) i
  valid := Wiring.valid_var _ i
  underlyingWiring := by rw [(var_exists x i).choose.underlyingWiring,(var_exists x i).choose_spec.1]

theorem used_var (x : I → ExtendedSite K P) (i : I) : (var x i).used = {i} := rfl

theorem underlyingOp_var (x : I → ExtendedSite K P) (i : I) (h : (x i).shape ≠ PortShape.strand) :
    (var x i).underlyingOp = PartialOp.var _ i := (var_exists x i).choose_spec.2 h

omit [Finite I] in
theorem separate {B : ∀ i, DecoratedOp y (x i)} (h : DisjointSupports fun i => (B i).used) :
    DisjointSupports fun i => (B i).underlyingOp.dom :=
  fun _ _ _ p q => h ((mem_dom _).mp p).1 ((mem_dom _).mp q).1

def sub (W : DecoratedOp x c) (B : ∀ i, DecoratedOp y (x i))
    (h : DisjointSupports fun i => (B i).used) :
    DecoratedOp y c where
  underlyingOp := W.underlyingOp.sub (fun i => (B i).underlyingOp) (separate h)
  special e := by
    subst c
    rw [strand_eq_unit]
    exact ThroughStrand.sub_unit _ _
  wiring := W.wiring.sub fun i => (B i).wiring
  valid := W.valid.sub (fun i => (B i).valid) h
  underlyingWiring := by
    rw [PartialOp.outline_sub, W.underlyingWiring,
      Wiring.erase_sub _ (x := shapes x) (fun i => (B i).valid)]
    exact congrArg _ (funext fun i => (B i).underlyingWiring)

theorem var_sub (i : I) (B : ∀ i, DecoratedOp y (x i)) (h) :
    (var x i).sub B h = B i := by
  refine ext ?_ (Wiring.var_sub (x := shapes x) (i := i)
    (f := fun i => (B i).wiring) (B i).valid)
  by_cases k : (x i).shape = PortShape.strand
  · exact underlyingOp_unique _ _ k
  · simp only [sub, underlyingOp_var _ _ k, PartialOp.var_sub]

/-- Substitution by site identities preserves the underlying plain operation. -/
theorem underlyingOp_sub_site (W : DecoratedOp x c) (B : ∀ i, DecoratedOp x (x i)) (h)
    (k : ∀ i, (x i).shape ≠ PortShape.strand → B i = var x i) :
    (W.sub B h).underlyingOp = W.underlyingOp := by
  have h' : DisjointSupports (fun i => (PartialOp.var (fun j => (x j).interior) i).dom) := by
    simp [DisjointSupports, PartialOp.dom_var]
  refine Eq.trans ?_ (W.underlyingOp.sub_vars h')
  simp only [sub, PartialOp.sub]
  congr 1
  funext i
  have p := ((mem_dom W).mp i.prop).2
  rw [k _ p, underlyingOp_var _ _ p]

theorem sub_vars (W : DecoratedOp x c) (h) : W.sub (var x) h = W :=
  ext (W.underlyingOp_sub_site _ _ (fun _ _ => rfl)) W.valid.sub_vars

theorem sub_sub (W : DecoratedOp x c) (B : ∀ i, DecoratedOp y (x i)) (h)
    (C : ∀ j, DecoratedOp z (y j))
    (g) (d) :
    (W.sub B h).sub C g = W.sub (fun i => (B i).sub C g) d :=
  ext (W.underlyingOp.sub_sub (fun i => (B i).underlyingOp) (separate h)
    (fun j => (C j).underlyingOp) (separate g) (separate d))
    (W.wiring.sub_sub (fun i => (B i).wiring) (fun j => (C j).wiring))

theorem retell (B : ∀ i, DecoratedOp x (x i)) (h)
    (k : ∀ i, (x i).shape ≠ PortShape.strand → B i = var x i)
    (t : DecoratedOp x c)
    (F : Wiring I) (v : F.Valid (shapes x) c.shape)
    (f : (F.sub fun i => (B i).wiring) = t.wiring) :
    ∃! W : DecoratedOp x c, W.wiring = F ∧ W.sub B h = t := by
  have s : t.underlyingOp.outline = F.erase (shapes x) := by
    rw [t.underlyingWiring, ← f,
      Wiring.erase_sub _ (x := shapes x) (fun i => (B i).valid)]
    refine (v.erase.sub_congr ?_).trans v.erase.sub_vars
    intro i u
    have p := (Wiring.used_erase.mp u).2
    rw [k i p]
    exact (Wiring.erase_var _ _).trans (ite_eq_right p)
  let W : DecoratedOp x c := ⟨t.underlyingOp, t.special, F, v, s⟩
  exact ⟨W, ⟨rfl, ext (W.underlyingOp_sub_site B h k) f⟩, fun X ⟨eqf, eqt⟩ =>
    ext ((X.underlyingOp_sub_site B h k).symm.trans (congrArg underlyingOp eqt : _ = t.underlyingOp)) eqf⟩

section
variable {r : I → J} (W : DecoratedOp (fun i => y (r i)) c) (inj : Injective r)

def send : DecoratedOp y c :=
  W.sub (fun i => var y (r i)) (by
    simp only [DisjointSupports, used_var, mem_singleton_iff]
    exact fun _ _ _ p q => inj (p.symm.trans q))

theorem wiring_send : (W.send inj).wiring = W.wiring.map r :=
  Wiring.Valid.sub_map (y := shapes y) W.valid

theorem underlyingOp_send :
    (W.send inj).underlyingOp = W.underlyingOp.send (x := fun j => (y j).interior) inj := by
  simp only [send, sub, PartialOp.send, PartialOp.sub]
  congr 1
  funext i
  exact underlyingOp_var _ _ (((mem_dom W).mp i.prop).2)

theorem injective : Injective (fun W : DecoratedOp (fun i => y (r i)) c => W.send inj) := by
  intro W W' e
  change W.send inj = W'.send inj at e
  refine ext (PartialOp.send_inj (x := fun j => (y j).interior) inj ?_)
    (Wiring.map_injective inj ?_)
  · beta_reduce
    rw [← W.underlyingOp_send, ← W'.underlyingOp_send, e]
  · rw [← wiring_send _ inj, ← wiring_send _ inj, e]

theorem focus (V : DecoratedOp y c) (h : V.used ⊆ range r) :
    ∃! U : DecoratedOp (fun i => y (r i)) c, U.send inj = V := by
  obtain ⟨F,v,f⟩ := V.valid.focus h
  obtain ⟨A,a⟩ := (V.underlyingOp.focus inj (fun _ u => h (((mem_dom V).mp u).1))).exists

  have shadow : A.outline = F.erase (fun i => (y (r i)).shape) := by
    apply Wiring.map_injective inj
    rw [← Wiring.Valid.erase_map (y := shapes y) v, f, ← V.underlyingWiring, ← a, PartialOp.send,
      PartialOp.outline_sub]
    simp only [PartialOp.outline_var]
    exact (Wiring.Valid.sub_map (y := fun j => (y j).interior.shape) A.valid_outline).symm
  have sp : ∀ e : c = ExtendedSite.strand, A = e.symm ▸
      (ThroughStrand.unit _ : UnderlyingOp (fun i => y (r i)) ExtendedSite.strand) := by
    rintro rfl
    apply PartialOp.send_inj (x := fun j => (y j).interior) inj
    beta_reduce
    rw [a, strand_eq_unit]
    unfold PartialOp.send
    exact (ThroughStrand.sub_unit _ _).symm
  let U : DecoratedOp (fun i => y (r i)) c := ⟨A, sp, F, v, shadow⟩
  have e : U.send inj = V := ext ((U.underlyingOp_send inj).trans a) ((U.wiring_send inj).trans f)
  exact ⟨U, e, fun _ e' => injective inj (e'.trans e.symm)⟩

end

def pull (W : DecoratedOp x c) (f : Q ⟶ P) : DecoratedOp (fun i => (x i).pull f) (c.pull f) where
  underlyingOp := W.underlyingOp.pull f
  wiring := W.wiring
  valid := W.valid
  underlyingWiring := (W.underlyingOp.outline_pull f).trans W.underlyingWiring
  special := by
    intro h
    have k : c = ExtendedSite.strand :=
      ExtendedSite.strand_iff.mp ((ExtendedSite.strand_iff (c := c.pull f)).mpr h)
    subst c
    rw [strand_eq_unit]
    rfl

theorem pull_var (x : I → ExtendedSite K P) (i : I) (f : Q ⟶ P) :
    (var x i).pull f = var (fun j => (x j).pull f) i := by
  refine ext ?_ rfl
  by_cases h : (x i).shape = PortShape.strand
  · exact underlyingOp_unique _ _ h
  · rw [underlyingOp_var (fun i => (x i).pull f) i (show ((x i).pull f).shape ≠
          PortShape.strand from h)]
    simp only [pull, underlyingOp_var _ _ h];rfl

end DecoratedOp

instance : SubstitutionSystem (ExtendedSite K P) where
  Term x c := DecoratedOp x.color c
  used := DecoratedOp.used
  var x := DecoratedOp.var x.color
  sub := DecoratedOp.sub
  used_var _ _ := rfl
  used_sub _ _ _ := rfl
  var_sub i := DecoratedOp.var_sub i
  sub_vars := DecoratedOp.sub_vars
  sub_sub := DecoratedOp.sub_sub
  restrictSupport _ {_} _ inj _ W h _ := W.focus inj h

instance : StrandGrammar (ExtendedSite K P) where
  shape := ExtendedSite.shape
  strand := ExtendedSite.strand
  shape_eq_strand_iff := ExtendedSite.strand_iff
  wiring := DecoratedOp.wiring
  valid := DecoratedOp.valid
  support _ := rfl
  wiring_var _ _ := rfl
  wiring_sub _ _ _ := rfl
  pure h := DecoratedOp.pure h
  rewire k := DecoratedOp.retell k.term k.apart

abbrev ExtendedSitePresheaf (K : ChamberFamily) (P : Topology.Prismᵒᵖ) := ExtendedSite K P.unop

instance : IndexedSubstitution (ExtendedSitePresheaf K) where
  carry f c := ExtendedSite.pull c f.unop
  rename f := {
    term W := DecoratedOp.pull W f.unop
    support _ := rfl
    variable_eq _ i := DecoratedOp.pull_var _ i _
    substitution _ _ _ _ := rfl
  }
  id_act _ := rfl
  comp_act _ _ := rfl

instance : StrandGrammar.FunctorialWiring (ExtendedSitePresheaf K) where
  shape_carry _ _ := rfl
  wiring_carry := by intros; rfl

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open PortShape OAI.CategoryTheory.DG

def EnumeratedSiteFamily.showColor (s : EnumeratedSiteFamily M P) :
    SpatialAlgebra.Color (SpatialAlgebra.allSignatures .bare) P where
  i := M
  signature p := (s.s p).boundary
  allowed _ := trivial
  pp := s.plot.sig

namespace PartialOp

variable [Finite I] {x : ∀ i, EnumeratedSiteFamily (L i) P} {s : EnumeratedSiteFamily M P}

def operationFamily (A : PartialOp x s) :
    SpatialAlgebra.Operation (fun i => (x i).showColor) s.showColor where
  used := A.dom
  operationFamily := SpatialAlgebra.plainOperationFamily (fun p => (A.admissibleOp p).pack) A.plot.pack

lemma operationFamily_var (i : I) : (var x i).operationFamily = SpatialAlgebra.Operation.var _ i := by
  refine congrArg (SpatialAlgebra.Operation.mk ({i} : Set I)) (SpatialAlgebra.OperationFamily.ext ?_
      (by rfl))
  exact fun p => RegularOp.pack_var (I := ({i} : Set I)) _ _

variable {J : Type} [Finite J] {R : J → Manifold.Collars.CollaredPiece 2}
  {y : ∀ j, EnumeratedSiteFamily (R j) P}

lemma operationFamily_sub (A : PartialOp x s) (B : ∀ i, PartialOp y (x i)) (h) :
    (A.sub B h).operationFamily = A.operationFamily.sub (fun i => (B i).operationFamily) h := by
  refine congrArg (SpatialAlgebra.Operation.mk (A.sub B h).dom)
    (SpatialAlgebra.OperationFamily.ext ?_ (by rfl))
  intro p
  exact RegularOp.pack_graft (A.admissibleOp p) _ _ _

end PartialOp

structure IndexedSite (K : ChamberFamily) (P : Topology.Prism) where
  key : K.Index
  interior : EnumeratedSiteFamily (K.chamber key) P

namespace IndexedSite

variable {K : ChamberFamily}

def pull (s : IndexedSite K P) (f : Q ⟶ P) : IndexedSite K Q := ⟨s.key, s.interior.pull f⟩

def extendedSite (s : IndexedSite K P) : ExtendedSite K P := .site s.key s.interior

lemma extendedSite_ne (s : IndexedSite K P) : s.extendedSite.shape ≠ strand := s.interior.not_strand

instance : SubstitutionSystem (IndexedSite K P) where
  Term x s := PartialOp (fun i => (x.color i).interior) s.interior
  used := PartialOp.dom
  var _ := PartialOp.var _
  sub t := PartialOp.sub t
  used_var _ _ := rfl
  used_sub t _ _ := Set.ext fun _ => t.mem_sub ..
  var_sub i B h := PartialOp.var_sub B h i
  sub_vars := PartialOp.sub_vars
  sub_sub A B h C g e := PartialOp.sub_sub A B h C g e
  restrictSupport _ {_} _ inj _ t h _ := PartialOp.focus inj t h

variable {x : I → IndexedSite K P} {s : IndexedSite K P} [Finite I]

def decoratedOp (A : PartialOp (fun i => (x i).interior) s.interior) :
    DecoratedOp (fun i => (x i).extendedSite) s.extendedSite where
  underlyingOp := A
  special h := (s.extendedSite_ne (ExtendedSite.strand_iff.mpr h)).elim
  wiring := A.outline
  valid := A.valid_outline
  underlyingWiring := (A.valid_outline.erase_id (fun i _ => (x i).interior.not_strand)).symm

theorem decoratedOp_underlyingOp (W : DecoratedOp (fun i => (x i).extendedSite) s.extendedSite) :
    decoratedOp (x := x) (s := s) W.underlyingOp = W :=
  DecoratedOp.ext rfl (W.underlyingWiring.trans (W.valid.erase_id
        (fun i _ => (x i).extendedSite_ne)))

end IndexedSite

abbrev IndexedSitePresheaf (K : ChamberFamily) (P : Topology.Prismᵒᵖ) := IndexedSite K P.unop

variable (K : ChamberFamily)

instance : IndexedSubstitution (IndexedSitePresheaf K) where
  carry f s := IndexedSite.pull s f.unop
  rename f := {
    term A := PartialOp.pull A f.unop
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  id_act _ := rfl
  comp_act _ _ := rfl

open _root_.CategoryTheory

def includeSites :
    IndexedSubstitution.Map (IndexedSitePresheaf K) (ExtendedSitePresheaf K) (𝟭 _) where
  send _ := IndexedSite.extendedSite
  map _ := {
    term := IndexedSite.decoratedOp
    support _ := rfl
    variable_eq x i := DecoratedOp.ext
      (DecoratedOp.underlyingOp_var (fun j => (x.color j).extendedSite) i (x.color i).extendedSite_ne).symm
      (PartialOp.outline_var (x := fun j => (x.color j).interior) i)
    substitution A B h _ := DecoratedOp.ext rfl (PartialOp.outline_sub A B h)
  }
  nat f := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y g
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact TermContext.hom_ext (fun i =>
      DecoratedOp.ext rfl (PartialOp.outline_pull (g.term i) f.unop).symm)

def project :
    IndexedSubstitution.Map (IndexedSitePresheaf K) (SpatialAlgebra.ColorsOverPrism
        (SpatialAlgebra.allSignatures .bare)) (𝟭 _) where
  send _ c := c.interior.showColor
  map _ := {
    term := PartialOp.operationFamily
    support _ := rfl
    variable_eq _ i := PartialOp.operationFamily_var i
    substitution A B h _ := PartialOp.operationFamily_sub A B h
  }
  nat _ := rfl

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace Realization
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

structure SiteFamily (P : Topology.Prism) where
  chamber : Manifold.Collars.CollaredPiece 2
  s : P → WeightedTangle.Site chamber
  plot : SitePlot s

def SiteFamily.asPlot (x : SiteFamily P) : EnumeratedSiteFamily x.chamber P := .ofPlot x.s x.plot

abbrev SiteFamily.const (s : WeightedTangle.Site M) : SiteFamily P := ⟨_, _, .const s⟩

def SiteFamily.pull (x : SiteFamily P) (f : Q ⟶ P) : SiteFamily Q :=
  ⟨x.chamber, x.s ∘ f, x.plot.reindex f⟩

abbrev MovingOp (x : I → SiteFamily P) (s : SiteFamily P) :=
  PartialOp (fun i => (x i).asPlot) s.asPlot

def MovingOp.pull {x : I → SiteFamily P} {s : SiteFamily P} (A : MovingOp x s) (f : Q ⟶ P) :
    MovingOp (fun i => (x i).pull f) (s.pull f) where
  dom := A.dom
  admissibleOp q := A.admissibleOp (f q)
  plot := A.plot.reindex f
  finiteNonzeroFibers _ := A.finiteNonzeroFibers _

instance : SubstitutionSystem (SiteFamily P) where
  Term x := MovingOp x.color
  used := PartialOp.dom
  var _ := PartialOp.var _
  sub t := PartialOp.sub t
  used_var _ _ := rfl
  used_sub t _ _ := Set.ext fun _ => t.mem_sub ..
  var_sub i B h := PartialOp.var_sub B h i
  sub_vars := PartialOp.sub_vars
  sub_sub A B h C g e := PartialOp.sub_sub A B h C g e
  restrictSupport _ {_} _ inj _ t h _ := PartialOp.focus inj t h

abbrev SitePresheaf (P : Topology.Prismᵒᵖ) := SiteFamily P.unop

instance : IndexedSubstitution SitePresheaf where
  carry f s := SiteFamily.pull s f.unop
  rename f := {
    term A := MovingOp.pull A f.unop
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  id_act _ := rfl
  comp_act _ _ := rfl

abbrev SiteContexts := TotalContext SitePresheaf

/-- Simply `PartialOp.operationFamily`. -/
def project :
    IndexedSubstitution.Map SitePresheaf (SpatialAlgebra.ColorsOverPrism
        (SpatialAlgebra.allSignatures .bare)) (𝟭 _) where
  send _ c := c.asPlot.showColor
  map _ := {
    term := PartialOp.operationFamily
    support _ := rfl
    variable_eq _ i := PartialOp.operationFamily_var i
    substitution A B h _ := PartialOp.operationFamily_sub A B h
  }
  nat _ := rfl

end Realization

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

structure ChamberMap (K T : ChamberFamily) where
  key : K.Index → T.Index
  enumeratedSiteFamily {i : K.Index} {P : Topology.Prism} :
    EnumeratedSiteFamily (K.chamber i) P → EnumeratedSiteFamily (T.chamber (key i)) P
  partialOp {I : Type} [Finite I] {P : Topology.Prism}
    {i : K.Index} {s : EnumeratedSiteFamily (K.chamber i) P}
    {j : I → K.Index} {x : ∀ a, EnumeratedSiteFamily (K.chamber (j a)) P} :
    PartialOp x s → PartialOp (fun a => enumeratedSiteFamily (x a)) (enumeratedSiteFamily s)

namespace ChamberMap
variable {K T : ChamberFamily} (d : ChamberMap K T)

structure Valid : Prop where
  natural {i : K.Index} {P Q : Topology.Prism} (s : EnumeratedSiteFamily (K.chamber i) P) (f : Q ⟶ P) :
    d.enumeratedSiteFamily (s.pull f) = (d.enumeratedSiteFamily s).pull f
  support {I : Type} [Finite I] {P : Topology.Prism}
    {i : K.Index} {s : EnumeratedSiteFamily (K.chamber i) P}
    {j : I → K.Index} {x : ∀ a, EnumeratedSiteFamily (K.chamber (j a)) P}
    (A : PartialOp x s) : (d.partialOp A).dom = A.dom
  var {I : Type} [Finite I] {P : Topology.Prism}
    {j : I → K.Index} {x : ∀ a, EnumeratedSiteFamily (K.chamber (j a)) P} (a : I) :
    d.partialOp (PartialOp.var x a) = PartialOp.var _ a

  sub {I J : Type} [Finite I] [Finite J] {P : Topology.Prism}
    {i : K.Index} {s : EnumeratedSiteFamily (K.chamber i) P}
    {j : I → K.Index} {x : ∀ a, EnumeratedSiteFamily (K.chamber (j a)) P}
    {k : J → K.Index} {y : ∀ b, EnumeratedSiteFamily (K.chamber (k b)) P}
    (A : PartialOp x s) (B : ∀ a, PartialOp y (x a)) (h h') :
    d.partialOp (A.sub B h) = (d.partialOp A).sub (fun a => d.partialOp (B a)) h'
  pull {I : Type} [Finite I] {P Q : Topology.Prism}
    {i : K.Index} {s : EnumeratedSiteFamily (K.chamber i) P}
    {j : I → K.Index} {x : ∀ a, EnumeratedSiteFamily (K.chamber (j a)) P}
    (A : PartialOp x s) (f : Q ⟶ P) :
    HEq (d.partialOp (A.pull f)) ((d.partialOp A).pull f)

def indexedSite (s : IndexedSite K P) : IndexedSite T P := ⟨_, d.enumeratedSiteFamily s.interior⟩

variable {d}

def Valid.toScript (v : d.Valid) :
    IndexedSubstitution.Map (IndexedSitePresheaf K) (IndexedSitePresheaf T) (𝟭 _) where
  send _ := d.indexedSite
  map _ := {
    term := d.partialOp
    support := v.support
    variable_eq _ i := v.var i
    substitution := v.sub
  }
  nat f := by
    rw [← SubstitutionMap.raw_comp, ← SubstitutionMap.raw_comp]
    exact SubstitutionMap.raw_eq_of_term
      (fun c => congrArg (IndexedSite.mk _) (v.natural c.interior f.unop).symm)
      (fun _ _ A => (v.pull A f.unop).symm)

end ChamberMap

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
