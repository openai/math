import OAI.Geometry.Skein.WeightedTangle.Realization.MovingPresentations

/-!
Adjoining unused sites to an input family gives stationary and moving presentations, including the
unary and binary layouts.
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

variable {I : Type}

namespace MovingOp
variable {t : Fin n → SiteFamily P} {s : SiteFamily P} {ρ : I → Fin n}
  (h : Function.Injective ρ)

abbrev positions (t : Fin n → SiteFamily P) (ρ : I → Fin n) (i) :
    MovingOp t (t (ρ i)) := PartialOp.var _ (ρ i)

include h in
lemma pos_sep : DisjointSupports fun i => (positions t ρ i).dom := by
  intro i j _ k l
  exact h (Eq.trans (Eq.symm k) l)

variable [Finite I] (A : ∀ p, RegularOp (fun i => (t (ρ i)).s p) (s.s p))
  (pp : RegularOpPlot A) (dry : ∀ p, WeightedTangle.FiniteNonzeroFibers (A p).profile)

def resolvedTangle : MovingOp t s :=
  graftFamily A pp dry (positions t ρ) (pos_sep h)

lemma pos_mem (i) : ρ i ∈ (resolvedTangle h A pp dry).dom :=
  ⟨i, rfl⟩

lemma resolvedTangle_join (p : P) (y : ∀ k, ClosedTerm X True ((t k).s p)) :
    ((resolvedTangle h A pp dry).spot p).join y =
    (Term.pure X (A p)).plug (fun i => y (ρ i)) :=
  (graftFamily_join ..).trans (congrArg _ (funext fun i => StationaryOp.var_join (ρ i) y))

lemma resolvedTangle_e (p : P) (i) :
    (((resolvedTangle h A pp dry).spot p).term X).placements ⟨ρ i, pos_mem h A pp dry i⟩ =
      (A p).placements i := by
  unfold resolvedTangle
  rw [term_graftFamily]
  change Term.placements _ (intoUsedUnion (positions t ρ) i ⟨ρ i, rfl⟩) = _
  rw [Term.splice_placements]
  erw [StationaryOp.inputPlacement_var]
  rfl

end MovingOp

namespace StationaryOp
variable {ρ : I → Fin n} (h : Function.Injective ρ)
  [Finite I] (A : RegularOp (fun i => t (ρ i)) s) (dry : WeightedTangle.FiniteNonzeroFibers
      A.profile)

abbrev resolvedTangle : StationaryOp t s :=
  MovingOp.resolvedTangle h (fun _ => A) (.const A) (fun _ => dry)

lemma resolvedTangle_mem (i) : ρ i ∈ (resolvedTangle h A dry).dom :=
  ⟨i, rfl⟩

lemma resolvedTangle_join (x : ∀ i, ClosedTerm X True (t i)) :
    (resolvedTangle h A dry).join x = (Term.pure X A).plug (fun i => x (ρ i)) :=
  MovingOp.resolvedTangle_join (t := fun i => .const (t i)) (s := .const s) h (fun _ => A)
    (.const A) (fun _ => dry) Topology.Prism.unit.point x

lemma resolvedTangle_e (i) :
    ((resolvedTangle h A dry).term X).placements ⟨ρ i, resolvedTangle_mem h A dry i⟩ =
      A.placements i :=
  MovingOp.resolvedTangle_e (t := fun i => .const (t i)) (s := .const s) (X := X)
    h (fun _ => A) (.const A) (fun _ => dry) Topology.Prism.unit.point i

lemma resolvedTangle_partialContext (x : ∀ i, ClosedTerm X True (t i)) (i) :
    (resolvedTangle h A dry).partialContext x ⟨ρ i, resolvedTangle_mem h A dry i⟩ =
      (Term.pure X A).partialSubstitution (fun i => x (ρ i)) i := by
  refine Term.test_partialSubstitution (Term.pure X A) (fun i => x (ρ i)) i _ ?_ ?_
  · rw [partialContext, Term.partialSubstitution_placements, resolvedTangle_e]
    rfl
  · exact ((resolvedTangle h A dry).partialContext_fill_self x _).trans (resolvedTangle_join ..)

lemma resolvedTangle_pack_e (i) :
    (resolvedTangle h A dry).regularOp.pack.placements ⟨ρ i, resolvedTangle_mem h A dry i⟩ =
      A.pack.placements i :=
  resolvedTangle_e (X := fun _ => Empty) h A dry i

lemma resolvedTangle_pack_act (y) :
    (resolvedTangle h A dry).regularOp.pack.insert y =
      A.pack.insert (fun i => y ⟨ρ i, resolvedTangle_mem h A dry i⟩) := by
  let B := MovingOp.positions (P := Topology.Prism.unit) (fun i => .const (t i)) ρ
  let C : ∀ i, StationaryOp t (t (ρ i)) := B
  change (A.graft _ (usedUnion_split B (MovingOp.pos_sep h))
    (fun i => (C i).regularOp)).pack.insert y = _
  rw [RegularOp.pack_graft]
  change A.pack.insert (fun i => (C i).regularOp.pack.insert
    (fun j => y (intoUsedUnion B i j))) = _
  refine congrArg A.pack.insert (funext fun i => ?_)
  let : Subsingleton (C i).dom :=
    inferInstanceAs (Subsingleton ↥({ρ i} : Set _))
  change (RegularOp.var (fun j : (C i).dom => t j) ⟨ρ i, rfl⟩).pack.insert _ = _
  rw [RegularOp.pack_var]
  rfl

end StationaryOp

structure BundledTerm (X : Labels) extends BundledSite where
  x : ClosedTerm X True site

abbrev bundledTerm (x : ClosedTerm X True s) : BundledTerm X :=
  ⟨s.bundledSite, x⟩

lemma BundledTerm.same {x y : ClosedTerm X True s} (h : bundledTerm x = bundledTerm y) :
    x = y := by cases h; rfl

variable {t : Fin n → SiteFamily P} {s : SiteFamily P} {L : I → Manifold.Collars.CollaredPiece 2}
  {v : P → ∀ i, Site (L i)}

lemma placement [Finite I]
    (A : ∀ p, RegularOp (v p) (s.s p)) (pp : RegularOpPlot A)
    (dry : ∀ p, WeightedTangle.FiniteNonzeroFibers (A p).profile)
    (f : Fin n → I) (hf : Bijective f)
    (slots : ∀ p k, ((t k).s p).bundledSite = (v p (f k)).bundledSite) :
    ∃ (B : MovingOp t s) (_h : ∀ k, k ∈ B.dom),
      (∀ p (y : ∀ i, ClosedTerm X True (v p i)) (z : ∀ k, ClosedTerm X True ((t k).s p)),
        (∀ k, bundledTerm (z k) = bundledTerm (y (f k))) →
        (B.spot p).join z = (Term.pure X (A p)).plug y) ∧
      (∀ p k, asInputPlacement (((B.spot p).term X).placements ⟨k, _h k⟩) =
          asInputPlacement ((A p).placements (f k))) := by
  let e := Equiv.ofBijective f hf
  have loc (p i) :
      (v p i).bundledSite = ((t (e.symm i)).s p).bundledSite := by
    rw [slots, show f (e.symm i) = i from e.apply_symm_apply i]

  have rooms : L = fun i => (t (e.symm i)).chamber :=
    funext fun i => congrArg BundledSite.chamber (loc P.point i)
  subst L
  have sites : v = fun p i => (t (e.symm i)).s p :=
    funext fun p => funext fun i => BundledSite.same (loc p i)
  subst v
  let B := MovingOp.resolvedTangle e.symm.injective A pp dry
  have all (k) : k ∈ B.dom := by
    obtain ⟨i, rfl⟩ := e.symm.surjective k
    exact MovingOp.pos_mem _ _ _ _ i
  refine ⟨B, all, ?_, ?_⟩
  · intro p y z matchSlots
    rw [MovingOp.resolvedTangle_join]
    refine congrArg _ (funext fun i => BundledTerm.same ?_)
    rw [matchSlots, show f (e.symm i) = i from e.apply_symm_apply i]
  · intro p k
    obtain ⟨i, rfl⟩ := e.symm.surjective k
    rw [show f (e.symm i) = i from e.apply_symm_apply i]
    exact congrArg asInputPlacement (MovingOp.resolvedTangle_e _ _ _ _ p i)

variable (c : LabelFamily X)

def extendedInputs {w : ∀ i, Site (L i)} (y : ∀ i, ClosedTerm X True (w i)) :
    ∀ j, ClosedTerm X True (c.site w j)
  | .inl i => y i
  | .inr j => ClosedTerm.atom X (c.labelAtSite j).name

lemma layout [Finite I]
    {A : ∀ p, Presentation c (v p) (s.s p)}
    {x : ∀ p, Term X True (v p) (s.s p)}
    (pp : AdmissibleOpPlot A) (say : ∀ p, Represents (A p) (x p)) (hx : ∀ p,
        (x p).HasFiniteFibers True)
    (f : Fin n → I ⊕ c.slot) (hf : Bijective f)
    (slots : ∀ p k, ((t k).s p).bundledSite = (c.site (v p) (f k)).bundledSite) :
    ∃ (B : MovingOp t s) (_h : ∀ k, k ∈ B.dom),
      (∀ p (y : ∀ i, ClosedTerm X True (v p i)) (z : ∀ k, ClosedTerm X True ((t k).s p)),
        (∀ k, bundledTerm (z k) = bundledTerm (extendedInputs c y (f k))) →
        (B.spot p).join z = (x p).plug y) ∧
      (∀ p k i, f k = .inl i →
        asInputPlacement (((B.spot p).term X).placements ⟨k,_h k⟩) = asInputPlacement ((x p).placements i)) := by
  let D : ∀ p, RegularOp (c.site (v p)) (s.s p) :=
    fun p => ⟨A p, (say p).profile.symm ▸ (x p).disjointWeights⟩
  have dry (p) : WeightedTangle.FiniteNonzeroFibers (D p).profile :=
    (say p).profile.symm ▸ hx p trivial
  obtain ⟨B, all, join, peg⟩ := placement (X := X) D pp dry f hf slots
  refine ⟨B, all, ?_, ?_⟩
  · intro p y z matchSlots
    rw [join p (extendedInputs c y) z matchSlots]
    exact parse_join (D p) _ (say p) _ (fun _ => rfl)
  · intro p k i eq
    rw [peg, eq]
    exact congrArg asInputPlacement ((say p).placements i)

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

variable {I : Type}

abbrev addSitePresheaf (M : Manifold.Collars.CollaredPiece 2)
    (L : Fin n → Manifold.Collars.CollaredPiece 2) :
    Fin (n+1) → Manifold.Collars.CollaredPiece 2 :=
  Fin.cases M L

abbrev addSite (s : Site M) (t : ∀ i, Site (L i)) :
    ∀ i, Site (addSitePresheaf M L i) :=
  Fin.cases s t

abbrev addLine (x : ClosedTerm X True s) (y : ∀ i, ClosedTerm X True (t i)) :
    ∀ i, ClosedTerm X True (addSite s t i) :=
  Fin.cases x y

lemma addLine_hasFiniteFibers {x : ClosedTerm X True s} {y : ∀ i, ClosedTerm X True (t i)}
    (a : x.HasFiniteFibers d) (b : ∀ i, (y i).HasFiniteFibers d) :
    ∀ i, (addLine x y i).HasFiniteFibers d :=
  Fin.cases a b

abbrev addSiteFamily (s : SiteFamily P) (t : Fin n → SiteFamily P) (i : Fin (n+1)) : SiteFamily P :=
  ⟨_, fun p => addSite (s.s p) (fun i => (t i).s p) i, by
    cases i using Fin.cases
    · exact s.plot
    · exact (t _).plot⟩

lemma exists_movingOp_of_context {s t : SiteFamily P}
    {x : ∀ p, Context X True (t.s p) (s.s p)}
    (pp : TermPlot x) (hx : ∀ p, (x p).HasFiniteFibers True) :
    ∃ (d : FiniteLabels X)
      (B : MovingOp (addSiteFamily t (fun i => .const (d.site i))) s)
      (_h : ∀ i, i ∈ B.dom),
      ∀ p (z : ClosedTerm X True (t.s p)),
        (B.spot p).join (addLine z d.line) = (x p).fill z ∧
        (B.spot p).partialContext (addLine z d.line) ⟨0, _h 0⟩ = x p := by
  obtain ⟨c, A, pp, say⟩ := pp
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin c.slot
  let d : FiniteLabels X :=
    ⟨k, _, fun i => (c.labelAtSite (e.symm i)).site, fun i => (c.labelAtSite (e.symm i)).name⟩
  let v := addSiteFamily t (fun i => .const (d.site i))
  let f : Fin (k+1) → Unit ⊕ c.slot :=
    Fin.cases (.inl ()) (fun i => .inr (e.symm i))
  have hf : Bijective f := by
    constructor
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · cases h
      · cases h
      · exact congrArg Fin.succ (e.symm.injective (Sum.inr.inj h))
    · rintro (_|j)
      · exact ⟨0, rfl⟩
      · obtain ⟨i, rfl⟩ := e.symm.surjective j
        exact ⟨i.succ, rfl⟩
  obtain ⟨B, all, join, peg⟩ :=
    layout (s := s) (t := v) c pp say hx f hf
      (by intro p i; cases i using Fin.cases <;> rfl)
  refine ⟨d, B, all, ?_⟩
  intro p z
  have h := join p (fun _ => z) (addLine z d.line)
    (by intro i; cases i using Fin.cases <;> rfl)
  refine ⟨h, Context.test z z ?_ ?_⟩
  · rw [StationaryOp.partialContext, Term.partialSubstitution_placements]
    exact InputPlacement.same (peg p 0 () rfl)
  · exact ((B.spot p).partialContext_fill_self _ _).trans h

lemma exists_stationaryOp_of_context {t : Site N} {x : Context X True t s} (hx : x.HasFiniteFibers True) :
    ∃ (d : FiniteLabels X) (B : StationaryOp (addSite t d.site) s)
      (_h : ∀ i, i ∈ B.dom),
      ∀ z,
        B.join (addLine z d.line) = x.fill z ∧
        B.partialContext (addLine z d.line) ⟨0, _h 0⟩ = x := by
  obtain ⟨d, B, h, g⟩ := exists_movingOp_of_context (P := Topology.Prism.unit) (s := .const s) (t := .const t)
    (.const x) (fun _ => hx)
  exact ⟨d, B.spot Topology.Prism.unit.point, h, g _⟩

private lemma two_bijective {i j : I} (ne : i ≠ j)
    (e : Fin n ≃ {k // k ≠ i ∧ k ≠ j}) :
    Bijective (Fin.cases i (Fin.cases j (fun k => (e k).val)) : Fin (n+2) → I) := by
  constructor
  · intro k l h
    cases k using Fin.cases
    · cases l using Fin.cases
      · rfl
      cases ‹Fin (n+1)› using Fin.cases
      · exact (ne h).elim
      · exact ((e _).prop.1 h.symm).elim
    rename_i k
    cases k using Fin.cases
    · cases l using Fin.cases
      · exact (ne h.symm).elim
      cases ‹Fin (n+1)› using Fin.cases
      · rfl
      · exact ((e _).prop.2 h.symm).elim
    rename_i k
    cases l using Fin.cases
    · exact ((e k).prop.1 h).elim
    cases ‹Fin (n+1)› using Fin.cases
    · exact ((e k).prop.2 h).elim
    rename_i l
    obtain rfl : k = l := e.injective (Subtype.ext h)
    rfl
  · intro k
    by_cases h : k = i
    · exact ⟨0, h.symm⟩
    by_cases h' : k = j
    · exact ⟨(0 : Fin (n+1)).succ, h'.symm⟩
    let l : {k // k ≠ i ∧ k ≠ j} := ⟨k, h, h'⟩
    exact ⟨(e.symm l).succ.succ, congrArg Subtype.val (e.apply_symm_apply l)⟩

lemma binary_layout {L : I → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}
    {x : Term X True t s} (hx : x.HasFiniteFibers True) {i j : I} (ne : i ≠ j)
    (u : ∀ k, ClosedTerm X True (t k))
    (hu : ∀ k, k ≠ i → k ≠ j → (u k).HasFiniteFibers True) :
    ∃ (n : ℕ) (R : Fin n → Manifold.Collars.CollaredPiece 2) (v : ∀ k, Site (R k))
      (z : ∀ k, ClosedTerm X True (v k))
      (B : StationaryOp (addSite (t i) (addSite (t j) v)) s)
      (_h : ∀ k, k ∈ B.dom),
      (∀ k, (z k).HasFiniteFibers True) ∧
      ∀ (y : ∀ k, ClosedTerm X True (t k)), (∀ k, k ≠ i → k ≠ j → y k = u k) →
        B.join (addLine (y i) (addLine (y j) z)) = x.plug y ∧
        B.partialContext (addLine (y i) (addLine (y j) z)) ⟨0, _h 0⟩ = x.partialSubstitution y i ∧
        B.partialContext (addLine (y i) (addLine (y j) z)) ⟨Fin.succ 0, _h _⟩ =
          x.partialSubstitution y j := by
  let := x.finite
  obtain ⟨c, A, pp, say⟩ := TermPlot.const (P := Topology.Prism.unit) x
  let J := {k : I ⊕ c.slot // k ≠ .inl i ∧ k ≠ .inl j}
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let f : Fin (n+2) → I ⊕ c.slot :=
    Fin.cases (.inl i) (Fin.cases (.inl j) (fun k => (e.symm k).val))
  have hf : Bijective f :=
    two_bijective (fun eq => ne (Sum.inl.inj eq)) e.symm
  let v := fun k => c.site t (e.symm k)
  let z := fun k => extendedInputs c u (e.symm k)
  let g := addSite (t i) (addSite (t j) v)
  obtain ⟨D, all, join, peg⟩ :=
    layout (s := .const s) (t := fun k => .const (g k)) c pp say (fun _ => hx) f hf
      (by
        intro p k
        cases k using Fin.cases
        · rfl
        cases ‹Fin (n+1)› using Fin.cases <;> rfl)
  let B : StationaryOp g s := D.spot Topology.Prism.unit.point
  refine ⟨n, _, v, z, B, all, ?_, ?_⟩
  · suffices ∀ k : J, (extendedInputs c u k).HasFiniteFibers True from fun k => this (e.symm k)
    rintro ⟨k|k,h,l⟩
    · exact hu k (h ∘ congrArg Sum.inl) (l ∘ congrArg Sum.inl)
    · exact Term.HasFiniteFibers.atom _
  intro y hy
  let w := addLine (y i) (addLine (y j) z)
  have jw : B.join w = x.plug y := by
    refine join Topology.Prism.unit.point y w ?_
    intro k
    cases k using Fin.cases
    · rfl
    cases ‹Fin (n+1)› using Fin.cases
    · rfl
    rename_i k
    suffices ∀ l :
        J, extendedInputs c u l = extendedInputs c y l from congrArg bundledTerm (this (e.symm k))
    rintro ⟨l|l,h,h'⟩
    · exact (hy l (h ∘ congrArg Sum.inl) (h' ∘ congrArg Sum.inl)).symm
    · rfl
  refine ⟨jw, x.test_partialSubstitution y i _ ?_ ?_, x.test_partialSubstitution y j _ ?_ ?_⟩
  · rw [StationaryOp.partialContext, Term.partialSubstitution_placements]
    exact InputPlacement.same (peg Topology.Prism.unit.point 0 i rfl)
  · exact (B.partialContext_fill_self w ⟨0, all 0⟩).trans jw
  · rw [StationaryOp.partialContext, Term.partialSubstitution_placements]
    exact InputPlacement.same (peg Topology.Prism.unit.point (Fin.succ 0) j rfl)
  · exact (B.partialContext_fill_self w ⟨Fin.succ 0, all _⟩).trans jw

end

end OAI.Geometry.Skein.WeightedTangle.Realization
